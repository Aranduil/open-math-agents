/-
基于 humanfia/math 的 watanabe_four_dim_smale_disproof（aabc74053a8e7adbb6ae3d38fc26b7765b0aac87）。
已为本题改写证明、调整依赖并移植至本题的 Lean 与 Mathlib 版本。
移植的 Mathlib 引理来自 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Authors: Sébastien Gouëzel, Floris van Doorn
Copyright (c) 2021 Patrick Massot. All rights reserved.
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Copyright (c) 2023 Sophie Morel. All rights reserved.
Copyright (c) 2023, 2024 Yury Kudryashov. All rights reserved.
Authors: Yury Kudryashov, Heather Macbeth, Sébastien Gouëzel
Copyright (c) 2021 Eric Wieser. All rights reserved.
Authors: Eric Wieser, Yi Yuan
圆周绕数论证改写自 Mathlib。
Copyright (c) 2026 Ruize Chen. All rights reserved.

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
import OMAReductions.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2_H2_R1
section
section
open scoped ContDiff
open scoped Manifold
lemma Diffeomorph.isInvertible_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} (f : V ≃ₘ[ℝ] V) (hn : (∞ : WithTop ℕ∞) ≠ 0) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f x).IsInvertible :=
  ⟨f.mfderivToContinuousLinearEquiv hn x,rfl⟩
@[simp] theorem two_le_infty_oma : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)
@[simp] theorem one_add_one_le_infty_oma : (1:WithTop ℕ∞)+1 ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (1:ℕ∞)+1 ≤ ⊤ from le_top)
theorem IsCoveringMap.monodromy_eq_apply_one {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (cov : IsCoveringMap p) {x y : X} {γ : Path x y} {e : p ⁻¹' {x}} {Γ : C(unitInterval, E)}
    (hpΓ : p ∘ Γ = γ) (Γ_0 : Γ 0 = e) : (cov.monodromy (.mk γ) e).val = Γ 1 := by
  rw [show Γ = cov.liftPath γ e (γ.source.trans e.2.symm) from (cov.eq_liftPath_iff' _).mpr ⟨hpΓ, Γ_0⟩]
  rfl
end
section
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
open scoped Topology Nat
open Set Filter ENNReal
open scoped Nat
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R M N : Type*} [NontriviallyNormedField R]
  [NormedAddCommGroup M] [NormedSpace R M] [NormedAddCommGroup N] [NormedSpace R N]
noncomputable def ContinuousMultilinearMap.alternatizationL :
    ContinuousMultilinearMap R (fun _ : ι ↦ M) N →L[R] (M [⋀^ι]→L[R] N) := by
  let A : ContinuousMultilinearMap R (fun _ : ι ↦ M) N →ₗ[R] (M [⋀^ι]→L[R] N) :=
    { toFun := fun g ↦ ContinuousMultilinearMap.alternatization g
      map_add' := fun g h ↦ map_add _ g h
      map_smul' := by
        intro c g
        ext v
        simp only [RingHom.id_apply, ContinuousMultilinearMap.alternatization_apply_apply,
          ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ (smul_comm _ _ _).symm }
  refine A.mkContinuous (Fintype.card (Equiv.Perm ι) : ℝ) fun g ↦ ?_
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖ContinuousMultilinearMap.alternatization g v‖ ≤ _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have h := g.le_opNorm (v ∘ σ)
  simp only [Function.comp_apply, Equiv.prod_comp σ (fun j ↦ ‖v j‖)] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simpa [he, Units.smul_def] using h
open ContinuousMultilinearMap in
theorem _root_.ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap
    (f : M [⋀^ι]→L[R] N) :
    f.toContinuousMultilinearMap.alternatization = (Fintype.card ι)! • f := by
  ext v
  have : MultilinearMap.alternatization f.toAlternatingMap.toMultilinearMap v =
      ((Fintype.card ι)! • f.toAlternatingMap) v := by
    rw [AlternatingMap.coe_alternatization f.toAlternatingMap]
  simpa only [MultilinearMap.alternatization_apply, alternatization_apply_apply] using! this
end
section
open Function Set
open scoped ContDiff Manifold
variable {n : ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_contDiff_support_eq_eq_one_iff {s t : Set E} (hs : IsOpen s) (ht : IsClosed t)
    (h : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, E)) hs ht h
theorem exists_contDiff_zero_iff_one_iff_of_isClosed {s t : Set E}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ range f ⊆ Icc 0 1 ∧ (∀ x, x ∈ s ↔ f x = 0)
      ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using
    exists_contMDiff_zero_iff_one_iff_of_isClosed (I := 𝓘(ℝ, E)) hs ht hd
end
namespace Equiv.Perm
variable {n : ℕ}
noncomputable def decomposeFin'Symm (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    Perm (Fin (n + 2)) :=
  Equiv.ofBijective
    (Fin.cases i (Fin.succAbove i ∘ σ)) (by
      rw [Nat.bijective_iff_injective_and_card]
      refine ⟨fun j k h ↦ ?_, rfl⟩
      induction j using Fin.cases <;> induction k using Fin.cases <;> aesop)
@[simp]
lemma decomposeFin'Symm_zero (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    decomposeFin'Symm i σ 0 = i := rfl
@[simp]
lemma decomposeFin'Symm_succ (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    decomposeFin'Symm i σ j.succ = i.succAbove (σ j) := rfl
@[simp]
lemma decomposeFin'Symm_symm_eq_zero (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    (decomposeFin'Symm i σ).symm i = 0 :=
  (decomposeFin'Symm i σ).injective (by simp)
@[simp]
lemma decomposeFin'Symm_symm_succAbove
    (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (decomposeFin'Symm i σ).symm (i.succAbove (σ j)) = j.succ :=
  (decomposeFin'Symm i σ).injective (by simp)
variable (n) in
lemma decomposeFin'Symm_uncurry_bijective :
    Function.Bijective (decomposeFin'Symm (n := n)).uncurry := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun ⟨i, σ⟩ ⟨i', σ'⟩ h ↦ ?_, ?_⟩
  · obtain rfl : i = i' := by simpa using congr($h 0)
    obtain rfl : σ = σ' := by
      ext j : 1
      simpa using congr($h j.succ)
    rfl
  · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Nat.factorial_succ (n + 1)]
noncomputable def decomposeFin' : Perm (Fin (n + 2)) ≃ Fin (n + 2) × Perm (Fin (n + 1)) :=
  (Equiv.ofBijective _ (decomposeFin'Symm_uncurry_bijective n)).symm
@[simp]
lemma decomposeFin'_symm (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    decomposeFin'.symm ⟨i, σ⟩ = decomposeFin'Symm i σ := rfl
@[simp]
lemma sign_decomposeFin'Symm (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    (decomposeFin'Symm i σ).sign = (-1) ^ i.val * σ.sign := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Fin.prod_univ_succ]
  congr
  · let S : Finset (Fin (n + 1)) := { x | i.succAbove (σ x) ≤ i }
    have : S = Finset.image σ.symm { x | x.castSucc < i } := by
      ext j
      simp only [S, Finset.mem_filter,Finset.mem_image, Finset.mem_univ,true_and,
        Equiv.symm_apply_eq, exists_eq_right]
      by_cases h : (σ j).castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ h]
        exact iff_of_true h.le h
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
        exact iff_of_false (not_le.mpr ((le_of_not_gt h).trans_lt (σ j).castSucc_lt_succ)) h
    have hS : S.card = i.val := by
      simp only [this, Finset.card_image_of_injective _ (Equiv.injective _)]
      exact Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, by grind⟩) (by grind) (by grind) (by simp)
    simp only [← hS, Fin.Ioi_zero_eq_map, decomposeFin'Symm_zero, Finset.prod_map, Fin.coe_succEmb,
      decomposeFin'Symm_succ, ← S.prod_mul_prod_compl, ← Finset.prod_const]
    nth_rw 2 [Finset.prod_eq_one (by simp [S]; grind [Fin.succAbove])]
    rw [mul_one]
    exact Finset.prod_congr rfl (by grind)
  · simp [Equiv.Perm.sign_eq_prod_prod_Ioi]
end Equiv.Perm
namespace ContinuousAlternatingMap
variable {ι : Type*} [Fintype ι] (f : E [⋀^ι]→L[𝕜] F) {x : Π (_ : ι), E} {s : Set (Π (_ : ι), E)}
lemma cpolynomialAt_smul_compContinuousLinearMapCLM (f₀ : E →L[𝕜] F) :
    CPolynomialAt 𝕜 ((Fintype.card ι)! •
      compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) f₀ := by
  classical
  let A : ContinuousMultilinearMap 𝕜 (fun (i : ι) ↦ E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G) :=
    ContinuousMultilinearMap.alternatizationL
  let B : ContinuousMultilinearMap 𝕜 (fun (i : ι) ↦ (E →L[𝕜] F))
      ((ContinuousMultilinearMap 𝕜 (fun (i : ι) ↦ F) G)
        →L[𝕜] (ContinuousMultilinearMap 𝕜 (fun (i : ι) ↦ E) G)) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear _ _ _ _
  let C : F [⋀^ι]→L[𝕜] G →L[𝕜] ContinuousMultilinearMap 𝕜 (fun (i : ι) ↦ F) G :=
    toContinuousMultilinearMapCLM 𝕜
  have : ((Fintype.card ι)! • compContinuousLinearMapCLM :
        (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) =
      (ContinuousLinearMap.compL _ _ _ _ A) ∘
        ((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
          (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
          (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip C) ∘ (fun f ↦ B (fun i ↦ f)) := by
    ext f m : 2
    simp only [Pi.smul_apply, _root_.smul_apply, compContinuousLinearMapCLM_apply,
      ← ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap]
    rfl
  rw [this]
  let D := (ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
          (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
          (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip C
  let J := ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
          (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) (E [⋀^ι]→L[𝕜] G) A
  let K := ContinuousLinearMap.pi fun _ : ι ↦ ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)
  have hB := CPolynomialAt.comp (f := ⇑K) (g := ⇑B) (x := f₀) (𝕜 := 𝕜)
    (ContinuousMultilinearMap.cpolynomialAt (𝕜 := 𝕜)
      (Em := fun _ : ι ↦ E →L[𝕜] F)
      (F := ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)
      (x := K f₀) B) (K.cpolynomialAt f₀)
  have hD := CPolynomialAt.comp (f := ⇑B ∘ ⇑K) (g := ⇑D) (x := f₀) (𝕜 := 𝕜)
    (ContinuousLinearMap.cpolynomialAt (𝕜 := 𝕜) (E := (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) →L[𝕜] (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)) (F := (F [⋀^ι]→L[𝕜] G) →L[𝕜] (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)) D _) hB
  exact CPolynomialAt.comp (f := ⇑D ∘ ⇑B ∘ ⇑K) (g := ⇑J) (x := f₀) (𝕜 := 𝕜)
    (ContinuousLinearMap.cpolynomialAt (𝕜 := 𝕜) (E := (F [⋀^ι]→L[𝕜] G) →L[𝕜] (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)) (F := (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) J _) hD
variable [CharZero 𝕜]
private theorem omaCPSmul (a : 𝕜) {g : E → F} {u : E} (h : CPolynomialAt 𝕜 g u) : CPolynomialAt 𝕜 (a • g) u := by
  let L := a • ContinuousLinearMap.id 𝕜 F
  have e : a • g = L ∘ g := by
    funext x
    simp only [Pi.smul_apply, Function.comp_apply, L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  rw [e]
  exact CPolynomialAt.comp (𝕜 := 𝕜) (f := g) (g := ⇑L) (x := u) (L.cpolynomialAt (g u)) h
set_option maxHeartbeats 1000000 in
lemma cpolynomialAt_compContinuousLinearMapCLM (f₀ : E →L[𝕜] F) :
    CPolynomialAt 𝕜
      (compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) f₀ := by
  have : (compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) =
      ((Fintype.card ι)! : 𝕜)⁻¹ • ((Fintype.card ι)! • compContinuousLinearMapCLM) := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀, one_smul]
    simp [Nat.factorial_ne_zero]
  rw [this]
  exact omaCPSmul (𝕜 := 𝕜) (E := E →L[𝕜] F)
    (F := (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))
    (g := ((Fintype.card ι)! • compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)))
    (((Fintype.card ι)! : 𝕜)⁻¹)
    (cpolynomialAt_smul_compContinuousLinearMapCLM (G := G) (ι := ι) f₀)
lemma cpolynomialOn_compContinuousLinearMapCLM (s : Set (E →L[𝕜] F)) :
    CPolynomialOn 𝕜
      (compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) s :=
  fun f _ ↦ cpolynomialAt_compContinuousLinearMapCLM f
lemma analyticOnNhd_compContinuousLinearMapCLM (s : Set (E →L[𝕜] F)) :
    AnalyticOnNhd 𝕜
      (compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) s :=
  (cpolynomialOn_compContinuousLinearMapCLM s).analyticOnNhd

lemma analyticOn_compContinuousLinearMapCLM (s : Set (E →L[𝕜] F)) :
    AnalyticOn 𝕜
      (compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) s :=
  (cpolynomialOn_compContinuousLinearMapCLM s).analyticOn

lemma analyticAt_compContinuousLinearMapCLM (f₀ : E →L[𝕜] F) :
    AnalyticAt 𝕜
      (compContinuousLinearMapCLM : (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) f₀ :=
  (cpolynomialAt_compContinuousLinearMapCLM f₀).analyticAt
end ContinuousAlternatingMap
open scoped ContDiff
lemma ContDiffOn.fderiv_right {f : E → F → G} {s : Set E} {u : Set F} (hu : IsOpen u) {n : ℕ∞ω}
    (hf : ContDiffOn 𝕜 (n + 1) f.uncurry (s ×ˢ u)) :
    ContDiffOn 𝕜 n (fun x : E × F ↦ fderiv 𝕜 (f x.1) x.2) (s ×ˢ u) := by
  refine .congr (fun x hx ↦ ?_) fun x hx ↦ (fderivWithin_of_isOpen hu hx.2).symm
  exact .fderivWithin (f := fun x y ↦ f x.1 y)
    ((hf x hx).comp (f := fun x ↦ (x.1.1, x.2)) (x, x.2) (by fun_prop) (by grind [MapsTo]))
      contDiffWithinAt_snd hu.uniqueDiffOn le_rfl hx (by grind)
lemma ContDiffOn.fderiv_left {f : E → F → G} {u : Set E} (hu : IsOpen u) {s : Set F} {n : ℕ∞ω}
    (hf : ContDiffOn 𝕜 (n + 1) f.uncurry (u ×ˢ s)) :
    ContDiffOn 𝕜 n (fun x : E × F ↦ fderiv 𝕜 (fun y ↦ f y x.2) x.1) (u ×ˢ s) := by
  have hf' : ContDiffOn 𝕜 (n + 1) (fun x y ↦ f y x).uncurry (s ×ˢ u) := by
    exact hf.comp (ContinuousLinearEquiv.prodComm _ _ _).contDiff.contDiffOn <| mapsTo_swap_prod _ _
  exact (hf'.fderiv_right hu).comp (ContinuousLinearEquiv.prodComm _ _ _).contDiff.contDiffOn <|
    mapsTo_swap_prod _ _
end
section
open TopologicalSpace MeasureTheory Filter Metric Set
open scoped Topology Filter ContDiff
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {H' : Type*} [NormedAddCommGroup H'] [NormedSpace 𝕜 H'] [MeasurableSpace H']
  [OpensMeasurableSpace H']
variable {F : H → α → E} {x₀ : H} {bound : α → ℝ} {s : Set H}
theorem hasFDerivAt_integral_of_continuousOn_fderiv [TopologicalSpace α]
    [OpensMeasurableSpace α] {F : H → α → E} {x₀ : H} {u : Set H} (hu : u ∈ 𝓝 x₀) {k s : Set α}
    (hk : IsCompact k) (hs : MeasurableSet s) (hs' : μ s ≠ ⊤) (hsk : s ⊆ k)
    (hF₁ : ContinuousOn F.uncurry (u ×ˢ k))
    (hF₂ : ∀ a ∈ k, DifferentiableOn 𝕜 (fun x ↦ F x a) u)
    (hF₃ : ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ F y x.2) x.1) (u ×ˢ k)) :
    HasFDerivAt (fun x => ∫ a in s, F x a ∂μ)
      (∫ a in s, fderiv 𝕜 (fun x ↦ F x a) x₀ ∂μ) x₀ := by
  have hxu := mem_of_mem_nhds hu
  let F' := fun x : H × α ↦ ‖fderiv 𝕜 (fun y ↦ F y x.2) x.1‖
  have hF' : ContinuousOn F' _ := continuous_norm.comp_continuousOn hF₃
  let ⟨v, hxv, hvu, hv, B, hB⟩ :
      ∃ v : Set H, x₀ ∈ v ∧ v ⊆ u ∧ IsOpen v ∧ ∃ B, ∀ x ∈ v ×ˢ k, F' x < B := by
    let ⟨B, hB⟩ := (isCompact_singleton.prod hk).bddAbove_image <|
      hF'.mono <| prod_mono_left <| singleton_subset_iff.2 hxu
    have ⟨v, hv, hv'⟩ := generalized_tube_lemma_left (s := {x₀}) isCompact_singleton
      hk (s' := u) (n := F' ⁻¹' (Iio (B + 1))) (by
        refine nhdsSetWithin_mono_left ?_ <| hF'.preimage_mem_nhdsSetWithin_of_mem_nhdsSet
          (t := Iic B) (u := Iio (B + 1)) <| isOpen_Iio.mem_nhdsSet.2 (by simp)
        intro x hx
        exact ⟨prod_mono_left (by simp [hxu]) hx, mem_upperBounds.1 hB _ <| mem_image_of_mem _ hx⟩)
    rw [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.mpr hu] at hv
    obtain ⟨w, hwuv, hw, hxw⟩ := _root_.mem_nhds_iff.mp <| Filter.inter_mem hu hv
    exact ⟨w, hxw, hwuv.trans inter_subset_left, hw, B + 1,
      fun x hx ↦ hv' <| prod_mono_left (hwuv.trans inter_subset_right) hx⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ B)
    (F' := fun x a ↦ fderiv 𝕜 (fun x ↦ F x a) x) (hv.mem_nhds hxv)
  · refine eventually_of_mem hu fun x hx ↦ ?_
    apply (hF₁.uncurry_left _ hx).aestronglyMeasurable_of_subset_isCompact hk hs hsk
  · apply (hF₁.uncurry_left _ hxu).integrableOn_of_subset_isCompact hk hs hsk hs'
  · apply (hF₃.uncurry_left _ hxu).aestronglyMeasurable_of_subset_isCompact hk hs hsk
  · filter_upwards [ae_restrict_mem hs] with a ha x hx using (hB (x, a) ⟨hx, hsk ha⟩).le
  · apply integrableOn_const hs'
  · filter_upwards [ae_restrict_mem hs] with a ha x hx
    apply DifferentiableAt.hasFDerivAt
    exact (hF₂ a (hsk ha) x (hvu hx)).differentiableAt (mem_nhds_iff.mpr ⟨_, hvu, hv, hx⟩)
theorem hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α] {F : H → α → E} {x₀ : H} {u : Set H} (hu : u ∈ 𝓝 x₀) {k s : Set α}
    (hk : IsCompact k) (hs' : μ s ≠ ⊤) (hsk : s ⊆ k)
    (hF₁ : ContinuousOn F.uncurry (u ×ˢ k))
    (hF₂ : ∀ a ∈ k, DifferentiableOn 𝕜 (fun x ↦ F x a) u)
    (hF₃ : ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ F y x.2) x.1) (u ×ˢ k)) :
    HasFDerivAt (fun x => ∫ a in s, F x a ∂μ)
      (∫ a in s, fderiv 𝕜 (fun x ↦ F x a) x₀ ∂μ) x₀ := by
  have : μ.restrict (k ∩ toMeasurable μ s) = μ.restrict s :=
    Measure.restrict_inter_toMeasurable hs' hk.measurableSet hsk
  simp only [← this]
  apply hasFDerivAt_integral_of_continuousOn_fderiv hu hk
    (hk.measurableSet.inter (measurableSet_toMeasurable _ _)) ?_ inter_subset_left hF₁ hF₂ hF₃
  apply ((measure_mono inter_subset_right).trans_lt ?_).ne
  rw [measure_toMeasurable]
  exact hs'.lt_top
theorem hasFDerivAt_integral_of_contDiffOn {μ : Measure H'} {f : H → H' → E} {x₀ : H}
    {u : Set H} (hu : u ∈ 𝓝 x₀) {k s : Set H'}
    (hk : IsCompact k) (hs' : μ s ≠ ⊤) (hsk : s ⊆ k)
    (hF : ContDiffOn 𝕜 1 f.uncurry (u ×ˢ k)) :
    HasFDerivAt (fun x => ∫ a in s, f x a ∂μ) (∫ a in s, fderiv 𝕜 (fun x ↦ f x a) x₀ ∂μ) x₀ := by
  wlog hu' : IsOpen u with h
  · have ⟨u', hu'⟩ := _root_.mem_nhds_iff.1 hu
    exact h (hu'.2.1.mem_nhds hu'.2.2) hk hs' hsk (hF.mono <| prod_mono_left hu'.1) hu'.2.1
  refine hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space hu hk hs' hsk hF.continuousOn
    (fun a ha ↦ hF.differentiableOn_one.comp (by fun_prop)
      fun x hx ↦ (⟨hx, ha⟩ : (x, a) ∈ _ ×ˢ _)) ?_
  exact (hF.fderiv_left hu' (n := 0)).continuousOn
theorem hasFTaylorSeriesUpToOn_integral_of_le_bound {n : ℕ∞ω} {bound : ℕ → α → ℝ}
    {p : H → α → FormalMultilinearSeries 𝕜 H E} (hs : IsOpen s)
    (hF_meas : ∀ x ∈ s, ∀ (i : ℕ), i ≤ n → AEStronglyMeasurable (p x · i) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ∀ (i : ℕ), i ≤ n → ‖p x a i‖ ≤ bound i a)
    (bound_integrable : ∀ (i : ℕ), i ≤ n → Integrable (bound i) μ)
    (h_diff : ∀ᵐ a ∂μ, HasFTaylorSeriesUpToOn n (F · a) (p · a) s) :
    HasFTaylorSeriesUpToOn n (fun x ↦ ∫ a, F x a ∂μ) (fun x i ↦ ∫ a, p x a i ∂μ) s := by
  constructor
  · intro x hx
    simp only [ContinuousMultilinearMap.curry0_apply, Matrix.zero_empty]
    rw [ContinuousMultilinearMap.integral_apply]
    · apply integral_congr_ae
      filter_upwards [h_diff] with a ha
      simp [← ha.zero_eq x hx]
    · apply Integrable.mono' (bound_integrable 0 (by simp)) (hF_meas x hx 0 (by simp))
      filter_upwards [h_bound] with a ha using ha x hx 0 (by simp)
  · intro i hi x hx
    have h'i : (i + 1 : ℕ) ≤ n := ENat.add_one_natCast_le_withTop_of_lt hi
    apply HasFDerivAt.hasFDerivWithinAt
    change HasFDerivAt (fun x ↦ ∫ a, p x a i ∂μ)
      ((continuousMultilinearCurryLeftEquiv 𝕜 (fun i ↦ H) E).toContinuousLinearEquiv
        (∫ a, p x a i.succ ∂μ)) x
    have he := ContinuousLinearEquiv.integral_comp_comm (𝕜 := 𝕜) (E := H [×i.succ]→L[𝕜] E)
      (F := H →L[𝕜] H [×i]→L[𝕜] E)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i+1) ↦ H) E).toContinuousLinearEquiv
      (μ := μ) (fun a ↦ p x a i.succ)
    refine Eq.mp (congrArg (fun d ↦ HasFDerivAt (fun x ↦ ∫ a, p x a i ∂μ) d x) he) ?_
    have s_mem : s ∈ 𝓝 x := hs.mem_nhds hx
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := s) (bound := bound (i + 1)) s_mem
    · filter_upwards [s_mem] with y hy using hF_meas _ hy _ hi.le
    · apply Integrable.mono' (bound_integrable i hi.le) (hF_meas _ hx _ hi.le)
      filter_upwards [h_bound] with a ha using ha x hx i hi.le
    · apply Continuous.comp_aestronglyMeasurable (by fun_prop)
      exact hF_meas x hx i.succ h'i
    · filter_upwards [h_bound] with a ha y hy
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
      exact ha _ hy _ h'i
    · apply bound_integrable _ h'i
    · filter_upwards [h_diff] with a ha y hy
      exact (ha.fderivWithin i hi y hy).hasFDerivAt (hs.mem_nhds hy)
  · intro i hi
    apply continuousOn_of_dominated (bound := bound i)
    · intro y hy
      exact hF_meas y hy i hi
    · intro y hy
      filter_upwards [h_bound] with a ha using ha y hy i hi
    · apply bound_integrable i hi
    · filter_upwards [h_diff] with a ha using ha.cont i hi
open ContinuousMultilinearMap in
theorem hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    {n : ℕ∞ω} {C : ℕ → ℝ} {μ : Measure H'}
    {p : H × H' → FormalMultilinearSeries 𝕜 (H × H') E} (hs : IsOpen s)
    {t : Set H'} {F : H → H' → E} (ht : IsSeparable t) (tmeas : MeasurableSet t) (hmut : μ t ≠ ⊤)
    (hF : HasFTaylorSeriesUpToOn n F.uncurry p (s ×ˢ t))
    (h_bound : ∀ x ∈ s, ∀ a ∈ t, ∀ (i : ℕ), i ≤ n → ‖p (x, a) i‖ ≤ C i) :
    HasFTaylorSeriesUpToOn n (fun x ↦ ∫ a in t, F x a ∂μ)
      (fun x i ↦ ∫ a in t, (p (x, a) i).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl 𝕜 H H') ∂μ) s := by
  apply hasFTaylorSeriesUpToOn_integral_of_le_bound hs (bound := fun i a ↦ C i * ∏ (j : Fin i), 1)
  · intro x hx i hi
    apply ContinuousOn.aestronglyMeasurable_of_isSeparable ?_ tmeas ht
    apply Continuous.comp_continuousOn (g := compContinuousLinearMapL _) (by fun_prop)
      (f := fun y ↦ p (x, y) i)
    apply (hF.cont i hi).comp (by fun_prop)
    intro w hw
    exact ⟨hx, hw⟩
  · apply ae_restrict_of_forall_mem tmeas (fun w hw ↦ ?_)
    intro x hx i hi
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    have : ‖p (x, w) i‖ ≤ C i := h_bound x hx w hw i hi
    gcongr
    · exact le_trans (by positivity) this
    · exact ContinuousLinearMap.norm_inl_le_one 𝕜 H H'
  · intro i hi
    exact integrableOn_const hmut
  · apply ae_restrict_of_forall_mem tmeas (fun w hw ↦ ?_)
    let g : H →ᴬ[𝕜] H × H' :=
    { toFun := fun x ↦ (x, w)
      linear := LinearMap.inl 𝕜 H H'
      map_vadd' p v := by simp
      cont := by fun_prop }
    apply (hF.comp_continuousAffineMap g).mono
    simp only [ContinuousAffineMap.coe_mk, AffineMap.coe_mk, g]
    grind
open ContinuousMultilinearMap in
lemma ContDiffOn.parametric_integral
    {μ : Measure H'} {f : H → H' → E} {u : Set H} (hu : IsOpen u)
    {s₀ k : Set H'} (hk : IsCompact k) {n : ℕ∞} (hs₀ : s₀ ⊆ k)
    (hf : ContDiffOn 𝕜 n f.uncurry (u ×ˢ k)) (mus₀ : μ s₀ ≠ ⊤) :
    ContDiffOn 𝕜 n (fun x ↦ ∫ a in s₀, f x a ∂μ) u := by
  intro x hx
  apply contDiffWithinAt_iff_forall_nat_le.2 (fun m hm ↦ ?_)
  suffices ∃ s, k ∩ k ⊆ s ∧ s ⊆ k ∧ MeasurableSet s ∧ ∀ t ⊆ s, MeasurableSet t → μ t ≠ ⊤ →
      ContDiffWithinAt 𝕜 m (fun x ↦ ∫ a in t, f x a ∂μ) u x by
    rcases this with ⟨s, ks, sk, -, hs⟩
    rw [show s = k by grind] at hs
    have : ContDiffWithinAt 𝕜 m (fun x ↦ ∫ a in k ∩ toMeasurable μ s₀, f x a ∂μ) u x := by
      apply hs _ inter_subset_left (hk.measurableSet.inter (measurableSet_toMeasurable _ _))
      apply ((measure_mono inter_subset_right).trans_lt ?_).ne
      rw [measure_toMeasurable]
      exact mus₀.lt_top
    convert this using 3
    exact (Measure.restrict_inter_toMeasurable mus₀ hk.measurableSet hs₀).symm
  apply hk.induction_on
    (p := fun s₀ ↦ ∃ s, k ∩ s₀ ⊆ s ∧ s ⊆ k ∧ MeasurableSet s ∧ ∀ t ⊆ s, MeasurableSet t →
      μ t ≠ ⊤ → ContDiffWithinAt 𝕜 m (fun x ↦ ∫ a in t, f x a ∂μ) u x)
  · simp only [inter_empty, empty_subset, true_and]
    exact ⟨∅, by simpa using contDiffWithinAt_const⟩
  · grind
  ·
    rintro s s' ⟨t, kt, tk, tmeas, ht⟩ ⟨t', kt', t'k, t'meas, ht'⟩
    refine ⟨t ∪ t', by grind, by grind, tmeas.union t'meas, fun v hv vmeas muv ↦ ?_⟩
    let v₁ := v ∩ t
    let v₂ := v \ v₁
    have v₁meas : MeasurableSet v₁ := vmeas.inter tmeas
    have v₂meas : MeasurableSet v₂ := vmeas.diff v₁meas
    have muv₁ : μ v₁ ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt muv.lt_top).ne
    have muv₂ : μ v₂ ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt muv.lt_top).ne
    have : ContDiffWithinAt 𝕜 m (fun x ↦ ∫ a in v₁, f x a ∂μ + ∫ a in v₂, f x a ∂μ) u x :=
      (ht v₁ inter_subset_right v₁meas muv₁).add (ht' v₂ (by grind) v₂meas muv₂)
    apply this.congr_of_mem (fun y hy ↦ ?_) hx
    rw [show v = v₁ ∪ v₂ by grind, setIntegral_union disjoint_sdiff_left.symm v₂meas]
    · exact (hf.continuousOn.uncurry_left _ hy).integrableOn_of_subset_isCompact
        hk v₁meas (inter_subset_right.trans tk) muv₁
    · exact (hf.continuousOn.uncurry_left _ hy).integrableOn_of_subset_isCompact
        hk v₂meas (by grind only [= subset_def, = Set.mem_sdiff, = mem_union]) muv₂
  intro y hy
  obtain ⟨v, v_mem, p, hp⟩ : ∃ v ∈ 𝓝[insert (x, y) (u ×ˢ k)] (x, y), ∃ p,
    HasFTaylorSeriesUpToOn m (Function.uncurry f) p v := hf (x, y) ⟨hx, hy⟩ m hm
  obtain ⟨u', u'_mem, k', k'_mem, u'_open,  k'meas, k'k, hk'v, hk'_bound⟩ :
      ∃ u' ∈ 𝓝 x, ∃ k' ∈ 𝓝[k] y, IsOpen u' ∧ MeasurableSet k' ∧ k' ⊆ k ∧ u' ×ˢ k' ⊆ v
      ∧ ∀ N ≤ m, ∀ z ∈ u' ×ˢ k', ‖p z N‖ < 1 + ‖p (x, y) N‖ := by
    rw [show insert (x, y) (u ×ˢ k) = u ×ˢ k from insert_eq_of_mem (by exact ⟨hx, hy⟩)] at v_mem
    let v'' := ⋂ N ∈ Finset.Iic m, {z | ‖p z N‖ < 1 + ‖p (x, y) N‖}
    have : v'' ∈ 𝓝[u ×ˢ k] (x, y) := by
      apply (Filter.biInter_finset_mem _).2 (fun i hi ↦ ?_)
      apply nhdsWithin_le_of_mem v_mem
      have xyv : (x, y) ∈ v := mem_of_mem_nhdsWithin (by exact ⟨hx, hy⟩) v_mem
      have : ContinuousWithinAt (fun z ↦ ‖p z i‖) v (x, y) :=
        (hp.cont i (by simpa using hi) (x, y) xyv).norm
      exact this.preimage_mem_nhdsWithin (Iio_mem_nhds (by linarith))
    have v'_mem : v ∩ v'' ∈ 𝓝[u ×ˢ k] (x, y) := by
      apply Filter.inter_mem v_mem this
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff, IsOpen.nhdsWithin_eq hu hx] at v'_mem
    rcases v'_mem with ⟨u', u'_mem, t', t'_mem, ht'⟩
    rw [mem_nhdsWithin] at t'_mem
    rcases t'_mem with ⟨t'', t''_open, t''_mem, ht''⟩
    rcases _root_.mem_nhds_iff.1 u'_mem with ⟨u'', hu'', u''_open, xu''⟩
    refine ⟨u'', u''_open.mem_nhds xu'', t'' ∩ k, ?_, u''_open,
      t''_open.measurableSet.inter hk.measurableSet, inter_subset_right, ?_, ?_⟩
    · rw [inter_comm]
      exact inter_mem_nhdsWithin _ (t''_open.mem_nhds t''_mem)
    · exact Subset.trans (by gcongr) (ht'.trans inter_subset_left)
    · intro i hi z z_mem
      have : z ∈ v'' := by
        have : u'' ×ˢ (t'' ∩ k) ⊆ v'' := Subset.trans (by gcongr) (ht'.trans inter_subset_right)
        exact this z_mem
      simp only [Finset.mem_Iic, mem_iInter, mem_ofPred_eq, v''] at this
      exact this i hi
  refine ⟨k', k'_mem, k', inter_subset_right, k'k, k'meas, fun t tk' tmeas hmut ↦ ?_⟩
  have : HasFTaylorSeriesUpToOn m (fun x ↦ ∫ a in t, f x a ∂μ)
      (fun x i ↦ ∫ a in t, (p (x, a) i).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl 𝕜 H H') ∂μ) u' := by
    apply hasFTaylorSeriesUpToOn_setIntegral_of_le_const u'_open
      (hk.isSeparable.mono (tk'.trans k'k)) tmeas hmut (hp.mono (by grind))
        (C := fun i ↦ 1 + ‖p (x, y) i‖)
    intro x' hx' a ha i hi
    exact (hk'_bound i (mod_cast hi) (x', a) ⟨hx', tk' ha⟩).le
  apply ContDiffWithinAt.mono_of_mem_nhdsWithin ?_ (nhdsWithin_le_nhds u'_mem)
  exact contDiffWithinAt_nat.2 ⟨u', nhdsWithin_le_nhds u'_mem, _, this⟩
lemma ContDiff.parametric_integral {μ : Measure H'} {f : H → H' → E}
    {k s₀ : Set H'} (hk : IsCompact k) (hs₀ : s₀ ⊆ k) (mus₀ : μ s₀ ≠ ⊤) {n : ℕ∞}
    (hf : ContDiff 𝕜 n f.uncurry) :
    ContDiff 𝕜 n (fun x ↦ ∫ a in s₀, f x a ∂μ) :=
  contDiffOn_univ.1 <| hf.contDiffOn.parametric_integral isOpen_univ hk hs₀ mus₀
open scoped Interval
namespace intervalIntegral
variable {μ : Measure ℝ}
theorem hasFDerivAt_integral_of_contDiffOn [IsLocallyFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ → E} {x₀ : H} {u : Set H} (hu : u ∈ 𝓝 x₀) {a b : ℝ}
    (hF : ContDiffOn ℝ 1 f.uncurry (u ×ˢ [[a, b]])) :
    HasFDerivAt (fun x => ∫ t in a..b, f x t ∂μ)
      (∫ t in a..b, fderiv ℝ (fun x ↦ f x t) x₀ ∂μ) x₀ := by
  wlog hab : a < b with h
  · obtain hab | hab := lt_or_eq_of_le <| le_of_not_gt hab
    · simp only [integral_symm b a]
      exact (h hu (μ := μ) (uIcc_comm a b ▸ hF) hab).neg
    · simp [hab, hasFDerivAt_const]
  simp_rw [integral_of_le hab.le, ← uIoc_of_le hab.le]
  apply _root_.hasFDerivAt_integral_of_contDiffOn hu isCompact_uIcc ?_ uIoc_subset_uIcc hF
  exact ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne

end intervalIntegral
lemma ContDiffOn.parametric_intervalIntegral {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ → E} {u : Set H} (hu : IsOpen u) {a b : ℝ} {n : ℕ∞}
    (hf : ContDiffOn ℝ n f.uncurry (u ×ˢ [[a, b]])) :
    ContDiffOn ℝ n (fun x ↦ ∫ t in a..b, f x t ∂μ) u := by
  wlog hab : a < b with h
  · obtain hab | hab := lt_or_eq_of_le <| le_of_not_gt hab
    · simp_rw [intervalIntegral.integral_symm b a]
      exact (h hu (uIcc_comm a b ▸ hf) hab).neg
    · simp [hab, contDiffOn_const]
  simp_rw [intervalIntegral.integral_of_le hab.le]
  apply hf.parametric_integral hu isCompact_Icc
  · simpa [hab.le] using Ioc_subset_Icc_self
  · exact ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
lemma ContDiff.parametric_intervalIntegral {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H × ℝ → E} {a b : ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x ↦ ∫ t in a..b, f (x, t) ∂μ) :=
  contDiffOn_univ.1 <| hf.contDiffOn.parametric_intervalIntegral isOpen_univ
end
@[simp] theorem omaVec32 {α : Type*} (a : α) (v : Fin 2 → α) : Matrix.vecCons a v (2 : Fin 3) = v 1 := rfl
@[simp] theorem omaVec42 {α : Type*} (a : α) (v : Fin 3 → α) : Matrix.vecCons a v (2 : Fin 4) = v 1 := rfl
@[simp] theorem omaVec43 {α : Type*} (a : α) (v : Fin 3 → α) : Matrix.vecCons a v (3 : Fin 4) = v 2 := rfl
@[simp] theorem omaVec52 {α : Type*} (a : α) (v : Fin 4 → α) : Matrix.vecCons a v (2 : Fin 5) = v 1 := rfl
@[simp] theorem omaVec53 {α : Type*} (a : α) (v : Fin 4 → α) : Matrix.vecCons a v (3 : Fin 5) = v 2 := rfl
@[simp] theorem omaVec54 {α : Type*} (a : α) (v : Fin 4 → α) : Matrix.vecCons a v (4 : Fin 5) = v 3 := rfl
theorem omaFour (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    (-1 : ℝ) ^ (0 : ℕ) * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1 : ℝ) ^ (1 : ℕ) * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1 : ℝ) ^ (2 : ℕ) * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1 : ℝ) ^ (3 : ℕ) * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  rfl

end
section
namespace Submission.Lib.MeridianLinks.PlaneMeridians
open Set Complex Polynomial
open scoped Polynomial
noncomputable section
def regular : Set ℂ := {z | z ≠ 1 ∧ z ≠ -1}
abbrev Base := ↥regular
def origin : Base := ⟨0, by norm_num [regular]⟩
private def T : ℂ[X] := 4 * X ^ 3 - 3 * X
private def cubic (z : ℂ) := 4 * z^3 - 3*z
private theorem eval_T (z : ℂ) : T.eval z = cubic z := by simp [T, cubic]
private theorem cubic_cover : IsCoveringMapOn cubic regular := by
  have h := T.isCoveringMapOn_eval
  rw [funext eval_T] at h
  apply h.mono
  rintro z ⟨h₁, h₂⟩ ⟨w, hw, rfl⟩
  have hw' : (12 : ℂ) * w^2 - 3 = 0 := by
    simp [T, pow_succ] at hw
    linear_combination hw
  have hp : (2*w-1)*(2*w+1) = 0 := by linear_combination (1/3 : ℂ) * hw'
  rcases mul_eq_zero.mp hp with hp | hp
  · apply h₂
    have : w = 1/2 := by linear_combination hp/2
    norm_num [cubic, this]
  · apply h₁
    have : w = -(1/2) := by linear_combination hp/2
    norm_num [cubic, this]
private abbrev Cover := ↥(cubic ⁻¹' regular)
private def proj : Cover → Base := MapsTo.restrict cubic _ _ (fun _ h ↦ h)
private theorem covering : IsCoveringMap proj := cubic_cover.isCoveringMap_restrictPreimage
private abbrev P : ℂ := (Real.pi : ℂ)
private def angle (t : unitInterval) : ℂ :=
  (1 - 2 * (t : ℝ)) * P / 2 + (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * I
private theorem angle_cont : Continuous angle := by unfold angle; fun_prop
private theorem angle_zero : angle 0 = P / 2 := by simp [angle]
private theorem angle_one : angle 1 = -(P / 2) := by norm_num [angle]; ring
private theorem cos_half : Complex.cos (P / 2) = 0 := Complex.cos_pi_div_two
private theorem angle_regular (t : unitInterval) : Complex.cos (angle t) ∈ regular := by
  by_cases h0 : t = 0
  · subst t; rw [angle_zero, cos_half]; exact origin.2
  by_cases h1 : t = 1
  · subst t; rw [angle_one, Complex.cos_neg, cos_half]; exact origin.2
  have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun e ↦ h0 (Subtype.ext e.symm))
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ h1 (Subtype.ext e))
  have hIm : (angle t).im ≠ 0 := by
    have im : (angle t).im = (t : ℝ) * (1 - (t : ℝ)) := by
      simp [angle, div_ofNat_im, mul_re, mul_im]
    rw [im]; exact (mul_pos ht₀ (sub_pos.mpr ht₁)).ne'
  constructor
  · intro h; obtain ⟨k, hk⟩ := Complex.cos_eq_one_iff.mp h
    apply hIm; rw [← hk]; simp
  · intro h; obtain ⟨k, hk⟩ := Complex.cos_eq_neg_one_iff.mp h
    apply hIm; rw [← hk]; simp
private def turn (s : Bool) (t : unitInterval) := if s then P - angle t else angle t
private theorem turn_cont (s) : Continuous (turn s) := by
  cases s
  · exact angle_cont
  · exact continuous_const.sub angle_cont
private theorem turn_zero (s) : turn s 0 = P/2  := by
  cases s
  · exact angle_zero
  · change P - angle 0 = _
    rw [angle_zero]; ring
private theorem turn_regular (s) (t) : Complex.cos (turn s t) ∈ regular := by
  cases s with
  | false => exact angle_regular t
  | true =>
    rw [show turn true t = P - angle t from rfl, Complex.cos_pi_sub]
    obtain ⟨h₁, h₂⟩ := angle_regular t
    exact ⟨fun h ↦ h₂ (neg_eq_iff_eq_neg.mp h), fun h ↦ h₁ (neg_inj.mp h)⟩
def meridian (s : Bool) : Path origin origin where
  toFun t := ⟨_, turn_regular s t⟩
  continuous_toFun := (Complex.continuous_cos.comp (turn_cont s)).subtype_mk _
  source' := by
    apply Subtype.ext
    change Complex.cos (turn s 0) = 0
    rw [turn_zero, cos_half]
  target' := by
    apply Subtype.ext
    change Complex.cos (turn s 1) = 0
    cases s
    · change Complex.cos (angle 1) = 0
      rw [angle_one, Complex.cos_neg, cos_half]
    · change Complex.cos (P - angle 1) = 0
      rw [Complex.cos_pi_sub, angle_one, Complex.cos_neg, cos_half, neg_zero]
private def root (z : ℂ) (k : ℤ) : ℂ := Complex.cos ((z + (k : ℂ) * (2*P)) / 3)
private theorem cubic_root (z : ℂ) (k : ℤ) : cubic (root z k) = Complex.cos z := by
  rw [cubic, root, ← Complex.cos_three_mul, show 3 * ((z + (k : ℂ) * (2*P))/3) = z + (k : ℂ) * (2*P) by ring]
  exact Complex.cos_add_int_mul_two_pi z k
private def sheet (k : ℤ) : proj ⁻¹' {origin} :=
  ⟨⟨root (P/2) k, by rw [mem_preimage, cubic_root, cos_half]; exact origin.2⟩,
    Subtype.ext ((cubic_root _ _).trans cos_half)⟩
private def lift (s : Bool) (k : ℤ) : C(unitInterval, Cover) where
  toFun t := ⟨root (turn s t) k, by rw [mem_preimage, cubic_root]; exact turn_regular s t⟩
  continuous_toFun := (Complex.continuous_cos.comp (((turn_cont s).add continuous_const).div_const _)).subtype_mk _
private def flipSheet (s : Bool) (k : ℤ) : ℤ := if s then -(k+1) else -k
private theorem root_end (s : Bool) (k : ℤ) :
    root (turn s 1) k = root (P/2) (flipSheet s k) := by
  cases s <;> unfold root turn flipSheet <;> simp only [angle_one, Bool.false_eq_true,
    ite_false, ite_true, Int.cast_neg, Int.cast_add, Int.cast_one] <;>
    rw [← Complex.cos_neg ((P / 2 + _)/3)] <;> congr 1 <;> ring
private theorem monodromy (s : Bool) (k : ℤ) :
    covering.monodromy (.mk (meridian s)) (sheet k) = sheet (flipSheet s k) := by
  apply Subtype.ext
  rw [covering.monodromy_eq_apply_one (Γ := lift s k)
    (show proj ∘ (lift s k) = meridian s from funext fun t ↦ Subtype.ext (cubic_root _ _))
    (show lift s k 0 = (sheet k).1 from Subtype.ext (congrArg (root · k) (turn_zero s)))]
  exact Subtype.ext (root_end _ _)
private theorem distinct_sheets : sheet (-1) ≠ sheet 1 := by
  intro h
  have he := congrArg (fun e : proj ⁻¹' {origin} ↦ (e.val.val : ℂ)) h
  change root (P/2) (-1) = root (P/2) 1 at he
  have h₁ : root (P/2) (-1) = 0 := by
    unfold root
    rw [show (P/2 + ((-1 : ℤ) : ℂ) * (2*P)) / 3 = -(P/2) by push_cast; ring,
      Complex.cos_neg, cos_half]
  have h₂ : root (P/2) 1 = -Complex.cos ((Real.pi / 6 : ℝ) : ℂ) := by
    unfold root
    rw [show (P/2 + ((1 : ℤ) : ℂ) * (2*P)) / 3 = P - ((Real.pi/6 : ℝ) : ℂ) by
      push_cast; ring, Complex.cos_pi_sub]
  rw [h₁, h₂, ← Complex.ofReal_cos, Real.cos_pi_div_six] at he
  have hn : (0 : ℝ) = -(Real.sqrt 3 / 2) := by exact_mod_cast he
  have hp : 0 < Real.sqrt 3 := by positivity
  linarith
theorem meridians_do_not_commute :
    ¬ ((meridian false).trans (meridian true)).Homotopic ((meridian true).trans (meridian false)) := by
  intro h
  have he := congrArg (fun q ↦ covering.monodromy q (sheet 0)) (Path.Homotopic.Quotient.eq.mpr h)
  simp only [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply, monodromy] at he
  exact distinct_sheets he
def commutator : Path origin origin :=
  ((meridian false).trans (meridian true)).trans ((meridian true).trans (meridian false)).symm
theorem commutator_nontrivial : ¬ commutator.Homotopic (Path.refl origin) := by
  intro h
  let a := (meridian false).trans (meridian true)
  let b := (meridian true).trans (meridian false)
  have he := (Path.Homotopic.Quotient.eq.mpr h)
  change Path.Homotopic.Quotient.mk (a.trans b.symm) = _ at he
  have hf := congrArg (fun q ↦ q.trans (Path.Homotopic.Quotient.mk b)) he
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans] at hf
  exact meridians_do_not_commute (Path.Homotopic.Quotient.eq.mp hf)
def kept (s : Bool) : ℂ := if s then 1 else -1
def fill (s : Bool) : C(Base, {z : ℂ // z ≠ kept s}) :=
  ⟨fun z ↦ ⟨z.val, by cases s; exact z.prop.2; exact z.prop.1⟩, continuous_subtype_val.subtype_mk _⟩
private theorem meridian_re_nonneg (t : unitInterval) : 0 ≤ (Complex.cos (angle t)).re := by
  have hr : (angle t).re = (1-2*(t : ℝ)) * Real.pi / 2 := by
    simp [angle, Complex.mul_re, Complex.mul_im, div_ofNat_re]
  have hcos : 0 ≤ Real.cos (angle t).re := by
    apply Real.cos_nonneg_of_mem_Icc
    rw [hr]
    constructor <;> nlinarith [mul_nonneg t.2.1 Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr t.2.2) Real.pi_pos.le]
  rw [Complex.cos_eq]
  simpa [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh,
    Complex.mul_re, Complex.mul_im] using mul_nonneg hcos (Real.cosh_pos (angle t).im).le
private theorem scaled_avoids (s : Bool) (t : unitInterval) (r : ℝ) (hr : 0 ≤ r) :
    (r : ℂ) * (meridian s t).val ≠ kept s := by
  have h := mul_nonneg hr (meridian_re_nonneg t)
  intro he
  have h' := congrArg Complex.re he
  cases s
  · change ((r : ℂ) * Complex.cos (angle t)).re = (-1 : ℂ).re at h'
    simp at h'; linarith
  · change ((r : ℂ) * Complex.cos (P - angle t)).re = (1 : ℂ).re at h'
    rw [Complex.cos_pi_sub] at h'
    simp at h'; linarith
private theorem filled_meridian_null (s : Bool) :
    ((meridian s).map (fill s).continuous).Homotopic (Path.refl (fill s origin)) := by
  refine ⟨{ toFun := fun z ↦ ⟨_, scaled_avoids s z.2 (1 - (z.1 : ℝ)) (sub_nonneg.mpr z.1.2.2)⟩
            continuous_toFun := Continuous.subtype_mk ?_ _
            map_zero_left := fun t ↦ Subtype.ext (by
              change (((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (meridian s t).val) = (meridian s t).val
              simp)
            map_one_left := fun t ↦ Subtype.ext (by simp [fill, origin])
            prop' := ?_ }⟩
  · have hm : Continuous (fun z : unitInterval × unitInterval ↦ (meridian s z.2).val) :=
      continuous_subtype_val.comp ((meridian s).continuous.comp continuous_snd)
    fun_prop
  · intro u t ht
    rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl <;>
      apply Subtype.ext <;> simp [fill, origin]
    · exact Or.inr (congrArg Subtype.val (meridian s).source)
    · exact Or.inr (congrArg Subtype.val (meridian s).target)
theorem commutator_null_after_fill (s : Bool) :
    (commutator.map (fill s).continuous).Homotopic (Path.refl (fill s origin)) := by
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr (filled_meridian_null s)
  simp only [Path.Homotopic.Quotient.mk_refl] at h
  simp only [commutator, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.mk_symm]
  cases s <;> rw [h] <;> simp
end
end Submission.Lib.MeridianLinks.PlaneMeridians
end
section
namespace Submission.Lib.StaticSurgeryCoordinates
open Set Filter Topology
open scoped ContDiff Manifold
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
structure Motion (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  perm : ℝ → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun p : ℝ × V ↦ perm p.1 p.2)
  smooth_inv : ContDiff ℝ ∞ (fun p : ℝ × V ↦ (perm p.1).symm p.2)
def level (t : ℝ) := Real.smoothTransition (3*t-1)
theorem smooth_level : ContDiff ℝ ∞ level := by
  unfold level
  fun_prop
theorem level_mem (t : ℝ) : level t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem level_left {t : ℝ} (ht : t ≤ 1/3) : level t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem level_right {t : ℝ} (ht : 2/3 ≤ t) : level t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
def shear (A : Motion V) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) : (ℝ × V) ≃ₘ[ℝ] (ℝ × V) where
  toEquiv := (Equiv.refl ℝ).prodShear (fun h ↦ A.perm (c h))
  contMDiff_toFun := (contDiff_fst.prodMk
    (A.smooth.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk
    (A.smooth_inv.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))).contMDiff
variable (B L : Motion V)
def extension : (ℝ × V) ≃ₘ[ℝ] (ℝ × V) :=
  ((shear L level smooth_level).trans (shear B (fun _ ↦ 1) contDiff_const).symm).trans
    (shear B (fun h ↦ level (2-h)) (smooth_level.comp (contDiff_const.sub contDiff_id)))
theorem extension_apply (h : ℝ) (x : V) :
    extension B L (h,x) =
      (h,B.perm (level (2-h)) ((B.perm 1).symm (L.perm (level h) x))) := rfl
def cut : Equiv.Perm (ℝ × V) :=
  (Equiv.refl ℝ).prodShear (fun h ↦ if h ≤ 1/2 then Equiv.refl V else B.perm (level (2-h)))
theorem cut_apply (h : ℝ) (x : V) :
    cut B (h,x) = (h,(if h ≤ 1/2 then Equiv.refl V else B.perm (level (2-h))) x) := rfl
def sheet (K : Set V) : Set (ℝ × V) := Icc (1/3) (2/3) ×ˢ K
theorem agrees_off_sheet (start : L.perm 0 = Equiv.refl V) (finish : L.perm 1 = B.perm 1)
    {K : Set V} (fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x) :
    EqOn (extension B L) (cut B) (sheet K)ᶜ := by
  rintro ⟨h,x⟩ hx
  rw [cut_apply,extension_apply]
  by_cases hl : h ≤ 1/3
  · rw [level_left hl, level_right (by linarith : 2/3 ≤ 2-h), start,
      if_pos (by linarith : h ≤ 1/2),Equiv.apply_symm_apply]
  by_cases hh : 2/3 ≤ h
  · rw [level_right hh,finish,Equiv.symm_apply_apply,if_neg (by linarith : ¬h ≤ 1/2)]
  have hk : x ∉ K := fun he ↦ hx ⟨⟨(lt_of_not_ge hl).le,(lt_of_not_ge hh).le⟩,he⟩
  have hb : B.perm 1 x = x := finish ▸ fixed 1 (by simp) x hk
  rw [level_right (by linarith : 2/3 ≤ 2-h),Equiv.apply_symm_apply, fixed _ (level_mem _) _ hk]
  split_ifs <;> simp [hb]
theorem agrees_near (start : L.perm 0 = Equiv.refl V) (finish : L.perm 1 = B.perm 1)
    {K : Set V} (hK : IsClosed K) (fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x)
    {z : ℝ × V} (hz : z ∉ sheet K) : (extension B L : (ℝ × V) → ℝ × V) =ᶠ[𝓝 z] cut B := by
  filter_upwards [((isClosed_Icc.prod hK).isOpen_compl.eventually_mem hz)] with p hp
  exact agrees_off_sheet B L start finish fixed hp
theorem compact_support (start : L.perm 0 = Equiv.refl V) (hB₀ : B.perm 0 = Equiv.refl V)
    (finish : L.perm 1 = B.perm 1) {K : Set V}
    (hL : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, B.perm t x = x) :
    EqOn (extension B L) id (Icc (0:ℝ) 2 ×ˢ K)ᶜ := by
  rintro ⟨h,x⟩ hz
  rw [extension_apply]
  by_cases hx : x ∈ K
  · have hh : h < 0 ∨ 2 < h := by
      by_contra! hstrip
      exact hz ⟨hstrip,hx⟩
    rcases hh with hh | hh
    · rw [level_left (by linarith : h ≤ 1/3),start,level_right (by linarith : 2/3 ≤ 2-h),
        Equiv.apply_symm_apply]
      rfl
    · rw [level_right (by linarith : 2/3 ≤ h),finish,Equiv.symm_apply_apply,
        level_left (by linarith : 2-h ≤ 1/3),hB₀]
      rfl
  · rw [hL _ (level_mem _) _ hx,show (B.perm 1).symm x = x from
      (B.perm 1).symm_apply_eq.mpr (hB 1 (by simp) x hx).symm,hB _ (level_mem _) _ hx]
    rfl
section
variable {X Y : Type*}
theorem conjugate_eq (a : Equiv.Perm X) (e g : X ≃ Y) {P : Set X}
    (ha : ∀ x ∉ P, a x = x) (hg : EqOn g e P) :
    (e.symm.trans a).trans e = (g.symm.trans a).trans g := by
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  change e (a (e.symm (e x))) = g (a (g.symm (e x)))
  rw [e.symm_apply_apply]
  by_cases hx : x ∈ P
  · have hax : a x ∈ P := by
      by_contra h
      have he : a x = x := a.injective (ha (a x) h)
      exact h (he.symm ▸ hx)
    rw [← hg hx,g.symm_apply_apply,hg hax]
  · have hy : g.symm (e x) ∉ P := by
      intro hy
      have he : e x = e (g.symm (e x)) := (g.apply_symm_apply _).symm.trans (hg hy)
      exact hx (e.injective he ▸ hy)
    rw [ha x hx,ha _ hy,g.apply_symm_apply]
end
theorem conjugate_cut (start : L.perm 0 = Equiv.refl V) (finish : L.perm 1 = B.perm 1)
    {K : Set V} (fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x)
    {P : Set (ℝ × V)} (hP : Disjoint P (sheet K))
    (a : Equiv.Perm (ℝ × V)) (ha : ∀ x ∉ P, a x = x) :
    ((cut B).symm.trans a).trans (cut B) =
      ((extension B L).toEquiv.symm.trans a).trans (extension B L).toEquiv :=
  conjugate_eq a (cut B) (extension B L).toEquiv ha
    (fun _ hx ↦ agrees_off_sheet B L start finish fixed (Set.disjoint_left.mp hP hx))
end
end Submission.Lib.StaticSurgeryCoordinates
end
section
namespace Submission.Lib.SurgeryVertex
open Set Filter Metric MeasureTheory
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped ContDiff unitInterval ComplexConjugate Topology
noncomputable section
abbrev V := WithLp 2 (ℂ × ℝ)
abbrev Page := ℝ × V
abbrev Controls := ℝ × ℝ × ℝ
def wordCenter (t : I) : V := WithLp.toLp 2 ((commutator t).val, 0)
structure Push where
  r : ℝ
  R : ℝ
  positive : 0 < r
  small : r ≤ 1/4
  room : 1 + r < R
  move : I → Equiv.Perm V
  continuous : Continuous (fun z : I × V ↦ move z.1 z.2)
  continuous_inv : Continuous (fun z : I × V ↦ (move z.1).symm z.2)
  smooth : ∀ t, ContDiff ℝ ∞ (move t)
  smooth_inv : ∀ t, ContDiff ℝ ∞ (move t).symm
  start : move 0 = Equiv.refl V
  translate : ∀ t x, ‖x‖ ≤ r → move t x = wordCenter t + x
  exterior : ∀ t x, R-r ≤ ‖x‖ → move t x = x
  tunnels : ∀ t x a, a = 1 ∨ a = -1 → ‖x.fst-a‖ ≤ 2*r → move t x = x
def coords (p : I × I × I) : Controls := (p.1,p.2.1,p.2.2)
structure Stationary where
  push : Push
  perm : Controls → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun z : Controls × V ↦ perm z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : Controls × V ↦ (perm z.1).symm z.2)
  start : ∀ m b, perm (coords (m,b,0)) = Equiv.refl V
  finish : ∀ m b, perm (coords (m,b,1)) = push.move 1
  far : ∀ p x, push.R - push.r ≤ ‖x‖ → perm (coords p) x = x
  translates : ∀ p, ∃ a, ∀ x, ‖x‖ ≤ push.r → perm (coords p) x = a+x
  mark : ∀ b t x, ‖x‖ ≤ push.r → perm (coords (1,b,t)) x = x
  tunnel : ∀ (b : Bool) m t x, ‖x.fst-kept b‖ ≤ 2*push.r →
    perm (coords (m,if b then 1 else 0,t)) x = x
  common : ∀ b t x z, z = 1 ∨ z = -1 → ‖x.fst-z‖ ≤ 2*push.r →
    perm (coords (0,b,t)) x = x
namespace MovingCenter
private def bump : ContDiffBump (0 : ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
private def wide : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
private def denom (z : ℂ) := ‖z‖^2 + (bump z)^2
private def scale (z : ℂ) := 2 * bump z / denom z
private def horiz (z : ℂ) := scale z • z
private def height (z : ℂ) := (‖z‖^2 - (bump z)^2) / denom z
private def left (w : ℂ) := w+3
private def right (w : ℂ) := -conj (w-3)
private def offset (w : ℂ) := (2*Real.pi)*wide (w-3)
def cover (w : ℂ) : ℂ × ℝ :=
  ((offset w : ℂ) + horiz (left w) + horiz (right w), height (left w) + height (right w)-1)
def project (q : ℂ × ℝ) : V := WithLp.toLp 2 (Complex.exp (q.1*Complex.I),q.2)
def surface (w : ℂ) : V := project (cover w)
def mark : V := WithLp.toLp 2 (1,1)
def peg : V := WithLp.toLp 2 (1,0)
def unshifted (w : ℂ) : V :=
  project (horiz (left w)+horiz (right w), height (left w)+height (right w)-1)
def eraseWhisker (z : ℝ × ℂ) : V := (1-z.1) • surface z.2 + z.1 • unshifted z.2
private def foldReal (x : ℝ) := (2*Real.smoothTransition ((x+1)/2)-1)*x
private def fold (w : ℂ) : ℂ := ⟨foldReal w.re,w.im⟩
def erasePair (p : ℝ × ℂ) : V := unshifted (fold p.2 + ((8*p.1 : ℝ):ℂ))
def erasePeg (p : ℝ × ℂ) : V := project ((1-p.1) • cover p.2 + p.1 • ((0,1) : ℂ × ℝ))
def eraseTunnel (p : ℝ × ℂ) : V :=
  eraseWhisker (Real.smoothTransition (3*p.1),p.2) +
    (erasePair (Real.smoothTransition (3*p.1-2),p.2) - unshifted p.2)
def coordinate (p : ℝ × ℝ) : ℂ :=
  ((16*p.1-8 : ℝ) : ℂ) + ((16*p.2-8 : ℝ) : ℂ)*Complex.I
abbrev Q := (ℝ × ℝ) × ℝ
def fillingTrack (b : Bool) (q : Q) : V := (if b then eraseTunnel else erasePeg)
  (q.1.1,coordinate (q.1.2,q.2))
abbrev Params := ℝ × Q
def centers (z : Params) : V :=
  (1 - z.1) • fillingTrack false z.2 + z.1 • fillingTrack true z.2
end MovingCenter
structure Moving where
  r : ℝ
  positive : 0 < r
  small : r ≤ 1/8
  R : ℝ
  room : 2+r < R
  move : MovingCenter.Params → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun z : MovingCenter.Params × V ↦ move z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : MovingCenter.Params × V ↦ (move z.1).symm z.2)
  common : ∀ b s t, move (b,(0,s),t) = move (0,(0,s),t)
  trivial : ∀ b s t, move (b,(1,s),t) = Equiv.refl V
  start : ∀ b u s, move (b,(u,s),0) = Equiv.refl V
  seam : ∀ b u s t, s ≤ 1/8 ∨ 7/8 ≤ s → move (b,(u,s),t) = Equiv.refl V
  translate : ∀ (b u s t : I) v, ‖v‖ ≤ r →
    move (b,(u,s),t) (MovingCenter.mark+v) = MovingCenter.centers (b,(u,s),t) + v
  exterior : ∀ (b u s t : I) x, R-r ≤ ‖x‖ → move (b,(u,s),t) x = x
  tunnel : ∀ (u s t : I) x, ‖x.fst‖ ≤ 2*r → move (0,(u,s),t) x = x
  peg_fixed : ∀ (u s t : I) x, ‖x-MovingCenter.peg‖ ≤ 2*r → move (1,(u,s),t) x = x
inductive Leaf where
  | mark | peg | tunnel
  deriving DecidableEq
def Leaf.bits : Leaf → ℝ × ℝ
  | .mark => (1,0)
  | .peg => (0,1)
  | .tunnel => (0,0)
def radius (r : ℝ) : Leaf → ℝ
  | .mark => r/2
  | _ => r
def clearance (moving : Bool) (c : Leaf) (v : V) : ℝ :=
  match moving, c with
  | false, .mark => ‖v‖
  | false, .peg => ‖v.fst-1‖
  | false, .tunnel => ‖v.fst-(-1)‖
  | true, .mark => ‖v-MovingCenter.mark‖
  | true, .peg => ‖v-MovingCenter.peg‖
  | true, .tunnel => ‖v.fst‖
def slab (R : ℝ) : Set Page := Icc 0 1 ×ˢ closedBall 0 R
def body (moving : Bool) (r R : ℝ) : Set Page :=
  {p | p ∈ slab R ∧ ∀ c, radius r c ≤ clearance moving c p.2}
structure Flags (moving : Bool) (r R : ℝ) where
  mark : Page → ℝ
  peg : Page → ℝ
  smooth_mark : ContDiff ℝ ∞ mark
  smooth_peg : ContDiff ℝ ∞ peg
  compact_mark : HasCompactSupport mark
  compact_peg : HasCompactSupport peg
  separated : ∀ p, mark p = 0 ∨ peg p = 0
  germ : ∀ c p, p ∈ slab R → clearance moving c p.2 ≤ radius r c →
    (fun y ↦ (mark y,peg y)) =ᶠ[𝓝 p] fun _ ↦ c.bits
abbrev Stationary.Flags (S : Stationary) := SurgeryVertex.Flags false S.push.r S.push.R
abbrev Moving.Flags (M : Moving) := SurgeryVertex.Flags true M.r M.R
def Flags.controls {b r R} (F : Flags b r R) (p : Page) (c : Leaf) : ℝ × ℝ :=
  (1 - (1-F.mark p)*(1-c.bits.1), 1 - (1-F.peg p)*(1-c.bits.2))
def Stationary.position (S : Stationary) (F : S.Flags) (on : Bool) (p : Page) (c : Leaf) : V :=
  if on then
    let w := F.controls p c
    (S.perm (Real.smoothTransition w.1,Real.smoothTransition w.2,
      StaticSurgeryCoordinates.level p.1)).symm p.2
  else p.2
def Moving.position (M : Moving) (F : M.Flags) (t : ℝ) (p : Page) (c : Leaf) : V :=
  let w := F.controls p c
  let u := (1-Real.smoothTransition t) * Real.smoothTransition (2*w.1)
  let v := Real.smoothTransition t + (1-Real.smoothTransition t) * Real.smoothTransition (2*w.1-1)
  M.move (Real.smoothTransition w.2,(u,p.1),v) p.2
abbrev Local (n : ℕ) := Fin n → ℝ
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
def pagePoint (x : Local 4) : Page :=
  (x 3, WithLp.toLp 2 ((⟨x 0,x 1⟩ : ℂ),x 2))
def circle (z : ℂ) : Plane := NormedSpace.normalize (WithLp.toLp 2 ![z.re,z.im])
def sphere (v : V) : Space := NormedSpace.normalize (WithLp.toLp 2 ![v.fst.re,v.fst.im,v.snd])
def circleRow (u : Plane) : Plane →L[ℝ] ℝ :=
  (2*Real.pi)⁻¹ • (u 0 • EuclideanSpace.proj 1 - u 1 • EuclideanSpace.proj 0)
def sphereRows (v : Space) : Fin 2 → Space →L[ℝ] ℝ :=
  let e := fun i : Fin 3 ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  if v 0 ≠ 0 then ![e 1 - (v 1/v 0) • e 0, (4*Real.pi)⁻¹ • (v 0 • e 2 - v 2 • e 0)]
  else if v 1 ≠ 0 then ![e 2 - (v 2/v 1) • e 1, (4*Real.pi)⁻¹ • (v 1 • e 0)]
  else ![e 0, (4*Real.pi)⁻¹ • (v 2 • e 1)]
def pullCircle {n : ℕ} (c : Local n → Plane) (x : Local n) : Local n →L[ℝ] ℝ :=
  (circleRow (c x)).comp (fderiv ℝ c x)
def pullSphere {n : ℕ} (s : Local n → Space) (x : Local n) (i : Fin 2) : Local n →L[ℝ] ℝ :=
  (sphereRows (s x) i).comp (fderiv ℝ s x)
def rowDet {n : ℕ} (rows : Fin n → Local n →L[ℝ] ℝ) : ℝ :=
  (Matrix.of (fun i j ↦ rows i (Pi.basisFun ℝ (Fin n) j))).det
def Stationary.density (S : Stationary) (F : S.Flags) (on : Bool) (x : Local 4) : ℝ :=
  let point := fun c y ↦ S.position F on (pagePoint y) c
  let a := pullCircle (fun y ↦ circle ((point .tunnel y).fst - (-1))) x
  let b := pullCircle (fun y ↦ circle ((point .peg y).fst - 1)) x
  let v := pullSphere (fun y ↦ sphere (point .mark y)) x
  rowDet ![a,b,v 0,v 1]
def Stationary.moment (S : Stationary) (F : S.Flags) : ℝ :=
  let D := pagePoint ⁻¹' body false S.push.r S.push.R
  (∫ x in D, S.density F true x) - ∫ x in D, S.density F false x
def Moving.density (M : Moving) (F : M.Flags) (x : Local 5) : ℝ :=
  let point := fun c (y : Local 5) ↦ M.position F (y 0) (pagePoint (Fin.tail y)) c
  let a := pullCircle (fun y ↦ circle (point .tunnel y).fst) x
  let b := pullSphere (fun y ↦ sphere (point .peg y - MovingCenter.peg)) x
  let v := pullSphere (fun y ↦ sphere (point .mark y - MovingCenter.mark)) x
  rowDet ![a,b 0,b 1,v 0,v 1]
def Moving.moment (M : Moving) (F : M.Flags) : ℝ :=
  ∫ x in {y : Local 5 | y 0 ∈ Icc 0 1 ∧ pagePoint (Fin.tail y) ∈ body true M.r M.R}, M.density F x
end
end Submission.Lib.SurgeryVertex
end
section
open scoped ContDiff Topology NNReal
open Set Filter ContinuousLinearMap
namespace Submission.Lib.SmoothPerturbations
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem contDiffOn_rightInverse {s : Set E} {t : Set F} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) {f : E → F} {g : F → E}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContinuousOn g t) (hm : MapsTo g t s)
    (hinv : ∀ y ∈ t, f (g y) = y)
    (hd : ∀ x ∈ s, (fderivWithin ℝ f s x).IsInvertible) :
    ContDiffOn ℝ ∞ g t := by
  let D := fderivWithin ℝ f s
  have hD : ContDiffOn ℝ ∞ D s := ((contDiffOn_infty_iff_fderivWithin hs).mp hf).2
  have hder (y : F) (hy : y ∈ t) :
      HasFDerivWithinAt g (inverse (D (g y))) t y := by
    obtain ⟨A, hA⟩ := hd _ (hm hy)
    have ha : HasFDerivWithinAt f (A : E →L[ℝ] F) s (g y) := by
      rw [hA]
      exact (hf.differentiableOn (by simp) _ (hm hy)).hasFDerivWithinAt
    have h := HasFDerivWithinAt.of_local_left_inverse ((hg y hy).tendsto_nhdsWithin hm) ha hy
      (eventually_mem_nhdsWithin.mono (fun z hz ↦ hinv z hz))
    simpa only [D, ← hA, ContinuousLinearMap.inverse_equiv] using h
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ht]
    refine ⟨by simp, inverse ∘ D ∘ g, ?_, hder⟩
    intro y hy
    apply ContDiffAt.comp_contDiffWithinAt (g := inverse) (f := D ∘ g) y
      (hd _ (hm hy)).contDiffAt_map_inverse
    exact
      (hD.of_le (WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top))).comp ih hm y hy
section Families
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [Nontrivial E]
theorem exists_smoothPerturbation {s : Set P} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (u : P × E → E) (hf : ContDiffOn ℝ ∞ u (s ×ˢ univ))
    (hsmall : ∀ z ∈ s ×ˢ (univ : Set E), ‖fderivWithin ℝ u (s ×ˢ univ) z‖ ≤ 1/2) :
    ∃ e : P → Equiv.Perm E, (∀ b ∈ s, ∀ v, e b v = v + u (b, v)) ∧
      ContDiffOn ℝ ∞ (fun z : P × E ↦ (e z.1).symm z.2) (s ×ˢ univ) := by
  classical
  let T := s ×ˢ (univ : Set E)
  let i := ContinuousLinearMap.inr ℝ P E
  let Φ (z : P × E) := z + i (u z)
  have hT : UniqueDiffOn ℝ T := hu.prod uniqueDiffOn_univ
  have hLip : LipschitzOnWith (1/2) u T :=
    (hs.prod convex_univ).lipschitzOnWith_of_nnnorm_fderivWithin_le (hf.differentiableOn (by simp))
      (fun z hz ↦ (show ((‖fderivWithin ℝ u T z‖₊ : ℝ≥0) : ℝ) ≤ ((1/2 : ℝ≥0) : ℝ) by
        simpa using hsmall z hz))
  have happ (b : P) (hb : b ∈ s) : ApproximatesLinearOn (fun v ↦ v + u (b, v))
      ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) univ (1/2) := by
    intro v _ w _
    have h := (lipschitzOnWith_iff_norm_sub_le.mp hLip)
      (show (b, v) ∈ T from ⟨hb, trivial⟩) (show (b, w) ∈ T from ⟨hb, trivial⟩)
    change ‖(v + u (b,v)) - (w + u (b,w)) - (v - w)‖ ≤ _
    convert h using 1
    · congr 1
      abel
    · simp
  have hc : (1/2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    norm_num
  let e (b : P) : Equiv.Perm E :=
    if hb : b ∈ s then ((happ b hb).toHomeomorph _ (.inr hc)).toEquiv else Equiv.refl E
  have he (b : P) (hb : b ∈ s) (v : E) : e b v = v + u (b, v) := by
    unfold e
    rw [dif_pos hb]
    rfl
  let g (z : P × E) : P × E := (z.1, (e z.1).symm z.2)
  have hgT : MapsTo g T T := fun _ h ↦ ⟨h.1, trivial⟩
  have hinv (z : P × E) (hz : z ∈ T) : Φ (g z) = z := by
    ext1
    · exact add_zero _
    · change (e z.1).symm z.2 + u (z.1, (e z.1).symm z.2) = z.2
      rw [← he _ hz.1, Equiv.apply_symm_apply]
  have hΦ : ContDiffOn ℝ ∞ Φ T := contDiffOn_id.add (i.contDiff.contDiffOn.comp hf (mapsTo_univ _ _))
  have hA : ApproximatesLinearOn Φ ((ContinuousLinearEquiv.refl ℝ (P × E)) : _ →L[ℝ] _) T (1/2) := by
    intro x hx y hy
    change ‖(x + i (u x)) - (y + i (u y)) - (x - y)‖ ≤ _
    have heq : (x + i (u x)) - (y + i (u y)) - (x - y) = i (u x - u y) := by
      rw [map_sub]; abel
    rw [heq]
    simpa [i] using lipschitzOnWith_iff_norm_sub_le.mp hLip hx hy
  have hc' : (1/2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ (P × E)).symm : (P × E) →L[ℝ] (P × E))‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ (P × E)‖₊⁻¹
    norm_num
  have hAnti := hA.antilipschitz (.inr hc')
  have hg : ContinuousOn g T := by
    apply LipschitzOnWith.continuousOn
    intro x hx y hy
    have h := hAnti (⟨g x, hgT hx⟩ : T) ⟨g y, hgT hy⟩
    change edist (g x) (g y) ≤ _ * edist (Φ (g x)) (Φ (g y)) at h
    rwa [hinv x hx, hinv y hy] at h
  have hinvert (z : P × E) (hz : z ∈ T) : (fderivWithin ℝ Φ T z).IsInvertible := by
    let D := fderivWithin ℝ u T z
    have hD := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hF := (hasFDerivWithinAt_id z T).add (i.hasFDerivAt.comp_hasFDerivWithinAt z hD)
    have hbound : ‖i.comp D‖ < 1 := calc
      _ ≤ ‖i‖ * ‖D‖ := i.opNorm_comp_le D
      _ ≤ 1 * (1/2 : ℝ) := mul_le_mul (norm_inr_le_one ..) (hsmall z hz) (norm_nonneg _) zero_le_one
      _ < 1 := by norm_num
    have hunit : IsUnit (1 + i.comp D) := by
      simpa using isUnit_one_sub_of_norm_lt_one (x := -(i.comp D)) (by simpa using hbound)
    obtain ⟨U, hU⟩ := hunit
    refine ⟨ContinuousLinearEquiv.ofUnit U, ?_⟩
    erw [hF.fderivWithin (hT z hz)]
    exact hU
  exact ⟨e, he, contDiffOn_snd.comp
    (contDiffOn_rightInverse hT hT hΦ hg hgT hinv hinvert) (mapsTo_univ _ _)⟩
end Families
end Submission.Lib.SmoothPerturbations
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.BallMotion
open Set Function Metric
open scoped Manifold ContDiff unitInterval
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
structure Step (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) where
  perm : E → Equiv.Perm E
  smooth : ContDiff ℝ ∞ (fun z : E × E ↦ perm z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : E × E ↦ (perm z.1).symm z.2)
  zero : ∀ x, perm 0 x = x
  outside : ∀ d x, 2 * r ≤ ‖x‖ → perm d x = x
  size : ℝ
  size_pos : 0 < size
  inside : ∀ d x, ‖d‖ ≤ size → ‖x‖ ≤ r → perm d x = x + d
set_option maxHeartbeats 1200000 in
private theorem make_step {r : ℝ} (A B : ContDiffBump (0 : E)) (hAi : A.rIn = 1)
    (hBi : B.rIn = r) (hBo : B.rOut = 2*r) {δ : ℝ} (hδ : 0 < δ) (e : E → Equiv.Perm E)
    (he : ∀ b v, e b v = v + δ • ((A b * B v) • b))
    (hi : ContDiff ℝ ∞ (fun z : E × E ↦ (e z.1).symm z.2)) : Nonempty (Step E r) := by
  let d (v : E) := δ⁻¹ • v
  have hd : ContDiff ℝ ∞ d := contDiff_id.const_smul _
  have H (v x : E) : e (d v) x = x + δ • ((A (d v) * B x) • d v) := he (d v) x
  refine ⟨{ perm := fun v ↦ e (d v)
            smooth := ?_
            smooth_inv := ?_
            zero := ?_
            outside := ?_
            size := δ
            size_pos := hδ
            inside := ?_ }⟩
  · change ContDiff ℝ ∞ (fun z : E × E ↦ e (d z.1) z.2)
    simp_rw [H]
    exact contDiff_snd.add ((((A.contDiff.comp (hd.comp contDiff_fst)).mul
      (B.contDiff.comp contDiff_snd)).smul (hd.comp contDiff_fst)).const_smul δ)
  · exact hi.comp ((hd.comp contDiff_fst).prodMk contDiff_snd)
  · intro x
    rw [H]
    simp [d]
  · intro v x hx
    have hb : B x = 0 := B.zero_of_le_dist (by rw [dist_zero_right,hBo]; exact hx)
    simp [H, hb]
  · intro v x hv hx
    have hdv : ‖d v‖ ≤ 1 := by
      change ‖δ⁻¹ • v‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le, inv_mul_le_iff₀ hδ, mul_one]
      exact hv
    have hA : A (d v) = 1 := A.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hAi.symm ▸ hdv))
    have hB : B x = 1 := B.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hBi.symm ▸ hx))
    rw [H,hA,hB,mul_one,one_smul]
    exact congrArg (x + ·) (smul_inv_smul₀ hδ.ne' v)
private theorem bump_support (A B : ContDiffBump (0 : E)) :
    HasCompactSupport (fun z : E × E ↦ (A z.1 * B z.2) • z.1) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : E) A.rOut).prod (isCompact_closedBall (0 : E) B.rOut))
  intro z hz
  change (A z.1 * B z.2) • z.1 ≠ (0 : E) at hz
  constructor
  · by_contra h
    have hA := A.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr h)).le
    apply hz
    rw [hA,zero_mul,zero_smul]
  · by_contra h
    have hB := B.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr h)).le
    apply hz
    rw [hB,mul_zero,zero_smul]
set_option maxHeartbeats 800000 in
private theorem scale_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (u : E × E → E) (hu : ContDiff ℝ ∞ u) (hcomp : HasCompactSupport u) :
    ∃ (δ : ℝ) (e : E → Equiv.Perm E), 0 < δ ∧ (∀ b v, e b v = v + δ • u (b,v)) ∧
      ContDiff ℝ ∞ (fun z : E × E ↦ (e z.1).symm z.2) := by
  obtain ⟨C, hC⟩ := (hcomp.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let δ := (1/2 : ℝ) / D
  have hδ : 0 < δ := div_pos (by norm_num) hD
  have hsmall (z : E × E) (_ : z ∈ (univ : Set E) ×ˢ univ) :
      ‖fderivWithin ℝ (δ • u) ((univ : Set E) ×ˢ univ) z‖ ≤ 1/2 := by
    rw [univ_prod_univ, fderivWithin_univ,
      fderiv_const_smul (hu.differentiable (by simp) z)]
    apply (ContinuousLinearMap.opNorm_smul_le ..).trans
    rw [Real.norm_of_nonneg hδ.le]
    calc
      _ ≤ δ * D := mul_le_mul_of_nonneg_left ((hC z).trans (le_max_right _ _)) hδ.le
      _ = 1/2 := div_mul_cancel₀ _ hD.ne'
  obtain ⟨e, he, hi⟩ := Submission.Lib.SmoothPerturbations.exists_smoothPerturbation (P := E) (E := E)
    convex_univ uniqueDiffOn_univ (δ • u) (hu.const_smul δ).contDiffOn hsmall
  rw [univ_prod_univ,contDiffOn_univ] at hi
  exact ⟨δ,e,hδ,fun b v ↦ he b trivial v,hi⟩
private theorem step_bumps {r : ℝ} (A B : ContDiffBump (0 : E))
    (ha : A.rIn = 1) (hb : B.rIn = r) (hc : B.rOut = 2*r) : Nonempty (Step E r) := by
  let u (z : E × E) := (A z.1 * B z.2) • z.1
  have hu : ContDiff ℝ ∞ u :=
    ((A.contDiff.comp contDiff_fst).mul (B.contDiff.comp contDiff_snd)).smul contDiff_fst
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ,e,hδ,he,hi⟩ := scale_perturbation u hu (bump_support A B)
  exact make_step A B ha hb hc hδ e he hi
theorem exists_step {r : ℝ} (hr : 0 < r) : Nonempty (Step E r) :=
  step_bumps (E := E) ⟨1,2,by norm_num,by norm_num⟩ ⟨r,2*r,hr,by linarith⟩ rfl rfl rfl
end
end Submission.Obl.Surgery__movingMeridianMoment.BallMotion
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.BallMotion
open Set Metric
open scoped ContDiff unitInterval
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
namespace Step
variable (S : Step E r)
def atCenter (a d : E) : Equiv.Perm E where
  toFun x := a + S.perm d (x - a)
  invFun x := a + (S.perm d).symm (x - a)
  left_inv x := by simp
  right_inv x := by simp
def transport (c : ℕ → E) : ℕ → Equiv.Perm E
  | 0 => Equiv.refl E
  | n+1 => (transport c n).trans (S.atCenter (c n) (c (n+1) - c n))
theorem translate_ball (c : ℕ → E) (h : ∀ i, ‖c (i+1) - c i‖ ≤ S.size)
    (n : ℕ) (v : E) (hv : ‖v‖ ≤ r) :
    S.transport c n (c 0 + v) = c n + v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change c n + S.perm _ (S.transport c n (c 0 + v) - c n) = _
    rw [ih, add_sub_cancel_left, S.inside _ _ (h n) hv]
    abel
theorem fixed_outside (c : ℕ → E) (x : E) (h : ∀ i, 2*r ≤ ‖x - c i‖)
    (n : ℕ) : S.transport c n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change c n + S.perm _ (S.transport c n x - c n) = x
    rw [ih, S.outside _ _ (h n)]
    abel
theorem transport_const (a : E) (n : ℕ) : S.transport (fun _ ↦ a) n = Equiv.refl E := by
  ext x
  induction n with
  | zero => rfl
  | succ n ih =>
    change a + S.perm (a - a) (S.transport (fun _ ↦ a) n x - a) = x
    rw [sub_self, S.zero, ih]
    change a + (x - a) = x
    abel
theorem continuous_apply {Z : Type*} [TopologicalSpace Z] (c : ℕ → Z → E)
    (hc : ∀ i, Continuous (c i)) (n : ℕ) {x : Z → E} (hx : Continuous x) :
    Continuous fun z ↦ S.transport (fun i ↦ c i z) n (x z) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (hc n).add (S.smooth.continuous.comp
      (((hc (n+1)).sub (hc n)).prodMk (ih.sub (hc n))))
theorem continuous_symm_apply {Z : Type*} [TopologicalSpace Z] (c : ℕ → Z → E)
    (hc : ∀ i, Continuous (c i)) (n : ℕ) {x : Z → E} (hx : Continuous x) :
    Continuous fun z ↦ (S.transport (fun i ↦ c i z) n).symm (x z) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    exact ih ((hc n).add (S.smooth_inv.continuous.comp
      (((hc (n+1)).sub (hc n)).prodMk (hx.sub (hc n)))))
theorem contDiff_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℕ → Z → E) (hc : ∀ i, ContDiff ℝ ∞ (c i)) (n : ℕ)
    {x : Z → E} (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ fun z ↦ S.transport (fun i ↦ c i z) n (x z) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (hc n).add (S.smooth.comp (((hc (n+1)).sub (hc n)).prodMk (ih.sub (hc n))))
theorem contDiff_symm_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℕ → Z → E) (hc : ∀ i, ContDiff ℝ ∞ (c i)) (n : ℕ)
    {x : Z → E} (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ fun z ↦ (S.transport (fun i ↦ c i z) n).symm (x z) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    exact ih ((hc n).add (S.smooth_inv.comp
      (((hc (n+1)).sub (hc n)).prodMk (hx.sub (hc n)))))
end Step
structure Lift {P : Type*} [TopologicalSpace P] (c : P × I → E) (r : ℝ) where
  move : P × I → Equiv.Perm E
  continuous : Continuous (fun z : (P × I) × E ↦ move z.1 z.2)
  continuous_inv : Continuous (fun z : (P × I) × E ↦ (move z.1).symm z.2)
  smooth : ∀ u, ContDiff ℝ ∞ (move u)
  smooth_inv : ∀ u, ContDiff ℝ ∞ (move u).symm
  start : ∀ p, move (p, 0) = Equiv.refl E
  translate : ∀ p t v, ‖v‖ ≤ r → move (p,t) (c (p,0) + v) = c (p,t) + v
  outside : ∀ p t x, (∀ s, 2*r ≤ ‖x - c (p,s)‖) → move (p,t) x = x
  subdivision : ∃ (S : Step E r) (a : ℕ → I) (N : ℕ),
    (∀ u : P × I, move u = S.transport (fun i ↦ c (u.1, u.2 * a i)) N) ∧
    a 0 = 0 ∧ a N = 1 ∧ ∀ (u : P × I) i,
      ‖c (u.1,u.2 * a (i+1)) - c (u.1,u.2 * a i)‖ ≤ S.size / 2
  stationary : ∀ p, (∀ s, c (p,s) = c (p,0)) → ∀ t, move (p,t) = Equiv.refl E
namespace Lift
variable {P : Type*} [TopologicalSpace P] {c : P × I → E} (F : Lift c r)
theorem congr_track {p q : P} (h : ∀ s, c (p,s) = c (q,s)) (t : I) :
    F.move (p,t) = F.move (q,t) := by
  obtain ⟨S,a,N,eq,-⟩ := F.subdivision
  simp only [eq, h]
theorem smooth_family {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (b : Z → P × I) (hb : ∀ s, ContDiff ℝ ∞ fun z ↦ c ((b z).1,(b z).2 * s))
    {x : Z → E} (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun z ↦ F.move (b z) (x z)) ∧
    ContDiff ℝ ∞ (fun z ↦ (F.move (b z)).symm (x z)) := by
  obtain ⟨S,a,N,eq,-⟩ := F.subdivision
  simp only [eq]
  exact ⟨S.contDiff_apply _ (fun i ↦ hb (a i)) N hx,
    S.contDiff_symm_apply _ (fun i ↦ hb (a i)) N hx⟩
end Lift
theorem exists_lift {P E : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {c : P × I → E} (hc : Continuous c) (hr : 0 < r) : Nonempty (Lift c r) := by
  obtain ⟨S⟩ := exists_step (E := E) hr
  let g : C(I,C(P,E)) := (⟨c ∘ Prod.swap, hc.comp continuous_swap⟩ : C(I × P,E)).curry
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) _ (half_pos S.size_pos)
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  let a : ℕ → I := Set.Icc.addNSMul zero_le_one d
  have h0 : a 0 = 0 := Subtype.ext (Set.Icc.addNSMul_zero zero_le_one)
  obtain ⟨N, hN'⟩ := Set.Icc.addNSMul_eq_right (zero_le_one : (0 : ℝ) ≤ 1) hd
  have hN : a N = 1 := Subtype.ext (hN' N le_rfl)
  let nodes (u : P × I) (i : ℕ) := c (u.1, u.2 * a i)
  have hnodes (i : ℕ) : Continuous (fun u ↦ nodes u i) :=
    hc.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
  have steps (u : P × I) (i : ℕ) : ‖nodes u (i+1) - nodes u i‖ ≤ S.size / 2 := by
    rw [← dist_eq_norm]
    apply (ContinuousMap.dist_apply_le_dist (f := g (u.2 * a (i+1))) (g := g (u.2 * a i)) u.1).trans
    apply le_of_lt (hclose ?_)
    change |(u.2 : ℝ) * (a (i+1) : ℝ) - (u.2 : ℝ) * (a i : ℝ)| < δ
    rw [← mul_sub, abs_mul, abs_of_nonneg u.2.2.1]
    have ha : |(a (i+1) : ℝ) - (a i : ℝ)| ≤ d :=
      Set.Icc.abs_sub_addNSMul_le zero_le_one hd.le i
        ⟨Set.Icc.monotone_addNSMul zero_le_one hd.le (Nat.le_succ i), le_rfl⟩
    calc
      _ ≤ 1 * |(a (i+1) : ℝ) - (a i : ℝ)| := mul_le_mul_of_nonneg_right u.2.2.2 (abs_nonneg _)
      _ ≤ d := by simpa only [one_mul] using ha
      _ < δ := half_lt_self hδ
  refine ⟨{ move := fun u ↦ S.transport (nodes u) N
            continuous := S.continuous_apply _ (fun i ↦ (hnodes i).comp continuous_fst) N continuous_snd
            continuous_inv := S.continuous_symm_apply _ (fun i ↦ (hnodes i).comp continuous_fst) N continuous_snd
            smooth := fun u ↦ S.contDiff_apply (fun i (_ : E) ↦ nodes u i) (fun _ ↦ contDiff_const) N contDiff_id
            smooth_inv := fun u ↦ S.contDiff_symm_apply (fun i (_ : E) ↦ nodes u i) (fun _ ↦ contDiff_const) N contDiff_id
            start := ?_
            translate := ?_
            outside := ?_
            subdivision := ⟨S,a,N,fun _ ↦ rfl,h0,hN,steps⟩
            stationary := ?_ }⟩
  · intro p
    simp [nodes, S.transport_const]
  · intro p t v hv
    simpa [nodes, h0, hN] using S.translate_ball (nodes (p,t))
      (fun i ↦ (steps (p,t) i).trans (half_le_self S.size_pos.le)) N v hv
  · intro p t x hx
    exact S.fixed_outside _ x (fun i ↦ hx (t * a i)) N
  · intro p hp t
    simp only [nodes, hp]
    exact S.transport_const _ _
end
end Submission.Obl.Surgery__movingMeridianMoment.BallMotion
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIISurface
open Set Metric Filter Topology
open scoped ContDiff unitInterval ComplexConjugate
noncomputable section
abbrev V := WithLp 2 (ℂ × ℝ)
def bump : ContDiffBump (0 : ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
private def wide : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
private theorem bump_zero : bump 0 = 1 :=
  bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by norm_num [bump]))
def denom (z : ℂ) := ‖z‖^2 + (bump z)^2
theorem denom_pos (z : ℂ) : 0 < denom z := by
  by_cases hz : z = 0
  · subst z; simp [denom,bump_zero]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hz)) (sq_nonneg _)
def scale (z : ℂ) := 2 * bump z / denom z
def horiz (z : ℂ) := scale z • z
def height (z : ℂ) := (‖z‖^2 - (bump z)^2) / denom z
private theorem smooth_denom : ContDiff ℝ ∞ denom := (contDiff_norm_sq ℝ).add (bump.contDiff.pow 2)
private theorem smooth_scale : ContDiff ℝ ∞ scale :=
  (contDiff_const.mul bump.contDiff).div smooth_denom (fun z ↦ (denom_pos z).ne')
theorem smooth_horiz : ContDiff ℝ ∞ horiz := smooth_scale.smul contDiff_id
theorem smooth_height : ContDiff ℝ ∞ height :=
  ((contDiff_norm_sq ℝ).sub (bump.contDiff.pow 2)).div smooth_denom (fun z ↦ (denom_pos z).ne')
theorem on_sphere (z : ℂ) : ‖horiz z‖^2 + height z^2 = 1 := by
  have hd := (denom_pos z).ne'
  rw [horiz,norm_smul,Real.norm_eq_abs, mul_pow, sq_abs]
  unfold height scale
  field_simp [hd]
  unfold denom
  ring
theorem horiz_le (z : ℂ) : ‖horiz z‖ ≤ 1 := by
  nlinarith [on_sphere z, sq_nonneg (height z), norm_nonneg (horiz z)]
theorem north {z : ℂ} (hz : 1 ≤ ‖z‖) : horiz z = 0 ∧ height z = 1 := by
  have hb : bump z = 0 := bump.zero_of_le_dist (by rwa [dist_zero_right])
  have hd := (denom_pos z).ne'
  constructor
  · simp [horiz,scale,hb]
  · apply (div_eq_iff hd).mpr
    simp [denom,hb]
private theorem south : horiz 0 = 0 ∧ height 0 = -1 := by simp [horiz,height,denom,bump_zero]
private theorem zero_of_south {z : ℂ} (hh : horiz z = 0) (hv : height z < 0) : z = 0 := by
  rcases smul_eq_zero.mp hh with h | h
  · have hb : bump z = 0 := by
      rcases (div_eq_zero_iff.mp h) with h | h
      · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      · exact ((denom_pos z).ne' h).elim
    have hnon : 0 ≤ height z := by
      unfold height
      apply div_nonneg _ (denom_pos z).le
      simp [hb]
    exact (hv.not_ge hnon).elim
  · exact h
def left (w : ℂ) := w+3
def right (w : ℂ) := -conj (w-3)
private def offset (w : ℂ) := (2*Real.pi)*wide (w-3)
def cover (w : ℂ) : ℂ × ℝ :=
  ((offset w : ℂ) + horiz (left w) + horiz (right w), height (left w) + height (right w)-1)
theorem smooth_left : ContDiff ℝ ∞ left := contDiff_id.add contDiff_const
theorem smooth_right : ContDiff ℝ ∞ right :=
  (Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).neg
theorem smooth_cover : ContDiff ℝ ∞ cover := by
  have ho : ContDiff ℝ ∞ offset := contDiff_const.mul (wide.contDiff.comp (contDiff_id.sub contDiff_const))
  exact (((Complex.ofRealCLM.contDiff.comp ho).add (smooth_horiz.comp smooth_left)).add
    (smooth_horiz.comp smooth_right)).prodMk (((smooth_height.comp smooth_left).add
    (smooth_height.comp smooth_right)).sub contDiff_const)
theorem separation (w : ℂ) : 6 ≤ ‖left w‖ + ‖w-3‖ := by
  have h := norm_sub_le (left w) (w-3)
  rw [show left w-(w-3) = 6 by unfold left; ring] at h
  simpa using h
theorem norm_right (w : ℂ) : ‖right w‖ = ‖w-3‖ := by simp only [right,norm_neg,Complex.norm_conj]
theorem cover_left {w : ℂ} (hw : ‖left w‖ ≤ 1) : cover w = (horiz (left w),height (left w)) := by
  have h := separation w
  have hn := north (z := right w) (by rw [norm_right]; linarith)
  have ho : wide (w-3) = 0 := wide.zero_of_le_dist (by rw [dist_zero_right]; change 2 ≤ _; linarith)
  simp [cover,offset,ho,hn]
theorem cover_right {w : ℂ} (hw : ‖w-3‖ ≤ 1) :
    cover w = (((2*Real.pi : ℝ) : ℂ)+horiz (right w),height (right w)) := by
  have hn := north (z := left w) (by linarith [separation w])
  have ho : wide (w-3) = 1 := wide.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw)
  simp [cover,offset,ho,hn,add_comm 1 (height (right w))]
theorem cover_else {w : ℂ} (hl : 1 ≤ ‖left w‖) (hr : 1 ≤ ‖w-3‖) : cover w = ((offset w : ℂ),1) := by
  have hn := north (z := right w) (by rwa [norm_right])
  simp [cover,north hl,hn]
theorem cover_exterior {w : ℂ} (hw : 6 ≤ ‖w‖) : cover w = (0,1) := by
  have hl : 1 ≤ ‖left w‖ := by
    have h := norm_sub_le (left w) 3
    rw [show left w - 3 = w by simp [left]] at h
    norm_num at h; linarith
  have hr : 2 ≤ ‖w-3‖ := by
    have h := norm_add_le (w-3) 3
    rw [sub_add_cancel] at h
    norm_num at h; linarith
  have ho : wide (w-3) = 0 := wide.zero_of_le_dist (by rwa [dist_zero_right])
  simp [cover_else hl (by linarith : 1 ≤ ‖w-3‖),offset,ho]
private theorem near_zero_exp {z : ℂ} (hz : ‖z‖ ≤ 1) (he : Complex.exp (z*Complex.I) = 1) : z = 0 := by
  have hi := Complex.abs_re_le_norm z
  have pi := Real.pi_gt_three
  have ha : -Real.pi < (z*Complex.I).im := by simp; linarith [(abs_le.mp (hi.trans hz)).1]
  have hb : (z*Complex.I).im ≤ Real.pi := by simp; linarith [(abs_le.mp (hi.trans hz)).2]
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (y := 0) ha hb (by simp; positivity)
    (by simp; positivity) (by simpa using he)
  exact (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero
def project (q : ℂ × ℝ) : V := WithLp.toLp 2 (Complex.exp (q.1*Complex.I),q.2)
theorem smooth_project : ContDiff ℝ ∞ project :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp
    ((Complex.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
def surface (w : ℂ) : V := project (cover w)
def mark : V := WithLp.toLp 2 (1,1)
def peg : V := WithLp.toLp 2 (1,0)
theorem smooth_surface : ContDiff ℝ ∞ surface := smooth_project.comp smooth_cover
theorem surface_exterior {w : ℂ} (h : 6 ≤ ‖w‖) : surface w = mark := by
  simp [surface,cover_exterior h,project,mark]
theorem misses_axis (w : ℂ) : (surface w).fst ≠ 0 := Complex.exp_ne_zero _
private theorem away (v : ℂ) : project (horiz v,height v) ≠ peg := by
  intro h
  have hh := congrArg (fun x : V ↦ x.snd) h
  have he := congrArg (fun x : V ↦ x.fst) h
  change height v = 0 at hh
  have hz := near_zero_exp (horiz_le v) he
  have hs := on_sphere v
  rw [hz, hh] at hs; norm_num at hs
theorem misses_peg (w : ℂ) : surface w ≠ peg := by
  unfold surface
  by_cases hl : ‖left w‖ ≤ 1
  · rw [cover_left hl]; exact away _
  by_cases hr : ‖w-3‖ ≤ 1
  · rw [cover_right hr]
    have hp : project (((2*Real.pi:ℝ):ℂ)+horiz (right w),height (right w)) =
        project (horiz (right w),height (right w)) := by
      unfold project
      simp [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]
    rw [hp]; exact away _
  · rw [cover_else (le_of_not_ge hl) (le_of_not_ge hr)]
    intro h
    have hs := congrArg (fun x : V ↦ x.snd) h
    exact one_ne_zero hs
theorem first_ray (w : ℂ) : (cover w).1 = 0 ∧ (cover w).2 < 0 ↔ w = -3 := by
  constructor
  · rintro ⟨hh,hv⟩
    by_cases hl : ‖left w‖ ≤ 1
    · rw [cover_left hl] at hh hv
      have hx := zero_of_south hh hv
      exact eq_neg_of_add_eq_zero_left hx
    by_cases hr : ‖w-3‖ ≤ 1
    · rw [cover_right hr] at hh
      have e : horiz (right w) = -((2*Real.pi:ℝ):ℂ) := eq_neg_of_add_eq_zero_right hh
      have h := horiz_le (right w)
      rw [e,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
      linarith [Real.pi_gt_three]
    · rw [cover_else (le_of_not_ge hl) (le_of_not_ge hr)] at hv
      exact (not_lt_of_ge zero_le_one hv).elim
  · rintro rfl
    rw [cover_left (by simp [left] : ‖left (-3)‖ ≤ 1)]
    simp [left,south.1,south.2]
theorem second_ray (w : ℂ) : (cover w).1 = ((2*Real.pi : ℝ) : ℂ) ∧ (cover w).2 < 0 ↔ w = 3 := by
  constructor
  · rintro ⟨hh,hv⟩
    by_cases hl : ‖left w‖ ≤ 1
    · rw [cover_left hl] at hh
      have h := horiz_le (left w)
      change horiz (left w) = _ at hh
      rw [hh,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
      linarith [Real.pi_gt_three]
    by_cases hr : ‖w-3‖ ≤ 1
    · rw [cover_right hr] at hh hv
      have he : horiz (right w) = 0 := by
        change ((2*Real.pi:ℝ):ℂ) + horiz (right w) = _ at hh
        exact add_left_cancel (hh.trans (add_zero _).symm)
      have h := zero_of_south he hv
      have hz : conj (w-3) = 0 := neg_eq_zero.mp h
      exact sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective _)).mp hz)
    · rw [cover_else (le_of_not_ge hl) (le_of_not_ge hr)] at hv
      exact (not_lt_of_ge zero_le_one hv).elim
  · rintro rfl
    rw [cover_right (by norm_num : ‖(3:ℂ)-3‖ ≤ 1)]
    simp [right,south.1,south.2]
private theorem horizontal_derivative : HasFDerivAt horiz ((2:ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h := (smooth_scale.differentiable (by simp) 0).hasFDerivAt.smul
    (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ))
  convert h using 1 <;> first | rfl | (ext v; simp [scale,denom,bump_zero])
def projected (w : ℂ) := (cover w).1
theorem derivative_left : fderiv ℝ projected (-3) = (2:ℝ) • ContinuousLinearMap.id ℝ ℂ := by
  have he := (hasFDerivAt_id (𝕜 := ℝ) (-3:ℂ)).add_const (3:ℂ)
  have hz : HasFDerivAt horiz ((2:ℝ) • ContinuousLinearMap.id ℝ ℂ) (left (-3)) := by
    simpa [left] using horizontal_derivative
  have H := hz.comp (-3) he
  have hnear : projected =ᶠ[nhds (-3 : ℂ)] (horiz ∘ left) := by
    filter_upwards [((smooth_left.continuous.norm.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show ‖left (-3)‖ < 1 by norm_num [left]))] with w hw
    exact congrArg Prod.fst (cover_left (le_of_lt hw))
  rw [hnear.fderiv_eq]
  simpa using H.fderiv
theorem derivative_right : fderiv ℝ projected 3 = (2:ℝ) • (-Complex.conjCLE.toContinuousLinearMap) := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) (3:ℂ)).sub_const (3:ℂ)
  have he := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (3:ℂ) hs).neg
  have hz : HasFDerivAt horiz ((2:ℝ) • ContinuousLinearMap.id ℝ ℂ) (right 3) := by
    simpa [right] using horizontal_derivative
  have H := (hz.comp 3 he).const_add (((2*Real.pi:ℝ):ℂ))
  have hnear : projected =ᶠ[nhds (3:ℂ)] (fun w ↦ (((2*Real.pi:ℝ):ℂ)) + horiz (right w)) := by
    have hc : Continuous (fun z : ℂ ↦ ‖z-3‖) := (continuous_id.sub continuous_const).norm
    filter_upwards [(hc.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show ‖(3:ℂ)-3‖ < 1 by norm_num)] with w hw
    exact congrArg Prod.fst (cover_right (le_of_lt hw))
  rw [hnear.fderiv_eq]
  simpa using H.fderiv
def rayJacobian (w : ℂ) : ℝ :=
  let D := fderiv ℝ (fun v ↦ (cover v).1) w
  (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re
theorem ray_signs : rayJacobian (-3) = 4 ∧ rayJacobian 3 = -4 := by
  unfold rayJacobian
  change (let D := fderiv ℝ projected (-3)
          (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re = 4) ∧
    (let D := fderiv ℝ projected 3
     (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re = -4)
  rw [derivative_left,derivative_right]
  norm_num [Complex.real_smul]
def unshifted (w : ℂ) : V :=
  project (horiz (left w)+horiz (right w), height (left w)+height (right w)-1)
theorem smooth_unshifted : ContDiff ℝ ∞ unshifted :=
  smooth_project.comp (((smooth_horiz.comp smooth_left).add (smooth_horiz.comp smooth_right)).prodMk
    (((smooth_height.comp smooth_left).add (smooth_height.comp smooth_right)).sub contDiff_const))
private theorem unshifted_left {w : ℂ} (h : ‖left w‖ ≤ 1) : unshifted w = surface w := by
  have hn := north (z := right w) (by rw [norm_right]; linarith [separation w])
  simp [unshifted,surface,cover_left h,hn]
private theorem unshifted_right {w : ℂ} (h : ‖w-3‖ ≤ 1) : unshifted w = surface w := by
  have hn := north (z := left w) (by linarith [separation w])
  simp [unshifted,surface,cover_right h,hn,project,add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]
private theorem unshifted_else {w : ℂ} (hl : 1 ≤ ‖left w‖) (hr : 1 ≤ ‖w-3‖) :
    unshifted w = mark := by
  have hn := north (z := right w) (by rwa [norm_right])
  simp [unshifted,north hl,hn,mark,project]
private theorem unshifted_exterior {w : ℂ} (hw : 6 ≤ ‖w‖) : unshifted w = mark := by
  apply unshifted_else
  · have h := norm_sub_le (left w) 3
    rw [show left w-3 = w by simp [left]] at h
    norm_num at h; linarith
  · have h := norm_add_le (w-3) 3
    rw [sub_add_cancel] at h
    norm_num at h; linarith
def eraseWhisker (z : ℝ × ℂ) : V := (1-z.1) • surface z.2 + z.1 • unshifted z.2
theorem smooth_eraseWhisker : ContDiff ℝ ∞ eraseWhisker :=
  ((contDiff_const.sub contDiff_fst).smul (smooth_surface.comp contDiff_snd)).add
    (contDiff_fst.smul (smooth_unshifted.comp contDiff_snd))
theorem eraseWhisker_avoids (u : ℝ) (w : ℂ) : eraseWhisker (u,w) ≠ peg := by
  by_cases h : unshifted w = surface w
  · simpa [eraseWhisker,h,← add_smul] using misses_peg w
  · have hl := lt_of_not_ge (mt unshifted_left h)
    have hr := lt_of_not_ge (mt unshifted_right h)
    intro e
    have eq := congrArg (fun x : V ↦ x.snd) e
    change (1-u)*(cover w).2 + u * (unshifted w).snd = 0 at eq
    rw [cover_else hl.le hr.le,unshifted_else hl.le hr.le] at eq
    change (1-u)*1 + u*1 = 0 at eq
    linarith
theorem unshifted_avoids (w : ℂ) : unshifted w ≠ peg := by
  simpa [eraseWhisker] using eraseWhisker_avoids 1 w
private def reflect (w : ℂ) := -conj w
private theorem reflect_left (w : ℂ) : left (reflect w) = right w := by
  norm_num [left,right,reflect,map_sub,map_ofNat]
  ring
private theorem reflect_right (w : ℂ) : right (reflect w) = left w := by
  norm_num [left,right,reflect,map_sub,map_ofNat]
  ring
private theorem unshifted_reflect (w : ℂ) : unshifted (reflect w) = unshifted w := by
  simp only [unshifted,reflect_left,reflect_right]; congr 2 <;> abel
private theorem unshifted_middle {w : ℂ} (hw : |w.re| ≤ 1) : unshifted w = mark := by
  have hl := Complex.abs_re_le_norm (left w)
  have hr := Complex.abs_re_le_norm (w-3)
  change |(w+3).re| ≤ ‖left w‖ at hl
  simp only [Complex.add_re,Complex.sub_re,show (3:ℂ).re = (3:ℝ) by norm_num] at hl hr
  apply unshifted_else
  · linarith [le_abs_self (w.re+3),(abs_le.mp hw).1]
  · linarith [neg_le_abs (w.re-3),(abs_le.mp hw).2]
private def foldReal (x : ℝ) := (2*Real.smoothTransition ((x+1)/2)-1)*x
private def fold (w : ℂ) : ℂ := ⟨foldReal w.re,w.im⟩
private theorem fold_pos {x : ℝ} (hx : 1 ≤ x) : foldReal x = x := by
  norm_num [foldReal,Real.smoothTransition.one_of_one_le (show 1 ≤ (x+1)/2 by linarith)]
private theorem fold_neg {x : ℝ} (hx : x ≤ -1) : foldReal x = -x := by
  simp [foldReal,Real.smoothTransition.zero_of_nonpos (show (x+1)/2 ≤ 0 by linarith)]
private theorem fold_bound (x : ℝ) : |foldReal x| ≤ |x| := by
  rw [foldReal,abs_mul]
  have h : |2*Real.smoothTransition ((x+1)/2)-1| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.smoothTransition.nonneg ((x+1)/2)], by linarith [Real.smoothTransition.le_one ((x+1)/2)]⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg x)
private theorem fold_lower (x : ℝ) : -1 ≤ foldReal x := by
  by_cases hp : 1 ≤ x
  · rw [fold_pos hp]; linarith
  by_cases hn : x ≤ -1
  · rw [fold_neg hn]; linarith
  exact (abs_le.mp ((fold_bound x).trans (abs_le.mpr ⟨by linarith,by linarith⟩))).1
private theorem unshifted_fold (w : ℂ) : unshifted (fold w) = unshifted w := by
  by_cases hp : 1 ≤ w.re
  · have he : fold w = w := Complex.ext (fold_pos hp) rfl
    rw [he]
  by_cases hn : w.re ≤ -1
  · have he : fold w = reflect w := Complex.ext (by simpa [reflect,fold] using fold_neg hn) (by simp [reflect,fold])
    rw [he,unshifted_reflect]
  have hw : |w.re| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (unshifted_middle ((fold_bound _).trans hw)).trans (unshifted_middle hw).symm
private theorem smooth_fold : ContDiff ℝ ∞ fold := by
  have hf : ContDiff ℝ ∞ foldReal := by
    unfold foldReal
    exact ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const).mul contDiff_id
  have H := (Complex.ofRealCLM.contDiff.comp (hf.comp Complex.reCLM.contDiff)).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul (contDiff_const (c := Complex.I)))
  convert H using 1
  funext z
  apply Complex.ext <;> simp [fold]
def erasePair (p : ℝ × ℂ) : V := unshifted (fold p.2 + ((8*p.1 : ℝ):ℂ))
theorem smooth_erasePair : ContDiff ℝ ∞ erasePair :=
  smooth_unshifted.comp ((smooth_fold.comp contDiff_snd).add
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)))
theorem erasePair_avoids (u : ℝ) (w : ℂ) : erasePair (u,w) ≠ peg := unshifted_avoids _
theorem erasePair_start (w : ℂ) : erasePair (0,w) = unshifted w := by
  simp [erasePair,unshifted_fold]
theorem erasePair_end (w : ℂ) : erasePair (1,w) = mark := by
  apply unshifted_exterior
  have h := Complex.abs_re_le_norm (fold w+((8*(1:ℝ):ℝ):ℂ))
  have he : (fold w+((8*(1:ℝ):ℝ):ℂ)).re = foldReal w.re + 8 := by simp [fold]
  rw [he] at h
  linarith [fold_lower w.re,le_abs_self (foldReal w.re+8)]
def erasePeg (p : ℝ × ℂ) : V := project ((1-p.1) • cover p.2 + p.1 • ((0,1) : ℂ × ℝ))
theorem smooth_erasePeg : ContDiff ℝ ∞ erasePeg := smooth_project.comp
  (((contDiff_const.sub contDiff_fst).smul (smooth_cover.comp contDiff_snd)).add
    (contDiff_fst.smul contDiff_const))
theorem erasePeg_avoids (u : ℝ) (w : ℂ) : (erasePeg (u,w)).fst ≠ 0 := Complex.exp_ne_zero _
theorem erasePeg_start (w : ℂ) : erasePeg (0,w) = surface w := by simp [erasePeg,surface]
theorem erasePeg_end (w : ℂ) : erasePeg (1,w) = mark := by simp [erasePeg,project,mark]
private theorem eraseWhisker_start (w : ℂ) : eraseWhisker (0,w) = surface w := by simp [eraseWhisker]
private theorem eraseWhisker_end (w : ℂ) : eraseWhisker (1,w) = unshifted w := by simp [eraseWhisker]
def eraseTunnel (p : ℝ × ℂ) : V :=
  eraseWhisker (Real.smoothTransition (3*p.1),p.2) +
    (erasePair (Real.smoothTransition (3*p.1-2),p.2) - unshifted p.2)
theorem smooth_eraseTunnel : ContDiff ℝ ∞ eraseTunnel :=
  (smooth_eraseWhisker.comp ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).add
    ((smooth_erasePair.comp ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)).sub
        (smooth_unshifted.comp contDiff_snd))
theorem eraseTunnel_start (w : ℂ) : eraseTunnel (0,w) = surface w := by
  simp [eraseTunnel,eraseWhisker_start,erasePair_start,Real.smoothTransition.zero_of_nonpos (show -(2:ℝ) ≤ 0 by norm_num)]
theorem eraseTunnel_end (w : ℂ) : eraseTunnel (1,w) = mark := by
  rw [eraseTunnel, show 3 * (1:ℝ) = 3 by norm_num, show (3:ℝ)-2=1 by norm_num,
    Real.smoothTransition.one_of_one_le (show 1 ≤ (3:ℝ) by norm_num),
    Real.smoothTransition.one_of_one_le le_rfl,eraseWhisker_end,erasePair_end,add_sub_cancel]
theorem eraseTunnel_avoids (u : ℝ) (w : ℂ) : eraseTunnel (u,w) ≠ peg := by
  by_cases h : u ≤ 1/2
  · rw [eraseTunnel, Real.smoothTransition.zero_of_nonpos (show 3*u-2 ≤ 0 by linarith),
      erasePair_start,sub_self,add_zero]; exact eraseWhisker_avoids _ _
  · rw [eraseTunnel, Real.smoothTransition.one_of_one_le (show 1 ≤ 3*u by linarith),
      eraseWhisker_end,add_sub_cancel]; exact erasePair_avoids _ _
theorem erasePeg_border (u : ℝ) {w : ℂ} (h : 6 ≤ ‖w‖) : erasePeg (u,w) = mark := by
  simp [erasePeg,cover_exterior h,project,mark]
theorem eraseTunnel_border (u : ℝ) {w : ℂ} (h : 6 ≤ |w.re| ∨ 6 ≤ |w.im|) :
    eraseTunnel (u,w) = mark := by
  have hw : 6 ≤ ‖w‖ := h.elim (fun h ↦ h.trans (Complex.abs_re_le_norm w))
    (fun h ↦ h.trans (Complex.abs_im_le_norm w))
  let v := Real.smoothTransition (3*u-2)
  have hv := Real.smoothTransition.nonneg (3*u-2)
  have hbig : 6 ≤ ‖fold w + ((8*v:ℝ):ℂ)‖ := by
    rcases h with h | h
    · apply le_trans _ (Complex.abs_re_le_norm _)
      rw [Complex.add_re,Complex.ofReal_re]
      change 6 ≤ |foldReal w.re + 8*v|
      rcases le_abs.mp h with hp | hn
      · rw [fold_pos (by linarith)]
        linarith [le_abs_self (w.re+8*v)]
      · rw [fold_neg (by linarith)]
        linarith [le_abs_self (-w.re+8*v)]
    · apply le_trans _ (Complex.abs_im_le_norm _)
      simpa only [Complex.add_im,Complex.ofReal_im,add_zero,fold] using h
  have hpair : erasePair (v,w) = mark := unshifted_exterior hbig
  simpa [eraseTunnel,eraseWhisker,surface_exterior hw,unshifted_exterior hw,← add_smul] using hpair
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIISurface
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush
open Set Metric TypeIISurface
open scoped unitInterval ContDiff Manifold
noncomputable section
def coordinate (p : ℝ × ℝ) : ℂ :=
  ((16*p.1-8 : ℝ) : ℂ) + ((16*p.2-8 : ℝ) : ℂ)*Complex.I
theorem smooth_coordinate : ContDiff ℝ ∞ coordinate  :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)).mul contDiff_const)
def track (p : ℝ × ℝ) : V := surface (coordinate p)
theorem smooth_track : ContDiff ℝ ∞ track := smooth_surface.comp smooth_coordinate
theorem track_on_collar {s t : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) :
    track (s,t) = mark := by
  apply surface_exterior
  have h₁ := Complex.abs_re_le_norm (coordinate (s,t))
  have h₂ := Complex.abs_im_le_norm (coordinate (s,t))
  simp [coordinate] at h₁ h₂ ⊢
  rcases h with h | h | h | h
  · linarith [neg_le_abs (16*s-8)]
  · linarith [le_abs_self (16*s-8)]
  · linarith [neg_le_abs (16*t-8)]
  · linarith [le_abs_self (16*t-8)]
structure Model where
  r : ℝ
  R : ℝ
  positive : 0 < r
  small : r ≤ 1/8
  room : 2 + r < R
  move : ℝ × ℝ → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ move z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ (move z.1).symm z.2)
  start : ∀ s, move (s,0) = Equiv.refl V
  parameter_collar : ∀ s t, s ≤ 1/8 ∨ 7/8 ≤ s → move (s,t) = Equiv.refl V
  translate : ∀ (s t : I) v, ‖v‖ ≤ r → move (s,t) (mark+v) = track (s,t) + v
  exterior : ∀ (s t : I) x, R-r ≤ ‖x‖ → move (s,t) x = x
  tunnel : ∀ (s t : I) x, ‖x.fst‖ ≤ 2*r → move (s,t) x = x
  stationaryBall : ∀ (s t : I) x, ‖x-peg‖ ≤ 2*r → move (s,t) x = x
namespace Model
variable (M : Model)
theorem return_mark (s : I) (x : V) (hx : ‖x-mark‖ ≤ M.r) : M.move (s,1) x = x := by
  have h := M.translate s 1 (x-mark) hx
  have htop : track ((s:ℝ),1) = mark := track_on_collar (Or.inr (Or.inr (Or.inr (by norm_num))))
  change M.move ((s:ℝ),1) (mark + (x-mark)) = track ((s:ℝ),1) + (x-mark) at h
  simpa only [htop,add_sub_cancel] using h
end Model
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush
open Set Metric TypeIISurface
open scoped unitInterval ContDiff
noncomputable section
abbrev Q := (ℝ × ℝ) × ℝ
def fillingTrack (b : Bool) (q : Q) : V := (if b then eraseTunnel else erasePeg)
  (q.1.1,coordinate (q.1.2,q.2))
theorem smooth_fillingTrack (b : Bool) : ContDiff ℝ ∞ (fillingTrack b) := by
  have h : ContDiff ℝ ∞ (fun q : Q ↦ (q.1.1, coordinate (q.1.2,q.2))) :=
    (contDiff_fst.comp contDiff_fst).prodMk (smooth_coordinate.comp
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  cases b
  · exact smooth_erasePeg.comp h
  · exact smooth_eraseTunnel.comp h
theorem filling_start (b : Bool) (s t : ℝ) : fillingTrack b ((0,s),t) = track (s,t) := by
  cases b
  · exact erasePeg_start _
  · exact eraseTunnel_start _
theorem filling_end (b : Bool) (s t : ℝ) : fillingTrack b ((1,s),t) = mark := by
  cases b
  · exact erasePeg_end _
  · exact eraseTunnel_end _
theorem filling_border (b : Bool) (u s t : ℝ)
    (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) : fillingTrack b ((u,s),t) = mark := by
  have he : 6 ≤ |(coordinate (s,t)).re| ∨ 6 ≤ |(coordinate (s,t)).im| := by
    simp [coordinate]
    rcases h with h | h | h | h
    · exact Or.inl (by linarith [neg_le_abs (16*s-8)])
    · exact Or.inl (by linarith [le_abs_self (16*s-8)])
    · exact Or.inr (by linarith [neg_le_abs (16*t-8)])
    · exact Or.inr (by linarith [le_abs_self (16*t-8)])
  cases b
  · exact erasePeg_border _ (he.elim (fun h ↦ h.trans (Complex.abs_re_le_norm _))
      (fun h ↦ h.trans (Complex.abs_im_le_norm _)))
  · exact eraseTunnel_border _ he
structure FilledMotions where
  r : ℝ
  positive : 0 < r
  small : r ≤ 1/8
  R : ℝ
  room : 2+r < R
  move : Bool → Q → Equiv.Perm V
  smooth : ∀ b, ContDiff ℝ ∞ (fun z : Q × V ↦ move b z.1 z.2)
  smooth_inv : ∀ b, ContDiff ℝ ∞ (fun z : Q × V ↦ (move b z.1).symm z.2)
  agree : ∀ s t, move false ((0,s),t) = move true ((0,s),t)
  trivial : ∀ b s t, move b ((1,s),t) = Equiv.refl V
  start : ∀ b u s, move b ((u,s),0) = Equiv.refl V
  seam : ∀ b u s t, s ≤ 1/8 ∨ 7/8 ≤ s → move b ((u,s),t) = Equiv.refl V
  translate : ∀ b (u s t : I) v, ‖v‖ ≤ r →
    move b ((u,s),t) (mark+v) = fillingTrack b ((u,s),t) + v
  exterior : ∀ b (u s t : I) x, R-r ≤ ‖x‖ → move b ((u,s),t) x = x
  tunnel : ∀ (u s t : I) x, ‖x.fst‖ ≤ 2*r → move false ((u,s),t) x = x
  peg_fixed : ∀ (u s t : I) x, ‖x-peg‖ ≤ 2*r → move true ((u,s),t) x = x
namespace FilledMotions
variable (K : FilledMotions)
def vertex : Model where
  r := K.r
  R := K.R
  positive := K.positive
  small := K.small
  room := K.room
  move := fun q ↦ K.move false ((0,q.1),q.2)
  smooth := (K.smooth false).comp ((((contDiff_const.prodMk
    (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
  smooth_inv := (K.smooth_inv false).comp ((((contDiff_const.prodMk
    (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
  start := K.start false 0
  parameter_collar := K.seam false 0
  translate := fun s t v hv ↦ by
    change K.move false ((0,(s:ℝ)),(t:ℝ)) (mark+v) = track (s,t)+v
    rw [← filling_start false]; exact K.translate false 0 s t v hv
  exterior := K.exterior false 0
  tunnel := K.tunnel 0
  stationaryBall := fun s t x hx ↦ by
    change K.move false ((0,(s:ℝ)),(t:ℝ)) x = x
    rw [K.agree]; exact K.peg_fixed 0 s t x hx
theorem top_mark (b : Bool) (u s : I) (x : V) (hx : ‖x-mark‖ ≤ K.r) :
    K.move b (((u:ℝ),(s:ℝ)),1) x = x := by
  have h := K.translate b u s 1 (x-mark) hx
  have ht : fillingTrack b (((u:ℝ),(s:ℝ)),1) = mark :=
    filling_border _ _ _ _ (Or.inr (Or.inr (Or.inr (by norm_num))))
  change K.move b (((u:ℝ),(s:ℝ)),1) (mark+(x-mark)) =
    fillingTrack b (((u:ℝ),(s:ℝ)),1) + (x-mark) at h
  simpa only [ht,add_sub_cancel] using h
end FilledMotions
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment
namespace CoherentDeletions
open TypeIISurface TypeIIPush Set
open scoped ContDiff unitInterval
noncomputable section
abbrev Params := ℝ × Q
def centers (z : Params) : V :=
  (1 - z.1) • fillingTrack false z.2 + z.1 • fillingTrack true z.2
theorem smooth_centers : ContDiff ℝ ∞ centers :=
  ((contDiff_const.sub contDiff_fst).smul ((smooth_fillingTrack false).comp contDiff_snd)).add
    (contDiff_fst.smul ((smooth_fillingTrack true).comp contDiff_snd))
theorem centers_left (q : Q) : centers (0,q) = fillingTrack false q := by simp [centers]
theorem centers_right (q : Q) : centers (1,q) = fillingTrack true q := by simp [centers]
private theorem centers_agree (b : ℝ) {q : Q} {x : V}
    (hl : fillingTrack false q = x) (hr : fillingTrack true q = x) : centers (b,q) = x := by
  simp only [centers, hl, hr, ← add_smul, sub_add_cancel, one_smul]
theorem centers_start (b s t : ℝ) : centers (b,(0,s),t) = track (s,t) :=
  centers_agree _ (filling_start ..) (filling_start ..)
theorem centers_finish (b s t : ℝ) : centers (b,(1,s),t) = mark :=
  centers_agree _ (filling_end ..) (filling_end ..)
theorem centers_border (b u s t : ℝ)
    (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) : centers (b,(u,s),t) = mark :=
  centers_agree _ (filling_border _ _ _ _ h) (filling_border _ _ _ _ h)
abbrev Motion := Submission.Lib.SurgeryVertex.Moving
def filled (K : Motion) : FilledMotions where
  r := K.r
  positive := K.positive
  small := K.small
  R := K.R
  room := K.room
  move b q := K.move (if b then 1 else 0, q)
  smooth _ := K.smooth.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  smooth_inv _ := K.smooth_inv.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  agree s t := (K.common 1 s t).symm
  trivial _ := K.trivial _
  start _ := K.start _
  seam _ := K.seam _
  translate b u s t v hv := by
    have tr (b : I) : K.move ((b:ℝ), ((u:ℝ), (s:ℝ)), (t:ℝ)) (mark+v) =
        centers ((b:ℝ), ((u:ℝ), (s:ℝ)), (t:ℝ)) + v := K.translate b u s t v hv
    cases b
    · simpa only [show ((0 : I) : ℝ) = 0 from rfl, Bool.false_eq_true, ite_false, centers_left] using tr 0
    · simpa only [show ((1 : I) : ℝ) = 1 from rfl, ite_true, centers_right] using tr 1
  exterior b := by cases b <;> first | exact K.exterior 0 | exact K.exterior 1
  tunnel := K.tunnel
  peg_fixed := K.peg_fixed
theorem exists_motion : Nonempty Motion := by
  let P := I × I × I
  let sample (p : P × I) : Params := (p.1.1,(p.1.2.1,p.1.2.2),p.2)
  let c := centers ∘ sample
  have hs : Continuous sample := by dsimp only [sample,P]; fun_prop
  have hc : Continuous c := smooth_centers.continuous.comp hs
  let obstacle (z : (I × I) × I) :=
    min 1 (min ‖(fillingTrack false ((z.1.1,z.1.2),z.2)).fst‖
      ‖fillingTrack true ((z.1.1,z.1.2),z.2) - peg‖)
  have hq : Continuous (fun z : (I × I) × I ↦ (((z.1.1:ℝ),(z.1.2:ℝ)),(z.2:ℝ))) := by fun_prop
  have ho : Continuous obstacle := continuous_const.min
    (((WithLp.continuous_fst 2 ℂ ℝ).comp ((smooth_fillingTrack false).continuous.comp hq)).norm.min
      ((((smooth_fillingTrack true).continuous.comp hq).sub continuous_const).norm))
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty ho.continuousOn
  have hpos : 0 < obstacle z := lt_min zero_lt_one (lt_min
    (norm_pos_iff.mpr (erasePeg_avoids _ _))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (eraseTunnel_avoids _ _))))
  let r := obstacle z / 8
  have hr : 0 < r := div_pos hpos (by norm_num)
  have hrs : r ≤ 1/8 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hsep (y : (I × I) × I) : 8*r ≤ ‖(fillingTrack false ((y.1.1,y.1.2),y.2)).fst‖ ∧
      8*r ≤ ‖fillingTrack true ((y.1.1,y.1.2),y.2) - peg‖ := by
    rw [show 8*r = obstacle z by dsimp [r]; ring]
    have h : obstacle z ≤ obstacle y := hz (mem_univ y)
    exact le_min_iff.mp (h.trans (min_le_right ..))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC ((0,0,0),0) trivial)
  obtain ⟨F⟩ := BallMotion.exists_lift hc hr
  obtain ⟨S,a,N,hF,-,-,-⟩ := F.subdivision
  let node (p : Params) (i : ℕ) := centers (p.1,p.2.1,p.2.2*(a i : ℝ))
  let move (p : Params) := S.transport (node p) N
  have sn (i : ℕ) : ContDiff ℝ ∞ (fun p ↦ node p i) :=
    smooth_centers.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).mul contDiff_const)))
  have eq (b u s t : I) : move (b,(u,s),t) = F.move ((b,u,s),t) := by rw [hF]; rfl
  refine ⟨{r := r, positive := hr, small := hrs, R := C+4*r+3, room := by linarith
           move := move, smooth := S.contDiff_apply _ (fun i ↦ (sn i).comp contDiff_fst) _ contDiff_snd
           smooth_inv := S.contDiff_symm_apply _ (fun i ↦ (sn i).comp contDiff_fst) _ contDiff_snd
           common := ?_, trivial := ?_, start := ?_, seam := ?_, translate := ?_, exterior := ?_
           tunnel := ?_, peg_fixed := ?_}⟩
  · intro b s t
    simp [move,node,centers_start]
  · intro b s t
    simp [move,node,centers_finish,S.transport_const]
  · intro b u s
    have e (i : ℕ) : node (b,(u,s),0) i = mark := by
      simpa [node] using centers_border b u s 0 (Or.inr (Or.inr (Or.inl (by norm_num))))
    simp only [move,funext e,S.transport_const]
  · intro b u s t h
    have e (i : ℕ) : node (b,(u,s),t) i = mark := centers_border _ _ _ _ (h.imp_right Or.inl)
    simp only [move,funext e,S.transport_const]
  · intro b u s t v hv
    rw [eq]
    have h₀ : c ((b,u,s),0) = mark := centers_border _ _ _ _ (Or.inr (Or.inr (Or.inl (by norm_num))))
    change F.move ((b,u,s),t) (mark+v) = c ((b,u,s),t) + v
    simpa only [h₀] using F.translate (b,u,s) t v hv
  · intro b u s t x hx
    rw [eq]
    apply F.outside
    intro v
    linarith [norm_sub_norm_le x (c ((b,u,s),v)),hC ((b,u,s),v) trivial]
  · intro u s t x hx
    rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl,eq]
    apply F.outside
    intro v
    let y := c ((0,u,s),v)
    have hy : 8*r ≤ ‖y.fst‖ := by simpa [y,c,sample,centers_left] using (hsep ((u,s),v)).1
    have h₁ := norm_sub_norm_le y.fst x.fst
    rw [norm_sub_rev] at h₁
    have h₂ : ‖x.fst-y.fst‖ ≤ ‖x-y‖ := WithLp.norm_fst_le ℂ (x-y)
    change 2*r ≤ ‖x-y‖
    linarith
  · intro u s t x hx
    change ‖x-peg‖ ≤ 2*r at hx
    rw [show (1 : ℝ) = ((1 : I) : ℝ) from rfl,eq]
    apply F.outside
    intro v
    let y := c ((1,u,s),v)
    have hy : 8*r ≤ ‖y-peg‖ := by simpa [y,c,sample,centers_right] using (hsep ((u,s),v)).2
    have h := norm_sub_le_norm_sub_add_norm_sub y x peg
    rw [norm_sub_rev y x] at h
    change 2*r ≤ ‖x-y‖
    linarith
end
end CoherentDeletions
end Submission.Obl.Surgery__movingMeridianMoment
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.CoherentDeletions
open TypeIISurface Set Metric
open scoped ContDiff Manifold unitInterval
noncomputable section
abbrev Space := ℝ × V
namespace Motion
variable (K : Motion)
private abbrev ramp := Real.smoothTransition
private def u (m t : ℝ) := (1 - ramp t) * ramp (2*m)
private def v (m t : ℝ) := ramp t + (1-ramp t) * ramp (2*m-1)
private theorem in_unit (t : ℝ) : ramp t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
private theorem u_mem (m t : ℝ) : u m t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := in_unit t
  obtain ⟨h₂,h₃⟩ := in_unit (2*m)
  exact ⟨mul_nonneg (sub_nonneg.mpr h₁) h₂,
    (mul_le_of_le_one_right (sub_nonneg.mpr h₁) h₃).trans (by linarith)⟩
private theorem v_mem (m t : ℝ) : v m t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := in_unit t
  obtain ⟨h₂,h₃⟩ := in_unit (2*m-1)
  exact ⟨add_nonneg h₀ (mul_nonneg (sub_nonneg.mpr h₁) h₂),
    by dsimp [v]; linarith [mul_le_of_le_one_right (sub_nonneg.mpr h₁) h₃]⟩
private def input (m b t h : ℝ) : Params := (ramp b, (u m t,h),v m t)
private theorem smooth_input : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × Space ↦
    input z.1.1 z.1.2.1 z.1.2.2 z.2.1) := by
  unfold input u v ramp
  fun_prop
def path (p : ℝ × ℝ × ℝ) : Space ≃ₘ[ℝ] Space where
  toFun x := (x.1, K.move (input p.1 p.2.1 p.2.2 x.1) x.2)
  invFun x := (x.1, (K.move (input p.1 p.2.1 p.2.2 x.1)).symm x.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply ..)
  contMDiff_toFun := (contDiff_fst.prodMk (K.smooth.comp
    ((smooth_input.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_snd))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (K.smooth_inv.comp
    ((smooth_input.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_snd))).contMDiff
theorem smooth_path : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × Space ↦ K.path z.1 z.2) :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (K.smooth.comp (smooth_input.prodMk (contDiff_snd.comp contDiff_snd)))
theorem smooth_path_inv : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × Space ↦ (K.path z.1).symm z.2) :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (K.smooth_inv.comp (smooth_input.prodMk (contDiff_snd.comp contDiff_snd)))
theorem path_start (m b : ℝ) (x : Space) : K.path (m,b,0) x = x := by
  refine Prod.ext rfl ?_
  change K.move (input m b 0 x.1) x.2 = x.2
  by_cases hm : m ≤ 1/2
  · rw [input,v,ramp,Real.smoothTransition.zero_of_nonpos (by linarith : 2*m-1 ≤ 0)]
    simp [K.start]
  · rw [input,u,ramp,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*m)]
    simp [K.trivial]
def monodromy : Space ≃ₘ[ℝ] Space := K.path (0,0,1)
theorem path_finish (m b : ℝ) (x : Space) : K.path (m,b,1) x = K.monodromy x := by
  refine Prod.ext rfl ?_
  change K.move (input m b 1 x.1) x.2 = K.move (input 0 0 1 x.1) x.2
  simp only [input,u,v,ramp,Real.smoothTransition.one,sub_self,zero_mul,add_zero,
    Real.smoothTransition.zero]
  rw [K.common]
theorem path_seam (m b t : ℝ) {x : Space} (hx : x.1 ≤ 1/8 ∨ 7/8 ≤ x.1) :
    K.path (m,b,t) x = x :=
  Prod.ext rfl (DFunLike.congr_fun (K.seam _ _ _ _ hx) x.2)
private theorem fix_on_band {p : ℝ × ℝ × ℝ} {x : Space}
    (hh : ∀ _ : x.1 ∈ Icc (0:ℝ) 1, K.move (input p.1 p.2.1 p.2.2 x.1) x.2 = x.2) :
    K.path p x = x := by
  by_cases h : x.1 ∈ Icc (0:ℝ) 1
  · exact Prod.ext rfl (hh h)
  · have h' : x.1 < 0 ∨ 1 < x.1 := by simpa only [mem_Icc,not_and_or,not_le] using h
    exact K.path_seam _ _ _ (h'.imp (by intro; linarith) (by intro; linarith))
theorem path_far (m b t : ℝ) {x : Space} (hx : K.R-K.r ≤ ‖x.2‖) : K.path (m,b,t) x = x := by
  apply K.fix_on_band
  intro h
  exact K.exterior ⟨_,in_unit b⟩ ⟨_,u_mem m t⟩ ⟨_,h⟩ ⟨_,v_mem m t⟩ _ hx
theorem path_tunnel (m t : ℝ) {x : Space} (hx : ‖x.2.fst‖ ≤ 2*K.r) :
    K.path (m,0,t) x = x := by
  apply K.fix_on_band
  intro h
  simpa only [input,ramp,Real.smoothTransition.zero] using
    K.tunnel ⟨_,u_mem m t⟩ ⟨_,h⟩ ⟨_,v_mem m t⟩ _ hx
theorem path_common (b t : ℝ) (x : Space) : K.path (0,b,t) x = K.path (0,0,t) x := by
  refine Prod.ext rfl ?_
  change K.move (input 0 b t x.1) x.2 = K.move (input 0 0 t x.1) x.2
  simp only [input,u,ramp,mul_zero,Real.smoothTransition.zero]
  rw [K.common]
theorem path_peg (m t : ℝ) {x : Space} (hx : ‖x.2-peg‖ ≤ 2*K.r) :
    K.path (m,1,t) x = x := by
  apply K.fix_on_band
  intro h
  simpa only [input,ramp,Real.smoothTransition.one] using
    K.peg_fixed ⟨_,u_mem m t⟩ ⟨_,h⟩ ⟨_,v_mem m t⟩ _ hx
theorem path_mark (b t : ℝ) {x : Space} (hx : ‖x.2-mark‖ ≤ K.r) :
    K.path (1,b,t) x = x := by
  apply K.fix_on_band
  intro h
  have hv : v 1 t = 1 := by norm_num [v,ramp,show (2:ℝ)*1-1 = 1 by norm_num, Real.smoothTransition.one]
  have H := K.translate ⟨_,in_unit b⟩ ⟨_,u_mem 1 t⟩ ⟨_,h⟩ 1 (x.2-mark) hx
  change K.move (ramp b,(u 1 t,x.1),1) (mark+(x.2-mark)) =
    centers (ramp b,(u 1 t,x.1),1)+(x.2-mark) at H
  rw [centers_border _ _ _ _ (Or.inr (Or.inr (Or.inr (by norm_num))))] at H
  simpa only [input,hv,add_sub_cancel] using H
end Motion
end
end Submission.Obl.Surgery__movingMeridianMoment.CoherentDeletions
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIRadial
open Set Metric Topology Filter MeasureTheory Real
open scoped ContDiff
noncomputable section
def latitude (s : ℝ) := π * Real.smoothTransition (64*s-1)
def altitude (s : ℝ) := -Real.cos (latitude s)
def stretch (s : ℝ) := Real.sin (latitude s) / Real.sqrt s
theorem smooth_latitude : ContDiff ℝ ∞ latitude := contDiff_const.mul
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
theorem smooth_altitude : ContDiff ℝ ∞ altitude := (Real.contDiff_cos.comp smooth_latitude).neg
private theorem latitude_lo {s : ℝ} (h : s ≤ 1/64) : latitude s = 0 := by
  simp [latitude, Real.smoothTransition.zero_of_nonpos (show 64*s-1 ≤ 0 by linarith)]
private theorem latitude_hi {s : ℝ} (h : 1/32 ≤ s) : latitude s = π := by
  simp [latitude, Real.smoothTransition.one_of_one_le (show 1 ≤ 64*s-1 by linarith)]
private theorem altitude_lo {s : ℝ} (h : s ≤ 1/64) : altitude s = -1 := by simp [altitude,latitude_lo h]
private theorem altitude_hi {s : ℝ} (h : 1/32 ≤ s) : altitude s = 1 := by simp [altitude,latitude_hi h]
theorem smooth_stretch : ContDiff ℝ ∞ stretch := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases h : s < 1/64
  · have H : stretch =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds h] with t ht
      simp [stretch, latitude_lo ht.le]
    exact contDiffAt_const.congr_of_eventuallyEq H
  · have hs : 0 < s := by linarith [le_of_not_gt h]
    exact (Real.contDiff_sin.comp smooth_latitude).contDiffAt.div
      (contDiffAt_id.sqrt hs.ne') (Real.sqrt_pos.mpr hs).ne'
theorem identity {s : ℝ} (hs : 0 ≤ s) : s * stretch s^2 + altitude s^2 = 1 := by
  rcases eq_or_lt_of_le hs with rfl | h
  · norm_num [altitude_lo (by norm_num : (0:ℝ) ≤ 1/64)]
  · rw [stretch, altitude, neg_sq, div_pow, Real.sq_sqrt h.le]
    field_simp [h.ne']
    nlinarith [Real.sin_sq_add_cos_sq (latitude s)]
def plane (z : ℂ) : ℂ × ℝ := (stretch (‖z‖^2) • z, altitude (‖z‖^2))
theorem smooth_plane : ContDiff ℝ ∞ plane :=
  ((smooth_stretch.comp (contDiff_norm_sq ℝ)).smul contDiff_id).prodMk
    (smooth_altitude.comp (contDiff_norm_sq ℝ))
theorem plane_unit (z : ℂ) : ‖(plane z).1‖^2 + (plane z).2^2 = 1 := by
  simp only [plane, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [mul_comm]
  exact identity (sq_nonneg _)
theorem plane_outer {z : ℂ} (h : 1/4 ≤ ‖z‖) : plane z = (0,1) := by
  have hs : 1/32 ≤ ‖z‖^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) h]
  simp [plane, stretch, latitude_hi hs, altitude_hi hs]
def density (z : ℂ) := deriv altitude (‖z‖^2)/(2*π)
private theorem smooth_deriv_altitude : ContDiff ℝ ∞ (deriv altitude) :=
  (contDiff_infty_iff_deriv.mp smooth_altitude).2
theorem smooth_density : ContDiff ℝ ∞ density :=
  (smooth_deriv_altitude.comp (contDiff_norm_sq ℝ)).div_const _
theorem density_zero {z : ℂ} (h : 1/4 ≤ ‖z‖) : density z = 0 := by
  have hs : 1/32 < ‖z‖^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) h]
  have he : altitude =ᶠ[𝓝 (‖z‖^2)] fun _ ↦ 1 := by
    filter_upwards [lt_mem_nhds hs] with y hy
    exact altitude_hi hy.le
  simp [density, he.deriv_eq]
theorem compact_density : HasCompactSupport density :=
  HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (1/4)) fun _ hz ↦
    density_zero (le_of_lt (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)))
private def primitive (r : ℝ) := altitude (r^2)-1
private theorem compact_primitive : HasCompactSupport primitive := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  have h : 1/32 ≤ x^2 := by
    rcases not_and_or.mp (show ¬(-1 ≤ x ∧ x ≤ 1) from hx) with h | h
    · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ -x)]
    · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ x)]
  simp [primitive, altitude_hi h]
private theorem primitive_deriv (r : ℝ) : deriv primitive r = deriv altitude (r^2) * (2*r) := by
  have h := ((smooth_altitude.differentiable (by simp) (r^2)).hasDerivAt.comp r
    (hasDerivAt_pow 2 r)).sub_const 1
  change HasDerivAt primitive _ r at h
  simpa using h.deriv
private theorem radial_integral :
    (∫ r in Ioi (0:ℝ), r * (deriv altitude (r^2)/(2*π))) = 1/(2*π) := by
  have he (r : ℝ) : r*(deriv altitude (r^2)/(2*π)) = (4*π)⁻¹ * deriv primitive r := by
    rw [primitive_deriv]
    ring
  have hs : ContDiff ℝ 1 primitive :=
    ((smooth_altitude.comp (contDiff_id.pow 2)).sub contDiff_const).of_le (by simp)
  simp_rw [he]
  rw [integral_const_mul, HasCompactSupport.integral_Ioi_deriv_eq hs compact_primitive]
  simp [primitive, altitude_lo (by norm_num : (0:ℝ) ≤ 1/64)]
  ring
theorem integral_density : ∫ z, density z = 1 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have he (p : ℝ × ℝ) : p.1 • density (Complex.polarCoord.symm p) =
      (p.1 * (deriv altitude (p.1^2)/(2*π))) * 1 := by
    simp [density]
  simp_rw [he]
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul
    (fun r : ℝ ↦ r * (deriv altitude (r^2)/(2*π))) (fun _ : ℝ ↦ (1:ℝ)), radial_integral]
  simp [Real.volume_real_Ioo_of_le (show -π ≤ π by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  ring
def cross (v w : ℂ) := v.re*w.im - v.im*w.re
def sphereArea (p v w : ℂ × ℝ) :=
  p.2 * cross v.1 w.1 + v.2 * cross w.1 p.1 + w.2 * cross p.1 v.1
private theorem id_all (s : ℝ) : s * stretch s^2 + altitude s^2 = 1 := by
  rcases le_or_gt 0 s with h | h
  · exact identity h
  · have hl : s ≤ 1/64 := by linarith
    simp [stretch, latitude_lo hl, altitude_lo hl]
private theorem deriv_identity (s : ℝ) :
    stretch s^2 + 2*s*stretch s*deriv stretch s + 2*altitude s*deriv altitude s = 0 := by
  have h := ((hasDerivAt_id s).mul ((smooth_stretch.differentiable (by simp) s).hasDerivAt.pow 2)).add
    ((smooth_altitude.differentiable (by simp) s).hasDerivAt.pow 2)
  have he : (fun r : ℝ ↦ r*stretch r^2+altitude r^2) = fun _ ↦ 1 := funext id_all
  change HasDerivAt (fun r : ℝ ↦ r*stretch r^2+altitude r^2) _ s at h
  rw [he] at h
  have hz := h.unique (hasDerivAt_const s 1)
  simp at hz
  linarith
private def linearSq (z : ℂ) := (2*z.re) • Complex.reCLM + (2*z.im) • Complex.imCLM
private theorem hasSq (z : ℂ) : HasFDerivAt (fun u : ℂ ↦ ‖u‖^2) (linearSq z) z := by
  have h := (Complex.reCLM.hasFDerivAt (x := z)).pow 2 |>.add
    ((Complex.imCLM.hasFDerivAt (x := z)).pow 2)
  convert h using 1 <;> try rfl
  · funext u
    change ‖u‖^2 = u.re^2+u.im^2
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  · ext v
    simp [linearSq]
private theorem plane_tangent (z v : ℂ) :
    fderiv ℝ plane z v =
      (stretch (‖z‖^2) • v + (deriv stretch (‖z‖^2)*(linearSq z v)) • z,
       deriv altitude (‖z‖^2)*(linearSq z v)) := by
  have ha : HasFDerivAt (fun u : ℂ ↦ stretch (‖u‖^2)) ((deriv stretch (‖z‖^2)) • linearSq z) z :=
    (smooth_stretch.differentiable (by simp) (‖z‖^2)).hasDerivAt.comp_hasFDerivAt
      (f := fun u : ℂ ↦ ‖u‖^2) z (hasSq z)
  have hb : HasFDerivAt (fun u : ℂ ↦ altitude (‖u‖^2)) ((deriv altitude (‖z‖^2)) • linearSq z) z :=
    (smooth_altitude.differentiable (by simp) (‖z‖^2)).hasDerivAt.comp_hasFDerivAt
      (f := fun u : ℂ ↦ ‖u‖^2) z (hasSq z)
  have H := (ha.smul (hasFDerivAt_id (𝕜 := ℝ) z)).prodMk hb
  change HasFDerivAt plane _ z at H
  rw [H.fderiv]
  simp [mul_comm]
theorem plane_area (z v w : ℂ) :
    sphereArea (plane z) (fderiv ℝ plane z v) (fderiv ℝ plane z w) / (4*π) =
      -(density z * cross v w) := by
  let s := ‖z‖^2
  have hh : sphereArea (plane z) (fderiv ℝ plane z v) (fderiv ℝ plane z w) =
      (altitude s*(stretch s^2+2*s*stretch s*deriv stretch s) -
        2*s*stretch s^2*deriv altitude s) * cross v w := by
    rw [plane_tangent, plane_tangent]
    simp only [sphereArea, plane, cross, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, linearSq, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    dsimp [s]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hh]
  have he : altitude s*(stretch s^2+2*s*stretch s*deriv stretch s) -
      2*s*stretch s^2*deriv altitude s = -2*deriv altitude s := by
    linear_combination altitude s * deriv_identity s - 2*deriv altitude s * id_all s
  rw [he, density]
  dsimp only [s]
  ring
theorem stretch_nonneg (s : ℝ) : 0 ≤ stretch s := by
  unfold stretch
  apply div_nonneg _ (Real.sqrt_nonneg _)
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)
theorem plane_zero : plane 0 = (0,-1) := by simp [plane, altitude_lo (by norm_num : (0:ℝ) ≤ 1/64)]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIRadial
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux
open Set Metric Filter Topology MeasureTheory TypeIISurface
open scoped ContDiff ComplexConjugate
noncomputable section
def leaf (v : ℂ) : ℂ × ℝ := (horiz v, height v)
def sphereCoord (w : ℂ) : ℂ × ℝ :=
  (horiz (left w) + horiz (right w), (cover w).2)
theorem smooth_sphereCoord : ContDiff ℝ ∞ sphereCoord :=
  ((smooth_horiz.comp smooth_left).add (smooth_horiz.comp smooth_right)).prodMk smooth_cover.snd
theorem sphere_left {w : ℂ} (h : ‖left w‖ ≤ 1) : sphereCoord w = leaf (left w) := by
  have hr := north (z := right w) (by rw [norm_right]; linarith [separation w])
  simp [sphereCoord, cover_left h, hr.1, leaf]
theorem sphere_right {w : ℂ} (h : ‖right w‖ ≤ 1) : sphereCoord w = leaf (right w) := by
  rw [norm_right] at h
  have hl := north (z := left w) (by linarith [separation w])
  simp [sphereCoord, cover_right h, hl.1, leaf]
theorem sphere_else {w : ℂ} (hl : 1 ≤ ‖left w‖) (hr : 1 ≤ ‖right w‖) :
    sphereCoord w = (0,1) := by
  have he := cover_else hl ((norm_right w) ▸ hr)
  simp [sphereCoord, he, (north hl).1, (north hr).1]
theorem sphere_norm (w : ℂ) : ‖(sphereCoord w).1‖^2 + (sphereCoord w).2^2 = 1 := by
  rcases le_total (‖left w‖) 1 with hl | hl
  · rw [sphere_left hl]; exact on_sphere _
  rcases le_total (‖right w‖) 1 with hr | hr
  · rw [sphere_right hr]; exact on_sphere _
  · simp [sphere_else hl hr]
private def bottomDenom (h : ℝ) := (1-h)^2 + Real.smoothTransition (2*h)
private theorem bottomDenom_pos (h : ℝ) : 0 < bottomDenom h := by
  by_cases hh : h = 1
  · norm_num [bottomDenom, hh, Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hh)))
      (Real.smoothTransition.nonneg _)
def stereo (p : ℂ × ℝ) : ℂ := ((1-p.2)/bottomDenom p.2) • p.1
theorem stereo_lower {p : ℂ × ℝ} (h : p.2 ≤ 0) : stereo p = (1-p.2)⁻¹ • p.1 := by
  unfold stereo bottomDenom
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  congr 1
  field_simp [show 1-p.2 ≠ 0 by linarith]
theorem smooth_stereo : ContDiff ℝ ∞ stereo := by
  have h : ContDiff ℝ ∞ bottomDenom :=
    ((contDiff_const.sub contDiff_id).pow 2).add
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  exact ((contDiff_const.sub contDiff_snd).div (h.comp contDiff_snd)
    (fun p ↦ (bottomDenom_pos p.2).ne')).smul contDiff_fst
def southWeight (p : ℂ × ℝ) : ℝ := Real.smoothTransition (-2*p.2)
private theorem stereo_leaf {v : ℂ} (h : height v ≤ 0) :
    stereo (leaf v) = (bump v)⁻¹ • v := by
  have hd := (denom_pos v).ne'
  have hp : 0 < bump v := by
    by_contra! hb
    have hb0 := le_antisymm hb bump.nonneg
    have hv : v ≠ 0 := by
      intro h0
      subst v
      have := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (show ‖(0:ℂ)‖ ≤ bump.rIn by simp [bump]))
      linarith
    have hs : 0 < height v := by
      unfold height
      rw [hb0]
      exact div_pos (by simpa using sq_pos_of_pos (norm_pos_iff.mpr hv)) (denom_pos v)
    linarith
  rw [stereo_lower (p := leaf v) h]
  change (1-height v)⁻¹ • (scale v • v) = _
  rw [smul_smul]
  congr 1
  have he : 1-height v = 2 * (bump v)^2 / denom v := by
    unfold height
    field_simp [hd]
    unfold denom
    ring
  rw [he, scale]
  field_simp [hd, hp.ne']
private theorem bump_one {v : ℂ} (h : ‖v‖ < 1/3) : bump v = 1 :=
  bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by change ‖v‖ ≤ 1/2; linarith))
private theorem low_height {v : ℂ} (h : ‖v‖ < 1/3) : height v ≤ -(1/2 : ℝ) := by
  apply (div_le_iff₀ (denom_pos v)).mpr
  rw [bump_one h, denom, bump_one h]
  nlinarith [norm_nonneg v, mul_self_lt_mul_self (norm_nonneg v) h]
theorem stereo_leaf_small {v : ℂ} (h : ‖v‖ < 1/3) : stereo (leaf v) = v := by
  rw [stereo_leaf (by linarith [low_height h] : height v ≤ 0), bump_one h]
  simp
def kernel := TypeIIRadial.density
theorem kernel_smooth : ContDiff ℝ ∞ kernel := TypeIIRadial.smooth_density
theorem kernel_compact : HasCompactSupport kernel := TypeIIRadial.compact_density
theorem kernel_integral : ∫ v, kernel v = 1 := TypeIIRadial.integral_density
theorem kernel_zero {v : ℂ} (h : 1/4 ≤ ‖v‖) : kernel v = 0 := TypeIIRadial.density_zero h
def weight (p : ℂ × ℝ) : ℝ := southWeight p * kernel (stereo p)
theorem weight_leaf_small {v : ℂ} (h : ‖v‖ < 1/3) : weight (leaf v) = kernel v := by
  have h1 : southWeight (leaf v) = 1 :=
    Real.smoothTransition.one_of_one_le (by change 1 ≤ -2*height v; linarith [low_height h])
  rw [weight, h1, one_mul, stereo_leaf_small h]
theorem weight_leaf_large {v : ℂ} (h : 1/4 ≤ ‖v‖) : weight (leaf v) = 0 := by
  rcases le_total 0 (height v) with hv | hv
  · have h0 : southWeight (leaf v) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by change -2*height v ≤ 0; linarith)
    simp [weight, h0]
  · have hn : ‖v‖ ≤ ‖stereo (leaf v)‖ := by
      have hp : 0 < bump v := by
        have hb : bump v ≠ 0 := by
          intro he
          have hpos : 0 < height v := by
            apply div_pos _ (denom_pos v)
            rw [he]
            nlinarith [norm_nonneg v]
          linarith
        exact lt_of_le_of_ne bump.nonneg (Ne.symm hb)
      rw [stereo_leaf hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hp).mpr bump.le_one)
    simp [weight, kernel_zero (h.trans hn)]
theorem weight_north (z : ℂ) : weight (z,1) = 0 := by
  have h : southWeight (z,1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [weight, h]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians
open Set Metric Filter Topology TypeIISurface TypeIIFlux
open scoped ContDiff ComplexConjugate
noncomputable section
private def gap := Real.exp (-1) / 4
private theorem gap_pos : 0 < gap := div_pos (Real.exp_pos _) (by norm_num)
private theorem gap_small : 2*gap ≤ 1 := by
  have h : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  unfold gap
  linarith
private def pad (x : ℝ) : ℝ := Real.smoothTransition (1-x/gap)
private theorem smooth_pad : ContDiff ℝ ∞ pad :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))
private theorem pad_zero {x : ℝ} (h : gap ≤ x) : pad x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have := (one_le_div gap_pos).mpr h
    linarith)
private theorem pad_at_zero : pad 0 = 1 := by simp [pad]
private def forward (x : ℝ) : ℝ := Real.sqrt (x^2 + pad x)
private theorem forward_pos (x : ℝ) : 0 < forward x := by
  apply Real.sqrt_pos_of_pos
  by_cases hx : x = 0
  · simp [hx, pad_at_zero]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (Real.smoothTransition.nonneg _)
private theorem smooth_forward : ContDiff ℝ ∞ forward := by
  refine ((contDiff_id.pow 2).add smooth_pad).sqrt fun x ↦ ?_
  exact (Real.sqrt_pos.mp (forward_pos x)).ne'
private theorem forward_eq {x : ℝ} (hx : gap ≤ x) : forward x = x := by
  simp [forward, pad_zero hx, Real.sqrt_sq (gap_pos.le.trans hx)]
def correction (z : ℂ) : ℝ := Real.arctan (z.im / forward z.re)
theorem smooth_correction : ContDiff ℝ ∞ correction :=
  Real.contDiff_arctan.comp (Complex.imCLM.contDiff.div
    (smooth_forward.comp Complex.reCLM.contDiff) (fun z ↦ (forward_pos z.re).ne'))
private def switch (x : ℝ) : ℝ := Real.smoothTransition ((x-gap)/gap)
private theorem smooth_switch : ContDiff ℝ ∞ switch :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
private theorem switch_zero {x : ℝ} (h : x ≤ gap) : switch x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) gap_pos.le)
private theorem switch_one {x : ℝ} (h : 2*gap ≤ x) : switch x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div gap_pos).mpr (by linarith))
private def logRadius (z : ℂ) : ℝ := Real.log (‖z‖^2 + pad z.re) / 2
private theorem smooth_logRadius : ContDiff ℝ ∞ logRadius := by
  refine (((contDiff_norm_sq ℝ).add (smooth_pad.comp Complex.reCLM.contDiff)).log ?_).div_const _
  intro z
  by_cases h : (z : ℂ) = 0
  · simp [h, pad_at_zero]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h))
      (Real.smoothTransition.nonneg _)).ne'
private theorem logRadius_eq {z : ℂ} (h : gap ≤ z.re) : logRadius z = Real.log ‖z‖ := by
  simp [logRadius, pad_zero h, Real.log_pow]
private def radial (z : ℂ) : ℝ :=
  switch z.re * (-logRadius z) + (1-switch z.re)*(1-z.re)
private theorem smooth_radial : ContDiff ℝ ∞ radial :=
  ((smooth_switch.comp Complex.reCLM.contDiff).mul smooth_logRadius.neg).add
    ((contDiff_const.sub (smooth_switch.comp Complex.reCLM.contDiff)).mul
      (contDiff_const.sub Complex.reCLM.contDiff))
def pegVector (p : V) : ℂ × ℝ :=
  (⟨correction p.fst, radial p.fst⟩, switch p.fst.re * p.snd + (1-switch p.fst.re))
theorem smooth_pegVector : ContDiff ℝ ∞ pegVector := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
  have hf : ContDiff ℝ ∞ (fun p : V ↦ p.fst) := contDiff_fst.comp e.contDiff
  have hs : ContDiff ℝ ∞ (fun p : V ↦ p.snd) := contDiff_snd.comp e.contDiff
  have hc := smooth_correction.comp hf
  have hr := smooth_radial.comp hf
  have hb := smooth_switch.comp (Complex.reCLM.contDiff.comp hf)
  have hℂ := (Complex.ofRealCLM.contDiff.comp hc).add
    ((Complex.ofRealCLM.contDiff.comp hr).mul (contDiff_const (c := Complex.I)))
  convert hℂ.prodMk ((hb.mul hs).add (contDiff_const.sub hb)) using 1
  funext p
  apply Prod.ext
  · apply Complex.ext <;> simp [pegVector, Function.comp_def]
  · rfl
def axial (z : ℂ) : ℂ := z / (‖z‖ : ℂ) * Complex.exp (-((correction z : ℝ) : ℂ)*Complex.I)
theorem smooth_axial {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ axial z := by
  have hd : ContDiffAt ℝ ∞ (fun v : ℂ ↦ (‖v‖ : ℂ)⁻¹) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ hz)).inv
      (by change (‖z‖ : ℂ) ≠ 0; exact_mod_cast (norm_ne_zero_iff.mpr hz))
  unfold axial
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id.mul hd).mul (Complex.contDiff_exp.contDiffAt.comp _
    (((Complex.ofRealCLM.contDiff.comp smooth_correction).neg.mul contDiff_const).contDiffAt))
private theorem correction_arg {z : ℂ} (hz : gap ≤ z.re) : correction z = z.arg := by
  rw [correction, forward_eq hz]
  rw [← Complex.tan_arg]
  exact Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (gap_pos.trans_le hz)))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (gap_pos.trans_le hz)))
theorem axial_constant {z : ℂ} (hz : gap ≤ z.re) : axial z = 1 := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz; linarith [gap_pos]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
  rw [axial, correction_arg hz, neg_mul, Complex.exp_neg]
  have he := Complex.norm_mul_exp_arg_mul_I z
  field_simp [hn, Complex.exp_ne_zero]
  linear_combination -he
private theorem patch_front {q : ℂ} (hq : ‖q‖ ≤ 1) :
    2*gap ≤ (Complex.exp (q*Complex.I)).re := by
  have hi := abs_le.mp ((Complex.abs_im_le_norm q).trans hq)
  have hr := abs_le.mp ((Complex.abs_re_le_norm q).trans hq)
  have hcos : 1/2 ≤ Real.cos q.re := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := q.re),
      mul_nonneg (by linarith : 0 ≤ 1-q.re) (by linarith : 0 ≤ 1+q.re)]
  have hexp : Real.exp (-1) ≤ Real.exp (-q.im) := Real.exp_le_exp.mpr (by linarith)
  rw [Complex.exp_re]
  simp only [Complex.mul_I_re, Complex.mul_I_im]
  have hh := mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le
  unfold gap
  linarith
private theorem correction_patch {q : ℂ} (hq : ‖q‖ ≤ 1) :
    correction (Complex.exp (q*Complex.I)) = q.re := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm q).trans hq)
  rw [correction, forward_eq (by linarith [patch_front hq, gap_pos]), Complex.exp_im,
    Complex.exp_re, Complex.mul_I_re, Complex.mul_I_im, mul_div_mul_left _ _ (Real.exp_ne_zero _),
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])]
theorem peg_patch {q : ℂ} (hq : ‖q‖ ≤ 1) (h : ℝ) : pegVector (project (q,h)) = (q,h) := by
  have hf := patch_front hq
  have hb := switch_one hf
  have hr : logRadius (Complex.exp (q*Complex.I)) = -q.im := by
    rw [logRadius_eq (by linarith [gap_pos] : gap ≤ _), Complex.norm_exp, Complex.mul_I_re,
      Real.log_exp]
  simp [pegVector, project, radial, hb, hr, correction_patch hq]
private def mix (t a b : ℝ) := (1-t)*a+t*b
private theorem mix_pos {t a b : ℝ} (ht : t ∈ Icc 0 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix t a b := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg ht.1 hb.le)
  · simpa [mix] using hb
private theorem mix_neg {t a b : ℝ} (ht : t ∈ Icc 0 1) (ha : a < 0) (hb : b < 0) :
    mix t a b < 0 := by
  have h := mix_pos ht (neg_pos.mpr ha) (neg_pos.mpr hb)
  unfold mix at *
  linarith
private theorem radial_pos {x : ℝ} (hx : x < 1) : 0 < radial (x : ℂ) := by
  rcases le_total x gap with h | h
  · simpa [radial, switch_zero h] using sub_pos.mpr hx
  · have hx0 := gap_pos.trans_le h
    have hl : logRadius (x : ℂ) < 0 := by
      rw [logRadius_eq (by exact h), Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact Real.log_neg hx0 hx
    have hs : switch x ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    simpa [mix, radial, add_comm] using mix_pos hs (sub_pos.mpr hx) (neg_pos.mpr hl)
private theorem radial_neg {x : ℝ} (hx : 1 < x) : radial (x : ℂ) < 0 := by
  have hf : 2*gap ≤ x := gap_small.trans hx.le
  have hr : gap ≤ x := by linarith [gap_pos]
  have hx0 : 0 ≤ x := by linarith
  simp [radial, switch_one hf, logRadius_eq (by exact hr : gap ≤ (x : ℂ).re),
    Real.norm_of_nonneg hx0, Real.log_pos hx]
def rotatedPeg (p : V) : ℂ × ℝ := (⟨p.fst.im, 1-p.fst.re⟩, p.snd)
def pegHomotopy (z : ℝ × V) : ℂ × ℝ := (1-z.1) • rotatedPeg z.2 + z.1 • pegVector z.2
theorem pegHomotopy_avoids {p : V} (hp : p ≠ peg) {t : ℝ} (ht : t ∈ Icc 0 1) :
    pegHomotopy (t,p) ≠ 0 := by
  intro he
  have a := congrArg (fun v : ℂ × ℝ ↦ v.1.re) he
  have b := congrArg (fun v : ℂ × ℝ ↦ v.1.im) he
  have c := congrArg (fun v : ℂ × ℝ ↦ v.2) he
  change ((1-t) • (rotatedPeg p).1 + t • (pegVector p).1).re = 0 at a
  change ((1-t) • (rotatedPeg p).1 + t • (pegVector p).1).im = 0 at b
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at a
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at b
  change mix t p.fst.im (correction p.fst) = 0 at a
  change mix t (1-p.fst.re) (radial p.fst) = 0 at b
  change mix t p.snd (switch p.fst.re * p.snd + (1-switch p.fst.re)) = 0 at c
  have him : p.fst.im = 0 := by
    rcases lt_trichotomy p.fst.im 0 with hn | h0 | hn
    · exact ((mix_neg ht hn (Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos hn (forward_pos _)))).ne a).elim
    · exact h0
    · exact ((mix_pos ht hn (Real.arctan_pos.mpr (div_pos hn (forward_pos _)))).ne' a).elim
  have hz : p.fst = (p.fst.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hre : p.fst.re = 1 := by
    rw [hz] at b
    rcases lt_trichotomy p.fst.re 1 with hn | h0 | hn
    · exact ((mix_pos ht (sub_pos.mpr hn) (radial_pos hn)).ne' b).elim
    · exact h0
    · exact ((mix_neg ht (sub_neg.mpr hn) (radial_neg hn)).ne b).elim
  have hh : p.snd = 0 := by
    rw [hre, switch_one gap_small] at c
    simp [mix] at c
    linarith
  apply hp
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).injective
    (Prod.ext (hz.trans (by rw [hre]; norm_num [peg])) hh)
theorem pegVector_ne_zero {p : V} (hp : p ≠ peg) : pegVector p ≠ 0 := by
  simpa [pegHomotopy] using pegHomotopy_avoids hp (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
theorem peg_height_one {p : V} (h : p.snd = 1) : (pegVector p).2 = 1 := by
  simp [pegVector, h]
theorem axial_locally_constant {p : V} (h : (pegVector p).2 ≤ 0) :
    axial =ᶠ[𝓝 p.fst] fun _ ↦ 1 := by
  have hx : gap < p.fst.re := by
    by_contra! hh
    have hy : (pegVector p).2 = 1 := by simp [pegVector, switch_zero hh]
    linarith
  filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hx] with z hz
  exact axial_constant (le_of_lt hz)
theorem project_period (q : ℂ) (h : ℝ) :
    project (((2*Real.pi : ℝ) : ℂ)+q,h) = project (q,h) := by
  simp [project, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
theorem pegVector_left {w : ℂ} (h : ‖left w‖ ≤ 1) : pegVector (surface w) = leaf (left w) := by
  rw [surface, cover_left h]
  exact peg_patch (horiz_le _) _
theorem pegVector_right {w : ℂ} (h : ‖right w‖ ≤ 1) : pegVector (surface w) = leaf (right w) := by
  rw [norm_right] at h
  rw [surface, cover_right h, project_period]
  exact peg_patch (horiz_le _) _
theorem correction_left {w : ℂ} (h : ‖left w‖ ≤ 1) : correction (surface w).fst = (horiz (left w)).re := by
  rw [surface, cover_left h]
  exact correction_patch (horiz_le _)
theorem correction_right {w : ℂ} (h : ‖right w‖ ≤ 1) : correction (surface w).fst = (horiz (right w)).re := by
  rw [norm_right] at h
  rw [surface, cover_right h, project_period]
  exact correction_patch (horiz_le _)
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux
open Set Metric Filter Topology MeasureTheory TypeIISurface
open scoped ContDiff ComplexConjugate
noncomputable section
def jacobian (f : ℂ → ℂ) (w : ℂ) : ℝ :=
  let D := fderiv ℝ f w
  (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re
def density (w : ℂ) : ℝ := weight (sphereCoord w) * jacobian (stereo ∘ sphereCoord) w
def angle (w : ℂ) : ℝ := (cover w).1.re / (2 * Real.pi)
private def sheetAngle (v : ℂ) : ℝ := (horiz v).re / (2 * Real.pi)
theorem smooth_angle : ContDiff ℝ ∞ angle :=
  (Complex.reCLM.contDiff.comp smooth_cover.fst).div_const _
private theorem sheet_separation (w : ℂ) : 6 ≤ ‖left w‖ + ‖right w‖ := by
  rw [norm_right]
  exact separation w
private theorem stereo_near {f : ℂ → ℂ} {w : ℂ} (hf : Continuous f) (hw : ‖f w‖ < 1/3)
    (hs : ∀ v, ‖f v‖ ≤ 1 → sphereCoord v = leaf (f v)) :
    (stereo ∘ sphereCoord) =ᶠ[𝓝 w] f := by
  filter_upwards [(hf.norm.isOpen_preimage _ isOpen_Iio).mem_nhds hw] with v hv
  have ht : ‖f v‖ < 1/3 := hv
  simp only [Function.comp_apply, hs v (by linarith), stereo_leaf_small ht]
private theorem jac_left (w : ℂ) : jacobian left w = 1 := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) w).add_const (3:ℂ)).fderiv
  change fderiv ℝ left w = ContinuousLinearMap.id ℝ ℂ at h
  simp [jacobian, h]
private theorem jac_right (w : ℂ) : jacobian right w = -1 := by
  have h := ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w
    ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const (3:ℂ))).neg).fderiv
  change fderiv ℝ right w = -(Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.id ℝ ℂ)) at h
  simp [jacobian, h]
private theorem density_left {w : ℂ} (hl : ‖left w‖ ≤ 1) : density w = kernel (left w) := by
  rw [density, sphere_left hl]
  rcases lt_or_ge (‖left w‖) (1/4) with h | h
  · have ht : ‖left w‖ < 1/3 := by linarith
    have he : fderiv ℝ (stereo ∘ sphereCoord) w = fderiv ℝ left w :=
      (stereo_near smooth_left.continuous ht (fun _ ↦ sphere_left)).fderiv_eq
    rw [weight_leaf_small ht]
    unfold jacobian
    rw [he]
    change _ * jacobian left w = _
    rw [jac_left, mul_one]
  · rw [weight_leaf_large h, kernel_zero h, zero_mul]
private theorem density_right {w : ℂ} (hr : ‖right w‖ ≤ 1) : density w = -kernel (right w) := by
  rw [density, sphere_right hr]
  rcases lt_or_ge (‖right w‖) (1/4) with h | h
  · have ht : ‖right w‖ < 1/3 := by linarith
    have he : fderiv ℝ (stereo ∘ sphereCoord) w = fderiv ℝ right w :=
      (stereo_near smooth_right.continuous ht (fun _ ↦ sphere_right)).fderiv_eq
    rw [weight_leaf_small ht]
    unfold jacobian
    rw [he]
    change _ * jacobian right w = _
    rw [jac_right]; ring
  · rw [weight_leaf_large h, kernel_zero h, zero_mul, neg_zero]
theorem density_eq (w : ℂ) : density w = kernel (left w) - kernel (right w) := by
  have hs := sheet_separation w
  rcases le_total (‖left w‖) 1 with hl | hl
  · rw [density_left hl, kernel_zero (show 1/4 ≤ ‖right w‖ by linarith), sub_zero]
  rcases le_total (‖right w‖) 1 with hr | hr
  · rw [density_right hr, kernel_zero (show 1/4 ≤ ‖left w‖ by linarith), zero_sub]
  · simp [density, sphere_else hl hr, weight_north,
      kernel_zero (show 1/4 ≤ ‖left w‖ by linarith),
      kernel_zero (show 1/4 ≤ ‖right w‖ by linarith)]
private def moment (v : ℂ) := sheetAngle v * kernel v
private theorem moment_zero {v : ℂ} (h : 1/4 ≤ ‖v‖) : moment v = 0 := by
  simp [moment, kernel_zero h]
private theorem deck_left {w : ℂ} (hl : ‖left w‖ ≤ 1) : angle w = sheetAngle (left w) := by
  simp [angle, cover_left hl, sheetAngle]
private theorem deck_right {w : ℂ} (hr : ‖right w‖ ≤ 1) : angle w = 1 + sheetAngle (right w) := by
  rw [norm_right] at hr
  simp only [angle, cover_right hr, Complex.add_re, Complex.ofReal_re, sheetAngle, add_div]
  rw [div_self (by positivity : (2:ℝ)*Real.pi ≠ 0)]
private theorem angle_density (w : ℂ) :
    angle w * density w = moment (left w) - moment (right w) - kernel (right w) := by
  have hs := sheet_separation w
  rcases le_total (‖left w‖) 1 with hl | hl
  · have hr : 1/4 ≤ ‖right w‖ := by linarith
    simp [deck_left hl, density_left hl, kernel_zero hr, moment]
  rcases le_total (‖right w‖) 1 with hr | hr
  · rw [deck_right hr, density_right hr, moment_zero (by linarith : 1/4 ≤ ‖left w‖), moment]
    ring
  · have hl' : 1/4 ≤ ‖left w‖ := by linarith
    have hr' : 1/4 ≤ ‖right w‖ := by linarith
    simp [density_eq, moment_zero hl', moment_zero hr', kernel_zero hl', kernel_zero hr']
private theorem integrable_left {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun w ↦ f (left w)) := hf.comp_add_right 3
theorem integrable_right {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun w ↦ f (right w)) := by
  have hn := hf.comp_neg
  have hc := Complex.conjLIE.measurePreserving.integrable_comp_of_integrable hn
  exact hc.comp_sub_right 3
private theorem integral_left (f : ℂ → ℝ) :
    ∫ w, f (left w) = ∫ w, f w := integral_add_right_eq_self f 3
theorem integral_right (f : ℂ → ℝ) :
    ∫ w, f (right w) = ∫ w, f w := by
  calc
    ∫ w, f (right w) = ∫ w : ℂ, f (-conj w) := integral_sub_right_eq_self (fun v : ℂ ↦ f (-conj v)) 3
    _ = ∫ w : ℂ, f (-w) := Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding (fun v : ℂ ↦ f (-v))
    _ = ∫ w, f w := integral_neg_eq_self _ _
private theorem int_kernel : Integrable kernel :=
  kernel_smooth.continuous.integrable_of_hasCompactSupport kernel_compact
private theorem int_moment : Integrable moment := by
  have hc : Continuous sheetAngle :=
    (Complex.continuous_re.comp smooth_horiz.continuous).div_const _
  exact (hc.mul kernel_smooth.continuous).integrable_of_hasCompactSupport
    (kernel_compact.mul_left)
theorem integrable_density : Integrable density := by
  simp_rw [funext density_eq]
  exact (integrable_left int_kernel).sub (integrable_right int_kernel)
theorem integrable_angle_density : Integrable (fun w ↦ angle w * density w) := by
  simp_rw [funext angle_density]
  exact ((integrable_left int_moment).sub (integrable_right int_moment)).sub
    (integrable_right int_kernel)
theorem integral_density : ∫ w, density w = 0 := by
  simp_rw [density_eq]
  rw [integral_sub (integrable_left int_kernel) (integrable_right int_kernel),
    integral_left, integral_right, sub_self]
theorem integral_angle_density : ∫ w, angle w * density w = -1 := by
  simp_rw [angle_density]
  have hm : Integrable (fun w ↦ moment (left w) - moment (right w)) :=
    (integrable_left int_moment).sub (integrable_right int_moment)
  rw [integral_sub hm
      (integrable_right int_kernel),
    integral_sub (integrable_left int_moment) (integrable_right int_moment),
    integral_left, integral_right, integral_right, kernel_integral, sub_self, zero_sub]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians
open Set Metric Filter Topology MeasureTheory TypeIISurface TypeIIFlux
open scoped ContDiff ComplexConjugate
noncomputable section
def unitVector (p : ℂ × ℝ) : ℂ × ℝ := ‖WithLp.toLp 2 p‖⁻¹ • p
private theorem toLp_ne_zero {p : ℂ × ℝ} (h : p ≠ 0) : WithLp.toLp 2 p ≠ 0 :=
  by simpa using h
theorem smooth_unitVector {p : ℂ × ℝ} (h : p ≠ 0) : ContDiffAt ℝ ∞ unitVector p := by
  have hc : ContDiffAt ℝ ∞ (WithLp.toLp 2 : ℂ × ℝ → V) p :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.contDiffAt
  exact (((contDiffAt_norm ℝ (toLp_ne_zero h)).comp p hc).inv
    (norm_ne_zero_iff.mpr (toLp_ne_zero h))).smul contDiffAt_id
theorem unitVector_leaf (v : ℂ) : unitVector (leaf v) = leaf v := by
  have he := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (leaf v))
  change ‖WithLp.toLp 2 (leaf v)‖^2 = ‖horiz v‖^2 + ‖height v‖^2 at he
  rw [Real.norm_eq_abs, sq_abs, on_sphere] at he
  have h : ‖WithLp.toLp 2 (leaf v)‖ = 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 (leaf v))]
  simp [unitVector, h]
def pegSphere (p : V) : ℂ × ℝ := unitVector (pegVector p)
theorem smooth_pegSphere {p : V} (h : p ≠ peg) : ContDiffAt ℝ ∞ pegSphere p :=
  (smooth_unitVector (pegVector_ne_zero h)).comp _ smooth_pegVector.contDiffAt
theorem pegSphere_front {p : V} (h : (pegSphere p).2 ≤ 0) (hp : p ≠ peg) :
    axial =ᶠ[𝓝 p.fst] fun _ ↦ 1 := by
  apply axial_locally_constant
  change ‖WithLp.toLp 2 (pegVector p)‖⁻¹ * (pegVector p).2 ≤ 0 at h
  exact nonpos_of_mul_nonpos_right h
    (inv_pos.mpr (norm_pos_iff.mpr (toLp_ne_zero (pegVector_ne_zero hp))))
theorem pegSphere_left {w : ℂ} (h : ‖left w‖ ≤ 1) : pegSphere (surface w) = leaf (left w) := by
  rw [pegSphere, pegVector_left h, unitVector_leaf]
theorem pegSphere_right {w : ℂ} (h : ‖right w‖ ≤ 1) : pegSphere (surface w) = leaf (right w) := by
  rw [pegSphere, pegVector_right h, unitVector_leaf]
theorem pegSphere_upper {p : V} (h : p.snd = 1) : 0 ≤ (pegSphere p).2 := by
  change 0 ≤ ‖WithLp.toLp 2 (pegVector p)‖⁻¹ * (pegVector p).2
  rw [peg_height_one h, mul_one]
  positivity
def turns (s : ℝ) := Complex.exp ((2*Real.pi*s : ℝ)*Complex.I)
theorem smooth_turns : ContDiff ℝ ∞ turns :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const)
private theorem phase_exp (q : ℂ) :
    Complex.exp (q*Complex.I) / (‖Complex.exp (q*Complex.I)‖ : ℂ) =
      Complex.exp ((q.re : ℂ)*Complex.I) := by
  rw [div_eq_iff (by exact_mod_cast (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))),
    Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp
def lift (w : ℂ) := ((cover w).1.re - correction (surface w).fst) / (2*Real.pi)
theorem smooth_lift : ContDiff ℝ ∞ lift := by
  have hf : ContDiff ℝ ∞ (fun p : V ↦ p.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff
  exact ((Complex.reCLM.contDiff.comp smooth_cover.fst).sub
    (smooth_correction.comp (hf.comp smooth_surface))).div_const _
theorem lift_projects (w : ℂ) : turns (lift w) = axial (surface w).fst := by
  unfold turns lift axial
  have hc (a : ℝ) : 2 * Real.pi * (a / (2 * Real.pi)) = a := by
    field_simp [Real.pi_ne_zero]
  rw [hc]
  rw [show (surface w).fst = Complex.exp ((cover w).1*Complex.I) from rfl, phase_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem lift_left {w : ℂ} (h : ‖left w‖ ≤ 1) : lift w = 0 := by
  simp [lift, correction_left h, cover_left h]
theorem lift_right {w : ℂ} (h : ‖right w‖ ≤ 1) : lift w = 1 := by
  have hw := (norm_right w) ▸ h
  rw [lift, correction_right h, cover_right hw]
  simp [Real.pi_ne_zero]
def boundarySphere (w : ℂ) : ℂ × ℝ := pegSphere (surface w)
theorem smooth_boundarySphere : ContDiff ℝ ∞ boundarySphere :=
  contDiff_iff_contDiffAt.mpr fun w ↦ (smooth_pegSphere (misses_peg w)).comp w smooth_surface.contDiffAt
def boundaryDensity (w : ℂ) := weight (boundarySphere w) * jacobian (stereo ∘ boundarySphere) w
theorem weight_upper {p : ℂ × ℝ} (h : 0 ≤ p.2) : weight p = 0 := by
  have h0 : southWeight p = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
  simp [weight, h0]
private theorem near_sheet {f : ℂ → ℂ} {w : ℂ} (hf : Continuous f) (h : ‖f w‖ < 1)
    (hl : ∀ v, ‖f v‖ ≤ 1 → boundarySphere v = leaf (f v))
    (hs : ∀ v, ‖f v‖ ≤ 1 → sphereCoord v = leaf (f v)) :
    boundarySphere =ᶠ[𝓝 w] sphereCoord := by
  filter_upwards [(hf.norm.isOpen_preimage _ isOpen_Iio).mem_nhds h] with v hv
  exact (hl v (le_of_lt hv)).trans (hs v (le_of_lt hv)).symm
private theorem density_congr {w : ℂ} (h : boundarySphere =ᶠ[𝓝 w] sphereCoord) :
    boundaryDensity w = density w := by
  have he := h.fun_comp stereo
  unfold boundaryDensity density jacobian
  rw [h.eq_of_nhds, he.fderiv_eq]
theorem boundaryDensity_eq (w : ℂ) : boundaryDensity w = kernel (left w) - kernel (right w) := by
  rw [← density_eq]
  rcases lt_or_ge (‖left w‖) 1 with hl | hl
  · exact density_congr (near_sheet smooth_left.continuous hl (fun _ ↦ pegSphere_left)
      (fun _ ↦ sphere_left))
  rcases lt_or_ge (‖right w‖) 1 with hr | hr
  · exact density_congr (near_sheet smooth_right.continuous hr (fun _ ↦ pegSphere_right)
      (fun _ ↦ sphere_right))
  · have h : (surface w).snd = 1 := by
      rw [surface, cover_else hl ((norm_right w) ▸ hr)]
      rfl
    simp [boundaryDensity, density, boundarySphere, weight_upper (pegSphere_upper h),
      sphere_else hl hr, weight_north]
theorem lift_density (w : ℂ) : lift w * boundaryDensity w = -kernel (right w) := by
  have hs := separation w
  rw [← norm_right] at hs
  rcases le_total (‖left w‖) 1 with hl | hl
  · simp [lift_left hl, kernel_zero (by linarith : 1/4 ≤ ‖right w‖)]
  rcases le_total (‖right w‖) 1 with hr | hr
  · simp [lift_right hr, boundaryDensity_eq, kernel_zero (by linarith : 1/4 ≤ ‖left w‖)]
  · simp [boundaryDensity_eq, kernel_zero (by linarith : 1/4 ≤ ‖left w‖),
      kernel_zero (by linarith : 1/4 ≤ ‖right w‖)]
theorem integral_lift_density : (∫ w, lift w * boundaryDensity w) = -1 := by
  simp_rw [lift_density]
  rw [integral_neg, TypeIIFlux.integral_right, kernel_integral]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICap
open Set Metric Topology Filter MeasureTheory TypeIISurface TypeIIFlux TypeIIMeridians
open scoped ContDiff
noncomputable section
abbrev Domain := ℝ × ℂ
def ramp (t : ℝ) := Real.smoothTransition (3*t-2)
def release (t : ℝ) := 1-Real.smoothTransition (3*t)
theorem smooth_ramp : ContDiff ℝ ∞ ramp := Real.smoothTransition.contDiff.comp
  ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem smooth_release : ContDiff ℝ ∞ release :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
def capLift (p : Domain) := ramp p.1 * lift p.2
def capSphere (p : Domain) := pegSphere (eraseTunnel (release p.1, p.2))
theorem smooth_capLift : ContDiff ℝ ∞ capLift :=
  (smooth_ramp.comp contDiff_fst).mul (smooth_lift.comp contDiff_snd)
theorem smooth_capSphere : ContDiff ℝ ∞ capSphere := by
  have he : ContDiff ℝ ∞ (fun p : Domain ↦ eraseTunnel (release p.1,p.2)) :=
    smooth_eraseTunnel.comp ((smooth_release.comp contDiff_fst).prodMk contDiff_snd)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (smooth_pegSphere (eraseTunnel_avoids (release p.1) p.2)).comp p he.contDiffAt
theorem cap_bottom (w : ℂ) :
    turns (capLift (0,w)) = 1 ∧ capSphere (0,w) = pegSphere mark := by
  have r0 : ramp 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h0 : release 0 = 1 := by simp [release]
  simp [capLift, capSphere, turns, r0, h0, eraseTunnel_end]
theorem cap_top (w : ℂ) :
    turns (capLift (1,w)) = axial (surface w).fst ∧ capSphere (1,w) = pegSphere (surface w) := by
  have r1 : ramp 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h1 : release 1 = 0 := by
    simp [release, Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 3 by norm_num)]
  simp [capLift, capSphere, r1, h1, eraseTunnel_start, lift_projects]
theorem cap_border (t : ℝ) {w : ℂ} (h : 6 ≤ |w.re| ∨ 6 ≤ |w.im|) :
    capLift (t,w) = 0 ∧ capSphere (t,w) = pegSphere mark := by
  have hw : 6 ≤ ‖w‖ := h.elim (fun a ↦ a.trans (Complex.abs_re_le_norm w))
    (fun a ↦ a.trans (Complex.abs_im_le_norm w))
  have hl : lift w = 0 := by simp [lift, cover_exterior hw, surface_exterior hw, mark, correction]
  simp [capLift, capSphere, hl, eraseTunnel_border _ h]
private theorem ramp_early {t : ℝ} (ht : t < 2/3) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem release_late {t : ℝ} (ht : 1/3 < t) : release t = 0 := by
  rw [release, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
def coordinateVolume (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  ⟨⟨Matrix.detRowAlternating.toMultilinearMap, by
    change Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)
    fun_prop⟩, Matrix.detRowAlternating.map_eq_zero_of_eq'⟩
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def meridianForm (a : X → ℝ) (u : X → ℂ × ℝ) (p : X) : X [⋀^Fin 3]→L[ℝ] ℝ :=
  let D := fderiv ℝ (stereo ∘ u) p
  weight (u p) • (coordinateVolume 3).compContinuousLinearMap (ContinuousLinearMap.pi
    ![fderiv ℝ a p, Complex.reCLM.comp D, Complex.imCLM.comp D])
private def area (z y : ℂ) := z.re*y.im-z.im*y.re
theorem meridianForm_eval (a : X → ℝ) (u : X → ℂ × ℝ) (p : X) (v : Fin 3 → X) :
    meridianForm a u p v =
      let A := fderiv ℝ a p
      let D := fderiv ℝ (stereo ∘ u) p
      weight (u p) * (A (v 0)*area (D (v 1)) (D (v 2)) -
        A (v 1)*area (D (v 0)) (D (v 2)) + A (v 2)*area (D (v 0)) (D (v 1))) := by
  let A := fderiv ℝ a p
  let D := fderiv ℝ (stereo ∘ u) p
  change weight _ * (Matrix.of (fun i j : Fin 3 ↦
    (![A, Complex.reCLM.comp D, Complex.imCLM.comp D] j) (v i))).det = _
  congr 1
  simp [Matrix.det_fin_three, area, A, D]
  ring
def frame : Fin 3 → Domain := ![(1,0),(0,1),(0,Complex.I)]
def capDensity (p : Domain) := meridianForm capLift capSphere p frame
private theorem time_derivative (t : ℝ) (w : ℂ) :
    fderiv ℝ capLift (t,w) (1,0) = deriv ramp t * lift w := by
  have hh := (smooth_capLift.differentiable (by simp) (t,w)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
  exact hh.deriv.symm.trans ((smooth_ramp.differentiable (by simp) t).hasDerivAt.mul_const (lift w)).deriv
private theorem ramp_early_near {t : ℝ} (ht : t ≤ 1/2) : ramp =ᶠ[𝓝 t] fun _ ↦ 0 := by
  filter_upwards [gt_mem_nhds (show t < 2/3 by linarith)] with y hy
  exact ramp_early hy
private theorem early_density (t : ℝ) (w : ℂ) (ht : t ≤ 1/2) : capDensity (t,w) = 0 := by
  have h : capLift =ᶠ[𝓝 (t,w)] fun _ ↦ 0 := by
    filter_upwards [(continuousAt_fst (p := (t,w))).eventually (ramp_early_near ht)] with p hp
    change ramp p.1 = 0 at hp
    simp [capLift, hp]
  rw [capDensity, meridianForm_eval, h.fderiv_eq]
  simp
private theorem late_germ (t : ℝ) (w : ℂ) (ht : 1/2 ≤ t) :
    capSphere =ᶠ[𝓝 (t,w)] (boundarySphere ∘ Prod.snd) := by
  filter_upwards [(continuousAt_fst (p := (t,w))).eventually
    (lt_mem_nhds (show 1/3 < t by linarith))] with p hp
  change 1/3 < p.1 at hp
  simp [capSphere, release_late hp, eraseTunnel_start, boundarySphere]
theorem density_formula (t : ℝ) (w : ℂ) :
    capDensity (t,w) = deriv ramp t * (lift w * boundaryDensity w) := by
  rcases le_total t (1/2) with ht | ht
  · rw [early_density t w ht, (ramp_early_near ht).deriv_eq, deriv_const, zero_mul]
  · have hg := late_germ t w ht
    have hf := smooth_stereo.comp smooth_boundarySphere
    have hd : fderiv ℝ (stereo ∘ capSphere) (t,w) =
        (fderiv ℝ (stereo ∘ boundarySphere) w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) := by
      rw [(hg.fun_comp stereo).fderiv_eq]
      change fderiv ℝ ((stereo ∘ boundarySphere) ∘ (Prod.snd : Domain → ℂ)) (t,w) = _
      exact fderiv_comp (t,w) (hf.differentiable (by simp) w) differentiableAt_snd |>.trans (by rw [fderiv_snd])
    rw [capDensity, meridianForm_eval, hg.eq_of_nhds, hd]
    simp [frame, area, time_derivative, boundaryDensity, jacobian]
    ring
theorem cap_integral : (∫ t in (0:ℝ)..1, ∫ w, capDensity (t,w)) = -1 := by
  have ht (t : ℝ) : (∫ w, capDensity (t,w)) = -deriv ramp t := by
    simp_rw [density_formula]
    rw [integral_const_mul, integral_lift_density]
    ring
  simp_rw [ht]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun t _ ↦ smooth_ramp.differentiable (by simp) t)
      ((smooth_ramp.continuous_deriv (by simp)).intervalIntegrable _ _)]
  norm_num [ramp, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.zero_of_nonpos (show -(2:ℝ) ≤ 0 by norm_num)]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICap
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICap
open Set Topology Filter TypeIISurface TypeIIFlux TypeIIMeridians
open scoped ContDiff
noncomputable section
abbrev Target := ℂ × (ℂ × ℝ)
def physical (p : V) : Target := (axial p.fst, pegSphere p)
def pair (r : ℝ) (w : ℂ) : Target := (turns (capLift (r,w)), capSphere (r,w))
def target : Target := (-1,0,-1)
theorem physical_avoids {p : V} (hp : p ≠ peg) : physical p ≠ target := by
  intro h
  have a := congrArg Prod.fst h
  have b := congrArg (fun v : Target ↦ v.2.2) h
  change (pegSphere p).2 = -1 at b
  have e := (pegSphere_front (by linarith : (pegSphere p).2 ≤ 0) hp).eq_of_nhds
  change axial p.fst = -1 at a
  rw [show axial p.fst = 1 from e] at a
  norm_num at a
theorem pair_top (r : ℝ) (hr : 1 ≤ r) (w : ℂ) : pair r w = physical (surface w) := by
  have h1 : ramp r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h0 : release r = 0 := by
    rw [release, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  simp [pair, physical, capLift, capSphere, h1, h0, eraseTunnel_start, lift_projects]
theorem pair_bottom (r : ℝ) (hr : r ≤ 0) (w : ℂ) : pair r w = physical mark := by
  have h0 : ramp r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : release r = 1 := by
    rw [release, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  simp [pair, physical, capLift, capSphere, h0, h1, eraseTunnel_end, turns, axial, mark, correction]
theorem pair_border (r : ℝ) {w : ℂ} (h : 6 ≤ |w.re| ∨ 6 ≤ |w.im|) :
    pair r w = physical mark := by
  rcases cap_border r h with ⟨h₁,h₂⟩
  simp [pair, h₁, h₂, turns, physical, mark, axial, correction]
private theorem half_transition (x : ℝ) : Real.smoothTransition x = 1/2 ↔ x = 1/2 := by
  constructor
  · intro h
    have hp : 0 < x := by
      by_contra! hn
      rw [Real.smoothTransition.zero_of_nonpos hn] at h
      norm_num at h
    have hq : x < 1 := by
      by_contra! hn
      rw [Real.smoothTransition.one_of_one_le hn] at h
      norm_num at h
    rw [Real.smoothTransition, div_eq_iff (Real.smoothTransition.pos_denom x).ne'] at h
    have he : expNegInvGlue x = expNegInvGlue (1-x) := by linarith
    simp [expNegInvGlue, hp.not_ge, (sub_pos.mpr hq).not_ge] at he
    linarith
  · rintro rfl
    rw [Real.smoothTransition, div_eq_iff (Real.smoothTransition.pos_denom _).ne',
      show 1-(1/2:ℝ) = 1/2 by norm_num]
    ring
private theorem half_turn (s : ℝ) (hs : s ∈ Icc 0 1) : turns s = -1 ↔ s = 1/2 := by
  constructor
  · intro h
    rw [turns, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k,hk⟩ := h
    have hi := congrArg Complex.im hk
    simp at hi
    have he : 2*s = 1+2*(k:ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linear_combination hi
    have hmin : (-1:ℝ) < (k:ℝ) := by linarith [hs.1]
    have hmax : (k:ℝ) < 1 := by linarith [hs.2]
    norm_cast at hmin hmax
    have : k = 0 := by omega
    simp [this] at he
    linarith
  · rintro rfl
    rw [turns, show 2*Real.pi*(1/2) = Real.pi by ring, Complex.exp_pi_mul_I]
private theorem leaf_zero : leaf 0 = (0,-1) := by
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (by simp [bump]))
  simp [leaf,horiz,height,denom,hb]
private theorem right_south {w : ℂ} (hr : ‖right w‖ ≤ 1) :
    pegSphere (surface w) = (0,-1) ↔ w = 3 := by
  rw [pegSphere_right hr]
  constructor
  · intro h
    rcases Prod.mk.inj (show (horiz (right w),height (right w)) = (0,-1) from h) with ⟨hz,hh⟩
    apply (second_ray w).mp
    rw [cover_right (by rwa [← norm_right]), hz, hh, add_zero]
    norm_num
  · rintro rfl
    simpa [right] using leaf_zero
theorem pair_crossing (r : ℝ) (w : ℂ) : pair r w = target ↔ r = 5/6 ∧ w = 3 := by
  constructor
  · intro he
    rcases Prod.mk.inj (show (turns (ramp r*lift w),capSphere (r,w)) = (-1,0,-1) from he)
      with ⟨ha,hb⟩
    have h0 : 2/3 < r := by
      by_contra! h
      rw [show ramp r = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)] at ha
      norm_num [turns] at ha
    have hrel : release r = 0 := by
      rw [release, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    rw [capSphere, hrel, eraseTunnel_start] at hb
    by_cases hleft : ‖left w‖ ≤ 1
    · rw [lift_left hleft] at ha
      norm_num [turns] at ha
    by_cases hright : ‖right w‖ ≤ 1
    · have hw := (right_south hright).mp hb
      rw [lift_right hright, mul_one] at ha
      have hhalf := (half_turn _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).mp ha
      have ht := (half_transition _).mp hhalf
      exact ⟨by linarith, hw⟩
    · have hp : (surface w).snd = 1 := by
        rw [surface, cover_else (le_of_not_ge hleft) ((norm_right w) ▸ (le_of_not_ge hright))]
        rfl
      have hge := pegSphere_upper hp
      rw [hb] at hge
      norm_num at hge
  · rintro ⟨rfl,rfl⟩
    have hr : ‖right 3‖ ≤ 1 := by norm_num [right]
    have ht : ramp (5/6) = 1/2 := (half_transition _).mpr (by norm_num)
    have hrel : release (5/6) = 0 := by
      rw [release, Real.smoothTransition.one_of_one_le (by norm_num), sub_self]
    simp only [pair, target, capLift, ht, lift_right hr, mul_one, (half_turn _ (by norm_num : (1/2:ℝ) ∈ Icc 0 1)).mpr rfl,
      capSphere, hrel, eraseTunnel_start, (right_south hr).mpr rfl]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICap
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush.Model
open Set Metric TypeIISurface
open scoped unitInterval ContDiff
noncomputable section
variable (M : Model)
def clearance (x : V) := min (M.R-‖x‖) (min (‖x.fst‖-M.r) (min (‖x-peg‖-M.r) (‖x-mark‖-M.r/2)))
def region : Set V := {x | 0 ≤ M.clearance x}
theorem continuous_clearance : Continuous M.clearance :=
  (continuous_const.sub continuous_norm).min ((((WithLp.continuous_fst 2 ℂ ℝ).norm).sub continuous_const).min
    ((((continuous_id.sub continuous_const).norm).sub continuous_const).min
      (((continuous_id.sub continuous_const).norm).sub continuous_const)))
theorem compact_region : IsCompact M.region :=
  (isCompact_closedBall (0 : V) M.R).of_isClosed_subset
    (isClosed_le continuous_const M.continuous_clearance)
    (fun _ hx ↦ mem_closedBall_zero_iff.mpr (sub_nonneg.mp (hx.trans (min_le_left ..))))
theorem clearance_frontier {x : V} (hx : x ∈ frontier M.region) : M.clearance x ≤ 0 := by
  by_contra! h
  have hs : {y | 0 < M.clearance y} ⊆ M.region := fun y (hy : 0 < M.clearance y) ↦
    show 0 ≤ M.clearance y from hy.le
  exact hx.2 (interior_maximal hs (isOpen_lt continuous_const M.continuous_clearance) h)
theorem fixed_collar (s : ℝ) (x : V) (hx : M.clearance x < M.r/3) : M.move (s,1) x = x := by
  by_cases hs : s ∈ Icc (0:ℝ) 1
  · let u : I := ⟨s,hs⟩
    unfold clearance at hx
    simp only [min_lt_iff] at hx
    rcases hx with h | h | h | h
    · exact M.exterior u 1 x (by linarith [M.positive])
    · exact M.tunnel u 1 x (by linarith [M.positive])
    · exact M.stationaryBall u 1 x (by linarith [M.positive])
    · exact M.return_mark u x (by linarith [M.positive])
  · have h : s < 0 ∨ 1 < s := by simpa only [mem_Icc,not_and_or,not_le] using hs
    rw [M.parameter_collar s 1 (h.imp (by intro; linarith) (by intro; linarith))]
    rfl
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush.Model
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICollar
open Set Metric Topology Filter TypeIISurface TypeIIFlux TypeIIMeridians TypeIICap TypeIIPush
open scoped unitInterval ContDiff
noncomputable section
variable (M : Model)
def radius (x : V) := ‖x-mark‖
private theorem mark_norm : ‖mark‖ ≤ 3/2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 mark
  change ‖mark‖^2 = ‖(1:ℂ)‖^2 + ‖(1:ℝ)‖^2 at h
  simp only [norm_one, one_pow] at h
  nlinarith [norm_nonneg mark]
private theorem mark_peg : ‖mark-peg‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (mark-peg)
  change ‖mark-peg‖^2 = ‖(1:ℂ)-1‖^2 + ‖(1:ℝ)-0‖^2 at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (mark-peg)]
theorem distance_bounds (x : V) :
    ‖x‖ ≤ 3/2+radius x ∧ 1 ≤ ‖x.fst‖+radius x ∧ 1 ≤ ‖x-peg‖+radius x := by
  have he := norm_add_le (x-mark) mark
  rw [sub_add_cancel] at he
  have h := norm_sub_norm_le (1:ℂ) x.fst
  rw [norm_sub_rev, norm_one] at h
  have hv : ‖x.fst-1‖ ≤ ‖x-mark‖ := WithLp.norm_fst_le ℂ (x-mark)
  have hp := norm_sub_le_norm_sub_add_norm_sub mark x peg
  rw [mark_peg, norm_sub_rev mark x] at hp
  unfold radius
  exact ⟨by linarith [mark_norm], by linarith, by linarith⟩
theorem region_bounds {x : V} (hx : x ∈ M.region) :
    M.r ≤ ‖x.fst‖ ∧ M.r ≤ ‖x-peg‖ ∧ M.r/2 ≤ radius x := by
  change 0 ≤ M.clearance x at hx
  unfold Model.clearance at hx
  simp only [le_min_iff, sub_nonneg] at hx
  exact hx.2
def flattenScale (r : ℝ) := Real.smoothTransition ((4*r-3*M.r)/M.r)
def flatten (x : V) := mark + flattenScale M (radius x) • (x-mark)
def capRadius (x : V) := 8*(radius x-M.r/2)/M.r
theorem flatten_inner {x : V} (hx : radius x ≤ 3*M.r/4) : flatten M x = mark := by
  have hs : flattenScale M (radius x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) M.positive.le)
  simp [flatten, hs]
theorem flatten_outer {x : V} (hx : M.r ≤ radius x) : flatten M x = x := by
  have hs : flattenScale M (radius x) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div M.positive).mpr (by linarith))
  simp [flatten, hs]
theorem flatten_nearer (x : V) : radius (flatten M x) ≤ radius x := by
  change ‖mark + _ - mark‖ ≤ _
  rw [add_sub_cancel_left, norm_smul, flattenScale, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
theorem flatten_avoids {x : V} (hx : x ∈ M.region) :
    (flatten M x).fst ≠ 0 ∧ flatten M x ≠ peg := by
  rcases le_total M.r (radius x) with h | h
  · rw [flatten_outer M h]
    have hb := region_bounds M hx
    exact ⟨norm_pos_iff.mp (M.positive.trans_le hb.1),
      sub_ne_zero.mp (norm_pos_iff.mp (M.positive.trans_le hb.2.1))⟩
  · have hb := distance_bounds (flatten M x)
    have hd := (flatten_nearer M x).trans h
    exact ⟨norm_pos_iff.mp (by linarith [hb.2.1, M.small]),
      sub_ne_zero.mp (norm_pos_iff.mp (by linarith [hb.2.2, M.small]))⟩
theorem flow_avoids (s t : I) {x : V} (hx : x.fst ≠ 0) (hp : x ≠ peg) :
    (M.move (s,t) x).fst ≠ 0 ∧ M.move (s,t) x ≠ peg := by
  constructor
  · intro h
    have he := M.tunnel s t (M.move (s,t) x) (by rw [h, norm_zero]; linarith [M.positive])
    exact hx ((congrArg (fun y : V ↦ y.fst) ((M.move (s,t)).injective he)).symm.trans h)
  · intro h
    have he := M.stationaryBall s t peg (by simp; linarith [M.positive])
    exact hp ((M.move (s,t)).injective (h.trans he.symm))
theorem flatten_commutes (s : I) (x : V) :
    M.move (s,1) (flatten M x) = flatten M (M.move (s,1) x) := by
  by_cases h : radius x ≤ M.r
  · rw [M.return_mark s x h, M.return_mark s _ ((flatten_nearer M x).trans h)]
  · have hh : M.r ≤ radius (M.move (s,1) x) := by
      by_contra! hy
      have he := M.return_mark s _ hy.le
      exact h (((M.move (s,1)).injective he) ▸ hy.le)
    rw [flatten_outer M (le_of_not_ge h), flatten_outer M hh]
private theorem moved_center (s t : I) : M.move (s,t) mark = track (s,t) := by
  simpa using M.translate s t 0 (by simp [M.positive.le])
def stationary (x : V) : Target := physical (flatten M x)
def moving (p : ℝ × ℝ) (x : V) : Target :=
  physical (M.move p (flatten M x)) +
    (pair (capRadius M x) (coordinate p) - physical (track p))
theorem moving_inner (s t : I) {x : V} (hx : radius x ≤ 3*M.r/4) :
    moving M (s,t) x = pair (capRadius M x) (coordinate (s,t)) := by
  simp [moving, flatten_inner M hx, moved_center]
theorem moving_outer (s t : ℝ) {x : V} (hx : 5*M.r/8 ≤ radius x) :
    moving M (s,t) x = physical (M.move (s,t) (flatten M x)) := by
  have h : 1 ≤ capRadius M x := (one_le_div M.positive).mpr (by linarith)
  simp [moving, pair_top _ h, track]
theorem coordinate_collar {s t : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) :
    6 ≤ |(coordinate (s,t)).re| ∨ 6 ≤ |(coordinate (s,t)).im| := by
  simp only [coordinate, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  rcases h with h | h | h | h
  · exact Or.inl ((by linarith : 6 ≤ -(16*s-8)).trans (neg_le_abs _))
  · exact Or.inl ((by linarith : 6 ≤ 16*s-8).trans (le_abs_self _))
  · exact Or.inr ((by linarith : 6 ≤ -(16*t-8)).trans (neg_le_abs _))
  · exact Or.inr ((by linarith : 6 ≤ 16*t-8).trans (le_abs_self _))
theorem moving_on_collar {s t : ℝ} (x : V) (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) :
    moving M (s,t) x = physical (M.move (s,t) (flatten M x)) := by
  simp [moving, pair_border _ (coordinate_collar h), track_on_collar h]
theorem moving_start (s : ℝ) (x : V) : moving M (s,0) x = stationary M x := by
  rw [moving_on_collar M x (Or.inr (Or.inr (Or.inl (by norm_num)))), M.start]
  rfl
theorem moving_end (s : I) (x : V) : moving M (s,1) x = stationary M (M.move (s,1) x) := by
  rw [moving_on_collar M x (Or.inr (Or.inr (Or.inr (by norm_num)))), flatten_commutes]
  rfl
theorem moving_seam {s : ℝ} (t : ℝ) (x : V) (h : s ≤ 1/8 ∨ 7/8 ≤ s) :
    moving M (s,t) x = stationary M x := by
  rw [moving_on_collar M x (h.imp_right Or.inl), M.parameter_collar s t h]
  rfl
private theorem outer_fixed (s t : I) {x : V} (h0 : M.clearance x ≤ 0)
    (h : M.r/2 < radius x) : M.move (s,t) x = x := by
  by_cases he : M.R-M.r ≤ ‖x‖
  · exact M.exterior s t x he
  by_cases ht : ‖x.fst‖ ≤ 2*M.r
  · exact M.tunnel s t x ht
  by_cases hp : ‖x-peg‖ ≤ 2*M.r
  · exact M.stationaryBall s t x hp
  have h1 : 0 < M.clearance x := lt_min (by linarith [M.positive])
    (lt_min (by linarith [M.positive]) (lt_min (by linarith [M.positive]) (sub_pos.mpr h)))
  exact (h1.not_ge h0).elim
private theorem boundary_outer_radius {x : V} (h0 : M.clearance x ≤ 0) (h : M.r/2 < radius x) :
    M.r ≤ radius x := by
  by_contra! hr
  obtain ⟨he,ht,hp⟩ := distance_bounds x
  have h1 : 0 < M.clearance x := lt_min (by linarith [M.room])
    (lt_min (by linarith [M.small]) (lt_min (by linarith [M.small]) (sub_pos.mpr h)))
  exact h1.not_ge h0
theorem moving_outside (s t : I) {x : V} (hf : M.clearance x ≤ 0) :
    moving M (s,t) x = stationary M x := by
  rcases le_or_gt (radius x) (M.r/2) with h | h
  · have hd : radius x ≤ 3*M.r/4 := by linarith [M.positive]
    rw [moving_inner M s t hd, stationary, flatten_inner M hd, pair_bottom]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) M.positive.le
  · have hr := boundary_outer_radius M hf h
    rw [moving_outer M _ _ (by linarith [M.positive] : 5*M.r/8 ≤ radius x),
      stationary, flatten_outer M hr, outer_fixed M s t hf h]
theorem moving_side (s t : I) {x : V} (_ : x ∈ M.region) (hf : x ∈ frontier M.region) :
    moving M (s,t) x = stationary M x := moving_outside M s t (M.clearance_frontier hf)
theorem smooth_physical {x : V} (ha : x.fst ≠ 0) (hp : x ≠ peg) :
    ContDiffAt ℝ ∞ physical x := by
  have hf : ContDiff ℝ ∞ (fun y : V ↦ y.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff
  exact ((smooth_axial ha).comp x hf.contDiffAt).prodMk (smooth_pegSphere hp)
theorem smooth_pair : ContDiff ℝ ∞ (fun p : Domain ↦ pair p.1 p.2) :=
  (smooth_turns.comp smooth_capLift).prodMk smooth_capSphere
theorem smooth_radius {x : V} (h : x ≠ mark) : ContDiffAt ℝ ∞ radius x :=
  (contDiffAt_norm ℝ (sub_ne_zero.mpr h)).comp x (contDiffAt_id.sub contDiffAt_const)
theorem away_mark {x : V} (hx : x ∈ M.region) : x ≠ mark :=
  sub_ne_zero.mp (norm_pos_iff.mp ((half_pos M.positive).trans_le (region_bounds M hx).2.2))
theorem smooth_flatten {x : V} (hx : x ≠ mark) : ContDiffAt ℝ ∞ (flatten M) x := by
  have hf : ContDiff ℝ ∞ (flattenScale M) := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  exact contDiffAt_const.add ((hf.contDiffAt.comp x (smooth_radius hx)).smul
    (contDiffAt_id.sub contDiffAt_const))
theorem smooth_stationary {x : V} (hx : x ∈ M.region) : ContDiffAt ℝ ∞ (stationary M) x := by
  rcases flatten_avoids M hx with ⟨ha,hp⟩
  exact (smooth_physical ha hp).comp x (smooth_flatten M (away_mark M hx))
theorem smooth_moving_of_regular (s t : I) {x : V} (hx0 : x ≠ mark)
    (hf : (flatten M x).fst ≠ 0 ∧ flatten M x ≠ peg) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ moving M z.1 z.2) (((s:ℝ),(t:ℝ)),x) := by
  let p : (ℝ × ℝ) × V := ((s,t),x)
  have hv := flow_avoids M s t hf.1 hf.2
  have hfl : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ flatten M z.2) p :=
    (smooth_flatten M hx0).fun_comp (f := Prod.snd) p contDiffAt_snd
  have hmove : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ M.move z.1 (flatten M z.2)) p :=
    M.smooth.contDiffAt.comp₂ (f₁ := Prod.fst) (f₂ := fun z ↦ flatten M z.2) contDiffAt_fst hfl
  have h0 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ physical (M.move z.1 (flatten M z.2))) p :=
    (smooth_physical hv.1 hv.2).fun_comp (f := fun z : (ℝ × ℝ) × V ↦ M.move z.1 (flatten M z.2)) p hmove
  have hr : ContDiffAt ℝ ∞ (capRadius M) x :=
    (contDiffAt_const.mul ((smooth_radius hx0).sub contDiffAt_const)).div_const _
  have hrc : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ capRadius M z.2) p :=
    hr.fun_comp (f := Prod.snd) p contDiffAt_snd
  have hw : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ coordinate z.1) p :=
    smooth_coordinate.contDiffAt.fun_comp (f := Prod.fst) p contDiffAt_fst
  have hrcw := hrc.prodMk hw
  have hc := ContDiffAt.comp (𝕜 := ℝ) (n := ∞)
    (g := fun u : Domain ↦ pair u.1 u.2)
    (f := fun z : (ℝ × ℝ) × V ↦ (capRadius M z.2,coordinate z.1))
    p smooth_pair.contDiffAt hrcw
  have ht : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ physical (track z.1)) p :=
    (smooth_physical (misses_axis (coordinate p.1)) (misses_peg (coordinate p.1))).fun_comp
      (f := fun z : (ℝ × ℝ) × V ↦ track z.1) p (smooth_track.comp contDiff_fst).contDiffAt
  exact h0.add (hc.sub ht)
theorem smooth_moving (s t : I) {x : V} (hx : x ∈ M.region) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ moving M z.1 z.2) (((s:ℝ),(t:ℝ)),x) :=
  smooth_moving_of_regular M s t (away_mark M hx) (flatten_avoids M hx)
def level := 29*M.r/48
theorem level_pos : 0 < level M := by unfold level; linarith [M.positive]
private theorem radial_cross (x : V) : capRadius M x = 5/6 ↔ radius x = level M := by
  rw [capRadius, div_eq_iff M.positive.ne', level]
  constructor <;> intro h <;> linarith
theorem coordinate_cross (s t : ℝ) :
    coordinate (s,t) = 3 ↔ s = 11/16 ∧ t = 1/2 := by
  rw [Complex.ext_iff]
  simp [coordinate]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
theorem moving_crossing (s t : I) {x : V} (hx : x ∈ M.region) :
    moving M (s,t) x = target ↔ radius x = level M ∧ (s:ℝ) = 11/16 ∧ (t:ℝ) = 1/2 := by
  by_cases hr : radius x ≤ 3*M.r/4
  · rw [moving_inner M s t hr, pair_crossing, radial_cross, coordinate_cross]
  · rw [moving_outer M _ _ (by linarith [M.positive] : 5*M.r/8 ≤ radius x)]
    have h := flatten_avoids M hx
    have hn := (flow_avoids M s t h.1 h.2).2
    have he : radius x ≠ level M := by unfold level; linarith [M.positive]
    simp [physical_avoids hn, he]
theorem stationary_avoids {x : V} (hx : x ∈ M.region) : stationary M x ≠ target :=
  physical_avoids (flatten_avoids M hx).2
theorem level_in_region {x : V} (hx : radius x = level M) : x ∈ M.region := by
  obtain ⟨he,ht,hp⟩ := distance_bounds x
  change 0 ≤ M.clearance x
  unfold Model.clearance
  simp only [le_min_iff, sub_nonneg]
  change _ ∧ _ ∧ _ ∧ M.r/2 ≤ radius x
  unfold level at hx
  exact ⟨by linarith [M.room, M.positive], by linarith [M.small],
    by linarith [M.small], by linarith [M.positive]⟩
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICollar
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIThirdMeridian
open Set Metric Filter Topology TypeIISurface TypeIIPush TypeIICollar
open scoped unitInterval ContDiff
noncomputable section
variable (K : FilledMotions)
private def near (d : ℝ) := 1-Real.smoothTransition ((d-K.r)/K.r)
private def far (d : ℝ) := Real.smoothTransition ((d-(K.R-K.r))/K.r)
private theorem near_one {d : ℝ} (h : d ≤ K.r) : near K d = 1 := by
  rw [near, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) K.positive.le), sub_zero]
private theorem near_zero {d : ℝ} (h : 2*K.r ≤ d) : near K d = 0 := by
  rw [near, Real.smoothTransition.one_of_one_le ((one_le_div K.positive).mpr (by linarith)), sub_self]
private theorem near_mem (d : ℝ) : near K d ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩
private theorem far_one {d : ℝ} (h : K.R ≤ d) : far K d = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div K.positive).mpr (by linarith))
private theorem far_zero {d : ℝ} (h : d ≤ K.R-K.r) : far K d = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) K.positive.le)
private theorem far_mem (d : ℝ) : far K d ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
def firstAmount (x : V) := 1-(1-near K ‖x.fst‖)*(1-far K ‖x‖)
def secondAmount (x : V) := near K ‖x-peg‖
theorem first_mem (x : V) : firstAmount K x ∈ Icc 0 1 := by
  have hn := near_mem K ‖x.fst‖
  have hf := far_mem K ‖x‖
  have h := mul_le_mul_of_nonneg_right (sub_le_self 1 hn.1) (sub_nonneg.mpr hf.2)
  exact ⟨sub_nonneg.mpr (by linarith [hf.1]), sub_le_self _
    (mul_nonneg (sub_nonneg.mpr hn.2) (sub_nonneg.mpr hf.2))⟩
theorem second_mem (x : V) : secondAmount K x ∈ Icc 0 1 := near_mem K _
private theorem norm_peg : ‖peg‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 peg
  change ‖peg‖^2 = ‖(1:ℂ)‖^2 + ‖(0:ℝ)‖^2 at h
  simp only [norm_one, norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at h
  nlinarith [norm_nonneg peg]
private theorem disjoint_amounts (x : V) : secondAmount K x = 0 ∨ firstAmount K x = 0 := by
  rcases le_total (2*K.r) ‖x-peg‖ with h | h
  · exact Or.inl (near_zero K h)
  · right
    have h1 := norm_add_le (x-peg) peg
    rw [sub_add_cancel, norm_peg] at h1
    have h2 := norm_sub_norm_le (1:ℂ) x.fst
    rw [norm_sub_rev, norm_one] at h2
    have h3 : ‖x.fst-1‖ ≤ ‖x-peg‖ := WithLp.norm_fst_le ℂ (x-peg)
    rw [firstAmount, near_zero K (by linarith [K.small]), far_zero K (by linarith [K.room,K.small])]
    norm_num
private def displacement (b : Bool) (u s t : ℝ) (x : V) : V :=
  K.move b ((u,s),t) x - K.move b ((u,s),t) mark
private theorem displacement_ne {x : V} (hx : x ≠ mark) (b : Bool) (u s t : ℝ) :
    displacement K b u s t x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx ((K.move b _).injective h))
private theorem common (s t : ℝ) (x : V) : displacement K false 0 s t x = displacement K true 0 s t x := by
  simp [displacement, K.agree]
def vector (p : ℝ × ℝ) (x : V) : V :=
  displacement K false (firstAmount K x) p.1 p.2 x +
    (displacement K true (secondAmount K x) p.1 p.2 x - displacement K true 0 p.1 p.2 x)
private theorem first_case (s t : ℝ) {x : V} (h : secondAmount K x = 0) :
    vector K (s,t) x = displacement K false (firstAmount K x) s t x := by simp [vector, h]
private theorem second_case (s t : ℝ) {x : V} (h : firstAmount K x = 0) :
    vector K (s,t) x = displacement K true (secondAmount K x) s t x := by
  simp [vector, h, common]
theorem vector_ne {x : V} (hx : x ≠ mark) (s t : ℝ) : vector K (s,t) x ≠ 0 := by
  rcases disjoint_amounts K x with h | h
  · rw [first_case K _ _ h]; exact displacement_ne K hx _ _ _ _
  · rw [second_case K _ _ h]; exact displacement_ne K hx _ _ _ _
private theorem displacement_inner (b : Bool) (u s t : I) {x : V} (h : radius x ≤ K.r) :
    displacement K b u s t x = x-mark := by
  have he := K.translate b u s t (x-mark) h
  have hm := K.translate b u s t 0 (show ‖(0:V)‖ ≤ K.r by simpa using K.positive.le)
  simp only [add_zero,add_sub_cancel] at he hm
  rw [displacement, he, hm, add_sub_cancel_left]
theorem vector_inner (s t : I) {x : V} (h : radius x ≤ K.r) : vector K (s,t) x = x-mark := by
  let u : I := ⟨firstAmount K x, first_mem K x⟩
  let v : I := ⟨secondAmount K x, second_mem K x⟩
  rcases disjoint_amounts K x with he | he
  · exact (first_case K _ _ he).trans (displacement_inner K false u s t h)
  · exact (second_case K _ _ he).trans (displacement_inner K true v s t h)
theorem vector_start (s : ℝ) (x : V) : vector K (s,0) x = x-mark := by
  simp [vector, displacement, K.start]
theorem vector_seam {s : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s) (t : ℝ) (x : V) :
    vector K (s,t) x = x-mark := by
  simp [vector, displacement, K.seam _ _ _ _ h]
private theorem first_fix {x : V} (h : firstAmount K x ≠ 0) (u s t : I) :
    K.move false ((u,s),t) x = x := by
  rcases le_total ‖x.fst‖ (2*K.r) with he | he
  · exact K.tunnel u s t x he
  rcases le_total (K.R-K.r) ‖x‖ with hf | hf
  · exact K.exterior false u s t x hf
  · exact (h (by simp [firstAmount, near_zero K he, far_zero K hf])).elim
private theorem second_fix {x : V} (h : secondAmount K x ≠ 0) (u s t : I) :
    K.move true ((u,s),t) x = x := by
  apply K.peg_fixed u s t
  by_contra! he
  exact h (near_zero K he.le)
theorem vector_end (s : I) (x : V) : vector K (s,1) x = K.vertex.move (s,1) x-mark := by
  have hm (b : Bool) (u : I) : K.move b (((u:ℝ),(s:ℝ)),1) mark = mark :=
    K.top_mark b u s mark (by simp [K.positive.le])
  have hm0 (b : Bool) : K.move b ((0,(s:ℝ)),1) mark = mark := hm b 0
  rcases disjoint_amounts K x with h | h
  · rw [first_case K _ _ h, displacement]
    by_cases h0 : firstAmount K x = 0
    · rw [h0, hm0]; rfl
    · let u : I := ⟨firstAmount K x, first_mem K x⟩
      have e₁ : K.move false ((firstAmount K x,(s:ℝ)),1) x = x := first_fix K h0 u s 1
      have e₀ : K.move false ((0,(s:ℝ)),1) x = x := first_fix K h0 0 s 1
      have em : K.move false ((firstAmount K x,(s:ℝ)),1) mark = mark := hm false u
      change _ = K.move false ((0,(s:ℝ)),1) x-mark
      rw [e₁,e₀,em]
  · rw [second_case K _ _ h, displacement]
    change _ = K.move false ((0,(s:ℝ)),1) x-mark
    rw [K.agree]
    by_cases h0 : secondAmount K x = 0
    · rw [h0, hm0]
    · let u : I := ⟨secondAmount K x, second_mem K x⟩
      have e₁ : K.move true ((secondAmount K x,(s:ℝ)),1) x = x := second_fix K h0 u s 1
      have e₀ : K.move true ((0,(s:ℝ)),1) x = x := second_fix K h0 0 s 1
      have em : K.move true ((secondAmount K x,(s:ℝ)),1) mark = mark := hm true u
      change _ = K.move true ((0,(s:ℝ)),1) x-mark
      rw [e₁,e₀,em]
theorem vector_outside (s t : I) {x : V} (hf : K.vertex.clearance x ≤ 0) :
    vector K (s,t) x = x-mark := by
  rcases le_total (radius x) K.r with hi | hi
  · exact vector_inner K s t hi
  have hb : K.R ≤ ‖x‖ ∨ ‖x.fst‖ ≤ K.r ∨ ‖x-peg‖ ≤ K.r := by
    by_contra! h
    have ha : 0 < K.vertex.clearance x := lt_min (sub_pos.mpr h.1)
      (lt_min (sub_pos.mpr h.2.1) (lt_min (sub_pos.mpr h.2.2)
        (sub_pos.mpr (by change K.r/2 < radius x; linarith [K.positive]))))
    exact ha.not_ge hf
  have step (b : Bool) : displacement K b 1 s t x = x-mark := by simp [displacement, K.trivial]
  rcases disjoint_amounts K x with he | he
  · rw [first_case K _ _ he]
    have h1 : firstAmount K x = 1 := by
      rcases hb with h | h | h
      · simp [firstAmount, far_one K h]
      · simp [firstAmount, near_one K h]
      · have h1 : secondAmount K x = 1 := near_one K h
        linarith
    rw [h1, step]
  · rw [second_case K _ _ he]
    have h1 : secondAmount K x = 1 := by
      rcases hb with h | h | h
      · simp [firstAmount, far_one K h] at he
      · simp [firstAmount, near_one K h] at he
      · exact near_one K h
    rw [h1, step]
private theorem smooth_near : ContDiff ℝ ∞ (near K) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
private theorem smooth_far : ContDiff ℝ ∞ (far K) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
private theorem smooth_amounts {x : V} (ha : x.fst ≠ 0) (hp : x-peg ≠ 0) :
    ContDiffAt ℝ ∞ (firstAmount K) x ∧ ContDiffAt ℝ ∞ (secondAmount K) x := by
  have hx0 : x ≠ 0 := by rintro rfl; exact ha rfl
  have hf : ContDiff ℝ ∞ (fun y : V ↦ y.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff
  have hax := (contDiffAt_norm ℝ ha).fun_comp (f := fun y : V ↦ y.fst) x hf.contDiffAt
  exact ⟨contDiffAt_const.sub ((contDiffAt_const.sub ((smooth_near K).contDiffAt.comp _ hax)).mul
    (contDiffAt_const.sub ((smooth_far K).contDiffAt.comp _ (contDiffAt_norm ℝ hx0)))),
    (smooth_near K).contDiffAt.comp _ ((contDiffAt_norm ℝ hp).comp x (contDiffAt_id.sub contDiffAt_const))⟩
private theorem smooth_displacement (b : Bool) :
    ContDiff ℝ ∞ (fun p : Q × V ↦ displacement K b p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  (K.smooth b).sub ((K.smooth b).comp (contDiff_fst.prodMk contDiff_const))
theorem smooth_vector (p : (ℝ × ℝ) × V) (hax : p.2.fst ≠ 0) (hp : p.2 ≠ peg) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ vector K z.1 z.2) p := by
  have h (u : V → ℝ) (hu : ContDiffAt ℝ ∞ u p.2) (b : Bool) :
      ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ displacement K b (u z.2) z.1.1 z.1.2 z.2) p := by
    let tr (z : (ℝ × ℝ) × V) : Q × V := (((u z.2,z.1.1),z.1.2),z.2)
    have ha := hu.fun_comp (f := Prod.snd) p contDiffAt_snd
    have hs : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ z.1.1) p := (contDiff_fst.comp contDiff_fst).contDiffAt
    have ht' : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ z.1.2) p := (contDiff_snd.comp contDiff_fst).contDiffAt
    have ht : ContDiffAt ℝ ∞ tr p := (((ha.prodMk hs).prodMk ht').prodMk contDiffAt_snd)
    exact (smooth_displacement K b).contDiffAt.comp (f := tr) p ht
  obtain ⟨ha,hb⟩ := smooth_amounts K hax (sub_ne_zero.mpr hp)
  exact (h _ ha false).add ((h _ hb true).sub (h (fun _ ↦ 0) contDiffAt_const true))
def direction (p : ℝ × ℝ) (x : V) : ℂ × ℝ := TypeIIMeridians.unitVector (WithLp.ofLp (vector K p x))
def stationaryDirection (x : V) := TypeIIMeridians.unitVector (WithLp.ofLp (x-mark))
theorem smooth_direction_of_regular (p : (ℝ × ℝ) × V) (hax : p.2.fst ≠ 0) (hp : p.2 ≠ peg)
    (ha : p.2 ≠ mark) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ direction K z.1 z.2) p := by
  have h0 : WithLp.ofLp (vector K p.1 p.2) ≠ 0 := by simpa using vector_ne K ha p.1.1 p.1.2
  have hf : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ WithLp.ofLp (vector K z.1 z.2)) p :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff.contDiffAt.comp p (smooth_vector K p hax hp)
  exact (TypeIIMeridians.smooth_unitVector h0).comp p hf
theorem smooth_direction (p : (ℝ × ℝ) × V) (hx : p.2 ∈ K.vertex.region) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ direction K z.1 z.2) p := by
  obtain ⟨ha,hp,hm⟩ := region_bounds K.vertex hx
  exact smooth_direction_of_regular K p (norm_pos_iff.mp (K.positive.trans_le ha))
    (sub_ne_zero.mp (norm_pos_iff.mp (K.positive.trans_le hp))) (away_mark K.vertex hx)
theorem direction_inner (s t : I) {x : V} (h : radius x ≤ K.r) :
    direction K (s,t) x = stationaryDirection x := by rw [direction, vector_inner K s t h]; rfl
theorem direction_end (s : I) (x : V) : direction K (s,1) x = stationaryDirection (K.vertex.move (s,1) x) := by
  rw [direction, vector_end]; rfl
theorem direction_start (s : ℝ) (x : V) : direction K (s,0) x = stationaryDirection x := by
  rw [direction, vector_start]; rfl
theorem direction_seam {s : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s) (t : ℝ) (x : V) :
    direction K (s,t) x = stationaryDirection x := by rw [direction, vector_seam K h]; rfl
theorem direction_side (s t : I) {x : V} (h : x ∈ frontier K.vertex.region) :
    direction K (s,t) x = stationaryDirection x := by rw [direction, vector_outside K s t (K.vertex.clearance_frontier h)]; rfl
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIThirdMeridian
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIVertexChart
open Set Metric Filter Topology TypeIISurface TypeIIPush TypeIIFlux TypeIIMeridians TypeIICap
open TypeIICollar TypeIIThirdMeridian
open scoped unitInterval ContDiff
noncomputable section
abbrev Chart := Domain × ℂ
abbrev PageChart := (ℝ × ℝ) × V
def parameter (w : ℂ) : ℝ × ℝ := ((w.re+8)/16,(w.im+8)/16)
theorem smooth_parameter : ContDiff ℝ ∞ parameter :=
  ((Complex.reCLM.contDiff.add contDiff_const).div_const _).prodMk
    ((Complex.imCLM.contDiff.add contDiff_const).div_const _)
theorem coordinate_parameter (w : ℂ) : coordinate (parameter w) = w := by
  apply Complex.ext <;> simp [coordinate, parameter] <;> ring
variable (K : FilledMotions)
def shell (r : ℝ) := K.r/2 + K.r*r/8
def point (r : ℝ) (v : ℂ) : V := mark + shell K r • WithLp.toLp 2 (leaf v)
def embed (p : Chart) : PageChart := (parameter p.1.2, point K p.1.1 p.2)
theorem smooth_embed : ContDiff ℝ ∞ (embed K) := by
  have hs : ContDiff ℝ ∞ (shell K) :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _)
  have hl : ContDiff ℝ ∞ leaf := smooth_horiz.prodMk smooth_height
  have hu : ContDiff ℝ ∞ (fun v : ℂ ↦ WithLp.toLp 2 (leaf v)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp hl
  exact (smooth_parameter.comp (contDiff_snd.comp contDiff_fst)).prodMk
    (contDiff_const.add ((hs.comp (contDiff_fst.comp contDiff_fst)).smul (hu.comp contDiff_snd)))
theorem norm_leaf (v : ℂ) : ‖WithLp.toLp 2 (leaf v)‖ = 1 := by
  have he := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (leaf v))
  change _ = ‖horiz v‖^2 + ‖height v‖^2 at he
  rw [Real.norm_eq_abs, sq_abs, on_sphere] at he
  nlinarith [norm_nonneg (WithLp.toLp 2 (leaf v))]
theorem shell_bounds {r : ℝ} (hr : r ∈ Icc 0 1) :
    K.r/2 ≤ shell K r ∧ shell K r ≤ 5*K.r/8 := by
  unfold shell
  constructor
  · linarith [mul_nonneg K.positive.le hr.1]
  · nlinarith [mul_nonneg K.positive.le (sub_nonneg.mpr hr.2)]
theorem shell_extended {r : ℝ} (hr : r ∈ Icc 0 2) :
    K.r/2 ≤ shell K r ∧ shell K r ≤ 3*K.r/4 := by
  unfold shell
  constructor
  · linarith [mul_nonneg K.positive.le hr.1]
  · nlinarith [mul_nonneg K.positive.le (sub_nonneg.mpr hr.2)]
theorem radius_point_extended {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) : radius (point K r v) = shell K r := by
  have hp := (half_pos K.positive).le.trans (shell_extended K hr).1
  simp [radius, point, norm_smul, Real.norm_of_nonneg hp, norm_leaf]
theorem point_in_extended_region {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) : point K r v ∈ K.vertex.region := by
  have hb := shell_extended K hr
  obtain ⟨hh,ha,hp⟩ := distance_bounds (point K r v)
  rw [radius_point_extended K hr] at hh ha hp
  change 0 ≤ K.vertex.clearance _
  unfold Model.clearance
  simp only [le_min_iff, sub_nonneg]
  change ‖point K r v‖ ≤ K.R ∧ K.r ≤ ‖(point K r v).fst‖ ∧
    K.r ≤ ‖point K r v - peg‖ ∧ K.r/2 ≤ radius _
  rw [radius_point_extended K hr]
  exact ⟨by linarith [K.room, hb.2, K.positive], by linarith [K.small, hb.2],
    by linarith [K.small, hb.2], hb.1⟩
theorem radius_point {r : ℝ} (hr : r ∈ Icc 0 1) (v : ℂ) :
    radius (point K r v) = shell K r :=
  radius_point_extended K ⟨hr.1, by linarith [hr.2]⟩ v
theorem point_in_region {r : ℝ} (hr : r ∈ Icc 0 1) (v : ℂ) :
    point K r v ∈ K.vertex.region :=
  point_in_extended_region K ⟨hr.1, by linarith [hr.2]⟩ v
def active (p : Chart) : Prop := p.1.1 ∈ Ioo (0:ℝ) 1 ∧
  (parameter p.1.2).1 ∈ Ioo (0:ℝ) 1 ∧ (parameter p.1.2).2 ∈ Ioo (0:ℝ) 1
theorem active_open : IsOpen {p : Chart | active p} := by
  have hp : Continuous (fun p : Chart ↦ parameter p.1.2) :=
    smooth_parameter.continuous.comp (continuous_snd.comp continuous_fst)
  exact (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    ((isOpen_Ioo.preimage hp.fst).inter (isOpen_Ioo.preimage hp.snd))
def extended (p : Chart) : Prop := p.1.1 ∈ Ioo (0:ℝ) 2 ∧
  (parameter p.1.2).1 ∈ Ioo (0:ℝ) 1 ∧ (parameter p.1.2).2 ∈ Ioo (0:ℝ) 1
theorem active_extended {p : Chart} (h : active p) : extended p :=
  ⟨⟨h.1.1, by linarith [h.1.2]⟩,h.2⟩
theorem extended_open : IsOpen {p : Chart | extended p} := by
  have hp : Continuous (fun p : Chart ↦ parameter p.1.2) :=
    smooth_parameter.continuous.comp (continuous_snd.comp continuous_fst)
  exact (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    ((isOpen_Ioo.preimage hp.fst).inter (isOpen_Ioo.preimage hp.snd))
theorem capRadius_point {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) :
    capRadius K.vertex (point K r v) = r := by
  change 8*(radius (point K r v)-K.r/2)/K.r = _
  rw [radius_point_extended K hr]
  unfold shell
  field_simp [K.positive.ne']
  ring
theorem stationary_point {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) :
    stationaryDirection (point K r v) = leaf v := by
  have h := (half_pos K.positive).trans_le (shell_extended K hr).1
  rw [stationaryDirection, point, add_sub_cancel_left]
  change ‖shell K r • WithLp.toLp 2 (leaf v)‖⁻¹ • (shell K r • leaf v) = _
  rw [norm_smul, Real.norm_of_nonneg h.le, norm_leaf, mul_one, smul_smul,
    inv_mul_cancel₀ h.ne', one_smul]
theorem moving_on_extended_chart {p : Chart} (h : extended p) :
    moving K.vertex (embed K p).1 (embed K p).2 = pair p.1.1 p.1.2 := by
  have hr : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨h.1.1.le,h.1.2.le⟩
  let s : I := ⟨(parameter p.1.2).1, h.2.1.1.le, h.2.1.2.le⟩
  let t : I := ⟨(parameter p.1.2).2, h.2.2.1.le, h.2.2.2.le⟩
  have hd : radius (point K p.1.1 p.2) ≤ 3*K.vertex.r/4 := by
    rw [radius_point_extended K hr]
    exact (shell_extended K hr).2
  have he := moving_inner K.vertex s t hd
  change moving K.vertex (parameter p.1.2) _ = pair _ (coordinate (parameter p.1.2)) at he
  change moving K.vertex (parameter p.1.2) (point K p.1.1 p.2) = _
  rw [he, coordinate_parameter, capRadius_point K hr]
theorem third_on_extended_chart {p : Chart} (h : extended p) :
    direction K (embed K p).1 (embed K p).2 = leaf p.2 := by
  have hr : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨h.1.1.le,h.1.2.le⟩
  let s : I := ⟨(parameter p.1.2).1, h.2.1.1.le, h.2.1.2.le⟩
  let t : I := ⟨(parameter p.1.2).2, h.2.2.1.le, h.2.2.2.le⟩
  have hd : radius (point K p.1.1 p.2) ≤ K.r := by
    rw [radius_point_extended K hr]
    linarith [(shell_extended K hr).2, K.positive]
  exact (direction_inner K s t hd).trans (stationary_point K hr _)
theorem moving_on_chart {p : Chart} (h : active p) :
    moving K.vertex (embed K p).1 (embed K p).2 = pair p.1.1 p.1.2 :=
  moving_on_extended_chart K (active_extended h)
theorem third_on_chart {p : Chart} (h : active p) :
    direction K (embed K p).1 (embed K p).2 = leaf p.2 :=
  third_on_extended_chart K (active_extended h)
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIVertexChart
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIVolume
open Set Metric Topology Filter MeasureTheory TypeIISurface TypeIIPush TypeIIFlux
open TypeIIMeridians TypeIICap TypeIICollar TypeIIThirdMeridian TypeIIVertexChart
open scoped ContDiff unitInterval
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def phaseCovector (a : X → ℂ) (x : X) : X →L[ℝ] ℝ :=
  (2*Real.pi)⁻¹ • Complex.imCLM.comp ((a x)⁻¹ • fderiv ℝ a x)
theorem phase_turns {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) :
    phaseCovector (turns ∘ f) x = fderiv ℝ f x := by
  have h₁ := hf.hasFDerivAt.const_mul (2*Real.pi)
  have h₂ := ((Complex.ofRealCLM.hasFDerivAt.comp x h₁).mul_const Complex.I).cexp
  have he : fderiv ℝ (turns ∘ f) x = _ := h₂.fderiv
  ext v
  rw [phaseCovector, he]
  simp [turns, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ← mul_assoc, Real.pi_ne_zero]
abbrev Slots := Fin 3 ⊕ Fin 2
private def volume5 : (Slots → ℝ) [⋀^Slots]→L[ℝ] ℝ :=
  ⟨⟨Matrix.detRowAlternating.toMultilinearMap, by
    change Continuous (Matrix.det : Matrix Slots Slots ℝ → ℝ)
    fun_prop⟩, Matrix.detRowAlternating.map_eq_zero_of_eq'⟩
private def areaRows (u : X → ℂ × ℝ) (x : X) : Fin 2 → (X →L[ℝ] ℝ) :=
  let D := fderiv ℝ (stereo ∘ u) x
  ![Complex.reCLM.comp D, Complex.imCLM.comp D]
private def capRows (a : X → ℂ) (u : X → ℂ × ℝ) (x : X) : Fin 3 → (X →L[ℝ] ℝ) :=
  Matrix.vecCons (phaseCovector a x) (areaRows u x)
def vertexForm (a : X → ℂ) (u v : X → ℂ × ℝ) (x : X) : X [⋀^Slots]→L[ℝ] ℝ :=
  (weight (u x) * weight (v x)) • volume5.compContinuousLinearMap
    (ContinuousLinearMap.pi (Sum.elim (capRows a u x) (areaRows v x)))
set_option maxRecDepth 5000 in
theorem vertexForm_eval (a : X → ℂ) (u v : X → ℂ × ℝ) (x : X) (F : Slots → X) :
    vertexForm a u v x F = weight (u x) * weight (v x) *
      (Matrix.of (fun i j : Slots ↦ (Sum.elim (capRows a u x) (areaRows v x) j) (F i))).det := rfl
private theorem lifted_cap_matrix {a : X → ℝ} (u : X → ℂ × ℝ) {x : X} (ha : DifferentiableAt ℝ a x)
    (v : Fin 3 → X) : meridianForm a u x v =
      weight (u x) * (Matrix.of (fun i j : Fin 3 ↦ capRows (turns ∘ a) u x j (v i))).det := by
  unfold capRows
  rw [phase_turns ha]
  rfl
theorem sphere_chart_density (v : ℂ) :
    weight (leaf v) * jacobian (stereo ∘ leaf) v = kernel v := by
  rcases lt_or_ge ‖v‖ (1/4) with hs | hs
  · have h₁ : ‖v‖ < 1/3 := by linarith
    have he : (stereo ∘ leaf) =ᶠ[𝓝 v] id := by
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds h₁] with u hu
      exact stereo_leaf_small hu
    rw [weight_leaf_small h₁, jacobian, he.fderiv_eq]
    simp
  · simp [weight_leaf_large hs, kernel_zero hs]
def productFrame : Slots → Chart := Sum.elim (fun i ↦ (frame i,0))
  (fun j ↦ (0,(![1,Complex.I] : Fin 2 → ℂ) j))
private theorem area_fst (u : Domain → ℂ × ℝ) (hu : ContDiff ℝ ∞ u) (p : Chart) (j : Fin 2) (v : Chart) :
    areaRows (u ∘ Prod.fst) p j v = areaRows u p.1 j v.1 := by
  have hg := (smooth_stereo.comp hu).differentiable (by simp) p.1
  have hd : fderiv ℝ (stereo ∘ (u ∘ Prod.fst)) p =
      (fderiv ℝ (stereo ∘ u) p.1).comp (ContinuousLinearMap.fst ℝ Domain ℂ) :=
    fderiv_comp p hg differentiableAt_fst |>.trans (by rw [fderiv_fst])
  fin_cases j <;> simp [areaRows, hd]
private theorem area_snd (u : ℂ → ℂ × ℝ) (hu : ContDiff ℝ ∞ u) (p : Chart) (j : Fin 2) (v : Chart) :
    areaRows (u ∘ Prod.snd) p j v = areaRows u p.2 j v.2 := by
  have hg := (smooth_stereo.comp hu).differentiable (by simp) p.2
  have hd : fderiv ℝ (stereo ∘ (u ∘ Prod.snd)) p =
      (fderiv ℝ (stereo ∘ u) p.2).comp (ContinuousLinearMap.snd ℝ Domain ℂ) :=
    fderiv_comp p hg differentiableAt_snd |>.trans (by rw [fderiv_snd])
  fin_cases j <;> simp [areaRows, hd]
private theorem cap_fst (p : Chart) (j : Fin 3) (v : Chart) :
    capRows (turns ∘ capLift ∘ Prod.fst) (capSphere ∘ Prod.fst) p j v =
      capRows (turns ∘ capLift) capSphere p.1 j v.1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have ha := smooth_capLift.differentiable (by simp) p.1
    have hb := (smooth_capLift.comp contDiff_fst).differentiable (by simp) p
    simp only [capRows, Matrix.cons_val_zero, phase_turns ha, phase_turns hb]
    rw [fderiv_comp p ha differentiableAt_fst, fderiv_fst]
    rfl
  · exact area_fst capSphere smooth_capSphere p i v
private theorem smooth_leaf : ContDiff ℝ ∞ leaf := smooth_horiz.prodMk smooth_height
theorem product_value (p : Chart) :
    vertexForm (turns ∘ capLift ∘ Prod.fst) (capSphere ∘ Prod.fst) (leaf ∘ Prod.snd) p productFrame =
      capDensity p.1 * kernel p.2 := by
  let A := Matrix.of (fun i j : Fin 3 ↦ capRows (turns ∘ capLift) capSphere p.1 j (frame i))
  let B := Matrix.of (fun i j : Fin 2 ↦ areaRows leaf p.2 j ((![1,Complex.I] : Fin 2 → ℂ) i))
  let M := Matrix.of (fun i j : Slots ↦ (Sum.elim
    (capRows (turns ∘ capLift ∘ Prod.fst) (capSphere ∘ Prod.fst) p) (areaRows (leaf ∘ Prod.snd) p) j)
      (productFrame i))
  have he : M = Matrix.fromBlocks A 0 0 B := by
    ext i j
    cases i <;> cases j <;>
      simp [M, A, B, Matrix.fromBlocks, productFrame, cap_fst, area_snd leaf smooth_leaf]
  have hb : B.det = jacobian (stereo ∘ leaf) p.2 := by
    simp [B, Matrix.det_fin_two, jacobian, areaRows]
  have ha : capDensity p.1 = weight (capSphere p.1) * A.det :=
    lifted_cap_matrix capSphere (smooth_capLift.differentiable (by simp) p.1) frame
  rw [vertexForm_eval]
  change weight (capSphere p.1)*weight (leaf p.2)*M.det = _
  rw [he, Matrix.det_fromBlocks_zero₂₁, hb, ha, ← sphere_chart_density p.2]
  ring
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
private theorem phase_comp {a : X → ℂ} {g : Y → X} {x : Y} (ha : DifferentiableAt ℝ a (g x))
    (hg : DifferentiableAt ℝ g x) (v : Y) :
    phaseCovector (a ∘ g) x v = phaseCovector a (g x) (fderiv ℝ g x v) := by
  simp [phaseCovector, fderiv_comp x ha hg]
private theorem areaRows_comp {u : X → ℂ × ℝ} {g : Y → X} {x : Y} (hu : DifferentiableAt ℝ u (g x))
    (hg : DifferentiableAt ℝ g x) (j : Fin 2) (v : Y) :
    areaRows (u ∘ g) x j v = areaRows u (g x) j (fderiv ℝ g x v) := by
  have hf := (smooth_stereo.differentiable (by simp) (u (g x))).comp (g x) hu
  have he : fderiv ℝ (stereo ∘ (u ∘ g)) x =
      (fderiv ℝ (stereo ∘ u) (g x)).comp (fderiv ℝ g x) := fderiv_comp x hf hg
  fin_cases j <;> simp [areaRows, he]
theorem vertexForm_pull {a : X → ℂ} {u v : X → ℂ × ℝ} {g : Y → X} {x : Y}
    (ha : DifferentiableAt ℝ a (g x)) (hu : DifferentiableAt ℝ u (g x))
    (hv : DifferentiableAt ℝ v (g x)) (hg : DifferentiableAt ℝ g x) (F : Slots → Y) :
    vertexForm a u v (g x) (fun i ↦ fderiv ℝ g x (F i)) =
      vertexForm (a ∘ g) (u ∘ g) (v ∘ g) x F := by
  rw [vertexForm_eval, vertexForm_eval]
  congr 2
  ext i j
  rcases j with j | j
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact (phase_comp ha hg _).symm
    · exact (areaRows_comp hu hg _ _).symm
  · exact (areaRows_comp hv hg _ _).symm
theorem vertexForm_germ {a a' : X → ℂ} {u u' v v' : X → ℂ × ℝ} {x : X}
    (ha : a =ᶠ[𝓝 x] a') (hu : u =ᶠ[𝓝 x] u') (hv : v =ᶠ[𝓝 x] v') :
    vertexForm a u v x = vertexForm a' u' v' x := by
  simp only [vertexForm, capRows, areaRows, phaseCovector, ha.eq_of_nhds, hu.eq_of_nhds, hv.eq_of_nhds,
    ha.fderiv_eq, (hu.fun_comp stereo).fderiv_eq, (hv.fun_comp stereo).fderiv_eq]
theorem vertexForm_constant_phase {a : X → ℂ} {x : X} {k : ℂ}
    (hc : a =ᶠ[𝓝 x] fun _ ↦ k) (u v : X → ℂ × ℝ) : vertexForm a u v x = 0 := by
  have hz : phaseCovector a x = 0 := by
    unfold phaseCovector
    rw [hc.fderiv_eq]
    ext y
    simp
  ext F
  rw [vertexForm_eval, Matrix.det_eq_zero_of_column_eq_zero (Sum.inl (0 : Fin 3))]
  · simp
  · intro i
    change phaseCovector a x (F i) = 0
    simp [hz]
theorem vertexForm_physical {f : X → V} {x : X} (hf : ContinuousAt f x) (hp : f x ≠ peg)
    (v : X → ℂ × ℝ) :
    vertexForm (fun y ↦ axial (f y).fst) (pegSphere ∘ f) v x = 0 := by
  by_cases hw : 0 ≤ (pegSphere (f x)).2
  · ext F
    rw [vertexForm_eval]
    simp [weight_upper hw]
  · have hc := (WithLp.continuous_fst 2 ℂ ℝ).continuousAt.comp hf
    have he : (fun y ↦ axial (f y).fst) =ᶠ[𝓝 x] fun _ ↦ 1 :=
      (pegSphere_front (le_of_not_ge hw) hp).comp_tendsto hc
    exact vertexForm_constant_phase he (pegSphere ∘ f) v
variable (K : FilledMotions)
def movingPhase (q : PageChart) := (moving K.vertex q.1 q.2).1
def movingPeg (q : PageChart) := (moving K.vertex q.1 q.2).2
def movingMark (q : PageChart) := direction K q.1 q.2
def movingForm (q : PageChart) := vertexForm (movingPhase K) (movingPeg K) (movingMark K) q
def chartDensity (p : Chart) := movingForm K (embed K p)
  (fun i ↦ fderiv ℝ (embed K) p (productFrame i))
theorem chart_density_extended {p : Chart} (hp : extended p) :
    chartDensity K p = capDensity p.1 * kernel p.2 := by
  have hi : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨hp.1.1.le,hp.1.2.le⟩
  let s : I := ⟨(parameter p.1.2).1,hp.2.1.1.le,hp.2.1.2.le⟩
  let t : I := ⟨(parameter p.1.2).2,hp.2.2.1.le,hp.2.2.2.le⟩
  have hr := point_in_extended_region K hi p.2
  have hm := (smooth_moving K.vertex s t hr).differentiableAt (by simp)
  have he := (smooth_embed K).differentiable (by simp) p
  have hc : DifferentiableAt ℝ (movingMark K) (embed K p) := (smooth_direction K (embed K p) hr).differentiableAt (by simp)
  have ha : movingPhase K ∘ embed K =ᶠ[𝓝 p] (turns ∘ capLift ∘ Prod.fst) := by
    filter_upwards [extended_open.mem_nhds hp] with z hz
    exact congrArg Prod.fst (moving_on_extended_chart K hz)
  have hb : movingPeg K ∘ embed K =ᶠ[𝓝 p] (capSphere ∘ Prod.fst) := by
    filter_upwards [extended_open.mem_nhds hp] with z hz
    exact congrArg Prod.snd (moving_on_extended_chart K hz)
  have hd : movingMark K ∘ embed K =ᶠ[𝓝 p] (leaf ∘ Prod.snd) := by
    filter_upwards [extended_open.mem_nhds hp] with z hz
    exact third_on_extended_chart K hz
  change vertexForm (movingPhase K) (movingPeg K) (movingMark K) (embed K p) _ = _
  rw [vertexForm_pull (g := embed K) (x := p) (F := productFrame)
    (show DifferentiableAt ℝ (movingPhase K) (embed K p) from hm.fst)
    (show DifferentiableAt ℝ (movingPeg K) (embed K p) from hm.snd) hc he,
    vertexForm_germ ha hb hd, product_value]
theorem chart_density {p : Chart} (hp : active p) :
    chartDensity K p = capDensity p.1 * kernel p.2 :=
  chart_density_extended K (active_extended hp)
def parameterInterior : Set ℂ := {w | (parameter w).1 ∈ Ioo 0 1 ∧ (parameter w).2 ∈ Ioo 0 1}
theorem parameterOpen : IsOpen parameterInterior :=
  (isOpen_Ioo.preimage smooth_parameter.continuous.fst).inter
    (isOpen_Ioo.preimage smooth_parameter.continuous.snd)
theorem kernel_outside {w : ℂ} (h : w ∉ parameterInterior) : kernel (right w) = 0 := by
  apply kernel_zero
  by_contra! hn
  rw [norm_right] at hn
  have hh := abs_lt.mp ((Complex.abs_re_le_norm (w-3)).trans_lt hn)
  have hv := abs_lt.mp ((Complex.abs_im_le_norm (w-3)).trans_lt hn)
  simp at hh hv
  apply h
  change (0 < (w.re+8)/16 ∧ (w.re+8)/16 < 1) ∧ 0 < (w.im+8)/16 ∧ (w.im+8)/16 < 1
  constructor <;> constructor <;> linarith
theorem chart_integral :
    (∫ t in Ioo (0:ℝ) 1, ∫ w in parameterInterior, ∫ v : ℂ, chartDensity K ((t,w),v)) = -1 := by
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (∫ w in parameterInterior, ∫ v : ℂ, chartDensity K ((t,w),v)) = ∫ w, capDensity (t,w) := by
    calc
      _ = ∫ w in parameterInterior, capDensity (t,w) := by
        apply setIntegral_congr_fun parameterOpen.measurableSet
        intro w hw
        simp_rw [chart_density K (p := ((t,w),_)) (show active ((t,w),_) from ⟨ht,hw⟩)]
        rw [integral_const_mul, kernel_integral, mul_one]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        rw [density_formula, lift_density, kernel_outside hw, neg_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact cap_integral
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIVolume
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICompression
open Set Metric Topology Filter TypeIIRadial TypeIIFlux
open scoped ContDiff
noncomputable section
abbrev Z := ℂ × ℝ
def onSphere (p : Z) : Prop := ‖p.1‖^2+p.2^2=1
def north : Z := (0,1)
def compress (p : Z) := north + southWeight p • (plane (stereo p)-north)
theorem smooth_compress : ContDiff ℝ ∞ compress := by
  have hs : ContDiff ℝ ∞ southWeight := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_snd)
  exact contDiff_const.add (hs.smul ((smooth_plane.comp smooth_stereo).sub contDiff_const))
private theorem south_one {p : Z} (h : p.2 ≤ -(1/2)) : southWeight p = 1 :=
  Real.smoothTransition.one_of_one_le (by change 1 ≤ -2*p.2; linarith)
private theorem south_zero {p : Z} (h : 0 ≤ p.2) : southWeight p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by change -2*p.2 ≤ 0; linarith)
private theorem away_south {p : Z} (hp : onSphere p) (ha : -(1/2) ≤ p.2) (hb : p.2 ≤ 0) :
    1/4 ≤ ‖stereo p‖ := by
  have hh : 0 < 1-p.2 := by linarith
  rw [stereo_lower hb,norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), ← div_eq_inv_mul,
    le_div_iff₀ hh]
  have h₁ : p.2^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ p.2+1/2) (by linarith : 0 ≤ 1/2-p.2)]
  have h₂ : 1/2 ≤ ‖p.1‖ := by
    change ‖p.1‖^2+p.2^2=1 at hp
    nlinarith [norm_nonneg p.1]
  linarith
theorem compress_lower {p : Z} (hp : onSphere p) (h : p.2 ≤ 0) : compress p = plane (stereo p) := by
  rcases le_total p.2 (-(1/2)) with ha | ha
  · simp [compress, south_one ha]
  · have he : plane (stereo p) = north := plane_outer (away_south hp ha h)
    simp [compress,he]
theorem compress_upper {p : Z} (hp : onSphere p) (h : -(1/2) ≤ p.2) : compress p = north := by
  rcases le_total p.2 0 with ha | ha
  · exact (compress_lower hp ha).trans (plane_outer (away_south hp h ha))
  · simp [compress, south_zero ha]
theorem compress_unit {p : Z} (hp : onSphere p) : onSphere (compress p) := by
  rcases le_total p.2 0 with h | h
  · rw [compress_lower hp h]; exact plane_unit _
  · rw [compress_upper hp (by linarith)]
    norm_num [north,onSphere]
private theorem sphere_ne_zero {p : Z} (h : onSphere p) : p ≠ 0 := by
  rintro rfl
  norm_num [onSphere] at h
private theorem horizontal {p : Z} (hp : onSphere p) :
    ∃ c : ℝ, 0 ≤ c ∧ (compress p).1 = c • p.1 := by
  rcases le_total p.2 0 with h | h
  · refine ⟨stretch (‖stereo p‖^2)*(1-p.2)⁻¹, mul_nonneg (stretch_nonneg _)
      (inv_nonneg.mpr (by linarith)), ?_⟩
    rw [compress_lower hp h]
    change stretch (‖stereo p‖^2) • stereo p = _
    rw [← smul_smul, ← stereo_lower h]
  · refine ⟨0, le_rfl, ?_⟩
    rw [compress_upper hp (by linarith)]
    simp [north]
theorem chord_ne {p : Z} (hp : onSphere p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-t) • p + t • compress p ≠ 0 := by
  by_cases he : p.1 = 0
  · have hv : p.2 = 1 ∨ p.2 = -1 := by
      change ‖p.1‖^2+p.2^2=1 at hp
      rw [he] at hp
      norm_num at hp
      exact hp
    have hf : compress p = p := by
      rcases hv with h | h
      · rw [compress_upper hp (by linarith)]
        exact Prod.ext he.symm h.symm
      · rw [compress_lower hp (by linarith), stereo_lower (by linarith), he, smul_zero, plane_zero]
        exact Prod.ext he.symm h.symm
    rw [hf,← add_smul,sub_add_cancel,one_smul]
    exact sphere_ne_zero hp
  · rcases lt_or_eq_of_le ht.2 with h | rfl
    · obtain ⟨c,hc,hq⟩ := horizontal hp
      intro hz
      have H : (1-t) • p.1 + t • (compress p).1 = 0 := congrArg Prod.fst hz
      rw [hq, smul_smul, ← add_smul] at H
      exact he ((smul_eq_zero.mp H).resolve_left ((add_pos_of_pos_of_nonneg (sub_pos.mpr h)
        (mul_nonneg ht.1 hc)).ne'))
    · simpa using (sphere_ne_zero (compress_unit hp))
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem normalized_area {f : X → Z} {x : X} (hf : DifferentiableAt ℝ f x)
    (hs : ∀ᶠ y in 𝓝 x, onSphere (f y)) (v w : X) :
    sphereArea (compress (f x)) (fderiv ℝ (compress ∘ f) x v) (fderiv ℝ (compress ∘ f) x w) /
      (4*Real.pi) = -(weight (f x)*cross (fderiv ℝ (stereo ∘ f) x v) (fderiv ℝ (stereo ∘ f) x w)) := by
  have hp := hs.self_of_nhds
  rcases le_or_gt (f x).2 (-(1/2)) with hh | hh
  · have he : (compress ∘ f) =ᶠ[𝓝 x] plane ∘ stereo ∘ f := by
      filter_upwards [hs, hf.continuousAt.snd.eventually (gt_mem_nhds (show (f x).2 < 0 by linarith))]
        with y hy hyv
      exact compress_lower hy hyv.le
    have hd := (smooth_stereo.differentiable (by simp) _).comp x hf
    rw [compress_lower hp (by linarith), he.fderiv_eq, fderiv_comp x
      (smooth_plane.differentiable (by simp) _) hd]
    change sphereArea (plane _) (fderiv ℝ plane _ _) (fderiv ℝ plane _ _) / _ = _
    rw [weight, south_one hh, one_mul]
    exact plane_area (stereo (f x)) _ _
  · have he : (compress ∘ f) =ᶠ[𝓝 x] fun _ ↦ north := by
      filter_upwards [hs, hf.continuousAt.snd.eventually (lt_mem_nhds hh)] with y hy hyv
      exact compress_upper hy hyv.le
    have hw : weight (f x) = 0 := by
      rcases le_total (f x).2 0 with hl | hl
      · simp [weight, kernel_zero (away_south hp hh.le hl)]
      · simp [weight, south_zero hl]
    rw [he.fderiv_eq, hw]
    simp [sphereArea, cross]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICompression
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageCoordinates
open Set Metric Filter Topology MeasureTheory TypeIISurface TypeIIPush TypeIIMeridians
open TypeIIFlux TypeIICap TypeIICollar TypeIIThirdMeridian TypeIIVertexChart TypeIIVolume
open TypeIICompression
open scoped ContDiff unitInterval
noncomputable section
theorem unitVector_onSphere {p : ℂ × ℝ} (hp : p ≠ 0) : onSphere (unitVector p) := by
  let x := WithLp.toLp 2 p
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa [x] using hp)
  have he := WithLp.prod_norm_sq_eq_of_L2 x
  change ‖x‖^2 = ‖p.1‖^2+‖p.2‖^2 at he
  rw [Real.norm_eq_abs, sq_abs] at he
  change ‖‖x‖⁻¹ • p.1‖^2 + (‖x‖⁻¹ * p.2)^2 = 1
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← mul_add, ← he, ← mul_pow,
    inv_mul_cancel₀ h, one_pow]
theorem inverse_sphere {p : ℂ × ℝ} (hs : onSphere p) (hw : weight p ≠ 0) :
    ‖stereo p‖ < 1/4 ∧ leaf (stereo p) = p := by
  have lo : p.2 < 0 := lt_of_not_ge (fun h ↦ hw (weight_upper h))
  have small : ‖stereo p‖ < 1/4 := by
    by_contra! h
    exact hw (by simp [weight,kernel_zero h])
  refine ⟨small,?_⟩
  have hD : 0 < 1-p.2 := by linarith
  have hB : bump (stereo p) = 1 := bump.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (show ‖stereo p‖ ≤ 1/2 by linarith))
  have hsq : ‖stereo p‖^2 = (1+p.2)/(1-p.2) := by
    rw [stereo_lower lo.le, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hD.ne']
    unfold onSphere at hs
    nlinarith
  have hden : denom (stereo p) = 2/(1-p.2) := by
    rw [denom,hsq,hB]
    field_simp [hD.ne']
    ring
  apply Prod.ext
  · change (2*bump (stereo p)/denom (stereo p)) • stereo p = p.1
    rw [hden, hB, stereo_lower lo.le, smul_smul]
    convert one_smul ℝ p.1 using 2
    field_simp [hD.ne']
  · change (‖stereo p‖^2-bump (stereo p)^2)/denom (stereo p) = p.2
    rw [hsq,hB,hden]
    field_simp [hD.ne']
    ring
theorem parameter_coordinate (p : ℝ × ℝ) : parameter (coordinate p) = p := by
  apply Prod.ext <;> simp [coordinate, parameter]
def domain : Set Chart := (Ioo 0 2 ×ˢ parameterInterior) ×ˢ ball 0 (1/4)
theorem domain_open : IsOpen domain := (isOpen_Ioo.prod parameterOpen).prod isOpen_ball
theorem domain_extended {p : Chart} (h : p ∈ domain) : extended p := ⟨h.1.1,h.1.2⟩
variable (K : FilledMotions)
def page : Set PageChart := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ K.vertex.region
theorem compact_page : IsCompact (page K) := (isCompact_Icc.prod isCompact_Icc).prod K.vertex.compact_region
theorem maps_to_page : MapsTo (embed K) domain (page K) := by
  intro p hp
  have h := domain_extended hp
  exact ⟨⟨⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩,
    point_in_extended_region K ⟨h.1.1.le,h.1.2.le⟩ _⟩
def inverse (q : PageChart) : Chart :=
  ((capRadius K.vertex q.2, coordinate q.1), stereo (stationaryDirection q.2))
theorem left_inverse : LeftInvOn (inverse K) (embed K) domain := by
  intro p hp
  have h := domain_extended hp
  have hr : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨h.1.1.le,h.1.2.le⟩
  have hv : ‖p.2‖ < 1/4 := mem_ball_zero_iff.mp hp.2
  simp [inverse, embed, coordinate_parameter, capRadius_point K hr,
    stationary_point K hr, stereo_leaf_small (show ‖p.2‖ < 1/3 by linarith)]
theorem smooth_inverse {q : PageChart} (hq : q ∈ page K) : ContDiffAt ℝ ∞ (inverse K) q := by
  have hx := away_mark K.vertex hq.2
  have hr : ContDiffAt ℝ ∞ (capRadius K.vertex) q.2 :=
    (contDiffAt_const.mul ((smooth_radius hx).sub contDiffAt_const)).div_const _
  have hd : ContDiffAt ℝ ∞ stationaryDirection q.2 := by
    have hu := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff.contDiffAt.comp q.2
      (contDiffAt_id.sub contDiffAt_const : ContDiffAt ℝ ∞ (fun x : V ↦ x-mark) q.2)
    exact (smooth_unitVector (fun h ↦ (sub_ne_zero.mpr hx) ((WithLp.ofLp_injective 2) h))).comp q.2 hu
  exact ((hr.fun_comp (f := Prod.snd) q contDiffAt_snd).prodMk
    ((smooth_coordinate.comp contDiff_fst).contDiffAt)).prodMk
      ((smooth_stereo.contDiffAt.comp q.2 hd).fun_comp (f := Prod.snd) q contDiffAt_snd)
theorem shell_capRadius (x : V) : shell K (capRadius K.vertex x) = radius x := by
  change K.r/2 + K.r*(8*(radius x-K.r/2)/K.r)/8 = _
  field_simp [K.positive.ne']
  ring
private theorem radial_restore {x : V} (hx : x ≠ mark) :
    mark + radius x • WithLp.toLp 2 (stationaryDirection x) = x := by
  change mark + ‖x-mark‖ • (‖x-mark‖⁻¹ • (x-mark)) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)), one_smul, add_sub_cancel]
theorem image_of_weight {q : PageChart} (h : q ∈ page K)
    (hp : q.1.1 ∈ Ioo (0:ℝ) 1 ∧ q.1.2 ∈ Ioo (0:ℝ) 1)
    (hr : capRadius K.vertex q.2 ∈ Ioo (0:ℝ) 2)
    (hw : weight (stationaryDirection q.2) ≠ 0) :
    q ∈ embed K '' domain := by
  have hx := away_mark K.vertex h.2
  have hs : onSphere (stationaryDirection q.2) :=
    unitVector_onSphere (fun h ↦ (sub_ne_zero.mpr hx) ((WithLp.ofLp_injective 2) h))
  obtain ⟨hv,he⟩ := inverse_sphere hs hw
  refine ⟨inverse K q,⟨⟨hr,?_⟩,mem_ball_zero_iff.mpr hv⟩,?_⟩
  · change (parameter (coordinate q.1)).1 ∈ _ ∧ (parameter (coordinate q.1)).2 ∈ _
    rwa [parameter_coordinate]
  · change (parameter (coordinate q.1), mark+shell K (capRadius K.vertex q.2) •
      WithLp.toLp 2 (leaf (stereo (stationaryDirection q.2)))) = q
    rw [parameter_coordinate, shell_capRadius, he, radial_restore hx]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageCoordinates
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageSupport
open Set Metric Filter Topology TypeIISurface TypeIIPush TypeIIMeridians TypeIIFlux
open TypeIICap TypeIICollar TypeIIThirdMeridian TypeIIVertexChart TypeIIVolume TypeIIPageCoordinates
open scoped ContDiff unitInterval
noncomputable section
variable (K : FilledMotions)
def stationaryForm (q : PageChart) :=
  vertexForm (fun y : PageChart ↦ (stationary K.vertex y.2).1)
    (fun y : PageChart ↦ (stationary K.vertex y.2).2) (fun y ↦ stationaryDirection y.2) q
theorem stationary_zero {q : PageChart} (hq : q ∈ page K) : stationaryForm K q = 0 := by
  exact vertexForm_physical
    ((smooth_flatten K.vertex (away_mark K.vertex hq.2)).continuousAt.comp continuousAt_snd)
    (flatten_avoids K.vertex hq.2).2 _
private def flow (q : PageChart) := K.vertex.move q.1 (flatten K.vertex q.2)
private theorem physical_germ {q : PageChart} (hq : q ∈ page K)
    (he : (fun z : PageChart ↦ moving K.vertex z.1 z.2) =ᶠ[𝓝 q] physical ∘ flow K) :
    movingForm K q = 0 := by
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have hf := flatten_avoids K.vertex hq.2
  have hp : flow K q ≠ peg := (flow_avoids K.vertex s t hf.1 hf.2).2
  have hc : ContinuousAt (flow K) q :=
    K.vertex.smooth.continuous.continuousAt.comp (continuousAt_fst.prodMk
      ((smooth_flatten K.vertex (away_mark K.vertex hq.2)).continuousAt.comp continuousAt_snd))
  change vertexForm (movingPhase K) (movingPeg K) (movingMark K) q = _
  exact (vertexForm_germ (a := movingPhase K) (u := movingPeg K) (v := movingMark K)
    (he.fun_comp Prod.fst) (he.fun_comp Prod.snd) (Filter.EventuallyEq.refl _ _)).trans
      (vertexForm_physical hc hp _)
private def seamBand : Set PageChart :=
  {q | q.1.1 < 1/8 ∨ 7/8 < q.1.1 ∨ q.1.2 < 1/8 ∨ 7/8 < q.1.2}
private theorem seam_open : IsOpen seamBand := by
  have hs : Continuous (fun q : PageChart ↦ q.1.1) := continuous_fst.comp continuous_fst
  have ht : Continuous (fun q : PageChart ↦ q.1.2) := continuous_snd.comp continuous_fst
  change IsOpen ({q : PageChart | q.1.1 < 1/8} ∪
    ({q : PageChart | 7/8 < q.1.1} ∪ ({q : PageChart | q.1.2 < 1/8} ∪ {q : PageChart | 7/8 < q.1.2})))
  exact (isOpen_lt hs continuous_const).union ((isOpen_lt continuous_const hs).union
    ((isOpen_lt ht continuous_const).union (isOpen_lt continuous_const ht)))
private theorem seam_zero {q : PageChart} (hq : q ∈ page K) (hb : q ∈ seamBand) :
    movingForm K q = 0 := by
  apply physical_germ K hq
  filter_upwards [seam_open.mem_nhds hb] with z hz
  apply moving_on_collar
  rcases hz with h | h | h | h
  · exact Or.inl h.le
  · exact Or.inr (Or.inl h.le)
  · exact Or.inr (Or.inr (Or.inl h.le))
  · exact Or.inr (Or.inr (Or.inr h.le))
private theorem outside_zero {q : PageChart} (hq : q ∈ page K)
    (ho : 5*K.r/8 < radius q.2) : movingForm K q = 0 := by
  have h : Continuous (fun z : PageChart ↦ radius z.2) := (continuous_snd.sub continuous_const).norm
  apply physical_germ K hq
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds ho)] with z hz
  exact moving_outer K.vertex _ _ hz.le
private def innerParam : Set PageChart := {q | q.1.1 ∈ Ioo (0:ℝ) 1 ∧ q.1.2 ∈ Ioo (0:ℝ) 1}
private theorem innerParam_open : IsOpen innerParam :=
  (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst))
private theorem capRadius_lt {x : V} (ht : capRadius K.vertex x < 2) :
    radius x < 3*K.r/4 := by
  change 8*(radius x-K.r/2)/K.r < 2 at ht
  linarith [(div_lt_iff₀ K.positive).mp ht]
private theorem hole_zero {q : PageChart} (hp : q ∈ innerParam)
    (hr : capRadius K.vertex q.2 ≤ 0) : movingForm K q = 0 := by
  have hc : Continuous (fun z : PageChart ↦ capRadius K.vertex z.2) :=
    (continuous_const.mul ((continuous_snd.sub continuous_const).norm.sub continuous_const)).div_const _
  apply vertexForm_constant_phase (k := 1)
  filter_upwards [innerParam_open.mem_nhds hp,
    hc.continuousAt.eventually (gt_mem_nhds (show capRadius K.vertex q.2 < 1/2 by linarith))]
    with z hz hsmall
  let s : I := ⟨z.1.1,hz.1.1.le,hz.1.2.le⟩
  let t : I := ⟨z.1.2,hz.2.1.le,hz.2.2.le⟩
  have he := moving_inner K.vertex s t (capRadius_lt K (lt_trans hsmall (by norm_num))).le
  have h0 : ramp (capRadius K.vertex z.2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by change 3*capRadius K.vertex z.2-2 ≤ 0; linarith)
  change (moving K.vertex ((s:ℝ),(t:ℝ)) z.2).1 = 1
  rw [he]
  simp [pair,capLift,h0,turns]
theorem nonzero_in_image {q : PageChart} (hq : q ∈ page K) (hn : movingForm K q ≠ 0) :
    q ∈ embed K '' domain := by
  have hp : q ∈ innerParam := by
    by_contra h
    apply hn (seam_zero K hq ?_)
    by_contra hb
    apply h
    change ¬(_ < _ ∨ _ < _ ∨ _ < _ ∨ _ < _) at hb
    push Not at hb
    exact ⟨⟨by linarith [hb.1],by linarith [hb.2.1]⟩,
      ⟨by linarith [hb.2.2.1],by linarith [hb.2.2.2]⟩⟩
  have h₀ : 0 < capRadius K.vertex q.2 :=
    lt_of_not_ge (fun h ↦ hn (hole_zero K hp h))
  have h₂ : capRadius K.vertex q.2 < 2 := by
    by_contra! h
    change 2 ≤ 8*(radius q.2-K.r/2)/K.r at h
    exact hn (outside_zero K hq (by linarith [(le_div_iff₀ K.positive).mp h, K.positive]))
  apply image_of_weight K hq hp ⟨h₀,h₂⟩
  intro hz
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have he : movingMark K q = stationaryDirection q.2 := direction_inner K s t
    (by linarith [capRadius_lt K h₂,K.positive])
  apply hn
  simp [movingForm,vertexForm,he,hz]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageSupport
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageIntegral
open Set Metric Filter Topology MeasureTheory Module TypeIISurface TypeIIPush TypeIIMeridians
open TypeIIFlux TypeIICap TypeIICollar TypeIIVertexChart TypeIIVolume
open TypeIIPageCoordinates TypeIIPageSupport
open scoped ContDiff
noncomputable section
private theorem parameter_convex : Convex ℝ parameterInterior := by
  have he : parameterInterior = Complex.reCLM ⁻¹' Ioo (-8) 8 ∩ Complex.imCLM ⁻¹' Ioo (-8) 8 := by
    ext w
    change ((0 < (w.re+8)/16 ∧ (w.re+8)/16 < 1) ∧ (0 < (w.im+8)/16 ∧ (w.im+8)/16 < 1)) ↔
      ((-8 < w.re ∧ w.re < 8) ∧ (-8 < w.im ∧ w.im < 8))
    constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  rw [he]
  exact (convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap |>.inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)
private theorem domain_connected : IsPreconnected domain :=
  (((convex_Ioo _ _).prod parameter_convex).prod (convex_ball (0:ℂ) (1/4))).isPreconnected
variable (K : FilledMotions)
theorem integral_on_domain : ∫ p in domain, chartDensity K p = -1 := by
  have ht : (∫ r in Ioo (0:ℝ) 2, deriv ramp r) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_deriv_eq_sub (fun r _ ↦ smooth_ramp.differentiable (by simp) r)
        ((smooth_ramp.continuous_deriv (by simp)).intervalIntegrable _ _)]
    norm_num [ramp,Real.smoothTransition.one_of_one_le,Real.smoothTransition.zero_of_nonpos]
  have hw : (∫ w in parameterInterior, -kernel (right w)) = -1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w h ↦ by rw [kernel_outside h, neg_zero]), integral_neg, integral_right, kernel_integral]
  have hv : (∫ v in ball (0:ℂ) (1/4), kernel v) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun v h ↦ kernel_zero (le_of_not_gt (mt mem_ball_zero_iff.mpr h))), kernel_integral]
  rw [setIntegral_congr_fun domain_open.measurableSet
    (g := fun p : Chart ↦ (deriv ramp p.1.1 * -kernel (right p.1.2))*kernel p.2)
    (fun p hp ↦ by rw [chart_density_extended K (domain_extended hp), density_formula, lift_density])]
  rw [domain, Measure.volume_eq_prod Domain ℂ, setIntegral_prod_mul
    (fun p : Domain ↦ deriv ramp p.1 * -kernel (right p.2)) kernel, hv, mul_one,
    Measure.volume_eq_prod ℝ ℂ, setIntegral_prod_mul (deriv ramp) (fun w ↦ -kernel (right w)), ht, hw]
  norm_num
def cartesian : Chart ≃L[ℝ] PageChart :=
  (((ContinuousLinearEquiv.prodComm ℝ ℝ ℂ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℝ ℂ)).trans
      (Complex.equivRealProdCLM.prodCongr ((ContinuousLinearEquiv.prodComm ℝ ℝ ℂ).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm))
variable (e : Chart ≃L[ℝ] PageChart)
def rechart : Chart → Chart := e.symm ∘ embed K
def pageDensity (p : Chart) :=
  movingForm K (e p) (fun i ↦ e (productFrame i))
private theorem smooth_rechart : ContDiff ℝ ∞ (rechart K e) := e.symm.contDiff.comp (smooth_embed K)
private theorem chart_det_ne {p : Chart} (hp : p ∈ domain) : (fderiv ℝ (rechart K e) p).det ≠ 0 := by
  let g := rechart K e
  let h := inverse K ∘ e
  have he : e (g p) = embed K p := e.apply_symm_apply _
  have hh : DifferentiableAt ℝ h (g p) :=
    ((smooth_inverse K (he.symm ▸ maps_to_page K hp)).differentiableAt (by simp)).comp _ e.differentiableAt
  have hg := (smooth_rechart K e).differentiable (by simp) p
  have hi : (h ∘ g) =ᶠ[𝓝 p] id := by
    filter_upwards [domain_open.mem_nhds hp] with v hv
    simpa [h,g,rechart] using left_inverse K hv
  have hder : (fderiv ℝ h (g p)).comp (fderiv ℝ g p) = ContinuousLinearMap.id ℝ Chart := by
    rw [← fderiv_comp p hh hg, hi.fderiv_eq, fderiv_id]
  have hdet := congrArg ContinuousLinearMap.det hder
  change LinearMap.det (_ ∘ₗ _) = LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp,LinearMap.det_id] at hdet
  intro hz
  change LinearMap.det (fderiv ℝ g p).toLinearMap = 0 at hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet
private theorem chart_det_sign :
    (∀ p ∈ domain, 0 < (fderiv ℝ (rechart K e) p).det) ∨
    (∀ p ∈ domain, (fderiv ℝ (rechart K e) p).det < 0) :=
  domain_connected.mapsTo_Ioi_or_Iio
    (ContinuousLinearMap.continuous_det.comp ((smooth_rechart K e).continuous_fderiv (by simp))).continuousOn
    (fun _ hp ↦ chart_det_ne K e hp)
private theorem form_comp (A : Chart [⋀^Slots]→L[ℝ] ℝ) (L : Chart →L[ℝ] Chart) (F : Slots → Chart) :
    A (fun i ↦ L (F i)) = L.det * A F := by
  let b : Basis Slots ℝ Chart := (Module.finBasisOfFinrankEq ℝ Chart
    (n := 5) (by simp [Chart,Domain,Module.finrank_prod,Complex.finrank_real_complex])).reindex
      (Fintype.equivOfCardEq (by simp))
  have eq := A.toAlternatingMap.eq_smul_basis_det b
  change A.toAlternatingMap (L.toLinearMap ∘ F) = L.det * A.toAlternatingMap F
  rw [eq, AlternatingMap.smul_apply, AlternatingMap.smul_apply, b.det_comp]
  change _ * (_ * _) = _ * (_ * _)
  ring
set_option maxRecDepth 4800 in
theorem density_change (p : Chart) :
    chartDensity K p = (fderiv ℝ (rechart K e) p).det * pageDensity K e (rechart K e p) := by
  let A := (movingForm K (embed K p)).compContinuousLinearMap (e : Chart →L[ℝ] PageChart)
  have hd : fderiv ℝ (rechart K e) p = (e.symm : PageChart →L[ℝ] Chart).comp
      (fderiv ℝ (embed K) p) :=
    (e.symm.hasFDerivAt.comp p ((smooth_embed K).differentiable (by simp) p).hasFDerivAt).fderiv
  have H := form_comp A (fderiv ℝ (rechart K e) p) productFrame
  have he : e (rechart K e p) = embed K p := e.apply_symm_apply _
  have hv : (fun i ↦ e (fderiv ℝ (rechart K e) p (productFrame i))) =
      (fun i ↦ fderiv ℝ (embed K) p (productFrame i)) := by
    funext i
    simp [hd]
  simp only [A, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearEquiv.coe_coe] at H
  rw [hv] at H
  rw [pageDensity,he]
  exact H
private theorem integral_image :
    (∫ p in e ⁻¹' page K, pageDensity K e p) =
      ∫ p in domain, |(fderiv ℝ (rechart K e) p).det| • pageDensity K e (rechart K e p) := by
  have hu : rechart K e '' domain ⊆ e ⁻¹' page K := by
    rintro _ ⟨u,hu,rfl⟩
    simpa [rechart] using maps_to_page K hu
  have hz : ∀ p ∈ e ⁻¹' page K \ rechart K e '' domain, pageDensity K e p = 0 := by
    intro p hp
    have hn : movingForm K (e p) = 0 := by
      by_contra h
      obtain ⟨v,hv,he⟩ := nonzero_in_image K hp.1 h
      exact hp.2 ⟨v,hv,by simp [rechart,he]⟩
    simp [pageDensity,hn]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable) hu hz]
  have : (volume : Measure Domain).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℂ]
    infer_instance
  have : (volume : Measure Chart).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod Domain ℂ]
    infer_instance
  apply integral_image_eq_integral_abs_det_fderiv_smul volume domain_open.measurableSet
    (fun p _ ↦ ((smooth_rechart K e).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
  exact fun _ hx _ hy h ↦ (left_inverse K).injOn hx hy (e.symm.injective h)
theorem abs_page_integral : |∫ p in e ⁻¹' page K, pageDensity K e p| = 1 := by
  rw [integral_image]
  rcases chart_det_sign K e with h | h
  · rw [setIntegral_congr_fun domain_open.measurableSet (g := chartDensity K)
      (fun p hp ↦ by rw [abs_of_pos (h p hp), smul_eq_mul, ← density_change]), integral_on_domain]
    norm_num
  · rw [setIntegral_congr_fun domain_open.measurableSet (g := fun p ↦ -chartDensity K p)
      (fun p hp ↦ by rw [abs_of_neg (h p hp), smul_eq_mul, neg_mul, ← density_change]),
      integral_neg, integral_on_domain]
    norm_num
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageIntegral
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIOrdinaryArea
open Set Metric Filter Topology MeasureTheory TypeIISurface TypeIIPush TypeIIMeridians
open TypeIIFlux TypeIICap TypeIICollar TypeIIVertexChart TypeIIVolume TypeIIPageCoordinates
open TypeIIPageSupport TypeIIPageIntegral TypeIICompression TypeIIRadial
open scoped ContDiff unitInterval
noncomputable section
variable {X : Type*}
def fourValue (u v : X → X → ℝ) (p : Fin 4 → X) :=
  u (p 0) (p 1)*v (p 2) (p 3) - u (p 0) (p 2)*v (p 1) (p 3) +
    u (p 0) (p 3)*v (p 1) (p 2) + u (p 1) (p 2)*v (p 0) (p 3) -
    u (p 1) (p 3)*v (p 0) (p 2) + u (p 2) (p 3)*v (p 0) (p 1)
def fiveValue (a : X → ℝ) (u v : X → X → ℝ) (p : Fin 5 → X) :=
  ∑ i : Fin 5, (-1:ℝ)^(i:ℕ)*a (p i)*fourValue u v (p ∘ i.succAbove)
def minor (c d : X → ℝ) (v w : X) := c v*d w - c w*d v
private theorem det_four (a b c d : X → ℝ) (p : Fin 4 → X) :
    (Matrix.of (fun i j : Fin 4 ↦ (![a,b,c,d] j) (p i))).det =
      fourValue (minor a b) (minor c d) p := by
  rw [omaFour]
  norm_num [Matrix.of_apply,minor,fourValue]
  ring
theorem det_five (a b c d e : X → ℝ) (p : Fin 5 → X) :
    (Matrix.of (fun i j : Fin 5 ↦ (![a,b,c,d,e] j) (p i))).det =
      fiveValue a (minor b c) (minor d e) p := by
  rw [Matrix.det_succ_column_zero, fiveValue]
  apply Finset.sum_congr rfl
  intro i _
  change _ * (Matrix.of (fun j k : Fin 4 ↦ (![b,c,d,e] k) ((p ∘ i.succAbove) j))).det = _
  rw [det_four]
  rfl
private theorem five_scale (a : X → ℝ) (u v : X → X → ℝ) (c d : ℝ) (p : Fin 5 → X) :
    fiveValue a (fun x y ↦ c*u x y) (fun x y ↦ d*v x y) p = (c*d)*fiveValue a u v p := by
  rw [fiveValue,fiveValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold fourValue
  ring
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
private def numbered : Fin 5 ≃ Slots := (@finSumFinEquiv 3 2).symm
private def chartArea (f : X → Z) (x v w : X) :=
  cross (fderiv ℝ (stereo ∘ f) x v) (fderiv ℝ (stereo ∘ f) x w)
def spherePull (f : X → Z) (x h k : X) :=
  sphereArea (f x) (fderiv ℝ f x h) (fderiv ℝ f x k)/(4*Real.pi)
def ordinaryFive (a : X → ℂ) (u v : X → Z) (x : X) (F : Slots → X) :=
  fiveValue (phaseCovector a x) (spherePull u x) (spherePull v x) (F ∘ numbered)
theorem ordinaryFive_numbered (a : X → ℂ) (u v : X → Z) (x : X) (F : Fin 5 → X) :
    ordinaryFive a u v x (F ∘ (@finSumFinEquiv 3 2)) =
      fiveValue (phaseCovector a x) (spherePull u x) (spherePull v x) F := by
  simp [ordinaryFive, numbered, Function.comp_assoc]
private theorem vertex_value (a : X → ℂ) (u v : X → Z) (x : X) (F : Slots → X) :
    vertexForm a u v x F = (weight (u x)*weight (v x)) *
      fiveValue (phaseCovector a x) (chartArea u x) (chartArea v x) (F ∘ numbered) := by
  let b (y : X) := (fderiv ℝ (stereo ∘ u) x y).re
  let c (y : X) := (fderiv ℝ (stereo ∘ u) x y).im
  let d (y : X) := (fderiv ℝ (stereo ∘ v) x y).re
  let e (y : X) := (fderiv ℝ (stereo ∘ v) x y).im
  have hu : minor b c = chartArea u x := by funext h k; simp [b,c,minor,chartArea,cross,mul_comm]
  have hv : minor d e = chartArea v x := by funext h k; simp [d,e,minor,chartArea,cross,mul_comm]
  rw [vertexForm_eval, ← hu, ← hv, ← det_five]
  apply congrArg (fun y ↦ (weight (u x)*weight (v x))*y)
  refine (Matrix.det_submatrix_equiv_self numbered _).symm.trans ?_
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> rfl
theorem ordinary_compressions (a : X → ℂ) {u v : X → Z} {x : X}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hs : ∀ᶠ y in 𝓝 x, onSphere (u y)) (ht : ∀ᶠ y in 𝓝 x, onSphere (v y))
    (F : Slots → X) :
    ordinaryFive a (compress ∘ u) (compress ∘ v) x F = vertexForm a u v x F := by
  let area (f : X → Z) (h k : X) :=
    sphereArea (f x) (fderiv ℝ f x h) (fderiv ℝ f x k)/(4*Real.pi)
  have he {f : X → Z} (hf : DifferentiableAt ℝ f x) (hsf : ∀ᶠ y in 𝓝 x, onSphere (f y)) :
      area (compress ∘ f) = fun h k ↦ -weight (f x) * chartArea f x h k := by
    funext h k
    simpa [area,chartArea] using normalized_area hf hsf h k
  change fiveValue _ (area _) (area _) _ = _
  rw [he hu hs, he hv ht, five_scale, neg_mul_neg, vertex_value]
theorem phase_of_unit (a : X → ℂ) {x : X} (ha : ‖a x‖ = 1) (v : X) :
    phaseCovector a x v = cross (a x) (fderiv ℝ a x v)/(2*Real.pi) := by
  have h : Complex.normSq (a x) = 1 := by rw [← Complex.sq_norm,ha,one_pow]
  simp [phaseCovector,cross,Complex.inv_def,h,div_eq_inv_mul]
  ring
variable (K : FilledMotions)
private theorem physical_unit {x : V} (ha : x.fst ≠ 0) (hp : x ≠ peg) :
    ‖(physical x).1‖ = 1 ∧ onSphere (physical x).2 := by
  constructor
  · simp [physical,axial,Complex.norm_exp,norm_ne_zero_iff.mpr ha]
  · exact unitVector_onSphere (pegVector_ne_zero hp)
private theorem cap_unit (r : ℝ) (w : ℂ) : ‖(pair r w).1‖ = 1 ∧ onSphere (pair r w).2 := by
  refine ⟨by simp [pair,turns,Complex.norm_exp],?_⟩
  exact unitVector_onSphere (pegVector_ne_zero (eraseTunnel_avoids _ _))
theorem unit_germ {q : PageChart} (hq : q ∈ page K) :
    ∀ᶠ y in 𝓝 q, ‖movingPhase K y‖ = 1 ∧ onSphere (movingPeg K y) ∧ onSphere (movingMark K y) := by
  let f (z : PageChart) := K.vertex.move z.1 (flatten K.vertex z.2)
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have hf := flatten_avoids K.vertex hq.2
  have hp := flow_avoids K.vertex s t hf.1 hf.2
  have hc : ContinuousAt f q :=
    K.vertex.smooth.continuous.continuousAt.comp (continuousAt_fst.prodMk
      ((smooth_flatten K.vertex (away_mark K.vertex hq.2)).continuousAt.comp continuousAt_snd))
  have hax : ContinuousAt (fun z ↦ (f z).fst) q := (WithLp.continuous_fst 2 ℂ ℝ).continuousAt.comp hc
  filter_upwards [hax.eventually_ne hp.1, hc.eventually_ne hp.2,
    (continuousAt_snd (p := q)).eventually_ne (away_mark K.vertex hq.2)] with z haz hpeg hm
  have hy : onSphere (movingMark K z) := unitVector_onSphere
    (fun he ↦ TypeIIThirdMeridian.vector_ne K hm z.1.1 z.1.2 ((WithLp.ofLp_injective 2) he))
  have H : ‖(moving K.vertex z.1 z.2).1‖ = 1 ∧ onSphere (moving K.vertex z.1 z.2).2 := by
    have hphys := physical_unit haz hpeg
    by_cases ht : z.1.1 ∈ Icc (0:ℝ) 1 ∧ z.1.2 ∈ Icc (0:ℝ) 1
    · rcases le_total (5*K.r/8) (radius z.2) with ho | hi
      · rw [moving_outer K.vertex _ _ ho]
        exact hphys
      · let s' : I := ⟨z.1.1,ht.1⟩
        let t' : I := ⟨z.1.2,ht.2⟩
        have h := moving_inner K.vertex s' t' (x := z.2)
          (by change radius z.2 ≤ 3*K.r/4; linarith [K.positive])
        rw [show moving K.vertex z.1 z.2 = _ from h]
        exact cap_unit _ _
    · have hb : z.1.1 ≤ 1/8 ∨ 7/8 ≤ z.1.1 ∨ z.1.2 ≤ 1/8 ∨ 7/8 ≤ z.1.2 := by
        by_contra h
        push Not at h
        exact ht ⟨⟨by linarith [h.1],by linarith [h.2.1]⟩,
          ⟨by linarith [h.2.2.1],by linarith [h.2.2.2]⟩⟩
      rw [moving_on_collar K.vertex _ hb]
      exact hphys
  exact ⟨H.1,H.2,hy⟩
theorem ordinary_moving {q : PageChart} (hq : q ∈ page K) (F : Slots → PageChart) :
    ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K) q F =
      movingForm K q F := by
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have hm := (smooth_moving K.vertex s t hq.2).differentiableAt (by simp)
  have hs := unit_germ K hq
  have hu : DifferentiableAt ℝ (movingPeg K) q := hm.snd
  have hv : DifferentiableAt ℝ (movingMark K) q :=
    (TypeIIThirdMeridian.smooth_direction K q hq.2).differentiableAt (by simp)
  rw [movingForm]
  exact ordinary_compressions (movingPhase K) hu hv
    (hs.mono fun _ h ↦ h.2.1) (hs.mono fun _ h ↦ h.2.2) F
theorem ordinary_page_integral (e : Chart ≃L[ℝ] PageChart) :
    |∫ p in e ⁻¹' page K, ordinaryFive (movingPhase K) (compress ∘ movingPeg K)
      (compress ∘ movingMark K) (e p) (fun i ↦ e (productFrame i))| = 1 := by
  rw [setIntegral_congr_fun ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable)
    (g := pageDensity K e) (fun p hp ↦ ordinary_moving K hp _), abs_page_integral]
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIOrdinaryArea
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIFiveCoordinates
open Set Filter Topology MeasureTheory TypeIISurface TypeIIPush TypeIIMeridians TypeIICap
open TypeIIVertexChart TypeIIVolume TypeIIPageCoordinates TypeIIPageIntegral
open TypeIICompression TypeIIOrdinaryArea TypeIICollar TypeIIThirdMeridian
open scoped ContDiff unitInterval
noncomputable section
abbrev Local := Fin 5 → ℝ
def groupLinear : Local ≃ₗ[ℝ] Chart where
  toFun x := ((x 0,⟨x 1,x 2⟩),⟨x 3,x 4⟩)
  invFun p := ![p.1.1,p.1.2.re,p.1.2.im,p.2.re,p.2.im]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' a x := by ext <;> simp [Complex.ext_iff,Complex.mul_re,Complex.mul_im]
def groupCoordinates := groupLinear.toContinuousLinearEquiv
theorem group_apply (x : Local) : groupCoordinates x =
    ((x 0,(⟨x 1,x 2⟩ : ℂ)),(⟨x 3,x 4⟩ : ℂ)) := rfl
theorem group_frame (i : Slots) :
    groupCoordinates ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i)) = productFrame i := by
  rcases i with i | i <;> fin_cases i <;>
    norm_num [group_apply,productFrame,frame,Pi.basisFun_apply,Pi.single_apply,
      finSumFinEquiv,Prod.ext_iff,Complex.ext_iff] <;> decide
theorem group_measure : MeasurePreserving groupCoordinates volume volume := by
  let order :=  (@finSumFinEquiv 3 2).symm
  have h₁ := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Slots ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Slots ↦ ℝ) order)
  have hc := MeasurePreserving.symm _ Complex.volume_preserving_equiv_pi
  have h₃ := ((MeasurePreserving.id (volume : Measure ℝ)).prod hc).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
  have H := (h₃.prod hc).comp h₁
  apply H.congr groupCoordinates.continuous.measurable
  filter_upwards with x
  change ((x 0,(x 1 : ℂ)+(x 2 : ℂ)*Complex.I),(x 3 : ℂ)+(x 4 : ℂ)*Complex.I) =
    ((x 0,⟨x 1,x 2⟩),(⟨x 3,x 4⟩:ℂ))
  simp [Complex.ext_iff]
variable (K : FilledMotions) (e : Local ≃L[ℝ] PageChart)
theorem integral_numbered :
    |∫ p in e ⁻¹' page K, ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K)
      (e p) (fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i)))| = 1 := by
  let E := groupCoordinates.symm.trans e
  let h (z : Chart) := ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K)
    (E z) (fun i ↦ E (productFrame i))
  have hi : |∫ z in E ⁻¹' page K, h z| = 1 := ordinary_page_integral K E
  rw [← group_measure.setIntegral_preimage_emb groupCoordinates.toHomeomorph.measurableEmbedding
    h (E ⁻¹' page K)] at hi
  have he : ∀ x, E (groupCoordinates x) = e x := fun x ↦ by simp [E]
  have hD : groupCoordinates ⁻¹' (E ⁻¹' page K) = e ⁻¹' page K := by
    ext x
    simp [he]
  rw [hD] at hi
  have hF : (fun i ↦ E (productFrame i)) =
      (fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i))) := by
    funext i
    rw [← group_frame i, he]
  simpa only [h,he,hF] using hi
abbrev circleMap : Local → ℂ := movingPhase K ∘ e
abbrev firstSphere : Local → Z := (compress ∘ movingPeg K) ∘ e
abbrev secondSphere : Local → Z := (compress ∘ movingMark K) ∘ e
def vertexDensity (x : Local) := fiveValue (phaseCovector (circleMap K e) x)
  (spherePull (firstSphere K e) x) (spherePull (secondSphere K e) x) (Pi.basisFun ℝ (Fin 5))
private theorem pulled_area {f : PageChart → Z} {x : Local} (hf : DifferentiableAt ℝ f (e x)) :
    spherePull (f ∘ e) x = fun a b ↦ spherePull f (e x) (e a) (e b) := by
  funext a b
  simp [spherePull,fderiv_comp x hf e.differentiableAt,e.hasFDerivAt.fderiv]
theorem density_ordinary {x : Local} (hx : e x ∈ page K) : vertexDensity K e x =
    ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K)
      (e x) (fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i))) := by
  let q := e x
  let s : I := ⟨q.1.1,hx.1.1⟩
  let t : I := ⟨q.1.2,hx.1.2⟩
  have hm := (smooth_moving K.vertex s t hx.2).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (movingPhase K) q := hm.fst
  have hu : DifferentiableAt ℝ (movingPeg K) q := hm.snd
  have hv : DifferentiableAt ℝ (movingMark K) q := (smooth_direction K q hx.2).differentiableAt (by simp)
  have hp : ⇑(phaseCovector (circleMap K e) x) = ⇑(phaseCovector (movingPhase K) q) ∘ e := by
    funext z
    have hD : fderiv ℝ (circleMap K e) x = (fderiv ℝ (movingPhase K) q).comp (e : Local →L[ℝ] PageChart) :=
      (ha.hasFDerivAt.comp x e.hasFDerivAt).fderiv
    simp only [phaseCovector,hD]
    rfl
  have hu' := pulled_area e ((smooth_compress.differentiable (by simp) _).comp q hu)
  have hv' := pulled_area e ((smooth_compress.differentiable (by simp) _).comp q hv)
  change _ = ordinaryFive _ _ _ _ ((fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) i)) ∘ (@finSumFinEquiv 3 2))
  rw [ordinaryFive_numbered,vertexDensity,hp,firstSphere,secondSphere,hu',hv']
  rfl
theorem integral_vertexDensity : |∫ x in e ⁻¹' page K, vertexDensity K e x| = 1 := by
  rw [setIntegral_congr_fun ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable)
    (fun x hx ↦ density_ordinary K e hx),integral_numbered]
theorem integral_rows (a b c d f : Local → Local → ℝ)
    (ha : ∀ x ∈ e ⁻¹' page K, a x = phaseCovector (circleMap K e) x)
    (hu : ∀ x ∈ e ⁻¹' page K, minor (b x) (c x) = spherePull (firstSphere K e) x)
    (hv : ∀ x ∈ e ⁻¹' page K, minor (d x) (f x) = spherePull (secondSphere K e) x) :
    |∫ x in e ⁻¹' page K, (Matrix.of (fun i j : Fin 5 ↦
      (![a x,b x,c x,d x,f x] i) ((Pi.basisFun ℝ (Fin 5)) j))).det| = 1 := by
  rw [setIntegral_congr_fun ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable)
    (g := vertexDensity K e) _ , integral_vertexDensity]
  intro x hx
  dsimp only
  rw [← Matrix.det_transpose]
  change (Matrix.of (fun i j : Fin 5 ↦ (![a x,b x,c x,d x,f x] j) ((Pi.basisFun ℝ (Fin 5)) i))).det = _
  rw [det_five,ha x hx,hu x hx,hv x hx]
  rfl
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIFiveCoordinates
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.PhysicalPage
open Set Filter Topology
open scoped ContDiff unitInterval
open TypeIISurface CoherentDeletions
open Submission.Lib.SurgeryVertex (Moving Leaf)
noncomputable section
abbrev D := ℝ × ℝ × V
abbrev W (M : Motion) := (filled M).vertex.region
def spatial : (Fin 5 → ℝ) ≃ₗ[ℝ] D where
  toFun x := (x 0, x 4, WithLp.toLp 2 ((⟨x 1,x 2⟩ : ℂ), x 3))
  invFun z := ![z.1,z.2.2.fst.re,z.2.2.fst.im,z.2.2.snd,z.2.1]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    refine Prod.ext rfl (Prod.ext rfl ((WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)))
    change (⟨a * x 1, a * x 2⟩ : ℂ) = a • (⟨x 1,x 2⟩ : ℂ)
    apply Complex.ext <;> simp
def read := spatial.toContinuousLinearEquiv
def chart : D ≃L[ℝ] TypeIIVertexChart.PageChart :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ V).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ V))
variable (M : Motion) (F : M.Flags)
theorem mem_region (x : V) : x ∈ W M ↔
    ‖x‖ ≤ M.R ∧ M.r ≤ ‖x.fst‖ ∧ M.r ≤ ‖x-peg‖ ∧ M.r/2 ≤ ‖x-mark‖ := by
  simp only [W, TypeIIPush.Model.region, mem_ofPred_eq,TypeIIPush.Model.clearance,le_min_iff,sub_nonneg]
  rfl
theorem mem_body (p : ℝ × V) : p ∈ Submission.Lib.SurgeryVertex.body true M.r M.R ↔
    p.1 ∈ Icc 0 1 ∧ p.2 ∈ W M := by
  open Submission.Lib.SurgeryVertex in
    change (p ∈ slab _ ∧ _) ↔ _
  rw [mem_region]
  constructor
  · rintro ⟨⟨hs,hR⟩,hc⟩
    exact ⟨hs, mem_closedBall_zero_iff.mp hR,hc .tunnel,hc .peg,hc .mark⟩
  · rintro ⟨hs,hR,ha,hb,hm⟩
    refine ⟨⟨hs,mem_closedBall_zero_iff.mpr hR⟩,?_⟩
    rintro (_|_|_) <;> assumption
def domain : Set (Fin 5 → ℝ) := read ⁻¹' (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ W M))
theorem domain_page : domain M = (read.trans chart) ⁻¹' TypeIIPageCoordinates.page (filled M) := by
  ext x
  exact ⟨fun ⟨ht,hs,hx⟩ ↦ ⟨⟨hs,ht⟩,hx⟩, fun ⟨⟨hs,ht⟩,hx⟩ ↦ ⟨ht,hs,hx⟩⟩
def endpoint (z : ℝ × V) : V := (filled M).vertex.move (z.1,1) z.2
def pos (c : Leaf) (z : D) : V := M.position F z.1 z.2 c
theorem path_pos (c : Leaf) (z : D) : pos M F c z =
    (M.path ((F.controls z.2 c).1,(F.controls z.2 c).2,z.1) z.2).2 := rfl
theorem smooth_pos (c : Leaf) : ContDiff ℝ ∞ (pos M F c) := by
  have hc : ContDiff ℝ ∞ (fun p ↦ F.controls p c) := by
    unfold Submission.Lib.SurgeryVertex.Flags.controls
    exact (contDiff_const.sub ((contDiff_const.sub F.smooth_mark).mul contDiff_const)).prodMk
      (contDiff_const.sub ((contDiff_const.sub F.smooth_peg).mul contDiff_const))
  exact contDiff_snd.comp (M.smooth_path.comp ((((hc.fst.comp contDiff_snd).prodMk
    ((hc.snd.comp contDiff_snd).prodMk contDiff_fst))).prodMk contDiff_snd))
theorem start (c : Leaf) (p : ℝ × V) : pos M F c (0,p) = p.2 :=
  congrArg Prod.snd (M.path_start _ _ _)
theorem finish (c : Leaf) (p : ℝ × V) : pos M F c (1,p) = endpoint M p := by
  simp only [pos, Submission.Lib.SurgeryVertex.Moving.position,Real.smoothTransition.one,
    sub_self, zero_mul, add_zero]
  exact DFunLike.congr_fun (M.common _ _ _) _
theorem seam (c : Leaf) (t : ℝ) (p : ℝ × V) (hs : p.1 ≤ 1/8 ∨ 7/8 ≤ p.1) :
    pos M F c (t,p) = p.2 := congrArg Prod.snd (M.path_seam _ _ _ hs)
theorem smooth_endpoint : ContDiff ℝ ∞ (endpoint M) :=
  (filled M).vertex.smooth.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
theorem outside (c : Leaf) (z : D) (hs : z.2.1 ∈ Icc (0:ℝ) 1) (hx : z.2.2 ∉ W M) :
    pos M F c z = z.2.2 := by
  rw [path_pos]
  apply congrArg Prod.snd
  by_cases hR : M.R ≤ ‖z.2.2‖
  · exact M.path_far _ _ _ (by linarith [M.positive])
  have hsl : z.2 ∈ Submission.Lib.SurgeryVertex.slab M.R :=
    ⟨hs,mem_closedBall_zero_iff.mpr (le_of_not_ge hR)⟩
  rw [mem_region] at hx
  have hh : ‖z.2.2.fst‖ ≤ M.r ∨ ‖z.2.2-peg‖ ≤ M.r ∨ ‖z.2.2-mark‖ ≤ M.r/2 := by
    by_contra! h
    exact hx ⟨le_of_not_ge hR,h.1.le,h.2.1.le,h.2.2.le⟩
  have ctrl (k : Leaf) (hk : Submission.Lib.SurgeryVertex.clearance true k z.2.2 ≤
      Submission.Lib.SurgeryVertex.radius M.r k) :
      (F.mark z.2,F.peg z.2) = k.bits := (F.germ k z.2 hsl hk).self_of_nhds
  rcases hh with h | h | h
  · have eq := ctrl .tunnel h
    have h' : ‖z.2.2.fst‖ ≤ 2*M.r := by linarith [M.positive]
    have H₀ : F.mark z.2 = 0 := congrArg Prod.fst eq
    have H₁ : F.peg z.2 = 0 := congrArg Prod.snd eq
    cases c <;> simp [Submission.Lib.SurgeryVertex.Flags.controls,Leaf.bits,H₀,H₁]
    · exact M.path_tunnel _ _ h'
    · rw [M.path_common]; exact M.path_tunnel _ _ h'
    · exact M.path_tunnel _ _ h'
  · have eq := ctrl .peg h
    have H : F.peg z.2 = 1 := congrArg Prod.snd eq
    simp [Submission.Lib.SurgeryVertex.Flags.controls,H]
    exact M.path_peg _ _ (by linarith [M.positive] : ‖z.2.2-peg‖ ≤ 2*M.r)
  · have eq := ctrl .mark h
    have H : F.mark z.2 = 1 := congrArg Prod.fst eq
    simp [Submission.Lib.SurgeryVertex.Flags.controls,H]
    exact M.path_mark _ _ (by linarith [M.positive] : ‖z.2.2-mark‖ ≤ M.r)
private theorem avoids_fixed {m b t : ℝ} {p : ℝ × V} {A : Set V}
    (hfix : ∀ y ∈ A, M.path (m,b,t) (p.1,y) = (p.1,y)) (h : p.2 ∉ A) :
    (M.path (m,b,t) p).2 ∉ A := by
  intro hin
  have he := hfix _ hin
  have hs : (p.1,(M.path (m,b,t) p).2) = M.path (m,b,t) p := rfl
  rw [hs] at he
  exact h (congrArg Prod.snd ((M.path (m,b,t)).injective he) ▸ hin)
theorem valid (z : D) (ha : z.2.2.fst ≠ 0) (hp : z.2.2 ≠ peg) (hm : z.2.2 ≠ mark) :
    (pos M F .tunnel z).fst ≠ 0 ∧ pos M F .peg z ≠ peg ∧ pos M F .mark z ≠ mark := by
  simp only [path_pos,Submission.Lib.SurgeryVertex.Flags.controls, Leaf.bits,
    sub_zero,sub_self,mul_zero,mul_one,sub_sub_cancel]
  refine ⟨?_,?_,?_⟩
  · apply avoids_fixed M (A := {v | v.fst = 0}) _ ha
    intro y hy
    have h : ‖y.fst‖ ≤ 2*M.r := by rw [show y.fst = 0 from hy,norm_zero]; linarith [M.positive]
    rcases F.separated z.2 with e | e
    · rw [e,M.path_common]; exact M.path_tunnel _ _ h
    · rw [e]; exact M.path_tunnel _ _ h
  · apply avoids_fixed M (A := {peg}) _ hp
    rintro _ rfl
    exact M.path_peg _ _ (by simp [M.positive.le])
  · apply avoids_fixed M (A := {mark}) _ hm
    rintro _ rfl
    exact M.path_mark _ _ (by simp [M.positive.le])
end
end Submission.Obl.Surgery__movingMeridianMoment.PhysicalPage
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
open Set Filter Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev Covectors (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :=
  X [⋀^Fin k]→L[ℝ] ℝ
def horizontal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    Covectors (ℝ × X) k →L[ℝ] Covectors X k :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ X)
def temporal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    Covectors (ℝ × X) (k+1) →L[ℝ] Covectors X k :=
  horizontal X k ∘L ContinuousLinearMap.apply ℝ _ (1,0) ∘L curryLeftLI.toContinuousLinearMap
private theorem removeNth_cons_succ {A : Type*} {k : ℕ} (i : Fin (k+1)) (x : A) (v : Fin (k+1) → A) :
    i.succ.removeNth (α := fun _ ↦ A) (Fin.cons x v) = Fin.cons (α := fun _ ↦ A) x (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [Fin.removeNth]
theorem temporal_alternatize {k : ℕ} (A : (ℝ × X) →L[ℝ] Covectors (ℝ × X) (k+1)) :
    temporal X (k+1) (alternatizeUncurryFin A) =
      horizontal X (k+1) (A (1,0)) -
        alternatizeUncurryFin (temporal X k ∘L A ∘L ContinuousLinearMap.inr ℝ ℝ X) := by
  ext v
  let w (i : Fin (k+1)) : ℝ × X := (0, v i)
  change alternatizeUncurryFin A (Fin.cons (1,0) w) =
    (A (1,0)) w - alternatizeUncurryFin (temporal X k ∘L A ∘L ContinuousLinearMap.inr ℝ ℝ X) v
  rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
    Fin.val_succ, Fin.cons_succ, removeNth_cons_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib]
  rfl
theorem hasDerivAt_horizontal_of_closed {k : ℕ} {a : (ℝ × X) → Covectors (ℝ × X) (k+1)}
    {t : ℝ} {x : X} (ha : DifferentiableAt ℝ a (t,x)) (hc : extDeriv a (t,x) = 0) :
    HasDerivAt (fun s ↦ horizontal X (k+1) (a (s,x)))
      (extDeriv (fun y ↦ temporal X k (a (t,y))) x) t := by
  have hDx := (temporal X k).hasFDerivAt.comp x
    (ha.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have htime : HasDerivAt (fun s : ℝ ↦ (s,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have ht := (horizontal X (k+1)).hasFDerivAt.comp_hasDerivAt t
    (ha.hasFDerivAt.comp_hasDerivAt t htime)
  have h := temporal_alternatize (fderiv ℝ a (t,x))
  change temporal X (k+1) (extDeriv a (t,x)) = _ at h
  rw [hc, _root_.map_zero] at h
  change HasDerivAt _ (alternatizeUncurryFin (fderiv ℝ ((temporal X k) ∘ a ∘ Prod.mk t) x)) t
  rw [hDx.fderiv, ← sub_eq_zero.mp h.symm]
  exact ht
private theorem contDiff_tube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × ℝ → F} {x : X} {a b : ℝ} (n : ℕ)
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (x,t)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f (U ×ˢ uIcc a b) := by
  let W := {w | ContDiffAt ℝ n f w}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun w hw ↦
    (show ContDiffAt ℝ n f w from hw).eventually (by simp)
  have hsub : ({x} : Set X) ×ˢ uIcc a b ⊆ W := by
    rintro ⟨x',t⟩ ⟨hx', ht⟩
    obtain rfl : x' = x := hx'
    exact contDiffAt_infty.mp (hf t ht) n
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc hW hsub
  exact ⟨U,hU,hx rfl,fun w hw ↦
    (show ContDiffAt ℝ n f w from hUV ⟨hw.1,hV hw.2⟩).contDiffWithinAt⟩
theorem contDiffAt_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × ℝ → F} {x : X} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (fun y ↦ ∫ t in a..b, f (y,t)) x := by
  refine contDiffAt_infty.mpr fun n ↦ ?_
  obtain ⟨U,hU,hx,h⟩ := contDiff_tube n hf
  exact (ContDiffOn.parametric_intervalIntegral (f := fun y t ↦ f (y,t)) hU h).contDiffAt
    (hU.mem_nhds hx)
def homotopyIntegral {k : ℕ} (f : (ℝ × X) → Covectors (ℝ × X) (k+1)) (a b : ℝ) :
    X → Covectors X k := fun x ↦ ∫ t in a..b, temporal X k (f (t,x))
theorem contDiffAt_homotopyIntegral {k : ℕ} {f : (ℝ × X) → Covectors (ℝ × X) (k+1)}
    {a b : ℝ} {x : X} (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (t,x)) :
    ContDiffAt ℝ ∞ (homotopyIntegral f a b) x := by
  apply contDiffAt_intervalIntegral (f := fun w : X × ℝ ↦ temporal X k (f w.swap))
  intro t ht
  exact (temporal X k).contDiff.contDiffAt.comp _ ((hf t ht).comp (x,t) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))
theorem extDeriv_homotopyIntegral {k : ℕ} {f : (ℝ × X) → Covectors (ℝ × X) (k+1)}
    {a b : ℝ} {x : X} (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (t,x))
    (hc : ∀ t ∈ uIcc a b, extDeriv f (t,x) = 0) :
    extDeriv (homotopyIntegral f a b) x =
      horizontal X (k+1) (f (b,x)) - horizontal X (k+1) (f (a,x)) := by
  let g (w : X × ℝ) := temporal X k (f w.swap)
  have hg (t : ℝ) (ht : t ∈ uIcc a b) : ContDiffAt ℝ ∞ g (x,t) :=
    (temporal X k).contDiff.contDiffAt.comp _ ((hf t ht).comp (x,t) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))
  obtain ⟨U,hU,hx,hgU⟩ := contDiff_tube 1 hg
  have hD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun y t ↦ g (y,t)) (hU.mem_nhds hx) hgU
  let D (t : ℝ) := fderiv ℝ (fun y ↦ g (y,t)) x
  have hDc : ContinuousOn D (uIcc a b) := by
    intro t ht
    have h := ((temporal X k).contDiff.contDiffAt.comp (t,x) (hf t ht)).fderiv
      (f := fun u y ↦ temporal X k (f (u,y))) (g := fun _ ↦ x)
      (m := 0) contDiffAt_const (by simp)
    exact h.continuousAt.continuousWithinAt
  have hDi := ContinuousOn.intervalIntegrable (E := X →L[ℝ] Covectors X k) (μ := volume) hDc
  let alt := alternatizeUncurryFinCLM ℝ X ℝ (n := k)
  change alt (fderiv ℝ (fun y ↦ ∫ t in a..b, g (y,t)) x) = _
  rw [hD.fderiv]
  change alt (∫ t in a..b, D t) = _
  refine (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) alt hDi).symm.trans ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_horizontal_of_closed ((hf t ht).differentiableAt (by simp)) (hc t ht))
    (ContinuousOn.intervalIntegrable (E := Covectors X (k+1)) (μ := volume) (alt.continuous.comp_continuousOn hDc))
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Set Filter Topology MeasureTheory ContinuousAlternatingMap
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
open scoped ContDiff
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (d : ℕ) := V → Covectors V d
def pull (f : X → Y) (a : Form Y k) : Form X k := fun x ↦
  (a (f x)).compContinuousLinearMap (fderiv ℝ f x)
theorem pull_comp {f : X → Y} {g : Y → Z} (a : Form Z k) {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull f (pull g a) x = pull (g ∘ f) a x := by
  unfold pull
  rw [fderiv_comp x hg hf]
  rfl
theorem smooth_pull {f : X → Y} {a : Form Y k} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x)) :
    ContDiffAt ℝ ∞ (pull f a) x := by
  have h : ContDiffAt ℝ ∞ (compContinuousLinearMapCLM :
       (X →L[ℝ] Y) → Covectors Y k →L[ℝ] Covectors X k) (fderiv ℝ f x) :=
    (analyticAt_compContinuousLinearMapCLM _).contDiffAt
  exact (h.comp x (hf.fderiv_right (by simp))).clm_apply (ha.comp x hf)
theorem extDeriv_pull {f : X → Y} {a : Form Y k} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x)) :
    extDeriv (pull f a) x = pull f (extDeriv a) x :=
  extDeriv_pullback (ha.differentiableAt (by simp)) hf (by simp)
theorem pull_eq_zero {f : X → Y} {a : Form Y k} {x : X} (h : a (f x) = 0) :
    pull f a x = 0 := by
  unfold pull
  rw [h]
  rfl
def primitive (H : ℝ × X → Y) (a : Form Y (k+1)) : Form X k :=
  homotopyIntegral (pull H a) 0 1
theorem smooth_primitive {H : ℝ × X → Y} {a : Form Y (k+1)} {x : X}
    (hH : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ H (t,x))
    (ha : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ a (H (t,x))) :
    ContDiffAt ℝ ∞ (primitive H a) x := by
  apply contDiffAt_homotopyIntegral
  rw [uIcc_of_le zero_le_one]
  exact fun t ht ↦ smooth_pull (hH t ht) (ha t ht)
theorem horizontal_pull {H : ℝ × X → Y} (a : Form Y k) {x : X} {t : ℝ}
    (hH : DifferentiableAt ℝ H (t,x)) :
    horizontal X k (pull H a (t,x)) = pull (fun y ↦ H (t,y)) a x := by
  calc
    _ = pull (Prod.mk t) (pull H a) x := by
      unfold pull
      rw [(hasFDerivAt_prodMk_right t x).fderiv]
      rfl
    _ = _ := pull_comp a (hasFDerivAt_prodMk_right t x).differentiableAt hH
theorem extDeriv_primitive {H : ℝ × X → Y} {a : Form Y (k+1)} {x : X}
    (hH : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ H (t,x))
    (ha : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ a (H (t,x)))
    (hc : ∀ t ∈ Icc 0 1, extDeriv a (H (t,x)) = 0) :
    extDeriv (primitive H a) x =
      pull (fun y ↦ H (1,y)) a x - pull (fun y ↦ H (0,y)) a x := by
  have hs : ∀ t ∈ uIcc 0 1, ContDiffAt ℝ ∞ (pull H a) (t,x) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ smooth_pull (hH t ht) (ha t ht)
  have hd : ∀ t ∈ uIcc 0 1, extDeriv (pull H a) (t,x) = 0 := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [extDeriv_pull (hH t ht) (ha t ht)]
    exact pull_eq_zero (hc t ht)
  exact (extDeriv_homotopyIntegral hs hd).trans (congrArg₂ (· - ·)
    (horizontal_pull a ((hH 1 (by simp)).differentiableAt (by simp)))
    (horizontal_pull a ((hH 0 (by simp)).differentiableAt (by simp))))
theorem primitive_zero {H : ℝ × X → Y} {a : Form Y (k+1)} {x : X}
    (hz : ∀ t ∈ Icc 0 1, a (H (t,x)) = 0) : primitive H a x = 0 := by
  unfold primitive homotopyIntegral
  trans ∫ _ : ℝ in 0..1, (0 : Covectors X k)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change temporal X k (pull H a (t,x)) = 0
    rw [pull_eq_zero (hz t ht), _root_.map_zero]
  · simp
def cylinder (f : X → Y) (w : ℝ × X) : ℝ × Y := (w.1,f w.2)
theorem smooth_cylinder {f : X → Y} {w : ℝ × X} (hf : ContDiffAt ℝ ∞ f w.2) :
    ContDiffAt ℝ ∞ (cylinder f) w := contDiffAt_fst.prodMk (hf.comp w contDiffAt_snd)
theorem temporal_pull_cylinder {f : X → Y} (a : Form (ℝ × Y) (k+1)) {x : X} (t : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    temporal X k (pull (cylinder f) a (t,x)) =
      (temporal Y k (a (t,f x))).compContinuousLinearMap (fderiv ℝ f x) := by
  let L := fderiv ℝ f x
  have hD : HasFDerivAt (cylinder f) ((ContinuousLinearMap.id ℝ ℝ).prodMap L) (t,x) :=
    (hasFDerivAt_id t).prodMap (p := (t,x)) hf.hasFDerivAt
  ext v
  change a (t,f x)
    (fun j ↦ fderiv ℝ (cylinder f) (t,x) (Fin.cons (α := fun _ ↦ ℝ × X) (1,0) (fun i ↦ (0,v i)) j)) =
    a (t,f x) (Fin.cons (α := fun _ ↦ ℝ × Y) (1,0) (fun i ↦ (0,L (v i))))
  rw [hD.fderiv]
  congr 1
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [ContinuousLinearMap.prodMap]
theorem pull_primitive {f : X → Y} {H : ℝ × Y → Z} {a : Form Z (k+1)} {x : X}
    (hf : ContDiffAt ℝ ∞ f x)
    (hH : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ H (t,f x))
    (ha : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ a (H (t,f x))) :
    pull f (primitive H a) x = primitive (H ∘ cylinder f) a x := by
  let L : Covectors Y k →L[ℝ] Covectors X k := compContinuousLinearMapCLM (fderiv ℝ f x)
  let g (t : ℝ) := temporal Y k (pull H a (t,f x))
  have hg : ContinuousOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    apply (temporal Y k).continuous.continuousAt.comp_continuousWithinAt
    exact ((smooth_pull (hH t ht) (ha t ht)).continuousAt.comp (f := fun r : ℝ ↦ (r,f x))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hi := ContinuousOn.intervalIntegrable (E := Covectors Y k) (μ := volume) hg
  change L (∫ t in 0..1, g t) = _
  refine (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) L hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  change L (g t) = temporal X k (pull (H ∘ cylinder f) a (t,x))
  rw [← pull_comp a ((smooth_cylinder (w := (t,x)) hf).differentiableAt (by simp))
    ((hH t ht).differentiableAt (by simp))]
  exact (temporal_pull_cylinder (pull H a) t (hf.differentiableAt (by simp))).symm
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
open Set Filter Topology ContinuousAlternatingMap
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open scoped ContDiff
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
def band (S : Set X) : Set (ℝ × X) := Icc 0 1 ×ˢ S
def Regular (a : Form X k) (S : Set X) := ∀ x ∈ S, ContDiffAt ℝ ∞ a x
def Closed (a : Form X k) (S : Set X) := ∀ x ∈ S, extDeriv a x = 0
def trace (b : ℝ) (a : Form (ℝ × X) k) : Form X k := pull (Prod.mk b) a
theorem smooth_trace {a : Form (ℝ × X) k} {b : ℝ} {x : X} (h : ContDiffAt ℝ ∞ a (b,x)) :
    ContDiffAt ℝ ∞ (trace b a) x := smooth_pull (contDiffAt_const.prodMk contDiffAt_id) h
theorem extDeriv_trace {a : Form (ℝ × X) k} {b : ℝ} {x : X} (h : ContDiffAt ℝ ∞ a (b,x)) :
    extDeriv (trace b a) x = trace b (extDeriv a) x :=
  extDeriv_pull (contDiffAt_const.prodMk contDiffAt_id) h
theorem smooth_d {a : Form X k} {x : X} (h : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (extDeriv a) x :=
  (alternatizeUncurryFinCLM ℝ X ℝ (n := k)).contDiff.contDiffAt.comp x (h.fderiv_right (by simp))
theorem extDeriv_sub {a b : Form X k} {x : X} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : extDeriv (a-b) x = extDeriv a x - extDeriv b x := by
  change (alternatizeUncurryFinCLM ℝ X ℝ) (fderiv ℝ (a-b) x) = _
  rw [fderiv_sub ha hb, _root_.map_sub]
  rfl
theorem extDeriv_congr {a b : Form X k} {x : X} {S : Set X}
    (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (he : EqOn a b S) :
    extDeriv a x = extDeriv b x := by
  unfold extDeriv
  rw [← (ha.differentiableAt (by simp)).fderivWithin hS,
    ← (hb.differentiableAt (by simp)).fderivWithin hS, fderivWithin_congr' he hx]
theorem extDeriv_zero_of_eqOn {a : Form X k} {x : X} {S : Set X}
    (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x) (ha : ContDiffAt ℝ ∞ a x)
    (he : EqOn a 0 S) : extDeriv a x = 0 := by
  rw [extDeriv_congr hx hS ha contDiffAt_const he]
  change (alternatizeUncurryFinCLM ℝ X ℝ) (fderiv ℝ (fun _ : X ↦ (0 : Covectors X k)) x) = 0
  rw [fderiv_fun_const]
  exact (alternatizeUncurryFinCLM ℝ X ℝ).map_zero
theorem primitive_comp {J : ℝ × X → Y} {f : Y → Z} (a : Form Z (k+1)) {x : X}
    (hJ : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ J (t,x))
    (hf : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ f (J (t,x))) :
    primitive (f ∘ J) a x = primitive J (pull f a) x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact congrArg (temporal X k) (pull_comp a (hJ t ht) (hf t ht)).symm
def scale (w : ℝ × ℝ × X) : ℝ × X := (w.1*w.2.1,w.2.2)
theorem smooth_scale : ContDiff ℝ ∞ (scale (X := X)) := by unfold scale; fun_prop
def integrate (a : Form (ℝ × X) (k+1)) : Form (ℝ × X) k := primitive scale a
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scale_mem {S : Set X} {z : ℝ × X} (hz : z ∈ band S) {u : ℝ} (hu : u ∈ Icc 0 1) :
    scale (u,z) ∈ band S :=
  ⟨⟨mul_nonneg hu.1 hz.1.1, (mul_le_mul_of_nonneg_right hu.2 hz.1.1).trans (by simpa only [one_mul] using hz.1.2)⟩, hz.2⟩
theorem regular_integrate {S : Set X} {a : Form (ℝ × X) (k+1)} (ha : Regular a (band S)) :
    Regular (integrate a) (band S) := fun _ hz ↦
  smooth_primitive (fun _ _ ↦ smooth_scale.contDiffAt) (fun _ ht ↦ ha _ (scale_mem hz ht))
theorem extDeriv_integrate {S : Set X} {a : Form (ℝ × X) (k+1)} (ha : Regular a (band S))
    (hc : Closed a (band S)) (h₀ : EqOn (trace 0 a) 0 S) :
    EqOn (extDeriv (integrate a)) a (band S) := by
  intro z hz
  have h := extDeriv_primitive (H := scale) (x := z) (fun _ _ ↦ smooth_scale.contDiffAt)
    (fun _ ht ↦ ha _ (scale_mem hz ht)) (fun _ ht ↦ hc _ (scale_mem hz ht))
  have e₁ : (fun y : ℝ × X ↦ scale (1,y)) = id := by funext y; simp [scale]
  have e₀ : (fun y : ℝ × X ↦ scale (0,y)) = Prod.mk (0:ℝ) ∘ Prod.snd := by funext y; simp [scale]
  rw [e₁, e₀, ← pull_comp a differentiableAt_snd
    ((contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (Prod.mk (0:ℝ)) z.2).differentiableAt (by simp))] at h
  change _ = pull id a z - pull Prod.snd (trace 0 a) z at h
  rw [pull_eq_zero (f := Prod.snd) (x := z) (h₀ hz.2), sub_zero] at h
  refine h.trans ?_
  unfold pull
  rw [fderiv_id]
  rfl
theorem bottom_integrate {S : Set X} {a : Form (ℝ × X) (k+1)} (ha : Regular a (band S))
    (h₀ : EqOn (trace 0 a) 0 S) : EqOn (trace 0 (integrate a)) 0 S := by
  intro x hx
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : scale (t,0,x) ∈ band S :=
    scale_mem (z := (0,x)) ⟨by simp,hx⟩ ht
  have h := pull_primitive (f := Prod.mk (0:ℝ)) (H := scale) (a := a) (x := x)
    (contDiffAt_const.prodMk contDiffAt_id) (fun _ _ ↦ smooth_scale.contDiffAt)
    (fun t ht ↦ ha _ (hmem t ht))
  have e : scale ∘ cylinder (Prod.mk (0:ℝ) : X → ℝ × X) = Prod.mk (0:ℝ) ∘ Prod.snd := by
    funext w; simp [scale,cylinder]
  rw [e, primitive_comp a (fun _ _ ↦ differentiableAt_snd)
    (fun _ _ ↦ (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (Prod.mk (0:ℝ)) x).differentiableAt (by simp))] at h
  exact h.trans (primitive_zero (fun _ _ ↦ h₀ hx))
theorem integrate_on_face {S : Set X} {T : Set Y} {f : X → Y} (hf : ContDiff ℝ ∞ f)
    (hfT : MapsTo f S T) {a : Form (ℝ × Y) (k+1)} (ha : Regular a (band T))
    (he : EqOn (pull (cylinder f) a) 0 (band S)) :
    EqOn (pull (cylinder f) (integrate a)) 0 (band S) := by
  intro z hz
  have hmem : cylinder f z ∈ band T := ⟨hz.1,hfT hz.2⟩
  have h := pull_primitive (f := cylinder f) (H := scale) (a := a) (x := z)
    (smooth_cylinder hf.contDiffAt) (fun _ _ ↦ smooth_scale.contDiffAt)
    (fun t ht ↦ ha _ (scale_mem hmem ht))
  change _ = primitive (cylinder f ∘ scale) a z at h
  rw [primitive_comp a (fun _ _ ↦ smooth_scale.differentiable (by simp) _)
    (fun _ _ ↦ (smooth_cylinder hf.contDiffAt).differentiableAt (by simp))] at h
  exact h.trans (primitive_zero (fun t ht ↦ he (scale_mem hz ht)))
theorem integrate_zero {a : Form (ℝ × X) (k+1)} {z : ℝ × X}
    (hz : z.1 ∈ Icc 0 1) (he : ∀ t ∈ Icc 0 1, a (t,z.2) = 0) : integrate a z = 0 :=
  primitive_zero (fun _ ht ↦ he _ (scale_mem (S := univ) (z := z) ⟨hz,trivial⟩ ht).1)
def weighted (b : Form X k) (z : ℝ × X) : Covectors (ℝ × X) k :=
  z.1 • pull Prod.snd b z
theorem smooth_weighted {b : Form X k} {z : ℝ × X} (hb : ContDiffAt ℝ ∞ b z.2) :
    ContDiffAt ℝ ∞ (weighted b) z := contDiffAt_fst.smul (smooth_pull contDiffAt_snd hb)
theorem trace_weighted (b : Form X k) (t : ℝ) : trace t (weighted b) = t • b := by
  funext x
  change (compContinuousLinearMapCLM (fderiv ℝ (Prod.mk t) x))
    (t • (b x).compContinuousLinearMap (fderiv ℝ Prod.snd (t,x))) = _
  rw [_root_.map_smul, (hasFDerivAt_prodMk_right t x).fderiv, fderiv_snd]
  rfl
theorem pull_weighted {b : Form Y k} {f : X → Y} (hf : ContDiff ℝ ∞ f) :
    pull (cylinder f) (weighted b) = weighted (pull f b) := by
  funext z
  change (compContinuousLinearMapCLM (fderiv ℝ (cylinder f) z))
    (z.1 • pull Prod.snd b (cylinder f z)) = z.1 • pull Prod.snd (pull f b) z
  rw [_root_.map_smul]
  apply congrArg (fun v : Covectors (ℝ × X) k ↦ z.1 • v)
  change pull (cylinder f) (pull Prod.snd b) z = pull Prod.snd (pull f b) z
  rw [pull_comp b ((smooth_cylinder (w := z) hf.contDiffAt).differentiableAt (by simp)) differentiableAt_snd,
    pull_comp b differentiableAt_snd (hf.differentiable (by simp) z.2)]
  rfl
theorem pull_sub (f : X → Y) (a b : Form Y k) : pull f (a-b) = pull f a - pull f b := by
  funext x
  exact (compContinuousLinearMapCLM (fderiv ℝ f x)).map_sub (a (f x)) (b (f x))
theorem uniqueDiff_band {S : Set X} (hS : UniqueDiffOn ℝ S) : UniqueDiffOn ℝ (band S) :=
  uniqueDiffOn_Icc_zero_one.prod hS
def relative (a : Form (ℝ × X) (k+2)) (b : Form X k) : Form (ℝ × X) (k+1) :=
  integrate a - extDeriv (weighted b)
theorem regular_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (ha : Regular a (band S)) (hb : Regular b S) : Regular (relative a b) (band S) :=
  fun z hz ↦ (regular_integrate ha z hz).sub (smooth_d (smooth_weighted (hb _ hz.2)))
theorem extDeriv_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (ha : Regular a (band S)) (hb : Regular b S) (hc : Closed a (band S))
    (h₀ : EqOn (trace 0 a) 0 S) :
    EqOn (extDeriv (relative a b)) a (band S) := by
  intro z hz
  have hwb := smooth_weighted (z := z) (hb _ hz.2)
  unfold relative
  rw [extDeriv_sub ((regular_integrate ha _ hz).differentiableAt (by simp))
    ((smooth_d hwb).differentiableAt (by simp)), extDeriv_extDeriv_apply hwb (by simp), sub_zero]
  exact extDeriv_integrate ha hc h₀ hz
theorem trace_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {t : ℝ} {x : X}
    (hb : ContDiffAt ℝ ∞ b x) :
    trace t (relative a b) x = trace t (integrate a) x - t • extDeriv b x := by
  change pull (Prod.mk t) (integrate a - extDeriv (weighted b)) x = _
  rw [pull_sub]
  change trace t (integrate a) x - trace t (extDeriv (weighted b)) x = _
  rw [← extDeriv_trace (smooth_weighted (z := (t,x)) hb), trace_weighted, extDeriv_smul]
theorem bottom_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (ha : Regular a (band S)) (hb : Regular b S) (h₀ : EqOn (trace 0 a) 0 S) :
    EqOn (trace 0 (relative a b)) 0 S := by
  intro x hx
  rw [trace_relative (hb _ hx), zero_smul, sub_zero]
  exact bottom_integrate ha h₀ hx
theorem top_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (hb : Regular b S) (h₁ : EqOn (extDeriv b) (trace 1 (integrate a)) S) :
    EqOn (trace 1 (relative a b)) 0 S := by
  intro x hx
  rw [trace_relative (hb _ hx), one_smul, h₁ hx, sub_self]
  rfl
theorem trace_face {a : Form (ℝ × Y) k} {f : X → Y} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    pull f (trace t a) = trace t (pull (cylinder f) a) := by
  funext x
  change pull f (pull (Prod.mk t) a) x = pull (Prod.mk t) (pull (cylinder f) a) x
  rw [pull_comp a (hf.differentiable (by simp) x) (hasFDerivAt_prodMk_right t (f x)).differentiableAt,
    pull_comp a (hasFDerivAt_prodMk_right t x).differentiableAt
      ((smooth_cylinder (w := (t,x)) hf.contDiffAt).differentiableAt (by simp))]
  rfl
theorem relative_on_face {a : Form (ℝ × Y) (k+2)} {b : Form Y k} {S : Set X} {T : Set Y}
    (hS : UniqueDiffOn ℝ S) {f : X → Y} (hf : ContDiff ℝ ∞ f) (hfT : MapsTo f S T)
    (ha : Regular a (band T)) (hb : Regular b T)
    (hea : EqOn (pull (cylinder f) a) 0 (band S)) (heb : EqOn (pull f b) 0 S) :
    EqOn (pull (cylinder f) (relative a b)) 0 (band S) := by
  intro z hz
  change pull (cylinder f) (integrate a - extDeriv (weighted b)) z = 0
  rw [pull_sub]
  change pull (cylinder f) (integrate a) z - pull (cylinder f) (extDeriv (weighted b)) z = 0
  rw [integrate_on_face hf hfT ha hea hz,
    ← extDeriv_pull (smooth_cylinder hf.contDiffAt) (smooth_weighted (z := cylinder f z) (hb _ (hfT hz.2))),
    pull_weighted hf]
  have hzero : EqOn (weighted (pull f b)) 0 (band S) := by
    intro w hw
    change w.1 • pull Prod.snd (pull f b) w = 0
    rw [pull_eq_zero (heb hw.2), smul_zero]
  have hwb : ContDiffAt ℝ ∞ (weighted (pull f b)) z :=
    smooth_weighted (smooth_pull hf.contDiffAt (hb _ (hfT hz.2)))
  rw [extDeriv_zero_of_eqOn hz (uniqueDiff_band hS z hz) hwb hzero, sub_zero]
  rfl
theorem relative_zero {a : Form (ℝ × X) (k+2)} {b : Form X k} {U : Set X}
    (hU : UniqueDiffOn ℝ U) (hb : Regular b U) (hb₀ : EqOn b 0 U)
    (ha₀ : EqOn a 0 (band U)) : EqOn (relative a b) 0 (band U) := by
  intro z hz
  have hw₀ : EqOn (weighted b) 0 (band U) := by
    intro w hw
    change w.1 • pull Prod.snd b w = 0
    rw [pull_eq_zero (hb₀ hw.2), smul_zero]
  change integrate a z - extDeriv (weighted b) z = 0
  rw [integrate_zero hz.1 (fun t ht ↦ ha₀ ⟨ht,hz.2⟩),
    extDeriv_zero_of_eqOn hz (uniqueDiff_band hU z hz) (smooth_weighted (hb _ hz.2)) hw₀, sub_zero]
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive
open Set Filter Topology NormedSpace ContinuousAlternatingMap
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
open scoped ContDiff
noncomputable section
variable {M X : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
def outside (M : Type*) [NormedAddCommGroup M] (R : ℝ) : Set M := {m | R < ‖m‖}
omit [NormedSpace ℝ M] in
theorem open_outside (R : ℝ) : IsOpen (outside M R) := isOpen_lt continuous_const continuous_norm
theorem preconnected_outside (hM : 1 < Module.rank ℝ M) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected (outside M R) := by
  let f (w : ℝ × M) := w.1 • w.2
  have he : f '' (Ioi R ×ˢ Metric.sphere (0 : M) 1) = outside M R := by
    ext m
    constructor
    · rintro ⟨⟨r,u⟩,⟨hr,hu⟩,rfl⟩
      have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
      change R < ‖r • u‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hR.trans hr.le), hu', mul_one]
      exact hr
    · intro hm
      change R < ‖m‖ at hm
      have hn : m ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hR hm)
      refine ⟨(‖m‖,normalize m), ⟨hm, ?_⟩, norm_smul_normalize m⟩
      simpa [Metric.mem_sphere] using norm_normalize_eq_one_iff.mpr hn
  rw [← he]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere hM (0:M) 1)).image f
    (continuous_fst.smul continuous_snd).continuousOn
def fromAnchor (m₀ : M) (w : ℝ × M × X) : M × X :=
  (m₀ + w.1 • (w.2.1 - m₀),w.2.2)
theorem smooth_fromAnchor (m₀ : M) : ContDiff ℝ ∞ (fromAnchor (X := X) m₀) := by
  unfold fromAnchor; fun_prop
def scalar (m₀ : M) (a : Form (M × X) 1) : Form (M × X) 0 := primitive (fromAnchor m₀) a
theorem regular_scalar (m₀ : M) {S : Set X} {a : Form (M × X) 1}
    (ha : Regular a (univ ×ˢ S)) : Regular (scalar m₀ a) (univ ×ˢ S) := by
  intro z hz
  apply smooth_primitive (fun _ _ ↦ (smooth_fromAnchor m₀).contDiffAt)
  exact fun _ _ ↦ ha _ ⟨trivial,hz.2⟩
theorem extDeriv_scalar (m₀ : M) {S : Set X} {a : Form (M × X) 1}
    (ha : Regular a (univ ×ˢ S)) (hc : Closed a (univ ×ˢ S))
    (h₀ : ∀ x ∈ S, a (m₀,x) = 0) : EqOn (extDeriv (scalar m₀ a)) a (univ ×ˢ S) := by
  intro z hz
  have h := extDeriv_primitive (H := fromAnchor m₀) (a := a) (x := z)
    (fun _ _ ↦ (smooth_fromAnchor m₀).contDiffAt) (fun _ _ ↦ ha _ ⟨trivial,hz.2⟩)
    (fun _ _ ↦ hc _ ⟨trivial,hz.2⟩)
  have e₁ : (fun y : M × X ↦ fromAnchor m₀ (1,y)) = id := by
    funext y
    simp [fromAnchor, add_comm m₀]
  have e₀ : (fun y : M × X ↦ fromAnchor m₀ (0,y)) = (fun y ↦ (m₀,y.2)) := by
    funext y; simp [fromAnchor]
  rw [e₁,e₀,pull_eq_zero (f := fun y : M × X ↦ (m₀,y.2)) (x := z) (h₀ _ hz.2),sub_zero] at h
  refine h.trans ?_
  unfold pull
  rw [fderiv_id]
  rfl
theorem fderiv_zero_of_extDeriv_zero {b : Form X 0} {x : X} (h : extDeriv b x = 0) :
    fderiv ℝ b x = 0 := by
  ext v w
  have hv := congrArg (fun A : Covectors X 1 ↦ A (fun _ ↦ v)) h
  change alternatizeUncurryFin (fderiv ℝ b x) (fun _ ↦ v) = 0 at hv
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_one] at hv
  simp only [_root_.zero_apply]
  change ((fderiv ℝ b x) v) w = 0
  simpa only [Fin.val_zero, pow_zero, one_zsmul, Subsingleton.elim (Fin.removeNth 0 (fun _ : Fin 1 ↦ v)) w] using hv
theorem scalar_support (hM : 1 < Module.rank ℝ M) {R : ℝ} (hR : 0 ≤ R)
    {m₀ : M} (hm₀ : m₀ ∈ outside M R) {S : Set X} {a : Form (M × X) 1}
    (ha : Regular a (univ ×ˢ S)) (hc : Closed a (univ ×ˢ S)) (hsupp : EqOn a 0 (outside M R ×ˢ S)) :
    EqOn (scalar m₀ a) 0 (outside M R ×ˢ S) := by
  intro z hz
  let g (m : M) := scalar m₀ a (m,z.2)
  have hs (m : M) : ContDiffAt ℝ ∞ (scalar m₀ a) (m,z.2) := regular_scalar m₀ ha _ ⟨trivial,hz.2⟩
  have hg (m : M) : ContDiffAt ℝ ∞ g m :=
    (hs m).comp m (f := fun m ↦ (m,z.2)) (contDiffAt_id.prodMk contDiffAt_const)
  have hd : EqOn (fderiv ℝ g) 0 (outside M R) := by
    intro m hm
    have h1 := extDeriv_scalar m₀ ha hc (fun x hx ↦ hsupp ⟨hm₀,hx⟩) (x := (m,z.2)) ⟨trivial,hz.2⟩
    have h0 := fderiv_zero_of_extDeriv_zero (h1.trans (hsupp ⟨hm,hz.2⟩))
    change fderiv ℝ (scalar m₀ a ∘ fun m ↦ (m,z.2)) m = 0
    rw [fderiv_comp (f := fun v : M ↦ (v,z.2)) (g := scalar m₀ a) m ((hs m).differentiableAt (by simp))
      ((contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ ∞ (fun v : M ↦ (v,z.2)) m).differentiableAt (by simp)),h0]
    rfl
  have he := (open_outside (M := M) R).is_const_of_fderiv_eq_zero (preconnected_outside hM hR)
    (fun m _ ↦ ((hg m).differentiableAt (by simp)).differentiableWithinAt) hd hz.1 hm₀
  refine he.trans ?_
  apply primitive_zero
  intro t _
  simpa [fromAnchor] using (hsupp (x := (m₀,z.2)) ⟨hm₀,hz.2⟩)
structure ZeroFaces (a : Form (ℝ × ℝ × X) k) (S : Set X) : Prop where
  first : ∀ c : ℝ, c = 0 ∨ c = 1 → EqOn (trace c a) 0 (band S)
  second : ∀ c : ℝ, c = 0 ∨ c = 1 → EqOn (pull (cylinder (Prod.mk c)) a) 0 (band S)
def endIntegral (a : Form (ℝ × X) (k+1)) : Form X k := trace 1 (integrate a)
theorem regular_endIntegral {a : Form (ℝ × X) (k+1)} {S : Set X} (ha : Regular a (band S)) :
    Regular (endIntegral a) S :=
  fun x hx ↦ smooth_trace (regular_integrate ha (1,x) ⟨by simp,hx⟩)
theorem closed_endIntegral {a : Form (ℝ × X) (k+1)} {S : Set X} (ha : Regular a (band S))
    (hc : Closed a (band S)) (h₀ : EqOn (trace 0 a) 0 S) (h₁ : EqOn (trace 1 a) 0 S) :
    Closed (endIntegral a) S := by
  intro x hx
  have hz : ((1:ℝ),x) ∈ band S := ⟨by simp,hx⟩
  change extDeriv (trace 1 (integrate a)) x = 0
  rw [extDeriv_trace (regular_integrate ha _ hz)]
  exact (congrArg (fun v : Covectors (ℝ × X) (k+1) ↦ v.compContinuousLinearMap
    (fderiv ℝ (Prod.mk (1:ℝ)) x)) (extDeriv_integrate ha hc h₀ hz)).trans (h₁ hx)
theorem endIntegral_zero {a : Form (ℝ × X) (k+1)} {U : Set X} (ha : EqOn a 0 (band U)) :
    EqOn (endIntegral a) 0 U := by
  intro x hx
  exact pull_eq_zero (integrate_zero (z := (1,x)) (by simp) (fun t ht ↦ ha ⟨ht,hx⟩))
theorem endIntegral_face {a : Form (ℝ × ℝ × X) (k+1)} {S : Set X}
    (ha : Regular a (band (band S))) (hf : ZeroFaces a S) (c : ℝ) (hc : c = 0 ∨ c = 1) :
    EqOn (trace c (endIntegral a)) 0 S := by
  intro x hx
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
  have h := integrate_on_face (f := Prod.mk c) (contDiff_const.prodMk contDiff_id)
    (S := S) (T := band S) (fun _ hy ↦ ⟨hcI,hy⟩) ha (hf.second c hc) (x := (1,x)) ⟨by simp,hx⟩
  change pull (Prod.mk c) (trace 1 (integrate a)) x = 0
  rw [trace_face (f := Prod.mk c) (a := integrate a) (contDiff_const.prodMk contDiff_id)]
  exact pull_eq_zero h
theorem exists_relative_primitive (hM : 1 < Module.rank ℝ M)
    {S : Set X} (hS : UniqueDiffOn ℝ S) {R : ℝ} (hR : 0 ≤ R) {m₀ : M} (hm₀ : m₀ ∈ outside M R)
    {a : Form (ℝ × ℝ × M × X) 3} (ha : Regular a (band (band (univ ×ˢ S))))
    (hc : Closed a (band (band (univ ×ˢ S)))) (hf : ZeroFaces a (univ ×ˢ S))
    (hsupp : EqOn a 0 (band (band (outside M R ×ˢ S)))) :
    ∃ B : Form (ℝ × ℝ × M × X) 2,
      Regular B (band (band (univ ×ˢ S))) ∧ EqOn (extDeriv B) a (band (band (univ ×ˢ S))) ∧
      ZeroFaces B (univ ×ˢ S) ∧ EqOn B 0 (band (band (outside M R ×ˢ S))) := by
  let A := univ (α := M) ×ˢ S
  let U := outside M R ×ˢ S
  have hU : UniqueDiffOn ℝ U := (open_outside R).uniqueDiffOn.prod hS
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_univ.prod hS
  have hUA : U ⊆ A := prod_mono_left (subset_univ _)
  let b := endIntegral a
  have hb : Regular b (band A) := regular_endIntegral ha
  have hbc : Closed b (band A) := closed_endIntegral ha hc (hf.first 0 (Or.inl rfl)) (hf.first 1 (Or.inr rfl))
  have hbf (t : ℝ) (ht : t = 0 ∨ t = 1) : EqOn (trace t b) 0 A := endIntegral_face ha hf t ht
  have hbU : EqOn b 0 (band U) := endIntegral_zero hsupp
  let c := endIntegral b
  have hc' : Regular c A := regular_endIntegral hb
  have hcc : Closed c A := closed_endIntegral hb hbc (hbf 0 (Or.inl rfl)) (hbf 1 (Or.inr rfl))
  have hcU : EqOn c 0 U := endIntegral_zero hbU
  let F := scalar m₀ c
  have hF : Regular F A := regular_scalar m₀ hc'
  have hdF : EqOn (extDeriv F) c A := extDeriv_scalar m₀ hc' hcc (fun x hx ↦ hcU ⟨hm₀,hx⟩)
  have hFU : EqOn F 0 U := scalar_support hM hR hm₀ hc' hcc hcU
  let Q := relative b F
  have hQ : Regular Q (band A) := regular_relative hb hF
  have hdQ : EqOn (extDeriv Q) b (band A) := extDeriv_relative hb hF hbc (hbf 0 (Or.inl rfl))
  have hQf (t : ℝ) (ht : t = 0 ∨ t = 1) : EqOn (trace t Q) 0 A := by
    rcases ht with rfl | rfl
    · exact bottom_relative hb hF (hbf 0 (Or.inl rfl))
    · exact top_relative hF hdF
  have hQU : EqOn Q 0 (band U) := relative_zero hU (fun x hx ↦ hF x (hUA hx)) hFU hbU
  refine ⟨relative a Q, regular_relative ha hQ, extDeriv_relative ha hQ hc (hf.first 0 (Or.inl rfl)), ⟨?_, ?_⟩, ?_⟩
  · rintro _ (rfl | rfl)
    · exact bottom_relative ha hQ (hf.first 0 (Or.inl rfl))
    · exact top_relative hQ hdQ
  · intro t ht
    have htI : t ∈ Icc (0:ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact relative_on_face (a := a) (b := Q) (S := A) (T := band A) (f := Prod.mk t) hA (contDiff_const.prodMk contDiff_id) (fun _ hx ↦ ⟨htI,hx⟩)
      ha hQ (hf.second t ht) (hQf t ht)
  · exact relative_zero (uniqueDiff_band hU) (fun x hx ↦ hQ x ⟨hx.1,hUA hx.2⟩) hQU hsupp
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.RelativePage
open Set
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive CompactPrimitive
open scoped ContDiff
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Set X} {k : ℕ}
abbrev square (U : Set X) := band (band U)
abbrev ambient (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := square (univ : Set X)
structure Primitive (a : Form (ℝ × ℝ × X) (k+1)) (U : Set X) where
  form : Form (ℝ × ℝ × X) k
  regular : Regular form (ambient X)
  deriv : EqOn (extDeriv form) a (ambient X)
  faces : ZeroFaces form univ
  away : EqOn form 0 (square U)
private theorem end_zero {b : Form (ℝ × X) 1} (hb : Regular b (band univ))
    (hc : Closed b (band univ))
    (hf : ∀ c : ℝ, c = 0 ∨ c = 1 → EqOn (trace c b) 0 univ)
    (hU : U.Nonempty) (hg : EqOn b 0 (band U)) : EqOn (endIntegral b) 0 univ := by
  have hs := regular_endIntegral hb
  have hd := closed_endIntegral hb hc (hf 0 (.inl rfl)) (hf 1 (.inr rfl))
  obtain ⟨x₀,h₀⟩ := hU
  have he (x : X) : endIntegral b x = endIntegral b x₀ :=
    isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ
      (fun y hy ↦ ((hs y hy).differentiableAt (by simp)).differentiableWithinAt)
      (fun y hy ↦ fderiv_zero_of_extDeriv_zero (hd y hy)) trivial trivial
  exact fun x _ ↦ (he x).trans (endIntegral_zero hg h₀)
theorem one {a : Form (ℝ × ℝ × X) 1} (ha : Regular a (ambient X))
    (hc : Closed a (ambient X)) (hf : ZeroFaces a univ) (hg : EqOn a 0 (square U)) :
    Nonempty (Primitive a U) := by
  let A := integrate a
  have htop := closed_endIntegral ha hc (hf.first 0 (.inl rfl)) (hf.first 1 (.inr rfl))
  have hs := regular_endIntegral ha
  have hf₀ := endIntegral_face ha hf 0 (.inl rfl)
  have he (z : ℝ × X) (hz : z ∈ band univ) : endIntegral a z = endIntegral a (0,z.2) := by
    apply (convex_Icc (0 : ℝ) 1 |>.prod (convex_univ : Convex ℝ (univ : Set X))).is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ ((hs _ hy).differentiableAt (by simp)).differentiableWithinAt) _ hz ⟨by simp,trivial⟩
    intro y hy
    change fderivWithin ℝ (endIntegral a) (band univ) y = 0
    rw [((hs _ hy).differentiableAt (by simp)).fderivWithin (uniqueDiff_band uniqueDiffOn_univ y hy)]
    exact fderiv_zero_of_extDeriv_zero (htop _ hy)
  refine ⟨⟨A,regular_integrate ha,extDeriv_integrate ha hc (hf.first 0 (.inl rfl)),⟨?_,?_⟩,?_⟩⟩
  · rintro _ (rfl | rfl)
    · exact bottom_integrate ha (hf.first 0 (.inl rfl))
    · intro z hz
      change endIntegral a z = 0
      rw [he z hz]
      ext v
      have h := congrArg (fun f : X [⋀^Fin 0]→L[ℝ] ℝ ↦ f (fun i ↦ Fin.elim0 i)) (hf₀ (x := z.2) trivial)
      change endIntegral a (0,z.2) _ = 0 at h
      exact (congrArg (endIntegral a (0,z.2)) (Subsingleton.elim _ _)).trans h
  · intro c h
    have hI : c ∈ Icc (0:ℝ) 1 := by rcases h with rfl | rfl <;> simp
    exact integrate_on_face (f := Prod.mk c) (S := univ) (T := band univ) (contDiff_const.prodMk contDiff_id) (fun _ hx ↦ ⟨hI,hx⟩) ha (hf.second c h)
  · exact fun z hz ↦ integrate_zero hz.1 fun _ ht ↦ hg ⟨ht,hz.2⟩
theorem two {a : Form (ℝ × ℝ × X) 2} (ha : Regular a (ambient X))
    (hc : Closed a (ambient X)) (hf : ZeroFaces a univ) (hg : EqOn a 0 (square U))
    (hU : IsOpen U) (hne : U.Nonempty) : Nonempty (Primitive a U) := by
  let b := endIntegral a
  have hb : Regular b (band univ) := regular_endIntegral ha
  have hbc : Closed b (band univ) := closed_endIntegral ha hc (hf.first 0 (.inl rfl)) (hf.first 1 (.inr rfl))
  have hbf (c : ℝ) (h : c = 0 ∨ c = 1) : EqOn (trace c b) 0 univ := endIntegral_face ha hf c h
  have hbu : EqOn b 0 (band U) := endIntegral_zero hg
  let Q := integrate b
  have hQ : Regular Q (band univ) := regular_integrate hb
  have hd : EqOn (extDeriv Q) b (band univ) := extDeriv_integrate hb hbc (hbf 0 (.inl rfl))
  have hQf (c : ℝ) (h : c = 0 ∨ c = 1) : EqOn (trace c Q) 0 univ := by
    rcases h with rfl | rfl
    · exact bottom_integrate hb (hbf 0 (.inl rfl))
    · exact end_zero hb hbc hbf hne hbu
  refine ⟨⟨relative a Q,regular_relative ha hQ, extDeriv_relative ha hQ hc (hf.first 0 (.inl rfl)),
    ⟨?_,?_⟩,?_⟩⟩
  · rintro _ (rfl | rfl)
    · exact bottom_relative ha hQ (hf.first 0 (.inl rfl))
    · exact top_relative hQ hd
  · intro c h
    have hI : c ∈ Icc (0:ℝ) 1 := by rcases h with rfl | rfl <;> simp
    exact relative_on_face (f := Prod.mk c) (S := univ) (T := band univ) uniqueDiffOn_univ (contDiff_const.prodMk contDiff_id)
      (fun _ hx ↦ ⟨hI,hx⟩) ha hQ (hf.second c h) (hQf c h)
  · exact relative_zero (uniqueDiff_band hU.uniqueDiffOn) (fun z hz ↦ hQ z ⟨hz.1,trivial⟩)
      (fun z hz ↦ integrate_zero hz.1 fun _ ht ↦ hbu ⟨ht,hz.2⟩) hg
end
end Submission.Obl.Surgery__movingMeridianMoment.RelativePage
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.AngularForms
open Set Filter Topology NormedSpace MeasureTheory
open scoped ContDiff
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism
open Submission.Lib.SurgeryVertex (Plane Space)
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def vol (n : ℕ) : E n [⋀^Fin n]→L[ℝ] ℝ :=
  (TypeIICap.coordinateVolume n).compContinuousLinearMap (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
def unit (k : ℕ) : E (k+1) → E (k+1) := normalize
def coeff (k : ℕ) : ℝ := ((if k = 1 then 2 else 4) * Real.pi)⁻¹
def surfaceForm (k : ℕ) : Form (E (k+1)) k := fun x ↦ coeff k • (vol _).curryLeft x
def angular (k : ℕ) : Form (E (k+1)) k := pull (unit k) (surfaceForm k)
theorem smooth_unit {k : ℕ} {x : E (k+1)} (h : x ≠ 0) : ContDiffAt ℝ ∞ (unit k) x :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id
theorem smooth_surface (k : ℕ) : ContDiff ℝ ∞ (surfaceForm k) := by
  unfold surfaceForm
  exact (vol (k+1)).curryLeft.contDiff.const_smul (coeff k)
theorem regular {k : ℕ} {x : E (k+1)} (h : x ≠ 0) : ContDiffAt ℝ ∞ (angular k) x :=
  smooth_pull (smooth_unit h) (smooth_surface k).contDiffAt
theorem closed {k : ℕ} {x : E (k+1)} (h : x ≠ 0) : extDeriv (angular k) x = 0 := by
  rw [angular,extDeriv_pull (smooth_unit h) (smooth_surface k).contDiffAt]
  let L := fderiv ℝ (unit k) x
  have hr : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hd := ((by simpa using (smooth_unit h).differentiableAt (by simp) :
    DifferentiableAt ℝ (unit k) ((1:ℝ) • x))).hasFDerivAt.comp_hasDerivAt 1 hr
  have he : unit k ∘ (fun t : ℝ ↦ t • x) =ᶠ[𝓝 1] fun _ ↦ unit k x :=
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).mono fun _ ht ↦ normalize_smul_of_pos ht x
  have hker : L x = 0 := by simpa [L] using hd.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))
  have hdet : LinearMap.det L.toLinearMap = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hk
    exact h (LinearMap.ker_eq_bot.mp hk (hker.trans L.map_zero.symm))
  let a := extDeriv (surfaceForm k) (unit k x)
  let b := (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis
  ext v
  change a.toAlternatingMap (L.toLinearMap ∘ v) = 0
  rw [a.toAlternatingMap.eq_smul_basis_det b]
  change a b * b.det (L.toLinearMap ∘ v) = 0
  rw [b.det_comp,hdet,zero_mul,mul_zero]
abbrev Z := ℂ × ℝ
def circleVec : ℂ →L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM,Complex.imCLM])
def sphereVec : Z →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),
      Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),ContinuousLinearMap.snd ℝ ℂ ℝ])
theorem circleVec_norm (z : ℂ) : ‖circleVec z‖ = ‖z‖ := by
  have h := EuclideanSpace.real_norm_sq_eq (circleVec z)
  rw [Fin.sum_univ_two] at h
  change ‖circleVec z‖^2 = z.re^2+z.im^2 at h
  nlinarith [Complex.sq_norm z, Complex.normSq_apply z,norm_nonneg z,norm_nonneg (circleVec z)]
theorem sphereVec_norm (p : Z) : ‖sphereVec p‖ = ‖WithLp.toLp 2 p‖ := by
  have h := EuclideanSpace.real_norm_sq_eq (sphereVec p)
  rw [Fin.sum_univ_three] at h
  have h' := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
  change ‖WithLp.toLp 2 p‖^2 = ‖p.1‖^2+‖p.2‖^2 at h'
  change ‖sphereVec p‖^2 = p.1.re^2+p.1.im^2+p.2^2 at h
  rw [Real.norm_eq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply] at h'
  nlinarith [norm_nonneg (sphereVec p), norm_nonneg (WithLp.toLp 2 p)]
theorem circleVec_ne {z : ℂ} (h : z ≠ 0) : circleVec z ≠ 0 :=
  norm_pos_iff.mp ((circleVec_norm z).symm ▸ norm_pos_iff.mpr h)
theorem sphereVec_ne {p : Z} (h : p ≠ 0) : sphereVec p ≠ 0 := by
  apply norm_pos_iff.mp
  rw [sphereVec_norm,norm_pos_iff]
  simpa using h
theorem circleVec_unit (z : ℂ) :
    circleVec (z / (‖z‖ : ℂ)) = unit 1 (circleVec z) := by
  change _ = ‖circleVec z‖⁻¹ • circleVec z
  rw [circleVec_norm, ← circleVec.map_smul]
  congr 1
  simp [div_eq_inv_mul,Complex.real_smul, mul_comm]
theorem sphereVec_unit (p : Z) : sphereVec (TypeIIMeridians.unitVector p) = unit 2 (sphereVec p) := by
  change sphereVec (‖WithLp.toLp 2 p‖⁻¹ • p) = ‖sphereVec p‖⁻¹ • sphereVec p
  rw [sphereVec_norm,map_smul]
theorem circle_measure (p : Plane) (v : Fin 1 → Plane) :
    surfaceForm 1 p v = Submission.Lib.SurgeryVertex.circleRow p (v 0) := by
  change (2*Real.pi)⁻¹ * (Matrix.of (fun i j : Fin 2 ↦
    (Fin.cons (α := fun _ ↦ Plane) p v i) j)).det = _
  simp [Matrix.det_fin_two,Submission.Lib.SurgeryVertex.circleRow]
theorem sphere_measure (p : Space) (v : Fin 2 → Space) :
    surfaceForm 2 p v = (4*Real.pi)⁻¹ * (p 0*((v 0) 1*(v 1) 2-(v 0) 2*(v 1) 1) +
      p 1*((v 0) 2*(v 1) 0-(v 0) 0*(v 1) 2) + p 2*((v 0) 0*(v 1) 1-(v 0) 1*(v 1) 0)) := by
  change _ * (Matrix.of (fun i j : Fin 3 ↦ (Fin.cons (α := fun _ ↦ Space) p v i) j)).det = _
  simp [Matrix.det_fin_three,coeff,show Fin.cons (α := fun _ ↦ Space) p v 2 = v 1 from rfl]
  ring
theorem sphere_rows (p : Space) (v : Fin 2 → Space) : surfaceForm 2 p v =
    Submission.Lib.SurgeryVertex.sphereRows p 0 (v 0) * Submission.Lib.SurgeryVertex.sphereRows p 1 (v 1) -
    Submission.Lib.SurgeryVertex.sphereRows p 1 (v 0) * Submission.Lib.SurgeryVertex.sphereRows p 0 (v 1) := by
  rw [sphere_measure]
  simp only [Submission.Lib.SurgeryVertex.sphereRows]
  split_ifs with h₀ h₁ <;> simp_all [EuclideanSpace.proj] <;> field_simp <;> ring
end
end Submission.Obl.Surgery__movingMeridianMoment.AngularForms
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.StaticReadout
open TypeIISurface TypeIIPush TypeIICollar TypeIIMeridians AngularForms
open TypeIICompression (compress smooth_compress chord_ne)
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable (M : Model)
def flat (z : ℝ × V) : V := (1-z.1) • z.2 + z.1 • flatten M z.2
theorem smooth_flatten_all : ContDiff ℝ ∞ (flatten M) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = mark
  · subst x
    apply (contDiffAt_const (c := mark)).congr_of_eventuallyEq
    have hr : Continuous radius := (continuous_id.sub continuous_const).norm
    exact (hr.continuousAt.eventually (gt_mem_nhds (show radius mark < 3*M.r/4 by
      simp only [radius,sub_self,norm_zero]; linarith [M.positive]))).mono
      fun y hy ↦ flatten_inner M hy.le
  · exact smooth_flatten M h
theorem smooth_flat : ContDiff ℝ ∞ (flat M) :=
  ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul ((smooth_flatten_all M).comp contDiff_snd))
theorem flat_zero (x : V) : flat M (0,x) = x := by simp [flat]
theorem flat_one (x : V) : flat M (1,x) = flatten M x := by simp [flat]
private theorem flat_valid {t : ℝ} (ht : t ∈ Icc 0 1) (x : V) :
    (flat M (t,x) = x) ∨ (0 < ‖(flat M (t,x)).fst‖ ∧ 0 < ‖flat M (t,x)-peg‖) := by
  rcases le_total M.r (radius x) with h | h
  · left
    simp only [flat,flatten_outer M h, ← add_smul, sub_add_cancel,one_smul]
  · right
    have eq : flat M (t,x)-mark = (1-t) • (x-mark) + t • (flatten M x-mark) := by
      unfold flat
      module
    have hn := norm_add_le ((1-t) • (x-mark)) (t • (flatten M x-mark))
    rw [← eq] at hn
    simp only [norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hn
    have hfl := mul_le_mul_of_nonneg_left (flatten_nearer M x) ht.1
    change t*‖flatten M x-mark‖ ≤ t*‖x-mark‖ at hfl
    obtain ⟨-,ha,hp⟩ := distance_bounds (flat M (t,x))
    dsimp only [radius] at *
    constructor <;> nlinarith [M.small]
theorem flat_axis {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (h : x.fst ≠ 0) :
    (flat M (t,x)).fst ≠ 0 :=
  (flat_valid M ht x).elim (fun e ↦ e.symm ▸ h) (fun p ↦ norm_pos_iff.mp p.1)
theorem flat_peg {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (h : x ≠ peg) :
    flat M (t,x) ≠ peg :=
  (flat_valid M ht x).elim (fun e ↦ e.symm ▸ h) (fun p ↦ sub_ne_zero.mp (norm_pos_iff.mp p.2))
private def fstV : V →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).toContinuousLinearMap
def phase (z : ℝ × V) : E 2 :=
  let a := (flat M z).fst
  circleVec (a/(‖a‖:ℂ) * Complex.exp (((-(z.1 * correction a):ℝ):ℂ)*Complex.I))
theorem phase_regular {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (hx : x.fst ≠ 0) :
    ContDiffAt ℝ ∞ (phase M) (t,x) ∧ phase M (t,x) ≠ 0 := by
  let a (z : ℝ × V) := (flat M z).fst
  have ha : ContDiff ℝ ∞ a := fstV.contDiff.comp (smooth_flat M)
  have hn : a (t,x) ≠ 0 := flat_axis M ht hx
  have hr := (contDiffAt_norm ℝ hn).comp (t,x) ha.contDiffAt
  have hc : (‖a (t,x)‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
  have hden : ContDiffAt ℝ ∞ (fun z ↦ (‖a z‖:ℂ)) (t,x) := Complex.ofRealCLM.contDiff.contDiffAt.comp _ hr
  have hquot : ContDiffAt ℝ ∞ (fun z ↦ a z / (‖a z‖:ℂ)) (t,x) := by
    simp only [div_eq_mul_inv]
    exact ha.contDiffAt.mul (hden.inv hc)
  have harg : ContDiff ℝ ∞ (fun z : ℝ × V ↦ (((-(z.1 * correction (a z)):ℝ):ℂ)*Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.mul (smooth_correction.comp ha)).neg)).mul contDiff_const
  constructor
  · exact circleVec.contDiff.contDiffAt.comp (t,x) (hquot.mul (Complex.contDiff_exp.comp harg).contDiffAt)
  · exact circleVec_ne (mul_ne_zero (div_ne_zero hn hc) (Complex.exp_ne_zero _))
theorem phase_zero (x : V) : phase M (0,x) = Submission.Lib.SurgeryVertex.circle x.fst := by
  simp only [phase, flat_zero, zero_mul, neg_zero, Complex.ofReal_zero,
    Complex.exp_zero,mul_one]
  rw [circleVec_unit]
  apply congrArg (unit 1)
  ext i
  fin_cases i <;> rfl
theorem phase_one (x : V) : phase M (1,x) = circleVec (axial (flatten M x).fst) := by
  simp [phase, flat_one, axial]
private def back (t : ℝ) (p : Z) : Z := ((((1-t:ℝ):ℂ)*Complex.I + (t:ℂ))*p.1, p.2)
private theorem back_ne {t : ℝ} {p : Z} (hp : p ≠ 0) : back t p ≠ 0 := by
  have hn : (((1-t:ℝ):ℂ)*Complex.I + (t:ℂ)) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    linarith
  intro h
  exact hp <| Prod.ext ((mul_eq_zero.mp (show _ * p.1 = 0 from congrArg Prod.fst h)).resolve_left hn)
    (show (back t p).2 = (0 : Z).2 from congrArg Prod.snd h)
private def pegVec (z : ℝ × V) : Z := back z.1 (pegHomotopy (z.1,flat M z))
private theorem smooth_pegVec : ContDiff ℝ ∞ (pegVec M) := by
  have hs : ContDiff ℝ ∞ rotatedPeg := by
    unfold rotatedPeg
    have h₁ : ContDiff ℝ ∞ (fun v : V ↦ v.fst.im) := Complex.imCLM.contDiff.comp fstV.contDiff
    have h₂ : ContDiff ℝ ∞ (fun v : V ↦ 1-v.fst.re) := contDiff_const.sub (Complex.reCLM.contDiff.comp fstV.contDiff)
    exact (Complex.equivRealProdCLM.symm.contDiff.comp (h₁.prodMk h₂)).prodMk
      (contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff)
  have hn : ContDiff ℝ ∞ pegHomotopy :=
    ((contDiff_const.sub contDiff_fst).smul (hs.comp contDiff_snd)).add
      (contDiff_fst.smul (smooth_pegVector.comp contDiff_snd))
  have hb := hn.comp (contDiff_fst.prodMk (smooth_flat M))
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul contDiff_const |>.add
    (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul hb.fst).prodMk hb.snd
def squeeze (z : ℝ × Z) : Z :=
  let q := unitVector z.2
  (1-z.1) • q + z.1 • compress q
theorem squeeze_regular {t : ℝ} (ht : t ∈ Icc 0 1) {p : Z} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ squeeze (t,p) ∧ squeeze (t,p) ≠ 0 := by
  have hs := (smooth_unitVector hp).fun_comp (f := Prod.snd) (t,p) contDiffAt_snd
  exact ⟨((contDiffAt_const.sub contDiffAt_fst).smul hs).add
    (contDiffAt_fst.smul (smooth_compress.contDiffAt.comp _ hs)),
    chord_ne (TypeIIPageCoordinates.unitVector_onSphere hp) ht⟩
def pegMap (z : ℝ × V) : E 3 := sphereVec (squeeze (z.1,pegVec M z))
def markMap (z : ℝ × V) : E 3 := sphereVec (squeeze (z.1,WithLp.ofLp (z.2-mark)))
theorem peg_regular {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (hx : x ≠ peg) :
    ContDiffAt ℝ ∞ (pegMap M) (t,x) ∧ pegMap M (t,x) ≠ 0 := by
  have hn : pegVec M (t,x) ≠ 0 := back_ne (pegHomotopy_avoids (flat_peg M ht hx) ht)
  have H := squeeze_regular ht hn
  exact ⟨sphereVec.contDiff.contDiffAt.comp (t,x) (H.1.comp (f := fun z ↦ (z.1,pegVec M z)) (t,x) (contDiffAt_fst.prodMk (smooth_pegVec M).contDiffAt)),
    sphereVec_ne H.2⟩
theorem mark_regular {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (hx : x ≠ mark) :
    ContDiffAt ℝ ∞ markMap (t,x) ∧ markMap (t,x) ≠ 0 := by
  have hn : WithLp.ofLp (x-mark) ≠ 0 := fun h ↦ sub_ne_zero.mpr hx ((WithLp.ofLp_injective 2) h)
  have H := squeeze_regular ht hn
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × V ↦ WithLp.ofLp (z.2-mark)) (t,x) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff.contDiffAt.comp (t,x)
    (contDiffAt_snd.sub (contDiffAt_const (c := mark)))
  exact ⟨sphereVec.contDiff.contDiffAt.comp (t,x) (H.1.comp (f := fun z : ℝ × V ↦ (z.1,WithLp.ofLp (z.2-mark))) (t,x) (contDiffAt_fst.prodMk hs)),sphereVec_ne H.2⟩
theorem peg_zero (x : V) : pegMap M (0,x) = Submission.Lib.SurgeryVertex.sphere (x-peg) := by
  have eq : pegVec M (0,x) = WithLp.ofLp (x-peg) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [pegVec,back,pegHomotopy,rotatedPeg,flat_zero,peg]
    · simp [pegVec,back,pegHomotopy,rotatedPeg,flat_zero,peg]
  simp only [pegMap,squeeze,eq,sub_zero,one_smul,zero_smul,add_zero]
  rw [sphereVec_unit]
  apply congrArg (unit 2)
  ext i
  fin_cases i <;> rfl
theorem peg_one (x : V) : pegMap M (1,x) = sphereVec (compress (pegSphere (flatten M x))) := by
  simp [pegMap,squeeze,pegVec,back,pegHomotopy,flat_one,pegSphere]
theorem mark_zero (x : V) : markMap (0,x) = Submission.Lib.SurgeryVertex.sphere (x-mark) := by
  simp only [markMap,squeeze,sub_zero,one_smul,zero_smul,add_zero]
  rw [sphereVec_unit]
  apply congrArg (unit 2)
  ext i
  fin_cases i <;> rfl
theorem mark_one (x : V) : markMap (1,x) = sphereVec (compress (TypeIIThirdMeridian.stationaryDirection x)) := by
  simp [markMap,squeeze,TypeIIThirdMeridian.stationaryDirection]
end
end Submission.Obl.Surgery__movingMeridianMoment.StaticReadout
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.MeridianData
open Set Filter Topology
open scoped ContDiff unitInterval
open PhysicalPage CoherentDeletions TypeIISurface AngularForms
open TypeIICollar TypeIIThirdMeridian TypeIIVolume TypeIICompression TypeIIMeridians
open RelativePage
open Submission.Lib.SurgeryVertex (Leaf)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive (band)
noncomputable section
def good : Set V := {v | v.fst ≠ 0 ∧ v ≠ peg ∧ v ≠ mark}
theorem good_open : IsOpen good :=
  (isOpen_ne_fun (WithLp.continuous_fst 2 ℂ ℝ) continuous_const).inter
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
theorem region_good (M : Motion) : W M ⊆ good := by
  intro x hx
  obtain ⟨-,ha,hp,hm⟩ := (mem_region M x).mp hx
  exact ⟨norm_pos_iff.mp (M.positive.trans_le ha),
    sub_ne_zero.mp (norm_pos_iff.mp (M.positive.trans_le hp)),
    sub_ne_zero.mp (norm_pos_iff.mp ((half_pos M.positive).trans_le hm))⟩
theorem open_exterior (M : Motion) : IsOpen (W M)ᶜ := (filled M).vertex.compact_region.isClosed.isOpen_compl
theorem exterior_nonempty (M : Motion) : (W M)ᶜ.Nonempty :=
  ⟨0, fun hx ↦ (region_good M hx).1 rfl⟩
structure Cutoff (M : Motion) where
  weight : V → ℝ
  smooth : ContDiff ℝ ∞ weight
  inside : ∀ x ∈ W M, weight =ᶠ[𝓝 x] fun _ ↦ 1
  outside : ∀ x ∉ good, weight =ᶠ[𝓝 x] fun _ ↦ 0
theorem exists_cutoff (M : Motion) : Nonempty (Cutoff M) := by
  obtain ⟨A,hA,hWA,hAG,hK⟩ := exists_open_between_and_isCompact_closure
    (filled M).vertex.compact_region good_open (region_good M)
  obtain ⟨B,hB,hAB,hBG,-⟩ := exists_open_between_and_isCompact_closure hK good_open hAG
  obtain ⟨f,hf,-,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hB isClosed_closure hAB
  refine ⟨⟨f,hf,?_ ,?_⟩⟩
  · intro x hx
    filter_upwards [hA.mem_nhds (hWA hx)] with y hy
    exact (ho y).mp (subset_closure hy)
  · intro x hx
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hBG x) hx)] with y hy
    apply Function.notMem_support.mp
    rw [hs]
    exact fun h ↦ hy (subset_closure h)
def onEdge (M : Motion) (z : D) : Prop :=
  z.1 = 0 ∨ z.1 = 1 ∨ z.2.1 = 0 ∨ z.2.1 = 1 ∨ z.2.2 ∉ W M
structure Leg (M : Motion) (F : M.Flags) (k : ℕ) where
  leaf : Leaf
  stat : ℝ × V → E (k+1)
  cal : D → E (k+1)
  stat_regular : ∀ h ∈ Icc 0 1, ∀ z ∈ square good,
    ContDiffAt ℝ ∞ stat (h,pos M F leaf z) ∧ stat (h,pos M F leaf z) ≠ 0
  cal_regular : ∀ z ∈ square good, ContDiffAt ℝ ∞ cal z
  unit_germ : ∀ z ∈ square (W M), ∀ᶠ y in 𝓝 z, ‖cal y‖ = 1
  agreement : ∀ z ∈ ambient V, onEdge M z → cal z = stat (1,pos M F leaf z)
variable {M : Motion} {F : M.Flags} {k : ℕ}
theorem Leg.cal_ne (L : Leg M F k) {z : D} (hz : z ∈ square good) : L.cal z ≠ 0 := by
  by_cases h : z.2.2 ∈ W M
  · apply norm_ne_zero_iff.mp
    rw [(L.unit_germ z ⟨hz.1,hz.2.1,h⟩).self_of_nhds]
    exact one_ne_zero
  · rw [L.agreement z ⟨hz.1,hz.2.1,trivial⟩ (.inr (.inr (.inr (.inr h))))]
    exact (L.stat_regular 1 (by simp) z hz).2
variable (M : Motion) (F : M.Flags)
def calPhase : D → E 2 := circleVec ∘ movingPhase (filled M) ∘ chart
def calPeg : D → E 3 := sphereVec ∘ compress ∘ movingPeg (filled M) ∘ chart
def calMark : D → E 3 := sphereVec ∘ compress ∘ movingMark (filled M) ∘ chart
private theorem edge_values (c : Leaf) {z : D} (hz : z ∈ ambient V) (he : onEdge M z) :
    moving (filled M).vertex (chart z).1 z.2.2 = stationary (filled M).vertex (pos M F c z) ∧
    vector (filled M) (chart z).1 z.2.2 = pos M F c z - mark := by
  rcases z with ⟨t,s,x⟩
  obtain ⟨ht,hs,-⟩ := hz
  change t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 ∨ x ∉ W M at he
  change moving _ (s,t) x = _ ∧ vector _ (s,t) x = _
  rcases he with rfl | rfl | rfl | rfl | h
  · rw [start,moving_start,vector_start]
    exact ⟨rfl,rfl⟩
  · rw [finish,moving_end _ (s := ⟨_,hs⟩),vector_end _ (s := ⟨_,hs⟩)]
    exact ⟨rfl,rfl⟩
  · have hh : (0:ℝ) ≤ 1/8 ∨ (7:ℝ)/8 ≤ 0 := .inl (by norm_num)
    rw [seam M F c _ _ hh,moving_seam _ _ _ hh,vector_seam _ hh]
    exact ⟨rfl,rfl⟩
  · have hh : (1:ℝ) ≤ 1/8 ∨ (7:ℝ)/8 ≤ 1 := .inr (by norm_num)
    rw [seam M F c _ _ hh,moving_seam _ _ _ hh,vector_seam _ hh]
    exact ⟨rfl,rfl⟩
  · have hh : (filled M).vertex.clearance x ≤ 0 := le_of_not_ge h
    rw [outside M F c _ hs h,moving_outside _ ⟨s,hs⟩ ⟨t,ht⟩ hh,
      vector_outside _ ⟨s,hs⟩ ⟨t,ht⟩ hh]
    exact ⟨rfl,rfl⟩
private theorem smooth_pair {z : D} (hz : z ∈ square good) :
    ContDiffAt ℝ ∞ (fun y : TypeIIVertexChart.PageChart ↦ moving (filled M).vertex y.1 y.2) (chart z) := by
  have h₁ := StaticReadout.flat_axis (filled M).vertex (t := 1) (by simp) hz.2.2.1
  have h₂ := StaticReadout.flat_peg (filled M).vertex (t := 1) (by simp) hz.2.2.2.1
  rw [StaticReadout.flat_one] at h₁ h₂
  exact smooth_moving_of_regular _ ⟨_,hz.2.1⟩ ⟨_,hz.1⟩ hz.2.2.2.2 ⟨h₁,h₂⟩
theorem sphereVec_unit_norm {p : AngularForms.Z} (hp : onSphere p) : ‖sphereVec p‖ = 1 := by
  rw [sphereVec_norm]
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
  change ‖WithLp.toLp 2 p‖^2 = ‖p.1‖^2+‖p.2‖^2 at h
  rw [Real.norm_eq_abs,sq_abs,show ‖p.1‖^2+p.2^2 = 1 from hp] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 p)]
private theorem unit_fields {z : D} (hz : z ∈ square (W M)) :
    ∀ᶠ y in 𝓝 z, ‖calPhase M y‖ = 1 ∧ ‖calPeg M y‖ = 1 ∧ ‖calMark M y‖ = 1 := by
  have he := chart.continuous.continuousAt.eventually
    (TypeIIOrdinaryArea.unit_germ (filled M) (q := chart z) ⟨⟨hz.2.1,hz.1⟩,hz.2.2⟩)
  filter_upwards [he] with y h
  exact ⟨(circleVec_norm _).trans h.1,sphereVec_unit_norm (compress_unit h.2.1),
    sphereVec_unit_norm (compress_unit h.2.2)⟩
def phaseLeg : Leg M F 1 where
  leaf := .tunnel
  stat := StaticReadout.phase (filled M).vertex
  cal := calPhase M
  stat_regular h hh z hz := StaticReadout.phase_regular _ hh
    (valid M F z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).1
  cal_regular z hz := circleVec.contDiff.contDiffAt.comp z ((smooth_pair M hz).fst.comp z chart.contDiff.contDiffAt)
  unit_germ _ hz := (unit_fields M hz).mono fun _ h ↦ h.1
  agreement z hz he := (congrArg (fun p : TypeIICap.Target ↦ circleVec p.1) (edge_values M F .tunnel hz he).1).trans (StaticReadout.phase_one _ _).symm
def pegLeg : Leg M F 2 where
  leaf := .peg
  stat := StaticReadout.pegMap (filled M).vertex
  cal := calPeg M
  stat_regular h hh z hz := StaticReadout.peg_regular _ hh
    (valid M F z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).2.1
  cal_regular z hz := (sphereVec.contDiff.comp smooth_compress).contDiffAt.comp z
    ((smooth_pair M hz).snd.comp z chart.contDiff.contDiffAt)
  unit_germ _ hz := (unit_fields M hz).mono fun _ h ↦ h.2.1
  agreement z hz he := (congrArg (fun p : TypeIICap.Target ↦ sphereVec (compress p.2)) (edge_values M F .peg hz he).1).trans (StaticReadout.peg_one _ _).symm
def markLeg : Leg M F 2 where
  leaf := .mark
  stat := StaticReadout.markMap
  cal := calMark M
  stat_regular h hh z hz := StaticReadout.mark_regular hh
    (valid M F z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).2.2
  cal_regular z hz := (sphereVec.contDiff.comp smooth_compress).contDiffAt.comp z
    ((smooth_direction_of_regular (filled M) (chart z) hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).comp z chart.contDiff.contDiffAt)
  unit_germ _ hz := (unit_fields M hz).mono fun _ h ↦ h.2.2
  agreement z hz he := (congrArg (fun v : V ↦ sphereVec (compress (unitVector (WithLp.ofLp v)))) (edge_values M F .mark hz he).2).trans (StaticReadout.mark_one _).symm
end
end Submission.Obl.Surgery__movingMeridianMoment.MeridianData
end
section
namespace Submission.Lib.FixedDisk
open scoped Manifold ContDiff
noncomputable section
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def ball (n : ℕ) : TopologicalSpace.Compacts (V n) :=
  ⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩
abbrev Space (n : ℕ) :=
  {u : ContDiffMapSupportedIn (V n) (V n) ⊤ (ball n) //
    ∃ e : V n ≃ₘ[ℝ] V n, ∀ x, e x = x + u x}
def identity (n : ℕ) : Space n :=
  ⟨0, Diffeomorph.refl _ _ _, fun x ↦ (add_zero x).symm⟩
def eval {n : ℕ} (g : Space n) (x : V n) : V n := x + g.val x
end
end Submission.Lib.FixedDisk
end
section
namespace Submission.Lib.FramedDisk
open Submission.Lib.FixedDisk
noncomputable section
abbrev Collared (n : ℕ) :=
  {g : FixedDisk.Space n // ∃ r < (1 : ℝ), ∀ x : V n, r < ‖x‖ → g.val x = 0}
abbrev Frame (n : ℕ) := {L : V n →L[ℝ] V n // Function.Bijective L}
def standard (n : ℕ) : Frame n := ⟨ContinuousLinearMap.id ℝ _, Function.bijective_id⟩
abbrev Space (n : ℕ) :=
  {z : Collared n × C(unitInterval × ↥(ball n), Frame n) //
    (∀ x, z.2 (0, x) = standard n) ∧
    (∀ x, (z.2 (1, x)).val = fderiv ℝ (FixedDisk.eval z.1.val) x.val) ∧
    (∀ t x, ‖x.val‖ = 1 → z.2 (t, x) = standard n)}
def basepoint (n : ℕ) : Space n := by
  refine ⟨(⟨FixedDisk.identity n, 0, zero_lt_one, fun _ _ ↦ rfl⟩,
    ContinuousMap.const _ (standard n)), fun _ ↦ rfl, ?_, fun _ _ _ ↦ rfl⟩
  intro x
  have he : FixedDisk.eval (FixedDisk.identity n) = id := funext fun y ↦ add_zero y
  rw [he, fderiv_id]
  rfl
def forget (n : ℕ) : C(Space n, Collared n) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
end
end Submission.Lib.FramedDisk
end
section
namespace Submission.Lib.DiskAngular
open NormedSpace Filter Topology
open scoped ContDiff
open Submission.Lib.FixedDisk
noncomputable section
def fourVolume : (V 4) [⋀^Fin 4]→L[ℝ] ℝ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  haveI : Fact (Module.finrank ℝ (V 4) = 4) := ⟨by simp⟩
  refine b.toBasis.det.mkContinuous 1 (fun v ↦ ?_)
  simpa [b.toBasis.orientation.volumeForm_robust b rfl] using
    b.toBasis.orientation.abs_volumeForm_apply_le v
def angular (x : (V 4)) : (V 4) [⋀^Fin 3]→L[ℝ] ℝ :=
  (fourVolume.curryLeft (NormedSpace.normalize x)).compContinuousLinearMap (fderiv ℝ NormedSpace.normalize x)
private theorem smooth_normalize {x : (V 4)} (hx : x ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
theorem fderiv_normalize_radial {x : (V 4)} (hx : x ≠ 0) : fderiv ℝ NormedSpace.normalize x x = 0 := by
  have hr : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hn : DifferentiableAt ℝ NormedSpace.normalize ((1 : ℝ) • x) := by
    simpa using (smooth_normalize hx).differentiableAt (by simp)
  have hd := hn.hasFDerivAt.comp_hasDerivAt 1 hr
  have he : NormedSpace.normalize ∘ (fun t : ℝ ↦ t • x) =ᶠ[𝓝 1] (fun _ ↦ NormedSpace.normalize x) :=
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun _ ht ↦ normalize_smul_of_pos ht x
  simpa using hd.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))
private theorem pullback_fourForm_zero (η : (V 4) [⋀^Fin 4]→L[ℝ] ℝ)
    (A : (V 4) →L[ℝ] (V 4)) {x : (V 4)} (hx : x ≠ 0) (hA : A x = 0) :
    η.compContinuousLinearMap A = 0 := by
  have hdet : LinearMap.det A.toLinearMap = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hk
    exact hx (LinearMap.ker_eq_bot.mp hk (hA.trans A.map_zero.symm))
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  ext v
  change η.toAlternatingMap (A.toLinearMap ∘ v) = 0
  rw [η.toAlternatingMap.eq_smul_basis_det b]
  change η b * b.det (A.toLinearMap ∘ v) = 0
  rw [b.det_comp, hdet, zero_mul, mul_zero]
theorem extDeriv_angular {x : (V 4)} (hx : x ≠ 0) : extDeriv angular x = 0 := by
  unfold angular
  rw [extDeriv_pullback fourVolume.curryLeft.differentiableAt (smooth_normalize hx) (by simp)]
  exact pullback_fourForm_zero _ _ hx (fderiv_normalize_radial hx)
private theorem discard_radial {k : ℕ} (η : (V 4) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (x : (V 4)) (a : Fin k → ℝ) (v : Fin k → (V 4)) :
    η.curryLeft x (fun i ↦ a i • x + v i) = η.curryLeft x v := by
  let u := fun i ↦ a i • x
  let f := η.curryLeft x
  change f.toAlternatingMap.toMultilinearMap (u + v) = _
  rw [MultilinearMap.map_add_univ, Finset.sum_eq_single (∅ : Finset (Fin k))]
  · simp only [Finset.piecewise_empty]
    rfl
  · intro s _ hs
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let w := s.piecewise u v
    have hw : w i = a i • x := Finset.piecewise_eq_of_mem _ _ _ hi
    have he : f (Function.update w i x) = 0 :=
      η.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
    change f w = 0
    calc
      f w = f (Function.update w i (a i • x)) := by rw [← hw, Function.update_eq_self]
      _ = 0 := by rw [f.map_update_smul, he, smul_zero]
  · simp
theorem angular_eq {x : (V 4)} (hx : x ≠ 0) :
    angular x = (‖x‖⁻¹ ^ 4) • fourVolume.curryLeft x := by
  let c (y : (V 4)) := ‖y‖⁻¹
  have hc : DifferentiableAt ℝ c x :=
    ((contDiffAt_norm (n := ∞) ℝ hx).inv (norm_ne_zero_iff.mpr hx)).differentiableAt (by simp)
  have hD (v : (V 4)) : fderiv ℝ NormedSpace.normalize x v =
      fderiv ℝ c x v • x + c x • v := by
    change fderiv ℝ (fun y ↦ c y • id y) x v = _
    rw [fderiv_fun_smul hc differentiableAt_id]
    simp [add_comm]
  ext v
  change fourVolume.curryLeft (c x • x) (fun i ↦ fderiv ℝ NormedSpace.normalize x (v i)) =
    c x ^ 4 • fourVolume.curryLeft x v
  simp only [map_smul, ContinuousAlternatingMap.smul_apply, hD]
  rw [discard_radial fourVolume x (fun i ↦ fderiv ℝ c x (v i)) (fun i ↦ c x • v i),
    (fourVolume.curryLeft x).map_smul_univ (fun _ ↦ c x)]
  simp [smul_eq_mul]
  ring
theorem smoothAt_angular {x : (V 4)} (hx : x ≠ 0) : ContDiffAt ℝ ∞ angular x := by
  have h : ContDiffAt ℝ ∞ (fun y : (V 4) ↦ (‖y‖⁻¹ ^ 4) • fourVolume.curryLeft y) x :=
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).pow 4).smul
      fourVolume.curryLeft.contDiff.contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact angular_eq hy
private def separation : ((V 4) × (V 4)) →L[ℝ] (V 4) :=
  ContinuousLinearMap.snd ℝ (V 4) (V 4) - ContinuousLinearMap.fst ℝ (V 4) (V 4)
def pairForm (p : (V 4) × (V 4)) : ((V 4) × (V 4)) [⋀^Fin 3]→L[ℝ] ℝ :=
  (angular (separation p)).compContinuousLinearMap separation
theorem smoothAt_pairForm {p : (V 4) × (V 4)} (hp : p.1 ≠ p.2) : ContDiffAt ℝ ∞ pairForm p := by
  unfold pairForm
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) separation).contDiff.contDiffAt.comp p
    ((smoothAt_angular (x := separation p) (sub_ne_zero.mpr hp.symm)).comp p
      separation.contDiff.contDiffAt)
theorem extDeriv_pairForm {p : (V 4) × (V 4)} (hp : p.1 ≠ p.2) : extDeriv pairForm p = 0 := by
  have hn : separation p ≠ 0 := sub_ne_zero.mpr hp.symm
  have h := extDeriv_pullback (f := separation) (x := p)
    ((smoothAt_angular hn).differentiableAt (by simp)) separation.contDiff.contDiffAt
    (r := ∞) (by simp)
  simp only [separation.fderiv, extDeriv_angular hn] at h
  exact h.trans (by ext; rfl)
theorem angular_antipodal {x : (V 4)} (hx : x ≠ 0) (v : Fin 3 → (V 4)) :
    angular (-x) (fun i ↦ -v i) = angular x v := by
  rw [angular_eq (neg_ne_zero.mpr hx), angular_eq hx]
  simp only [norm_neg, map_neg, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply]
  have h := (fourVolume.curryLeft x).map_smul_univ (fun _ ↦ (-1 : ℝ)) v
  simp at h
  norm_num [h]
def sphereFrame (x : (V 4)) : Fin 3 → (V 4) :=
  ![WithLp.toLp 2 ![-x 1, x 0, x 3, -x 2],
    WithLp.toLp 2 ![-x 2, -x 3, x 0, x 1],
    WithLp.toLp 2 ![-x 3, x 2, -x 1, x 0]]
private theorem norm_sq_coordinates (x : (V 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]
theorem sphereFrame_orthonormal {x : (V 4)} (hx : ‖x‖ = 1) :
    Orthonormal ℝ (Matrix.vecCons x (sphereFrame x)) := by
  have hs := norm_sq_coordinates x
  rw [hx, one_pow] at hs
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, sphereFrame, Real.inner_apply,
      WithLp.ofLp_toLp, show (Fin.succ (2:Fin 3)) = (3:Fin 4) by decide] <;> nlinarith only [hs]
private theorem fourVolume_sphereFrame (x : (V 4)) :
    fourVolume (Matrix.vecCons x (sphereFrame x)) = (‖x‖ ^ 2) ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change b.det (Matrix.vecCons x (sphereFrame x)) = _
  rw [norm_sq_coordinates, b.det_apply]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Module.Basis.toMatrix_apply,
    b, sphereFrame, Fin.succAbove, Matrix.cons_val_succ]
  ring
open MeasureTheory
def normalizedAngular (x : (V 4)) : (V 4) [⋀^Fin 3]→L[ℝ] ℝ :=
  (2 * Real.pi ^ 2)⁻¹ • angular x
theorem extDeriv_normalizedAngular {x : (V 4)} (hx : x ≠ 0) : extDeriv normalizedAngular x = 0 := by
  unfold normalizedAngular
  exact (extDeriv_fun_smul (2 * Real.pi ^ 2)⁻¹ angular).trans (by rw [extDeriv_angular hx, smul_zero])
theorem unitSphere_area :
    (volume : Measure (V 4)).toSphere.real Set.univ = 2 * Real.pi ^ 2 := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) 0 1]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
  ring
theorem normalizedAngular_sphere_integral :
    (∫ x : Metric.sphere (0 : (V 4)) 1, normalizedAngular x.val (sphereFrame x.val)
      ∂(volume : Measure (V 4)).toSphere) = 1 := by
  have he (x : Metric.sphere (0 : (V 4)) 1) :
      normalizedAngular x.val (sphereFrame x.val) = (2 * Real.pi ^ 2)⁻¹ := by
    have hx : ‖x.val‖ = 1 := by simp
    have hn : x.val ≠ 0 := by intro h; simp [h] at hx
    simp [normalizedAngular, angular_eq hn, fourVolume_sphereFrame, hx]
  simp_rw [he]
  rw [integral_const, unitSphere_area, smul_eq_mul, mul_inv_cancel₀ (by positivity)]
section Collision
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
private theorem angular_pullback {u : P → (V 4)} (hu : DifferentiableAt ℝ u p) (hn : u p ≠ 0) :
    (angular (u p)).compContinuousLinearMap (fderiv ℝ u p) =
      (fourVolume.curryLeft (NormedSpace.normalize (u p))).compContinuousLinearMap
        (fderiv ℝ (NormedSpace.normalize ∘ u) p) := by
  rw [fderiv_comp p ((smooth_normalize hn).differentiableAt (by simp)) hu]
  rfl
theorem pairForm_polar {c u : P → (V 4)} {r : P → ℝ}
    (hc : DifferentiableAt ℝ c p) (hr : DifferentiableAt ℝ r p) (hu : DifferentiableAt ℝ u p)
    (hpos : 0 < r p) (hn : u p ≠ 0) :
    (pairForm (c p, c p + r p • u p)).compContinuousLinearMap
      (fderiv ℝ (fun y ↦ (c y, c y + r y • u y)) p) =
    (angular (u p)).compContinuousLinearMap (fderiv ℝ u p) := by
  let F (y : P) := (c y, c y + r y • u y)
  have hF : DifferentiableAt ℝ F p := hc.prodMk (hc.add (hr.smul hu))
  have he : separation ∘ F = fun y ↦ r y • u y := funext fun _ ↦ add_sub_cancel_left _ _
  have hD : fderiv ℝ (fun y ↦ r y • u y) p = separation ∘L fderiv ℝ F p := by
    rw [← he, fderiv_comp p separation.differentiableAt hF, separation.fderiv]
  change ((angular (separation (F p))).compContinuousLinearMap separation).compContinuousLinearMap
    (fderiv ℝ F p) = _
  change (angular (separation (F p))).compContinuousLinearMap (separation ∘L fderiv ℝ F p) = _
  rw [← hD, show separation (F p) = r p • u p from congrFun he p,
    angular_pullback (u := fun y ↦ r y • u y) (hr.fun_smul hu) (smul_ne_zero hpos.ne' hn), angular_pullback hu hn]
  have H : NormedSpace.normalize ∘ (fun y ↦ r y • u y) =ᶠ[𝓝 p] NormedSpace.normalize ∘ u := by
    filter_upwards [hr.continuousAt.eventually_const_lt hpos] with y hy
    exact normalize_smul_of_pos hy _
  rw [normalize_smul_of_pos hpos, H.fderiv_eq]
end Collision
def collisionForm (q : ((V 4) × ℝ) × (V 4)) : (((V 4) × ℝ) × (V 4)) [⋀^Fin 3]→L[ℝ] ℝ :=
  (angular q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ((V 4) × ℝ) (V 4))
theorem smoothAt_collisionForm {q : ((V 4) × ℝ) × (V 4)} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ collisionForm q := by
  unfold collisionForm
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ)
    (ContinuousLinearMap.snd ℝ ((V 4) × ℝ) (V 4))).contDiff.contDiffAt.comp q
      ((smoothAt_angular hq).comp q contDiffAt_snd)
theorem extDeriv_collisionForm {q : ((V 4) × ℝ) × (V 4)} (hq : q.2 ≠ 0) :
    extDeriv collisionForm q = 0 := by
  have h := extDeriv_pullback (f := @Prod.snd ((V 4) × ℝ) (V 4)) (x := q)
    ((smoothAt_angular hq).differentiableAt (by simp)) contDiffAt_snd (r := ∞) (by simp)
  simp only [fderiv_snd, extDeriv_angular hq] at h
  exact h.trans (by ext; rfl)
theorem collisionForm_eq_pullback {q : ((V 4) × ℝ) × (V 4)} (hr : 0 < q.1.2) (hu : q.2 ≠ 0) :
    collisionForm q =
      (pairForm (q.1.1, q.1.1 + q.1.2 • q.2)).compContinuousLinearMap
        (fderiv ℝ (fun z : ((V 4) × ℝ) × (V 4) ↦ (z.1.1, z.1.1 + z.1.2 • z.2)) q) := by
  simpa only [fderiv_snd, collisionForm, Function.comp_apply] using
    (pairForm_polar (p := q) (differentiableAt_fst.comp q differentiableAt_fst)
      (differentiableAt_snd.comp q differentiableAt_fst) differentiableAt_snd hr hu).symm
end
end Submission.Lib.DiskAngular
end
section
namespace Submission.Lib.TetrahedronGraphs
open Equiv Function
abbrev Edge (n : ℕ) := { e : Sym2 (Fin n) // ¬ e.IsDiag }
def onEdges {n : ℕ} (p : Perm (Fin n)) : Perm (Edge n) where
  toFun e := ⟨e.1.map p, fun h ↦ e.2 ((Sym2.isDiag_map p.injective).mp h)⟩
  invFun e := ⟨e.1.map p.symm, fun h ↦ e.2 ((Sym2.isDiag_map p.symm.injective).mp h)⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])
theorem onEdges_one (n : ℕ) : onEdges (1 : Perm (Fin n)) = 1 := by
  ext e : 1
  exact Subtype.ext (by change e.val.map id = e.val; simp)
theorem onEdges_mul {n : ℕ} (p q : Perm (Fin n)) : onEdges (p * q) = onEdges p * onEdges q := by
  ext e : 1
  exact Subtype.ext (by change e.val.map (p ∘ q) = (e.val.map q).map p; rw [Sym2.map_map])
theorem onEdges_sign (p : Perm (Fin 4)) : Perm.sign (onEdges p) = 1 := by
  induction p using Perm.swap_induction_on with
  | one => rw [onEdges_one, Perm.sign_one]
  | swap_mul q i j hij hq =>
    rw [onEdges_mul, Perm.sign_mul, hq, mul_one]
    decide +revert
noncomputable section
abbrev Diagram (n m : ℕ) := Fin m → Edge n
def orientation {m} (s : Perm (Fin m)) : ℚ := (↑(Perm.sign s) : ℤ)
private def basis {n m} (g : Diagram n m) : Diagram n m →₀ ℚ := Finsupp.single g 1
def relations (n m : ℕ) : Submodule ℚ (Diagram n m →₀ ℚ) :=
  Submodule.span ℚ {v | (∃ (p : Perm (Fin n)) (g : Diagram n m),
    v = basis (onEdges p ∘ g) - basis g) ∨
    (∃ (s : Perm (Fin m)) (g : Diagram n m),
    v = basis (g ∘ s) - orientation s • basis g)}
abbrev Space (n m : ℕ) := (Diagram n m →₀ ℚ) ⧸ relations n m
def graphClass {n m} (g : Diagram n m) : Space n m := (relations n m).mkQ (basis g)
theorem class_vertexRelabel {n m} (p : Perm (Fin n)) (g : Diagram n m) :
    graphClass (onEdges p ∘ g) = graphClass g := by
  apply sub_eq_zero.mp
  rw [graphClass, graphClass, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero (relations n m)).mpr (Submodule.subset_span (Or.inl ⟨p, g, rfl⟩))
theorem class_edgeRelabel {n m} (s : Perm (Fin m)) (g : Diagram n m) :
    graphClass (g ∘ s) = orientation s • graphClass g := by
  apply sub_eq_zero.mp
  rw [graphClass, graphClass, ← map_smul, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero (relations n m)).mpr (Submodule.subset_span (Or.inr ⟨s, g, rfl⟩))
theorem class_eq_zero_of_parallel {n m} {g : Diagram n m} {i j : Fin m}
    (hij : i ≠ j) (h : g i = g j) : graphClass g = 0 := by
  have hs := class_edgeRelabel (swap i j) g
  have hg : g ∘ swap i j = g := by
    funext t
    rcases eq_or_ne t i with rfl | hi
    · simpa using h.symm
    rcases eq_or_ne t j with rfl | hj
    · simpa using h
    simp [Function.comp_apply, swap_apply_of_ne_of_ne hi hj]
  rw [hg] at hs
  have ho : orientation (swap i j) = -1 := by simp [orientation, Perm.sign_swap hij]
  rw [ho, neg_one_smul] at hs
  have hz : (2 : ℚ) • graphClass g = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← hs, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
theorem threeVertex_vanishes (g : Diagram 3 5) : graphClass g = 0 := by
  by_contra h
  have hinj : Injective g := fun i j hij ↦ by
    by_contra hne
    exact h (class_eq_zero_of_parallel hne hij)
  have := Fintype.card_le_of_injective g hinj
  exact (by decide : ¬ Fintype.card (Fin 5) ≤ Fintype.card (Edge 3)) this
def valence {n m} (g : Diagram n m) (v : Fin n) : ℕ := ∑ i, if v ∈ (g i).1 then 1 else 0
theorem sum_valence {n m} (g : Diagram n m) : ∑ v, valence g v = m * 2 := by
  simp only [valence]
  rw [Finset.sum_comm]
  have hedge (i : Fin m) : (∑ v : Fin n, if v ∈ (g i).1 then 1 else 0 : ℕ) = 2 := by
    rw [Finset.sum_boole]
    have hset : Finset.univ.filter (fun v : Fin n ↦ v ∈ (g i).1) = (g i).1.toFinset := by
      ext; simp [Sym2.mem_toFinset]
    rw [hset, Sym2.card_toFinset_of_not_isDiag _ (g i).2]
    rfl
  simp [hedge]
theorem no_fiveVertex_source (g : Diagram 5 7) : ¬ ∀ v, 3 ≤ valence g v := by
  intro h
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  rw [sum_valence] at hb
  norm_num at hb
def tetrahedron : Diagram 4 6 :=
  ![⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(0, 3), by decide⟩,
    ⟨s(1, 2), by decide⟩, ⟨s(1, 3), by decide⟩, ⟨s(2, 3), by decide⟩]
def ordering : Fin 6 ≃ Edge 4 := Equiv.ofBijective tetrahedron (by decide)
theorem tetrahedron_trivalent (v : Fin 4) : valence tetrahedron v = 3 := by decide +revert
def coefficient (g : Diagram 4 6) : ℚ := by
  classical
  exact if h : Bijective g then orientation ((Equiv.ofBijective g h).trans ordering.symm) else 0
theorem coefficient_ordering : coefficient ordering = 1 := by
  classical
  rw [coefficient, dif_pos ordering.bijective]
  have h : (Equiv.ofBijective ordering ordering.bijective).trans ordering.symm = 1 :=
    Equiv.ext ordering.symm_apply_apply
  rw [h]
  simp [orientation]
theorem coefficient_vertices (p : Perm (Fin 4)) (g : Diagram 4 6) :
    coefficient (onEdges p ∘ g) = coefficient g := by
  classical
  by_cases h : Bijective g
  · have hb := (onEdges p).bijective.comp h
    rw [coefficient, dif_pos hb, coefficient, dif_pos h]
    let e := Equiv.ofBijective g h
    have he : (Equiv.ofBijective (onEdges p ∘ g) hb).trans ordering.symm =
        e.trans ((onEdges p).trans ordering.symm) := Equiv.ext (fun _ ↦ rfl)
    rw [he, orientation, orientation, Perm.sign_trans_trans, onEdges_sign, one_mul]
  · have h' := fun hb ↦ h (((onEdges p).bijective.of_comp_iff' g).mp hb)
    rw [coefficient, dif_neg h', coefficient, dif_neg h]
theorem coefficient_edges (s : Perm (Fin 6)) (g : Diagram 4 6) :
    coefficient (g ∘ s) = orientation s * coefficient g := by
  classical
  by_cases h : Bijective g
  · have hb := h.comp s.bijective
    rw [coefficient, dif_pos hb, coefficient, dif_pos h]
    let e := Equiv.ofBijective g h
    have he : (Equiv.ofBijective (g ∘ s) hb).trans ordering.symm = s.trans (e.trans ordering.symm) :=
      Equiv.ext (fun _ ↦ rfl)
    simp only [he, orientation, Perm.sign_trans, Units.val_mul, Int.cast_mul]
    exact mul_comm _ _
  · have h' := fun hb ↦ h ((Bijective.of_comp_iff g s.bijective).mp hb)
    rw [coefficient, dif_neg h', coefficient, dif_neg h, mul_zero]
def detector : Space 4 6 →ₗ[ℚ] ℚ :=
  (relations 4 6).liftQ (Finsupp.linearCombination ℚ coefficient) (by
    apply Submodule.span_le.mpr
    rintro z (⟨p, g, rfl⟩ | ⟨s, g, rfl⟩)
    · simp [LinearMap.mem_ker, basis, coefficient_vertices]
    · simp [LinearMap.mem_ker, basis, coefficient_edges])
theorem detector_tetrahedron : detector (graphClass ordering) = 1 := by
  change (Finsupp.linearCombination ℚ coefficient) (basis ordering) = 1
  rw [basis, Finsupp.linearCombination_single, one_smul, coefficient_ordering]
theorem tetrahedron_ne_zero : graphClass ordering ≠ 0 := by
  intro h
  have h' := detector_tetrahedron
  rw [h, map_zero] at h'
  exact zero_ne_one h'
theorem class_eq_coefficient_smul (g : Diagram 4 6) :
    graphClass g = coefficient g • graphClass ordering := by
  classical
  by_cases h : Bijective g
  · let s := (Equiv.ofBijective g h).trans ordering.symm
    have hg : ordering ∘ s = g := funext fun i ↦ ordering.apply_symm_apply (g i)
    rw [coefficient, dif_pos h, ← class_edgeRelabel s, hg]
  · rw [coefficient, dif_neg h, zero_smul]
    by_contra hne
    have hinj : Injective g := fun i j hij ↦ by
      by_contra heq
      exact hne (class_eq_zero_of_parallel heq hij)
    exact h ⟨hinj, (Finite.injective_iff_surjective_of_equiv ordering).mp hinj⟩
private theorem ext_graphs {n m} {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : Space n m →ₗ[ℚ] M} (h : ∀ u, f (graphClass u) = g (graphClass u)) : f = g := by
  have H : f.comp (relations n m).mkQ = g.comp (relations n m).mkQ := by
    refine Finsupp.lhom_ext fun u c ↦ ?_
    have hc : Finsupp.single u c = c • basis u := by simp [basis]
    rw [hc, map_smul, map_smul]
    exact congrArg (c • ·) (h u)
  apply LinearMap.ext
  intro x
  obtain ⟨u, rfl⟩ := (relations n m).mkQ_surjective x
  exact LinearMap.congr_fun H u
theorem threeVertex_subsingleton : Subsingleton (Space 3 5) := by
  have h : (LinearMap.id : Space 3 5 →ₗ[ℚ] Space 3 5) = 0 := ext_graphs threeVertex_vanishes
  exact ⟨fun x y ↦ (LinearMap.congr_fun h x).trans (LinearMap.congr_fun h y).symm⟩
theorem tetrahedron_not_in_expansion_range (d : Space 3 5 →ₗ[ℚ] Space 4 6) :
    graphClass ordering ∉ LinearMap.range d := by
  rintro ⟨a, ha⟩
  have := threeVertex_subsingleton.elim a 0
  exact tetrahedron_ne_zero (ha.symm.trans ((congrArg d this).trans d.map_zero))
def degreeTwoEquiv : Space 4 6 ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofLinearMap detector (LinearMap.toSpanSingleton ℚ _ (graphClass ordering))
    (by ext; simp [detector_tetrahedron])
    (ext_graphs (fun u ↦ by
      change detector (graphClass u) • graphClass ordering = graphClass u
      change (Finsupp.linearCombination ℚ coefficient) (basis u) • graphClass ordering = graphClass u
      rw [basis, Finsupp.linearCombination_single, one_smul, ← class_eq_coefficient_smul]))
end
end Submission.Lib.TetrahedronGraphs
end
section
namespace Submission.Lib.DiskGraphForms
open Equiv NormedSpace BigOperators
open Submission.Lib.FixedDisk
noncomputable section
variable {P Q T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {k : ℕ}
private def edgeProduct (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k × Fin 3 ↦ P) ℝ := by
  let m := (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compMultilinearMap
    (fun i ↦ (η i).toAlternatingMap.toMultilinearMap)
  refine ⟨m.domDomCongr (Equiv.sigmaEquivProd _ _), ?_⟩
  change Continuous (fun v : Fin k × Fin 3 → P ↦ ∏ i, η i (fun j ↦ v (i, j)))
  exact continuous_finsetProd _ fun i _ ↦ (η i).cont.comp
    (continuous_pi fun j ↦ continuous_apply (i,j))
def edgeWedge (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) : P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ :=
  ((6 : ℝ) ^ k)⁻¹ • (edgeProduct η).alternatization
theorem edgeWedge_apply (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P) :
    edgeWedge η v = ((6 : ℝ) ^ k)⁻¹ * ∑ σ : Perm (Fin k × Fin 3),
      Perm.sign σ • ∏ i, η i (fun j ↦ v (σ (i,j))) := by
  rw [edgeWedge, ContinuousAlternatingMap.smul_apply, ContinuousMultilinearMap.alternatization_apply_apply]
  rfl
theorem edgeWedge_pullback (η : Fin k → Q [⋀^Fin 3]→L[ℝ] ℝ) (L : P →L[ℝ] Q) :
    edgeWedge (fun i ↦ (η i).compContinuousLinearMap L) = (edgeWedge η).compContinuousLinearMap L := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, edgeWedge_apply]
  rfl
private theorem sign_blocks (p : Perm (Fin k)) :
    Perm.sign (Equiv.prodCongrLeft (fun _ : Fin 3 ↦ p)) = Perm.sign p := by
  simp [Perm.sign_prodCongrLeft, pow_succ]
theorem edgeWedge_relabel (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (p : Perm (Fin k)) :
    edgeWedge (η ∘ p) = Perm.sign p • edgeWedge η := by
  ext v
  let τ : Perm (Fin k × Fin 3) := Equiv.prodCongrLeft (fun _ : Fin 3 ↦ p.symm)
  let t (σ : Perm (Fin k × Fin 3)) := Perm.sign σ • ∏ i, η i (fun j ↦ v (σ (i,j)))
  have hτ : Perm.sign τ = Perm.sign p := (sign_blocks p.symm).trans (Perm.sign_symm p)
  have hs (σ : Perm (Fin k × Fin 3)) :
      Perm.sign σ • ∏ i, η (p i) (fun j ↦ v (σ (i,j))) = Perm.sign p • t (σ * τ) := by
    have hp : (∏ i, η (p i) (fun j ↦ v (σ (i,j)))) =
        ∏ i, η i (fun j ↦ v ((σ * τ) (i,j))) := by
      apply Finset.prod_equiv p (fun _ ↦ by simp)
      intro i _
      simp [τ]
    rw [hp]
    simp only [t, ← mul_smul, map_mul, hτ]
    rw [mul_left_comm, Int.units_mul_self, mul_one]
  simp only [ContinuousAlternatingMap.smul_apply, edgeWedge_apply, Function.comp_apply]
  simp_rw [hs]
  rw [← Finset.smul_sum, show (∑ σ, t (σ * τ)) = ∑ σ, t σ from Equiv.sum_comp (Equiv.mulRight τ) t,
    mul_smul_comm]
theorem edgeWedge_zero_of_repeat {η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ}
    {i j : Fin k} (hij : i ≠ j) (he : η i = η j) : edgeWedge η = 0 := by
  have hperm : η ∘ Equiv.swap i j = η := by
    funext l
    by_cases hi : l = i
    · subst l; simpa using he.symm
    by_cases hj : l = j
    · subst l; simpa using he
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := edgeWedge_relabel η (Equiv.swap i j)
  rw [hperm, Perm.sign_swap hij] at h
  ext v
  have hv := congrArg (fun w : P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ ↦ w v) h
  simpa using (neg_eq_self.mp (show -edgeWedge η v = edgeWedge η v by simpa using hv.symm))
theorem pullback_through_lower_dimension {ι : Type*} [Fintype ι] [FiniteDimensional ℝ Q]
    {g : P → Q} {f : Q → T} {p : P} (hg : DifferentiableAt ℝ g p)
    (hf : DifferentiableAt ℝ f (g p)) (hd : Module.finrank ℝ Q < Fintype.card ι)
    (ω : T [⋀^ι]→L[ℝ] ℝ) :
    ω.compContinuousLinearMap (fderiv ℝ (f ∘ g) p) = 0 := by
  rw [fderiv_comp p hf hg]
  ext v
  exact (ω.compContinuousLinearMap (fderiv ℝ f (g p))).toAlternatingMap.map_linearDependent
    (fun i ↦ fderiv ℝ g p (v i)) (fun h ↦ hd.not_ge h.fintype_card_le_finrank)
variable {v e : ℕ}
def edgeDirections (a b : Fin e → Fin (v + 1)) (x : Fin (v + 1) → (V 4)) : Fin e → (V 4) :=
  fun i ↦ NormedSpace.normalize (x (b i) - x (a i))
def relativePositions (x : Fin (v + 1) → (V 4)) : Fin v → (V 4) := fun j ↦ x j.succ - x 0
private theorem anchor_apply (x : Fin (v + 1) → (V 4)) (j : Fin (v + 1)) :
    Fin.cons (α := fun _ ↦ (V 4)) 0 (relativePositions x) j = x j - x 0 := by
  cases j using Fin.cases with
  | zero => simp
  | succ j => rfl
theorem edgeDirections_anchor (a b : Fin e → Fin (v + 1)) (x : Fin (v + 1) → (V 4)) :
    edgeDirections a b (Fin.cons (α := fun _ ↦ (V 4)) 0 (relativePositions x)) = edgeDirections a b x := by
  ext1 i
  simp [edgeDirections, anchor_apply]
private theorem differentiableAt_anchorEval {z : Fin v → (V 4)} (j : Fin (v + 1)) :
    DifferentiableAt ℝ (fun y : Fin v → (V 4) ↦ Fin.cons (α := fun _ ↦ (V 4)) 0 y j) z := by
  cases j using Fin.cases with
  | zero => exact differentiableAt_const _
  | succ i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin v ↦ (V 4)) i).differentiableAt
private theorem differentiableAt_normalize {z : (V 4)} (hz : z ≠ 0) :
    DifferentiableAt ℝ NormedSpace.normalize z :=
  (((contDiffAt_norm (n := ⊤) ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id).differentiableAt (by simp)
theorem pullback_edgeDirections_zero {ι : Type*} [Fintype ι]
    (a b : Fin e → Fin (v + 1)) {x : P → Fin (v + 1) → (V 4)} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p)
    (hsep : ∀ i, x p (a i) ≠ x p (b i))
    (hd : v * 4 < Fintype.card ι) (ω : (Fin e → (V 4)) [⋀^ι]→L[ℝ] ℝ) :
    ω.compContinuousLinearMap (fderiv ℝ (fun y ↦ edgeDirections a b (x y)) p) = 0 := by
  let g (y : P) := relativePositions (x y)
  let f (u : Fin v → (V 4)) := edgeDirections a b (Fin.cons (α := fun _ ↦ (V 4)) 0 u)
  have hg : DifferentiableAt ℝ g p := differentiableAt_pi.mpr fun j ↦ (hx j.succ).sub (hx 0)
  have hf : DifferentiableAt ℝ f (g p) := by
    apply differentiableAt_pi.mpr
    intro i
    apply DifferentiableAt.comp _ (differentiableAt_normalize ?_)
      ((differentiableAt_anchorEval (b i)).sub (differentiableAt_anchorEval (a i)))
    simp only [g, Pi.sub_apply, anchor_apply, sub_sub_sub_cancel_right, ne_eq, sub_eq_zero]
    exact (hsep i).symm
  have he : (f ∘ g) = fun y ↦ edgeDirections a b (x y) := funext fun y ↦ edgeDirections_anchor a b (x y)
  rw [← he]
  exact pullback_through_lower_dimension hg hf (by simpa [Module.finrank_pi_fintype] using hd) ω
open Submission.Lib.DiskAngular
def directionVolume (u : (V 4)) : (V 4) [⋀^Fin 3]→L[ℝ] ℝ :=
  (2 * Real.pi ^ 2)⁻¹ • fourVolume.curryLeft u
private theorem pullback_normalizedAngular {d : P → (V 4)} {p : P}
    (hd : DifferentiableAt ℝ d p) (hn : d p ≠ 0) :
    (normalizedAngular (d p)).compContinuousLinearMap (fderiv ℝ d p) =
    (directionVolume (NormedSpace.normalize (d p))).compContinuousLinearMap
      (fderiv ℝ (NormedSpace.normalize ∘ d) p) := by
  rw [fderiv_comp p (differentiableAt_normalize hn) hd]
  rfl
def internalEdgeForm (a b : Fin e → Fin (v + 1)) (x : P → Fin (v + 1) → (V 4))
    (p : P) (i : Fin e) : P [⋀^Fin 3]→L[ℝ] ℝ :=
  (normalizedAngular (x p (b i) - x p (a i))).compContinuousLinearMap
    (fderiv ℝ (fun y ↦ x y (b i) - x y (a i)) p)
theorem internalEdgeWedge_zero (a b : Fin e → Fin (v + 1)) {x : P → Fin (v + 1) → (V 4)} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p) (hsep : ∀ i, x p (a i) ≠ x p (b i))
    (hd : v * 4 < e * 3) : edgeWedge (internalEdgeForm a b x p) = 0 := by
  let F (y : P) := edgeDirections a b (x y)
  let L (i : Fin e) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e ↦ (V 4)) i
  let ω (i : Fin e) := (directionVolume (F p i)).compContinuousLinearMap (L i)
  have hF : DifferentiableAt ℝ F p := by
    apply differentiableAt_pi.mpr
    exact fun i ↦ (differentiableAt_normalize (sub_ne_zero.mpr (hsep i).symm)).comp p
      ((hx (b i)).sub (hx (a i)))
  have he : internalEdgeForm a b x p = fun i ↦ (ω i).compContinuousLinearMap (fderiv ℝ F p) := by
    funext i
    have heval : NormedSpace.normalize ∘ (fun y ↦ x y (b i) - x y (a i)) = (L i) ∘ F := rfl
    rw [internalEdgeForm, pullback_normalizedAngular ((hx (b i)).fun_sub (hx (a i)))
      (sub_ne_zero.mpr (hsep i).symm), heval, fderiv_comp p (L i).differentiableAt hF, (L i).fderiv]
    rfl
  rw [he, edgeWedge_pullback]
  exact pullback_edgeDirections_zero a b hx hsep (by simpa using hd) (edgeWedge ω)
theorem tripleCollision_internal (a b : Fin 3 → Fin 3) {x : P → Fin 3 → (V 4)} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p) (hsep : ∀ i, x p (a i) ≠ x p (b i)) :
    edgeWedge (internalEdgeForm a b x p) = 0 :=
  internalEdgeWedge_zero a b hx hsep (by decide)
theorem totalCollision_internal (a b : Fin 6 → Fin 4) {x : P → Fin 4 → (V 4)} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p) (hsep : ∀ i, x p (a i) ≠ x p (b i)) :
    edgeWedge (internalEdgeForm a b x p) = 0 :=
  internalEdgeWedge_zero a b hx hsep (by decide)
open Submission.Lib.TetrahedronGraphs
theorem properCollision_tetrahedron {Y : Type*} (cluster : Fin 4 → Y) {a b z : Fin 4}
    (hab : a ≠ b) (hsame : cluster a = cluster b) (hout : cluster a ≠ cluster z)
    (η : Edge 4 → P [⋀^Fin 3]→L[ℝ] ℝ) (external : Sym2 Y → P [⋀^Fin 3]→L[ℝ] ℝ)
    (hcross : ∀ e : Edge 4, ¬ (e.val.map cluster).IsDiag → η e = external (e.val.map cluster)) :
    edgeWedge (η ∘ ordering) = 0 := by
  let e₁ : Edge 4 := ⟨s(a, z), fun h ↦ hout (congrArg cluster (Sym2.mk_isDiag_iff.mp h))⟩
  let e₂ : Edge 4 := ⟨s(b, z), fun h ↦ hout (hsame.trans (congrArg cluster (Sym2.mk_isDiag_iff.mp h)))⟩
  have h₁ : ¬ (e₁.val.map cluster).IsDiag := fun h ↦ hout (Sym2.mk_isDiag_iff.mp h)
  have h₂ : ¬ (e₂.val.map cluster).IsDiag := fun h ↦ hout (hsame.trans (Sym2.mk_isDiag_iff.mp h))
  have he : e₁ ≠ e₂ := fun h ↦ hab (Sym2.congr_left.mp (congrArg Subtype.val h))
  apply edgeWedge_zero_of_repeat (i := ordering.symm e₁) (j := ordering.symm e₂)
    (fun h ↦ he (ordering.symm.injective h))
  simp only [Function.comp_apply, apply_symm_apply]
  rw [hcross e₁ h₁, hcross e₂ h₂]
  change external s(cluster a, cluster z) = external s(cluster b, cluster z)
  rw [hsame]
end
end Submission.Lib.DiskGraphForms
end
section
namespace Submission.Lib.TetrahedronIntegral
open NormedSpace MeasureTheory
open scoped ContDiff
noncomputable section
abbrev E := FixedDisk.V 4
abbrev Base := ℝ × ℝ
abbrev PairChart := Base × (E × E)
abbrev PolarChart := Base × E × ℝ × E
abbrev ThreeForm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X → X [⋀^Fin 3]→L[ℝ] ℝ
def square : Set Base := Set.Icc 0 1 ×ˢ Set.Icc 0 1
abbrev LoopGroup := FundamentalGroup (FramedDisk.Space 4) (FramedDisk.basepoint 4)
structure SmoothLoop where
  path : Path (FramedDisk.basepoint 4) (FramedDisk.basepoint 4)
  motion : ℝ × E → E
  frame : Base × E → E →L[ℝ] E
  smooth_motion : ContDiff ℝ ∞ motion
  smooth_frame : ContDiff ℝ ∞ frame
  motion_eq : ∀ (t : unitInterval) (x : E),
    motion (t, x) = FixedDisk.eval (path t).val.1.val x
  frame_eq : ∀ (s t : unitInterval) (x : ↥(FixedDisk.ball 4)),
    frame ((s, t), x) = ((path t).val.2 (s, x)).val
  collar : ∃ r < (1 : ℝ), ∀ q ∈ square, ∀ x : E, r < ‖x‖ →
    motion (q.2, x) = x ∧ frame (q, x) = ContinuousLinearMap.id ℝ E
def SmoothLoop.loopClass (p : SmoothLoop) : LoopGroup :=
  FundamentalGroup.fromPath ⟦p.path⟧
def pull {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (η : ThreeForm Y) : ThreeForm X :=
  fun x ↦ (η (f x)).compContinuousLinearMap (fderiv ℝ f x)
def interior (η : ThreeForm PolarChart) : ThreeForm PairChart :=
  pull (fun z : PairChart ↦
    let d := z.2.2 - z.2.1
    (z.1, z.2.1, ‖d‖, normalize d)) η
def SideTrace (η : ThreeForm PolarChart) (side : ℝ → Base) (g : ℝ × E → E) : Prop :=
  ∀ z : ℝ × (E × E), z.1 ∈ Set.Icc 0 1 → z.2.1 ≠ z.2.2 →
    pull (fun w : ℝ × (E × E) ↦ (side w.1, w.2)) (interior η) z =
      pull (fun w : ℝ × (E × E) ↦ g (w.1, w.2.2) - g (w.1, w.2.1))
        DiskAngular.normalizedAngular z
def exteriorDifference (p : SmoothLoop) (z : PairChart) : E :=
  let chart (x : E) := x + z.1.1 • (p.motion (z.1.2, x) - x)
  chart z.2.2 - chart z.2.1
structure Propagator (p : SmoothLoop) where
  form : ThreeForm PolarChart
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 →
    ContDiffAt ℝ ∞ form z
  closed : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → extDeriv (interior form) z = 0
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1, w.2.swap)) (interior form) z = interior form z
  collision : ∀ z : PairChart, z.1 ∈ square → z.2.2 ≠ 0 →
    pull (fun w : PairChart ↦ (w.1, w.2.1, 0, normalize w.2.2)) form z =
      pull (fun w : PairChart ↦ p.frame (w.1, w.2.1) w.2.2) DiskAngular.normalizedAngular z
  exterior : ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior form z = pull (exteriorDifference p) DiskAngular.normalizedAngular z
  bottom : SideTrace form (fun t ↦ (0, t)) Prod.snd
  top : SideTrace form (fun t ↦ (1, t)) p.motion
  left : SideTrace form (fun s ↦ (s, 0)) Prod.snd
  right : SideTrace form (fun s ↦ (s, 1)) Prod.snd
abbrev Total := EuclideanSpace ℝ (Fin 18)
def parameter (z : Total) : Base := (z 0, z 1)
def vertex (z : Total) (i : Fin 4) : E :=
  WithLp.toLp 2 fun j : Fin 4 ↦ z ⟨2 + 4 * i.val + j.val, by omega⟩
def edgeProjection (e : Fin 6) (z : Total) : PairChart :=
  (parameter z, vertex z (![0, 0, 0, 1, 1, 2] e), vertex z (![1, 2, 3, 2, 3, 3] e))
def configurations : Set Total :=
  {z | parameter z ∈ square ∧ Function.Injective (vertex z)}
def density (η : ThreeForm PolarChart) (z : Total) : ℝ :=
  DiskGraphForms.edgeWedge (fun e : Fin 6 ↦ pull (edgeProjection e) (interior η) z)
    (fun i : Fin 6 × Fin 3 ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i))
def Propagator.integral {p : SmoothLoop} (w : Propagator p) : ℝ :=
  ∫ z in configurations, density w.form z
end
end Submission.Lib.TetrahedronIntegral
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision
open Set MeasureTheory NormedSpace
open scoped Manifold ContDiff NNReal
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def secant (f : E → F) (x : E) (r : ℝ) (u : E) : F :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + (t * r) • u) u
theorem secant_zero [CompleteSpace F] (f : E → F) (x u : E) :
    secant f x 0 u = fderiv ℝ f x u := by simp [secant]
theorem smul_secant [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (x : E) (r : ℝ) (u : E) :
    r • secant f x r u = f (x + r • u) - f x := by
  let v := r • u
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ ↦ f (x + s • v))
      (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hc : Continuous (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v) :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
    (hc.intervalIntegrable 0 1)
  simpa [v, secant, smul_smul] using h
theorem contDiff_secant {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → E → F} (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun z : P × E × ℝ × E ↦ secant (f z.1) z.2.1 z.2.2.1 z.2.2.2) := by
  apply ContDiff.parametric_intervalIntegral (n := ⊤) (a := 0) (b := 1) (μ := volume)
    (f := fun z : (P × E × ℝ × E) × ℝ ↦
      fderiv ℝ (f z.1.1) (z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2) z.1.2.2.2)
  change ContDiff ℝ ∞ (fun z : (P × E × ℝ × E) × ℝ ↦
    fderiv ℝ (f z.1.1) (z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2) z.1.2.2.2)
  apply ContDiff.fderiv_apply (f := fun z : (P × E × ℝ × E) × ℝ ↦ f z.1.1)
    (m := ∞) (n := ∞)
  · exact hf.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ((P × E × ℝ × E) × ℝ) × E ↦
      (z.1.1.1, z.2)))
  all_goals first | fun_prop | simp
theorem continuous_secant {P : Type*} [TopologicalSpace P] {f : P → E → F}
    (hf : Continuous (fun z : P × E ↦ fderiv ℝ (f z.1) z.2)) :
    Continuous (fun z : P × E × ℝ × E ↦ secant (f z.1) z.2.1 z.2.2.1 z.2.2.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : (P × E × ℝ × E) × ℝ ↦
    fderiv ℝ (f z.1.1) (z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2) z.1.2.2.2)
  apply Continuous.clm_apply _ (by fun_prop)
  exact hf.comp (by fun_prop : Continuous (fun z : (P × E × ℝ × E) × ℝ ↦
    (z.1.1, z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2)))
abbrev Pair (E : Type*) [NormedAddCommGroup E] := E × ℝ≥0 × Metric.sphere (0 : E) 1
def blowDown (z : Pair E) : E × E := (z.1, z.1 + (z.2.1 : ℝ) • (z.2.2 : E))
theorem continuous_blowDown : Continuous (blowDown (E := E)) := by
  unfold blowDown
  fun_prop
def ofDistinct (x y : E) (h : x ≠ y) : Pair E :=
  (x, ‖y - x‖₊, ⟨normalize (y - x), by
    simpa [Metric.mem_sphere] using norm_normalize (sub_ne_zero.mpr h.symm)⟩)
theorem blowDown_ofDistinct (x y : E) (h : x ≠ y) :
    blowDown (ofDistinct x y h) = (x, y) := by
  simp [blowDown, ofDistinct]
theorem ne_blowDown_of_radius_ne_zero {z : Pair E} (h : z.2.1 ≠ 0) :
    (blowDown z).1 ≠ (blowDown z).2 := by
  intro he
  have hs : (z.2.1 : ℝ) • (z.2.2 : E) = 0 := by simpa [blowDown] using he.symm
  exact (smul_ne_zero (NNReal.coe_ne_zero.mpr h) (ne_zero_of_mem_unit_sphere z.2.2)) hs
theorem ofDistinct_blowDown {z : Pair E} (h : z.2.1 ≠ 0) :
    ofDistinct (blowDown z).1 (blowDown z).2 (ne_blowDown_of_radius_ne_zero h) = z := by
  rcases z with ⟨x, r, u⟩
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero h)
  dsimp [blowDown, ofDistinct]
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · apply NNReal.eq
    simp [norm_smul, abs_of_pos hr]
  · apply Subtype.ext
    simp [normalize_smul_of_pos hr, normalize_eq_self_of_norm_eq_one]
theorem ext_ofDistinct {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : Pair E → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y (hne : x ≠ y), f (ofDistinct x y hne) = g (ofDistinct x y hne)) : f = g := by
  funext ⟨x, r, u⟩
  let c (s : ℝ≥0) : Pair E := (x, s, u)
  have hc : Continuous c := by dsimp [c]; fun_prop
  apply congrFun (a := r)
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ≥0)) (hf.comp hc) (hg.comp hc)
  intro s hs
  let z := c s
  have hs' : z.2.1 ≠ 0 := hs
  change f z = g z
  rw [← ofDistinct_blowDown hs']
  apply h
def swap (z : Pair E) : Pair E :=
  ((blowDown z).2, z.2.1, ⟨-(z.2.2 : E), by simp⟩)
theorem continuous_swap : Continuous (swap (E := E)) :=
  continuous_blowDown.snd.prodMk (continuous_snd.fst.prodMk
    ((continuous_subtype_val.comp continuous_snd.snd).neg.subtype_mk _))
theorem swap_ofDistinct (x y : E) (h : x ≠ y) :
    swap (ofDistinct x y h) = ofDistinct y x h.symm := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg Prod.snd (blowDown_ofDistinct x y h)
  · change ‖y - x‖₊ = ‖x - y‖₊
    exact NNReal.eq (norm_sub_rev _ _)
  · apply Subtype.ext
    change -normalize (y - x) = normalize (x - y)
    rw [← normalize_neg, neg_sub]
theorem swap_involutive : Function.Involutive (swap (E := E)) := by
  have h : (swap ∘ swap : Pair E → Pair E) = id := by
    apply ext_ofDistinct (continuous_swap.comp continuous_swap) continuous_id
    intro x y h
    simp [swap_ofDistinct]
  exact congrFun h
variable [CompleteSpace E]
theorem secant_ne_zero (e : E ≃ₘ[ℝ] E) (x : E) (r : ℝ) {u : E} (hu : u ≠ 0) :
    secant e x r u ≠ 0 := by
  by_cases hr : r = 0
  · subst r
    rw [secant_zero, ← show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x = fderiv ℝ e x from mfderiv_eq_fderiv]
    obtain ⟨A, hA⟩ := e.isInvertible_mfderiv (x := x) (by simp)
    rw [← hA]
    intro hz
    exact hu (A.injective (hz.trans A.map_zero.symm))
  · intro hs
    have h := smul_secant (e.contMDiff.contDiff.of_le (by simp)) x r u
    rw [hs, smul_zero] at h
    have hx := e.injective (sub_eq_zero.mp h.symm)
    exact smul_ne_zero hr hu (by simpa using hx)
def lift (e : E ≃ₘ[ℝ] E) (z : Pair E) : Pair E :=
  let w := secant e z.1 z.2.1 z.2.2
  (e z.1, z.2.1 * ‖w‖₊, ⟨normalize w, by
    simpa [Metric.mem_sphere] using norm_normalize
      (secant_ne_zero e z.1 (z.2.1 : ℝ) (ne_zero_of_mem_unit_sphere z.2.2))⟩)
theorem continuous_lift_family {P : Type*} [TopologicalSpace P] (e : P → E ≃ₘ[ℝ] E)
    (he : Continuous (fun z : P × E ↦ e z.1 z.2))
    (hD : Continuous (fun z : P × E ↦ fderiv ℝ (e z.1) z.2)) :
    Continuous (fun z : P × Pair E ↦ lift (e z.1) z.2) := by
  let w (z : P × Pair E) := secant (e z.1) z.2.1 (z.2.2.1 : ℝ) (z.2.2.2 : E)
  have hcoords : Continuous (fun z : P × Pair E ↦
      (z.1, z.2.1, (z.2.2.1 : ℝ), (z.2.2.2 : E))) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((NNReal.continuous_coe.comp continuous_snd.snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd.snd)))
  have hw := (continuous_secant (f := fun p ↦ (e p : E → E)) hD).comp hcoords
  change Continuous w at hw
  have hne (z : P × Pair E) : w z ≠ 0 :=
    secant_ne_zero _ _ _ (ne_zero_of_mem_unit_sphere _)
  apply Continuous.prodMk
  · exact he.comp (by fun_prop : Continuous (fun z : P × Pair E ↦ (z.1, z.2.1)))
  apply Continuous.prodMk
  · exact (by fun_prop : Continuous (fun z : P × Pair E ↦ z.2.2.1)).mul hw.nnnorm
  apply Continuous.subtype_mk
  exact (hw.norm.inv₀ (fun z ↦ norm_ne_zero_iff.mpr (hne z))).smul hw
theorem continuous_lift (e : E ≃ₘ[ℝ] E) : Continuous (lift e) := by
  let c (_ : E) := e
  have hc := continuous_lift_family c (e.continuous.comp continuous_snd)
    ((e.contMDiff.contDiff.continuous_fderiv (by simp)).comp continuous_snd)
  exact hc.comp (continuous_const (y := (0 : E)) |>.prodMk continuous_id)
theorem blowDown_lift (e : E ≃ₘ[ℝ] E) (z : Pair E) :
    blowDown (lift e z) = Prod.map e e (blowDown z) := by
  refine Prod.ext ?_ ?_
  · rfl
  change e z.1 + (((z.2.1 : ℝ) * ‖secant e z.1 z.2.1 z.2.2‖) •
    normalize (secant e z.1 z.2.1 z.2.2)) = e (z.1 + (z.2.1 : ℝ) • (z.2.2 : E))
  rw [mul_smul, norm_smul_normalize, smul_secant (e.contMDiff.contDiff.of_le (by simp))]
  abel
theorem lift_ofDistinct (e : E ≃ₘ[ℝ] E) (x y : E) (h : x ≠ y) :
    lift e (ofDistinct x y h) = ofDistinct (e x) (e y) (e.injective.ne h) := by
  let z := lift e (ofDistinct x y h)
  have hdown : blowDown z = (e x, e y) := by simp [z, blowDown_lift, blowDown_ofDistinct]
  have hr : z.2.1 ≠ 0 := by
    intro hz
    have hxy : (blowDown z).1 = (blowDown z).2 := by simp [blowDown, hz]
    rw [hdown] at hxy
    exact h (e.injective hxy)
  change z = _
  rw [← ofDistinct_blowDown hr]
  congr 1
  simp [hdown]
theorem lift_refl :
    lift (Diffeomorph.refl 𝓘(ℝ, E) E ∞) = id := by
  apply ext_ofDistinct (continuous_lift _) continuous_id
  intro x y h
  rw [lift_ofDistinct]
  rfl
theorem lift_trans (e g : E ≃ₘ[ℝ] E) : lift (e.trans g) = lift g ∘ lift e := by
  apply ext_ofDistinct (continuous_lift _) ((continuous_lift g).comp (continuous_lift e))
  intro x y h
  simp [lift_ofDistinct]
theorem lift_swap (e : E ≃ₘ[ℝ] E) : lift e ∘ swap = swap ∘ lift e := by
  apply ext_ofDistinct ((continuous_lift e).comp continuous_swap)
    (continuous_swap.comp (continuous_lift e))
  intro x y h
  simp [lift_ofDistinct, swap_ofDistinct]
def liftHomeomorph (e : E ≃ₘ[ℝ] E) : Pair E ≃ₜ Pair E where
  toFun := lift e
  invFun := lift e.symm
  left_inv z := by
    change (lift e.symm ∘ lift e) z = z
    rw [← lift_trans]
    have he : e.trans e.symm = Diffeomorph.refl 𝓘(ℝ, E) E ∞ := by ext x; simp
    rw [he, lift_refl]
    rfl
  right_inv z := by
    change (lift e ∘ lift e.symm) z = z
    rw [← lift_trans]
    have he : e.symm.trans e = Diffeomorph.refl 𝓘(ℝ, E) E ∞ := by ext x; simp
    rw [he, lift_refl]
    rfl
  continuous_toFun := continuous_lift e
  continuous_invFun := continuous_lift e.symm
theorem lift_collision (e : E ≃ₘ[ℝ] E) (x : E) (u : Metric.sphere (0 : E) 1) :
    ((lift e (x, 0, u)).2.2 : E) = normalize (fderiv ℝ e x u) := by
  simp [lift, secant_zero]
theorem contDiffAt_lift_coordinates {P H : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : P → H ≃ₘ[ℝ] H) (he : ContDiff ℝ ∞ (fun z : P × H ↦ e z.1 z.2))
    (z : P × H × ℝ × H) (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun b : P × H × ℝ × H ↦
      let w := secant (e b.1) b.2.1 b.2.2.1 b.2.2.2
      (e b.1 b.2.1, b.2.2.1 * ‖w‖, normalize w)) z := by
  let w (b : P × H × ℝ × H) := secant (e b.1) b.2.1 b.2.2.1 b.2.2.2
  have hw : ContDiffAt ℝ ∞ w z := (contDiff_secant (f := fun p ↦ (e p : H → H)) he).contDiffAt
  have hn : w z ≠ 0 := secant_ne_zero _ _ _ hu
  have hnorm := hw.norm ℝ hn
  refine ((he.comp (by fun_prop : ContDiff ℝ ∞ (fun b : P × H × ℝ × H ↦
    (b.1, b.2.1)))).contDiffAt).prodMk ?_
  exact ((by fun_prop : ContDiffAt ℝ ∞ (fun b : P × H × ℝ × H ↦ b.2.2.1) z).mul hnorm).prodMk
    ((hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hw)
open Submission.Lib.FixedDisk
def representative {n : ℕ} (g : Space n) : V n ≃ₘ[ℝ] V n := g.property.choose
theorem representative_apply {n : ℕ} (g : Space n) (x : V n) :
    representative g x = eval g x := g.property.choose_spec x
theorem continuous_disk_eval {n : ℕ} : Continuous (fun z : Space n × V n ↦ eval z.1 z.2) := by
  change Continuous (fun z : Space n × V n ↦ z.2 + z.1.val z.2)
  exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)
theorem continuous_disk_fderiv {n : ℕ} :
    Continuous (fun z : Space n × V n ↦ fderiv ℝ (eval z.1) z.2) := by
  let L := ContDiffMapSupportedIn.fderivCLM (E := V n) (F := V n) (K := ball n) ℝ ⊤ ⊤
  have hL : Continuous (fun z : Space n × V n ↦ (L z.1.val) z.2) :=
    ((L.continuous.comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd)
  convert (continuous_const (y := ContinuousLinearMap.id ℝ (V n))).add hL using 1
  funext z
  change fderiv ℝ (id + (z.1.val : V n → V n)) z.2 = _
  rw [fderiv_add (differentiableAt_id) (z.1.val.contDiff.differentiable (by simp) _), fderiv_id]
  simp [L]
theorem continuous_disk_lift {n : ℕ} :
    Continuous (fun z : Space n × Pair (V n) ↦ lift (representative z.1) z.2) := by
  apply continuous_lift_family
  · simpa only [representative_apply] using continuous_disk_eval (n := n)
  · have he (g : Space n) : (representative g : V n → V n) = eval g := funext (representative_apply g)
    simpa only [he] using continuous_disk_fderiv (n := n)
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothDirections
open Set Filter Topology NormedSpace
open Submission.Lib
open Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision
open scoped ContDiff Manifold unitInterval NNReal
noncomputable section
def spatial (p : SmoothLoop) (t : ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (fun y ↦ p.motion (t,y)) x
theorem contDiff_spatial (p : SmoothLoop) : ContDiff ℝ ∞ (fun z : ℝ × E ↦ spatial p z.1 z.2) := by
  apply ContDiff.fderiv (f := fun z : ℝ × E ↦ fun x ↦ p.motion (z.1, x)) (m := ∞)
  · exact p.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × E) × E ↦ (z.1.1, z.2)))
  · exact contDiff_snd
  · simp
private def diffeo (p : SmoothLoop) (t : I) := representative (p.path t).val.1.val
private theorem motion_eq_diffeo (p : SmoothLoop) (t : I) :
    (fun x ↦ p.motion (t,x)) = (diffeo p t : E → E) := by
  funext x
  exact (p.motion_eq t x).trans (representative_apply _ _).symm
theorem spatial_invertible (p : SmoothLoop) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E) :
    (spatial p t x).IsInvertible := by
  let τ : I := ⟨t,ht⟩
  change (fderiv ℝ (fun x ↦ p.motion (τ,x)) x).IsInvertible
  rw [motion_eq_diffeo p τ, ← show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (diffeo p τ) x =
    fderiv ℝ (diffeo p τ) x from mfderiv_eq_fderiv]
  exact (diffeo p τ).isInvertible_mfderiv (by simp)
private theorem norm_gt_one_of_outside {x : E} (hx : x ∉ FixedDisk.ball 4) : 1 < ‖x‖ := by
  change x ∉ Metric.closedBall (0 : E) 1 at hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hx
theorem frame_bijective (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x : E) :
    Function.Bijective (p.frame (q,x)) := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let s : I := ⟨q.1,hq.1⟩
    let t : I := ⟨q.2,hq.2⟩
    let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    change Function.Bijective (p.frame (((s : ℝ), (t : ℝ)),y.val))
    rw [p.frame_eq s t y]
    exact ((p.path t).val.2 (s,y)).property
  · obtain ⟨r, hr, hc⟩ := p.collar
    rw [(hc q hq x (hr.trans (norm_gt_one_of_outside hx))).2]
    exact Function.bijective_id
private theorem spatial_outside (p : SmoothLoop) (t : I) {x : E} (hx : x ∉ FixedDisk.ball 4) :
    spatial p t x = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r, hr, hc⟩ := p.collar
  have he : (fun y ↦ p.motion (t,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
      (hr.trans (norm_gt_one_of_outside hx))] with y hy
    exact (hc (0,t) ⟨by simp, t.property⟩ y hy).1
  exact he.fderiv_eq.trans (fderiv_id : fderiv ℝ id x = _)
theorem frame_zero (p : SmoothLoop) (t : I) (x : E) :
    p.frame ((0,t),x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    have h := p.frame_eq 0 t y
    rw [(p.path t).property.1] at h
    exact h
  · obtain ⟨r, hr, hc⟩ := p.collar
    exact (hc (0,t) ⟨by simp, t.property⟩ x (hr.trans (norm_gt_one_of_outside hx))).2
theorem frame_one (p : SmoothLoop) (t : I) (x : E) : p.frame ((1,t),x) = spatial p t x := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    have h := p.frame_eq 1 t y
    rw [(p.path t).property.2.1] at h
    have hm : (fun u ↦ p.motion (t,u)) = FixedDisk.eval (p.path t).val.1.val := funext (p.motion_eq t)
    change p.frame ((1,t),x) = fderiv ℝ (FixedDisk.eval (p.path t).val.1.val) x at h
    rw [spatial, hm]
    exact h
  · obtain ⟨r, hr, hc⟩ := p.collar
    exact ((hc (1,t) ⟨by simp, t.property⟩ x (hr.trans (norm_gt_one_of_outside hx))).2).trans
      (spatial_outside p t hx).symm
theorem motion_ends (p : SmoothLoop) (t : I) (ht : t = 0 ∨ t = 1) :
    (fun x ↦ p.motion (t,x)) = id := by
  funext x
  rw [p.motion_eq]
  rcases ht with rfl | rfl
  · rw [p.path.source]
    exact add_zero x
  · rw [p.path.target]
    exact add_zero x
theorem frame_ends (p : SmoothLoop) (s t : I) (ht : t = 0 ∨ t = 1) (x : E) :
    p.frame ((s,t),x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    have h := p.frame_eq s t y
    rcases ht with rfl | rfl
    · rw [p.path.source] at h
      exact h
    · rw [p.path.target] at h
      exact h
  · obtain ⟨r, hr, hc⟩ := p.collar
    exact (hc (s,t) ⟨s.property, t.property⟩ x (hr.trans (norm_gt_one_of_outside hx))).2
def directionVector (p : SmoothLoop) (s t : ℝ) (m : E) (r : ℝ) (u : E) : E :=
  p.frame ((s,t),m) ((spatial p t m).inverse
    (secant (fun x ↦ p.motion (t,x)) (m - ((s*r)/2) • u) (s*r) u))
theorem contDiffAt_directionVector (p : SmoothLoop) (z : PolarChart) (ht : z.1.2 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (fun q : PolarChart ↦
      directionVector p q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) z := by
  let M (q : PolarChart) := (q.1.2, q.2.1)
  have hM : ContDiff ℝ ∞ M := by dsimp [M]; fun_prop
  have hD := (contDiff_spatial p).comp hM
  have hinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (spatial p z.1.2 z.2.1) := (spatial_invertible p ht z.2.1).contDiffAt_map_inverse
  have hi : ContDiffAt ℝ ∞ (fun q : PolarChart ↦ (spatial p q.1.2 q.2.1).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) (f := fun q : PolarChart ↦ spatial p q.1.2 q.2.1)
      z hinv hD.contDiffAt
  have hsec := contDiff_secant (f := fun t y ↦ p.motion (t,y)) p.smooth_motion
  have hcoord : ContDiff ℝ ∞ (fun q : PolarChart ↦
      (q.1.2, q.2.1 - ((q.1.1 * q.2.2.1) / 2) • q.2.2.2, q.1.1 * q.2.2.1, q.2.2.2)) := by
    fun_prop
  have hframe := p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun q : PolarChart ↦ (q.1,q.2.1)))
  exact hframe.contDiffAt.clm_apply (hi.clm_apply (hsec.comp hcoord).contDiffAt)
theorem directionVector_ne_zero (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    (m : E) (r : ℝ) {u : E} (hu : u ≠ 0) : directionVector p q.1 q.2 m r u ≠ 0 := by
  let t : I := ⟨q.2,hq.2⟩
  have hn : secant (fun x ↦ p.motion (q.2,x)) (m - ((q.1*r)/2) • u) (q.1*r) u ≠ 0 := by
    rw [show (fun x ↦ p.motion (q.2,x)) = (diffeo p t : E → E) from motion_eq_diffeo p t]
    exact secant_ne_zero _ _ _ hu
  intro h
  have hz := (frame_bijective p hq m).1 (h.trans (p.frame (q,m)).map_zero.symm)
  have hD := spatial_invertible p hq.2 m
  exact hn (by rw [← hD.self_apply_inverse (secant _ _ _ _), hz, map_zero])
theorem directionVector_collision (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x u : E) :
    directionVector p q.1 q.2 x 0 u = p.frame (q,x) u := by
  simp only [directionVector, mul_zero, zero_div, zero_smul, sub_zero, secant_zero]
  change p.frame (q,x) ((spatial p q.2 x).inverse (spatial p q.2 x u)) = _
  rw [(spatial_invertible p hq.2 x).inverse_apply_self]
theorem directionVector_bottom (p : SmoothLoop) (t : I) (x : E) (r : ℝ) (u : E) :
    directionVector p 0 t x r u = u := by
  simp only [directionVector, zero_mul, zero_div, zero_smul, sub_zero, secant_zero, frame_zero]
  exact (spatial_invertible p t.property x).inverse_apply_self u
theorem directionVector_top (p : SmoothLoop) (t : I) (x : E) (r : ℝ) (u : E) :
    directionVector p 1 t x r u = secant (fun x ↦ p.motion (t,x)) (x - (r/2) • u) r u := by
  rw [directionVector, frame_one, one_mul,
    (spatial_invertible p t.property x).self_apply_inverse]
theorem directionVector_ends (p : SmoothLoop) (s t : I) (ht : t = 0 ∨ t = 1)
    (x : E) (r : ℝ) (u : E) : directionVector p s t x r u = u := by
  simp only [directionVector, frame_ends p s t ht, spatial, motion_ends p t ht, fderiv_id,
    ContinuousLinearMap.inverse_id, secant, ContinuousLinearMap.id_apply, intervalIntegral.integral_const,
    sub_zero, one_smul]
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothDirections
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AngularPullback
open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open scoped ContDiff
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
theorem pull_comp {f : X → Y} {g : Y → Z} (η : ThreeForm Z) {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull f (pull g η) x = pull (g ∘ f) η x := by
  change (((η (g (f x))).compContinuousLinearMap (fderiv ℝ g (f x))).compContinuousLinearMap
    (fderiv ℝ f x)) = (η (g (f x))).compContinuousLinearMap (fderiv ℝ (g ∘ f) x)
  rw [fderiv_comp x hg hf]
  rfl
theorem contDiffAt_pull {f : X → Y} {η : ThreeForm Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hη : ContDiffAt ℝ ∞ η (f x)) :
    ContDiffAt ℝ ∞ (pull f η) x := by
  have hpoly : ContDiffAt ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (X →L[ℝ] Y) → (Y [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (X [⋀^Fin 3]→L[ℝ] ℝ)) (fderiv ℝ f x) :=
    (ContinuousAlternatingMap.analyticAt_compContinuousLinearMapCLM _).contDiffAt
  exact (hpoly.comp x (hf.fderiv_right (by simp))).clm_apply (hη.comp x hf)
theorem smooth_normalize {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize y :=
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
theorem smoothAt_normalizedAngular {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ∞ DiskAngular.normalizedAngular y :=
  (contDiffAt_const (c := (2 * Real.pi ^ 2)⁻¹)).smul (DiskAngular.smoothAt_angular hy)
theorem pull_angular_eq {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull f DiskAngular.normalizedAngular x =
      (DiskGraphForms.directionVolume (normalize (f x))).compContinuousLinearMap
        (fderiv ℝ (NormedSpace.normalize ∘ f) x) := by
  rw [fderiv_comp x ((smooth_normalize hn).differentiableAt (by simp)) hf]
  rfl
theorem extDeriv_pull_angular {f : X → E} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) :
    extDeriv (pull f DiskAngular.normalizedAngular) x = 0 := by
  have h := extDeriv_pullback ((smoothAt_normalizedAngular hn).differentiableAt (by simp)) hf (by simp)
  rw [DiskAngular.extDeriv_normalizedAngular hn] at h
  exact h.trans (by ext; rfl)
theorem pull_angular_eq_of_eqOn {f g : X → E} {x : X} {s : Set X}
    (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf₀ : f x ≠ 0) (hg₀ : g x ≠ 0)
    (he : EqOn (NormedSpace.normalize ∘ f) (NormedSpace.normalize ∘ g) s) :
    pull f DiskAngular.normalizedAngular x = pull g DiskAngular.normalizedAngular x := by
  have hd₁ := ((smooth_normalize hf₀).differentiableAt (by simp)).comp x hf
  have hd₂ := ((smooth_normalize hg₀).differentiableAt (by simp)).comp x hg
  have hD : fderiv ℝ (NormedSpace.normalize ∘ f) x = fderiv ℝ (NormedSpace.normalize ∘ g) x := by
    rw [← hd₁.fderivWithin hs, ← hd₂.fderivWithin hs]
    exact fderivWithin_congr' he hx
  rw [pull_angular_eq hf hf₀, pull_angular_eq hg hg₀, hD]
  exact congrArg (fun v ↦ (DiskGraphForms.directionVolume v).compContinuousLinearMap
    (fderiv ℝ (NormedSpace.normalize ∘ g) x)) (he hx)
theorem pull_angular_neg {f : X → E} {x : X} (hn : f x ≠ 0) :
    pull (fun y ↦ -f y) DiskAngular.normalizedAngular x = pull f DiskAngular.normalizedAngular x := by
  ext v
  change (2 * Real.pi ^ 2)⁻¹ • DiskAngular.angular (-(f x))
    (fun i ↦ fderiv ℝ (fun y ↦ -f y) x (v i)) = _
  rw [fderiv_fun_neg]
  exact congrArg (fun y : ℝ ↦ (2 * Real.pi ^ 2)⁻¹ • y)
    (DiskAngular.angular_antipodal hn (fun i ↦ fderiv ℝ f x (v i)))
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AngularPullback
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.LocalPropagator
open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothDirections
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AngularPullback
open scoped unitInterval ContDiff Manifold
noncomputable section
def polarCoords (z : PairChart) : PolarChart :=
  (z.1, z.2.1, ‖z.2.2 - z.2.1‖, normalize (z.2.2 - z.2.1))
theorem smooth_polarCoords {z : PairChart} (hz : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ polarCoords z := by
  have hd : ContDiff ℝ ∞ (fun z : PairChart ↦ z.2.2 - z.2.1) := by fun_prop
  have hn := sub_ne_zero.mpr hz.symm
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk
    ((hd.contDiffAt.norm ℝ hn).prodMk (ContDiffAt.comp (g := NormedSpace.normalize) (f := fun z : PairChart ↦ z.2.2 - z.2.1) z
      (smooth_normalize hn) hd.contDiffAt)))
def polarVector (p : SmoothLoop) (z : PolarChart) : E :=
  directionVector p z.1.1 z.1.2 (z.2.1 + (z.2.2.1 / 2) • z.2.2.2) z.2.2.1 z.2.2.2
theorem smooth_polarVector (p : SmoothLoop) {z : PolarChart} (ht : z.1.2 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (polarVector p) z := by
  let c (q : PolarChart) : PolarChart := (q.1, q.2.1 + (q.2.2.1 / 2) • q.2.2.2, q.2.2)
  have hc : ContDiff ℝ ∞ c := by dsimp [c]; fun_prop
  exact (contDiffAt_directionVector p (c z) ht).comp z hc.contDiffAt
theorem polarVector_ne_zero (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    polarVector p z ≠ 0 := directionVector_ne_zero p hq _ _ hu
def form (p : SmoothLoop) : ThreeForm PolarChart := pull (polarVector p) DiskAngular.normalizedAngular
theorem smooth_form (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (form p) z :=
  contDiffAt_pull (smooth_polarVector p hq.2) (smoothAt_normalizedAngular (polarVector_ne_zero p hq hu))
theorem closed_form (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    extDeriv (form p) z = 0 :=
  extDeriv_pull_angular (smooth_polarVector p hq.2) (polarVector_ne_zero p hq hu)
private theorem interior_direction_ne {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    (polarCoords z).2.2.2 ≠ 0 := fun h ↦ sub_ne_zero.mpr hz.symm ((normalize_eq_zero_iff _).mp h)
theorem closed_interior (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    extDeriv (interior (form p)) z = 0 := by
  have hf := smooth_polarCoords hz
  have hu := interior_direction_ne hz
  have h := extDeriv_pullback ((smooth_form p (z := polarCoords z) hq hu).differentiableAt (by simp))
    hf (by simp)
  rw [closed_form p hq hu] at h
  exact h.trans (by ext; rfl)
def pairVector (p : SmoothLoop) : PairChart → E := polarVector p ∘ polarCoords
theorem smooth_pairVector (p : SmoothLoop) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hz : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (pairVector p) z :=
  (smooth_polarVector p (z := polarCoords z) ht).comp z (smooth_polarCoords hz)
theorem pairVector_ne_zero (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    pairVector p z ≠ 0 := polarVector_ne_zero p hq (interior_direction_ne hz)
theorem interior_eq_pull (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    interior (form p) z = pull (pairVector p) DiskAngular.normalizedAngular z :=
  pull_comp _ ((smooth_polarCoords hz).differentiableAt (by simp))
    ((smooth_polarVector p (z := polarCoords z) hq.2).differentiableAt (by simp))
private theorem midpoint_normalize (x y : E) :
    x + (‖y-x‖ / 2) • normalize (y-x) = midpoint ℝ x y := by
  rw [show ‖y-x‖ / 2 = (2:ℝ)⁻¹ * ‖y-x‖ by ring, mul_smul, norm_smul_normalize,
    midpoint_eq_smul_add, invOf_eq_inv]
  module
theorem pairVector_eq (p : SmoothLoop) (z : PairChart) :
    pairVector p z = directionVector p z.1.1 z.1.2 (midpoint ℝ z.2.1 z.2.2)
      ‖z.2.2-z.2.1‖ (normalize (z.2.2-z.2.1)) := by
  change directionVector p _ _ (z.2.1 + (‖z.2.2 - z.2.1‖ / 2) • normalize (z.2.2-z.2.1)) _ _ = _
  rw [midpoint_normalize]
  rfl
private theorem secant_center_neg {f : E → E} (hf : ContDiff ℝ 1 f) (m u : E) (a : ℝ) :
    secant f (m - (a / 2) • (-u)) a (-u) = -secant f (m - (a / 2) • u) a u := by
  by_cases ha : a = 0
  · simp [ha, secant_zero]
  · have h : a • secant f (m - (a / 2) • (-u)) a (-u) = a • (-secant f (m - (a/2) • u) a u) := by
      rw [smul_neg a (secant f _ _ _), smul_secant hf, smul_secant hf, neg_sub,
        show m - (a/2) • (-u) + a • (-u) = m - (a/2) • u by module,
        show m - (a/2) • u + a • u = m - (a/2) • (-u) by module]
    simpa only [inv_smul_smul₀ ha] using congrArg (fun v : E ↦ a⁻¹ • v) h
theorem pairVector_swap (p : SmoothLoop) (z : PairChart) :
    pairVector p (z.1,z.2.swap) = -pairVector p z := by
  simp only [pairVector_eq, Prod.fst_swap, Prod.snd_swap]
  rw [midpoint_comm (R := ℝ) z.2.2 z.2.1, norm_sub_rev z.2.1 z.2.2,
    show normalize (z.2.1-z.2.2) = -normalize (z.2.2-z.2.1) by rw [← normalize_neg, neg_sub]]
  have hf : ContDiff ℝ 1 (fun x ↦ p.motion (z.1.2,x)) :=
    (p.smooth_motion.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  simp only [directionVector, secant_center_neg hf, map_neg]
theorem symmetric (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior (form p)) z = interior (form p) z := by
  let f (w : PairChart) := (w.1,w.2.swap)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun w : PairChart ↦ (w.1,w.2.2,w.2.1))
    fun_prop
  have he : interior (form p) (f z) = pull (pairVector p) DiskAngular.normalizedAngular (f z) :=
    interior_eq_pull p hq hz.symm
  have hc : pull f (interior (form p)) z = pull f (pull (pairVector p) DiskAngular.normalizedAngular) z :=
    congrArg (fun a ↦ ContinuousAlternatingMap.compContinuousLinearMap a (fderiv ℝ f z)) he
  rw [hc, pull_comp _ (hf.differentiable (by simp) z)
    ((smooth_pairVector p (z := f z) hq.2 hz.symm).differentiableAt (by simp)),
    show pairVector p ∘ f = fun w ↦ -pairVector p w from funext (pairVector_swap p),
    pull_angular_neg (pairVector_ne_zero p hq hz), interior_eq_pull p hq hz]
theorem normalize_apply_normalize (A : E →L[ℝ] E) (x : E) :
    normalize (A (normalize x)) = normalize (A x) := by
  by_cases hx : x = 0
  · simp [hx]
  · change normalize (A (‖x‖⁻¹ • x)) = _
    rw [map_smul, normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]
theorem collision (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1, w.2.1, 0, normalize w.2.2)) (form p) z =
      pull (fun w : PairChart ↦ p.frame (w.1, w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  let f (w : PairChart) : PolarChart := (w.1, w.2.1, 0, normalize w.2.2)
  have hf : ContDiffAt ℝ ∞ f z :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk (contDiffAt_const.prodMk
      (ContDiffAt.comp (g := NormedSpace.normalize) (f := fun w : PairChart ↦ w.2.2) z
        (smooth_normalize hu) (by fun_prop))))
  have hv := smooth_polarVector p (z := f z) hq.2
  change pull f (pull (polarVector p) DiskAngular.normalizedAngular) z = _
  rw [pull_comp _ (hf.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
  have hframe := (p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun w : PairChart ↦ (w.1,w.2.1)))).clm_apply
    (by fun_prop : ContDiff ℝ ∞ (fun w : PairChart ↦ w.2.2))
  apply pull_angular_eq_of_eqOn (s := square ×ˢ Set.univ)
    (((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod uniqueDiffOn_univ) z ⟨hq, trivial⟩)
    ⟨hq,trivial⟩ ((hv.comp z hf).differentiableAt (by simp)) (hframe.differentiable (by simp) z)
  · exact polarVector_ne_zero p hq ((normalize_eq_zero_iff _).not.mpr hu)
  · exact fun h ↦ hu ((frame_bijective p hq z.2.1).1 (h.trans (p.frame (z.1,z.2.1)).map_zero.symm))
  · intro w hw
    change normalize (directionVector p w.1.1 w.1.2 (w.2.1 + ((0:ℝ)/2) • normalize w.2.2)
      0 (normalize w.2.2)) = normalize (p.frame (w.1,w.2.1) w.2.2)
    rw [zero_div, zero_smul, add_zero, directionVector_collision p hw.1, normalize_apply_normalize]
private theorem sideTrace_of_directions (p : SmoothLoop) (side : ℝ → Base) (g : ℝ × E → E)
    (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (hsq : ∀ (t : I), side t ∈ square)
    (hi : ∀ (t : I), Function.Injective (fun x ↦ g (t,x)))
    (he : ∀ (t : I) (x y : E), normalize (pairVector p (side t,x,y)) =
      normalize (g (t,y) - g (t,x))) : SideTrace (form p) side g := by
  intro z hz hxy
  let t : I := ⟨z.1,hz⟩
  let f (w : ℝ × (E × E)) : PairChart := (side w.1, w.2)
  have hf : ContDiff ℝ ∞ f := (hs.comp contDiff_fst).prodMk contDiff_snd
  have hs' : (f z).1 ∈ square := hsq t
  have h := interior_eq_pull p (z := f z) hs' hxy
  have h₁ : pull f (interior (form p)) z = pull f (pull (pairVector p) DiskAngular.normalizedAngular) z :=
    congrArg (fun a ↦ ContinuousAlternatingMap.compContinuousLinearMap a (fderiv ℝ f z)) h
  change pull f (interior (form p)) z = _
  have hv := smooth_pairVector p (z := f z) hs'.2 hxy
  rw [h₁, pull_comp _ (hf.differentiable (by simp) z) (hv.differentiableAt (by simp))]
  have hd : ContDiff ℝ ∞ (fun w : ℝ × (E × E) ↦ g (w.1,w.2.2) - g (w.1,w.2.1)) :=
    (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ × (E × E) ↦ (w.1,w.2.2)))).sub
      (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ × (E × E) ↦ (w.1,w.2.1))))
  apply pull_angular_eq_of_eqOn (s := Icc (0:ℝ) 1 ×ˢ Set.univ)
    ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) z ⟨hz,trivial⟩) ⟨hz,trivial⟩
    ((hv.comp z hf.contDiffAt).differentiableAt (by simp)) (hd.differentiable (by simp) z)
    (pairVector_ne_zero p hs' hxy) (sub_ne_zero.mpr ((hi t).ne hxy.symm))
  intro w hw
  exact he ⟨w.1,hw.1⟩ w.2.1 w.2.2
theorem bottom (p : SmoothLoop) : SideTrace (form p) (fun t ↦ (0,t)) Prod.snd := by
  apply sideTrace_of_directions p _ _ (by fun_prop) contDiff_snd
    (fun t ↦ ⟨by simp, t.property⟩) (fun _ ↦ Function.injective_id)
  intro t x y
  simp only [pairVector_eq, directionVector_bottom, normalize_normalize]
theorem normalize_top (p : SmoothLoop) (t : I) (x y : E) :
    normalize (pairVector p ((1,t),x,y)) = normalize (p.motion (t,y) - p.motion (t,x)) := by
  rw [pairVector_eq]
  change normalize (directionVector p 1 t (midpoint ℝ x y) ‖y-x‖ (normalize (y-x))) = _
  rw [directionVector_top, ← midpoint_normalize x y, add_sub_cancel_right]
  by_cases h : x = y
  · simp [h, secant_zero]
  · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    have hsm := smul_secant (f := fun x ↦ p.motion (t,x))
      ((p.smooth_motion.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
      x ‖y-x‖ (normalize (y-x))
    rw [norm_smul_normalize, add_sub_cancel] at hsm
    simpa only [normalize_smul_of_pos hpos] using congrArg NormedSpace.normalize hsm
theorem top (p : SmoothLoop) : SideTrace (form p) (fun t ↦ (1,t)) p.motion := by
  apply sideTrace_of_directions p _ _ (by fun_prop) p.smooth_motion
    (fun t ↦ ⟨by simp, t.property⟩) _ (normalize_top p)
  intro t x y h
  apply (representative (p.path t).val.1.val).injective
  change representative (p.path t).val.1.val x = representative (p.path t).val.1.val y
  rw [representative_apply, representative_apply, ← p.motion_eq t, ← p.motion_eq t]
  exact h
private theorem verticalSide (p : SmoothLoop) (t : I) (ht : t = 0 ∨ t = 1) :
    SideTrace (form p) (fun s ↦ (s,t)) Prod.snd := by
  apply sideTrace_of_directions p _ _ (by fun_prop) contDiff_snd
    (fun s ↦ ⟨s.property,t.property⟩) (fun _ ↦ Function.injective_id)
  intro s x y
  simp only [pairVector_eq, directionVector_ends p s t ht, normalize_normalize]
theorem left (p : SmoothLoop) : SideTrace (form p) (fun s ↦ (s,0)) Prod.snd := verticalSide p 0 (Or.inl rfl)
theorem right (p : SmoothLoop) : SideTrace (form p) (fun s ↦ (s,1)) Prod.snd := verticalSide p 1 (Or.inr rfl)
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.LocalPropagator
end
section
namespace Submission.Lib.PairFormRegion
open Submission.Lib.TetrahedronIntegral
open scoped ContDiff
abbrev Form (k : ℕ) := PairChart → PairChart [⋀^Fin k]→L[ℝ] ℝ
def On (lengths : Set ℝ) (P : PairChart → Prop) : Prop :=
  ∀ z : PairChart, z.1 ∈ square → ‖z.2.2 - z.2.1‖ ∈ lengths → P z
def Bounded {k : ℕ} (lengths : Set ℝ) (η : Form k) : Prop :=
  ∃ R : ℝ, On lengths (fun z ↦ R < max ‖z.2.1‖ ‖z.2.2‖ → η z = 0)
def side (i : Fin 4) (w : ℝ × E × E) : PairChart :=
  (![ (0, w.1), (1, w.1), (w.1, 0), (w.1, 1) ] i, w.2)
def ZeroSides {k : ℕ} (lengths : Set ℝ) (η : Form k) : Prop :=
  ∀ (i : Fin 4) (w : ℝ × E × E), w.1 ∈ Set.Icc 0 1 →
    ‖w.2.2 - w.2.1‖ ∈ lengths →
    (η (side i w)).compContinuousLinearMap (fderiv ℝ (side i) w) = 0
def IsRelativePrimitive {k : ℕ} (lengths : Set ℝ) (δ : Form (k + 1)) (B : Form k) : Prop :=
  On lengths (fun z ↦ ContDiffAt ℝ ∞ B z ∧ extDeriv B z = δ z) ∧
    Bounded lengths B ∧ ZeroSides lengths B
end Submission.Lib.PairFormRegion
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairPrimitives
open Set
open Submission.Lib
open Submission.Lib.TetrahedronIntegral (E square PairChart)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive
open scoped ContDiff
noncomputable section
abbrev Chart := ℝ × ℝ × E × E
abbrev SideChart := ℝ × E × E
def endpoints (z : Chart) : PairChart := ((z.1,z.2.1),z.2.2.1,z.2.2.1+z.2.2.2)
def chord (z : PairChart) : Chart := (z.1.1,z.1.2,z.2.1,z.2.2-z.2.1)
def sideEndpoints (w : SideChart) : SideChart := (w.1,w.2.1,w.2.1+w.2.2)
def sideChord (w : SideChart) : SideChart := (w.1,w.2.1,w.2.2-w.2.1)
theorem smooth_endpoints : ContDiff ℝ ∞ endpoints := by unfold endpoints; fun_prop
theorem smooth_chord : ContDiff ℝ ∞ chord := by unfold chord; fun_prop
theorem smooth_sideEndpoints : ContDiff ℝ ∞ sideEndpoints := by unfold sideEndpoints; fun_prop
theorem smooth_sideChord : ContDiff ℝ ∞ sideChord := by unfold sideChord; fun_prop
def face (i : Fin 4) (w : SideChart) : Chart :=
  (![ (0,w.1), (1,w.1), (w.1,0), (w.1,1) ] i |>.1,
    ![ (0,w.1), (1,w.1), (w.1,0), (w.1,1) ] i |>.2, w.2)
theorem smooth_face (i : Fin 4) : ContDiff ℝ ∞ (face i) := by
  fin_cases i <;> unfold face <;> dsimp <;> fun_prop
theorem smooth_side (i : Fin 4) : ContDiff ℝ ∞ (PairFormRegion.side i) := by
  fin_cases i <;> unfold PairFormRegion.side <;> dsimp <;> fun_prop
theorem endpoints_face (i : Fin 4) : endpoints ∘ face i = PairFormRegion.side i ∘ sideEndpoints := by
  fin_cases i <;> rfl
theorem chord_face (i : Fin 4) : chord ∘ PairFormRegion.side i = face i ∘ sideChord := by
  fin_cases i <;> rfl
def chordSet (lengths : Set ℝ) : Set E := (fun v : E ↦ ‖v‖) ⁻¹' lengths
theorem pull_endpoints_zeroFaces {lengths : Set ℝ} {δ : PairFormRegion.Form 3}
    (hδ : PairFormRegion.ZeroSides lengths δ) :
    ZeroFaces (pull endpoints δ) (univ ×ˢ chordSet lengths) := by
  have h (i : Fin 4) (w : SideChart) (hw : w ∈ band (univ ×ˢ chordSet lengths)) :
      pull (face i) (pull endpoints δ) w = 0 := by
    rw [pull_comp δ ((smooth_face i).differentiable (by simp) w) (smooth_endpoints.differentiable (by simp) _),
      endpoints_face, ← pull_comp δ (smooth_sideEndpoints.differentiable (by simp) _)
        ((smooth_side i).differentiable (by simp) _)]
    apply pull_eq_zero (f := sideEndpoints)
    apply hδ i (sideEndpoints w) hw.1
    change ‖w.2.1 + w.2.2 - w.2.1‖ ∈ lengths
    rw [add_sub_cancel_left]
    exact hw.2.2
  constructor
  · intro c hc w hw
    rcases hc with rfl | rfl
    · exact h 0 w hw
    · exact h 1 w hw
  · intro c hc w hw
    rcases hc with rfl | rfl
    · exact h 2 w hw
    · exact h 3 w hw
theorem zeroSides_pull_chord {k : ℕ} {lengths : Set ℝ} {B : Form Chart k}
    (hB : ZeroFaces B (univ ×ˢ chordSet lengths)) : PairFormRegion.ZeroSides lengths (pull chord B) := by
  intro i w ht hw
  have hz : sideChord w ∈ band (univ ×ˢ chordSet lengths) := ⟨ht,trivial,hw⟩
  have h : pull (face i) B (sideChord w) = 0 := by
    fin_cases i
    · exact hB.first 0 (Or.inl rfl) hz
    · exact hB.first 1 (Or.inr rfl) hz
    · exact hB.second 0 (Or.inl rfl) hz
    · exact hB.second 1 (Or.inr rfl) hz
  change pull (PairFormRegion.side i) (pull chord B) w = 0
  rw [pull_comp B ((smooth_side i).differentiable (by simp) w) (smooth_chord.differentiable (by simp) _),
    chord_face, ← pull_comp B (smooth_sideChord.differentiable (by simp) w) ((smooth_face i).differentiable (by simp) _)]
  exact pull_eq_zero h
theorem exists_relative_pair_primitive {lengths : Set ℝ} {U : ℝ}
    (hop : IsOpen lengths) (hub : ∀ r ∈ lengths, r ≤ U) (δ : PairFormRegion.Form 3)
    (hs : PairFormRegion.On lengths (fun z ↦ ContDiffAt ℝ ∞ δ z ∧ extDeriv δ z = 0))
    (hb : PairFormRegion.Bounded lengths δ) (hf : PairFormRegion.ZeroSides lengths δ) :
    ∃ B : PairFormRegion.Form 2, PairFormRegion.IsRelativePrimitive lengths δ B := by
  obtain ⟨r,hr⟩ := hb
  let R := max r 0
  obtain ⟨m₀,hm₀⟩ := NormedSpace.exists_lt_norm ℝ E R
  let A := (univ : Set E) ×ˢ chordSet lengths
  have hat (z : Chart) (hz : z ∈ band (band A)) :
      (endpoints z).1 ∈ square ∧ ‖(endpoints z).2.2 - (endpoints z).2.1‖ ∈ lengths := by
    refine ⟨⟨hz.1,hz.2.1⟩,?_⟩
    change ‖z.2.2.1 + z.2.2.2 - z.2.2.1‖ ∈ lengths
    rw [add_sub_cancel_left]
    exact hz.2.2.2
  have hreg : Regular (pull endpoints δ) (band (band A)) :=
    fun z hz ↦ smooth_pull smooth_endpoints.contDiffAt (hs _ (hat z hz).1 (hat z hz).2).1
  have hclosed : Closed (pull endpoints δ) (band (band A)) := by
    intro z hz
    obtain ⟨hs',hd⟩ := hs _ (hat z hz).1 (hat z hz).2
    rw [extDeriv_pull smooth_endpoints.contDiffAt hs']
    exact pull_eq_zero hd
  have hsupport : EqOn (pull endpoints δ) 0 (band (band (outside E R ×ˢ chordSet lengths))) := by
    intro z hz
    have hz' : z ∈ band (band A) := ⟨hz.1,hz.2.1,trivial,hz.2.2.2⟩
    apply pull_eq_zero
    apply hr _ (hat z hz').1 (hat z hz').2
    exact lt_of_le_of_lt (le_max_left r 0)
      (lt_of_lt_of_le hz.2.2.1 (le_max_left _ _))
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨B,hB,hdB,hfB,hsB⟩ := exists_relative_primitive hrank ((hop.preimage continuous_norm).uniqueDiffOn)
    (le_max_right r 0) (m₀ := m₀) hm₀ hreg hclosed (pull_endpoints_zeroFaces hf) hsupport
  refine ⟨pull chord B, ?_, ?_, zeroSides_pull_chord hfB⟩
  · intro z hq hl
    have hz : chord z ∈ band (band A) := ⟨hq.1,hq.2,trivial,hl⟩
    refine ⟨smooth_pull smooth_chord.contDiffAt (hB _ hz), ?_⟩
    rw [extDeriv_pull smooth_chord.contDiffAt (hB _ hz)]
    calc
      pull chord (extDeriv B) z = pull chord (pull endpoints δ) z :=
        congrArg (fun v ↦ ContinuousAlternatingMap.compContinuousLinearMap v (fderiv ℝ chord z)) (hdB hz)
      _ = pull (endpoints ∘ chord) δ z := pull_comp δ (smooth_chord.differentiable (by simp) _)
        (smooth_endpoints.differentiable (by simp) _)
      _ = δ z := by
        have h : endpoints ∘ chord = id := by funext w; simp [endpoints,chord,add_comm w.2.1]
        rw [h]
        unfold pull
        rw [fderiv_id]
        rfl
  · refine ⟨R + max U 0, ?_⟩
    intro z hq hl hlarge
    apply pull_eq_zero
    apply hsB
    refine ⟨hq.1,hq.2,?_,hl⟩
    change R < ‖z.2.1‖
    have hnorm : ‖z.2.2‖ ≤ ‖z.2.2 - z.2.1‖ + ‖z.2.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z.2.2 - z.2.1) z.2.1
    have hu := hub _ hl
    have hU := le_max_left U 0
    have hp := le_max_right U 0
    rcases lt_max_iff.mp hlarge with h | h <;> linarith
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairPrimitives
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ExteriorModel
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff unitInterval Manifold
noncomputable section
def length (z : PairChart) : ℝ := ‖z.2.2-z.2.1‖
def extent (z : PairChart) : ℝ := max ‖z.2.1‖ ‖z.2.2‖
def swap (z : PairChart) : PairChart := (z.1,z.2.swap)
theorem continuous_length : Continuous length := by unfold length; fun_prop
theorem continuous_extent : Continuous extent := by unfold extent; fun_prop
theorem smooth_swap : ContDiff ℝ ∞ swap := by
  change ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1,z.2.2,z.2.1))
  fun_prop
theorem norm_displacement (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x : E) :
    ‖p.motion (q.2,x) - x‖ ≤ 2 := by
  obtain ⟨r,hr,hc⟩ := p.collar
  have fix (v : E) (hv : 1 < ‖v‖) : p.motion (q.2,v) = v := (hc q hq v (hr.trans hv)).1
  by_cases hx : 1 < ‖x‖
  · simp [fix x hx]
  have hy : ‖p.motion (q.2,x)‖ ≤ 1 := by
    by_contra! hy
    let t : I := ⟨q.2,hq.2⟩
    let e := PairCollision.representative (p.path t).val.1.val
    have he (v : E) : e v = p.motion (q.2,v) := (PairCollision.representative_apply _ _).trans (p.motion_eq t _).symm
    have hh := e.injective (a₁ := p.motion (q.2,x)) (a₂ := x) (by
      change e (p.motion (q.2,x)) = e x
      rw [he, he, fix _ hy])
    exact hx (hh ▸ hy)
  exact (norm_sub_le _ _).trans (by linarith [le_of_not_gt hx])
theorem smooth_exteriorDifference (p : SmoothLoop) : ContDiff ℝ ∞ (exteriorDifference p) := by
  have hx := p.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1.2,z.2.1)))
  have hy := p.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1.2,z.2.2)))
  change ContDiff ℝ ∞ (fun z : PairChart ↦
    (z.2.2 + z.1.1 • ((p.motion ∘ fun w : PairChart ↦ (w.1.2,w.2.2)) z - z.2.2)) -
    (z.2.1 + z.1.1 • ((p.motion ∘ fun w : PairChart ↦ (w.1.2,w.2.1)) z - z.2.1)))
  fun_prop
theorem exterior_ne (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hr : 4 < length z) :
    exteriorDifference p z ≠ 0 := by
  let d := p.motion (z.1.2,z.2.2) - z.2.2 - (p.motion (z.1.2,z.2.1) - z.2.1)
  have hd : ‖d‖ ≤ 4 := (norm_sub_le _ _).trans
    (by linarith [norm_displacement p hq z.2.2, norm_displacement p hq z.2.1])
  have hq' : ‖z.1.1‖ ≤ 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq.1.1] using hq.1.2
  have hb : ‖z.1.1 • d‖ ≤ 4 := (norm_smul_le _ _).trans (by nlinarith [norm_nonneg z.1.1, norm_nonneg d])
  intro h
  have hd' : z.2.2 - z.2.1 = -(z.1.1 • d) := by
    apply eq_neg_of_add_eq_zero_left
    convert h using 1
    unfold exteriorDifference d
    module
  change 4 < ‖z.2.2-z.2.1‖ at hr
  rw [hd', norm_neg] at hr
  exact hr.not_ge hb
abbrev localForm (p : SmoothLoop) : ThreeForm PairChart := interior (LocalPropagator.form p)
def exteriorForm (p : SmoothLoop) : ThreeForm PairChart := pull (exteriorDifference p) DiskAngular.normalizedAngular
def discrepancy (p : SmoothLoop) : ThreeForm PairChart := localForm p - exteriorForm p
theorem smooth_local (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (localForm p) z := by
  apply AngularPullback.contDiffAt_pull (LocalPropagator.smooth_polarCoords hd)
  refine LocalPropagator.smooth_form p hq ?_
  exact (normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)
theorem smooth_exterior (p : SmoothLoop) {z : PairChart} (h : exteriorDifference p z ≠ 0) :
    ContDiffAt ℝ ∞ (exteriorForm p) z :=
  AngularPullback.contDiffAt_pull (smooth_exteriorDifference p).contDiffAt (AngularPullback.smoothAt_normalizedAngular h)
theorem closed_exterior (p : SmoothLoop) {z : PairChart} (h : exteriorDifference p z ≠ 0) :
    extDeriv (exteriorForm p) z = 0 :=
  AngularPullback.extDeriv_pull_angular (smooth_exteriorDifference p).contDiffAt h
theorem distinct_of_length_pos {z : PairChart} (h : 0 < length z) : z.2.1 ≠ z.2.2 :=
  Ne.symm (sub_ne_zero.mp (norm_pos_iff.mp h))
theorem symmetric_exterior (p : SmoothLoop) {z : PairChart} (hn : exteriorDifference p z ≠ 0) :
    pull swap (exteriorForm p) z = exteriorForm p z := by
  unfold exteriorForm
  rw [AngularPullback.pull_comp _ (smooth_swap.differentiable (by simp) z)
    ((smooth_exteriorDifference p).differentiable (by simp) _)]
  have h : exteriorDifference p ∘ swap = fun w ↦ - exteriorDifference p w := by
    funext w; simp [exteriorDifference,swap]
  rw [h, AngularPullback.pull_angular_neg hn]
theorem regular_closed_discrepancy (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hr : 4 < length z) : ContDiffAt ℝ ∞ (discrepancy p) z ∧ extDeriv (discrepancy p) z = 0 := by
  have hxy := distinct_of_length_pos (lt_trans (by norm_num) hr)
  have hn := exterior_ne p hq hr
  have hl := smooth_local p hq hxy
  have he := smooth_exterior p hn
  refine ⟨hl.sub he, ?_⟩
  rw [discrepancy, IntervalPrimitive.extDeriv_sub (hl.differentiableAt (by simp))
    (he.differentiableAt (by simp)), closed_exterior p hn, sub_zero]
  exact LocalPropagator.closed_interior p hq hxy
private theorem spatial_fixed (p : SmoothLoop) {q : Base} (hq : q ∈ square) {x : E} (hx : 1 < ‖x‖) :
    SmoothDirections.spatial p q.2 x = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r,hr,hc⟩ := p.collar
  have h : (fun y ↦ p.motion (q.2,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt (hr.trans hx)] with y hy
    exact (hc q hq y hy).1
  exact h.fderiv_eq.trans (fderiv_id : fderiv ℝ id x = _)
private theorem outside_perturbation {m v : E} (h : 1 + ‖v‖ < ‖m‖) : 1 < ‖m - v‖ ∧ 1 < ‖m + v‖ := by
  constructor
  · linarith [norm_sub_norm_le m v]
  · have h' := norm_sub_norm_le m (-v)
    rw [norm_neg, sub_neg_eq_add] at h'
    linarith
theorem vector_far (p : SmoothLoop) {q : Base} (hq : q ∈ square) {m u : E} {r : ℝ}
    (hr : 0 ≤ r) (hu : ‖u‖ ≤ 1) (hm : 1 + r/2 < ‖m‖) :
    SmoothDirections.directionVector p q.1 q.2 m r u = u := by
  have hm' : 1 < ‖m‖ := by linarith
  obtain ⟨c,hc,hex⟩ := p.collar
  unfold SmoothDirections.directionVector
  rw [(hex q hq m (hc.trans hm')).2, spatial_fixed p hq hm', ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  let b := q.1*r
  have hb : 0 ≤ b := mul_nonneg hq.1.1 hr
  have hbr : b ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq.1.2 hr
  have hv : ‖(b/2) • u‖ ≤ r/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b/2)]
    calc
      _ ≤ (b/2)*1 := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by linarith
  have hends := outside_perturbation (m := m) (v := (b/2) • u) (by linarith)
  change PairCollision.secant (fun y ↦ p.motion (q.2,y)) (m - (b/2) • u) b u = u
  by_cases h : b = 0
  · simp only [h, zero_div, zero_smul, sub_zero, PairCollision.secant_zero]
    exact congrArg (fun L : E →L[ℝ] E ↦ L u) (spatial_fixed p hq hm')
  have hsec := PairCollision.smul_secant (f := fun y ↦ p.motion (q.2,y))
    ((p.smooth_motion.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) (m-(b/2) • u) b u
  change b • PairCollision.secant _ _ _ _ = p.motion (q.2,m - (b/2) • u + b • u) -
    p.motion (q.2,m-(b/2) • u) at hsec
  rw [show m - (b/2) • u + b • u = m + (b/2) • u by module,
    (hex q hq _ (hc.trans hends.2)).1,(hex q hq _ (hc.trans hends.1)).1] at hsec
  have he : m + (b/2) • u - (m - (b/2) • u) = b • u := by module
  rw [he] at hsec
  simpa only [inv_smul_smul₀ h] using congrArg (fun v : E ↦ b⁻¹ • v) hsec
def far : Set (E × E) := {w | 1 + 2*‖w.2-w.1‖ < max ‖w.1‖ ‖w.2‖}
theorem open_far : IsOpen far := isOpen_lt (by fun_prop) (by fun_prop)
private theorem far_bounds {x y : E} (h : (x,y) ∈ far) :
    1 + ‖y-x‖/2 < ‖midpoint ℝ x y‖ ∧ 1 < ‖x‖ ∧ 1 < ‖y‖ := by
  change 1 + 2*‖y-x‖ < max ‖x‖ ‖y‖ at h
  have hx := norm_sub_norm_le x (midpoint ℝ x y)
  have hy := norm_sub_norm_le y (midpoint ℝ x y)
  rw [← dist_eq_norm, dist_left_midpoint, dist_eq_norm, norm_sub_rev x y] at hx
  rw [← dist_eq_norm, dist_right_midpoint, dist_eq_norm, norm_sub_rev x y] at hy
  norm_num at hx hy
  have hxy := norm_sub_norm_le x y
  rw [norm_sub_rev x y] at hxy
  have hyx := norm_sub_norm_le y x
  rcases lt_max_iff.mp h with h | h <;> refine ⟨?_,?_,?_⟩ <;> linarith [norm_nonneg (y-x)]
theorem far_values (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (h : z.2 ∈ far) :
    LocalPropagator.pairVector p z = normalize (z.2.2-z.2.1) ∧
    exteriorDifference p z = z.2.2-z.2.1 := by
  have hb := far_bounds (x := z.2.1) (y := z.2.2) h
  constructor
  · rw [LocalPropagator.pairVector_eq]
    apply vector_far p hq (norm_nonneg _) _ hb.1
    by_cases hz : z.2.2-z.2.1 = 0
    · simp [hz]
    · exact (norm_normalize hz).le
  · obtain ⟨r,hr,hc⟩ := p.collar
    simp [exteriorDifference, (hc z.1 hq z.2.1 (hr.trans hb.2.1)).1, (hc z.1 hq z.2.2 (hr.trans hb.2.2)).1]
theorem agree_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (h : z.2 ∈ far)
    (hd : z.2.1 ≠ z.2.2) : localForm p z = exteriorForm p z := by
  rw [localForm, LocalPropagator.interior_eq_pull p hq hd]
  apply AngularPullback.pull_angular_eq_of_eqOn (s := square ×ˢ far)
    (((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod open_far.uniqueDiffOn) z ⟨hq,h⟩)
    ⟨hq,h⟩ ((LocalPropagator.smooth_pairVector p hq.2 hd).differentiableAt (by simp))
    ((smooth_exteriorDifference p).differentiable (by simp) z) (LocalPropagator.pairVector_ne_zero p hq hd)
  · rw [(far_values p hq h).2]
    exact sub_ne_zero.mpr hd.symm
  · intro w hw
    change normalize (LocalPropagator.pairVector p w) = normalize (exteriorDifference p w)
    rw [(far_values p hw.1 hw.2).1, (far_values p hw.1 hw.2).2, normalize_normalize]
def sideCurve (i : Fin 4) (t : ℝ) : Base := ![(0,t),(1,t),(t,0),(t,1)] i
def sideMotion (p : SmoothLoop) (i : Fin 4) : ℝ × E → E := if i = 1 then p.motion else Prod.snd
theorem local_side (p : SmoothLoop) (i : Fin 4) :
    SideTrace (LocalPropagator.form p) (sideCurve i) (sideMotion p i) := by
  fin_cases i
  · exact LocalPropagator.bottom p
  · exact LocalPropagator.top p
  · exact LocalPropagator.left p
  · exact LocalPropagator.right p
theorem exterior_side (p : SmoothLoop) (i : Fin 4) :
    exteriorDifference p ∘ PairFormRegion.side i =
      fun w : ℝ × E × E ↦ sideMotion p i (w.1,w.2.2) - sideMotion p i (w.1,w.2.1) := by
  have h₀ (x : E) : p.motion (0,x) = x := congrFun (SmoothDirections.motion_ends p 0 (Or.inl rfl)) x
  have h₁ (x : E) : p.motion (1,x) = x := congrFun (SmoothDirections.motion_ends p 1 (Or.inr rfl)) x
  funext w
  fin_cases i <;> simp [PairFormRegion.side, exteriorDifference, sideMotion,h₀,h₁]
theorem face_discrepancy (p : SmoothLoop) (i : Fin 4) {w : ℝ × E × E} (ht : w.1 ∈ Icc 0 1)
    (hxy : w.2.1 ≠ w.2.2) : Prism.pull (PairFormRegion.side i) (discrepancy p) w = 0 := by
  rw [discrepancy, IntervalPrimitive.pull_sub]
  change pull (PairFormRegion.side i) (localForm p) w - pull (PairFormRegion.side i) (exteriorForm p) w = 0
  apply sub_eq_zero.mpr
  unfold exteriorForm
  rw [AngularPullback.pull_comp _ ((PairPrimitives.smooth_side i).differentiable (by simp) w)
    ((smooth_exteriorDifference p).differentiable (by simp) _), exterior_side]
  exact local_side p i w ht hxy
theorem exists_annulus_primitive (p : SmoothLoop) : ∃ B : PairFormRegion.Form 2,
    PairFormRegion.IsRelativePrimitive (Ioo 6 12) (discrepancy p) B := by
  apply PairPrimitives.exists_relative_pair_primitive isOpen_Ioo (U := 12) (fun _ h ↦ h.2.le)
  · intro z hq hr
    exact regular_closed_discrepancy p hq (lt_trans (by norm_num) hr.1)
  · refine ⟨25, ?_⟩
    intro z hq hr hmax
    change localForm p z - exteriorForm p z = 0
    apply sub_eq_zero.mpr (agree_far p hq _ (distinct_of_length_pos (lt_trans (by norm_num) hr.1)))
    change 1 + 2*‖z.2.2 - z.2.1‖ < max ‖z.2.1‖ ‖z.2.2‖
    linarith [hr.2]
  · intro i w ht hr
    exact face_discrepancy p i ht (Ne.symm (sub_ne_zero.mp (norm_pos_iff.mp (lt_trans (by norm_num) hr.1))))
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ExteriorModel
end
section
namespace Submission.Lib.ClutchingCylinder
open TetrahedronIntegral
open scoped ContDiff
noncomputable section
structure SmoothFamily (p q : SmoothLoop) where
  slice : ℝ → SmoothLoop
  start : slice 0 = p
  finish : slice 1 = q
  smooth_motion : ContDiff ℝ ∞ (fun z : ℝ × ℝ × E ↦ (slice z.1).motion z.2)
  smooth_frame : ContDiff ℝ ∞ (fun z : ℝ × Base × E ↦ (slice z.1).frame z.2)
def pairForm (η : ThreeForm (ℝ × PolarChart)) : ThreeForm (ℝ × PairChart) :=
  pull (fun z : ℝ × PairChart ↦
    let d := z.2.2.2 - z.2.2.1
    (z.1, z.2.1, z.2.2.1, ‖d‖, NormedSpace.normalize d)) η
def SideTrace (η : ThreeForm (ℝ × PolarChart)) (side : ℝ → Base)
    (g : ℝ × ℝ × E → E) : Prop :=
  ∀ z : ℝ × ℝ × (E × E), z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ Set.Icc 0 1 → z.2.2.1 ≠ z.2.2.2 →
    pull (fun y : ℝ × ℝ × (E × E) ↦ (y.1, side y.2.1, y.2.2)) (pairForm η) z =
      pull (fun y : ℝ × ℝ × (E × E) ↦ g (y.1, y.2.1, y.2.2.2) - g (y.1, y.2.1, y.2.2.1))
        DiskAngular.normalizedAngular z
def EndTrace (η : ThreeForm (ℝ × PolarChart)) (a : ℝ) (endForm : ThreeForm PolarChart) : Prop :=
  ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (Prod.mk a) (pairForm η) z = interior endForm z
structure Extension {p q : SmoothLoop} (H : SmoothFamily p q)
    (u : Propagator p) (v : Propagator q) where
  form : ThreeForm (ℝ × PolarChart)
  smooth : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ z : PolarChart,
    z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ form (a, z)
  closed : ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    extDeriv (pairForm form) z = 0
  symmetric : ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    pull (fun y : ℝ × PairChart ↦ (y.1, y.2.1, y.2.2.swap)) (pairForm form) z = pairForm form z
  collision : ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square → z.2.2.2 ≠ 0 →
    pull (fun y : ℝ × PairChart ↦ (y.1, y.2.1, y.2.2.1, 0, NormedSpace.normalize y.2.2.2)) form z =
      pull (fun y : ℝ × PairChart ↦ (H.slice y.1).frame (y.2.1, y.2.2.1) y.2.2.2)
        DiskAngular.normalizedAngular z
  exterior : ∃ R > (1 : ℝ), ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square →
    z.2.2.1 ≠ z.2.2.2 → R < max ‖z.2.2.1‖ ‖z.2.2.2‖ →
      pairForm form z = pull (fun y : ℝ × PairChart ↦ exteriorDifference (H.slice y.1) y.2)
        DiskAngular.normalizedAngular z
  bottom : SideTrace form (fun t ↦ (0, t)) (fun z ↦ z.2.2)
  top : SideTrace form (fun t ↦ (1, t)) (fun z ↦ (H.slice z.1).motion z.2)
  left : SideTrace form (fun s ↦ (s, 0)) (fun z ↦ z.2.2)
  right : SideTrace form (fun s ↦ (s, 1)) (fun z ↦ z.2.2)
  start : EndTrace form 0 u.form
  finish : EndTrace form 1 v.form
end
end Submission.Lib.ClutchingCylinder
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CanonicalPolar
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff
noncomputable section
def normalizePolar (z : PolarChart) : PolarChart := (z.1,z.2.1,z.2.2.1,normalize z.2.2.2)
def realizedPair (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1+z.2.2.1 • normalize z.2.2.2)
def radiusAt (z : PolarChart) (r : ℝ) : PolarChart := (z.1,z.2.1,r,z.2.2.2)
def Valid (z : PolarChart) : Prop := z.1 ∈ square ∧ 0 ≤ z.2.2.1 ∧ z.2.2.2 ≠ 0
def canonical (a : ThreeForm PolarChart) : ThreeForm PolarChart := pull normalizePolar a
theorem smooth_normalizePolar {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ normalizePolar z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : PolarChart ↦ w.2.2.2) (by fun_prop)
  exact contDiffAt_fst.prodMk ((by fun_prop : ContDiffAt ℝ ∞ (fun w : PolarChart ↦ w.2.1) z).prodMk
    ((by fun_prop : ContDiffAt ℝ ∞ (fun w : PolarChart ↦ w.2.2.1) z).prodMk hn))
theorem smooth_realizedPair {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ realizedPair z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : PolarChart ↦ w.2.2.2) (by fun_prop)
  change ContDiffAt ℝ ∞ (fun w : PolarChart ↦ (w.1,w.2.1,w.2.1+w.2.2.1 • normalize w.2.2.2)) z
  fun_prop
theorem realizedPair_distinct {z : PolarChart} (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) :
    (realizedPair z).2.1 ≠ (realizedPair z).2.2 := by
  change z.2.1 ≠ z.2.1 + z.2.2.1 • normalize z.2.2.2
  exact fun h ↦ (smul_ne_zero hr.ne' ((normalize_eq_zero_iff _).not.mpr hu))
    (by simpa using h.symm)
theorem polarCoords_realizedPair {z : PolarChart} (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) :
    LocalPropagator.polarCoords (realizedPair z) = normalizePolar z := by
  simp [LocalPropagator.polarCoords,realizedPair,normalizePolar,norm_smul, Real.norm_of_nonneg hr.le,
    norm_normalize hu, normalize_smul_of_pos hr]
theorem pull_congr_eventually {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {x : X}
    (h : f =ᶠ[𝓝 x] g) (a : ThreeForm Y) : pull f a x = pull g a x := by
  unfold pull
  rw [h.self_of_nhds, h.fderiv_eq]
theorem canonical_eq_interior_pull (a : ThreeForm PolarChart) {z : PolarChart}
    (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) : canonical a z = pull realizedPair (interior a) z := by
  have hd := realizedPair_distinct hr hu
  change pull normalizePolar a z = pull realizedPair (pull LocalPropagator.polarCoords a) z
  rw [AngularPullback.pull_comp _ ((smooth_realizedPair hu).differentiableAt (by simp))
    ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))]
  apply pull_congr_eventually
  have hpos : IsOpen {w : PolarChart | 0 < w.2.2.1} := isOpen_lt continuous_const (by fun_prop)
  have hne : IsOpen {w : PolarChart | w.2.2.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  filter_upwards [hpos.mem_nhds hr,hne.mem_nhds hu] with w hw hw'
  exact (polarCoords_realizedPair hw hw').symm
theorem interior_canonical (a : ThreeForm PolarChart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (canonical a) z = interior a z := by
  have hn : (LocalPropagator.polarCoords z).2.2.2 ≠ 0 := (normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)
  change pull LocalPropagator.polarCoords (pull normalizePolar a) z = pull LocalPropagator.polarCoords a z
  rw [AngularPullback.pull_comp _ ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))
    ((smooth_normalizePolar hn).differentiableAt (by simp))]
  have h : normalizePolar ∘ LocalPropagator.polarCoords = LocalPropagator.polarCoords := by
    funext w; simp [normalizePolar,LocalPropagator.polarCoords]
  rw [h]
theorem smooth_canonical {p : SmoothLoop} (w : Propagator p) {z : PolarChart} (hz : Valid z) :
    ContDiffAt ℝ ∞ (canonical w.form) z :=
  AngularPullback.contDiffAt_pull (smooth_normalizePolar hz.2.2)
    (w.smooth (normalizePolar z) hz.1 hz.2.1 (norm_normalize hz.2.2))
theorem smooth_interior {p : SmoothLoop} (w : Propagator p) {z : PairChart} (hq : z.1 ∈ square)
    (hd : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (interior w.form) z :=
  AngularPullback.contDiffAt_pull (LocalPropagator.smooth_polarCoords hd)
    (w.smooth (LocalPropagator.polarCoords z) hq (norm_nonneg _) (norm_normalize (sub_ne_zero.mpr hd.symm)))
theorem closed_canonical_pos {p : SmoothLoop} (w : Propagator p) {z : PolarChart} (hq : z.1 ∈ square)
    (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) : extDeriv (canonical w.form) z = 0 := by
  have hd := realizedPair_distinct hr hu
  have he : canonical w.form =ᶠ[𝓝 z] pull realizedPair (interior w.form) := by
    have hpos : IsOpen {v : PolarChart | 0 < v.2.2.1} := isOpen_lt continuous_const (by fun_prop)
    have hne : IsOpen {v : PolarChart | v.2.2.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [hpos.mem_nhds hr,hne.mem_nhds hu] with v hv hv'
    exact canonical_eq_interior_pull w.form hv hv'
  refine he.extDeriv_eq.trans ?_
  change extDeriv (Prism.pull realizedPair (interior w.form)) z = 0
  rw [Prism.extDeriv_pull (smooth_realizedPair hu) (smooth_interior w hq hd)]
  exact Prism.pull_eq_zero (w.closed _ hq hd)
theorem eq_at_zero_of_pos {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : ℝ → Y} {v : Y}
    (hf : ContinuousAt f 0) (h : ∀ r > 0, f r = v) : f 0 = v := by
  apply (isClosed_singleton (x := v)).mem_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h r hr
theorem closed_canonical {p : SmoothLoop} (w : Propagator p) {z : PolarChart} (hz : Valid z) :
    extDeriv (canonical w.form) z = 0 := by
  rcases hz.2.1.eq_or_lt with h | h
  · have he : radiusAt z 0 = z := (congrArg (radiusAt z) h).trans rfl
    have hs : ContinuousAt (extDeriv (canonical w.form)) (radiusAt z 0) := by
      rw [he]
      exact (IntervalPrimitive.smooth_d (smooth_canonical w hz)).continuousAt
    have hlim := eq_at_zero_of_pos (f := fun r ↦ extDeriv (canonical w.form) (radiusAt z r)) (v := 0)
      (hs.comp (f := radiusAt z) (by unfold radiusAt; fun_prop))
      (fun r hr ↦ closed_canonical_pos w (z := radiusAt z r) hz.1 hr hz.2.2)
    simpa only [he] using hlim
  · exact closed_canonical_pos w hz.1 h hz.2.2
variable {p : SmoothLoop}
def difference (u v : Propagator p) : ThreeForm PolarChart := canonical u.form - canonical v.form
theorem smooth_difference (u v : Propagator p) {z : PolarChart} (hz : Valid z) :
    ContDiffAt ℝ ∞ (difference u v) z := (smooth_canonical u hz).sub (smooth_canonical v hz)
theorem closed_difference (u v : Propagator p) {z : PolarChart} (hz : Valid z) :
    extDeriv (difference u v) z = 0 := by
  rw [difference,IntervalPrimitive.extDeriv_sub ((smooth_canonical u hz).differentiableAt (by simp))
    ((smooth_canonical v hz).differentiableAt (by simp)),closed_canonical u hz,closed_canonical v hz,sub_zero]
def bound (u v : Propagator p) : ℝ := max u.exterior.choose v.exterior.choose
theorem one_lt_bound (u v : Propagator p) : 1 < bound u v :=
  lt_of_lt_of_le u.exterior.choose_spec.1 (le_max_left ..)
theorem difference_exterior (u v : Propagator p) {z : PolarChart} (hz : Valid z) (hr : 0 < z.2.2.1)
    (hfar : bound u v < ExteriorModel.extent (realizedPair z)) : difference u v z = 0 := by
  change canonical u.form z - canonical v.form z = 0
  apply sub_eq_zero.mpr
  rw [canonical_eq_interior_pull _ hr hz.2.2, canonical_eq_interior_pull _ hr hz.2.2]
  have hd := realizedPair_distinct hr hz.2.2
  have hu := u.exterior.choose_spec.2 _ hz.1 hd (lt_of_le_of_lt (le_max_left ..) hfar)
  have hv := v.exterior.choose_spec.2 _ hz.1 hd (lt_of_le_of_lt (le_max_right ..) hfar)
  exact congrArg (fun w : PairChart [⋀^Fin 3]→L[ℝ] ℝ ↦ w.compContinuousLinearMap (fderiv ℝ realizedPair z))
    (hu.trans hv.symm)
theorem difference_support (u v : Propagator p) {z : PolarChart} (hz : Valid z) (hx : bound u v < ‖z.2.1‖) :
    difference u v z = 0 := by
  have he (r : ℝ) (hr : 0 < r) : difference u v (radiusAt z r) = 0 :=
    difference_exterior u v ⟨hz.1,hr.le,hz.2.2⟩ hr (lt_of_lt_of_le hx (le_max_left ..))
  rcases hz.2.1.eq_or_lt with h | h
  · have h0 : radiusAt z 0 = z := (congrArg (radiusAt z) h).trans rfl
    have hs : ContinuousAt (difference u v) (radiusAt z 0) := by rw [h0]; exact (smooth_difference u v hz).continuousAt
    have hlim := eq_at_zero_of_pos (f := fun r ↦ difference u v (radiusAt z r))
      (hs.comp (f := radiusAt z) (by unfold radiusAt; fun_prop)) he
    simpa only [h0] using hlim
  · exact he _ h
theorem difference_large_radius (u v : Propagator p) {z : PolarChart} (hz : Valid z)
    (hr : 2*bound u v < z.2.2.1) : difference u v z = 0 := by
  have hb := one_lt_bound u v
  have hp : 0 < z.2.2.1 := by linarith
  apply difference_exterior u v hz hp
  change bound u v < max ‖z.2.1‖ ‖z.2.1+z.2.2.1 • normalize z.2.2.2‖
  have h := norm_sub_le (z.2.1+z.2.2.1 • normalize z.2.2.2) z.2.1
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_normalize hz.2.2,mul_one] at h
  by_contra! h'
  rw [max_le_iff] at h'
  linarith [h'.1,h'.2]
def collision (z : PairChart) : PolarChart := (z.1,z.2.1,0,z.2.2)
theorem smooth_collision : ContDiff ℝ ∞ collision := by unfold collision; fun_prop
theorem difference_collision (u v : Propagator p) {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    Prism.pull collision (difference u v) z = 0 := by
  rw [difference,IntervalPrimitive.pull_sub]
  change pull collision (canonical u.form) z - pull collision (canonical v.form) z = 0
  apply sub_eq_zero.mpr
  have h (w : Propagator p) : pull collision (canonical w.form) z =
      pull (fun y : PairChart ↦ p.frame (y.1,y.2.1) y.2.2) DiskAngular.normalizedAngular z := by
    unfold canonical
    rw [AngularPullback.pull_comp _ (smooth_collision.differentiable (by simp) z)
      ((smooth_normalizePolar (z := collision z) hu).differentiableAt (by simp))]
    exact w.collision z hq hu
  exact (h u).trans (h v).symm
abbrev SidePolar := ℝ × E × ℝ × E
def polarSide (i : Fin 4) (z : SidePolar) : PolarChart := (ExteriorModel.sideCurve i z.1,z.2)
def realizedSide (z : SidePolar) : ℝ × E × E := (z.1,z.2.1,z.2.1+z.2.2.1 • normalize z.2.2.2)
theorem smooth_polarSide (i : Fin 4) : ContDiff ℝ ∞ (polarSide i) := by
  fin_cases i <;> unfold polarSide ExteriorModel.sideCurve <;> dsimp <;> fun_prop
theorem side_mem (i : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 1) : ExteriorModel.sideCurve i t ∈ square := by
  fin_cases i
  · exact ⟨show (0:ℝ) ∈ Icc 0 1 by simp,ht⟩
  · exact ⟨show (1:ℝ) ∈ Icc 0 1 by simp,ht⟩
  · exact ⟨ht,show (0:ℝ) ∈ Icc 0 1 by simp⟩
  · exact ⟨ht,show (1:ℝ) ∈ Icc 0 1 by simp⟩
theorem smooth_realizedSide {z : SidePolar} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ realizedSide z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : SidePolar ↦ w.2.2.2) (by fun_prop)
  change ContDiffAt ℝ ∞ (fun w : SidePolar ↦ (w.1,w.2.1,w.2.1+w.2.2.1 • normalize w.2.2.2)) z
  fun_prop
theorem given_side (w : Propagator p) (i : Fin 4) :
    SideTrace w.form (ExteriorModel.sideCurve i) (ExteriorModel.sideMotion p i) := by
  fin_cases i
  · exact w.bottom
  · exact w.top
  · exact w.left
  · exact w.right
theorem difference_side_pos (u v : Propagator p) (i : Fin 4) {z : SidePolar} (ht : z.1 ∈ Icc 0 1)
    (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) : Prism.pull (polarSide i) (difference u v) z = 0 := by
  rw [difference,IntervalPrimitive.pull_sub]
  change pull (polarSide i) (canonical u.form) z - pull (polarSide i) (canonical v.form) z = 0
  apply sub_eq_zero.mpr
  have h (w : Propagator p) : pull (polarSide i) (canonical w.form) z =
      pull realizedSide (pull (PairFormRegion.side i) (interior w.form)) z := by
    have h' := congrArg (fun A : PolarChart [⋀^Fin 3]→L[ℝ] ℝ ↦ A.compContinuousLinearMap
      (fderiv ℝ (polarSide i) z)) (canonical_eq_interior_pull w.form (z := polarSide i z) hr hu)
    refine h'.trans ?_
    change pull (polarSide i) (pull realizedPair (interior w.form)) z = _
    rw [AngularPullback.pull_comp _ ((smooth_polarSide i).differentiable (by simp) z)
      ((smooth_realizedPair (z := polarSide i z) hu).differentiableAt (by simp)),
      AngularPullback.pull_comp _ ((smooth_realizedSide hu).differentiableAt (by simp)) ((PairPrimitives.smooth_side i).differentiable (by simp) _)]
    rfl
  rw [h u,h v]
  have hd := realizedPair_distinct (z := polarSide i z) hr hu
  have he := (given_side u i (realizedSide z) ht hd).trans (given_side v i (realizedSide z) ht hd).symm
  exact congrArg (fun A : (ℝ × E × E) [⋀^Fin 3]→L[ℝ] ℝ ↦ A.compContinuousLinearMap (fderiv ℝ realizedSide z)) he
theorem difference_side (u v : Propagator p) (i : Fin 4) {z : SidePolar} (ht : z.1 ∈ Icc 0 1)
    (hr : 0 ≤ z.2.2.1) (hu : z.2.2.2 ≠ 0) : Prism.pull (polarSide i) (difference u v) z = 0 := by
  rcases hr.eq_or_lt with h | h
  · let line (r : ℝ) : SidePolar := (z.1,z.2.1,r,z.2.2.2)
    have he : line 0 = z := (congrArg line h).trans rfl
    have hs : ContDiffAt ℝ ∞ (Prism.pull (polarSide i) (difference u v)) (line 0) := by
      rw [he]
      exact Prism.smooth_pull (smooth_polarSide i).contDiffAt (smooth_difference u v ⟨side_mem i ht,hr,hu⟩)
    have hl := eq_at_zero_of_pos (f := fun r ↦ Prism.pull (polarSide i) (difference u v) (line r))
      (hs.continuousAt.comp (f := line) (by dsimp [line]; fun_prop))
      (fun r hpos ↦ difference_side_pos u v i (z := line r) ht hpos hu)
    simpa only [he] using hl
  · exact difference_side_pos u v i ht h hu
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CanonicalPolar
end
section
namespace Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Lib FixedDisk TetrahedronIntegral NormedSpace MeasureTheory Set Filter
open scoped ContDiff Manifold Topology unitInterval
noncomputable section
section Secant
variable {n : ℕ}
theorem eval_contDiff (g : Space n) : ContDiff ℝ ∞ (eval g) :=
  contDiff_id.add g.val.contDiff
theorem eval_injective (g : Space n) : Function.Injective (eval g) := by
  obtain ⟨e, he⟩ := g.property
  exact (funext he : (e : V n → V n) = eval g) ▸ e.injective
theorem derivative_invertible (g : Space n) (c : V n) :
    (fderiv ℝ (eval g) c).IsInvertible := by
  obtain ⟨e, he⟩ := g.property
  rw [← (funext he : (e : V n → V n) = eval g),
    ← show mfderiv 𝓘(ℝ, V n) 𝓘(ℝ, V n) e c = fderiv ℝ e c from mfderiv_eq_fderiv]
  exact e.isInvertible_mfderiv (by simp)
def chordDerivative (f : V n → V n) (c : V n) (r : ℝ) (u : V n) : V n :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (c + ((2 * t - 1) * r) • u) u
abbrev secant (g : Space n) := chordDerivative (eval g)
theorem secant_zero (g : Space n) (c u : V n) :
    secant g c 0 u = fderiv ℝ (eval g) c u := by simp [secant, chordDerivative]
theorem smul_secant (g : Space n) (c : V n) (r : ℝ) (u : V n) :
    (2 * r) • secant g c r u = eval g (c + r • u) - eval g (c - r • u) := by
  let line (t : ℝ) := c + ((2 * t - 1) * r) • u
  have dline (t : ℝ) : HasDerivAt line ((2 * r) • u) t := by
    have ht := ((((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const r).smul_const u
    simpa [line] using ht.const_add c
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ (eval g) (line t) ((2 * r) • u) := by
    apply Continuous.clm_apply _ continuous_const
    apply (eval_contDiff g).continuous_fderiv (by simp) |>.comp
    dsimp [line]
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := (eval g) ∘ line) (fun t _ ↦
      ((eval_contDiff g).differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (dline t))
    (hc.intervalIntegrable _ _)
  norm_num [line, secant, chordDerivative, ← intervalIntegral.integral_smul, sub_eq_add_neg] at h ⊢
  exact h
theorem secant_ne_zero (g : Space n) (c : V n) (r : ℝ) (u : V n) (hu : u ≠ 0) :
    secant g c r u ≠ 0 := by
  by_cases hr : r = 0
  · rw [hr, secant_zero]
    exact fun h ↦ hu ((derivative_invertible g c).injective (h.trans (map_zero _).symm))
  intro h
  have he := smul_secant g c r u
  rw [h, smul_zero, eq_comm, sub_eq_zero] at he
  have hchord := eval_injective g he
  have hzero : (2 * r) • u = 0 := by
    rw [mul_smul, two_smul]
    have := congrArg (· - (c - r • u)) hchord
    convert this using 1 <;> abel
  exact (smul_ne_zero (mul_ne_zero (by norm_num) hr) hu) hzero
theorem secant_reverse (g : Space n) (c : V n) (r : ℝ) (u : V n) :
    secant g c r (-u) = -secant g c r u := by
  by_cases hr : r = 0
  · simp [hr, secant_zero]
  apply smul_right_injective (V n) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hr)
  dsimp only
  simp only [smul_neg, smul_secant, ← sub_eq_add_neg, sub_neg_eq_add, neg_sub]
section SmoothFamily
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {g : P → Space n} {c u : P → V n} {r : P → ℝ}
theorem contDiff_chordDerivative {f : P → V n → V n} (hg : ContDiff ℝ ∞ f.uncurry)
    (hc : ContDiff ℝ ∞ c) (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun p ↦ chordDerivative (f p) (c p) (r p) (u p)) := by
  let x (q : P × ℝ) := c q.1 + ((2 * q.2 - 1) * r q.1) • u q.1
  have hx : ContDiff ℝ ∞ x := by dsimp [x]; fun_prop
  have h : ContDiff ℝ ∞ (Function.uncurry fun (q : P × ℝ) (y : V n) ↦ f q.1 y) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (h.fderiv_apply hx (hu.comp contDiff_fst) (by simp)).parametric_intervalIntegral
end SmoothFamily
end Secant
def motionAt (p : SmoothLoop) (t : ℝ) (x : E) := p.motion (t, x)
def motionDerivative (p : SmoothLoop) (t : ℝ) (x : E) := fderiv ℝ (motionAt p t) x
theorem motionAt_eq (p : SmoothLoop) (t : I) :
    motionAt p t = FixedDisk.eval (p.path t).val.1.val := funext (p.motion_eq t)
theorem smooth_motionDerivative (p : SmoothLoop) :
    ContDiff ℝ ∞ (fun z : ℝ × E ↦ motionDerivative p z.1 z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × E) (y : E) ↦ motionAt p q.1 y) :=
    p.smooth_motion.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)
theorem frame_outside (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    {x : E} (hx : x ∉ FixedDisk.ball 4) :
    p.frame (q, x) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r, hr, ho⟩ := p.collar
  change x ∉ Metric.closedBall 0 1 at hx
  have h : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  exact (ho q hq x (hr.trans h)).2
theorem frame_injective (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x : E) :
    Function.Injective (p.frame (q, x)) := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · rw [show q = ((⟨q.1, hq.1⟩ : I).val, (⟨q.2, hq.2⟩ : I).val) from rfl,
      ← show ((⟨x, hx⟩ : FixedDisk.ball 4).val) = x from rfl, p.frame_eq]
    exact ((p.path _).val.2 (_, _)).property.1
  · rw [frame_outside p hq hx]
    exact Function.injective_id
theorem frame_bottom (p : SmoothLoop) (t : I) (x : E) :
    p.frame ((0, t), x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · exact (p.frame_eq 0 t ⟨x, hx⟩).trans (congrArg Subtype.val ((p.path t).property.1 _))
  · exact frame_outside p ⟨⟨le_rfl, zero_le_one⟩, t.property⟩ hx
theorem motion_closedDisk_exterior (p : SmoothLoop) (t : I) {x : E} (hx : x ∉ FixedDisk.ball 4) :
    motionAt p t =ᶠ[𝓝 x] id := by
  filter_upwards [(FixedDisk.ball 4).isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  rw [motionAt_eq]
  exact add_eq_left.mpr ((p.path t).val.1.val.val.zero_on_compl hy)
theorem frame_top (p : SmoothLoop) (t : I) (x : E) :
    p.frame ((1, t), x) = motionDerivative p t x := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · rw [motionDerivative, motionAt_eq]
    exact (p.frame_eq 1 t ⟨x, hx⟩).trans ((p.path t).property.2.1 _)
  · rw [frame_outside p ⟨⟨zero_le_one, le_rfl⟩, t.property⟩ hx, motionDerivative,
      (motion_closedDisk_exterior p t hx).fderiv_eq, fderiv_id]
theorem frame_at_based_time (p : SmoothLoop) {t : I} (ht : p.path t = FramedDisk.basepoint 4)
    (s : I) (x : E) : p.frame ((s, t), x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · have h := p.frame_eq s t ⟨x, hx⟩
    rw [ht] at h
    exact h
  · exact frame_outside p ⟨s.property, t.property⟩ hx
theorem motion_at_based_time (p : SmoothLoop) {t : I} (ht : p.path t = FramedDisk.basepoint 4) :
    motionAt p t = id := by
  rw [motionAt_eq, ht]
  exact funext fun x ↦ add_zero x
def framedSecant (p : SmoothLoop) (q : Base) (c : E) (h : ℝ) (u : E) : E :=
  p.frame (q, c) ((motionDerivative p q.2 c).inverse
    (chordDerivative (motionAt p q.2) c (q.1 * h) u))
theorem motionDerivative_invertible (p : SmoothLoop) (t : I) (c : E) :
    (motionDerivative p t c).IsInvertible := by
  rw [motionDerivative, motionAt_eq]
  exact derivative_invertible _ _
theorem framedSecant_ne_zero (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    (c : E) (h : ℝ) {u : E} (hu : u ≠ 0) : framedSecant p q c h u ≠ 0 := by
  let t : I := ⟨q.2, hq.2⟩
  have hD := motionDerivative_invertible p t c
  intro he
  have he' := (frame_injective p hq c) (he.trans (p.frame (q, c)).map_zero.symm)
  have hz := hD.inverse_apply_eq.mp he'
  change chordDerivative (motionAt p t) c (q.1 * h) u = _ at hz
  rw [motionAt_eq, map_zero] at hz
  exact secant_ne_zero _ _ _ _ hu hz
theorem framedSecant_collision (p : SmoothLoop) {q : Base} (hq : q ∈ square) (c u : E) :
    framedSecant p q c 0 u = p.frame (q, c) u := by
  let t : I := ⟨q.2, hq.2⟩
  have hD := motionDerivative_invertible p t c
  simp only [framedSecant, mul_zero, chordDerivative, zero_smul, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul]
  exact congrArg (p.frame (q, c)) (hD.inverse_apply_self u)
theorem framedSecant_bottom (p : SmoothLoop) (t : I) (c : E) (h : ℝ) (u : E) :
    framedSecant p (0, t) c h u = u := by
  simp only [framedSecant, frame_bottom, zero_mul, chordDerivative, mul_zero, zero_smul, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul, ContinuousLinearMap.id_apply]
  exact (motionDerivative_invertible p t c).inverse_apply_self u
theorem framedSecant_top (p : SmoothLoop) (t : I) (c : E) (h : ℝ) (u : E) :
    framedSecant p (1, t) c h u = chordDerivative (motionAt p t) c h u := by
  simp only [framedSecant, frame_top, one_mul]
  exact (motionDerivative_invertible p t c).self_apply_inverse _
theorem framedSecant_based_time (p : SmoothLoop) {t : I}
    (ht : p.path t = FramedDisk.basepoint 4) (s : I) (c : E) (h : ℝ) (u : E) :
    framedSecant p (s, t) c h u = u := by
  simp [framedSecant, frame_at_based_time p ht, motionDerivative, chordDerivative,
    motion_at_based_time p ht]
theorem framedSecant_reverse (p : SmoothLoop) {q : Base} (hq : q ∈ square) (c : E) (h : ℝ) (u : E) :
    framedSecant p q c h (-u) = -framedSecant p q c h u := by
  let t : I := ⟨q.2, hq.2⟩
  have hm : motionAt p q.2 = _ := motionAt_eq p t
  simp only [framedSecant, hm, secant_reverse, map_neg]
theorem smoothAt_framedSecant {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p : SmoothLoop) {q : P → Base} {c u : P → E} {h : P → ℝ} {a : P} (ha : q a ∈ square)
    (hq : ContDiff ℝ ∞ q) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ ∞ (fun y ↦ framedSecant p (q y) (c y) (h y) (u y)) a := by
  let t : I := ⟨(q a).2, ha.2⟩
  have hD : ContDiff ℝ ∞ (fun y ↦ motionDerivative p (q y).2 (c y)) :=
    (smooth_motionDerivative p).comp (hq.snd.prodMk hc)
  have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (motionDerivative p (q a).2 (c a)) :=
    (motionDerivative_invertible p t (c a)).contDiffAt_map_inverse
  have hf : ContDiff ℝ ∞ (Function.uncurry fun (y : P) (x : E) ↦ motionAt p (q y).2 x) :=
    p.smooth_motion.comp ((hq.snd.comp contDiff_fst).prodMk contDiff_snd)
  have hi : ContDiffAt ℝ ∞ (fun y ↦ (motionDerivative p (q y).2 (c y)).inverse) a :=
    hinv.comp (f := fun y ↦ motionDerivative p (q y).2 (c y)) a hD.contDiffAt
  have hs : ContDiff ℝ ∞
      (fun y ↦ chordDerivative (motionAt p (q y).2) (c y) ((q y).1 * h y) (u y)) :=
    contDiff_chordDerivative (f := fun y ↦ motionAt p (q y).2) hf hc (hq.fst.mul hh) hu
  exact (p.smooth_frame.comp (hq.prodMk hc)).contDiffAt.clm_apply (hi.clm_apply hs.contDiffAt)
def polarVector (p : SmoothLoop) (z : PolarChart) : E :=
  let h := z.2.2.1 / 2
  framedSecant p z.1 (z.2.1 + h • z.2.2.2) h z.2.2.2
theorem smoothAt_polarVector (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) :
    ContDiffAt ℝ ∞ (polarVector p) z := by
  apply smoothAt_framedSecant p hq <;> fun_prop
theorem polarVector_ne_zero (p : SmoothLoop) {z : PolarChart}
    (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) : polarVector p z ≠ 0 :=
  framedSecant_ne_zero p hq _ _ hu
def localAngular (p : SmoothLoop) : ThreeForm PolarChart :=
  pull (polarVector p) DiskAngular.normalizedAngular
section Pullback
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
theorem pull_compose (η : ThreeForm Z) {f : X → Y} {g : Y → Z} {a : X}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a)) :
    pull f (pull g η) a = pull (g ∘ f) η a := by
  change _ = (η (g (f a))).compContinuousLinearMap (fderiv ℝ (g ∘ f) a)
  rw [fderiv_comp a hg hf]
  rfl
theorem smoothAt_pull {η : ThreeForm Y} {f : X → Y} {a : X}
    (hη : ContDiffAt ℝ ∞ η (f a)) (hf : ContDiffAt ℝ ∞ f a) : ContDiffAt ℝ ∞ (pull f η) a := by
  have hs : ContDiff ℝ ∞
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) :
        (X →L[ℝ] Y) → (Y [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (X [⋀^Fin 3]→L[ℝ] ℝ)) :=
    contDiffOn_univ.mp (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (hs.comp_contDiffAt a (hf.fderiv_right (by simp))).clm_apply (hη.comp a hf)
theorem smooth_normalizedAngular {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ DiskAngular.normalizedAngular v :=
  (contDiffAt_const (c := (2 * Real.pi ^ 2)⁻¹)).smul (DiskAngular.smoothAt_angular hv)
theorem smooth_localAngular (p : SmoothLoop) {z : PolarChart}
    (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (localAngular p) z :=
  smoothAt_pull (smooth_normalizedAngular (polarVector_ne_zero p hq hu)) (smoothAt_polarVector p hq)
theorem closed_localAngular (p : SmoothLoop) {z : PolarChart}
    (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) : extDeriv (localAngular p) z = 0 := by
  have hn := polarVector_ne_zero p hq hu
  exact (extDeriv_pullback ((smooth_normalizedAngular hn).differentiableAt (by simp))
      (smoothAt_polarVector p hq) (by simp)).trans
    (by rw [DiskAngular.extDeriv_normalizedAngular hn]; ext; rfl)
theorem smooth_normalize {v : E} (hv : v ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
theorem pull_angular_direction {f : X → E} {x : X}
    (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull f DiskAngular.normalizedAngular x =
      (DiskGraphForms.directionVolume (normalize (f x))).compContinuousLinearMap
        (fderiv ℝ (NormedSpace.normalize ∘ f) x) := by
  rw [fderiv_comp x ((smooth_normalize hn).differentiableAt (by simp)) hf]
  rfl
theorem pull_angular_of_direction {f g : X → E} {S : Set X} {x : X}
    (hx : x ∈ S) (hU : UniqueDiffWithinAt ℝ S x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hn : f x ≠ 0) (hm : g x ≠ 0)
    (he : EqOn (NormedSpace.normalize ∘ f) (NormedSpace.normalize ∘ g) S) :
    pull f DiskAngular.normalizedAngular x = pull g DiskAngular.normalizedAngular x := by
  have hdf := ((smooth_normalize hn).differentiableAt (by simp)).comp x hf
  have hdg := ((smooth_normalize hm).differentiableAt (by simp)).comp x hg
  have hd := fderivWithin_congr (𝕜 := ℝ) he (he hx)
  rw [hdf.fderivWithin hU, hdg.fderivWithin hU] at hd
  rw [pull_angular_direction hf hn, pull_angular_direction hg hm, hd,
    show normalize (f x) = normalize (g x) from he hx]
theorem pull_angular_neg {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull (fun y ↦ -f y) DiskAngular.normalizedAngular x = pull f DiskAngular.normalizedAngular x := by
  ext vs
  change (2 * Real.pi ^ 2)⁻¹ • DiskAngular.angular (-(f x))
    (fun i ↦ fderiv ℝ (fun y ↦ -f y) x (vs i)) = _
  rw [show fderiv ℝ (fun y ↦ -f y) x = -fderiv ℝ f x from hf.hasFDerivAt.neg.fderiv]
  exact congrArg ((2 * Real.pi ^ 2)⁻¹ • ·) (DiskAngular.angular_antipodal hn _)
end Pullback
def pairPolar (z : PairChart) : PolarChart :=
  let d := z.2.2 - z.2.1
  (z.1, z.2.1, ‖d‖, normalize d)
theorem smoothAt_pairPolar {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ pairPolar z := by
  have hd : ContDiff ℝ ∞ (fun w : PairChart ↦ w.2.2 - w.2.1) := by fun_prop
  have hn : z.2.2 - z.2.1 ≠ 0 := sub_ne_zero.mpr hz.symm
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
    ((hd.contDiffAt.norm ℝ hn).prodMk ((smooth_normalize hn).comp (f := fun w : PairChart ↦ w.2.2 - w.2.1) z hd.contDiffAt)))
theorem closed_interior_localAngular (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square)
    (hz : z.2.1 ≠ z.2.2) : extDeriv (interior (localAngular p)) z = 0 := by
  have hn : (pairPolar z).2.2.2 ≠ 0 := by
    change normalize (z.2.2 - z.2.1) ≠ 0
    simpa using sub_ne_zero.mpr hz.symm
  have hs := smooth_localAngular p (z := pairPolar z) hq hn
  exact (extDeriv_pullback (hs.differentiableAt (by simp)) (smoothAt_pairPolar hz) (by simp)).trans
    (by rw [closed_localAngular p hq hn]; ext; rfl)
def pairVector (p : SmoothLoop) : PairChart → E := polarVector p ∘ pairPolar
theorem smoothAt_pairVector (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (pairVector p) z :=
  (smoothAt_polarVector p (z := pairPolar z) hq).comp z (smoothAt_pairPolar hs)
theorem pairVector_ne_zero (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) : pairVector p z ≠ 0 :=
  polarVector_ne_zero p (z := pairPolar z) hq <|
    (normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hs.symm)
theorem pull_interior_vector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SmoothLoop) {f : X → PairChart} {z : X} (hf : DifferentiableAt ℝ f z)
    (hq : (f z).1 ∈ square) (hs : (f z).2.1 ≠ (f z).2.2) :
    pull f (interior (localAngular p)) z =
      pull (pairVector p ∘ f) DiskAngular.normalizedAngular z := by
  have ha := (smoothAt_pairPolar hs).differentiableAt (by simp)
  have hb := (smoothAt_polarVector p (z := pairPolar (f z)) hq).differentiableAt (by simp)
  exact (pull_compose (localAngular p) hf ha).trans
    (pull_compose DiskAngular.normalizedAngular (ha.comp z hf) hb)
theorem half_smul_normalize (d : E) :
    (‖d‖ / 2) • normalize d = (1 / 2 : ℝ) • d := by
  rw [show ‖d‖ / 2 = (1 / 2) * ‖d‖ by ring, mul_smul, norm_smul_normalize]
def center (x y : E) := x + (1 / 2 : ℝ) • (y - x)
theorem center_swap (x y : E) : center y x = center x y := by
  dsimp [center]
  module
theorem pairVector_eq (p : SmoothLoop) (q : Base) (x y : E) :
    pairVector p (q, x, y) =
      framedSecant p q (center x y) (‖y - x‖ / 2) (normalize (y - x)) := by
  dsimp [pairVector, polarVector, pairPolar, center]
  rw [half_smul_normalize]
theorem pairVector_swap (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x y : E) :
    pairVector p (q, y, x) = -pairVector p (q, x, y) := by
  rw [pairVector_eq, pairVector_eq, center_swap y x, ← neg_sub y x, norm_neg,
    normalize_neg, framedSecant_reverse p hq]
theorem symmetric_interior_localAngular (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) :
    pull (fun w : PairChart ↦ (w.1, w.2.swap)) (interior (localAngular p)) z =
      interior (localAngular p) z := by
  let flip (w : PairChart) := (w.1, w.2.swap)
  have hf : DifferentiableAt ℝ flip z := by change DifferentiableAt ℝ (fun w : PairChart ↦ (w.1, (w.2.2, w.2.1))) z; fun_prop
  have hd := (smoothAt_pairVector p hq hs).differentiableAt (by simp)
  have hD := (smoothAt_pairVector p (z := flip z) hq hs.symm).differentiableAt (by simp)
  have hn := pairVector_ne_zero p hq hs
  have hU := ((uniqueDiffOn_Icc (a := (0 : ℝ)) zero_lt_one).prod
    (uniqueDiffOn_Icc zero_lt_one)).prod (uniqueDiffOn_univ (E := E × E))
  calc
    _ = pull (pairVector p ∘ flip) DiskAngular.normalizedAngular z :=
      pull_interior_vector p hf hq hs.symm
    _ = pull (fun w ↦ -pairVector p w) DiskAngular.normalizedAngular z := by
      apply pull_angular_of_direction (S := square ×ˢ univ) ⟨hq, trivial⟩ (hU z ⟨hq, trivial⟩)
        (hD.comp z hf) hd.fun_neg (pairVector_ne_zero p (z := flip z) hq hs.symm) (neg_ne_zero.mpr hn)
      exact fun w hw ↦ congrArg NormedSpace.normalize (pairVector_swap p hw.1 _ _)
    _ = pull (pairVector p) DiskAngular.normalizedAngular z := pull_angular_neg hd hn
    _ = _ := (pull_compose DiskAngular.normalizedAngular
      ((smoothAt_pairPolar hs).differentiableAt (by simp))
      ((smoothAt_polarVector p (z := pairPolar z) hq).differentiableAt (by simp))).symm
theorem pairVector_self (p : SmoothLoop) (q : Base) (x : E) : pairVector p (q, x, x) = 0 := by
  simp [pairVector_eq, framedSecant, chordDerivative]
theorem sideTrace_of_chord (p : SmoothLoop) {side : ℝ → Base} {g : ℝ × E → E}
    (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g) (hsq : ∀ t : I, side t ∈ square)
    (hchord : ∀ (t : I) (x y : E), ‖y-x‖ • pairVector p (side t, x, y) = g (t,y) - g (t,x)) :
    SideTrace (localAngular p) side g := by
  let f (w : ℝ × (E × E)) : PairChart := (side w.1, w.2)
  let d (w : ℝ × (E × E)) : E := g (w.1, w.2.2) - g (w.1, w.2.1)
  have hF : ContDiff ℝ ∞ f := (hs.comp contDiff_fst).prodMk contDiff_snd
  have hD : ContDiff ℝ ∞ d := (hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).sub
    (hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  intro z hz hs'
  let t : I := ⟨z.1, hz⟩
  have hnon := pairVector_ne_zero p (z := f z) (hsq t) hs'
  have hdnon : d z ≠ 0 := by
    rw [show d z = _ from (hchord t z.2.1 z.2.2).symm]
    exact smul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs'.symm)) hnon
  rw [pull_interior_vector p (f := f) ((hF.differentiable (by simp)) _) (hsq t) hs']
  apply pull_angular_of_direction (S := Icc 0 1 ×ˢ univ) ⟨hz, trivial⟩
    (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) z ⟨hz, trivial⟩)
    (((smoothAt_pairVector p (z := f z) (hsq t) hs').comp z hF.contDiffAt).differentiableAt (by simp))
    (hD.differentiable (by simp) z) hnon hdnon
  rintro ⟨τ, x, y⟩ ⟨hτ, _⟩
  change normalize (pairVector p (side τ, x, y)) = normalize (g (τ, y) - g (τ, x))
  rcases eq_or_ne x y with rfl | hxy
  · simp [pairVector_self]
  · rw [← hchord ⟨τ, hτ⟩, normalize_smul_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))]
theorem bottom_localAngular (p : SmoothLoop) : SideTrace (localAngular p) (fun t ↦ (0, t)) Prod.snd := by
  apply sideTrace_of_chord p (by fun_prop) contDiff_snd (fun t ↦ ⟨⟨le_rfl, zero_le_one⟩, t.property⟩)
  intro t x y
  rw [pairVector_eq, framedSecant_bottom, norm_smul_normalize]
theorem basedSide_localAngular (p : SmoothLoop) {t : I} (ht : p.path t = FramedDisk.basepoint 4) :
    SideTrace (localAngular p) (fun s ↦ (s, t)) Prod.snd := by
  apply sideTrace_of_chord p (by fun_prop) contDiff_snd (fun s ↦ ⟨s.property, t.property⟩)
  intro s x y
  rw [pairVector_eq, framedSecant_based_time p ht, norm_smul_normalize]
theorem top_localAngular (p : SmoothLoop) : SideTrace (localAngular p) (fun t ↦ (1, t)) p.motion := by
  apply sideTrace_of_chord p (by fun_prop) p.smooth_motion (fun t ↦ ⟨⟨zero_le_one, le_rfl⟩, t.property⟩)
  intro t x y
  rw [pairVector_eq, framedSecant_top, motionAt_eq]
  have h := smul_secant (p.path t).val.1.val (center x y) (‖y - x‖ / 2) (normalize (y - x))
  rw [show (2 : ℝ) * (‖y - x‖ / 2) = ‖y - x‖ by ring, half_smul_normalize] at h
  rw [show center x y + (1 / 2 : ℝ) • (y - x) = y by dsimp [center]; module,
    show center x y - (1 / 2 : ℝ) • (y - x) = x by simp [center]] at h
  exact h.trans (congrArg₂ (· - ·) (p.motion_eq t y).symm (p.motion_eq t x).symm)
theorem collision_localAngular (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1, w.2.1, 0, normalize w.2.2)) (localAngular p) z =
      pull (fun w : PairChart ↦ p.frame (w.1, w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  let f (w : PairChart) : PolarChart := (w.1, w.2.1, 0, normalize w.2.2)
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
    (contDiffAt_const.prodMk ((smooth_normalize hu).comp (f := fun w : PairChart ↦ w.2.2) z
      (contDiffAt_snd.comp z contDiffAt_snd))))
  have hf' := hf.differentiableAt (by simp)
  change pull f (pull (polarVector p) DiskAngular.normalizedAngular) z = _
  rw [pull_compose DiskAngular.normalizedAngular (f := f) hf'
    ((smoothAt_polarVector p (z := f z) hq).differentiableAt (by simp))]
  let g (w : PairChart) := p.frame (w.1, w.2.1) w.2.2
  have hg : ContDiff ℝ ∞ g := (p.smooth_frame.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply (contDiff_snd.comp contDiff_snd)
  apply pull_angular_of_direction (S := square ×ˢ univ) ⟨hq, trivial⟩
    ((((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ)
      z ⟨hq, trivial⟩)
    (((smoothAt_polarVector p (z := f z) hq).comp z hf).differentiableAt (by simp))
    (hg.differentiable (by simp) z)
    (polarVector_ne_zero p (z := f z) hq ((normalize_eq_zero_iff _).not.mpr hu))
    (fun h ↦ hu (frame_injective p hq _ (h.trans (map_zero _).symm)))
  intro w hw
  change normalize (framedSecant p w.1 (w.2.1 + ((0 : ℝ) / 2) • _) (0 / 2) (normalize w.2.2)) = _
  rw [zero_div, zero_smul, add_zero, framedSecant_collision p hw.1]
  change normalize (p.frame (w.1, w.2.1) (‖w.2.2‖⁻¹ • w.2.2)) = _
  rw [map_smul]
  rcases eq_or_ne w.2.2 0 with hu' | hu'
  · change _ = normalize (p.frame (w.1, w.2.1) w.2.2)
    simp [hu']
  · exact normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu')) _
private theorem outside_of_norm {x : E} (hx : 1 < ‖x‖) : x ∉ FixedDisk.ball 4 := by
  change x ∉ Metric.closedBall _ _
  simpa [Metric.mem_closedBall] using hx
private theorem motion_standard (p : SmoothLoop) (t : I) {x : E} (hx : 1 < ‖x‖) :
    motionAt p t x = x := (motion_closedDisk_exterior p t (outside_of_norm hx)).eq_of_nhds
private theorem chord_outside (c u : E) {h k : ℝ} (hfar : 1 + |h| < ‖c‖)
    (hk : |k| ≤ |h|) (hu : ‖u‖ ≤ 1) : 1 < ‖c + k • u‖ := by
  have hnorm := norm_add_le (c + k • u) (-(k • u))
  rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs] at hnorm
  have hb := mul_le_of_le_one_right (abs_nonneg k) hu
  linarith
theorem framedSecant_far (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    (c : E) (h : ℝ) {u : E} (hu : ‖u‖ ≤ 1) (hfar : 1 + |h| < ‖c‖) :
    framedSecant p q c h u = u := by
  let t : I := ⟨q.2, hq.2⟩
  have hx : 1 < ‖c‖ := lt_of_le_of_lt (by linarith only [abs_nonneg h]) hfar
  have hD : motionDerivative p t c = ContinuousLinearMap.id ℝ E :=
    (motion_closedDisk_exterior p t (outside_of_norm hx)).fderiv_eq.trans (fderiv_id ..)
  obtain ⟨b, hb, hc⟩ := p.collar
  have hA := (hc q hq c (hb.trans hx)).2
  have hev : ∀ a : ℝ, a ∈ Icc 0 1 →
      fderiv ℝ (motionAt p t) (c + ((2 * a - 1) * (q.1 * h)) • u) u = u := by
    intro a ha
    have hab : |2 * a - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hq' : |q.1| ≤ 1 := by simpa [abs_of_nonneg hq.1.1] using hq.1.2
    have hh : |(2 * a - 1) * (q.1 * h)| ≤ |h| := by
      simp only [abs_mul]
      calc
        _ ≤ 1 * (1 * |h|) := by gcongr
        _ = _ := by ring
    rw [(motion_closedDisk_exterior p t (outside_of_norm (chord_outside c u hfar hh hu))).fderiv_eq,
      fderiv_id, ContinuousLinearMap.id_apply]
  have hav : chordDerivative (motionAt p t) c (q.1 * h) u = u := by
    change (∫ a in (0 : ℝ)..1, _) = _
    rw [intervalIntegral.integral_congr (g := fun _ ↦ u)
      (fun a ha ↦ hev a (by simpa using ha)), intervalIntegral.integral_const]
    simp
  change p.frame (q, c) ((motionDerivative p t c).inverse (chordDerivative (motionAt p t) ..)) = _
  rw [hA, hav, hD]
  simp
private def farPairs : Set (E × E) := {w | 1 + ‖w.2 - w.1‖ / 2 < ‖center w.1 w.2‖}
private theorem open_farPairs : IsOpen farPairs := by
  apply isOpen_lt (by fun_prop) (by dsimp [center]; fun_prop)
private theorem endpoints_far {x y : E} (hf : (x, y) ∈ farPairs) : 1 < ‖x‖ ∧ 1 < ‖y‖ := by
  have h₀ : ‖(1/2 : ℝ) • (y-x)‖ = ‖y - x‖ / 2 := by rw [norm_smul]; norm_num; ring
  have hx := norm_add_le x ((1/2 : ℝ) • (y-x))
  rw [h₀] at hx
  have hy := norm_add_le y ((1/2 : ℝ) • (x-y))
  rw [show ‖(1/2 : ℝ) • (x-y)‖ = ‖y-x‖ / 2 by rw [← neg_sub y x, smul_neg, norm_neg, h₀]] at hy
  change 1 + ‖y-x‖ / 2 < ‖center x y‖ at hf
  change ‖center x y‖ ≤ _ at hx
  change ‖center y x‖ ≤ _ at hy
  rw [center_swap x y] at hy
  constructor <;> linarith
private theorem pairVector_far (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    {x y : E} (hf : (x, y) ∈ farPairs) :
    pairVector p (q, x, y) = normalize (y - x) := by
  rw [pairVector_eq, framedSecant_far p hq]
  · rcases eq_or_ne y x with rfl | h
    · simp
    · rw [norm_normalize (sub_ne_zero.mpr h)]
  · rw [abs_of_nonneg (by positivity)]
    exact hf
private theorem exteriorDifference_far (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    {x y : E} (hf : (x, y) ∈ farPairs) :
    exteriorDifference p (q, x, y) = y - x := by
  obtain ⟨hx, hy⟩ := endpoints_far hf
  let t : I := ⟨q.2, hq.2⟩
  change (y + q.1 • (motionAt p t y - y)) - (x + q.1 • (motionAt p t x - x)) = _
  simp only [motion_standard p t hx, motion_standard p t hy, sub_self, smul_zero, add_zero]
theorem exterior_agreement_far_midpoint (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) (hf : 1 + ‖z.2.2 - z.2.1‖ / 2 < ‖z.2.1 + (1/2 : ℝ) • (z.2.2 - z.2.1)‖) :
    interior (localAngular p) z = pull (exteriorDifference p) DiskAngular.normalizedAngular z := by
  have hv := (smoothAt_polarVector p (z := pairPolar z) hq).differentiableAt (by simp)
  have hI := pull_compose DiskAngular.normalizedAngular ((smoothAt_pairPolar hs).differentiableAt (by simp)) hv
  have he : ContDiff ℝ ∞ (exteriorDifference p) := by
    delta exteriorDifference
    dsimp only
    have := p.smooth_motion
    fun_prop
  refine hI.trans (pull_angular_of_direction (f := pairVector p) (g := exteriorDifference p)
    (S := square ×ˢ farPairs) ⟨hq, hf⟩ ?_ ((smoothAt_pairVector p hq hs).differentiableAt (by simp))
    (he.differentiable (by simp) z) (pairVector_ne_zero p hq hs) ?_ ?_)
  · exact (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod
      open_farPairs.uniqueDiffOn) z ⟨hq, hf⟩
  · rw [exteriorDifference_far p hq hf]
    exact sub_ne_zero.mpr hs.symm
  · rintro ⟨q,x,y⟩ ⟨hq', hf'⟩
    simp only [Function.comp_apply, pairVector_far p hq' hf', exteriorDifference_far p hq' hf',
      normalize_normalize]
end
end Submission.Obl.Configuration__existsClutchingPropagator
end
section
namespace Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Lib TetrahedronIntegral Set Filter Topology Metric
open scoped ContDiff unitInterval
noncomputable section
section Forms
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem closed_pull {f : X → Y} {η : ThreeForm Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ η (f x)) (hd : extDeriv η (f x) = 0) :
    extDeriv (pull f η) x = 0 := by
  exact (extDeriv_pullback (f := f) (hs.differentiableAt (by simp)) hf (by simp)).trans
    (by rw [hd]; ext1; rfl)
theorem closed_sub {α β : ThreeForm X} {z : X}
    (ha : DifferentiableAt ℝ α z) (hb : DifferentiableAt ℝ β z)
    (hda : extDeriv α z = 0) (hdb : extDeriv β z = 0) :
    extDeriv (fun y ↦ α y - β y) z = 0 := by
  simp only [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] at *
  rw [fderiv_fun_sub ha hb,map_sub,hda,hdb,sub_self]
theorem extDeriv_eq_within {α β : ThreeForm X} {z : X} {S : Set X}
    (ha : DifferentiableAt ℝ α z) (hb : DifferentiableAt ℝ β z)
    (hz : z ∈ S) (hS : UniqueDiffWithinAt ℝ S z) (he : α =ᶠ[𝓝[S] z] β) :
    extDeriv α z = extDeriv β z := by
  have hd := he.fderivWithin_eq (𝕜 := ℝ) (he.self_of_nhdsWithin hz)
  rw [ha.fderivWithin hS,hb.fderivWithin hS] at hd
  simp only [extDeriv,hd]
theorem pull_sub (f : X → Y) (α β : ThreeForm Y) (z : X) :
    pull f (fun y ↦ α y - β y) z = pull f α z - pull f β z := by ext1; rfl
theorem pull_add (f : X → Y) (α β : ThreeForm Y) (z : X) :
    pull f (fun y ↦ α y + β y) z = pull f α z + pull f β z := by ext1; rfl
theorem pull_smul (f : X → Y) (c : Y → ℝ) (α : ThreeForm Y) (z : X) :
    pull f (fun y ↦ c y • α y) z = c (f z) • pull f α z := by ext1; rfl
end Forms
abbrev ChordChart := (Base × E) × E
def toChord (z : PairChart) : ChordChart := ((z.1,z.2.2-z.2.1), z.2.1)
def fromChord (z : ChordChart) : PairChart := (z.1.1,z.2,z.2+z.1.2)
theorem smooth_toChord : ContDiff ℝ ∞ toChord := by unfold toChord; fun_prop
theorem smooth_fromChord : ContDiff ℝ ∞ fromChord := by unfold fromChord; fun_prop
theorem fromChord_toChord : fromChord ∘ toChord = id := by
  funext z
  simp [fromChord,toChord]
abbrev onSquare : Set ChordChart := (square ×ˢ univ) ×ˢ univ
theorem unique_onSquare : UniqueDiffOn ℝ onSquare :=
  ((((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ).prod
    uniqueDiffOn_univ)
def innerForm (p : SmoothLoop) := interior (localAngular p)
def farForm (p : SmoothLoop) := pull (exteriorDifference p) DiskAngular.normalizedAngular
def differenceForm (p : SmoothLoop) : ThreeForm PairChart := fun z ↦ innerForm p z - farForm p z
def chordDifference (p : SmoothLoop) := pull fromChord (differenceForm p)
theorem motion_bound (p : SmoothLoop) (t : I) (x : E) : ‖p.motion (t,x) - x‖ ≤ 2 := by
  have ho (y : E) (hy : 1 < ‖y‖) : motionAt p t y = y :=
    (motion_closedDisk_exterior p t (by change y ∉ closedBall 0 1; simpa using hy)).self_of_nhds
  by_cases hx : 1 < ‖x‖
  · change ‖motionAt p t x - x‖ ≤ 2
    simp [ho x hx]
  · have hm : ‖motionAt p t x‖ ≤ 1 := by
      by_contra! hh
      have he := (eval_injective (p.path t).val.1.val)
      rw [← motionAt_eq p t] at he
      exact hx ((he (ho _ hh)) ▸ hh)
    exact (norm_sub_le _ _).trans (by change ‖motionAt p t x‖ + ‖x‖ ≤ 2; linarith)
theorem exterior_ne_of_long (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hr : 4 < ‖z.2.2-z.2.1‖) : exteriorDifference p z ≠ 0 := by
  let t : I := ⟨z.1.2,hq.2⟩
  let u (x : E) := z.1.1 • (p.motion (t,x) - x)
  have hu (x : E) : ‖u x‖ ≤ 2 := by
    rw [show ‖u x‖ = |z.1.1| * ‖p.motion (t,x) - x‖ from norm_smul ..,abs_of_nonneg hq.1.1]
    calc
      _ ≤ 1 * 2 := mul_le_mul hq.1.2 (motion_bound p t x) (norm_nonneg _) zero_le_one
      _ = 2 := one_mul _
  intro he
  change (z.2.2 + u z.2.2) - (z.2.1 + u z.2.1) = 0 at he
  have he' : z.2.2 - z.2.1 = u z.2.1 - u z.2.2 := by abel_nf at he ⊢; linear_combination (norm := abel) he
  rw [he'] at hr
  linarith [norm_sub_le (u z.2.1) (u z.2.2),hu z.2.1,hu z.2.2]
theorem smooth_exteriorDifference (p : SmoothLoop) : ContDiff ℝ ∞ (exteriorDifference p) := by
  unfold exteriorDifference
  dsimp only
  have := p.smooth_motion
  fun_prop
theorem smooth_inner (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hne : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (innerForm p) z := by
  apply smoothAt_pull (f := pairPolar) _ (smoothAt_pairPolar hne)
  exact smooth_localAngular p hq (by change NormedSpace.normalize _ ≠ 0; simpa using (sub_ne_zero.mpr hne.symm))
theorem difference_smooth_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hr : 4 < ‖z.2.2 - z.2.1‖) :
    ContDiffAt ℝ ∞ (differenceForm p) z ∧ extDeriv (differenceForm p) z = 0 := by
  have hn : z.2.1 ≠ z.2.2 := by intro he; norm_num [he] at hr
  have hi := smooth_inner p hq hn
  have hv := exterior_ne_of_long p hq hr
  have he := smoothAt_pull (smooth_normalizedAngular hv) (smooth_exteriorDifference p).contDiffAt
  exact ⟨hi.sub he,closed_sub (hi.differentiableAt (by simp)) (he.differentiableAt (by simp))
    (closed_interior_localAngular p z hq hn)
    (closed_pull (smooth_exteriorDifference p).contDiffAt (smooth_normalizedAngular hv)
      (DiskAngular.extDeriv_normalizedAngular hv))⟩
theorem chord_smooth_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) : ContDiffAt ℝ ∞ (chordDifference p) z ∧ extDeriv (chordDifference p) z = 0 := by
  obtain ⟨hs,hd⟩ := difference_smooth_closed p (z := fromChord z) hq (by simpa [fromChord] using hr)
  exact ⟨smoothAt_pull hs smooth_fromChord.contDiffAt,closed_pull smooth_fromChord.contDiffAt hs hd⟩
theorem difference_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) (hf : 1 + ‖z.2.2-z.2.1‖ < ‖z.2.1‖) : differenceForm p z = 0 := by
  apply sub_eq_zero.mpr
  apply exterior_agreement_far_midpoint p hq hn
  let v := (1/2 : ℝ) • (z.2.2-z.2.1)
  have he : ‖z.2.1‖ ≤ ‖z.2.1+v‖ + ‖v‖ := by simpa using norm_sub_le (z.2.1+v) v
  have hv : ‖v‖ = ‖z.2.2-z.2.1‖ / 2 := by simp [v,norm_smul]; ring
  change 1 + _ < ‖z.2.1+v‖
  linarith
theorem chord_far (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hn : z.1.2 ≠ 0) (hf : 1 + ‖z.1.2‖ < ‖z.2‖) : chordDifference p z = 0 := by
  have h := difference_far p (z := fromChord z) hq (by simpa [fromChord] using hn)
    (by simpa [fromChord] using hf)
  change (differenceForm p (fromChord z)).compContinuousLinearMap _ = _
  rw [h]
  ext1
  rfl
end
end Submission.Obl.Configuration__existsClutchingPropagator
end
section
namespace Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Lib.TetrahedronIntegral MeasureTheory Set Filter Topology Metric
open scoped ContDiff
noncomputable section
variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
private theorem smoothTube {f : X × E → F} {x : X} {K : Set E} (hK : IsCompact K)
    (hs : ∀ a ∈ K, ContDiffAt ℝ ∞ f (x,a)) (n : ℕ) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f (U ×ˢ K) := by
  let S := {z | ContDiffAt ℝ n f z}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz ↦
    (show ContDiffAt ℝ n f z from hz).eventually (by simp)
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ := generalized_tube_lemma
    (s := {x}) isCompact_singleton hK hS (by
      rintro ⟨y,a⟩ ⟨hy,ha⟩
      obtain rfl : y = x := hy
      exact (contDiffAt_infty.mp (hs a ha)) n)
  exact ⟨U,hU,hx rfl,fun z hz ↦ (show ContDiffAt ℝ n f z from
    hUV ⟨hz.1,hV hz.2⟩).contDiffWithinAt⟩
theorem smoothAt_ballIntegral {f : X × E → F} {x : X} (R : ℝ)
    (hs : ∀ a ∈ closedBall 0 R, ContDiffAt ℝ ∞ f (x,a)) :
    ContDiffAt ℝ ∞ (fun y ↦ ∫ a in closedBall 0 R, f (y,a)) x := by
  apply contDiffAt_infty.mpr
  intro n
  have hK := isCompact_closedBall (0 : E) R
  obtain ⟨U,hU,hx,hf⟩ := smoothTube hK hs n
  exact ((ContDiffOn.parametric_integral (f := fun y a ↦ f (y,a)) hU hK
    Subset.rfl (by simpa [Function.uncurry_def] using hf) hK.measure_lt_top.ne) x hx).contDiffAt (hU.mem_nhds hx)
theorem closed_ballIntegral {f : X × E → X [⋀^Fin 3]→L[ℝ] ℝ} {x : X} (R : ℝ)
    (hs : ∀ a ∈ closedBall 0 R, ContDiffAt ℝ ∞ f (x,a))
    (hd : ∀ a ∈ closedBall 0 R, extDeriv (fun y ↦ f (y,a)) x = 0) :
    extDeriv (fun y ↦ ∫ a in closedBall 0 R, f (y,a)) x = 0 := by
  have hK := isCompact_closedBall (0 : E) R
  obtain ⟨U,hU,hx,hf⟩ := smoothTube hK hs 1
  have h := hasFDerivAt_integral_of_contDiffOn (f := fun y a ↦ f (y,a))
    (μ := volume) (hU.mem_nhds hx) hK hK.measure_lt_top.ne Subset.rfl (by simpa [Function.uncurry_def] using hf)
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 3) ℝ X ℝ
  change L (fderiv ℝ _ x) = 0
  rw [h.fderiv]
  refine (L.integral_comp_comm (𝕜 := ℝ) (Fₗ := X [⋀^Fin 4]→L[ℝ] ℝ) (φ := fun a : E ↦ fderiv ℝ (fun y ↦ f (y,a)) x)
    (μ := volume.restrict (closedBall 0 R)) ?_).symm.trans ?_
  · apply ContinuousOn.integrableOn_compact hK
    have hfu : ContDiffOn ℝ 1 (Function.uncurry fun y a ↦ f (y,a)) (U ×ˢ closedBall 0 R) := by
      simpa [Function.uncurry_def] using hf
    exact (hfu.fderiv_left hU (n := 0)).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun a ha ↦ ⟨hx,ha⟩)
  · apply setIntegral_eq_zero_of_forall_eq_zero
    exact hd
def kernelBump : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
def kernel : E → ℝ := kernelBump.normed volume
theorem smooth_kernel : ContDiff ℝ ∞ kernel := kernelBump.contDiff_normed
theorem kernel_zero {a : E} (ha : 2 ≤ ‖a‖) : kernel a = 0 := by
  apply Function.notMem_support.mp
  rw [show Function.support kernel = ball 0 2 from kernelBump.support_normed_eq]
  simpa using ha
def average (f : E → ThreeForm X) : ThreeForm X :=
  fun x ↦ ∫ a in closedBall (0 : E) 2, kernel a • f a x
theorem average_eq_integral (f : E → ThreeForm X) (x : X) :
    average f x = ∫ a, kernel a • f a x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  have h : 2 < ‖a‖ := by simpa using ha
  rw [kernel_zero h.le, zero_smul]
theorem average_at_const {f : E → ThreeForm X} {x : X} {v : X [⋀^Fin 3]→L[ℝ] ℝ}
    (hf : ∀ a, f a x = v) : average f x = v := by
  rw [average_eq_integral]
  simp_rw [hf]
  exact kernelBump.integral_normed_smul volume v
theorem smooth_compForm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Z → Y [⋀^Fin 3]→L[ℝ] ℝ} {A : Z → X →L[ℝ] Y} {z : Z}
    (hg : ContDiffAt ℝ ∞ g z) (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun w ↦ (g w).compContinuousLinearMap (A w)) z := by
  have h : ContDiff ℝ ∞
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) :
       (X →L[ℝ] Y) → (Y [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (X [⋀^Fin 3]→L[ℝ] ℝ)) :=
    contDiffOn_univ.mp (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (h.comp_contDiffAt z hA).clm_apply hg
theorem smoothAt_partialPull {f : X × E → Y} {η : ThreeForm Y} {x : X} {a : E}
    (hf : ContDiffAt ℝ ∞ f (x,a)) (hη : ContDiffAt ℝ ∞ η (f (x,a))) :
    ContDiffAt ℝ ∞ (fun z : X × E ↦ pull (fun y ↦ f (y,z.2)) η z.1) (x,a) := by
  have hD : ContDiffAt ℝ ∞ (fun z : X × E ↦ fderiv ℝ (fun y ↦ f (y,z.2)) z.1) (x,a) := by
    refine ContDiffAt.fderiv (n := ∞) (f := fun (z : X × E) y ↦ f (y,z.2)) ?_ contDiffAt_fst (by simp)
    exact hf.comp ((x,a),x) (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  exact smooth_compForm (hη.comp (x,a) hf) hD
theorem smoothAt_averagePull {f : X × E → Y} {η : ThreeForm Y} {x : X}
    (hf : ∀ a : E, ContDiffAt ℝ ∞ f (x,a))
    (hη : ∀ a : E, ContDiffAt ℝ ∞ η (f (x,a))) :
    ContDiffAt ℝ ∞ (average fun a ↦ pull (fun y ↦ f (y,a)) η) x := by
  apply smoothAt_ballIntegral (f := fun z : X × E ↦ kernel z.2 • pull (fun y ↦ f (y,z.2)) η z.1) 2
  exact fun a _ ↦ (smooth_kernel.comp contDiff_snd).contDiffAt.smul (smoothAt_partialPull (hf a) (hη a))
theorem closed_averagePull {f : X × E → Y} {η : ThreeForm Y} {x : X}
    (hf : ∀ a : E, ContDiffAt ℝ ∞ f (x,a))
    (hη : ∀ a : E, ContDiffAt ℝ ∞ η (f (x,a)))
    (hd : ∀ a : E, extDeriv η (f (x,a)) = 0) :
    extDeriv (average fun a ↦ pull (fun y ↦ f (y,a)) η) x = 0 := by
  apply closed_ballIntegral (f := fun z : X × E ↦ kernel z.2 • pull (fun y ↦ f (y,z.2)) η z.1) 2
  · exact fun a _ ↦ (smooth_kernel.comp contDiff_snd).contDiffAt.smul (smoothAt_partialPull (hf a) (hη a))
  · intro a _
    change extDeriv (fun y ↦ kernel a • pull (fun w ↦ f (w,a)) η y) x = 0
    refine (extDeriv_fun_smul (x := x) (kernel a) (pull (fun w ↦ f (w,a)) η)).trans ?_
    change _ • extDeriv (fun y ↦ (η (f (y,a))).compContinuousLinearMap _) x = 0
    rw [extDeriv_pullback (f := fun w ↦ f (w,a)) (r := ∞) ((hη a).differentiableAt (by simp))
      ((hf a).comp x (contDiffAt_id.prodMk contDiffAt_const)) (by simp), hd]
    ext v
    exact mul_zero _
end
end Submission.Obl.Configuration__existsClutchingPropagator
end
section
namespace Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Lib.TetrahedronIntegral MeasureTheory Metric Set Filter Topology
open scoped ContDiff
noncomputable section
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
def sample (l k : Q × E → ℝ) (a : E) (z : Q × E) : Q × E :=
  (z.1, (k z)⁻¹ • (z.2 + l z • a))
def transport (l k : Q × E → ℝ) (η : ThreeForm (Q × E)) (z : Q × E) :=
  if k z = 0 then 0 else average (fun a ↦ pull (sample l k a) η) z
theorem smoothAt_sample {l k : Q × E → ℝ} {z : Q × E}
    (hl : ContDiffAt ℝ ∞ l z) (hk : ContDiffAt ℝ ∞ k z) (hn : k z ≠ 0) (a : E) :
    ContDiffAt ℝ ∞ (fun w : (Q × E) × E ↦ sample l k w.2 w.1) (z,a) := by
  have hki : ContDiffAt ℝ ∞ (fun w : (Q × E) × E ↦ (k w.1)⁻¹) (z,a) :=
    (hk.comp (z,a) contDiffAt_fst).inv hn
  have hl' : ContDiffAt ℝ ∞ (fun w : (Q × E) × E ↦ l w.1) (z,a) := hl.comp (z,a) contDiffAt_fst
  exact (contDiffAt_fst.comp _ contDiffAt_fst).prodMk (hki.smul
    ((contDiffAt_snd.comp _ contDiffAt_fst).add (hl'.smul contDiffAt_snd)))
private theorem transport_regular_near {l k : Q × E → ℝ} {z : Q × E}
    (hk : ContinuousAt k z) (hn : k z ≠ 0) (η : ThreeForm (Q × E)) :
    transport l k η =ᶠ[𝓝 z] average (fun a ↦ pull (sample l k a) η) := by
  filter_upwards [hk.eventually_ne hn] with y hy
  exact if_neg hy
theorem transport_identity {l k : Q × E → ℝ} {z : Q × E} (hl : l =ᶠ[𝓝 z] fun _ ↦ 0)
    (hk : k =ᶠ[𝓝 z] fun _ ↦ 1) (η : ThreeForm (Q × E)) : transport l k η z = η z := by
  rw [transport, if_neg (by rw [hk.self_of_nhds]; exact one_ne_zero)]
  apply average_at_const
  intro a
  have he : sample l k a =ᶠ[𝓝 z] id := by
    filter_upwards [hl,hk] with y hy hy'
    simp [sample,hy,hy']
  change (η (sample l k a z)).compContinuousLinearMap _ = _
  rw [he.self_of_nhds, he.fderiv_eq, fderiv_id]
  rfl
private def tangent (k : Q × E → ℝ) (z : Q × E) (b : E) : Q × E →L[ℝ] Q × E :=
  (k z • ContinuousLinearMap.fst ℝ Q E).prod
    (ContinuousLinearMap.snd ℝ Q E - (fderiv ℝ k z).smulRight b)
private theorem scale_sample_deriv {l k : Q × E → ℝ} {z : Q × E} (a : E)
    (hl : l =ᶠ[𝓝 z] fun _ ↦ 1) (hk : ContDiffAt ℝ ∞ k z) (hn : k z ≠ 0) :
    k z • fderiv ℝ (sample l k a) z = tangent k z (sample l k a z).2 := by
  let b (y : Q × E) := (sample l k a y).2
  have hl' : ContDiffAt ℝ ∞ l z := (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq hl
  have hs : ContDiffAt ℝ ∞ (sample l k a) z :=
    (smoothAt_sample (z := z) hl' hk hn a).comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hb : DifferentiableAt ℝ b z := hs.snd.differentiableAt (by simp)
  have he : (fun y ↦ k y • b y) =ᶠ[𝓝 z] fun y ↦ y.2 + a := by
    filter_upwards [hk.continuousAt.eventually_ne hn,hl] with y hy hy'
    simp [b,sample,hy',smul_smul,hy]
  have hD := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_smul (hk.differentiableAt (by simp)) hb,
    (hasFDerivAt_snd.add_const a).fderiv] at hD
  have hfull : fderiv ℝ (sample l k a) z =
      (ContinuousLinearMap.fst ℝ Q E).prod (fderiv ℝ b z) :=
    ((hasFDerivAt_fst (p := z)).prodMk hb.hasFDerivAt).fderiv
  rw [hfull]
  apply ContinuousLinearMap.ext
  intro v
  exact Prod.ext rfl (eq_sub_of_add_eq (DFunLike.congr_fun hD v))
private def regularPart (k : Q × E → ℝ) (η : ThreeForm (Q × E)) (z : Q × E) (b : E) :=
  kernel (k z • b - z.2) • (η (z.1,b)).compContinuousLinearMap (tangent k z b)
private theorem affine_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {c : ℝ} (hc : c ≠ 0) (m : E) :
    (∫ a, g a) = c^4 • ∫ b, g (c • b - m) := by
  let h := fun b : E ↦ g (c • b - m)
  calc
    _ = ∫ a, g (a + (-m)) := (integral_add_right_eq_self g (-m)).symm
    _ = ∫ a, h (c⁻¹ • a) := by simp [h, smul_smul,hc,sub_eq_add_neg]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul]
      simp [h,abs_of_nonneg (show 0 ≤ c^4 by positivity)]
private theorem transport_regular {l k : Q × E → ℝ} {z : Q × E}
    (hl : l =ᶠ[𝓝 z] fun _ ↦ 1) (hk : ContDiffAt ℝ ∞ k z)
    (η : ThreeForm (Q × E)) :
    transport l k η z = k z • ∫ b, regularPart k η z b := by
  by_cases hn : k z = 0
  · simp [transport,hn]
  rw [transport,if_neg hn,average_eq_integral,affine_integral _ hn z.2,← integral_smul,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with b
  let a := k z • b - z.2
  have hs : sample l k a z = (z.1,b) := by
    simp [sample,a,hl.self_of_nhds,add_sub_cancel,smul_smul,hn]
  have hD := scale_sample_deriv a hl hk hn
  rw [hs] at hD
  ext vs
  change (k z)^4 • (kernel a • η (sample l k a z) (fun i ↦ fderiv ℝ (sample l k a) z (vs i))) =
    k z • (kernel a • η (z.1,b) (fun i ↦ tangent k z b (vs i)))
  rw [hs, ← hD]
  simp only [smul_apply,
    (η (z.1,b)).map_smul_univ (fun _ ↦ k z), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring
private theorem smooth_regularIntegral {k : Q × E → ℝ} {η : ThreeForm (Q × E)}
    {z : Q × E} (hk : ContDiff ℝ ∞ k) (hs : ∀ b : E, ContDiffAt ℝ ∞ η (z.1,b))
    {R : ℝ} (hR : ∀ (w : Q) (b : E), R < ‖b‖ → η (w,b) = 0) :
    ContDiffAt ℝ ∞ (fun y ↦ ∫ b, regularPart k η y b) z := by
  have he (y : Q × E) : (∫ b in closedBall (0 : E) R, regularPart k η y b) =
      ∫ b, regularPart k η y b := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro b hb
    simp only [regularPart,hR _ _ (by simpa using hb)]
    ext v
    exact mul_zero _
  simp_rw [← he]
  apply smoothAt_ballIntegral (f := fun w ↦ regularPart k η w.1 w.2)
  intro b _
  have ht : ContDiff ℝ ∞ (fun w : (Q × E) × E ↦ tangent k w.1 w.2) := by
    let g (w : (Q × E) × E) := (k w.1 • ContinuousLinearMap.fst ℝ Q E,
      ContinuousLinearMap.snd ℝ Q E - (fderiv ℝ k w.1).smulRight w.2)
    change ContDiff ℝ ∞ ((ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ (E := Q × E) (F := Q) (G := E)) ∘ g)
    apply (ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ (E := Q × E) (F := Q) (G := E)).contDiff.comp
    apply ContDiff.prodMk ((hk.comp contDiff_fst).smul contDiff_const)
    apply ContDiff.sub contDiff_const
    exact ((ContinuousLinearMap.smulRightL ℝ (Q × E) E).contDiff.comp
      ((hk.fderiv_right (m := ∞) (by simp)).comp contDiff_fst)).clm_apply contDiff_snd
  exact ((smooth_kernel.comp (((hk.comp contDiff_fst).smul contDiff_snd).sub
    (contDiff_snd.comp contDiff_fst))).contDiffAt).smul
    (smooth_compForm ((hs b).comp (z,b) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
      ht.contDiffAt)
private theorem near_regularIntegral {l k : Q × E → ℝ} {z : Q × E} (η : ThreeForm (Q × E))
    (hl : l =ᶠ[𝓝 z] fun _ ↦ 1) (hk : ContDiff ℝ ∞ k) :
    transport l k η =ᶠ[𝓝 z] fun y ↦ k y • ∫ b, regularPart k η y b := by
  filter_upwards [hl.eventually_nhds] with y hy
  exact transport_regular hy hk.contDiffAt η
theorem transport_smooth_closed {l k : Q × E → ℝ} {η : ThreeForm (Q × E)} {z : Q × E}
    (hl : ContDiff ℝ ∞ l) (hk : ContDiff ℝ ∞ k) (hn : ∀ y, 0 ≤ k y)
    (hflat : k z = 0 → l =ᶠ[𝓝 z] fun _ ↦ 1)
    (hs : ∀ b : E, ContDiffAt ℝ ∞ η (z.1,b)) (hd : ∀ b : E, extDeriv η (z.1,b) = 0)
    {R : ℝ} (hR : ∀ (w : Q) (b : E), R < ‖b‖ → η (w,b) = 0) :
    ContDiffAt ℝ ∞ (transport l k η) z ∧ extDeriv (transport l k η) z = 0 := by
  by_cases hz : k z = 0
  · have he := near_regularIntegral η (hflat hz) hk
    have hI := smooth_regularIntegral hk hs hR
    refine ⟨(hk.contDiffAt.smul hI).congr_of_eventuallyEq he, ?_⟩
    have hmin : IsLocalMin k z := Eventually.of_forall (fun y ↦ hz ▸ hn y)
    rw [he.extDeriv_eq,extDeriv,fderiv_fun_smul (hk.differentiable (by simp) z)
      (hI.differentiableAt (by simp)),hz,hmin.fderiv_eq_zero]
    simp [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  · let f (w : (Q × E) × E) := sample l k w.2 w.1
    have hf (a : E) : ContDiffAt ℝ ∞ f (z,a) := smoothAt_sample hl.contDiffAt hk.contDiffAt hz a
    have he := transport_regular_near (l := l) hk.continuous.continuousAt hz η
    exact ⟨(smoothAt_averagePull (f := f) hf (fun a ↦ hs _)).congr_of_eventuallyEq he,
      he.extDeriv_eq.trans (closed_averagePull (f := f) hf (fun a ↦ hs _) (fun a ↦ hd _))⟩
theorem pull_transport_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y → Q × E} {x : Y} {l k : Q × E → ℝ} {η : ThreeForm (Q × E)}
    (hl : ContDiff ℝ ∞ l) (hk : ContDiff ℝ ∞ k)
    (hs : ∀ b : E, ContDiffAt ℝ ∞ η ((g x).1,b))
    (hzero : ∀ a : E, k (g x) ≠ 0 → pull g (pull (sample l k a) η) x = 0) :
    pull g (transport l k η) x = 0 := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) (fderiv ℝ g x)
  change L (transport l k η (g x)) = 0
  by_cases hn : k (g x) = 0
  · simp [transport,hn]
  rw [transport,if_neg hn]
  change L (∫ a in closedBall (0 : E) 2, kernel a • pull (sample l k a) η (g x)) = 0
  refine (L.integral_comp_comm (𝕜 := ℝ) (Fₗ := Y [⋀^Fin 3]→L[ℝ] ℝ)
    (φ := fun a ↦ kernel a • pull (sample l k a) η (g x))
    (μ := volume.restrict (closedBall 0 2)) ?_).symm.trans ?_
  · apply ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    intro a _
    have h := smoothAt_partialPull (f := fun z : (Q × E) × E ↦ sample l k z.2 z.1)
      (smoothAt_sample hl.contDiffAt hk.contDiffAt hn a) (hs _)
    exact (smooth_kernel.continuous.continuousAt.smul
      (h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro a _
    rw [map_smul,show L (pull (sample l k a) η (g x)) = 0 from hzero a hn,smul_zero]
theorem transport_zero_far {l k : Q × E → ℝ} {η : ThreeForm (Q × E)} {z : Q × E}
    (hl : |l z| ≤ 1) (hk : |k z| ≤ 1) {R : ℝ}
    (hs : ∀ b : E, R < ‖b‖ → η (z.1,b) = 0) (hm : R + 2 < ‖z.2‖) :
    transport l k η z = 0 := by
  by_cases hn : k z = 0
  · simp [transport,hn]
  rw [transport,if_neg hn]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a ha
  have ha' : ‖a‖ ≤ 2 := by simpa using ha
  have hla : ‖l z • a‖ ≤ 2 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hl ha' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he : ‖z.2‖ ≤ ‖z.2 + l z • a‖ + ‖l z • a‖ := by simpa using norm_sub_le (z.2+l z • a) (l z • a)
  have hval : k z • (sample l k a z).2 = z.2 + l z • a := by simp [sample,smul_smul,hn]
  have hnorm : ‖z.2 + l z • a‖ ≤ ‖(sample l k a z).2‖ := by
    calc
      _ = |k z| * ‖(sample l k a z).2‖ := by conv_lhs => rw [← hval,norm_smul,Real.norm_eq_abs]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hk
  have h0 : η (sample l k a z) = 0 := hs (sample l k a z).2 (by linarith)
  change kernel a • (η (sample l k a z)).compContinuousLinearMap _ = 0
  rw [h0]
  ext v
  exact mul_zero _
end
end Submission.Obl.Configuration__existsClutchingPropagator
end
section
namespace Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Lib.TetrahedronIntegral Set Filter Metric Topology
open scoped ContDiff
noncomputable section
def joinBump : ContDiffBump (0 : E) := ⟨5,6,by norm_num,by norm_num⟩
def shiftBump : ContDiffBump (0 : E) := ⟨7,8,by norm_num,by norm_num⟩
def scaleBump : ContDiffBump (0 : E) := ⟨9,10,by norm_num,by norm_num⟩
def supportBump : ContDiffBump (0 : E) := ⟨20,21,by norm_num,by norm_num⟩
def radial (b : ContDiffBump (0 : E)) (z : ChordChart) := b z.1.2
def complement (b : ContDiffBump (0 : E)) (z : ChordChart) := 1 - radial b z
theorem smooth_radial (b : ContDiffBump (0 : E)) : ContDiff ℝ ∞ (radial b) :=
  b.contDiff.comp (contDiff_snd.comp contDiff_fst)
theorem smooth_complement (b : ContDiffBump (0 : E)) : ContDiff ℝ ∞ (complement b) :=
  contDiff_const.sub (smooth_radial b)
theorem radial_near_one (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : ‖z.1.2‖ < b.rIn) :
    radial b =ᶠ[𝓝 z] fun _ ↦ 1 :=
  (b.eventuallyEq_one_of_mem_ball (by simpa using hr)).comp_tendsto
    (continuous_snd.comp continuous_fst).continuousAt
theorem radial_near_zero (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : b.rOut < ‖z.1.2‖) :
    radial b =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [((continuous_snd.comp continuous_fst).norm.continuousAt (x := z)).eventually_const_lt hr]
    with w hw
  exact b.zero_of_le_dist (by simpa using hw.le)
theorem complement_near_one (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : b.rOut < ‖z.1.2‖) :
    complement b =ᶠ[𝓝 z] fun _ ↦ 1 := by
  filter_upwards [radial_near_zero b hr] with w hw
  simp [complement,hw]
theorem complement_near_zero (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : ‖z.1.2‖ < b.rIn) :
    complement b =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [radial_near_one b hr] with w hw
  simp [complement,hw]
def sourceForm (p : SmoothLoop) (z : ChordChart) := supportBump z.2 • chordDifference p z
theorem source_support (p : SmoothLoop) (q : Base × E) (b : E) (hr : 21 < ‖b‖) :
    sourceForm p (q,b) = 0 := by
  have he : supportBump b = 0 := supportBump.zero_of_le_dist (by simpa [supportBump] using hr.le)
  simp [sourceForm,he]
theorem source_eq (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hn : z.1.2 ≠ 0) (hr : ‖z.1.2‖ < 11) :
    sourceForm p z = chordDifference p z := by
  rcases le_or_gt ‖z.2‖ 20 with h | h
  · have h1 := supportBump.one_of_mem_closedBall (x := z.2) (by simpa [supportBump] using h)
    simp [sourceForm,h1]
  · simp [sourceForm,chord_far p hq hn (by linarith)]
theorem source_smooth (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) : ContDiffAt ℝ ∞ (sourceForm p) z :=
  (supportBump.contDiff.comp contDiff_snd).contDiffAt.smul (chord_smooth_closed p hq hr).1
private theorem source_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) (hh : ‖z.1.2‖ < 11) : extDeriv (sourceForm p) z = 0 := by
  have hnorm : Continuous (fun w : ChordChart ↦ ‖w.1.2‖) := (continuous_snd.comp continuous_fst).norm
  obtain ⟨hs,hd⟩ := chord_smooth_closed p hq hr
  refine (extDeriv_eq_within ((source_smooth p hq hr).differentiableAt (by simp))
    (hs.differentiableAt (by simp)) (S := onSquare) ⟨⟨hq,trivial⟩,trivial⟩
    (unique_onSquare _ ⟨⟨hq,trivial⟩,trivial⟩) ?_).trans hd
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hnorm.continuousAt.eventually_lt_const hh),
    nhdsWithin_le_nhds (hnorm.continuousAt.eventually_const_lt hr)] with w hw hb ha
  exact source_eq p hw.1.1 (norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ)<4) ha)) hb
def moved (p : SmoothLoop) :=
  transport (complement shiftBump) (radial scaleBump) (sourceForm p)
theorem moved_small (p : SmoothLoop) {z : ChordChart} (hr : ‖z.1.2‖ < 7) :
    moved p z = sourceForm p z :=
  transport_identity (complement_near_zero shiftBump hr)
    (radial_near_one scaleBump (by change ‖_‖ < 9; linarith)) _
theorem moved_large (p : SmoothLoop) {z : ChordChart} (hr : 10 < ‖z.1.2‖) :
    moved p z = 0 := by simp [moved,transport,(radial_near_zero scaleBump hr).self_of_nhds]
private theorem moved_smooth_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) : ContDiffAt ℝ ∞ (moved p) z ∧ extDeriv (moved p) z = 0 := by
  by_cases hh : ‖z.1.2‖ < 11
  · apply transport_smooth_closed (smooth_complement _) (smooth_radial _)
      (fun _ ↦ scaleBump.nonneg) _ (fun _ ↦ source_smooth p hq hr)
      (fun _ ↦ source_closed p hq hr hh) (source_support p)
    intro hk
    apply complement_near_one
    change 8 < ‖z.1.2‖
    by_contra! h
    have he := (radial_near_one scaleBump (z := z) (by change ‖_‖ < 9; linarith)).self_of_nhds
    linarith
  · have he : moved p =ᶠ[𝓝 z] 0 := by
      filter_upwards [((continuous_snd.comp continuous_fst).norm.continuousAt (x := z)).eventually_const_lt
        (show 10 < ‖z.1.2‖ by linarith)] with w hw
      exact moved_large p hw
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,he.extDeriv_eq.trans (by
      simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply])⟩
def correction (p : SmoothLoop) (z : ChordChart) :=
  complement joinBump z • (moved p z - chordDifference p z)
theorem correction_near_short (p : SmoothLoop) {z : ChordChart} (hr : ‖z.1.2‖ < 5) :
    correction p =ᶠ[𝓝 z] 0 := by
  filter_upwards [complement_near_zero joinBump hr] with w hw
  simp [correction,hw]
theorem correction_short (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : ‖z.1.2‖ < 7) : correction p z = 0 := by
  by_cases h : ‖z.1.2‖ < 5
  · exact (correction_near_short p h).self_of_nhds
  · have hn : z.1.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    simp [correction,moved_small p hr,source_eq p hq hn (by linarith)]
theorem correction_smooth_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square) :
    ContDiffAt ℝ ∞ (correction p) z ∧ extDeriv (correction p) z = 0 := by
  have hzero : extDeriv (0 : ThreeForm ChordChart) z = 0 := by
    simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  by_cases h : ‖z.1.2‖ < 5
  · have he := correction_near_short p h
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,he.extDeriv_eq.trans hzero⟩
  have hr : 4 < ‖z.1.2‖ := by linarith
  obtain ⟨ha,had⟩ := moved_smooth_closed p hq hr
  obtain ⟨hb,hbd⟩ := chord_smooth_closed p hq hr
  have hs : ContDiffAt ℝ ∞ (correction p) z :=
    (smooth_complement joinBump).contDiffAt.smul (ha.sub hb)
  refine ⟨hs,?_⟩
  by_cases hshort : ‖z.1.2‖ < 7
  · refine (extDeriv_eq_within (β := 0) (hs.differentiableAt (by simp)) (differentiableAt_const _)
      (S := onSquare) ⟨⟨hq,trivial⟩,trivial⟩ (unique_onSquare _ ⟨⟨hq,trivial⟩,trivial⟩) ?_).trans hzero
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (((continuous_snd.comp continuous_fst).norm.continuousAt (x := z)).eventually_lt_const hshort)]
      with w hw hw'
    exact correction_short p hw.1.1 hw'
  · have he : correction p =ᶠ[𝓝 z] fun w ↦ moved p w - chordDifference p w := by
      filter_upwards [complement_near_one joinBump (z := z) (by change 6 < ‖_‖; linarith)] with w hw
      simp [correction,hw]
    exact he.extDeriv_eq.trans (closed_sub (ha.differentiableAt (by simp))
      (hb.differentiableAt (by simp)) had hbd)
theorem correction_exterior (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hne : z.2.1 ≠ z.2.2) (hfar : 50 < max ‖z.2.1‖ ‖z.2.2‖) :
    correction p (toChord z) = -(chordDifference p (toChord z)) := by
  let w := toChord z
  change correction p w = -(chordDifference p w)
  by_cases hr : 10 < ‖w.1.2‖
  · simp [correction,moved_large p hr,(complement_near_one joinBump (z := w)
      (by change 6 < ‖_‖; linarith)).self_of_nhds]
  · have hh : ‖z.2.2‖ ≤ ‖z.2.1‖ + ‖w.1.2‖ := by simpa [w,toChord] using norm_add_le z.2.1 (z.2.2-z.2.1)
    have hm : 30 < ‖w.2‖ := by change 30 < ‖z.2.1‖; rcases lt_max_iff.mp hfar with h|h <;> linarith
    have h0 : chordDifference p w = 0 := chord_far p hq (sub_ne_zero.mpr hne.symm) (by linarith)
    have hl : |complement shiftBump w| ≤ 1 := by
      rw [abs_le]; dsimp [complement,radial]
      constructor <;> linarith [shiftBump.le_one (x := w.1.2),shiftBump.nonneg (x := w.1.2)]
    have hk : |radial scaleBump w| ≤ 1 := by
      rw [radial,abs_of_nonneg scaleBump.nonneg]; exact scaleBump.le_one
    have ht : moved p w = 0 := transport_zero_far hl hk (source_support p w.1) (by linarith)
    simp [correction,ht,h0]
end
end Submission.Obl.Configuration__existsClutchingPropagator
end
section
namespace Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Lib TetrahedronIntegral Set Filter Topology
open scoped ContDiff unitInterval
noncomputable section
abbrev SideChart := ℝ × E × E
structure Seam (p : SmoothLoop) where
  side : ℝ → Base
  chart : ℝ × E → E
  smooth : ContDiff ℝ ∞ side
  mem : ∀ t ∈ Icc 0 1, side t ∈ square
  trace : SideTrace (localAngular p) side chart
  chord : ∀ (t : ℝ) (x y : E), exteriorDifference p (side t,x,y) = chart (t,y) - chart (t,x)
def insertSide {p : SmoothLoop} (S : Seam p) (w : SideChart) : PairChart := (S.side w.1,w.2)
theorem smooth_insertSide {p : SmoothLoop} (S : Seam p) : ContDiff ℝ ∞ (insertSide S) :=
  (S.smooth.comp contDiff_fst).prodMk contDiff_snd
def bottomSeam (p : SmoothLoop) : Seam p where
  side t := (0,t)
  chart := Prod.snd
  smooth := by fun_prop
  mem := fun _ ht ↦ ⟨⟨le_rfl,zero_le_one⟩,ht⟩
  trace := bottom_localAngular p
  chord := by simp [exteriorDifference]
def topSeam (p : SmoothLoop) : Seam p where
  side t := (1,t)
  chart := p.motion
  smooth := by fun_prop
  mem := fun _ ht ↦ ⟨⟨zero_le_one,le_rfl⟩,ht⟩
  trace := top_localAngular p
  chord := by simp [exteriorDifference]
def basedSeam (p : SmoothLoop) (t : I) (ht : p.path t = FramedDisk.basepoint 4) : Seam p where
  side s := (s,t)
  chart := Prod.snd
  smooth := by fun_prop
  mem := fun _ hs ↦ ⟨hs,t.property⟩
  trace := basedSide_localAngular p ht
  chord := by
    intro s x y
    have he : ∀ x, p.motion (t,x) = x := congrFun (motion_at_based_time p ht)
    simp [exteriorDifference,he]
theorem difference_trace {p : SmoothLoop} (S : Seam p) {w : SideChart}
    (ht : w.1 ∈ Icc 0 1) (hne : w.2.1 ≠ w.2.2) :
    pull (insertSide S) (differenceForm p) w = 0 := by
  unfold differenceForm
  rw [pull_sub]
  apply sub_eq_zero.mpr
  have he : exteriorDifference p ∘ insertSide S =
      fun z : SideChart ↦ S.chart (z.1,z.2.2) - S.chart (z.1,z.2.1) :=
    funext fun z ↦ S.chord z.1 z.2.1 z.2.2
  change _ = pull (insertSide S) (pull (exteriorDifference p) DiskAngular.normalizedAngular) w
  rw [pull_compose _ ((smooth_insertSide S).differentiable (by simp) _)
    ((smooth_exteriorDifference p).differentiable (by simp) _),he]
  exact S.trace w ht hne
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem pull_chord_on_side {p : SmoothLoop} (S : Seam p)
    {f : X → ChordChart} {τ : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hτ : DifferentiableAt ℝ τ x)
    (hbase : ∀ y, (f y).1.1 = S.side (τ y)) (ht : τ x ∈ Icc 0 1) (hn : (f x).1.2 ≠ 0) :
    pull f (chordDifference p) x = 0 := by
  let g (y : X) : SideChart := (τ y,(fromChord (f y)).2)
  have hg : DifferentiableAt ℝ g x := hτ.prodMk
    (((smooth_fromChord.differentiable (by simp) _).comp x hf).snd)
  have he : fromChord ∘ f = insertSide S ∘ g := funext fun y ↦ Prod.ext (hbase y) rfl
  change pull f (pull fromChord (differenceForm p)) x = _
  rw [pull_compose _ hf (smooth_fromChord.differentiable (by simp) _),he,
    ← pull_compose _ hg ((smooth_insertSide S).differentiable (by simp) _)]
  have hne : (g x).2.1 ≠ (g x).2.2 := by simpa [g,fromChord] using hn
  change (pull (insertSide S) (differenceForm p) (g x)).compContinuousLinearMap _ = _
  rw [difference_trace S ht hne]
  ext1; rfl
theorem pull_correction_on_side {p : SmoothLoop} (S : Seam p)
    {f : X → ChordChart} {τ : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hτ : DifferentiableAt ℝ τ x)
    (hbase : ∀ y, (f y).1.1 = S.side (τ y)) (ht : τ x ∈ Icc 0 1) (hn : (f x).1.2 ≠ 0) :
    pull f (correction p) x = 0 := by
  have hq : (f x).1.1 ∈ square := (hbase x) ▸ S.mem _ ht
  by_cases h : ‖(f x).1.2‖ < 7
  · change (correction p (f x)).compContinuousLinearMap _ = _
    rw [correction_short p hq h]
    ext1; rfl
  have hr : 4 < ‖(f x).1.2‖ := by linarith
  unfold correction
  rw [pull_smul,pull_sub,pull_chord_on_side S hf hτ hbase ht hn]
  have hm : pull f (moved p) x = 0 := by
    apply pull_transport_zero (smooth_complement _) (smooth_radial _) (fun b ↦ source_smooth p hq hr)
    intro a hk
    let F := sample (complement shiftBump) (radial scaleBump) a
    have hF : DifferentiableAt ℝ F (f x) :=
      ((smoothAt_sample (smooth_complement _).contDiffAt (smooth_radial _).contDiffAt hk a).comp
        (f x) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    rw [pull_compose _ hf hF]
    change pull (F ∘ f) (fun z : ChordChart ↦ supportBump z.2 • chordDifference p z) x = _
    rw [pull_smul,pull_chord_on_side S (hF.comp x hf) hτ (fun y ↦ hbase y) ht hn,smul_zero]
  rw [hm,sub_self,smul_zero]
end
end Submission.Obl.Configuration__existsClutchingPropagator
end
section
namespace Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Lib TetrahedronIntegral NormedSpace Filter Topology
open scoped ContDiff unitInterval
noncomputable section
def exchange (z : PairChart) : PairChart := (z.1,z.2.swap)
def polarPair (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1+z.2.2.1 • z.2.2.2)
theorem smooth_exchange : ContDiff ℝ ∞ exchange := by
  change ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1,z.2.2,z.2.1))
  fun_prop
theorem smooth_polarPair : ContDiff ℝ ∞ polarPair := by unfold polarPair; fun_prop
theorem polarPair_pairPolar : polarPair ∘ pairPolar = id := by
  funext z
  simp [polarPair,pairPolar,norm_smul_normalize]
theorem pull_id {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (η : ThreeForm X) (x : X) :
    pull id η x = η x := by
  unfold pull
  rw [fderiv_id]
  rfl
theorem pull_eq_of_value {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) {α β : ThreeForm Y} {x : X}
    (he : α (f x) = β (f x)) : pull f α x = pull f β x := by simp only [pull,he]
def pairCorrection (p : SmoothLoop) := pull toChord (correction p)
def symmetricCorrection (p : SmoothLoop) (z : PairChart) :=
  (1/2 : ℝ) • (pairCorrection p z + pull exchange (pairCorrection p) z)
def polarForm (p : SmoothLoop) (z : PolarChart) :=
  localAngular p z + pull polarPair (symmetricCorrection p) z
theorem pairCorrection_smooth_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) :
    ContDiffAt ℝ ∞ (pairCorrection p) z ∧ extDeriv (pairCorrection p) z = 0 := by
  obtain ⟨hs,hd⟩ := correction_smooth_closed p (z := toChord z) hq
  exact ⟨smoothAt_pull hs smooth_toChord.contDiffAt,closed_pull smooth_toChord.contDiffAt hs hd⟩
theorem symmetricCorrection_smooth_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) :
    ContDiffAt ℝ ∞ (symmetricCorrection p) z ∧ extDeriv (symmetricCorrection p) z = 0 := by
  obtain ⟨ha,hda⟩ := pairCorrection_smooth_closed p hq
  obtain ⟨hs,hd⟩ := pairCorrection_smooth_closed p (z := exchange z) hq
  have hb := smoothAt_pull hs smooth_exchange.contDiffAt
  have hdb := closed_pull smooth_exchange.contDiffAt hs hd
  refine ⟨(contDiffAt_const (c := (1/2:ℝ))).smul (ha.add hb),?_⟩
  refine (extDeriv_fun_smul (x := z) (1/2:ℝ) (fun y ↦ pairCorrection p y + pull exchange (pairCorrection p) y)).trans ?_
  rw [extDeriv_fun_add (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)),
    hda,hdb,add_zero,smul_zero]
theorem polarForm_interior (p : SmoothLoop) {z : PairChart} (hne : z.2.1 ≠ z.2.2) :
    interior (polarForm p) z = innerForm p z + symmetricCorrection p z := by
  change pull pairPolar (fun w ↦ localAngular p w + pull polarPair (symmetricCorrection p) w) z = _
  rw [pull_add,pull_compose _ ((smoothAt_pairPolar hne).differentiableAt (by simp))
    (smooth_polarPair.differentiable (by simp) _),polarPair_pairPolar,pull_id]
  rfl
theorem polarForm_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hne : z.2.1 ≠ z.2.2) :
    extDeriv (interior (polarForm p)) z = 0 := by
  have he : interior (polarForm p) =ᶠ[𝓝 z] fun w ↦ innerForm p w + symmetricCorrection p w := by
    have h : IsOpen {w : PairChart | w.2.1 ≠ w.2.2} := isOpen_ne_fun
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    filter_upwards [h.mem_nhds hne] with w hw
    exact polarForm_interior p hw
  obtain ⟨hs,hd⟩ := symmetricCorrection_smooth_closed p hq
  rw [he.extDeriv_eq,extDeriv_fun_add ((smooth_inner p hq hne).differentiableAt (by simp))
    (hs.differentiableAt (by simp)),hd,add_zero]
  exact closed_interior_localAngular p z hq hne
theorem symmetricCorrection_exchange (p : SmoothLoop) (z : PairChart) :
    pull exchange (symmetricCorrection p) z = symmetricCorrection p z := by
  change pull exchange (fun w ↦ (1/2:ℝ) • (pairCorrection p w + pull exchange (pairCorrection p) w)) z = _
  rw [pull_smul,pull_add,pull_compose _ (smooth_exchange.differentiable (by simp) _)
    (smooth_exchange.differentiable (by simp) _),show exchange ∘ exchange = id from rfl,pull_id]
  exact congrArg ((1/2:ℝ) • ·) (add_comm ..)
theorem polarForm_symmetric (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hne : z.2.1 ≠ z.2.2) :
    pull exchange (interior (polarForm p)) z = interior (polarForm p) z := by
  have he := pull_eq_of_value exchange (β := fun w ↦ innerForm p w + symmetricCorrection p w)
    (polarForm_interior p (z := exchange z) hne.symm)
  rw [he,pull_add,symmetricCorrection_exchange,polarForm_interior p hne]
  exact congrArg (· + symmetricCorrection p z) (symmetric_interior_localAngular p z hq hne)
theorem symmetricCorrection_diagonal (p : SmoothLoop) (q : Base) (a : E) :
    symmetricCorrection p (q,a,a) = 0 := by
  have hc := (correction_near_short p (z := toChord (q,a,a)) (by simp [toChord])).self_of_nhds
  have he : pairCorrection p (q,a,a) = 0 := by
    change (correction p (toChord (q,a,a))).compContinuousLinearMap _ = _
    rw [hc]
    ext1; rfl
  have hex : pull exchange (pairCorrection p) (q,a,a) = 0 := by
    change (pairCorrection p (q,a,a)).compContinuousLinearMap _ = _
    rw [he]
    ext1; rfl
  simp [symmetricCorrection,he,hex]
theorem polarForm_collision (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) (polarForm p) z =
    pull (fun w : PairChart ↦ p.frame (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  refine (pull_eq_of_value _ (β := localAngular p) ?_).trans (collision_localAngular p z hq hu)
  unfold polarForm
  rw [add_eq_left]
  unfold pull polarPair
  simp only [zero_smul,add_zero,symmetricCorrection_diagonal]
  ext1; rfl
theorem pairCorrection_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) (hR : 50 < max ‖z.2.1‖ ‖z.2.2‖) :
    pairCorrection p z = -(differenceForm p z) := by
  have h : pairCorrection p z = -pull toChord (chordDifference p) z := by
    unfold pairCorrection pull
    rw [correction_exterior p hq hn hR]
    ext1; rfl
  rw [chordDifference,pull_compose _ (smooth_toChord.differentiable (by simp) _)
    (smooth_fromChord.differentiable (by simp) _),fromChord_toChord,pull_id] at h
  exact h
theorem farForm_exchange (p : SmoothLoop) (z : PairChart) :
    pull exchange (farForm p) z = farForm p z := by
  have he : exteriorDifference p ∘ exchange = fun w ↦ -exteriorDifference p w :=
    funext fun w ↦ (neg_sub ..).symm
  unfold farForm
  rw [pull_compose _ (smooth_exchange.differentiable (by simp) _)
    ((smooth_exteriorDifference p).differentiable (by simp) _),he]
  by_cases h : exteriorDifference p z = 0
  · ext v
    simp [pull,h,DiskAngular.normalizedAngular,DiskAngular.angular]
  · exact pull_angular_neg ((smooth_exteriorDifference p).differentiable (by simp) _) h
theorem polarForm_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) (hR : 50 < max ‖z.2.1‖ ‖z.2.2‖) :
    interior (polarForm p) z = farForm p z := by
  have hR' : 50 < max ‖(exchange z).2.1‖ ‖(exchange z).2.2‖ := by simpa [exchange,max_comm] using hR
  have he : pull exchange (pairCorrection p) z = -pull exchange (differenceForm p) z := by
    unfold pull
    rw [pairCorrection_far p (z := exchange z) hq hn.symm hR']
    ext1; rfl
  have hD : pull exchange (differenceForm p) z = differenceForm p z := by
    unfold differenceForm
    rw [pull_sub,farForm_exchange]
    rw [show pull exchange (innerForm p) z = innerForm p z from symmetric_interior_localAngular p z hq hn]
  rw [polarForm_interior p hn,symmetricCorrection,pairCorrection_far p hq hn hR,he,hD,differenceForm]
  module
theorem polarForm_seam {p : SmoothLoop} (S : Seam p) : SideTrace (polarForm p) S.side S.chart := by
  intro w ht hn
  let G := insertSide S
  have hg := (smooth_insertSide S).differentiable (by simp) w
  have raw {g : SideChart → PairChart} (h : DifferentiableAt ℝ g w)
      (hb : ∀ y, (g y).1 = S.side y.1) (hne : (g w).2.1 ≠ (g w).2.2) :
      pull g (pairCorrection p) w = 0 := by
    unfold pairCorrection
    rw [pull_compose _ h (smooth_toChord.differentiable (by simp) _)]
    exact pull_correction_on_side S ((smooth_toChord.differentiable (by simp) _).comp w h)
      differentiableAt_fst hb ht (sub_ne_zero.mpr hne.symm)
  have hs : pull G (symmetricCorrection p) w = 0 := by
    unfold symmetricCorrection
    rw [pull_smul,pull_add,pull_compose _ hg (smooth_exchange.differentiable (by simp) _),
      raw hg (fun _ ↦ rfl) hn,
      raw ((smooth_exchange.differentiable (by simp) _).comp w hg) (fun _ ↦ rfl) hn.symm,
      add_zero,smul_zero]
  have he := pull_eq_of_value G (β := fun y ↦ innerForm p y + symmetricCorrection p y)
    (polarForm_interior p (z := G w) hn)
  change pull G _ w = _
  rw [he,pull_add,hs,add_zero]
  exact S.trace w ht hn
theorem exists_propagator (p : SmoothLoop) : Nonempty (Propagator p) := by
  refine ⟨⟨polarForm p,?_,fun _ hq hn ↦ polarForm_closed p hq hn,
    fun _ hq hn ↦ polarForm_symmetric p hq hn,fun _ hq hu ↦ polarForm_collision p hq hu,
    ⟨50,by norm_num,fun _ hq hn hR ↦ polarForm_far p hq hn hR⟩,
    polarForm_seam (bottomSeam p),polarForm_seam (topSeam p),
    polarForm_seam (basedSeam p 0 p.path.source),polarForm_seam (basedSeam p 1 p.path.target)⟩⟩
  intro z hq _ hu
  have hn : z.2.2.2 ≠ 0 := by intro he; simp [he] at hu
  exact (smooth_localAngular p hq hn).add (smoothAt_pull
    (symmetricCorrection_smooth_closed p (z := polarPair z) hq).1 smooth_polarPair.contDiffAt)
end
end Submission.Obl.Configuration__existsClutchingPropagator
theorem Submission.Configuration.existsClutchingPropagator :
    ∀ p : Submission.Lib.TetrahedronIntegral.SmoothLoop,
      Nonempty (Submission.Lib.TetrahedronIntegral.Propagator p) :=
  Submission.Obl.Configuration__existsClutchingPropagator.exists_propagator
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport
open Set Filter Topology MeasureTheory NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff
noncomputable section
abbrev Shape := Base × ℝ × E
abbrev Chart := (ℝ × Shape) × E
abbrev PolarCylinder := ℝ × PolarChart
def polar (z : Chart) : PolarChart := (z.1.2.1,z.2,z.1.2.2)
def collect (z : PolarCylinder) : Chart := ((z.1,z.2.1,z.2.2.2),z.2.2.1)
def times (z : Chart) : ℝ := z.1.1
theorem smooth_polar : ContDiff ℝ ∞ polar := by unfold polar; fun_prop
theorem smooth_collect : ContDiff ℝ ∞ collect := by unfold collect; fun_prop
theorem smooth_times : ContDiff ℝ ∞ times := by unfold times; fun_prop
def region : Set Chart := (univ ×ˢ (square ×ˢ (Ici 0 ×ˢ ({0} : Set E)ᶜ))) ×ˢ univ
theorem unique_region : UniqueDiffOn ℝ region := by
  have hu : UniqueDiffOn ℝ (({0} : Set E)ᶜ) := isOpen_compl_singleton.uniqueDiffOn
  have hq : UniqueDiffOn ℝ square := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  exact (uniqueDiffOn_univ.prod (hq.prod ((uniqueDiffOn_Ici 0).prod hu))).prod uniqueDiffOn_univ
theorem region_valid {z : Chart} (hz : z ∈ region) : CanonicalPolar.Valid (polar z) :=
  ⟨hz.1.2.1,hz.1.2.2.1,hz.1.2.2.2⟩
theorem mem_region {z : Chart} (hz : CanonicalPolar.Valid (polar z)) : z ∈ region :=
  ⟨⟨trivial,hz.1,hz.2.1,hz.2.2⟩,trivial⟩
variable {p : SmoothLoop}
def spatialBump (u v : Propagator p) : ContDiffBump (0 : E) :=
  ⟨CanonicalPolar.bound u v + 1, CanonicalPolar.bound u v + 2,
    by linarith [CanonicalPolar.one_lt_bound u v], by linarith⟩
def input (u v : Propagator p) (z : Chart) := spatialBump u v z.2 • pull polar (CanonicalPolar.difference u v) z
theorem input_eq (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    input u v z = pull polar (CanonicalPolar.difference u v) z := by
  by_cases h : ‖z.2‖ ≤ CanonicalPolar.bound u v + 1
  · have h1 := (spatialBump u v).one_of_mem_closedBall (x := z.2) (by simpa [spatialBump] using h)
    simp [input,h1]
  · have he := Prism.pull_eq_zero (f := polar) (x := z) (CanonicalPolar.difference_support u v hz
      (by change CanonicalPolar.bound u v < ‖z.2‖; linarith))
    change spatialBump u v z.2 • Prism.pull polar (CanonicalPolar.difference u v) z =
      Prism.pull polar (CanonicalPolar.difference u v) z
    rw [he, smul_zero]
theorem input_support (u v : Propagator p) (q : ℝ × Shape) (b : E) (h : CanonicalPolar.bound u v + 2 < ‖b‖) :
    input u v (q,b) = 0 := by
  have h0 := (spatialBump u v).zero_of_le_dist (x := b) (by simpa [spatialBump] using h.le)
  simp [input,h0]
theorem smooth_input (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    ContDiffAt ℝ ∞ (input u v) z := ((spatialBump u v).contDiff.comp contDiff_snd).contDiffAt.smul
      (AngularPullback.contDiffAt_pull smooth_polar.contDiffAt (CanonicalPolar.smooth_difference u v hz))
theorem closed_input (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    extDeriv (input u v) z = 0 := by
  have hr := mem_region hz
  have hreg := CanonicalPolar.smooth_difference u v hz
  refine (IntervalPrimitive.extDeriv_congr hr (unique_region z hr) (smooth_input u v hz)
    (Prism.smooth_pull smooth_polar.contDiffAt hreg) (fun _ hw ↦ input_eq u v (region_valid hw))).trans ?_
  rw [Prism.extDeriv_pull smooth_polar.contDiffAt hreg]
  exact Prism.pull_eq_zero (CanonicalPolar.closed_difference u v hz)
def shift (z : Chart) : ℝ := Real.smoothTransition (8 * times z - 1)
def factor (z : Chart) : ℝ := 1 - Real.smoothTransition (8 * times z - 4)
theorem smooth_shift : ContDiff ℝ ∞ shift :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul smooth_times).sub contDiff_const)
theorem smooth_factor : ContDiff ℝ ∞ factor :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul smooth_times).sub contDiff_const))
theorem factor_nonneg (z : Chart) : 0 ≤ factor z := sub_nonneg.mpr (Real.smoothTransition.le_one _)
theorem factor_le_one (z : Chart) : factor z ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
theorem shift_near_one {z : Chart} (h : factor z = 0) : shift =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have ht : (1/4:ℝ) < times z := by
    by_contra! ht
    have he : Real.smoothTransition (8*times z-4) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [factor,he] at h
  filter_upwards [smooth_times.continuous.continuousAt.eventually_const_lt ht] with w hw
  exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*times w - 1)
def moved (u v : Propagator p) : ThreeForm Chart := transport shift factor (input u v)
theorem moved_regular (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    ContDiffAt ℝ ∞ (moved u v) z ∧ extDeriv (moved u v) z = 0 := by
  apply transport_smooth_closed smooth_shift smooth_factor factor_nonneg shift_near_one
    (fun _ ↦ smooth_input u v hz) (fun _ ↦ closed_input u v hz) (input_support u v)
theorem moved_start (u v : Propagator p) {z : Chart} (ht : times z = 0) (hz : CanonicalPolar.Valid (polar z)) :
    moved u v z = pull polar (CanonicalPolar.difference u v) z := by
  refine (transport_identity (z := z) (l := shift) (k := factor) ?_ ?_ (input u v)).trans (input_eq u v hz)
  · filter_upwards [smooth_times.continuous.continuousAt.eventually_lt_const
      (show times z < (1/8:ℝ) by rw [ht]; norm_num)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith : 8*times y - 1 ≤ 0)
  · filter_upwards [smooth_times.continuous.continuousAt.eventually_lt_const
      (show times z < (1/2:ℝ) by rw [ht]; norm_num)] with y hy
    simp [factor,Real.smoothTransition.zero_of_nonpos (by linarith : 8*times y-4 ≤ 0)]
theorem moved_finish (u v : Propagator p) {z : Chart} (ht : times z = 1) : moved u v z = 0 := by
  have h : factor z = 0 := by
    rw [factor, ht, Real.smoothTransition.one_of_one_le (by norm_num : 1 ≤ 8*(1:ℝ)-4), sub_self]
  simp [moved,transport,h]
theorem moved_outside (u v : Propagator p) {z : Chart} (h : CanonicalPolar.bound u v + 4 < ‖z.2‖) :
    moved u v z = 0 := by
  apply transport_zero_far (l := shift) (k := factor) _ _ (input_support u v z.1) (by linarith)
  · rw [shift, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [abs_of_nonneg (factor_nonneg z)]
    exact factor_le_one z
theorem moved_large_radius (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z))
    (hr : 2 * CanonicalPolar.bound u v < z.1.2.2.1) : moved u v z = 0 := by
  unfold moved transport
  split_ifs with h
  · rfl
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a _
  let y := sample shift factor a z
  have he : input u v y = 0 := by
    rw [input_eq u v (z := y) hz]
    exact Prism.pull_eq_zero (CanonicalPolar.difference_large_radius u v (z := polar y) hz hr)
  change kernel a • (input u v y).compContinuousLinearMap _ = 0
  rw [he]
  ext v
  exact mul_zero _
variable {Y D : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem smooth_sample_comp {g : Y → Chart} {x : Y} (a : E) (hg : ContDiffAt ℝ ∞ g x)
    (hk : factor (g x) ≠ 0) : ContDiffAt ℝ ∞ (sample shift factor a ∘ g) x :=
  (smoothAt_sample smooth_shift.contDiffAt smooth_factor.contDiffAt hk a).comp x (f := fun y ↦ (g y,a)) (hg.prodMk contDiffAt_const)
theorem moved_face_zero (u v : Propagator p) {g : Y → Chart} {x : Y} (hg : ContDiffAt ℝ ∞ g x)
    (hz : CanonicalPolar.Valid (polar (g x))) {f : D → PolarChart} (hf : ContDiff ℝ ∞ f)
    (J : E → Y → D) (hJ : ∀ a, factor (g x) ≠ 0 → ContDiffAt ℝ ∞ (J a) x)
    (he : ∀ a, polar ∘ (sample shift factor a ∘ g) = f ∘ J a)
    (h0 : ∀ a, factor (g x) ≠ 0 → pull f (CanonicalPolar.difference u v) (J a x) = 0) :
    pull g (moved u v) x = 0 := by
  apply pull_transport_zero smooth_shift smooth_factor (fun _ ↦ smooth_input u v hz)
  intro a hk
  have hs := smooth_sample_comp a hg hk
  have hs' := smooth_sample_comp (g := id) a (x := g x) contDiffAt_id hk
  have heval := pull_eq_of_value (sample shift factor a ∘ g) (x := x)
    (input_eq u v (z := sample shift factor a (g x)) hz)
  calc
    _ = pull (sample shift factor a ∘ g) (input u v) x :=
      AngularPullback.pull_comp _ (hg.differentiableAt (by simp)) (hs'.differentiableAt (by simp))
    _ = pull (sample shift factor a ∘ g) (pull polar (CanonicalPolar.difference u v)) x := heval
    _ = pull (polar ∘ (sample shift factor a ∘ g)) (CanonicalPolar.difference u v) x :=
      AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) (smooth_polar.differentiable (by simp) _)
    _ = pull (J a) (pull f (CanonicalPolar.difference u v)) x := by
      rw [he, AngularPullback.pull_comp _ ((hJ a hk).differentiableAt (by simp)) (hf.differentiable (by simp) _)]
    _ = 0 := Prism.pull_eq_zero (h0 a hk)
def form (u v : Propagator p) : ThreeForm PolarCylinder := pull collect (moved u v)
theorem form_regular (u v : Propagator p) {z : PolarCylinder} (hz : CanonicalPolar.Valid z.2) :
    ContDiffAt ℝ ∞ (form u v) z ∧ extDeriv (form u v) z = 0 := by
  obtain ⟨hs,hd⟩ := moved_regular u v (z := collect z) hz
  exact ⟨AngularPullback.contDiffAt_pull smooth_collect.contDiffAt hs,
    closed_pull smooth_collect.contDiffAt hs hd⟩
theorem form_start (u v : Propagator p) {z : PolarCylinder} (ht : z.1 = 0) (hz : CanonicalPolar.Valid z.2) :
    form u v z = pull Prod.snd (CanonicalPolar.difference u v) z := by
  have h := pull_eq_of_value collect (x := z) (moved_start u v (z := collect z) ht hz)
  exact h.trans (AngularPullback.pull_comp _ (smooth_collect.differentiable (by simp) z)
    (smooth_polar.differentiable (by simp) _))
theorem form_finish (u v : Propagator p) {z : PolarCylinder} (ht : z.1 = 1) : form u v z = 0 :=
  Prism.pull_eq_zero (moved_finish u v (z := collect z) ht)
def cylCollision (w : ℝ × PairChart) : PolarCylinder := (w.1,CanonicalPolar.collision w.2)
def cylSide (i : Fin 4) (w : ℝ × CanonicalPolar.SidePolar) : PolarCylinder := (w.1,CanonicalPolar.polarSide i w.2)
theorem smooth_cylCollision : ContDiff ℝ ∞ cylCollision :=
  contDiff_fst.prodMk (CanonicalPolar.smooth_collision.comp contDiff_snd)
theorem smooth_cylSide (i : Fin 4) : ContDiff ℝ ∞ (cylSide i) :=
  contDiff_fst.prodMk ((CanonicalPolar.smooth_polarSide i).comp contDiff_snd)
theorem form_collision (u v : Propagator p) {w : ℝ × PairChart} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull cylCollision (form u v) w = 0 := by
  let g := collect ∘ cylCollision
  let J (a : E) (z : ℝ × PairChart) : PairChart := (z.2.1,(sample shift factor a (g z)).2,z.2.2.2)
  have hg : ContDiff ℝ ∞ g := smooth_collect.comp smooth_cylCollision
  unfold form
  rw [AngularPullback.pull_comp _ (smooth_cylCollision.differentiable (by simp) w) (smooth_collect.differentiable (by simp) _)]
  apply moved_face_zero u v (g := g) hg.contDiffAt ⟨hq,le_rfl,hu⟩ CanonicalPolar.smooth_collision J
  · intro a hk
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.1) w).prodMk
      ((smooth_sample_comp a hg.contDiffAt hk).snd.prodMk (by fun_prop))
  · intro a; rfl
  · intro a _
    exact CanonicalPolar.difference_collision u v (z := J a w) hq hu
theorem form_side (u v : Propagator p) (i : Fin 4) {w : ℝ × CanonicalPolar.SidePolar}
    (ht : w.2.1 ∈ Icc 0 1) (hr : 0 ≤ w.2.2.2.1) (hu : w.2.2.2.2 ≠ 0) :
    pull (cylSide i) (form u v) w = 0 := by
  let g := collect ∘ cylSide i
  let J (a : E) (z : ℝ × CanonicalPolar.SidePolar) : CanonicalPolar.SidePolar :=
    (z.2.1,(sample shift factor a (g z)).2,z.2.2.2)
  have hg : ContDiff ℝ ∞ g := smooth_collect.comp (smooth_cylSide i)
  unfold form
  rw [AngularPullback.pull_comp _ ((smooth_cylSide i).differentiable (by simp) w) (smooth_collect.differentiable (by simp) _)]
  apply moved_face_zero u v (g := g) hg.contDiffAt ⟨CanonicalPolar.side_mem i ht,hr,hu⟩
    (CanonicalPolar.smooth_polarSide i) J
  · intro a hk
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ × CanonicalPolar.SidePolar ↦ z.2.1) w).prodMk
      ((smooth_sample_comp a hg.contDiffAt hk).snd.prodMk (by fun_prop))
  · intro a; rfl
  · intro a _
    exact CanonicalPolar.difference_side u v i (z := J a w) ht hr hu
def radiusBound (u v : Propagator p) : ℝ := 3*CanonicalPolar.bound u v + 4
theorem form_far (u v : Propagator p) (a : ℝ) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2)
    (hfar : radiusBound u v < ExteriorModel.extent z) : form u v (a,LocalPropagator.polarCoords z) = 0 := by
  let Z := collect (a,LocalPropagator.polarCoords z)
  change Prism.pull collect (moved u v) (a,LocalPropagator.polarCoords z) = 0
  apply Prism.pull_eq_zero
  change moved u v Z = 0
  by_cases h : 2*CanonicalPolar.bound u v < ‖z.2.2-z.2.1‖
  · exact moved_large_radius u v ⟨hq,norm_nonneg _,(normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)⟩ h
  · apply moved_outside
    change CanonicalPolar.bound u v + 4 < ‖z.2.1‖
    have hxy : ‖z.2.2‖ ≤ ‖z.2.2-z.2.1‖ + ‖z.2.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z.2.2-z.2.1) z.2.1
    change 3*CanonicalPolar.bound u v + 4 < max ‖z.2.1‖ ‖z.2.2‖ at hfar
    rcases lt_max_iff.mp hfar with hh | hh <;> linarith [CanonicalPolar.one_lt_bound u v]
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff
noncomputable section
abbrev Pairs := ℝ × PairChart
abbrev Polars := ℝ × PolarChart
def coordinates (z : Pairs) : Polars := (z.1,LocalPropagator.polarCoords z.2)
def exchangePair (z : Pairs) : Pairs := (z.1,exchange z.2)
def reversePolar (z : PolarChart) : PolarChart := (z.1,z.2.1+z.2.2.1 • z.2.2.2,z.2.2.1,-z.2.2.2)
def exchangePolar (z : Polars) : Polars := (z.1,reversePolar z.2)
def reparam {X : Type*} (h : ℝ → ℝ) (z : ℝ × X) : ℝ × X := (h z.1,z.2)
theorem smooth_coords {z : Pairs} (hd : z.2.2.1 ≠ z.2.2.2) : ContDiffAt ℝ ∞ coordinates z :=
  contDiffAt_fst.prodMk ((LocalPropagator.smooth_polarCoords hd).comp z contDiffAt_snd)
theorem smooth_exchangePair : ContDiff ℝ ∞ exchangePair :=
  contDiff_fst.prodMk (smooth_exchange.comp contDiff_snd)
theorem smooth_reversePolar : ContDiff ℝ ∞ reversePolar := by unfold reversePolar; fun_prop
theorem smooth_exchangePolar : ContDiff ℝ ∞ exchangePolar :=
  contDiff_fst.prodMk (smooth_reversePolar.comp contDiff_snd)
theorem smooth_reparam {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (reparam (X := X) h) :=
  (hh.comp contDiff_fst).prodMk contDiff_snd
theorem reverse_valid {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    CanonicalPolar.Valid (reversePolar z) := ⟨hz.1,hz.2.1,neg_ne_zero.mpr hz.2.2⟩
theorem exchange_coordinates : exchangePolar ∘ coordinates = coordinates ∘ exchangePair := by
  funext z
  change (z.1,reversePolar (LocalPropagator.polarCoords z.2)) =
    (z.1,LocalPropagator.polarCoords (exchange z.2))
  simp only [reversePolar,LocalPropagator.polarCoords,exchange,Prod.swap,norm_smul_normalize,add_sub_cancel]
  rw [norm_sub_rev z.2.2.2 z.2.2.1, ← normalize_neg,neg_sub]
theorem exchange_twice : exchangePolar ∘ exchangePolar = id := by
  funext z
  simp [exchangePolar,reversePolar,smul_neg]
variable {W X Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
theorem pull_commute {f : W → X} {g : X → Z} {j : W → Y} {l : Y → Z} (a : ThreeForm Z) {w : W}
    (he : g ∘ f = l ∘ j) (hf : ContDiffAt ℝ ∞ f w) (hg : ContDiffAt ℝ ∞ g (f w))
    (hj : ContDiffAt ℝ ∞ j w) (hl : ContDiffAt ℝ ∞ l (j w)) :
    pull f (pull g a) w = pull j (pull l a) w := by
  rw [AngularPullback.pull_comp _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    AngularPullback.pull_comp _ (hj.differentiableAt (by simp)) (hl.differentiableAt (by simp)),he]
def timed {p : SmoothLoop} (u v : Propagator p) (h : ℝ → ℝ) : ThreeForm Polars :=
  pull (reparam h) (EndTransport.form u v)
def sym (a : ThreeForm Polars) (z : Polars) := (1/2:ℝ) • (a z + pull exchangePolar a z)
theorem sym_exchange (a : ThreeForm Polars) (z : Polars) : pull exchangePolar (sym a) z = sym a z := by
  unfold sym
  rw [pull_smul,pull_add,AngularPullback.pull_comp _ (smooth_exchangePolar.differentiable (by simp) _)
    (smooth_exchangePolar.differentiable (by simp) _),exchange_twice,pull_id]
  exact congrArg ((1/2:ℝ) • ·) (add_comm ..)
theorem pair_sym_exchange (a : ThreeForm Polars) {z : Pairs} (hd : z.2.2.1 ≠ z.2.2.2) :
    pull exchangePair (ClutchingCylinder.pairForm (sym a)) z = ClutchingCylinder.pairForm (sym a) z := by
  change pull exchangePair (pull coordinates (sym a)) z = _
  have h := pull_commute (sym a) (w := z) exchange_coordinates.symm
    smooth_exchangePair.contDiffAt (smooth_coords (z := exchangePair z) hd.symm) (smooth_coords hd) smooth_exchangePolar.contDiffAt
  exact h.trans (pull_eq_of_value coordinates (sym_exchange a (coordinates z)))
variable {p : SmoothLoop}
theorem timed_regular (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {z : Polars}
    (hz : CanonicalPolar.Valid z.2) : ContDiffAt ℝ ∞ (timed u v h) z ∧ extDeriv (timed u v h) z = 0 := by
  obtain ⟨hs,hd⟩ := EndTransport.form_regular u v (z := reparam h z) hz
  exact ⟨AngularPullback.contDiffAt_pull (smooth_reparam hh).contDiffAt hs,
    closed_pull (smooth_reparam hh).contDiffAt hs hd⟩
theorem sym_regular (a : ThreeForm Polars) (ha : ∀ z : Polars, CanonicalPolar.Valid z.2 →
    ContDiffAt ℝ ∞ a z ∧ extDeriv a z = 0) {z : Polars} (hz : CanonicalPolar.Valid z.2) :
    ContDiffAt ℝ ∞ (sym a) z ∧ extDeriv (sym a) z = 0 := by
  obtain ⟨hs,hd⟩ := ha z hz
  obtain ⟨hr,hdr⟩ := ha (exchangePolar z) (reverse_valid hz)
  have ht := AngularPullback.contDiffAt_pull smooth_exchangePolar.contDiffAt hr
  refine ⟨(contDiffAt_const (c := (1/2:ℝ))).smul (hs.add ht),?_⟩
  unfold sym
  refine (extDeriv_fun_smul (x := z) (1/2:ℝ) (fun w ↦ a w + pull exchangePolar a w)).trans ?_
  rw [extDeriv_fun_add (hs.differentiableAt (by simp)) (ht.differentiableAt (by simp)),
    hd,closed_pull smooth_exchangePolar.contDiffAt hr hdr,add_zero,smul_zero]
theorem coords_valid {z : Pairs} (hq : z.2.1 ∈ square) (hd : z.2.2.1 ≠ z.2.2.2) :
    CanonicalPolar.Valid (coordinates z).2 := ⟨hq,norm_nonneg _,(normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)⟩
theorem timed_pair_far (u v : Propagator p) (h : ℝ → ℝ) {z : Pairs} (hq : z.2.1 ∈ square)
    (hd : z.2.2.1 ≠ z.2.2.2) (hR : EndTransport.radiusBound u v < ExteriorModel.extent z.2) :
    timed u v h (coordinates z) = 0 := Prism.pull_eq_zero (EndTransport.form_far u v (h z.1) hq hd hR)
theorem sym_pair_far (u v : Propagator p) (h : ℝ → ℝ) {z : Pairs} (hq : z.2.1 ∈ square)
    (hd : z.2.2.1 ≠ z.2.2.2) (hR : EndTransport.radiusBound u v < ExteriorModel.extent z.2) :
    ClutchingCylinder.pairForm (sym (timed u v h)) z = 0 := by
  have hs : EndTransport.radiusBound u v < ExteriorModel.extent (exchangePair z).2 := by
    simpa only [ExteriorModel.extent,exchangePair,exchange,Prod.swap,max_comm ‖z.2.2.2‖ ‖z.2.2.1‖] using hR
  have hr : timed u v h (exchangePolar (coordinates z)) = 0 := by
    rw [show exchangePolar (coordinates z) = coordinates (exchangePair z) from congrFun exchange_coordinates z]
    exact timed_pair_far u v h hq hd.symm hs
  apply Prism.pull_eq_zero (f := coordinates)
  change (1/2:ℝ) • (timed u v h (coordinates z) + Prism.pull exchangePolar (timed u v h) (coordinates z)) = 0
  rw [timed_pair_far u v h hq hd hR,Prism.pull_eq_zero hr,add_zero,smul_zero]
theorem timed_collision (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {w : Pairs} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull EndTransport.cylCollision (timed u v h) w = 0 := by
  have he : reparam h ∘ EndTransport.cylCollision = EndTransport.cylCollision ∘ reparam h := rfl
  exact (pull_commute _ he EndTransport.smooth_cylCollision.contDiffAt (smooth_reparam hh).contDiffAt
    (smooth_reparam hh).contDiffAt EndTransport.smooth_cylCollision.contDiffAt).trans
    (Prism.pull_eq_zero (EndTransport.form_collision u v (w := reparam h w) hq hu))
theorem timed_side (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 4)
    {w : ℝ × CanonicalPolar.SidePolar} (ht : w.2.1 ∈ Icc 0 1) (hr : 0 ≤ w.2.2.2.1) (hu : w.2.2.2.2 ≠ 0) :
    pull (EndTransport.cylSide i) (timed u v h) w = 0 := by
  have he : reparam h ∘ EndTransport.cylSide i = EndTransport.cylSide i ∘ reparam h := rfl
  exact (pull_commute _ he (EndTransport.smooth_cylSide i).contDiffAt (smooth_reparam hh).contDiffAt
    (smooth_reparam hh).contDiffAt (EndTransport.smooth_cylSide i).contDiffAt).trans
    (Prism.pull_eq_zero (EndTransport.form_side u v i (w := reparam h w) ht hr hu))
def negateDirection (w : Pairs) : Pairs := (w.1,w.2.1,w.2.2.1,-w.2.2.2)
def reverseSide (w : ℝ × CanonicalPolar.SidePolar) : ℝ × CanonicalPolar.SidePolar :=
  (w.1,w.2.1,w.2.2.1+w.2.2.2.1 • w.2.2.2.2,w.2.2.2.1,-w.2.2.2.2)
theorem smooth_negateDirection : ContDiff ℝ ∞ negateDirection := by unfold negateDirection; fun_prop
theorem smooth_reverseSide : ContDiff ℝ ∞ reverseSide := by unfold reverseSide; fun_prop
theorem sym_collision_raw (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {w : Pairs} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull EndTransport.cylCollision (sym (timed u v h)) w = 0 := by
  have he : exchangePolar ∘ EndTransport.cylCollision = EndTransport.cylCollision ∘ negateDirection := by
    funext z; simp [exchangePolar,EndTransport.cylCollision,CanonicalPolar.collision,reversePolar,negateDirection]
  unfold sym
  rw [pull_smul,pull_add,timed_collision u v hh hq hu,
    pull_commute _ he EndTransport.smooth_cylCollision.contDiffAt smooth_exchangePolar.contDiffAt
      smooth_negateDirection.contDiffAt EndTransport.smooth_cylCollision.contDiffAt,
    show pull negateDirection (pull EndTransport.cylCollision (timed u v h)) w = 0 from
      Prism.pull_eq_zero (timed_collision u v hh (w := negateDirection w) hq (neg_ne_zero.mpr hu)),
    zero_add,smul_zero]
theorem sym_side_raw (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 4)
    {w : ℝ × CanonicalPolar.SidePolar} (ht : w.2.1 ∈ Icc 0 1) (hr : 0 ≤ w.2.2.2.1) (hu : w.2.2.2.2 ≠ 0) :
    pull (EndTransport.cylSide i) (sym (timed u v h)) w = 0 := by
  have he : exchangePolar ∘ EndTransport.cylSide i = EndTransport.cylSide i ∘ reverseSide := rfl
  unfold sym
  rw [pull_smul,pull_add,timed_side u v hh i ht hr hu,
    pull_commute _ he (EndTransport.smooth_cylSide i).contDiffAt smooth_exchangePolar.contDiffAt
      smooth_reverseSide.contDiffAt (EndTransport.smooth_cylSide i).contDiffAt,
    show pull reverseSide (pull (EndTransport.cylSide i) (timed u v h)) w = 0 from
      Prism.pull_eq_zero (timed_side u v hh i (w := reverseSide w) ht hr (neg_ne_zero.mpr hu)),
    zero_add,smul_zero]
def normDirection (z : Pairs) : Pairs := (z.1,z.2.1,z.2.2.1,normalize z.2.2.2)
def collisionMap (z : Pairs) : Polars := (z.1,z.2.1,z.2.2.1,0,normalize z.2.2.2)
theorem sym_collision (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {w : Pairs} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull collisionMap (sym (timed u v h)) w = 0 := by
  have hn := (AngularPullback.smooth_normalize hu).comp w (f := fun z : Pairs ↦ z.2.2.2) (by fun_prop)
  have hs : ContDiffAt ℝ ∞ normDirection w := by unfold normDirection; fun_prop
  change pull (EndTransport.cylCollision ∘ normDirection) _ w = 0
  rw [← AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) (EndTransport.smooth_cylCollision.differentiable (by simp) _)]
  exact Prism.pull_eq_zero (sym_collision_raw u v hh (w := normDirection w) hq ((normalize_eq_zero_iff _).not.mpr hu))
def sideMap (i : Fin 4) (w : ℝ × ℝ × E × E) : Pairs := (w.1,PairFormRegion.side i w.2)
def sideCoords (w : ℝ × ℝ × E × E) : ℝ × CanonicalPolar.SidePolar :=
  (w.1,w.2.1,w.2.2.1,‖w.2.2.2-w.2.2.1‖,normalize (w.2.2.2-w.2.2.1))
theorem smooth_sideMap (i : Fin 4) : ContDiff ℝ ∞ (sideMap i) :=
  contDiff_fst.prodMk ((PairPrimitives.smooth_side i).comp contDiff_snd)
theorem smooth_sideCoords {w : ℝ × ℝ × E × E} (hd : w.2.2.1 ≠ w.2.2.2) : ContDiffAt ℝ ∞ sideCoords w := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ × E × E ↦ z.2.2.2-z.2.2.1) := by fun_prop
  have hn := (AngularPullback.smooth_normalize (sub_ne_zero.mpr hd.symm)).comp w h.contDiffAt
  have hr := h.contDiffAt.norm ℝ (sub_ne_zero.mpr hd.symm)
  unfold sideCoords
  fun_prop
theorem sym_side (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 4)
    {w : ℝ × ℝ × E × E} (ht : w.2.1 ∈ Icc 0 1) (hd : w.2.2.1 ≠ w.2.2.2) :
    pull (sideMap i) (ClutchingCylinder.pairForm (sym (timed u v h))) w = 0 := by
  have he : coordinates ∘ sideMap i = EndTransport.cylSide i ∘ sideCoords := rfl
  change pull (sideMap i) (pull coordinates _) w = 0
  rw [pull_commute _ he (smooth_sideMap i).contDiffAt (smooth_coords (z := sideMap i w) hd)
    (smooth_sideCoords hd) (EndTransport.smooth_cylSide i).contDiffAt]
  exact Prism.pull_eq_zero (sym_side_raw u v hh i (w := sideCoords w) ht (norm_nonneg _)
    ((normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)))
def endCoords (b : ℝ) (z : PairChart) : Polars := (b,LocalPropagator.polarCoords z)
def endValue (b : ℝ) (a : ThreeForm Polars) : ThreeForm PairChart := pull (endCoords b) a
theorem smooth_endCoords (b : ℝ) {z : PairChart} (hd : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (endCoords b) z :=
  contDiffAt_const.prodMk (LocalPropagator.smooth_polarCoords hd)
theorem endValue_eq (b : ℝ) (a : ThreeForm Polars) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull (Prod.mk b) (ClutchingCylinder.pairForm a) z = endValue b a z :=
  AngularPullback.pull_comp a (hasFDerivAt_prodMk_right b z).differentiableAt ((smooth_coords (z := (b,z)) hd).differentiableAt (by simp))
theorem endValue_sym (b : ℝ) (a : ThreeForm Polars) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    endValue b (sym a) z = (1/2:ℝ) • (endValue b a z + pull exchange (endValue b a) z) := by
  have he : exchangePolar ∘ endCoords b = endCoords b ∘ exchange := funext fun w ↦ congrFun exchange_coordinates (b,w)
  unfold endValue sym
  rw [pull_smul,pull_add,pull_commute _ he (smooth_endCoords b hd) smooth_exchangePolar.contDiffAt
    smooth_exchange.contDiffAt (smooth_endCoords b (z := exchange z) hd.symm)]
theorem timed_start_value (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {b : ℝ} (hb : h b = 0)
    {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    endValue b (timed u v h) z = interior u.form z - interior v.form z := by
  let j := reparam h ∘ endCoords b
  have hs : ContDiffAt ℝ ∞ j z := (smooth_reparam hh).contDiffAt.comp z (smooth_endCoords b hd)
  change pull (endCoords b) (pull (reparam h) _) z = _
  rw [AngularPullback.pull_comp _ ((smooth_endCoords b hd).differentiableAt (by simp))
    ((smooth_reparam hh).differentiable (by simp) _)]
  change pull j _ z = _
  rw [pull_eq_of_value j (EndTransport.form_start u v (z := j z) hb (coords_valid (z := (b,z)) hq hd)),
    AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) differentiableAt_snd]
  change pull LocalPropagator.polarCoords (fun x ↦ CanonicalPolar.canonical u.form x - CanonicalPolar.canonical v.form x) z = _
  rw [pull_sub]
  exact congrArg₂ (· - ·) (CanonicalPolar.interior_canonical u.form hd) (CanonicalPolar.interior_canonical v.form hd)
theorem timed_finish_value (u v : Propagator p) {h : ℝ → ℝ} {b : ℝ} (hb : h b = 1) (z : PairChart) :
    endValue b (timed u v h) z = 0 :=
  Prism.pull_eq_zero (Prism.pull_eq_zero (EndTransport.form_finish u v (z := reparam h (endCoords b z)) hb))
theorem sym_start_value (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {b : ℝ} (hb : h b = 0)
    {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    endValue b (sym (timed u v h)) z = interior u.form z - interior v.form z := by
  rw [endValue_sym b _ hd,timed_start_value u v hh hb hq hd,
    pull_eq_of_value exchange (β := fun x ↦ interior u.form x - interior v.form x)
      (timed_start_value u v hh hb (z := exchange z) hq hd.symm),pull_sub,
    show pull exchange (interior u.form) z = _ from u.symmetric z hq hd,
    show pull exchange (interior v.form) z = _ from v.symmetric z hq hd]
  module
theorem sym_finish_value (u v : Propagator p) {h : ℝ → ℝ} {b : ℝ} (hb : h b = 1)
    {z : PairChart} (hd : z.2.1 ≠ z.2.2) : endValue b (sym (timed u v h)) z = 0 := by
  rw [endValue_sym b _ hd,timed_finish_value u v hb,
    show pull exchange (endValue b (timed u v h)) z = 0 from Prism.pull_eq_zero (timed_finish_value u v hb (exchange z)),
    add_zero,smul_zero]
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange (Polars Pairs coordinates)
open scoped ContDiff unitInterval
noncomputable section
variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q)
def innerVector (z : Polars) : E := LocalPropagator.polarVector (H.slice z.1) z.2
def outerPair (z : Pairs) : E := exteriorDifference (H.slice z.1) z.2
def realize (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1 + z.2.2.1 • z.2.2.2)
def outerVector (z : Polars) : E := outerPair H (z.1,realize z.2)
theorem smooth_realize : ContDiff ℝ ∞ realize := by unfold realize; fun_prop
theorem realize_coords (z : PairChart) : realize (LocalPropagator.polarCoords z) = z := by
  simp [realize,LocalPropagator.polarCoords,norm_smul_normalize]
theorem smooth_outerPair : ContDiff ℝ ∞ (outerPair H) := by
  let m (w : ℝ × ℝ × E) := (H.slice w.1).motion w.2
  have hm : ContDiff ℝ ∞ m := H.smooth_motion
  change ContDiff ℝ ∞ (fun z : Pairs ↦
    (z.2.2.2 + z.2.1.1 • (m (z.1,z.2.1.2,z.2.2.2)-z.2.2.2)) -
    (z.2.2.1 + z.2.1.1 • (m (z.1,z.2.1.2,z.2.2.1)-z.2.2.1)))
  fun_prop
theorem smooth_outerVector : ContDiff ℝ ∞ (outerVector H) :=
  (smooth_outerPair H).comp (contDiff_fst.prodMk (smooth_realize.comp contDiff_snd))
theorem smooth_innerVector {z : Polars} (ht : z.2.1.2 ∈ Icc 0 1) : ContDiffAt ℝ ∞ (innerVector H) z := by
  let f (k : ℝ × ℝ) (x : E) := (H.slice k.1).motion (k.2,x)
  have hf : ContDiff ℝ ∞ f.uncurry :=
    H.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × E ↦ (w.1.1,w.1.2,w.2)))
  let par (w : Polars) : ℝ × ℝ := (w.1,w.2.1.2)
  let m (w : Polars) := w.2.2.1 + (w.2.2.2.1 / 2) • w.2.2.2.2
  let r (w : Polars) := w.2.1.1 * w.2.2.2.1
  let u (w : Polars) := w.2.2.2.2
  have hp : ContDiff ℝ ∞ par := by unfold par; fun_prop
  have hm : ContDiff ℝ ∞ m := by unfold m; fun_prop
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hsec := (PairCollision.contDiff_secant hf).comp (f := fun w : Polars ↦
    (par w,m w - (r w/2) • u w,r w,u w)) (by fun_prop)
  have hD : ContDiff ℝ ∞ (fun w : Polars ↦ fderiv ℝ (f (par w)) (m w)) := by
    apply ContDiff.fderiv (f := fun w : Polars ↦ f (par w)) (m := ∞)
    · exact hf.comp ((hp.comp contDiff_fst).prodMk contDiff_snd)
    · exact hm
    · simp
  have hI := (SmoothDirections.spatial_invertible (H.slice z.1) ht (m z)).contDiffAt_map_inverse (n := ∞)
  have hD' : ContDiffAt ℝ ∞ (fun w : Polars ↦ (fderiv ℝ (f (par w)) (m w)).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) (f := fun w : Polars ↦ fderiv ℝ (f (par w)) (m w)) z hI hD.contDiffAt
  have hframe := H.smooth_frame.comp (f := fun w : Polars ↦ (w.1,w.2.1,m w)) (by fun_prop)
  exact hframe.contDiffAt.clm_apply (hD'.clm_apply hsec.contDiffAt)
theorem inner_ne {z : Polars} (hq : z.2.1 ∈ square) (hu : z.2.2.2.2 ≠ 0) :
    innerVector H z ≠ 0 := LocalPropagator.polarVector_ne_zero (H.slice z.1) hq hu
theorem outer_ne {z : Polars} (hq : z.2.1 ∈ square) (hd : 4 < ‖z.2.2.2.1 • z.2.2.2.2‖) :
    outerVector H z ≠ 0 :=
  ExteriorModel.exterior_ne (H.slice z.1) hq (by simpa [realize,ExteriorModel.length] using hd)
theorem smooth_collisionMap {z : Pairs} (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ CylinderExchange.collisionMap z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : Pairs ↦ w.2.2.2) (by fun_prop)
  unfold CylinderExchange.collisionMap
  fun_prop
theorem side_direction (l : SmoothLoop) (i : Fin 4) (t : I) (x y : E) :
    normalize (LocalPropagator.pairVector l (PairFormRegion.side i (t,x,y))) =
      normalize (exteriorDifference l (PairFormRegion.side i (t,x,y))) := by
  have he := congrFun (ExteriorModel.exterior_side l i) (t,x,y)
  rw [Function.comp_apply] at he
  rw [he]
  fin_cases i
  · change normalize (LocalPropagator.pairVector l ((0,t),x,y)) = normalize (y-x)
    simp only [LocalPropagator.pairVector_eq,SmoothDirections.directionVector_bottom,normalize_normalize]
  · exact LocalPropagator.normalize_top l t x y
  · change normalize (LocalPropagator.pairVector l ((t,0),x,y)) = normalize (y-x)
    rw [LocalPropagator.pairVector_eq]
    exact (congrArg NormedSpace.normalize (SmoothDirections.directionVector_ends l t 0 (Or.inl rfl) _ _ _)).trans (normalize_normalize _)
  · change normalize (LocalPropagator.pairVector l ((t,1),x,y)) = normalize (y-x)
    rw [LocalPropagator.pairVector_eq]
    exact (congrArg NormedSpace.normalize (SmoothDirections.directionVector_ends l t 1 (Or.inr rfl) _ _ _)).trans (normalize_normalize _)
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
end
section
namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
theorem pull_value {x : X} (f : X → Y) {b c : Prism.Form Y k} (h : b (f x) = c (f x)) :
    Prism.pull f b x = Prism.pull f c x := congrArg (fun v ↦ ContinuousAlternatingMap.compContinuousLinearMap v (fderiv ℝ f x)) h
theorem pull_add (f : X → Y) (b c : Prism.Form Y k) :
    Prism.pull f (b+c) = Prism.pull f b + Prism.pull f c := by ext x v; rfl
theorem pull_sub (f : X → Y) (b c : Prism.Form Y k) :
    Prism.pull f (b-c) = Prism.pull f b - Prism.pull f c := by ext x v; rfl
theorem pull_weight (f : X → Y) (s : Y → ℝ) (b : Prism.Form Y k) (x : X) :
    Prism.pull f (fun y ↦ s y • b y) x = s (f x) • Prism.pull f b x := by ext1; rfl
theorem pull_scalar (f : X → Y) (s : ℝ) (b : Prism.Form Y k) :
    Prism.pull f (s • b) = s • Prism.pull f b := by ext x v; rfl
theorem pull_identity (b : Prism.Form X k) : Prism.pull id b = b := by
  funext x
  unfold Prism.pull
  rw [fderiv_id]
  rfl
theorem pull_eqOn (b : Prism.Form Y k) {f g : X → Y} {S : Set X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hs : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S) (he : EqOn f g S) :
    Prism.pull f b x = Prism.pull g b x := by
  have hd : fderiv ℝ f x = fderiv ℝ g x := by
    rw [← hf.fderivWithin hs,← hg.fderivWithin hs, fderivWithin_congr' he hx]
  simp only [Prism.pull,he hx,hd]
def reflected (x : E) := -x
theorem smooth_reflected : ContDiff ℝ ∞ reflected := contDiff_id.neg
def evenPart (b : Prism.Form E k) : Prism.Form E k := (1/2:ℝ) • (b + Prism.pull reflected b)
def canonical (b : Prism.Form E k) : Prism.Form E k := Prism.pull NormedSpace.normalize (evenPart b)
def ray (b : Prism.Form E k) (f : X → E) : Prism.Form X k := Prism.pull f (canonical b)
theorem even_reflection (b : Prism.Form E k) : Prism.pull reflected (evenPart b) = evenPart b := by
  rw [evenPart,pull_scalar,pull_add]
  have he : Prism.pull reflected (Prism.pull reflected b) = b := by
    funext x
    rw [Prism.pull_comp b (smooth_reflected.differentiable (by simp) _) (smooth_reflected.differentiable (by simp) _),
      show reflected ∘ reflected = id by funext y; simp [reflected],pull_identity]
  rw [he,add_comm]
theorem regular_even {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (evenPart b) x :=
  contDiffAt_const.smul ((hb x hx).add (Prism.smooth_pull smooth_reflected.contDiffAt (hb _ (neg_ne_zero.mpr hx))))
theorem regular_canonical {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (canonical b) x :=
  Prism.smooth_pull (AngularPullback.smooth_normalize hx) (regular_even hb ((normalize_eq_zero_iff _).not.mpr hx))
theorem regular_ray {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {f : X → E} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) : ContDiffAt ℝ ∞ (ray b f) x :=
  Prism.smooth_pull hf (regular_canonical hb hn)
theorem ray_comp (b : Prism.Form E k) {f : X → Y} {g : Y → E} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) : Prism.pull f (ray b g) x = ray b (g ∘ f) x :=
  Prism.pull_comp _ hf hg
theorem ray_eqOn (b : Prism.Form E k) {f g : X → E} {S : Set X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hn : f x ≠ 0) (hm : g x ≠ 0)
    (hs : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S)
    (he : EqOn (NormedSpace.normalize ∘ f) (NormedSpace.normalize ∘ g) S) :
    ray b f x = ray b g x := by
  have hf' := (AngularPullback.smooth_normalize hn).differentiableAt (by simp)
  have hg' := (AngularPullback.smooth_normalize hm).differentiableAt (by simp)
  unfold ray canonical
  rw [Prism.pull_comp _ hf hf',Prism.pull_comp _ hg hg']
  exact pull_eqOn _ (hf'.comp x hf) (hg'.comp x hg) hs hx he
theorem ray_neg (b : Prism.Form E k) {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    ray b (fun z ↦ -f z) x = ray b f x := by
  let g (z : X) := -f z
  have h₁ := (AngularPullback.smooth_normalize (neg_ne_zero.mpr hn)).differentiableAt (by simp)
  have h₂ := (AngularPullback.smooth_normalize hn).differentiableAt (by simp)
  change Prism.pull g (Prism.pull NormedSpace.normalize (evenPart b)) x =
    Prism.pull f (Prism.pull NormedSpace.normalize (evenPart b)) x
  rw [Prism.pull_comp (f := g) _ hf.neg h₁,Prism.pull_comp _ hf h₂,
    show NormedSpace.normalize ∘ g = reflected ∘ (NormedSpace.normalize ∘ f) from funext fun y ↦ normalize_neg (f y),
    ← Prism.pull_comp _ (h₂.comp x hf) (smooth_reflected.differentiable (by simp) _),even_reflection]
theorem d_even {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {x : E} (hx : x ≠ 0) :
    extDeriv (evenPart b) x = evenPart (extDeriv b) x := by
  rw [evenPart,extDeriv_smul,extDeriv_add ((hb _ hx).differentiableAt (by simp))
    ((Prism.smooth_pull smooth_reflected.contDiffAt (hb _ (neg_ne_zero.mpr hx))).differentiableAt (by simp)),
    Prism.extDeriv_pull smooth_reflected.contDiffAt (hb _ (neg_ne_zero.mpr hx))]
  rfl
theorem d_ray {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {f : X → E} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) : extDeriv (ray b f) x = ray (extDeriv b) f x := by
  rw [ray,Prism.extDeriv_pull hf (regular_canonical hb hn)]
  apply pull_value
  have hu := (normalize_eq_zero_iff _).not.mpr hn
  change extDeriv (Prism.pull NormedSpace.normalize (evenPart b)) (f x) = _
  rw [Prism.extDeriv_pull (AngularPullback.smooth_normalize hn) (regular_even hb hu)]
  exact pull_value _ (d_even hb hu)
end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.MeridianComparison
open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff
open PhysicalPage CoherentDeletions TypeIISurface MeridianData AngularForms RelativePage
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open CompactPrimitive (ZeroFaces)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms (pull_eqOn pull_identity)
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {M : Motion} {F : M.Flags} (C : Cutoff M) {k : ℕ}
def masked (p : X → V) (g : X → E (k+1)) : Form X k :=
  fun x ↦ C.weight (p x) • pull g (angular k) x
theorem smooth_masked {p : X → V} {g : X → E (k+1)} {x : X}
    (hp : ContDiffAt ℝ ∞ p x) (hg : p x ∈ good → ContDiffAt ℝ ∞ g x ∧ g x ≠ 0) :
    ContDiffAt ℝ ∞ (masked C p g) x := by
  by_cases h : p x ∈ good
  · exact (C.smooth.contDiffAt.comp x hp).smul (smooth_pull (hg h).1 (regular (hg h).2))
  · apply (contDiffAt_const (c := (0 : X [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually (C.outside _ h)] with y hy
    simp only [masked,hy,zero_smul]
theorem closed_masked {p : X → V} {g : X → E (k+1)} {x : X}
    (hp : ContinuousAt p x) (hw : p x ∈ W M) (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0) :
    extDeriv (masked C p g) x = 0 := by
  have he : masked C p g =ᶠ[𝓝 x] pull g (angular k) := by
    filter_upwards [hp.eventually (C.inside _ hw)] with y hy
    simp only [masked,hy,one_smul]
  unfold extDeriv
  rw [he.fderiv_eq]
  change extDeriv (pull g (angular k)) x = 0
  rw [extDeriv_pull hg (regular hn)]
  exact pull_eq_zero (closed hn)
theorem pull_masked {p : Y → V} {g : Y → E (k+1)} {f : X → Y} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : p (f x) ∈ good → DifferentiableAt ℝ g (f x)) :
    pull f (masked C p g) x = masked C (p ∘ f) (g ∘ f) x := by
  change (compContinuousLinearMapCLM (fderiv ℝ f x)) (C.weight (p (f x)) • pull g (angular k) (f x)) = _
  rw [_root_.map_smul]
  change C.weight (p (f x)) • pull f (pull g (angular k)) x = C.weight (p (f x)) • _
  by_cases h : p (f x) ∈ good
  · rw [pull_comp _ hf (hg h)]
  · rw [(C.outside _ h).self_of_nhds,zero_smul,zero_smul]
theorem masked_congr {p : X → V} {g j : X → E (k+1)} {S : Set X} {x : X}
    (hx : x ∈ S) (hU : UniqueDiffWithinAt ℝ S x) (he : EqOn g j S)
    (hg : p x ∈ good → DifferentiableAt ℝ g x) (hj : p x ∈ good → DifferentiableAt ℝ j x) :
    masked C p g x = masked C p j x := by
  by_cases h : p x ∈ good
  · exact congrArg (C.weight (p x) • ·) (pull_eqOn (angular k) (hg h) (hj h) hU hx he)
  · simp only [masked,(C.outside _ h).self_of_nhds,zero_smul]
def space (z : D) := z.2.2
theorem smooth_space : ContDiff ℝ ∞ space := contDiff_snd.comp contDiff_snd
variable (L : Leg M F k)
def H : ℝ × D → E (k+1) := L.stat ∘ cylinder (pos M F L.leaf)
def Hslice (t : ℝ) : D → E (k+1) := H L ∘ Prod.mk t
theorem smooth_H {z : ℝ × D} (hz : z ∈ band (square good)) :
    ContDiffAt ℝ ∞ (H L) z ∧ H L z ≠ 0 := by
  obtain ⟨hs,hn⟩ := L.stat_regular _ hz.1 _ hz.2
  exact ⟨hs.comp z (smooth_cylinder (smooth_pos M F L.leaf).contDiffAt),hn⟩
theorem smooth_Hslice {t : ℝ} (ht : t ∈ Icc 0 1) {z : D} (hz : z ∈ square good) :
    ContDiffAt ℝ ∞ (Hslice L t) z ∧ Hslice L t z ≠ 0 := by
  obtain ⟨hs,hn⟩ := smooth_H L (z := (t,z)) ⟨ht,hz⟩
  exact ⟨hs.comp z (contDiffAt_const.prodMk contDiffAt_id),hn⟩
def family := masked C (space ∘ Prod.snd) (H L)
def slice (t : ℝ) := masked C space (Hslice L t)
def finalForm := masked C space L.cal
def difference := finalForm C L - slice C L 1
theorem regular_family : Regular (family C L) (band (ambient V)) :=
  fun _ hz ↦ smooth_masked C (smooth_space.comp contDiff_snd).contDiffAt
    (fun hg ↦ smooth_H L ⟨hz.1,hz.2.1,hz.2.2.1,hg⟩)
theorem regular_slice {t : ℝ} (ht : t ∈ Icc 0 1) : Regular (slice C L t) (ambient V) :=
  fun _ hz ↦ smooth_masked C smooth_space.contDiffAt (fun hg ↦ smooth_Hslice L ht ⟨hz.1,hz.2.1,hg⟩)
theorem regular_final : Regular (finalForm C L) (ambient V) :=
  fun _ hz ↦ smooth_masked C smooth_space.contDiffAt fun hg ↦
    ⟨L.cal_regular _ ⟨hz.1,hz.2.1,hg⟩,L.cal_ne ⟨hz.1,hz.2.1,hg⟩⟩
theorem closed_family : Closed (family C L) (band (square (W M))) := by
  intro z hz
  have Hs := smooth_H L (z := z) ⟨hz.1,hz.2.1,hz.2.2.1,region_good M hz.2.2.2⟩
  exact closed_masked C (smooth_space.comp contDiff_snd).continuous.continuousAt hz.2.2.2 Hs.1 Hs.2
theorem trace_family {t : ℝ} (ht : t ∈ Icc 0 1) :
    EqOn (trace t (family C L)) (slice C L t) (ambient V) := by
  intro z hz
  exact pull_masked C (hasFDerivAt_prodMk_right t z).differentiableAt fun hg ↦
    (smooth_H L (z := (t,z)) ⟨ht,hz.1,hz.2.1,hg⟩).1.differentiableAt (by simp)
theorem regular_difference : Regular (difference C L) (ambient V) := fun z hz ↦
  (regular_final C L z hz).sub (regular_slice C L (by simp) z hz)
theorem pull_difference {f : X → D} {S : Set X}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiff ℝ ∞ f) (hm : MapsTo f S (ambient V))
    (he : ∀ x ∈ S, onEdge M (f x)) : EqOn (pull f (difference C L)) 0 S := by
  intro x hx
  have hg (h : space (f x) ∈ good) : f x ∈ square good := ⟨(hm hx).1,(hm hx).2.1,h⟩
  have df := hf.differentiable (by simp) x
  have dc (h : space (f x) ∈ good) := (L.cal_regular _ (hg h)).differentiableAt (by simp)
  have ds (h : space (f x) ∈ good) := (smooth_Hslice L (t := 1) (by simp) (hg h)).1.differentiableAt (by simp)
  rw [difference,pull_sub]
  change pull f (masked C space L.cal) x - pull f (masked C space (Hslice L 1)) x = 0
  rw [pull_masked C df dc,pull_masked C df ds,sub_eq_zero]
  exact masked_congr C hx (hS x hx) (fun y hy ↦ L.agreement _ (hm hy) (he y hy))
    (fun h ↦ (dc h).comp x df) (fun h ↦ (ds h).comp x df)
theorem away_difference : EqOn (difference C L) 0 (square (W M)ᶜ) := by
  rw [← pull_identity (difference C L)]
  exact pull_difference C L (uniqueDiff_band (uniqueDiff_band (open_exterior M).uniqueDiffOn)) contDiff_id
    (fun _ hz ↦ ⟨hz.1,hz.2.1,trivial⟩) (fun _ hz ↦ .inr (.inr (.inr (.inr hz.2.2))))
theorem faces_difference : ZeroFaces (difference C L) univ := by
  have mem {t : ℝ} (h : t = 0 ∨ t = 1) : t ∈ Icc (0:ℝ) 1 := by rcases h with rfl | rfl <;> simp
  constructor
  · intro t h
    exact pull_difference C L (uniqueDiff_band uniqueDiffOn_univ) (contDiff_const.prodMk contDiff_id)
      (fun _ hx ↦ ⟨mem h,hx⟩) fun _ _ ↦ h.imp_right Or.inl
  · intro s h
    apply pull_difference C L (S := band (univ : Set V)) (uniqueDiff_band uniqueDiffOn_univ)
      (contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_cylinder (contDiffAt_const.prodMk contDiffAt_id))
      (fun _ hx ↦ ⟨hx.1,mem h,hx.2⟩)
    exact fun _ _ ↦ .inr (.inr (h.imp_right Or.inl))
theorem closed_difference : Closed (difference C L) (ambient V) := by
  intro z hz
  by_cases h : space z ∈ W M
  · have hg : z ∈ square good := ⟨hz.1,hz.2.1,region_good M h⟩
    have cs := smooth_Hslice L (t := 1) (by simp) hg
    rw [difference,extDeriv_sub ((regular_final C L _ hz).differentiableAt (by simp))
      ((regular_slice C L (by simp) _ hz).differentiableAt (by simp)),
      show extDeriv (finalForm C L) z = 0 from closed_masked C smooth_space.continuous.continuousAt h
        (L.cal_regular _ hg) (L.cal_ne hg),
      show extDeriv (slice C L 1) z = 0 from closed_masked C smooth_space.continuous.continuousAt h cs.1 cs.2,
      sub_zero]
  · have he : z ∈ square (W M)ᶜ := ⟨hz.1,hz.2.1,h⟩
    exact extDeriv_zero_of_eqOn he (uniqueDiff_band (uniqueDiff_band (open_exterior M).uniqueDiffOn) z he)
      (regular_difference C L z hz) (away_difference C L)
def primitiveOne (L : Leg M F 1) : Primitive (difference C L) (W M)ᶜ :=
  (one (regular_difference C L) (closed_difference C L) (faces_difference C L) (away_difference C L)).some
def primitiveTwo (L : Leg M F 2) : Primitive (difference C L) (W M)ᶜ :=
  (two (regular_difference C L) (closed_difference C L) (faces_difference C L) (away_difference C L)
    (open_exterior M) (exterior_nonempty M)).some
end
end Submission.Obl.Surgery__movingMeridianMoment.MeridianComparison
end
section
namespace Submission.Lib.DiskGraphCalculus
open Equiv BigOperators
open Submission.Lib.DiskGraphForms
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
private def edgeEvaluation (v : Fin k × Fin 3 → P) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ P [⋀^Fin 3]→L[ℝ] ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun i ↦ ContinuousAlternatingMap.apply ℝ P ℝ (fun j ↦ v (i,j)))
private def wedgeEvaluation (v : Fin k × Fin 3 → P) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ P [⋀^Fin 3]→L[ℝ] ℝ) ℝ :=
  ((6 : ℝ) ^ k)⁻¹ • ∑ σ : Perm (Fin k × Fin 3), Perm.sign σ • edgeEvaluation (v ∘ σ)
private theorem wedgeEvaluation_apply (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P) :
    edgeWedge η v = wedgeEvaluation v η := by
  rw [edgeWedge_apply]
  simp only [wedgeEvaluation, _root_.smul_apply,
    _root_.sum_apply, smul_eq_mul]
  rfl
private def wedgeMultilinear : MultilinearMap ℝ (fun _ : Fin k ↦ P [⋀^Fin 3]→L[ℝ] ℝ) (P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ) :=
  MultilinearMap.mk' edgeWedge
    (fun m i a b ↦ by ext v; simp only [ContinuousAlternatingMap.add_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_add])
    (fun m i c a ↦ by ext v; simp only [ContinuousAlternatingMap.smul_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_smul, RingHom.id_apply])
private theorem norm_signed (u : ℤˣ) (r : ℝ) : ‖u • r‖ = ‖r‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private theorem norm_edgeProduct_le (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin k × Fin 3 → P) (σ : Perm (Fin k × Fin 3)) :
    ‖Perm.sign σ • ∏ i, η i (fun j ↦ v (σ (i,j)))‖ ≤ (∏ i, ‖η i‖) * ∏ s, ‖v s‖ := by
  rw [norm_signed, Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ i, ‖η i‖ * ∏ j, ‖v (σ (i,j))‖ := Finset.prod_le_prod
      (fun i _ ↦ abs_nonneg _) (fun i _ ↦ (η i).le_opNorm _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type (fun s ↦ ‖v (σ s)‖), Equiv.prod_comp σ (fun s ↦ ‖v s‖)]
def edgeWedgeMultilinear : ContinuousMultilinearMap ℝ
    (fun _ : Fin k ↦ P [⋀^Fin 3]→L[ℝ] ℝ) (P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ) := by
  let c := ((6 : ℝ) ^ k)⁻¹
  let N := Fintype.card (Perm (Fin k × Fin 3))
  refine wedgeMultilinear.mkContinuous (c * N) fun m ↦ ?_
  change ‖edgeWedge m‖ ≤ (c * N) * ∏ i, ‖m i‖
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg (by norm_num) k)
  apply (edgeWedge m).opNorm_le_bound
    (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg N)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  intro v
  change ‖edgeWedge m v‖ ≤ _
  rw [edgeWedge_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
  change c * _ ≤ c * N * _ * _
  calc
    c * ‖∑ σ : Perm (Fin k × Fin 3), Perm.sign σ • ∏ i, m i (fun j ↦ v (σ (i,j)))‖ ≤
      c * ∑ σ : Perm (Fin k × Fin 3), (∏ i, ‖m i‖) * ∏ s, ‖v s‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ norm_edgeProduct_le m v σ)) hc
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
theorem contDiff_edgeWedge {r : WithTop ℕ∞} :
    ContDiff ℝ r (@edgeWedge P _ _ k) := (edgeWedgeMultilinear (k := k) (P := P)).contDiff
def reindexSlots {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    (P [⋀^ι]→L[ℝ] ℝ) →L[ℝ] (P [⋀^κ]→L[ℝ] ℝ) := by
  let R (f : P [⋀^ι]→L[ℝ] ℝ) : P [⋀^κ]→L[ℝ] ℝ :=
    ⟨f.toContinuousMultilinearMap.domDomCongr e,
      (f.toAlternatingMap.domDomCongr e).map_eq_zero_of_eq'⟩
  let L : (P [⋀^ι]→L[ℝ] ℝ) →ₗ[ℝ] (P [⋀^κ]→L[ℝ] ℝ) :=
    ⟨⟨R, fun _ _ ↦ by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
  refine L.mkContinuous 1 (fun f ↦ ?_)
  rw [one_mul]
  apply (R f).opNorm_le_bound (norm_nonneg f)
  intro v
  change ‖f (v ∘ e)‖ ≤ _
  simpa only [Function.comp_apply, Equiv.prod_comp e (fun z ↦ ‖v z‖)] using f.le_opNorm (v ∘ e)
def numberedEdgeWedge {n : ℕ} (e : Fin k × Fin 3 ≃ Fin n) (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) :
    P [⋀^Fin n]→L[ℝ] ℝ := reindexSlots e (edgeWedge η)
theorem numberedEdgeWedge_apply {n : ℕ} (e : Fin k × Fin 3 ≃ Fin n)
    (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin n → P) :
    numberedEdgeWedge e η v = ((6 : ℝ) ^ k)⁻¹ * ∑ ρ : Perm (Fin n),
      Perm.sign ρ • ∏ i, η i (fun j ↦ v (ρ (e (i,j)))) := by
  change edgeWedge η (v ∘ e) = _
  rw [edgeWedge_apply]
  congr 1
  apply Fintype.sum_equiv e.permCongr
  intro σ
  simp [Equiv.permCongr_apply]
private theorem fderiv_numberedEdgeWedge {n : ℕ} (e : Fin k × Fin 3 ≃ Fin n)
    (η : Fin k → P → P [⋀^Fin 3]→L[ℝ] ℝ) {p : P} (hη : ∀ i, DifferentiableAt ℝ (η i) p)
    (w : P) : fderiv ℝ (fun x ↦ numberedEdgeWedge e (η · x)) p w =
      ∑ i, numberedEdgeWedge e (Function.update (η · p) i (fderiv ℝ (η i) p w)) := by
  let Z (x : P) := fun i ↦ η i x
  let dZ := ContinuousLinearMap.pi (fun i ↦ fderiv ℝ (η i) p)
  have hZ : HasFDerivAt Z dZ p := hasFDerivAt_pi.mpr fun i ↦ (hη i).hasFDerivAt
  let A := edgeWedgeMultilinear (k := k) (P := P)
  let R := reindexSlots (P := P) e
  have h := R.hasFDerivAt.comp p ((A.hasFDerivAt (Z p)).comp p hZ)
  change fderiv ℝ (R ∘ (A ∘ Z)) p w = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply, map_sum]
  rfl
open ContinuousAlternatingMap
private theorem sum_full_derivative {n : ℕ} (D : P →L[ℝ] P [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (w : Fin (n+2) → P) :
    (∑ σ : Perm (Fin (n+2)), Perm.sign σ • (D (w (σ 0))) (fun j ↦ w (σ j.succ))) =
      Fintype.card (Perm (Fin (n+1))) • alternatizeUncurryFin D w := by
  let f (σ : Perm (Fin (n+2))) := Perm.sign σ • (D (w (σ 0))) (fun j ↦ w (σ j.succ))
  change (∑ σ, f σ) = _
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm f, Fintype.sum_prod_type]
  have hs (i : Fin (n+2)) (ρ : Perm (Fin (n+1))) : f (Perm.decomposeFin'.symm (i,ρ)) =
      ((-1 : ℤ) ^ i.val) • (D (w i)) (i.removeNth w) := by
    have ha : (D (w i)) (fun j ↦ w (i.succAbove (ρ j))) =
        Perm.sign ρ • (D (w i)) (i.removeNth w) :=
      (D (w i)).toAlternatingMap.map_perm (i.removeNth w) ρ
    simp only [f, Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm,
      Perm.decomposeFin'Symm_zero, Perm.decomposeFin'Symm_succ, ha]
    rw [← mul_smul, mul_assoc, Int.units_mul_self, mul_one, Units.smul_def, Units.val_pow_eq_pow_val]
    rfl
  simp_rw [hs]
  simp [alternatizeUncurryFin_apply, Finset.smul_sum]
private def derivativeSlots {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1)) (i : Fin k) :
    Fin 4 ↪ Fin (n+2) where
  toFun := Fin.cases 0 (fun j ↦ (number (i,j)).succ)
  inj' := by
    intro u v h
    cases u using Fin.cases <;> cases v using Fin.cases
    · rfl
    · exact False.elim ((Fin.succ_ne_zero _) h.symm)
    · exact False.elim ((Fin.succ_ne_zero _) h)
    · exact congrArg Fin.succ (congrArg Prod.snd (number.injective (Fin.succ_injective _ h)))
private theorem slot_notMem_range {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1)) {i l : Fin k}
    (hl : l ≠ i) (j : Fin 3) : (number (l,j)).succ ∉ Set.range (derivativeSlots number i) := by
  rintro ⟨a,ha⟩
  cases a using Fin.cases with
  | zero => exact (Fin.succ_ne_zero _) ha.symm
  | succ a => exact hl (congrArg Prod.fst (number.injective (Fin.succ_injective _ ha))).symm
private theorem signedTerm_sum_zero {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1))
    (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (D : P →L[ℝ] P [⋀^Fin 3]→L[ℝ] ℝ)
    (hD : alternatizeUncurryFin D = 0) (i : Fin k) (v : Fin (n+2) → P) :
    (∑ σ : Perm (Fin (n+2)), Perm.sign σ •
      ((∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number (l,j)).succ))) *
        (D (v (σ 0))) (fun j ↦ v (σ (number (i,j)).succ)))) = 0 := by
  let E := derivativeSlots number i
  let lift (τ : Perm (Fin 4)) := τ.viaFintypeEmbedding E
  let other (σ : Perm (Fin (n+2))) :=
    ∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number (l,j)).succ))
  let t (σ : Perm (Fin (n+2))) := Perm.sign σ •
    (other σ * (D (v (σ 0))) (fun j ↦ v (σ (number (i,j)).succ)))
  have hother (σ : Perm (Fin (n+2))) (τ : Perm (Fin 4)) : other (σ * lift τ) = other σ := by
    apply Finset.prod_congr rfl
    intro l hl
    congr 1
    funext j
    rw [Perm.mul_apply, show lift τ (number (l,j)).succ = (number (l,j)).succ from
      τ.viaFintypeEmbedding_apply_notMem_range E
        (slot_notMem_range number (Finset.mem_erase.mp hl).1 j)]
  have hrow (σ : Perm (Fin (n+2))) : ∑ τ : Perm (Fin 4), t (σ * lift τ) = 0 := by
    let w (a : Fin 4) := v (σ (E a))
    have hσ (τ : Perm (Fin 4)) : t (σ * lift τ) = Perm.sign σ • (other σ *
        (Perm.sign τ • (D (w (τ 0))) (fun j ↦ w (τ j.succ)))) := by
      have hsign : Perm.sign (lift τ) = Perm.sign τ := Perm.sign_extendDomain τ _
      have h0 : lift τ 0 = E (τ 0) := τ.viaFintypeEmbedding_apply_image E 0
      have hs (j : Fin 3) : lift τ (number (i,j)).succ = E (τ j.succ) :=
        τ.viaFintypeEmbedding_apply_image E j.succ
      simp only [t, map_mul, hother, Perm.mul_apply, h0, hs, hsign, mul_smul, mul_smul_comm, w]
    simp_rw [hσ]
    rw [← Finset.smul_sum, ← Finset.mul_sum, sum_full_derivative D w, hD]
    simp
  have hsum (τ : Perm (Fin 4)) : ∑ σ, t (σ * lift τ) = ∑ σ, t σ :=
    Equiv.sum_comp (Equiv.mulRight (lift τ)) t
  have hmean : (Fintype.card (Perm (Fin 4))) • (∑ σ, t σ) = 0 := calc
    _ = ∑ τ : Perm (Fin 4), ∑ σ, t (σ * lift τ) := by simp [hsum]
    _ = ∑ σ, ∑ τ : Perm (Fin 4), t (σ * lift τ) := Finset.sum_comm
    _ = 0 := by simp [hrow]
  simpa only [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] using hmean
private theorem sum_insert_perms {n : ℕ} (F : Fin (n+2) → (Fin (n+1) → Fin (n+2)) → ℝ) :
    (∑ a : Fin (n+2), ((-1 : ℤ) ^ a.val) •
      ∑ ρ : Perm (Fin (n+1)), Perm.sign ρ • F a (a.succAbove ∘ ρ)) =
      ∑ σ : Perm (Fin (n+2)), Perm.sign σ • F (σ 0) (fun j ↦ σ j.succ) := by
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm
    (fun σ : Perm (Fin (n+2)) ↦ Perm.sign σ • F (σ 0) (fun j ↦ σ j.succ)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm, Perm.decomposeFin'Symm_zero,
    Perm.decomposeFin'Symm_succ, mul_smul, Units.smul_def, Units.val_pow_eq_pow_val]
  rfl
private theorem prod_update_form (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (a : P [⋀^Fin 3]→L[ℝ] ℝ)
    (i : Fin k) (v : Fin k → Fin 3 → P) :
    (∏ l, Function.update η i a l (v l)) = (∏ l ∈ Finset.univ.erase i, η l (v l)) * a (v i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
private theorem sum_differentiated_edge {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1))
    (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (D : P →L[ℝ] P [⋀^Fin 3]→L[ℝ] ℝ)
    (hD : alternatizeUncurryFin D = 0) (i : Fin k) (v : Fin (n+2) → P) :
    (∑ a : Fin (n+2), ((-1 : ℤ) ^ a.val) •
      numberedEdgeWedge number (Function.update η i (D (v a))) (a.removeNth v)) = 0 := by
  let F (a : Fin (n+2)) (g : Fin (n+1) → Fin (n+2)) :=
    (∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (g (number (l,j))))) *
      D (v a) (fun j ↦ v (g (number (i,j))))
  have hform (a : Fin (n+2)) : numberedEdgeWedge number (Function.update η i (D (v a))) (a.removeNth v) =
      ((6 : ℝ) ^ k)⁻¹ * ∑ ρ : Perm (Fin (n+1)), Perm.sign ρ • F a (a.succAbove ∘ ρ) := by
    rw [numberedEdgeWedge_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro ρ _
    rw [prod_update_form η (D (v a)) i (fun l j ↦ a.removeNth v (ρ (number (l,j))))]
    rfl
  simp_rw [hform, ← mul_smul_comm]
  rw [← Finset.mul_sum, sum_insert_perms F, signedTerm_sum_zero number η D hD i v, mul_zero]
theorem extDeriv_numberedEdgeWedge {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1))
    (η : Fin k → P → P [⋀^Fin 3]→L[ℝ] ℝ) {p : P}
    (hη : ∀ i, DifferentiableAt ℝ (η i) p) (hc : ∀ i, extDeriv (η i) p = 0) :
    extDeriv (fun x ↦ numberedEdgeWedge number (η · x)) p = 0 := by
  ext v
  change alternatizeUncurryFin _ v = 0
  rw [alternatizeUncurryFin_apply]
  simp only [fderiv_numberedEdgeWedge number η hη, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ sum_differentiated_edge number (η · p)
    (fderiv ℝ (η i) p) (hc i) i v
end
end Submission.Lib.DiskGraphCalculus
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.MixedProduct
open Equiv BigOperators
open Submission.Lib.DiskGraphCalculus (reindexSlots)
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {d : Fin k → ℕ}
abbrev Slots (d : Fin k → ℕ) := (i : Fin k) × Fin (d i + 1)
abbrev Factors (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (d : Fin k → ℕ) :=
  (i : Fin k) → P [⋀^Fin (d i + 1)]→L[ℝ] ℝ
private def productMap (a : Factors P d) :
    ContinuousMultilinearMap ℝ (fun _ : Slots d ↦ P) ℝ := by
  let m := (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compMultilinearMap
    (fun i ↦ (a i).toAlternatingMap.toMultilinearMap)
  refine ⟨m,?_⟩
  change Continuous (fun v : Slots d → P ↦ ∏ i, a i (fun j ↦ v ⟨i,j⟩))
  exact continuous_finsetProd _ fun i _ ↦ (a i).cont.comp
    (continuous_pi fun j ↦ continuous_apply (⟨i,j⟩ : Slots d))
def alternating (a : Factors P d) : P [⋀^Slots d]→L[ℝ] ℝ :=
  (productMap a).alternatization
private theorem alternating_apply (a : Factors P d) (v : Slots d → P) :
    alternating a v = ∑ σ : Perm (Slots d), Perm.sign σ • ∏ i, a i (fun j ↦ v (σ ⟨i,j⟩)) := by
  rw [alternating, ContinuousMultilinearMap.alternatization_apply_apply]
  rfl
private def edgeEvaluation (v : Slots d → P) :
    ContinuousMultilinearMap ℝ (fun i : Fin k ↦ P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun i ↦ ContinuousAlternatingMap.apply ℝ P ℝ (fun j ↦ v ⟨i,j⟩))
private def wedgeEvaluation (v : Slots d → P) :
    ContinuousMultilinearMap ℝ (fun i : Fin k ↦ P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) ℝ :=
  ∑ σ : Perm (Slots d), Perm.sign σ • edgeEvaluation (v ∘ σ)
private theorem wedgeEvaluation_apply (η : Factors P d) (v : Slots d → P) :
    alternating η v = wedgeEvaluation v η := by
  rw [alternating_apply]
  simp only [wedgeEvaluation, _root_.smul_apply,
    _root_.sum_apply]
  rfl
private def wedgeMultilinear : MultilinearMap ℝ (fun i : Fin k ↦ P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (P [⋀^(Slots d)]→L[ℝ] ℝ) :=
  MultilinearMap.mk' alternating
    (fun m i a b ↦ by ext v; simp only [ContinuousAlternatingMap.add_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_add])
    (fun m i c a ↦ by ext v; simp only [ContinuousAlternatingMap.smul_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_smul, RingHom.id_apply])
private theorem norm_signed (u : ℤˣ) (r : ℝ) : ‖u • r‖ = ‖r‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private theorem norm_edgeProduct_le (η : Factors P d)
    (v : Slots d → P) (σ : Perm (Slots d)) :
    ‖Perm.sign σ • ∏ i, η i (fun j ↦ v (σ ⟨i,j⟩))‖ ≤ (∏ i, ‖η i‖) * ∏ s, ‖v s‖ := by
  rw [norm_signed, Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ i, ‖η i‖ * ∏ j, ‖v (σ ⟨i,j⟩)‖ := Finset.prod_le_prod
      (fun i _ ↦ abs_nonneg _) (fun i _ ↦ (η i).le_opNorm _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Fintype.prod_sigma (fun s ↦ ‖v (σ s)‖), Equiv.prod_comp σ (fun s ↦ ‖v s‖)]
def alternatingMultilinear : ContinuousMultilinearMap ℝ
    (fun i : Fin k ↦ P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (P [⋀^(Slots d)]→L[ℝ] ℝ) := by
  let c : ℝ := 1
  let N := Fintype.card (Perm (Slots d))
  refine wedgeMultilinear.mkContinuous (c * N) fun m ↦ ?_
  change ‖alternating m‖ ≤ (c * N) * ∏ i, ‖m i‖
  have hc : 0 ≤ c := zero_le_one
  apply (alternating m).opNorm_le_bound
    (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg N)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  intro v
  change ‖alternating m v‖ ≤ _
  rw [alternating_apply]
  rw [← one_mul ‖_‖]
  change c * _ ≤ c * N * _ * _
  calc
    c * ‖∑ σ : Perm (Slots d), Perm.sign σ • ∏ i, m i (fun j ↦ v (σ ⟨i,j⟩))‖ ≤
      c * ∑ σ : Perm (Slots d), (∏ i, ‖m i‖) * ∏ s, ‖v s‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ norm_edgeProduct_le m v σ)) hc
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
theorem contDiff_alternating {r : WithTop ℕ∞} :
    ContDiff ℝ r (@alternating P _ _ k d) := (alternatingMultilinear (d := d) (P := P)).contDiff
def form {n : ℕ} (e : Slots d ≃ Fin n) (η : Factors P d) :
    P [⋀^Fin n]→L[ℝ] ℝ := reindexSlots e (alternating η)
theorem form_apply {n : ℕ} (e : Slots d ≃ Fin n)
    (η : Factors P d) (v : Fin n → P) :
    form e η v = ∑ ρ : Perm (Fin n),
      Perm.sign ρ • ∏ i, η i (fun j ↦ v (ρ (e ⟨i,j⟩))) := by
  change alternating η (v ∘ e) = _
  rw [alternating_apply]
  apply Fintype.sum_equiv e.permCongr
  intro σ
  simp [Equiv.permCongr_apply]
private theorem fderiv_form {n : ℕ} (e : Slots d ≃ Fin n)
    (η : (i : Fin k) → P → P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) {p : P} (hη : ∀ i, DifferentiableAt ℝ (η i) p)
    (w : P) : fderiv ℝ (fun x ↦ form e (η · x)) p w =
      ∑ i, form e (Function.update (η · p) i (fderiv ℝ (η i) p w)) := by
  let Z (x : P) := fun i ↦ η i x
  let dZ := ContinuousLinearMap.pi (fun i ↦ fderiv ℝ (η i) p)
  have hZ : HasFDerivAt Z dZ p := hasFDerivAt_pi.mpr fun i ↦ (hη i).hasFDerivAt
  let A := alternatingMultilinear (d := d) (P := P)
  let R := reindexSlots (P := P) e
  have h := R.hasFDerivAt.comp p ((A.hasFDerivAt (Z p)).comp p hZ)
  change fderiv ℝ (R ∘ (A ∘ Z)) p w = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply, map_sum]
  rfl
open ContinuousAlternatingMap
private theorem sum_full_derivative {n : ℕ} (D : P →L[ℝ] P [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (w : Fin (n+2) → P) :
    (∑ σ : Perm (Fin (n+2)), Perm.sign σ • (D (w (σ 0))) (fun j ↦ w (σ j.succ))) =
      Fintype.card (Perm (Fin (n+1))) • alternatizeUncurryFin D w := by
  let f (σ : Perm (Fin (n+2))) := Perm.sign σ • (D (w (σ 0))) (fun j ↦ w (σ j.succ))
  change (∑ σ, f σ) = _
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm f, Fintype.sum_prod_type]
  have hs (i : Fin (n+2)) (ρ : Perm (Fin (n+1))) : f (Perm.decomposeFin'.symm (i,ρ)) =
      ((-1 : ℤ) ^ i.val) • (D (w i)) (i.removeNth w) := by
    have ha : (D (w i)) (fun j ↦ w (i.succAbove (ρ j))) =
        Perm.sign ρ • (D (w i)) (i.removeNth w) :=
      (D (w i)).toAlternatingMap.map_perm (i.removeNth w) ρ
    simp only [f, Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm,
      Perm.decomposeFin'Symm_zero, Perm.decomposeFin'Symm_succ, ha]
    rw [← mul_smul, mul_assoc, Int.units_mul_self, mul_one, Units.smul_def, Units.val_pow_eq_pow_val]
    rfl
  simp_rw [hs]
  simp [alternatizeUncurryFin_apply, Finset.smul_sum]
private def derivativeSlots {n : ℕ} (number : Slots d ≃ Fin (n+1)) (i : Fin k) :
    Fin (d i + 2) ↪ Fin (n+2) where
  toFun := Fin.cases 0 (fun j ↦ (number ⟨i,j⟩).succ)
  inj' := by
    intro u v h
    cases u using Fin.cases <;> cases v using Fin.cases
    · rfl
    · exact False.elim ((Fin.succ_ne_zero _) h.symm)
    · exact False.elim ((Fin.succ_ne_zero _) h)
    · exact congrArg Fin.succ ((Sigma.mk.inj_iff.mp (number.injective (Fin.succ_injective _ h))).2.eq)
private theorem slot_notMem_range {n : ℕ} (number : Slots d ≃ Fin (n+1)) {i l : Fin k}
    (hl : l ≠ i) (j : Fin (d l + 1)) : (number ⟨l,j⟩).succ ∉ Set.range (derivativeSlots number i) := by
  rintro ⟨a,ha⟩
  cases a using Fin.cases with
  | zero => exact (Fin.succ_ne_zero _) ha.symm
  | succ a => exact hl (congrArg Sigma.fst (number.injective (Fin.succ_injective _ ha))).symm
private theorem signedTerm_sum_zero {n : ℕ} (number : Slots d ≃ Fin (n+1))
    (η : Factors P d) (i : Fin k)
    (D : P →L[ℝ] P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (hD : alternatizeUncurryFin D = 0) (v : Fin (n+2) → P) :
    (∑ σ : Perm (Fin (n+2)), Perm.sign σ •
      ((∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number ⟨l,j⟩).succ))) *
        (D (v (σ 0))) (fun j ↦ v (σ (number ⟨i,j⟩).succ)))) = 0 := by
  let E := derivativeSlots number i
  let lift (τ : Perm (Fin (d i + 2))) := τ.viaFintypeEmbedding E
  let other (σ : Perm (Fin (n+2))) :=
    ∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number ⟨l,j⟩).succ))
  let t (σ : Perm (Fin (n+2))) := Perm.sign σ •
    (other σ * (D (v (σ 0))) (fun j ↦ v (σ (number ⟨i,j⟩).succ)))
  have hother (σ : Perm (Fin (n+2))) (τ : Perm (Fin (d i + 2))) : other (σ * lift τ) = other σ := by
    apply Finset.prod_congr rfl
    intro l hl
    congr 1
    funext j
    rw [Perm.mul_apply, show lift τ (number ⟨l,j⟩).succ = (number ⟨l,j⟩).succ from
      τ.viaFintypeEmbedding_apply_notMem_range E
        (slot_notMem_range number (Finset.mem_erase.mp hl).1 j)]
  have hrow (σ : Perm (Fin (n+2))) : ∑ τ : Perm (Fin (d i + 2)), t (σ * lift τ) = 0 := by
    let w (a : Fin (d i + 2)) := v (σ (E a))
    have hσ (τ : Perm (Fin (d i + 2))) : t (σ * lift τ) = Perm.sign σ • (other σ *
        (Perm.sign τ • (D (w (τ 0))) (fun j ↦ w (τ j.succ)))) := by
      have hsign : Perm.sign (lift τ) = Perm.sign τ := Perm.sign_extendDomain τ _
      have h0 : lift τ 0 = E (τ 0) := τ.viaFintypeEmbedding_apply_image E 0
      have hs (j : Fin (d i + 1)) : lift τ (number ⟨i,j⟩).succ = E (τ j.succ) :=
        τ.viaFintypeEmbedding_apply_image E j.succ
      simp only [t, map_mul, hother, Perm.mul_apply, h0, hs, hsign, mul_smul, mul_smul_comm, w]
    simp_rw [hσ]
    rw [← Finset.smul_sum, ← Finset.mul_sum, sum_full_derivative D w, hD]
    simp
  have hsum (τ : Perm (Fin (d i + 2))) : ∑ σ, t (σ * lift τ) = ∑ σ, t σ :=
    Equiv.sum_comp (Equiv.mulRight (lift τ)) t
  have hmean : (Fintype.card (Perm (Fin (d i + 2)))) • (∑ σ, t σ) = 0 := calc
    _ = ∑ τ : Perm (Fin (d i + 2)), ∑ σ, t (σ * lift τ) := by simp [hsum]
    _ = ∑ σ, ∑ τ : Perm (Fin (d i + 2)), t (σ * lift τ) := Finset.sum_comm
    _ = 0 := by simp [hrow]
  simpa only [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] using hmean
private theorem sum_insert_perms {n : ℕ} (F : Fin (n+2) → (Fin (n+1) → Fin (n+2)) → ℝ) :
    (∑ a : Fin (n+2), ((-1 : ℤ) ^ a.val) •
      ∑ ρ : Perm (Fin (n+1)), Perm.sign ρ • F a (a.succAbove ∘ ρ)) =
      ∑ σ : Perm (Fin (n+2)), Perm.sign σ • F (σ 0) (fun j ↦ σ j.succ) := by
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm
    (fun σ : Perm (Fin (n+2)) ↦ Perm.sign σ • F (σ 0) (fun j ↦ σ j.succ)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm, Perm.decomposeFin'Symm_zero,
    Perm.decomposeFin'Symm_succ, mul_smul, Units.smul_def, Units.val_pow_eq_pow_val]
  rfl
private theorem prod_update_form (η : Factors P d) (i : Fin k)
    (a : P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (v : (l : Fin k) → Fin (d l + 1) → P) :
    (∏ l, Function.update η i a l (v l)) = (∏ l ∈ Finset.univ.erase i, η l (v l)) * a (v i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
private theorem sum_differentiated_edge {n : ℕ} (number : Slots d ≃ Fin (n+1))
    (η : Factors P d) (i : Fin k)
    (D : P →L[ℝ] P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (hD : alternatizeUncurryFin D = 0) (v : Fin (n+2) → P) :
    (∑ a : Fin (n+2), ((-1 : ℤ) ^ a.val) •
      form number (Function.update η i (D (v a))) (a.removeNth v)) = 0 := by
  let F (a : Fin (n+2)) (g : Fin (n+1) → Fin (n+2)) :=
    (∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (g (number ⟨l,j⟩)))) *
      D (v a) (fun j ↦ v (g (number ⟨i,j⟩)))
  have hform (a : Fin (n+2)) : form number (Function.update η i (D (v a))) (a.removeNth v) =
      ∑ ρ : Perm (Fin (n+1)), Perm.sign ρ • F a (a.succAbove ∘ ρ) := by
    rw [form_apply]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [prod_update_form η i (D (v a)) (fun l j ↦ a.removeNth v (ρ (number ⟨l,j⟩)))]
    rfl
  simp_rw [hform]
  rw [sum_insert_perms F, signedTerm_sum_zero number η i D hD v]
theorem extDeriv_form {n : ℕ} (number : Slots d ≃ Fin (n+1))
    (η : (i : Fin k) → P → P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) {p : P}
    (hη : ∀ i, DifferentiableAt ℝ (η i) p) (hc : ∀ i, extDeriv (η i) p = 0) :
    extDeriv (fun x ↦ form number (η · x)) p = 0 := by
  ext v
  change alternatizeUncurryFin _ v = 0
  rw [alternatizeUncurryFin_apply]
  simp only [fderiv_form number η hη, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ sum_differentiated_edge number (η · p) i
    (fderiv ℝ (η i) p) (hc i) v
end
end Submission.Obl.Surgery__movingMeridianMoment.MixedProduct
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.Triple
open Equiv MixedProduct TypeIIOrdinaryArea
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff
noncomputable section
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
def degrees : Fin 3 → ℕ := Fin.cases 0 (fun _ ↦ 1)
def order : Slots degrees ≃ Fin 5 where
  toFun z := (if z.1 = 0 then 0 else if z.1 = 1 then 1 else 3) + Fin.ofNat 5 z.2.val
  invFun := ![⟨0,0⟩,⟨1,0⟩,⟨1,1⟩,⟨2,0⟩,⟨2,1⟩]
  left_inv := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def three (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) : Factors P degrees :=
  Fin.cases a (Fin.cases b fun _ ↦ c)
def product (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) :=
  form order (three a b c)
theorem smoothAt_product {a : Prism.Form P 1} {b c : Prism.Form P 2} {p : P}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p) :
    ContDiffAt ℝ ∞ (fun x ↦ product (a x) (b x) (c x)) p := by
  change ContDiffAt ℝ ∞ ((Submission.Lib.DiskGraphCalculus.reindexSlots order) ∘
    alternating ∘ fun x ↦ three (a x) (b x) (c x)) p
  have hh : ContDiffAt ℝ ∞ (fun x ↦ three (a x) (b x) (c x)) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> assumption
  exact (Submission.Lib.DiskGraphCalculus.reindexSlots (P := P) order).contDiff.contDiffAt.comp p
    (contDiff_alternating.contDiffAt.comp p hh)
theorem closed_product {a : Prism.Form P 1} {b c : Prism.Form P 2} {p : P}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p)
    (da : extDeriv a p = 0) (db : extDeriv b p = 0) (dc : extDeriv c p = 0) :
    extDeriv (fun x ↦ product (a x) (b x) (c x)) p = 0 := by
  apply extDeriv_form (n := 4) order (fun i x ↦ three (a x) (b x) (c x) i)
  · intro i
    fin_cases i
    exacts [ha.differentiableAt (by simp),hb.differentiableAt (by simp),hc.differentiableAt (by simp)]
  · intro i
    fin_cases i <;> assumption
private def alt {n : ℕ} (f : (Fin n → P) → ℝ) (v : Fin n → P) :=
  ∑ σ : Perm (Fin n), Perm.sign σ • f (v ∘ σ)
private theorem alt_succ {n : ℕ} (f : (Fin (n+2) → P) → ℝ) (v : Fin (n+2) → P) :
    alt f v = ∑ i : Fin (n+2), (-1 : ℝ)^i.val *
      alt (fun w ↦ f (Fin.cons (v i) w)) (i.removeNth v) := by
  unfold alt
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm
    (fun σ : Perm (Fin (n+2)) ↦ Perm.sign σ • f (v ∘ σ)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he : v ∘ Perm.decomposeFin'.symm (i,σ) =
      Fin.cons (v i) (i.removeNth v ∘ σ) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.removeNth]
  rw [he]
  simp [Perm.sign_decomposeFin'Symm, mul_smul, Units.smul_def, Units.val_pow_eq_pow_val,
    zsmul_eq_mul]
private theorem alt_one (f : (Fin 1 → P) → ℝ) (v : Fin 1 → P) : alt f v = f v := by
  simp [alt, Finset.univ_unique, Subsingleton.elim (default : Perm (Fin 1)) 1]
private theorem swap_two (b : P [⋀^Fin 2]→L[ℝ] ℝ) (x y : P) : b ![y,x] = -b ![x,y] := by
  have h := b.toAlternatingMap.map_swap ![x,y] (i := 0) (j := 1) (by decide)
  change b (![x,y] ∘ swap 0 1) = -b ![x,y] at h
  rwa [show ![x,y] ∘ swap 0 1 = ![y,x] by funext j; fin_cases j <;> simp] at h
private theorem alt_four (b c : P [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → P) :
    alt (fun w : Fin 4 → P ↦ b ![w 0,w 1] * c ![w 2,w 3]) v =
    4 * fourValue (fun x y ↦ b ![x,y]) (fun x y ↦ c ![x,y]) v := by
  have pair (i j : Fin 4) (A : P [⋀^Fin 2]→L[ℝ] ℝ) (h : i < j) :
      A ![v j,v i] = -A ![v i,v j] := swap_two A _ _
  simp only [alt_succ (n := 2), alt_succ (n := 1), alt_succ (n := 0), alt_one,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,add_zero]
  have cons2 (x : P) (w : Fin 2 → P) :
      Fin.cons (α := fun _ ↦ P) x w 2 = w 1 := rfl
  have cons2' (x : P) (w : Fin 3 → P) : Fin.cons (α := fun _ ↦ P) x w 2 = w 1 := rfl
  have cons3 (x : P) (w : Fin 3 → P) :
      Fin.cons (α := fun _ ↦ P) x w 3 = w 2 := rfl
  norm_num [Fin.lt_def,Fin.ext_iff,show (Fin.succ (2:Fin 3)) = (3:Fin 4) by decide, show (Fin.castSucc (2:Fin 3)) = (2:Fin 4) by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, fourValue, cons2, cons2', cons3, Fin.tail, Fin.removeNth, Fin.succAbove,
    pair 0 1 _ (by decide),pair 0 2 _ (by decide),pair 0 3 _ (by decide),
    pair 1 2 _ (by decide),pair 1 3 _ (by decide),pair 2 3 _ (by decide)]
  <;> ring
theorem value (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 5 → P) :
    product a b c v = 4 * fiveValue (fun x ↦ a ![x]) (fun x y ↦ b ![x,y])
      (fun x y ↦ c ![x,y]) v := by
  have ut (z : Fin 5 → P) : (∏ i, three a b c i (fun j ↦ z (order ⟨i,j⟩))) =
      a ![z 0] * (b ![z 1,z 2] * c ![z 3,z 4]) := by
    rw [Fin.prod_univ_three,mul_assoc]
    congr 1
    · apply congrArg a
      funext j
      fin_cases j <;> rfl
    · congr 1
      · apply congrArg b
        funext j
        fin_cases j <;> rfl
      · apply congrArg c
        funext j
        fin_cases j <;> rfl
  rw [product,form_apply]
  trans alt (fun z : Fin 5 → P ↦ a ![z 0] * (b ![z 1,z 2] * c ![z 3,z 4])) v
  · apply Finset.sum_congr rfl
    intro σ _
    exact congrArg (Perm.sign σ • ·) (ut (v ∘ σ))
  rw [alt_succ,fiveValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ * alt (fun w : Fin 4 → P ↦ a ![v i] * (b ![w 0,w 1] * c ![w 2,w 3])) _ = _
  have scale (s : ℝ) (f : (Fin 4 → P) → ℝ) (u : Fin 4 → P) :
      alt (fun w ↦ s*f w) u = s * alt f u := by simp [alt,Finset.mul_sum,mul_smul_comm]
  rw [scale,alt_four]
  change _ * (_ * (4 * fourValue _ _ (v ∘ i.succAbove))) = _
  ring
theorem pull (L : P →L[ℝ] Q) (a : Q [⋀^Fin 1]→L[ℝ] ℝ) (b c : Q [⋀^Fin 2]→L[ℝ] ℝ) :
    product (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) (c.compContinuousLinearMap L) =
      (product a b c).compContinuousLinearMap L := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,product,form_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
theorem scale (s : ℝ) (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) :
    product (s • a) (s • b) (s • c) = s^3 • product a b c := by
  ext v
  simp only [value,ContinuousAlternatingMap.smul_apply,smul_eq_mul,fiveValue,fourValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end
end Submission.Obl.Surgery__movingMeridianMoment.Triple
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.Interpolant
open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff
open PhysicalPage CoherentDeletions TypeIISurface MeridianData AngularForms RelativePage MeridianComparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open CompactPrimitive (ZeroFaces)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms (pull_add pull_identity pull_value)
open Submission.Lib.SurgeryVertex (Leaf)
noncomputable section
variable {M : Motion} {F : M.Flags} {k : ℕ}
structure Face (M : Motion) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  src : Set X
  unique : UniqueDiffOn ℝ src
  incl : X → D
  smooth : ContDiff ℝ ∞ incl
  mem : MapsTo incl src (ambient V)
  location : X → V
  smooth_location : ContDiff ℝ ∞ location
  common : ∀ (F : M.Flags) (c : Leaf), EqOn (pos M F c ∘ incl) location src
  zeroTrace : ∀ {d : ℕ} (a : Form D d), ZeroFaces a univ → EqOn a 0 (square (W M)ᶜ) →
    EqOn (pull incl a) 0 src
def timeLocation (M : Motion) (t : ℝ) : ℝ × V → V := if t = 0 then Prod.snd else endpoint M
def timeFace (M : Motion) (t : ℝ) (ht : t = 0 ∨ t = 1) : Face M (ℝ × V) where
  src := band univ
  unique := uniqueDiff_band uniqueDiffOn_univ
  incl := Prod.mk t
  smooth := contDiff_const.prodMk contDiff_id
  mem := fun _ hz ↦ ⟨by rcases ht with rfl | rfl <;> simp,hz⟩
  location := timeLocation M t
  smooth_location := by
    unfold timeLocation
    split
    · exact contDiff_snd
    · exact smooth_endpoint M
  common := by
    intro F c x _
    rcases ht with rfl | rfl
    · simpa [timeLocation] using start M F c x
    · simpa [timeLocation] using finish M F c x
  zeroTrace := fun _ hf _ ↦ hf.first t ht
def heightFace (M : Motion) (s : ℝ) (hs : s = 0 ∨ s = 1) : Face M (ℝ × V) where
  src := band univ
  unique := uniqueDiff_band uniqueDiffOn_univ
  incl := cylinder (Prod.mk s)
  smooth := contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_cylinder (contDiffAt_const.prodMk contDiffAt_id)
  mem := fun _ hz ↦ ⟨hz.1,by change s ∈ Icc (0:ℝ) 1; rcases hs with rfl | rfl <;> simp,hz.2⟩
  location := Prod.snd
  smooth_location := contDiff_snd
  common := fun F c x _ ↦ seam M F c x.1 (s,x.2) (by rcases hs with rfl | rfl <;> norm_num)
  zeroTrace := fun _ hf _ ↦ hf.second s hs
def outerFace (M : Motion) : Face M D where
  src := square (W M)ᶜ
  unique := uniqueDiff_band (uniqueDiff_band (open_exterior M).uniqueDiffOn)
  incl := id
  smooth := contDiff_id
  mem := fun _ hz ↦ ⟨hz.1,hz.2.1,trivial⟩
  location := space
  smooth_location := smooth_space
  common := fun F c _ hz ↦ outside M F c _ hz.2.1 hz.2.2
  zeroTrace := fun a _ ha ↦ (pull_identity a).symm ▸ ha
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (C : Cutoff M) (L : Leg M F (k+1))
variable (B : Primitive (difference C L) (W M)ᶜ)
def field : Form (ℝ × D) (k+1) := family C L + extDeriv (weighted B.form)
theorem field_regular : Regular (field C L B) (band (ambient V)) :=
  fun z hz ↦ (regular_family C L z hz).add (smooth_d (smooth_weighted (B.regular _ hz.2)))
theorem field_closed : Closed (field C L B) (band (square (W M))) := by
  intro z hz
  have hw := smooth_weighted (z := z) (B.regular z.2 ⟨hz.2.1,hz.2.2.1,trivial⟩)
  rw [field,extDeriv_add ((regular_family C L z ⟨hz.1,hz.2.1,hz.2.2.1,trivial⟩).differentiableAt (by simp))
    ((smooth_d hw).differentiableAt (by simp)),extDeriv_extDeriv_apply hw (by simp),add_zero]
  exact closed_family C L z hz
theorem trace_field {z : D} (hz : z ∈ ambient V) {t : ℝ} (ht : t ∈ Icc 0 1) :
    trace t (field C L B) z = slice C L t z + t • difference C L z := by
  rw [trace,field,pull_add]
  change trace t (family C L) z + trace t (extDeriv (weighted B.form)) z = _
  rw [trace_family C L ht hz,← extDeriv_trace (smooth_weighted (z := (t,z)) (B.regular _ hz)),
    trace_weighted,extDeriv_smul,B.deriv hz]
theorem trace_field_zero : EqOn (trace 0 (field C L B)) (slice C L 0) (ambient V) := by
  intro z hz
  rw [trace_field C L B hz (by simp),zero_smul,add_zero]
theorem trace_field_one : EqOn (trace 1 (field C L B)) (finalForm C L) (ambient V) := by
  intro z hz
  rw [trace_field C L B hz (by simp),one_smul]
  simp only [difference,Pi.sub_apply]
  abel
theorem face_field (A : Face M X) {z : ℝ × X} (hz : z ∈ band A.src) :
    pull (cylinder A.incl) (field C L B) z =
    C.weight (space (A.incl z.2)) • pull (cylinder A.location) (pull L.stat (angular (k+1))) z := by
  have hc := smooth_cylinder (w := z) A.smooth.contDiffAt
  have hg := smooth_cylinder (w := z) A.smooth_location.contDiffAt
  have hm := A.mem hz.2
  have hb := A.zeroTrace B.form B.faces B.away
  have he : EqOn (weighted (pull A.incl B.form)) 0 (band A.src) := by
    intro w hw
    change w.1 • pull Prod.snd (pull A.incl B.form) w = 0
    rw [pull_eq_zero (hb hw.2),smul_zero]
  have hw := smooth_weighted (z := cylinder A.incl z) (B.regular _ hm)
  have hw' := smooth_weighted (z := z) (smooth_pull A.smooth.contDiffAt (B.regular _ hm))
  rw [field,pull_add]
  change pull (cylinder A.incl) (family C L) z + pull (cylinder A.incl) (extDeriv (weighted B.form)) z = _
  rw [← extDeriv_pull hc hw,pull_weighted A.smooth,
    extDeriv_zero_of_eqOn hz (uniqueDiff_band A.unique z hz) hw' he, add_zero]
  have hzG (h : space (A.incl z.2) ∈ good) : A.incl z.2 ∈ square good := ⟨hm.1,hm.2.1,h⟩
  rw [family,pull_masked C (hc.differentiableAt (by simp)) (fun h ↦
    (smooth_H L (z := cylinder A.incl z) ⟨hz.1,hzG h⟩).1.differentiableAt (by simp))]
  change C.weight (space (A.incl z.2)) • pull (H L ∘ cylinder A.incl) (angular (k+1)) z = _
  by_cases h : space (A.incl z.2) ∈ good
  · apply congrArg (C.weight (space (A.incl z.2)) • ·)
    have hl : pos M F L.leaf (A.incl z.2) = A.location z.2 := A.common F L.leaf hz.2
    have hs := (L.stat_regular _ hz.1 _ (hzG h)).1
    rw [hl] at hs
    rw [pull_comp _ (hg.differentiableAt (by simp)) (hs.differentiableAt (by simp))]
    apply Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms.pull_eqOn _
      (((smooth_H L (z := cylinder A.incl z) ⟨hz.1,hzG h⟩).1.comp z hc).differentiableAt (by simp))
      ((hs.comp z hg).differentiableAt (by simp)) (uniqueDiff_band A.unique z hz) hz
    intro w hw
    exact congrArg (fun v ↦ L.stat (w.1,v)) (A.common F L.leaf hw.2)
  · rw [(C.outside _ h).self_of_nhds,zero_smul,zero_smul]
variable (M F) in
def total (C : Cutoff M) : Form (ℝ × D) 5 :=
  fun z ↦ Triple.product
    (field C (phaseLeg M F) (primitiveOne C _) z)
    (field C (pegLeg M F) (primitiveTwo C _) z)
    (field C (markLeg M F) (primitiveTwo C _) z)
theorem total_regular : Regular (total M F C) (band (ambient V)) :=
  fun z hz ↦ Triple.smoothAt_product (field_regular C _ _ z hz) (field_regular C _ _ z hz)
    (field_regular C _ _ z hz)
theorem pull_product {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y)
    (a : Form Y 1) (b c : Form Y 2) (x : X) :
    pull f (fun y ↦ Triple.product (a y) (b y) (c y)) x =
    Triple.product (pull f a x) (pull f b x) (pull f c x) :=
  (Triple.pull _ _ _ _).symm
theorem face_total (A : Face M X) : EqOn (pull (cylinder A.incl) (total M F C)) 0 (band A.src) := by
  intro z hz
  change pull _ (fun y ↦ Triple.product _ _ _) z = 0
  rw [pull_product,face_field C _ _ A hz,face_field C _ _ A hz,face_field C _ _ A hz,Triple.scale]
  rw [← pull_product]
  have zero5 (a : (ℝ × V) [⋀^Fin 5]→L[ℝ] ℝ) : a = 0 := by
    have hr : Module.finrank ℝ (ℝ × V) = 4 := by
      rw [Module.finrank_prod,(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).toLinearEquiv.finrank_eq,
        Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex]
    ext v
    exact a.toAlternatingMap.map_linearDependent v fun h ↦ by
      have hn := h.fintype_card_le_finrank
      simp [hr] at hn
  rw [pull_eq_zero (zero5 _),smul_zero]
theorem away_total : EqOn (total M F C) 0 (band (square (W M)ᶜ)) := by
  intro z hz
  have h := face_total (F := F) C (outerFace M) hz
  change pull id (total M F C) z = 0 at h
  rwa [pull_identity] at h
theorem total_closed : Closed (total M F C) (band (ambient V)) := by
  intro z hz
  by_cases h : z.2.2.2 ∈ W M
  · have hw : z ∈ band (square (W M)) := ⟨hz.1,hz.2.1,hz.2.2.1,h⟩
    exact Triple.closed_product (field_regular C _ _ z hz) (field_regular C _ _ z hz)
      (field_regular C _ _ z hz) (field_closed C _ _ z hw) (field_closed C _ _ z hw) (field_closed C _ _ z hw)
  · have he : z ∈ band (square (W M)ᶜ) := ⟨hz.1,hz.2.1,hz.2.2.1,h⟩
    exact extDeriv_zero_of_eqOn he (uniqueDiff_band (outerFace M).unique z he)
      (total_regular C z hz) (away_total C)
end
end Submission.Obl.Surgery__movingMeridianMoment.Interpolant
end
section
namespace Submission.Lib.TetrahedronLocalization
open Equiv MeasureTheory
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronGraphs
open Submission.Lib.DiskGraphForms
open scoped ContDiff
noncomputable section
private def coordinates : Fin 2 ⊕ (Fin 4 × Fin 4) ≃ Fin 18 :=
  ((Equiv.refl (Fin 2)).sumCongr finProdFinEquiv).trans finSumFinEquiv
private def coordinatePerm (π : Perm (Fin 4)) : Perm (Fin 18) :=
  coordinates.permCongr ((Equiv.refl (Fin 2)).sumCongr (Equiv.prodCongrLeft fun _ : Fin 4 ↦ π))
def relabelVertices (π : Perm (Fin 4)) : Total ≃ₗᵢ[ℝ] Total :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coordinatePerm π).symm
private theorem coordinatePerm_sign (π : Perm (Fin 4)) : Perm.sign (coordinatePerm π) = 1 := by
  simp [coordinatePerm, Perm.sign_prodCongrLeft, pow_succ]
private theorem coordinates_vertex (i j : Fin 4) :
    coordinates (Sum.inr (i, j)) = (⟨2 + 4 * i.val + j.val, by omega⟩ : Fin 18) := by
  apply Fin.ext
  change 2 + (j.val + 4 * i.val) = 2 + 4 * i.val + j.val
  omega
theorem parameter_relabelVertices (π : Perm (Fin 4)) (z : Total) :
    parameter (relabelVertices π z) = parameter z := by
  have h (i : Fin 2) : (relabelVertices π z) (coordinates (.inl i)) = z (coordinates (.inl i)) := by
    change z (coordinatePerm π (coordinates (.inl i))) = _
    rw [coordinatePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  exact Prod.ext (h 0) (h 1)
theorem vertex_relabelVertices (π : Perm (Fin 4)) (z : Total) (i : Fin 4) :
    vertex (relabelVertices π z) i = vertex z (π i) := by
  apply PiLp.ext
  intro j
  change z (coordinatePerm π ⟨2 + 4 * i.val + j.val, _⟩) = z ⟨2 + 4 * (π i).val + j.val, _⟩
  rw [← coordinates_vertex i j, ← coordinates_vertex (π i) j, coordinatePerm,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl
theorem relabelVertices_mem_configurations (π : Perm (Fin 4)) (z : Total) :
    relabelVertices π z ∈ configurations ↔ z ∈ configurations := by
  change parameter _ ∈ square ∧ Function.Injective (vertex _) ↔ _
  rw [parameter_relabelVertices]
  have he : vertex (relabelVertices π z) = vertex z ∘ π := funext (vertex_relabelVertices π z)
  rw [he, π.injective_comp]
  rfl
private def firstVertex : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def lastVertex : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
private theorem ordering_pair (i : Fin 6) : (ordering i).val = s(firstVertex i, lastVertex i) := by
  fin_cases i <;> rfl
private def edgePerm (π : Perm (Fin 4)) : Perm (Fin 6) :=
  ordering.symm.permCongr (onEdges π)
private theorem edgePerm_endpoints (π : Perm (Fin 4)) (i : Fin 6) :
    (π (firstVertex i), π (lastVertex i)) = (firstVertex (edgePerm π i), lastVertex (edgePerm π i)) ∨
      (π (firstVertex i), π (lastVertex i)) = (lastVertex (edgePerm π i), firstVertex (edgePerm π i)) := by
  apply Sym2.mk_eq_mk_iff.mp
  change s(π (firstVertex i), π (lastVertex i)) = s(firstVertex (edgePerm π i), lastVertex (edgePerm π i))
  rw [← ordering_pair]
  change _ = (ordering (ordering.symm (onEdges π (ordering i)))).val
  rw [Equiv.apply_symm_apply]
  change _ = (ordering i).val.map π
  rw [ordering_pair]
  rfl
private theorem differentiable_projection (i : Fin 6) : Differentiable ℝ (edgeProjection i) := by
  suffices h : ContDiff ℝ ∞ (edgeProjection i) from h.differentiable (by simp)
  delta edgeProjection parameter vertex
  fun_prop
private theorem pull_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : X → Y} {f : Y → Z} {x : X} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) (η : ThreeForm Z) :
    pull (f ∘ g) η x = (pull f η (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  delta pull
  rw [fderiv_comp x hf hg]
  rfl
private def reversePair (x : PairChart) : PairChart := (x.1, x.2.swap)
private theorem edge_pull_relabel {p : SmoothLoop} (w : Propagator p) (π : Perm (Fin 4))
    {z : Total} (hz : z ∈ configurations) (i : Fin 6) :
    (pull (edgeProjection i) (interior w.form) (relabelVertices π z)).compContinuousLinearMap
      (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap =
    pull (edgeProjection (edgePerm π i)) (interior w.form) z := by
  let L := (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap
  have h := pull_comp (g := L) (x := z) ((differentiable_projection i) _) L.differentiableAt (interior w.form)
  rw [L.fderiv] at h
  refine h.symm.trans ?_
  let j := edgePerm π i
  have eqPair (u : Total) : edgeProjection i (L u) =
      (parameter u, vertex u (π (firstVertex i)), vertex u (π (lastVertex i))) := by
    change (parameter (relabelVertices π u), vertex (relabelVertices π u) (firstVertex i),
      vertex (relabelVertices π u) (lastVertex i)) = _
    rw [parameter_relabelVertices, vertex_relabelVertices, vertex_relabelVertices]
  obtain hsame | hswap := edgePerm_endpoints π i
  · have he : edgeProjection i ∘ L = edgeProjection j := by
      funext u
      exact (eqPair u).trans (congrArg (fun ab : Fin 4 × Fin 4 ↦
        (parameter u, vertex u ab.1, vertex u ab.2)) hsame)
    rw [he]
  · have he : edgeProjection i ∘ L = reversePair ∘ edgeProjection j := by
      funext u
      exact (eqPair u).trans (congrArg (fun ab : Fin 4 × Fin 4 ↦
        (parameter u, vertex u ab.1, vertex u ab.2)) hswap)
    have hd : (edgeProjection j z).2.1 ≠ (edgeProjection j z).2.2 := by
      apply hz.2.ne
      change firstVertex j ≠ lastVertex j
      exact (by decide : ∀ k, firstVertex k ≠ lastVertex k) j
    rw [he, pull_comp (by delta reversePair Prod.swap; fun_prop) ((differentiable_projection j) z),
      show pull reversePair (interior w.form) (edgeProjection j z) = _ from w.symmetric _ hz.1 hd]
    rfl
private def coordinateFrame (i : Fin 6 × Fin 3) : Total :=
  EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)
private theorem relabel_frame (π : Perm (Fin 4)) (i : Fin 6 × Fin 3) :
    relabelVertices π (coordinateFrame i) =
      coordinateFrame ((finProdFinEquiv.symm.permCongr (coordinatePerm π).symm) i) := by
  simp [coordinateFrame, relabelVertices, EuclideanSpace.basisFun_apply, Equiv.permCongr_apply]
private theorem wedge_relabel {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (τ : Perm (Fin k)) (hτ : Perm.sign τ = 1) (L : P →L[ℝ] P)
    (a b : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ)
    (he : (fun i ↦ (a i).compContinuousLinearMap L) = b ∘ τ) :
    (edgeWedge a).compContinuousLinearMap L = edgeWedge b := by
  rw [← edgeWedge_pullback, he, edgeWedge_relabel, hτ, one_smul]
private theorem evaluateEdges_relabel (π : Perm (Fin 4))
    (v : Fin 6 × Fin 3 → Total) (σ : Perm (Fin 6 × Fin 3)) (hs : Perm.sign σ = 1)
    (hv : relabelVertices π ∘ v = v ∘ σ)
    (a b : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ)
    (he : (fun i ↦ (a i).compContinuousLinearMap
      (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap) = b ∘ edgePerm π) :
    edgeWedge a v = edgeWedge b v := by
  let L := (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap
  have hsign : Perm.sign (edgePerm π) = 1 := by simp [edgePerm, onEdges_sign]
  have hw := wedge_relabel _ hsign L a b he
  have evaluate (A B : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ) (h : A.compContinuousLinearMap L = B) :
      A v = B v := by
    have hperm := A.toAlternatingMap.map_perm v σ
    rw [hs, one_smul] at hperm
    calc
      A v = A (v ∘ σ) := hperm.symm
      _ = A (L ∘ v) := congrArg A hv.symm
      _ = (A.compContinuousLinearMap L) v := rfl
      _ = B v := DFunLike.congr_fun h _
  exact evaluate (edgeWedge a) (edgeWedge b) hw
theorem density_relabelVertices {p : SmoothLoop} (w : Propagator p) (π : Perm (Fin 4))
    {z : Total} (hz : z ∈ configurations) :
    density w.form (relabelVertices π z) = density w.form z := by
  delta density
  let σ : Perm (Fin 6 × Fin 3) := finProdFinEquiv.symm.permCongr (coordinatePerm π).symm
  apply evaluateEdges_relabel π _ σ (by simp [σ, coordinatePerm_sign])
  · exact funext (relabel_frame π)
  · exact funext (edge_pull_relabel w π hz)
end
end Submission.Lib.TetrahedronLocalization
end
section
namespace Submission.Lib.TetrahedronLocalization
open Equiv Set MeasureTheory Function
open Submission.Lib.TetrahedronIntegral
noncomputable section
private theorem continuous_parameter : Continuous parameter := by
  delta parameter
  fun_prop
private theorem continuous_vertex (i : Fin 4) : Continuous (fun z ↦ vertex z i) := by
  delta vertex
  fun_prop
theorem measurableSet_configurations : MeasurableSet configurations := by
  change MeasurableSet ((parameter ⁻¹' square) ∩ {z | Injective (vertex z)})
  apply MeasurableSet.inter ((measurableSet_Icc.prod measurableSet_Icc).preimage continuous_parameter.measurable)
  change MeasurableSet {z : Total | ∀ (i j : Fin 4), vertex z i = vertex z j → i = j}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, imp_false]
    exact (measurableSet_eq_fun (continuous_vertex i).measurable
      (continuous_vertex j).measurable).compl
def chamber (U : Fin 4 → Set (Base × E)) (π : Perm (Fin 4)) : Set Total :=
  {z | z ∈ configurations ∧ ∀ i, (parameter z, vertex z i) ∈ U (π i)}
def allPieces (U : Fin 4 → Set (Base × E)) : Set Total :=
  {z | z ∈ configurations ∧ ∀ j, ∃ i, (parameter z, vertex z i) ∈ U j}
theorem measurableSet_chamber {U : Fin 4 → Set (Base × E)} (hU : ∀ j, MeasurableSet (U j))
    (π : Perm (Fin 4)) : MeasurableSet (chamber U π) := by
  change MeasurableSet (configurations ∩ {z | ∀ i, (parameter z, vertex z i) ∈ U (π i)})
  refine measurableSet_configurations.inter ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ (hU (π i)).preimage (continuous_parameter.prodMk (continuous_vertex i)).measurable
private theorem chamber_pairwise {U : Fin 4 → Set (Base × E)} (hU : Pairwise (onFun Disjoint U)) :
    Pairwise (onFun Disjoint (chamber U)) := by
  intro π τ h
  obtain ⟨i, hi⟩ := not_forall.mp (mt Perm.ext h)
  exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (hU hi) (hx.2 i) (hy.2 i)
theorem allPieces_eq_union {U : Fin 4 → Set (Base × E)} (hU : Pairwise (onFun Disjoint U)) :
    allPieces U = ⋃ π, chamber U π := by
  classical
  ext z
  constructor
  · rintro ⟨hz, h⟩
    choose f hf using h
    have hinj : Injective f := by
      intro a b he
      by_contra hab
      exact Set.disjoint_left.mp (hU hab) (hf a) (he ▸ hf b)
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine Set.mem_iUnion.mpr ⟨e.symm, hz, fun i ↦ ?_⟩
    have hfi : f (e.symm i) = i := e.apply_symm_apply i
    simpa only [hfi] using hf (e.symm i)
  · intro h
    obtain ⟨π, hc, hπ⟩ := Set.mem_iUnion.mp h
    exact ⟨hc, fun j ↦ ⟨π.symm j, by simpa only [π.apply_symm_apply] using hπ (π.symm j)⟩⟩
private theorem preimage_chamber (U : Fin 4 → Set (Base × E)) (π : Perm (Fin 4)) :
    relabelVertices π ⁻¹' chamber U π = chamber U 1 := by
  ext z
  change (relabelVertices π z ∈ configurations ∧ ∀ i,
    (parameter (relabelVertices π z), vertex (relabelVertices π z) i) ∈ U (π i)) ↔ _
  simp only [relabelVertices_mem_configurations, parameter_relabelVertices, vertex_relabelVertices,
    chamber, Set.mem_ofPred_eq, Perm.one_apply]
  apply and_congr_right
  intro _
  exact ⟨fun h i ↦ by simpa only [π.apply_symm_apply] using h (π.symm i), fun h i ↦ h (π i)⟩
theorem integral_chamber {p : SmoothLoop} (w : Propagator p)
    {U : Fin 4 → Set (Base × E)} (hU : ∀ j, MeasurableSet (U j)) (π : Perm (Fin 4)) :
    (∫ z in chamber U π, density w.form z) = ∫ z in chamber U 1, density w.form z := by
  have h := (relabelVertices π).measurePreserving.setIntegral_preimage_emb
    (relabelVertices π).toHomeomorph.measurableEmbedding (density w.form) (chamber U π)
  rw [preimage_chamber] at h
  exact h.symm.trans (setIntegral_congr_fun (measurableSet_chamber hU 1)
    (fun _ hz ↦ density_relabelVertices w π hz.1))
theorem integral_allPieces {p : SmoothLoop} (w : Propagator p)
    {U : Fin 4 → Set (Base × E)} (hU : ∀ j, MeasurableSet (U j)) (hd : Pairwise (onFun Disjoint U))
    (hint : IntegrableOn (density w.form) (allPieces U)) :
    (∫ z in allPieces U, density w.form z) = 24 * ∫ z in chamber U 1, density w.form z := by
  rw [allPieces_eq_union hd] at hint ⊢
  rw [integral_iUnion_fintype (measurableSet_chamber hU) (chamber_pairwise hd)
    (fun π ↦ hint.mono_set (Set.subset_iUnion _ π))]
  simp only [integral_chamber w hU, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]
end
end Submission.Lib.TetrahedronLocalization
end
section
namespace Submission.Lib.DiskGraphCalculus
open Equiv MeasureTheory
open Submission.Lib.FixedDisk Submission.Lib.DiskGraphForms Submission.Lib.DiskAngular
noncomputable section
variable {k : ℕ}
private theorem blockPerm_injective : Function.Injective
    (Equiv.prodCongrRight : (Fin k → Perm (Fin 3)) → Perm (Fin k × Fin 3)) := by
  intro π ρ h
  funext i
  apply Equiv.ext
  intro j
  exact congrArg (fun σ : Perm (Fin k × Fin 3) ↦ (σ (i,j)).2) h
private theorem exists_blockPerm {σ : Perm (Fin k × Fin 3)}
    (h : ∀ i j, (σ (i,j)).1 = i) : ∃ π, Equiv.prodCongrRight π = σ := by
  let q (i : Fin k) (j : Fin 3) := (σ (i,j)).2
  have hq (i) : Function.Injective (q i) := by
    intro j l he
    exact congrArg Prod.snd (σ.injective (Prod.ext ((h i j).trans (h i l).symm) he))
  let π i := Equiv.ofBijective (q i) (Finite.injective_iff_bijective.mp (hq i))
  exact ⟨π, Equiv.ext fun ⟨i,j⟩ ↦ Prod.ext (h i j).symm rfl⟩
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem edgeWedge_productFrame (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k → Fin 3 → P) :
    edgeWedge (fun i ↦ (η i).compContinuousLinearMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ P) i))
      (fun s ↦ Pi.single s.1 (v s.1 s.2)) = ∏ i, η i (v i) := by
  classical
  let V (s : Fin k × Fin 3) : Fin k → P := Pi.single s.1 (v s.1 s.2)
  let t (σ : Perm (Fin k × Fin 3)) := Perm.sign σ • ∏ i, η i (fun j ↦ V (σ (i,j)) i)
  have hzero (σ : Perm (Fin k × Fin 3)) (h : σ ∉ Finset.univ.image
      (Equiv.prodCongrRight : (Fin k → Perm (Fin 3)) → Perm (Fin k × Fin 3))) : t σ = 0 := by
    have hn : ¬ ∀ i j, (σ (i,j)).1 = i := by
      intro hall
      obtain ⟨π, rfl⟩ := exists_blockPerm hall
      exact h (Finset.mem_image_of_mem _ (Finset.mem_univ π))
    push Not at hn
    obtain ⟨i,j,hij⟩ := hn
    have hz : η i (fun l ↦ V (σ (i,l)) i) = 0 :=
      (η i).map_coord_zero j (Pi.single_eq_of_ne hij.symm _)
    exact (congrArg (Perm.sign σ • ·) (Finset.prod_eq_zero (Finset.mem_univ i) hz)).trans (smul_zero _)
  have hblock (π : Fin k → Perm (Fin 3)) : t (Equiv.prodCongrRight π) = ∏ i, η i (v i) := by
    have he (i : Fin k) : η i (fun j ↦ V (Equiv.prodCongrRight π (i,j)) i) =
        Perm.sign (π i) • η i (v i) := by
      simp only [Equiv.prodCongrRight_apply, V, Pi.single_eq_same]
      exact (η i).toAlternatingMap.map_perm (v i) (π i)
    have hcast : ((∏ i, Perm.sign (π i) : ℤˣ) : ℤ) = ∏ i, (Perm.sign (π i) : ℤ) :=
      map_prod (Units.coeHom ℤ) _ _
    simp only [t, Perm.sign_prodCongrRight, he, Units.smul_def, zsmul_eq_mul,
      Finset.prod_mul_distrib, hcast, Int.cast_prod]
    have hs : (∏ i, ((Perm.sign (π i) : ℤ) : ℝ)) * (∏ i, ((Perm.sign (π i) : ℤ) : ℝ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      have heq : (Perm.sign (π i) : ℤ) * (Perm.sign (π i) : ℤ) = 1 :=
        congrArg (fun u : ℤˣ ↦ (u : ℤ)) (Int.units_mul_self (Perm.sign (π i)))
      exact_mod_cast heq
    rw [← mul_assoc, hs, one_mul]
  have hsum : ∑ σ, t σ = ∑ π : Fin k → Perm (Fin 3), t (Equiv.prodCongrRight π) :=
    (Finset.sum_subset (Finset.subset_univ _) (fun σ _ h ↦ hzero σ h)).symm.trans
      (Finset.sum_image blockPerm_injective.injOn)
  rw [edgeWedge_apply]
  change (6 ^ k : ℝ)⁻¹ * (∑ σ, t σ) = _
  rw [hsum]
  simp_rw [hblock]
  simp [Fintype.card_perm, Nat.factorial, nsmul_eq_mul]
theorem linkingSpheres_integral (k : ℕ) :
    (∫ x : Fin k → (Metric.sphere (0 : (V 4)) 1), edgeWedge (fun i ↦ (normalizedAngular (x i).val).compContinuousLinearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ (V 4)) i))
      (fun s ↦ Pi.single s.1 (sphereFrame (x s.1).val s.2))
        ∂Measure.pi (fun _ ↦ (volume : Measure (V 4)).toSphere)) = 1 := by
  trans ∫ x : Fin k → (Metric.sphere (0 : (V 4)) 1), ∏ i, normalizedAngular (x i).val (sphereFrame (x i).val)
      ∂Measure.pi (fun _ ↦ (volume : Measure (V 4)).toSphere)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      edgeWedge_productFrame (fun i ↦ normalizedAngular (x i).val) (fun i ↦ sphereFrame (x i).val))
  rw [integral_fintype_prod_eq_prod (fun _ x ↦ normalizedAngular (x : (Metric.sphere (0 : (V 4)) 1)).val (sphereFrame x.val))]
  simp only [normalizedAngular_sphere_integral, Finset.prod_const_one]
end
end Submission.Lib.DiskGraphCalculus
end
section
namespace Submission.Lib.DiskGraphCalculus
open Submission.Lib.TetrahedronIntegral
open scoped ContDiff
noncomputable section
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
private theorem differentiableAt_pull {f : P → Q} {η : ThreeForm Q} {x : P}
    (hf : ContDiffAt ℝ ∞ f x) (hη : DifferentiableAt ℝ η (f x)) :
    DifferentiableAt ℝ (pull f η) x :=
  (hη.comp x (hf.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
theorem differentiableAt_interior {p : SmoothLoop} (w : Propagator p) {z : PairChart}
    (hb : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    DifferentiableAt ℝ (interior w.form) z := by
  let d (y : PairChart) := y.2.2 - y.2.1
  let F (y : PairChart) : PolarChart := (y.1, y.2.1, ‖d y‖, NormedSpace.normalize (d y))
  have hn : d z ≠ 0 := sub_ne_zero.mpr hd.symm
  have hder : ContDiffAt ℝ ∞ d z := (contDiff_snd.comp contDiff_snd).contDiffAt.sub
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun y ↦ ‖d y‖) z := (contDiffAt_norm ℝ hn).comp z hder
  have hu : ContDiffAt ℝ ∞ (fun y ↦ NormedSpace.normalize (d y)) z :=
    (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hder
  have hF : ContDiffAt ℝ ∞ F z := contDiffAt_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk (hnorm.prodMk hu))
  have hω := w.smooth (F z) hb (norm_nonneg (d z)) (NormedSpace.norm_normalize_eq_one_iff.mpr hn)
  exact differentiableAt_pull (η := w.form) hF (hω.differentiableAt (by simp))
theorem closed_propagator_product {p : SmoothLoop} (w : Propagator p) (f : Fin 6 → P → PairChart)
    {x : P} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (hb : ∀ i, (f i x).1 ∈ square) (hd : ∀ i, (f i x).2.1 ≠ (f i x).2.2) :
    extDeriv (fun y ↦ numberedEdgeWedge finProdFinEquiv
      (fun i ↦ pull (f i) (interior w.form) y)) x = 0 := by
  apply extDeriv_numberedEdgeWedge (n := 17) finProdFinEquiv
    (fun i ↦ pull (f i) (interior w.form))
  · exact fun i ↦ differentiableAt_pull (hf i) (differentiableAt_interior w (hb i) (hd i))
  · intro i
    change extDeriv (fun y ↦ (interior w.form (f i y)).compContinuousLinearMap (fderiv ℝ (f i) y)) x = 0
    rw [extDeriv_pullback (differentiableAt_interior w (hb i) (hd i)) (hf i) (by simp),
      w.closed _ (hb i) (hd i)]
    ext
    rfl
private theorem contDiff_edgeProjection (i : Fin 6) : ContDiff ℝ ∞ (edgeProjection i) := by
  delta edgeProjection parameter vertex
  fun_prop
private theorem endpoints_ne {z : Total} (hz : z ∈ configurations) (i : Fin 6) :
    (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := by
  apply hz.2.ne
  fin_cases i <;> decide
private def wedgeEvaluationFunction {k : ℕ} (η : Fin k → Q → P [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin k × Fin 3 → P) (y : Q) := Submission.Lib.DiskGraphForms.edgeWedge (η · y) v
private theorem differentiableAt_wedge_evaluation {k : ℕ} (η : Fin k → Q → P [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin k × Fin 3 → P) {z : Q} (hη : ∀ i, DifferentiableAt ℝ (η i) z) :
    DifferentiableAt ℝ (wedgeEvaluationFunction η v) z := by
  have hd := differentiableAt_pi.mpr hη
  have hW : DifferentiableAt ℝ (fun y ↦ Submission.Lib.DiskGraphForms.edgeWedge (η · y)) z :=
    ((contDiff_edgeWedge (r := ∞)).contDiffAt.differentiableAt (by simp)).comp z hd
  exact (ContinuousAlternatingMap.apply ℝ P ℝ v).differentiableAt.comp z hW
private theorem differentiableAt_edge {p : SmoothLoop} (w : Propagator p) {z : Total}
    (hz : z ∈ configurations) (i : Fin 6) :
    DifferentiableAt ℝ (pull (edgeProjection i) (interior w.form)) z :=
  differentiableAt_pull (contDiff_edgeProjection i).contDiffAt
    (differentiableAt_interior w hz.1 (endpoints_ne hz i))
private theorem density_fun (η : ThreeForm PolarChart) : density η =
    wedgeEvaluationFunction (P := Total) (Q := Total) (fun e : Fin 6 ↦ pull (edgeProjection e) (interior η))
      (fun i : Fin 6 × Fin 3 ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) := by
  funext y
  delta density wedgeEvaluationFunction
  let f : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ := fun e ↦ pull (edgeProjection e) (interior η) y
  let g (e : Fin 6) := pull (edgeProjection e) (interior η)
  have h : f = (g · y) := rfl
  exact congrArg (fun θ : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ ↦
    Submission.Lib.DiskGraphForms.edgeWedge θ
      (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i))) h
theorem differentiableAt_density {p : SmoothLoop} (w : Propagator p) {z : Total}
    (hz : z ∈ configurations) : DifferentiableAt ℝ (density w.form) z := by
  rw [density_fun]
  exact differentiableAt_wedge_evaluation _ _ (differentiableAt_edge w hz)
open Submission.Lib.DiskAngular Submission.Lib.DiskGraphForms
private theorem normalizedAngular_zero : normalizedAngular (0 : E) = 0 := by
  ext v
  change (2 * Real.pi ^ 2)⁻¹ • (fourVolume.curryLeft (NormedSpace.normalize (0 : E)))
    (fun j ↦ fderiv ℝ NormedSpace.normalize 0 (v j)) = 0
  simp
theorem density_exterior_zero {p : SmoothLoop} (w : Propagator p) :
    ∃ R > (1 : ℝ), ∀ z ∈ configurations,
      (∀ e, R < max ‖(edgeProjection e z).2.1‖ ‖(edgeProjection e z).2.2‖) →
      density w.form z = 0 := by
  obtain ⟨R, hR, hfar⟩ := w.exterior
  refine ⟨R, hR, ?_⟩
  intro z hz hmax
  let a : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
  let b : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
  let x (y : Total) (i : Fin 4) := vertex y i +
    (parameter y).1 • (p.motion ((parameter y).2, vertex y i) - vertex y i)
  have hx (i : Fin 4) : DifferentiableAt ℝ (fun y ↦ x y i) z := by
    suffices h : ContDiff ℝ ∞ (fun y ↦ x y i) from h.differentiable (by simp) z
    dsimp only [x]
    delta parameter vertex
    have hp := p.smooth_motion
    fun_prop
  have hagree (i : Fin 6) : pull (edgeProjection i) (interior w.form) z = internalEdgeForm a b x z i := by
    have hD : DifferentiableAt ℝ (exteriorDifference p) (edgeProjection i z) := by
      delta exteriorDifference
      dsimp only
      have hp := p.smooth_motion.differentiable (by simp)
      fun_prop
    have heq : exteriorDifference p ∘ edgeProjection i = fun y ↦ x y (b i) - x y (a i) := rfl
    change (interior w.form (edgeProjection i z)).compContinuousLinearMap _ = _
    rw [hfar _ hz.1 (endpoints_ne hz i) (hmax i)]
    delta internalEdgeForm
    rw [← heq, fderiv_comp z hD ((contDiff_edgeProjection i).differentiable (by simp) z)]
    rfl
  have hw : edgeWedge (internalEdgeForm a b x z) = 0 := by
    by_cases hsep : ∀ i, x z (a i) ≠ x z (b i)
    · exact totalCollision_internal a b hx hsep
    · push Not at hsep
      obtain ⟨i, hi⟩ := hsep
      change edgeWedgeMultilinear (internalEdgeForm a b x z) = 0
      apply edgeWedgeMultilinear.map_coord_zero i
      delta internalEdgeForm
      rw [hi, sub_self, normalizedAngular_zero]
      ext
      rfl
  delta density
  simp only [hagree, hw]
  rfl
end
end Submission.Lib.DiskGraphCalculus
end
section
namespace Submission.Lib.CubicalGraphStokes
open Set Filter MeasureTheory
open Submission.Lib.TetrahedronIntegral
open scoped ContDiff
noncomputable section
abbrev Coord (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def coordinateFrame (i : Fin n) : Coord n := Pi.single i 1
def faceIntegral (a b : Coord (n+1)) (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n+1)) (c : ℝ) : ℝ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    A (i.insertNth c y) (i.removeNth coordinateFrame)
theorem box_stokes_closed (a b : Coord (n+1)) (hab : a ≤ b)
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (hcont : ContinuousOn A (Icc a b))
    (hclosed : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)),
      DifferentiableAt ℝ A x ∧ extDeriv A x = 0) :
    ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      0 := by
  classical
  let O := Set.pi univ (fun i ↦ Ioo (a i) (b i))
  let coeff (i : Fin (n+1)) (x : Coord (n+1)) := A x (i.removeNth coordinateFrame)
  let sign (i : Fin (n+1)) := (-1 : ℝ) ^ i.val
  let flux (i : Fin (n+1)) (x : Coord (n+1)) := sign i * coeff i x
  let D (i : Fin (n+1)) (x : Coord (n+1)) : Coord (n+1) →L[ℝ] ℝ :=
    if x ∈ O then sign i • fderiv ℝ (coeff i) x else 0
  have hdiv (x : Coord (n+1)) : (∑ i, D i x (coordinateFrame i)) = 0 := by
    by_cases hx : x ∈ O
    · have h := extDeriv_apply (hclosed x hx).1 coordinateFrame
      rw [(hclosed x hx).2] at h
      simpa [D, hx, sign, coeff, zsmul_eq_mul] using h.symm
    · simp [D, hx]
  have hc (i) : ContinuousOn (flux i) (Icc a b) :=
    continuousOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.comp_continuousOn hcont)
  have hd (x : Coord (n+1)) (hx : x ∈ O) (i : Fin (n+1)) : HasFDerivAt (flux i) (D i x) x := by
    have hcoeff : DifferentiableAt ℝ (coeff i) x :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).differentiableAt.comp x (hclosed x hx).1
    simpa only [D, if_pos hx] using hcoeff.hasFDerivAt.const_mul (sign i)
  have hi : IntegrableOn (fun x ↦ ∑ i, D i x (coordinateFrame i)) (Icc a b) := by
    simp_rw [hdiv]
    exact integrableOn_zero
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab flux D ∅ countable_empty hc
    (fun x hx i ↦ hd x hx.1 i) hi
  change (∫ x in Icc a b, ∑ i, D i x (coordinateFrame i)) = _ at h
  simpa only [hdiv, integral_zero, flux, integral_const_mul, ← mul_sub, faceIntegral, coeff, sign]
    using h.symm
open Submission.Lib Submission.Lib.ClutchingCylinder Submission.Lib.DiskGraphCalculus
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}
private theorem smoothAt_pull {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {A : ThreeForm Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hA : ContDiffAt ℝ ∞ A (f x)) :
    ContDiffAt ℝ ∞ (pull f A) x := by
  have h := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin 3) (G := ℝ) (Set.univ : Set (X →L[ℝ] Y))
  exact (h.contDiff.contDiffAt.comp x (hf.fderiv_right (by simp))).clm_apply (hA.comp x hf)
theorem smoothAt_cylinderPair (w : Extension H u v) {z : ℝ × PairChart}
    (ht : z.1 ∈ Icc 0 1) (hb : z.2.1 ∈ square) (hsep : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (pairForm w.form) z := by
  let d (y : ℝ × PairChart) := y.2.2.2 - y.2.2.1
  let F (y : ℝ × PairChart) : ℝ × PolarChart :=
    (y.1, y.2.1, y.2.2.1, ‖d y‖, NormedSpace.normalize (d y))
  have hn : d z ≠ 0 := sub_ne_zero.mpr hsep.symm
  have hd : ContDiffAt ℝ ∞ d z := by unfold d; fun_prop
  have hr := (contDiffAt_norm (n := ∞) ℝ hn).comp z hd
  have hdirec : ContDiffAt ℝ ∞ (fun y ↦ NormedSpace.normalize (d y)) z :=
    (hr.inv (norm_ne_zero_iff.mpr hn)).smul hd
  have hF : ContDiffAt ℝ ∞ F z := by
    unfold F
    exact contDiffAt_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
      ((by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ × PairChart ↦ y.2.2.1) z).prodMk (hr.prodMk hdirec)))
  exact smoothAt_pull hF (w.smooth _ ht _ hb (norm_nonneg _) (NormedSpace.norm_normalize_eq_one_iff.mpr hn))
def cylinderGraphForm (A : ThreeForm (ℝ × PolarChart)) (f : Fin 6 → P → ℝ × PairChart)
    (x : P) : P [⋀^Fin 18]→L[ℝ] ℝ :=
  numberedEdgeWedge finProdFinEquiv (fun i ↦ pull (f i) (pairForm A) x)
private theorem differentiableAt_numberedWedge {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m)
    (A : Fin k → ThreeForm P) {x : P} (hA : ∀ i, DifferentiableAt ℝ (A i) x) :
    DifferentiableAt ℝ (fun y ↦ numberedEdgeWedge e (A · y)) x :=
  (reindexSlots (P := P) e).differentiableAt.comp x
    (((contDiff_edgeWedge (r := ∞)).differentiable (by simp) _).comp x (differentiableAt_pi.mpr hA))
theorem cylinderGraphForm_closed (w : Extension H u v) (f : Fin 6 → P → ℝ × PairChart)
    {x : P} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (hpair : ∀ i, (f i x).1 ∈ Icc 0 1 ∧ (f i x).2.1 ∈ square ∧
      (f i x).2.2.1 ≠ (f i x).2.2.2) :
    DifferentiableAt ℝ (cylinderGraphForm w.form f) x ∧ extDeriv (cylinderGraphForm w.form f) x = 0 := by
  let A (i : Fin 6) := pull (f i) (pairForm w.form)
  have hs (i : Fin 6) := smoothAt_cylinderPair w (hpair i).1 (hpair i).2.1 (hpair i).2.2
  have hA (i : Fin 6) : DifferentiableAt ℝ (A i) x :=
    (smoothAt_pull (hf i) (hs i)).differentiableAt (by simp)
  constructor
  · exact differentiableAt_numberedWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
      (fun i ↦ pull (f i) (pairForm w.form)) hA
  · apply extDeriv_numberedEdgeWedge (n := 17) finProdFinEquiv A hA
    intro i
    change extDeriv (fun y ↦ (pairForm w.form (f i y)).compContinuousLinearMap (fderiv ℝ (f i) y)) x = 0
    rw [extDeriv_pullback ((hs i).differentiableAt (by simp)) (hf i) (by simp),
      w.closed _ (hpair i).1 (hpair i).2.1 (hpair i).2.2]
    ext
    rfl
private theorem pull_chain {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {g : Y → Z} {x : X}
    (A : ThreeForm Z) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull (g ∘ f) A x = pull f (pull g A) x := by
  delta pull
  rw [fderiv_comp x hg hf]
  rfl
private theorem numberedWedge_eval {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m)
    (a : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin m → P) :
    numberedEdgeWedge e a v = DiskGraphForms.edgeWedge a (fun i ↦ v (e i)) := rfl
private theorem numberedWedge_congr_apply {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m)
    (a b : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin m → P) (w : Fin k × Fin 3 → P)
    (he : ∀ i, a i = b i) (hw : ∀ i, v (e i) = w i) :
    numberedEdgeWedge e a v = DiskGraphForms.edgeWedge b w := by
  rw [numberedWedge_eval, funext he, funext hw]
theorem cylinder_end_density {A : ThreeForm (ℝ × PolarChart)} {b : ℝ} {B : ThreeForm PolarChart}
    (ht : EndTrace A b B) {z : Total} (hz : z ∈ configurations) :
    cylinderGraphForm A (fun i y ↦ (b, edgeProjection i y)) z (EuclideanSpace.basisFun (Fin 18) ℝ) =
      density B z := by
  have he (i : Fin 6) : pull (fun y ↦ (b, edgeProjection i y)) (pairForm A) z =
      pull (edgeProjection i) (interior B) z := by
    have hi : DifferentiableAt ℝ (edgeProjection i) z := by
      suffices h : ContDiff ℝ ∞ (edgeProjection i) from h.differentiable (by simp) z
      delta edgeProjection vertex parameter
      fun_prop
    have hn : (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := by
      apply hz.2.ne
      fin_cases i <;> decide
    change pull (Prod.mk b ∘ edgeProjection i) (pairForm A) z = _
    rw [pull_chain _ hi (differentiableAt_const _ |>.prodMk differentiableAt_id)]
    exact congrArg (fun w => w.compContinuousLinearMap (fderiv ℝ (edgeProjection i) z))
      (ht _ hz.1 hn)
  delta cylinderGraphForm density
  apply numberedWedge_congr_apply
  · exact he
  · intro i
    rfl
private theorem numberedWedge_rank_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m) (h : Module.finrank ℝ Y < m)
    (a : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (β : Fin k → Y [⋀^Fin 3]→L[ℝ] ℝ)
    (L : P →L[ℝ] Y) (ha : ∀ i, a i = (β i).compContinuousLinearMap L) :
    numberedEdgeWedge e a = 0 := by
  have hcard : Module.finrank ℝ Y < Fintype.card (Fin k × Fin 3) := by
    simpa [Fintype.card_congr e] using h
  have hzero : DiskGraphForms.edgeWedge β = 0 := by
    ext w
    exact (DiskGraphForms.edgeWedge β).toAlternatingMap.map_linearDependent w
      (fun hlin ↦ hcard.not_ge hlin.fintype_card_le_finrank)
  rw [numberedEdgeWedge, funext ha, DiskGraphForms.edgeWedge_pullback, hzero]
  exact (reindexSlots e).map_zero
theorem cylinder_side_zero {A : ThreeForm (ℝ × PolarChart)} {side : ℝ → Base} {g : ℝ × ℝ × E → E}
    (ht : ClutchingCylinder.SideTrace A side g) (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (a b : Fin 6 → Fin 4) {r t : P → ℝ} {vtx : Fin 4 → P → E} {x : P}
    (hr : DifferentiableAt ℝ r x) (ht' : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (vtx j) x) (hparam : r x ∈ Icc 0 1 ∧ t x ∈ Icc 0 1)
    (hsep : ∀ i, vtx (a i) x ≠ vtx (b i) x) :
    cylinderGraphForm A (fun i y ↦ (r y, side (t y), vtx (a i) y, vtx (b i) y)) x = 0 := by
  let pts (y : P) (j : Fin 4) := g (r y, t y, vtx j y)
  let L (i : Fin 6) : (Fin 4 → E) →L[ℝ] E :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ E) (b i) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ E) (a i)
  let β (i : Fin 6) := (DiskAngular.normalizedAngular (L i (pts x))).compContinuousLinearMap (L i)
  have hpts : DifferentiableAt ℝ pts x := differentiableAt_pi.mpr fun j ↦
    (hg.differentiable (by simp) _).comp x (hr.prodMk (ht'.prodMk (hv j)))
  apply numberedWedge_rank_zero (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
    (Y := Fin 4 → E) (by norm_num [Module.finrank_pi_fintype, E, FixedDisk.V]) _ β (fderiv ℝ pts x)
  intro i
  let src (y : P) := (r y, t y, vtx (a i) y, vtx (b i) y)
  let ins (y : ℝ × ℝ × E × E) := (y.1, side y.2.1, y.2.2)
  let diff (y : ℝ × ℝ × E × E) := g (y.1, y.2.1, y.2.2.2) - g (y.1, y.2.1, y.2.2.1)
  have hsrc : DifferentiableAt ℝ src x := hr.prodMk (ht'.prodMk ((hv _).prodMk (hv _)))
  have hside := hs.differentiable (by simp)
  have hg' := hg.differentiable (by simp)
  have hins : DifferentiableAt ℝ ins (src x) := by unfold ins; fun_prop
  have hd : DifferentiableAt ℝ diff (src x) := by unfold diff; fun_prop
  have hface : pull ins (pairForm A) (src x) = pull diff DiskAngular.normalizedAngular (src x) :=
    ht _ hparam.1 hparam.2 (hsep i)
  change pull (ins ∘ src) (pairForm A) x = _
  rw [pull_chain _ hsrc hins]
  calc
    _ = pull src (pull diff DiskAngular.normalizedAngular) x :=
      congrArg (fun w => w.compContinuousLinearMap (fderiv ℝ src x)) hface
    _ = pull (diff ∘ src) DiskAngular.normalizedAngular x := (pull_chain _ hsrc hd).symm
    _ = _ := by
      rw [show diff ∘ src = L i ∘ pts from rfl]
      delta pull
      rw [fderiv_comp x (L i).differentiableAt hpts, (L i).fderiv]
      rfl
theorem cylinderBox_stokes (w : Extension H u v) (a b : Coord 19) (hab : a ≤ b)
    (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ) (f : Fin 6 → Coord 19 → ℝ × PairChart)
    (hA : ContinuousOn A (Icc a b))
    (htrace : EqOn A (cylinderGraphForm w.form f) (Set.pi univ (fun i ↦ Ioo (a i) (b i))))
    (hf : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)), ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (hpair : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)), ∀ i,
      (f i x).1 ∈ Icc 0 1 ∧ (f i x).2.1 ∈ square ∧ (f i x).2.2.1 ≠ (f i x).2.2.2) :
    ∑ i : Fin 19, (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      0 := by
  apply box_stokes_closed a b hab A hA
  intro x hx
  have ho : IsOpen (Set.pi univ (fun i ↦ Ioo (a i) (b i))) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have he := htrace.eventuallyEq_of_mem (ho.mem_nhds hx)
  have hh := cylinderGraphForm_closed w f (hf x hx) (hpair x hx)
  exact ⟨hh.1.congr_of_eventuallyEq he, he.extDeriv_eq.trans hh.2⟩
end
end Submission.Lib.CubicalGraphStokes
end
section
namespace Submission.Lib.GraphCutoffFlux
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
variable {n : ℕ}
open Submission.Lib.CubicalGraphStokes
theorem exists_face_bound {a b : Coord n} (i : Fin n) (ha : a i = 0)
    {f : Coord n → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hface : ∀ x ∈ Icc a b, x i = 0 → f x = 0) :
    ∃ C ≥ 0, ∀ x ∈ Icc a b, |f x| ≤ C * x i := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  refine ⟨C, C.2, ?_⟩
  intro x hx
  let y := Function.update x i 0
  have hxi : 0 ≤ x i := ha ▸ hx.1 i
  have hy : y ∈ Icc a b := by
    constructor <;> intro j <;> by_cases h : j = i
    · simpa [y, h] using ha.le
    · simpa [y, h] using hx.1 j
    · simpa [y, h] using hxi.trans (hx.2 i)
    · simpa [y, h] using hx.2 j
  have hdist : dist x y ≤ x i := by
    apply (dist_pi_le_iff hxi).2
    intro j
    by_cases h : j = i
    · simp [y, h, abs_of_nonneg hxi]
    · simpa [y, h] using hxi
  have h := hC.dist_le_mul x hx y hy
  rw [hface y hy (by simp [y]), dist_zero_right, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hdist C.2)
def sectorLog (S : Finset (Fin n)) (g : Coord n → ℝ) (x : Coord n) : ℝ :=
  g x + ∑ j ∈ S, Real.log (x j)
theorem sectorLog_derivative (S : Finset (Fin n)) {g : Coord n → ℝ} {x : Coord n}
    (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) (i : Fin n) :
    fderiv ℝ (sectorLog S g) x (coordinateFrame i) = fderiv ℝ g x (coordinateFrame i) +
      if i ∈ S then (x i)⁻¹ else 0 := by
  let proj (j : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hd (j) (hj : j ∈ S) : HasFDerivAt (fun y : Coord n ↦ Real.log (y j))
      ((x j)⁻¹ • proj j) x := (proj j).hasFDerivAt.log (hx _ hj)
  have hD := hg.hasFDerivAt.add (HasFDerivAt.fun_sum hd)
  rw [show fderiv ℝ (sectorLog S g) x = _ from hD.fderiv, add_apply, sum_apply]
  congr 1
  simp [proj, coordinateFrame, Pi.single_apply, eq_comm]
private theorem sectorLog_diff {S : Finset (Fin n)} {g : Coord n → ℝ} {x : Coord n}
    (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) :
    DifferentiableAt ℝ (sectorLog S g) x :=
  hg.fun_add (DifferentiableAt.fun_sum fun j hj ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiableAt.log (hx j hj)))
def normalFlux (f : Coord n → ℝ) (β : Fin n → Coord n → ℝ) (x : Coord n) : ℝ :=
  ∑ i, fderiv ℝ f x (coordinateFrame i) * β i x
def openBox (a b : Coord n) := Set.pi univ (fun i ↦ Ioo (a i) (b i))
private theorem openBox_subset (a b : Coord n) : openBox a b ⊆ Icc a b :=
  fun _ hx ↦ ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
theorem bounded_sectorLog_flux (S : Finset (Fin n)) {a b : Coord n}
    (ha : ∀ i ∈ S, a i = 0) {g : Coord n → ℝ} (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 g x)
    {β : Fin n → Coord n → ℝ} (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (Icc a b))
    (hface : ∀ i ∈ S, ∀ x ∈ Icc a b, x i = 0 → β i x = 0) :
    ∃ C ≥ 0, ∀ x ∈ openBox a b, |normalFlux (sectorLog S g) β x| ≤ C := by
  have hg' : ContinuousOn (fderiv ℝ g) (Icc a b) :=
    fun x hx ↦ ((hg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have each (i : Fin n) : ∃ C ≥ 0, ∀ x ∈ openBox a b,
      |fderiv ℝ (sectorLog S g) x (coordinateFrame i) * β i x| ≤ C := by
    have hc : ContinuousOn (fun x ↦ fderiv ℝ g x (coordinateFrame i) * β i x) (Icc a b) :=
      (hg'.clm_apply continuousOn_const).mul (hβ i).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    by_cases hi : i ∈ S
    · obtain ⟨K, hK, hbound⟩ := exists_face_bound i (ha i hi) (hβ i) (hface i hi)
      refine ⟨max 0 M + K, by positivity, ?_⟩
      intro x hx
      have hx' := openBox_subset a b hx
      have hp (j) (hj : j ∈ S) : 0 < x j := ha j hj ▸ (hx j trivial).1
      rw [sectorLog_derivative S ((hg _ hx').differentiableAt one_ne_zero) (fun j hj ↦ (hp j hj).ne') i,
        if_pos hi, add_mul]
      apply (abs_add_le ..).trans
      apply add_le_add ((hM x hx').trans (le_max_right _ _))
      rw [abs_mul, abs_inv, abs_of_pos (hp i hi), inv_mul_eq_div, div_le_iff₀ (hp i hi)]
      exact hbound x hx'
    · refine ⟨max 0 M, le_max_left .., ?_⟩
      intro x hx
      have hx' := openBox_subset a b hx
      have hp (j) (hj : j ∈ S) : 0 < x j := ha j hj ▸ (hx j trivial).1
      rw [sectorLog_derivative S ((hg _ hx').differentiableAt one_ne_zero) (fun j hj ↦ (hp j hj).ne') i,
        if_neg hi, add_zero]
      exact (hM x hx').trans (le_max_right _ _)
  choose C hC hbound using each
  exact ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hC i), fun x hx ↦
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ hbound i x hx)⟩
def logCut (m : ℕ) (S : Finset (Fin n)) (g : Coord n → ℝ) (x : Coord n) : ℝ :=
  Real.smoothTransition (m + sectorLog S g x)
private theorem flux_logCut (m : ℕ) (S : Finset (Fin n)) {g : Coord n → ℝ} (β : Fin n → Coord n → ℝ)
    {x : Coord n} (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) :
    normalFlux (logCut m S g) β x =
      deriv Real.smoothTransition (m + sectorLog S g x) * normalFlux (sectorLog S g) β x := by
  have h := (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt.comp_hasFDerivAt x
    ((sectorLog_diff hg hx).hasFDerivAt.const_add (m : ℝ))
  change HasFDerivAt (logCut m S g) _ x at h
  simp only [normalFlux, h.fderiv, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
private theorem smoothTransition_deriv_one {a : ℝ} (h : 1 < a) : deriv Real.smoothTransition a = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 a] (fun _ ↦ (1 : ℝ)) :=
    (lt_mem_nhds h).mono fun _ hy ↦ Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]
private theorem smoothTransition_deriv_bounded :
    ∃ C ≥ 0, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  obtain ⟨K, hK⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff.continuous_deriv (n := ∞) (by simp)).continuousOn
  refine ⟨max 0 K, le_max_left .., fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) :=
      (gt_mem_nhds h).mono fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
    simp [he.deriv_eq]
  rcases le_or_gt t 1 with h' | h'
  · exact (hK _ ⟨h,h'⟩).trans (le_max_right _ _)
  · simp [smoothTransition_deriv_one h']
theorem integrable_logCut_flux_and_limit (S : Finset (Fin n)) {a b : Coord n}
    (ha : ∀ i ∈ S, a i = 0) {g : Coord n → ℝ} (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 g x)
    {β : Fin n → Coord n → ℝ} (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (Icc a b))
    (hface : ∀ i ∈ S, ∀ x ∈ Icc a b, x i = 0 → β i x = 0) :
    (∀ m, IntegrableOn (fun x ↦ |normalFlux (logCut m S g) β x|) (openBox a b)) ∧
      Tendsto (fun m : ℕ ↦ ∫ x in openBox a b, |normalFlux (logCut m S g) β x|) atTop (𝓝 0) := by
  have hO : IsOpen (openBox a b) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hp {x : Coord n} (hx : x ∈ openBox a b) (i : Fin n) (hi : i ∈ S) : 0 < x i :=
    ha i hi ▸ (hx i trivial).1
  have hcf (m : ℕ) (x : Coord n) (hx : x ∈ openBox a b) : ContDiffAt ℝ 1 (logCut m S g) x := by
    have he : ContDiffAt ℝ 1 (sectorLog S g) x :=
      (hg x (openBox_subset a b hx)).add (ContDiffAt.sum fun i hi ↦
        (Real.contDiffAt_log.mpr (hp hx i hi).ne').comp x ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt))
    exact Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.add he)
  have hm (m : ℕ) : ContinuousOn (fun x ↦ |normalFlux (logCut m S g) β x|) (openBox a b) := by
    apply ContinuousOn.abs
    apply continuousOn_finsetSum
    intro i _
    have hder : ContinuousOn (fderiv ℝ (logCut m S g)) (openBox a b) :=
      fun x hx ↦ ((hcf m x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact (hder.clm_apply continuousOn_const).mul
        ((hβ i).continuousOn.mono (openBox_subset a b))
  obtain ⟨M, hM, hbnd⟩ := bounded_sectorLog_flux S ha hg hβ hface
  obtain ⟨K, hK, hd⟩ := smoothTransition_deriv_bounded
  have hbnd' (m : ℕ) : ∀ᵐ x ∂volume.restrict (openBox a b), ‖|normalFlux (logCut m S g) β x|‖ ≤ K * M := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_abs, flux_logCut _ _ _ ((hg _ (openBox_subset a b hx)).differentiableAt one_ne_zero)
      (fun i hi ↦ (hp hx i hi).ne'), abs_mul]
    exact mul_le_mul (hd _) (hbnd _ hx) (abs_nonneg _) hK
  have hlim : ∀ᵐ x ∂volume.restrict (openBox a b), Tendsto (fun m : ℕ ↦ |normalFlux (logCut m S g) β x|) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    have he : ∀ᶠ m : ℕ in atTop, 1 - sectorLog S g x < (m : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with m hm
    rw [flux_logCut _ _ _ ((hg _ (openBox_subset a b hx)).differentiableAt one_ne_zero)
      (fun i hi ↦ (hp hx i hi).ne'), smoothTransition_deriv_one (by linarith), zero_mul, abs_zero]
  have hfin := (measure_mono (μ := (volume : Measure (Coord n))) (openBox_subset a b)).trans_lt
    isCompact_Icc.measure_lt_top
  refine ⟨fun m ↦ Integrable.mono' (integrableOn_const hfin.ne) ((hm m).aestronglyMeasurable hO.measurableSet) (hbnd' m), ?_⟩
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ K * M)
    (fun m ↦ (hm m).aestronglyMeasurable hO.measurableSet) (integrableOn_const hfin.ne) hbnd' hlim
theorem normalFlux_finsetProd {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → Coord n → ℝ)
    (β : Fin n → Coord n → ℝ) {x : Coord n} (hf : ∀ j ∈ T, DifferentiableAt ℝ (f j) x) :
    normalFlux (fun y ↦ ∏ j ∈ T, f j y) β x =
      ∑ j ∈ T, (∏ l ∈ T.erase j, f l x) * normalFlux (f j) β x := by
  simp only [normalFlux, fderiv_finsetProd hf, sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul,
    mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
private theorem differentiableAt_logCut {m : ℕ} {S : Finset (Fin n)} {g : Coord n → ℝ} {x : Coord n}
    (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) :
    DifferentiableAt ℝ (logCut m S g) x :=
  (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).comp x
    ((sectorLog_diff hg hx).const_add _)
theorem integral_abs_product_flux_tendsto_zero {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (S : ι → Finset (Fin n)) {a b : Coord n}
    (ha : ∀ j ∈ T, ∀ i ∈ S j, a i = 0) (g : ι → Coord n → ℝ)
    (hg : ∀ j ∈ T, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (g j) x)
    {β : Fin n → Coord n → ℝ} (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (Icc a b))
    (hface : ∀ j ∈ T, ∀ i ∈ S j, ∀ x ∈ Icc a b, x i = 0 → β i x = 0) :
    Tendsto (fun m : ℕ ↦ ∫ x in openBox a b,
      |normalFlux (fun y ↦ ∏ j ∈ T, logCut m (S j) (g j) y) β x|) atTop (𝓝 0) := by
  let μ := (volume : Measure (Coord n)).restrict (openBox a b)
  let F (m : ℕ) (j : ι) (x : Coord n) := |normalFlux (logCut m (S j) (g j)) β x|
  have hh (j : ι) (hj : j ∈ T) := integrable_logCut_flux_and_limit (S j) (ha j hj) (hg j hj) hβ (hface j hj)
  have hF (m j) (hj : j ∈ T) : Integrable (F m j) μ := (hh j hj).1 m
  have hlim : Tendsto (fun m ↦ ∑ j ∈ T, ∫ x, F m j x ∂μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum T fun j hj ↦ (hh j hj).2)
  apply squeeze_zero (fun _ ↦ integral_nonneg (fun _ ↦ abs_nonneg _)) _ hlim
  intro m
  rw [← integral_finsetSum T (hF m)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (integrable_finsetSum T (hF m))
  have hO : IsOpen (openBox a b) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  filter_upwards [ae_restrict_mem (μ := volume) hO.measurableSet] with x hx
  have hd (j : ι) (hj : j ∈ T) : DifferentiableAt ℝ (logCut m (S j) (g j)) x := by
    apply differentiableAt_logCut ((hg _ hj x (openBox_subset a b hx)).differentiableAt one_ne_zero)
    intro i hi
    exact (show 0 < x i from ha j hj i hi ▸ (hx i trivial).1).ne'
  rw [normalFlux_finsetProd _ _ _ hd]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [Finset.abs_prod]
  apply Finset.prod_le_one <;> intro l _
  · exact abs_nonneg _
  · rw [logCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
def normalCoefficients (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n+1)) (x : Coord (n+1)) : ℝ :=
  (-1 : ℝ) ^ i.val * A x (i.removeNth coordinateFrame)
theorem extDeriv_cutoff_apply {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    {f : Coord (n+1) → ℝ} {x : Coord (n+1)} (hf : DifferentiableAt ℝ f x)
    (hA : DifferentiableAt ℝ A x) :
    extDeriv (fun y ↦ f y • A y) x coordinateFrame =
      normalFlux f (normalCoefficients A) x + f x * extDeriv A x coordinateFrame := by
  have h : DifferentiableAt ℝ (fun y ↦ f y • A y) x := hf.smul hA
  rw [extDeriv_apply h, extDeriv_apply hA, normalFlux, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let v := i.removeNth coordinateFrame
  have hi : DifferentiableAt ℝ (fun y ↦ A y v) x :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ v).differentiableAt.comp x hA
  change ((-1 : ℤ) ^ i.val) • fderiv ℝ (fun y ↦ f y * A y v) x (coordinateFrame i) = _
  rw [fderiv_fun_mul hf hi]
  simp only [normalCoefficients, add_apply, smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, v]
  ring
theorem integral_cutoffs_tendsto {X ι : Type*} [MeasurableSpace X] [DecidableEq ι] {μ : Measure X}
    (T : Finset ι) (L : ι → X → ℝ) (hL : ∀ j ∈ T, AEStronglyMeasurable (L j) μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun m : ℕ ↦ ∫ x, (∏ j ∈ T, Real.smoothTransition ((m : ℝ) + L j x)) * f x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖) ?_ hf.norm ?_ ?_
  · intro m
    refine (Finset.aestronglyMeasurable_fun_prod (f := fun j x ↦ Real.smoothTransition ((m : ℝ) + L j x)) T fun j hj ↦ ?_).mul hf.aestronglyMeasurable
    exact Real.smoothTransition.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.add (hL j hj))
  · intro m
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one <;> intro j _
    · exact abs_nonneg _
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    have hh (j : ι) : ∀ᶠ m : ℕ in atTop, Real.smoothTransition ((m : ℝ) + L j x) = 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 - L j x)] with m hm
      exact Real.smoothTransition.one_of_one_le (by linarith)
    filter_upwards [T.eventually_all.mpr (fun j _ ↦ hh j)] with m hm
    rw [Finset.prod_congr rfl hm]
    simp
theorem box_stokes (a b : Coord (n+1)) (hab : a ≤ b)
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (hA : ContinuousOn A (Icc a b)) (hd : ∀ x ∈ openBox a b, DifferentiableAt ℝ A x)
    (hi : IntegrableOn (fun x ↦ extDeriv A x coordinateFrame) (openBox a b)) :
    ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      ∫ x in openBox a b, extDeriv A x coordinateFrame := by
  classical
  let coeff (i : Fin (n+1)) (x : Coord (n+1)) := A x (i.removeNth coordinateFrame)
  let D (i : Fin (n+1)) (x : Coord (n+1)) := ((-1 : ℝ) ^ i.val) • fderiv ℝ (coeff i) x
  have hc (i) : ContinuousOn (normalCoefficients A i) (Icc a b) :=
    continuousOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.comp_continuousOn hA)
  have hf {x} (hx : x ∈ openBox a b) (i : Fin (n+1)) : HasFDerivAt (normalCoefficients A i) (D i x) x := by
    have hh : DifferentiableAt ℝ (coeff i) x :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).differentiableAt.comp x (hd x hx)
    exact hh.hasFDerivAt.const_mul _
  have ho : IsOpen (openBox a b) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hdiv : (fun x ↦ ∑ i, D i x (coordinateFrame i)) =ᵐ[volume.restrict (openBox a b)]
      (fun x ↦ extDeriv A x coordinateFrame) := by
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    simpa [D, coeff, zsmul_eq_mul] using (extDeriv_apply (hd x hx) coordinateFrame).symm
  have hbox : openBox a b =ᵐ[volume] Icc a b := Measure.univ_pi_Ioo_ae_eq_Icc
  have hi' := (hi.congr_fun_ae hdiv.symm).congr_set_ae hbox.symm
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab (normalCoefficients A) D ∅
    countable_empty hc (fun x hx i ↦ hf hx.1 i) hi'
  change (∫ x in Icc a b, ∑ i, D i x (coordinateFrame i)) = _ at h
  rw [← setIntegral_congr_set hbox, integral_congr_ae hdiv] at h
  simpa only [normalCoefficients, integral_const_mul, ← mul_sub, faceIntegral] using h.symm
end
end Submission.Lib.GraphCutoffFlux
end
section
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
open Submission.Lib
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib.TetrahedronIntegral
noncomputable section
def radialCut (m : ℕ) (r : ℝ) : ℝ :=
  if 0 < r then Real.smoothTransition ((m : ℝ) + Real.log r) else 0
theorem radialCut_zero {m : ℕ} {r : ℝ} (h : r ≤ Real.exp (-(m : ℝ))) : radialCut m r = 0 := by
  by_cases hr : 0 < r
  · rw [radialCut, if_pos hr]
    have hl := (Real.log_le_iff_le_exp hr).2 h
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · simp [radialCut, hr]
theorem radialCut_nonneg (m : ℕ) (r : ℝ) : 0 ≤ radialCut m r := by
  unfold radialCut
  split_ifs <;> simp [Real.smoothTransition.nonneg]
theorem radialCut_le_one (m : ℕ) (r : ℝ) : radialCut m r ≤ 1 := by
  unfold radialCut
  split_ifs <;> simp [Real.smoothTransition.le_one]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem smoothAt_radialCut_comp (m : ℕ) {d : P → ℝ} {x : P}
    (hc : ContinuousAt d x) (hd : 0 < d x → ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun y ↦ radialCut m (d y)) x := by
  by_cases h : 0 < d x
  · have he : (fun y ↦ radialCut m (d y)) =ᶠ[𝓝 x]
        (fun y ↦ Real.smoothTransition ((m : ℝ) + Real.log (d y))) :=
      (hc.eventually (lt_mem_nhds h)).mono (fun y hy ↦ if_pos hy)
    exact (Real.smoothTransition.contDiffAt.comp x
      (contDiffAt_const.add ((Real.contDiffAt_log.mpr h.ne').comp x (hd h)))).congr_of_eventuallyEq he
  · have he : (fun y ↦ radialCut m (d y)) =ᶠ[𝓝 x] (fun _ ↦ 0) :=
      (hc.eventually (gt_mem_nhds ((le_of_not_gt h).trans_lt (Real.exp_pos _)))).mono
        (fun y hy ↦ radialCut_zero hy.le)
    exact contDiffAt_const.congr_of_eventuallyEq he
def leftVertex : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def rightVertex : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
private theorem endpoints_ne : ∀ i : Fin 6, leftVertex i ≠ rightVertex i := by decide
private theorem all_pairs : ∀ a b : Fin 4, a ≠ b → ∃ i : Fin 6,
    (leftVertex i = a ∧ rightVertex i = b) ∨ (leftVertex i = b ∧ rightVertex i = a) := by decide
def inverseRadius (x : E) : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹
theorem inverseRadius_pos (x : E) : 0 < inverseRadius x := by
  unfold inverseRadius
  positivity
theorem smooth_inverseRadius : ContDiff ℝ ∞ inverseRadius := by
  unfold inverseRadius
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun _ ↦ by positivity)).inv (fun _ ↦ by positivity)
abbrev Scale := Fin 6 ⊕ Fin 4
abbrev Scale.edge (i : Fin 6) : Scale := Sum.inl i
abbrev Scale.vertex (j : Fin 4) : Scale := Sum.inr j
def scale (v : Fin 4 → E) : Scale → ℝ
  | .inl i => ‖v (rightVertex i) - v (leftVertex i)‖
  | .inr j => inverseRadius (v j)
theorem scale_pos {v : Fin 4 → E} (hv : Function.Injective v) (j : Scale) : 0 < scale v j := by
  cases j with
  | inl i => exact norm_pos_iff.mpr (sub_ne_zero.mpr ((hv.ne (endpoints_ne i)).symm))
  | inr j => exact inverseRadius_pos (v j)
def weight (m : ℕ) (v : Fin 4 → E) : ℝ := ∏ j, radialCut m (scale v j)
theorem weight_nonneg (m : ℕ) (v : Fin 4 → E) : 0 ≤ weight m v :=
  Finset.prod_nonneg fun _ _ ↦ radialCut_nonneg _ _
theorem weight_le_one (m : ℕ) (v : Fin 4 → E) : weight m v ≤ 1 :=
  Finset.prod_le_one (fun _ _ ↦ radialCut_nonneg _ _) (fun _ _ ↦ radialCut_le_one _ _)
theorem smoothAt_weight (m : ℕ) {v : P → Fin 4 → E} {x : P} (hv : ∀ j, ContDiffAt ℝ ∞ (v · j) x) :
    ContDiffAt ℝ ∞ (fun y ↦ weight m (v y)) x := by
  unfold weight
  apply contDiffAt_prod
  intro j _
  cases j with
  | inl i =>
    let d (y : P) := v y (rightVertex i) - v y (leftVertex i)
    have hd : ContDiffAt ℝ ∞ d x := (hv _).sub (hv _)
    apply smoothAt_radialCut_comp m hd.continuousAt.norm
    intro hp
    exact (contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hp)).comp x hd
  | inr j =>
    have hd := smooth_inverseRadius.contDiffAt.comp x (hv j)
    exact smoothAt_radialCut_comp m hd.continuousAt (fun _ ↦ hd)
omit [NormedSpace ℝ P] in
theorem weight_zero_near_collision (m : ℕ) {v : P → Fin 4 → E} {x : P}
    (hv : ∀ j, ContinuousAt (v · j) x) (hcoll : ¬Function.Injective (v x)) :
    (fun y ↦ weight m (v y)) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  classical
  obtain ⟨j, k, he, hne⟩ : ∃ j k, v x j = v x k ∧ j ≠ k := by
    simpa [Function.Injective] using hcoll
  obtain ⟨i, hi⟩ := all_pairs j k hne
  have hz : scale (v x) (Scale.edge i) = 0 := by
    rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [scale, h₁, h₂, he]
  have hc : ContinuousAt (fun y ↦ scale (v y) (Scale.edge i)) x := ((hv _).sub (hv _)).norm
  have hh : scale (v x) (Scale.edge i) < Real.exp (-(m : ℝ)) := hz ▸ Real.exp_pos _
  filter_upwards [hc.eventually (gt_mem_nhds hh)] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ (Scale.edge i : Scale)) (radialCut_zero hy.le)
theorem weight_zero_at_infinity (m : ℕ) {v : Fin 4 → E} {j : Fin 4}
    (h : Real.exp (m : ℝ) ≤ ‖v j‖) : weight m v = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (Scale.vertex j : Scale))
  apply radialCut_zero
  rw [Real.exp_neg]
  change (Real.sqrt (1 + ‖v j‖ ^ 2))⁻¹ ≤ _
  apply inv_anti₀ (Real.exp_pos _)
  apply h.trans
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
theorem eventually_weight_one {v : Fin 4 → E} (hv : Function.Injective v) :
    ∀ᶠ m : ℕ in atTop, weight m v = 1 := by
  have hh (j : Scale) : ∀ᶠ m : ℕ in atTop, radialCut m (scale v j) = 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 - Real.log (scale v j))] with m hm
    rw [radialCut, if_pos (scale_pos hv j)]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [Finset.univ.eventually_all.mpr (fun j _ ↦ hh j)] with m hm
  unfold weight
  rw [Finset.prod_congr rfl hm]
  simp
open Submission.Lib.ClutchingCylinder Submission.Lib.CubicalGraphStokes
def graphEdge (param : P → ℝ × Base) (v : P → Fin 4 → E) (i : Fin 6) (x : P) : ℝ × PairChart :=
  ((param x).1, (param x).2, v x (leftVertex i), v x (rightVertex i))
open Submission.Lib.DiskGraphCalculus
private def weightedProduct {k d : ℕ} (e : Fin k × Fin 3 ≃ Fin d) (c : P → ℝ) (A : ThreeForm (ℝ × PolarChart))
    (f : Fin k → P → ℝ × PairChart) (x : P) : P [⋀^Fin d]→L[ℝ] ℝ :=
  c x • numberedEdgeWedge e (fun i ↦ pull (f i) (pairForm A) x)
def weightedGraph (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (param : P → ℝ × Base)
    (v : P → Fin 4 → E) (x : P) : P [⋀^Fin 18]→L[ℝ] ℝ :=
  weightedProduct (d := 18) finProdFinEquiv (fun y ↦ weight m (v y)) A (graphEdge param v) x
theorem weightedGraph_eq (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (param : P → ℝ × Base)
    (v : P → Fin 4 → E) (x : P) : weightedGraph m A param v x =
      weight m (v x) • cylinderGraphForm A (graphEdge param v) x := rfl
variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {w : Propagator q}
private theorem smoothAt_numberedWedge {d k : ℕ} (e : Fin k × Fin 3 ≃ Fin d)
    (A : Fin k → ThreeForm P) {x : P} (hA : ∀ i, ContDiffAt ℝ ∞ (A i) x) :
    ContDiffAt ℝ ∞ (fun y ↦ numberedEdgeWedge e (A · y)) x :=
  (reindexSlots (P := P) e).contDiff.contDiffAt.comp x
    (contDiff_edgeWedge.contDiffAt.comp x (contDiffAt_pi.mpr hA))
private theorem smoothAt_edgePull {f : P → ℝ × PairChart} {x : P} {A : ThreeForm (ℝ × PolarChart)}
    (hf : ContDiffAt ℝ ∞ f x) (hA : ContDiffAt ℝ ∞ (pairForm A) (f x)) :
    ContDiffAt ℝ ∞ (pull f (pairForm A)) x := by
  have hh := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin 3) (G := ℝ) (Set.univ : Set (P →L[ℝ] ℝ × PairChart))
  exact (hh.contDiff.contDiffAt.comp x (hf.fderiv_right (by simp))).clm_apply (hA.comp x hf)
theorem smoothAt_weightedGraph_of_pair (m : ℕ) {A : ThreeForm (ℝ × PolarChart)}
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : P} (hp : ContDiffAt ℝ ∞ param x)
    (hv : ∀ j, ContDiffAt ℝ ∞ (v · j) x)
    (hA : Function.Injective (v x) → ∀ i, ContDiffAt ℝ ∞ (pairForm A) (graphEdge param v i x)) :
    ContDiffAt ℝ ∞ (weightedGraph m A param v) x := by
  by_cases h : Function.Injective (v x)
  · have hF (i : Fin 6) : ContDiffAt ℝ ∞ (graphEdge param v i) x :=
      hp.fst.prodMk (hp.snd.prodMk ((hv _).prodMk (hv _)))
    have hG : ContDiffAt ℝ ∞ (cylinderGraphForm A (graphEdge param v)) x :=
      smoothAt_numberedWedge finProdFinEquiv (fun i ↦ pull (graphEdge param v i) (pairForm A))
        (fun i ↦ smoothAt_edgePull (hF i) (hA h i))
    change ContDiffAt ℝ ∞ ((fun y ↦ weight m (v y)) • cylinderGraphForm A (graphEdge param v)) x
    exact (smoothAt_weight m hv).smul hG
  · have he : weightedGraph m A param v =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [weight_zero_near_collision m (fun j ↦ (hv j).continuousAt) h] with y hy
      rw [weightedGraph_eq, hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
theorem smoothAt_weightedGraph (m : ℕ) (η : Extension H u w)
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : P} (hp : ContDiffAt ℝ ∞ param x)
    (hv : ∀ j, ContDiffAt ℝ ∞ (v · j) x) (hx : (param x).1 ∈ Icc 0 1 ∧ (param x).2 ∈ square) :
    ContDiffAt ℝ ∞ (weightedGraph m η.form param v) x :=
  smoothAt_weightedGraph_of_pair m hp hv fun h i ↦
    smoothAt_cylinderPair η hx.1 hx.2 (h.ne (endpoints_ne i))
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
private theorem weightedProduct_comp {k d : ℕ} (e : Fin k × Fin 3 ≃ Fin d)
    (c : P → ℝ) (c' : Q → ℝ) (A : ThreeForm (ℝ × PolarChart)) (f : Fin k → P → ℝ × PairChart)
    (g : Fin k → Q → ℝ × PairChart) (L : Q →L[ℝ] P) (x : P) (y : Q) (hc : c x = c' y)
    (he : ∀ i, pull (g i) (pairForm A) y = (pull (f i) (pairForm A) x).compContinuousLinearMap L) :
    (weightedProduct e c A f x).compContinuousLinearMap L = weightedProduct e c' A g y := by
  simp only [weightedProduct, hc, funext he, numberedEdgeWedge, Submission.Lib.DiskGraphForms.edgeWedge_pullback]
  ext
  rfl
theorem weightedGraph_comp (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (Φ : Q → P)
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : Q} (hΦ : DifferentiableAt ℝ Φ x)
    (hp : DifferentiableAt ℝ param (Φ x)) (hv : ∀ j, DifferentiableAt ℝ (v · j) (Φ x)) :
    (weightedGraph m A param v (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) =
      weightedGraph m A (param ∘ Φ) (v ∘ Φ) x := by
  let f := graphEdge param v
  let g := graphEdge (param ∘ Φ) (v ∘ Φ)
  have he (i : Fin 6) : pull (g i) (pairForm A) x =
      (pull (f i) (pairForm A) (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) := by
    have hd : DifferentiableAt ℝ (f i) (Φ x) := hp.fst.prodMk (hp.snd.prodMk ((hv _).prodMk (hv _)))
    rw [show g i = f i ∘ Φ from rfl]
    unfold pull
    rw [fderiv_comp x hd hΦ]
    rfl
  unfold weightedGraph
  apply weightedProduct_comp
  · rfl
  · exact he
theorem weightedGraph_end {A : ThreeForm (ℝ × PolarChart)} {b : ℝ} {B : ThreeForm PolarChart}
    (ht : EndTrace A b B) (m : ℕ) {z : Total} (hz : z ∈ configurations) :
    weightedGraph m A (fun y ↦ (b, parameter y)) vertex z (EuclideanSpace.basisFun (Fin 18) ℝ) =
      weight m (vertex z) * density B z := by
  have he : graphEdge (fun y ↦ (b, parameter y)) vertex = (fun i y ↦ (b, edgeProjection i y)) := rfl
  rw [weightedGraph_eq, he]
  exact congrArg (fun c : ℝ ↦ weight m (vertex z) * c) (cylinder_end_density ht hz)
private theorem weighted_zero_of_graph_zero (m : ℕ) {A : ThreeForm (ℝ × PolarChart)}
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : P} {f : Fin 6 → P → ℝ × PairChart}
    (he : graphEdge param v = f) (hg : cylinderGraphForm A f x = 0) : weightedGraph m A param v x = 0 := by
  rw [weightedGraph_eq, he, hg, smul_zero]
private theorem weighted_zero_of_weight_zero {m : ℕ} (A : ThreeForm (ℝ × PolarChart))
    (param : P → ℝ × Base) {v : P → Fin 4 → E} {x : P}
    (h : weight m (v x) = 0) : weightedGraph m A param v x = 0 := by
  rw [weightedGraph_eq, h, zero_smul]
theorem weightedGraph_side {A : ThreeForm (ℝ × PolarChart)} {side : ℝ → Base} {g : ℝ × ℝ × E → E}
    (ht : Submission.Lib.ClutchingCylinder.SideTrace A side g) (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (m : ℕ) {r t : P → ℝ} {v : P → Fin 4 → E} {x : P} (hr : DifferentiableAt ℝ r x)
    (ht' : DifferentiableAt ℝ t x) (hv : ∀ j, DifferentiableAt ℝ (v · j) x)
    (hx : r x ∈ Icc 0 1 ∧ t x ∈ Icc 0 1) :
    weightedGraph m A (fun y ↦ (r y, side (t y))) v x = 0 := by
  by_cases h : Function.Injective (v x)
  · have he := cylinder_side_zero ht hs hg leftVertex rightVertex (vtx := fun j y ↦ v y j) hr ht' hv hx (fun i ↦ h.ne (endpoints_ne i))
    have hmap : graphEdge (fun y ↦ (r y, side (t y))) v = (fun i y ↦ (r y, side (t y), v y (leftVertex i), v y (rightVertex i))) := rfl
    exact weighted_zero_of_graph_zero m hmap he
  · have hz := (weight_zero_near_collision m (fun j ↦ (hv j).continuousAt) h).eq_of_nhds
    exact weighted_zero_of_weight_zero A _ hz
theorem continuousAt_extDeriv {k : ℕ} {A : P → P [⋀^Fin k]→L[ℝ] ℝ} {x : P}
    (h : ContDiffAt ℝ ∞ A x) : ContinuousAt (extDeriv A) x :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ).continuous.continuousAt.comp (h.continuousAt_fderiv (by simp))
theorem box_stokes_of_smooth (a b : Coord 19) (hab : a ≤ b)
    (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ A x) :
    ∑ i : Fin 19, (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      ∫ x in Submission.Lib.GraphCutoffFlux.openBox a b, extDeriv A x coordinateFrame := by
  have hsub : Submission.Lib.GraphCutoffFlux.openBox a b ⊆ Icc a b :=
    fun _ hy ↦ ⟨fun i ↦ (hy i trivial).1.le, fun i ↦ (hy i trivial).2.le⟩
  apply Submission.Lib.GraphCutoffFlux.box_stokes a b hab _ (fun x hx' ↦ (h x hx').continuousAt.continuousWithinAt)
    (fun x hx' ↦ (h x (hsub hx')).differentiableAt (by simp))
  have hc : ContinuousOn (fun x ↦ extDeriv A x coordinateFrame) (Icc a b) :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ coordinateFrame).continuous.comp_continuousOn
      (fun x hx' ↦ (continuousAt_extDeriv (h x hx')).continuousWithinAt)
  exact (hc.integrableOn_compact isCompact_Icc).mono_set hsub
theorem weighted_box_stokes (m : ℕ) (η : Extension H u w) (a b : Coord 19) (hab : a ≤ b)
    {param : Coord 19 → ℝ × Base} {v : Coord 19 → Fin 4 → E}
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ param x)
    (hv : ∀ x ∈ Icc a b, ∀ j, ContDiffAt ℝ ∞ (v · j) x)
    (hx : ∀ x ∈ Icc a b, (param x).1 ∈ Icc 0 1 ∧ (param x).2 ∈ square) :
    ∑ i : Fin 19, (-1 : ℝ) ^ i.val * (faceIntegral a b (weightedGraph m η.form param v) i (b i) -
      faceIntegral a b (weightedGraph m η.form param v) i (a i)) =
      ∫ x in Submission.Lib.GraphCutoffFlux.openBox a b, extDeriv (weightedGraph m η.form param v) x coordinateFrame := by
  exact box_stokes_of_smooth a b hab _ fun x hx' ↦ smoothAt_weightedGraph m η (hp x hx') (hv x hx') (hx x hx')
theorem weighted_density_tendsto (B : ThreeForm PolarChart) (hu : IntegrableOn (density B) configurations) :
    Tendsto (fun m ↦ ∫ z in configurations, weight m (vertex z) * density B z)
      atTop (𝓝 (∫ z in configurations, density B z)) := by
  have hv (j : Fin 4) : ContDiff ℝ ∞ (fun z : Total ↦ vertex z j) := by unfold vertex; fun_prop
  have hc (m : ℕ) : Continuous (fun z : Total ↦ weight m (vertex z)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (smoothAt_weight m (fun j ↦ (hv j).contDiffAt)).continuousAt
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖density B x‖) ?_ hu.norm ?_ ?_
  · exact fun m ↦ (hc m).aestronglyMeasurable.mul hu.aestronglyMeasurable
  · intro m
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_eq_abs (weight _ _), abs_of_nonneg (weight_nonneg ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one ..)
  · filter_upwards [ae_restrict_mem (μ := volume) Submission.Lib.TetrahedronLocalization.measurableSet_configurations] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_weight_one hz.2] with m he
    rw [he, one_mul]
theorem weighted_end_tendsto (u : Propagator p) (hu : IntegrableOn (density u.form) configurations) :
    Tendsto (fun m ↦ ∫ z in configurations, weight m (vertex z) * density u.form z)
      atTop (𝓝 u.integral) :=
  weighted_density_tendsto u.form hu
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
end
section
open Submission.Lib.CubicalGraphStokes Submission.Lib.TetrahedronIntegral
open Submission.Lib.ClutchingCylinder
open MeasureTheory
open Filter Set
open scoped Topology ContDiff
namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
open Submission.Lib
noncomputable section
variable {n : ℕ}
def insertLinear (i : Fin (n+1)) : Coord n →L[ℝ] Coord (n+1) :=
  ContinuousLinearMap.pi (i.insertNth 0 fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)
theorem hasFDerivAt_insert (i : Fin (n+1)) (c : ℝ) (x : Coord n) :
    HasFDerivAt (fun y : Coord n ↦ i.insertNth c y) (insertLinear i) x := by
  apply hasFDerivAt_pi'.2
  intro j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simp only [Fin.insertNth_apply_same, insertLinear, ContinuousLinearMap.proj_pi]
    exact hasFDerivAt_const _ _
  · simp only [Fin.insertNth_apply_succAbove, insertLinear, ContinuousLinearMap.proj_pi]
    exact hasFDerivAt_apply _ _
theorem insertLinear_frame (i : Fin (n+1)) (k : Fin n) :
    insertLinear i (coordinateFrame k) = coordinateFrame (i.succAbove k) := by
  funext j
  refine i.succAboveCases ?_ (fun l ↦ ?_) j
  · simp [insertLinear, coordinateFrame]
  · simp [insertLinear, coordinateFrame, Pi.single_apply]
theorem face_pullback {A : Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ} (i : Fin (n+1)) (c : ℝ) (x : Coord n) :
    A.compContinuousLinearMap (fderiv ℝ (fun y : Coord n ↦ i.insertNth c y) x) coordinateFrame =
      A (i.removeNth coordinateFrame) := by
  rw [(hasFDerivAt_insert i c x).fderiv]
  change A (fun k ↦ insertLinear i (coordinateFrame k)) = _
  exact congrArg A (funext (insertLinear_frame i))
def cartParam (x : Coord 19) : ℝ × Base := (x 0, x 1, x 2)
def cartTail (x : Coord 19) : Total := WithLp.toLp 2 (x ∘ Fin.succ)
def cartVertices (x : Coord 19) := vertex (cartTail x)
theorem smooth_cartParam : ContDiff ℝ ∞ cartParam := by unfold cartParam; fun_prop
theorem smooth_cartVertex (j : Fin 4) : ContDiff ℝ ∞ (cartVertices · j) := by
  unfold cartVertices cartTail vertex
  fun_prop
def lowerBound (R : ℝ) (i : Fin 19) : ℝ := if i.val < 3 then 0 else -R
def upperBound (R : ℝ) (i : Fin 19) : ℝ := if i.val < 3 then 1 else R
theorem lower_le_upper {R : ℝ} (hR : 0 ≤ R) : lowerBound R ≤ upperBound R := by
  intro i
  simp only [lowerBound, upperBound]
  split_ifs <;> linarith
theorem params_of_mem {R : ℝ} {x : Coord 19} (hx : x ∈ Icc (lowerBound R) (upperBound R)) :
    (cartParam x).1 ∈ Icc 0 1 ∧ (cartParam x).2 ∈ square := by
  have h (i : Fin 19) (hi : i.val < 3) : x i ∈ Icc 0 1 :=
    ⟨by simpa [lowerBound, hi] using hx.1 i, by simpa [upperBound, hi] using hx.2 i⟩
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩
theorem bound_by_vertex (x : Coord 19) (i : Fin 19) (hi : 3 ≤ i.val) :
    ∃ j : Fin 4, |x i| ≤ ‖cartVertices x j‖ := by
  let j : Fin 4 := ⟨(i.val - 3) / 4, by omega⟩
  let k : Fin 4 := ⟨(i.val - 3) % 4, by omega⟩
  have he : (⟨2 + 4 * j.val + k.val, by omega⟩ : Fin 18).succ = i := by
    apply Fin.ext
    simp only [Fin.val_succ, j, k]
    omega
  refine ⟨j, ?_⟩
  have hh := PiLp.norm_apply_le (cartVertices x j) k
  change |x (⟨2 + 4 * j.val + k.val, _⟩ : Fin 18).succ| ≤ _ at hh
  simpa only [he] using hh
theorem insert_mem_box {a b : Coord (n+1)} {i : Fin (n+1)} {c : ℝ} (hc : c ∈ Icc (a i) (b i))
    {x : Coord n} (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) : i.insertNth c x ∈ Icc a b := by
  constructor <;> intro j
  · refine i.succAboveCases ?_ (fun k ↦ ?_) j
    · simpa using hc.1
    · simpa using hx.1 k
  · refine i.succAboveCases ?_ (fun k ↦ ?_) j
    · simpa using hc.2
    · simpa using hx.2 k
def formValue {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (A : P [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → P) : ℝ := A v
def faceMap (i : Fin 19) (c : ℝ) (x : Coord 18) : Coord 19 := i.insertNth c x
theorem eval_frame_of_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    (U : X [⋀^Fin d]→L[ℝ] ℝ) (V : Y [⋀^Fin d]→L[ℝ] ℝ) (L : Y →L[ℝ] X)
    (u : Fin d → X) (v : Fin d → Y) (hL : ∀ j, L (v j) = u j) (h : U.compContinuousLinearMap L = V) :
    U u = V v := by
  rw [← h, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg U (funext hL).symm
theorem face_graph (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (i : Fin 19) (c : ℝ) (x : Coord 18) :
    formValue (P := Coord 19) (weightedGraph m A cartParam cartVertices (i.insertNth c x)) (i.removeNth coordinateFrame) =
      formValue (P := Coord 18) (weightedGraph m A (cartParam ∘ faceMap i c) (cartVertices ∘ faceMap i c) x) coordinateFrame := by
  unfold formValue
  let Φ := faceMap i c
  apply eval_frame_of_comp (X := Coord 19) (Y := Coord 18) (L := fderiv ℝ Φ x)
  · intro j
    rw [show fderiv ℝ Φ x = insertLinear i from (hasFDerivAt_insert i c x).fderiv]
    exact insertLinear_frame i j
  · exact weightedGraph_comp m A Φ (param := cartParam) (v := cartVertices) (x := x)
      (hasFDerivAt_insert i c x).differentiableAt (smooth_cartParam.differentiable (by simp) _)
      (fun j ↦ (smooth_cartVertex j).differentiable (by simp) _)
theorem distant_face_zero (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) {R : ℝ}
    (hR : Real.exp (m : ℝ) ≤ R) (i : Fin 19) (hi : 3 ≤ i.val) {c : ℝ} (hc : |c| = R) :
    faceIntegral (lowerBound R) (upperBound R) (weightedGraph m A cartParam cartVertices) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x _
  obtain ⟨j, hj⟩ := bound_by_vertex (i.insertNth c x) i hi
  rw [Fin.insertNth_apply_same, hc] at hj
  rw [weightedGraph_eq, weight_zero_at_infinity m (hR.trans hj), zero_smul]
  rfl
theorem faceIntegral_of_values (a b : Coord 19) (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ)
    (i : Fin 19) (c : ℝ) (f : Coord 18 → ℝ)
    (h : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      formValue (P := Coord 19) (A (i.insertNth c x)) (i.removeNth coordinateFrame) = f x) :
    faceIntegral a b A i c = ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f x :=
  setIntegral_congr_fun measurableSet_Icc h
private theorem faceIntegral_zero_of_values (a b : Coord 19) (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ)
    (i : Fin 19) (c : ℝ)
    (h : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      formValue (P := Coord 19) (A (i.insertNth c x)) (i.removeNth coordinateFrame) = 0) :
    faceIntegral a b A i c = 0 := by
  simpa using faceIntegral_of_values a b A i c (fun _ ↦ 0) h
private theorem weighted_value_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} {A : ThreeForm (ℝ × PolarChart)} {p p' : P → ℝ × Base} {v : P → Fin 4 → E}
    {x : P} (hp : p = p') (hz : weightedGraph m A p' v x = 0) (t : Fin 18 → P) :
    formValue (weightedGraph m A p v x) t = 0 := by
  unfold formValue
  subst p'
  rw [hz]
  rfl
private theorem face_zero_of_side {A : ThreeForm (ℝ × PolarChart)} {side : ℝ → Base} {g : ℝ × ℝ × E → E}
    (ht : Submission.Lib.ClutchingCylinder.SideTrace A side g) (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (m : ℕ) (R : ℝ) (i j : Fin 19) (hj : j.val < 3) (c : ℝ) (hc : c ∈ Icc (lowerBound R i) (upperBound R i))
    (hparam : ∀ y : Coord 18, cartParam (i.insertNth c y) =
      ((i.insertNth (α := fun _ ↦ ℝ) c y) 0, side ((i.insertNth (α := fun _ ↦ ℝ) c y) j))) :
    faceIntegral (lowerBound R) (upperBound R) (weightedGraph m A cartParam cartVertices) i c = 0 := by
  let Φ := faceMap i c
  let r (y : Coord 18) := Φ y 0
  let t (y : Coord 18) := Φ y j
  have he : cartParam ∘ faceMap i c = fun y ↦ (r y, side (t y)) := funext hparam
  apply faceIntegral_zero_of_values
  intro x hx
  have hbox := insert_mem_box hc hx
  have hcoord (l : Fin 19) (hl : l.val < 3) : Φ x l ∈ Icc 0 1 :=
    ⟨by simpa [lowerBound, hl, Φ, faceMap] using hbox.1 l, by simpa [upperBound, hl, Φ, faceMap] using hbox.2 l⟩
  have hΦ : DifferentiableAt ℝ Φ x := (hasFDerivAt_insert i c x).differentiableAt
  have hpr (l : Fin 19) : DifferentiableAt ℝ (fun y ↦ Φ y l) x := by
    change DifferentiableAt ℝ ((fun z : Coord 19 ↦ z l) ∘ Φ) x
    exact (hasFDerivAt_apply (𝕜 := ℝ) l (Φ x)).differentiableAt.comp x hΦ
  have ht' := weightedGraph_side ht hs hg m (r := r) (t := t) (v := cartVertices ∘ faceMap i c) (x := x)
    (hpr 0) (hpr j) (fun k ↦ ((smooth_cartVertex k).differentiable (by simp) _).comp x hΦ) ⟨hcoord 0 (by decide), hcoord j hj⟩
  have hh := weighted_value_zero (p := cartParam ∘ faceMap i c) (v := cartVertices ∘ faceMap i c) he ht' coordinateFrame
  have h := (face_graph m A i c x).trans hh
  exact h
theorem square_face_zero {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {w : Propagator q}
    (η : Extension H u w) (m : ℕ) (R : ℝ) {i : Fin 19} (hi : i = 1 ∨ i = 2)
    {c : ℝ} (hc : c = 0 ∨ c = 1) :
    faceIntegral (lowerBound R) (upperBound R) (weightedGraph m η.form cartParam cartVertices) i c = 0 := by
  rcases hi with rfl | rfl <;> rcases hc with rfl | rfl
  · apply face_zero_of_side η.bottom (by fun_prop) (by fun_prop) m R 1 2 (by decide) 0
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]
  · apply face_zero_of_side η.top (by fun_prop) H.smooth_motion m R 1 2 (by decide) 1
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]
  · apply face_zero_of_side η.left (by fun_prop) (by fun_prop) m R 2 1 (by decide) 0
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]
  · apply face_zero_of_side η.right (by fun_prop) (by fun_prop) m R 2 1 (by decide) 1
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.MeridianStokes
open Set MeasureTheory
open scoped ContDiff
open PhysicalPage CoherentDeletions TypeIISurface MeridianData RelativePage MeridianComparison Interpolant
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes (hasFDerivAt_insert face_pullback insert_mem_box)
open Submission.Lib.CubicalGraphStokes
noncomputable section
def unpack (y : Coord 6) : ℝ × D := (y 0,read (Fin.tail y))
def heightRead (x : Coord 5) : ℝ × ℝ × V := read ![x 0,x 2,x 3,x 4,x 1]
theorem smooth_unpack : ContDiff ℝ ∞ unpack := by
  have ht : ContDiff ℝ ∞ (Fin.tail (α := fun _ : Fin 6 ↦ ℝ)) :=
    contDiff_pi.mpr fun i ↦ contDiff_apply ℝ ℝ i.succ
  exact (contDiff_apply (ι := Fin 6) ℝ ℝ 0).prodMk (read.contDiff.comp ht)
theorem smooth_heightRead : ContDiff ℝ ∞ heightRead := by
  have he : ContDiff ℝ ∞ (fun x : Coord 5 ↦ ![x 0,x 2,x 3,x 4,x 1]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> exact contDiff_apply ℝ ℝ _
  exact read.contDiff.comp he
def lower (M : Motion) : Coord 6 := ![0,0,-(M.R+1),-(M.R+1),-(M.R+1),0]
def upper (M : Motion) : Coord 6 := ![1,1,M.R+1,M.R+1,M.R+1,1]
theorem lower_le (M : Motion) : lower M ≤ upper M := by
  intro i
  have h : -(M.R+1) ≤ M.R+1 := by linarith [M.room,M.positive]
  fin_cases i <;> first | exact h | exact zero_le_one
def faceBox (M : Motion) (i : Fin 6) := Icc (lower M ∘ i.succAbove) (upper M ∘ i.succAbove)
theorem box_mem (M : Motion) {y : Coord 6} (hy : y ∈ Icc (lower M) (upper M)) :
    unpack y ∈ band (ambient V) :=
  ⟨⟨hy.1 0,hy.2 0⟩,⟨hy.1 1,hy.2 1⟩,⟨hy.1 5,hy.2 5⟩,trivial⟩
theorem measured_domain (M : Motion) : MeasurableSet (domain M) :=
  (isClosed_Icc.prod (isClosed_Icc.prod (filled M).vertex.compact_region.isClosed)).measurableSet.preimage
    read.continuous.measurable
theorem spatial_bound (M : Motion) {x : Coord 5} (h : space (read x) ∈ W M) :
    |x 1| ≤ M.R ∧ |x 2| ≤ M.R ∧ |x 3| ≤ M.R := by
  let v := space (read x)
  have hv := ((mem_region M v).mp h).1
  have h₁ := (WithLp.norm_fst_le ℂ v).trans hv
  have h₂ := (WithLp.norm_snd_le ℂ v).trans hv
  exact ⟨(Complex.abs_re_le_norm v.fst).trans h₁,(Complex.abs_im_le_norm v.fst).trans h₁,
    (Real.norm_eq_abs _).symm.le.trans h₂⟩
theorem domain_subset (M : Motion) : domain M ⊆ faceBox M 0 := by
  intro x hx
  have hs := spatial_bound M (x := x) hx.2.2
  have pad {a : ℝ} (h : |a| ≤ M.R) : -(M.R+1) ≤ a ∧ a ≤ M.R+1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp h
    constructor <;> linarith
  constructor <;> intro i <;> fin_cases i
  exacts [hx.1.1,(pad hs.1).1,(pad hs.2.1).1,(pad hs.2.2).1,hx.2.1.1,
    hx.1.2,(pad hs.1).2,(pad hs.2.1).2,(pad hs.2.2).2,hx.2.1.2]
variable {M : Motion} {F : M.Flags} (C : Cutoff M)
def boxForm := pull unpack (total M F C)
def endValue (t : ℝ) (x : Coord 5) := pull read (trace t (total M F C)) x coordinateFrame
private theorem face_coeff (i : Fin 6) (c : ℝ) (x : Coord 5) :
    boxForm (F := F) C (i.insertNth c x) (i.removeNth coordinateFrame) =
    pull (unpack ∘ i.insertNth c) (total M F C) x coordinateFrame := by
  rw [← face_pullback i c x]
  exact congrArg (fun v : Coord 5 [⋀^Fin 5]→L[ℝ] ℝ ↦ v coordinateFrame)
    (pull_comp _ (hasFDerivAt_insert i c x).differentiableAt (smooth_unpack.differentiable (by simp) _))
private theorem along_face (A : Face M (ℝ × V)) {g : Coord 5 → ℝ × ℝ × V}
    (hg : ContDiff ℝ ∞ g) {i : Fin 6} {c : ℝ}
    (he : unpack ∘ i.insertNth c = cylinder A.incl ∘ g)
    (hm : MapsTo g (faceBox M i) (band A.src)) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [face_coeff,he,← pull_comp (total M F C) (hg.differentiable (by simp) _)
    ((smooth_cylinder (w := g x) A.smooth.contDiffAt).differentiableAt (by simp)),
    pull_eq_zero (face_total (F := F) C A (hm hx))]
  rfl
private theorem time_integral {c : ℝ} (hc : c = 0 ∨ c = 1) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) 1 c = 0 := by
  apply along_face C (timeFace M c hc) read.contDiff
  · rfl
  · intro x hx
    exact ⟨⟨hx.1 0,hx.2 0⟩,⟨hx.1 4,hx.2 4⟩,trivial⟩
private theorem height_integral {c : ℝ} (hc : c = 0 ∨ c = 1) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) 5 c = 0 := by
  apply along_face C (heightFace M c hc) smooth_heightRead
  · rfl
  · intro x hx
    exact ⟨⟨hx.1 0,hx.2 0⟩,⟨hx.1 1,hx.2 1⟩,trivial⟩
set_option maxRecDepth 6000 in
private theorem space_integral {i : Fin 6} (hi : i = 2 ∨ i = 3 ∨ i = 4) {c : ℝ}
    (hc : c = lower M i ∨ c = upper M i) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  let y : Coord 6 := i.insertNth c x
  have hc' : c ∈ Icc (lower M i) (upper M i) := by
    rcases hc with rfl | rfl
    exacts [left_mem_Icc.mpr (lower_le M i),right_mem_Icc.mpr (lower_le M i)]
  have hm := box_mem M (insert_mem_box (i := i) hc' hx)
  have hout : space (read (Fin.tail y)) ∉ W M := by
    intro hin
    obtain ⟨h₂,h₃,h₄⟩ := spatial_bound M hin
    have h : |y i| ≤ M.R := by rcases hi with rfl | rfl | rfl <;> assumption
    rw [show y i = c from Fin.insertNth_apply_same _ _ _] at h
    have el : lower M i = -(M.R+1) := by rcases hi with rfl | rfl | rfl <;> rfl
    have eu : upper M i = M.R+1 := by rcases hi with rfl | rfl | rfl <;> rfl
    rcases hc with rfl | rfl
    · rw [el,abs_neg] at h
      linarith [le_abs_self (M.R+1)]
    · rw [eu] at h
      linarith [le_abs_self (M.R+1)]
  have hn := away_total (F := F) C (x := unpack y) ⟨hm.1,hm.2.1,hm.2.2.1,hout⟩
  exact congrArg (fun a : Coord 6 [⋀^Fin 5]→L[ℝ] ℝ ↦ a (i.removeNth coordinateFrame))
    (pull_eq_zero (f := unpack) (x := y) hn)
set_option maxRecDepth 6000 in
theorem end_integral {t : ℝ} (ht : t ∈ Icc 0 1) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) 0 t =
    ∫ x in domain M, endValue (F := F) C t x := by
  trans ∫ x in faceBox M 0, endValue (F := F) C t x
  · apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    dsimp only
    rw [face_coeff C]
    change pull (Prod.mk t ∘ read) (total M F C) x coordinateFrame = _
    rw [← pull_comp _ read.differentiableAt (hasFDerivAt_prodMk_right t (read x)).differentiableAt]
    rfl
  · apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (domain_subset M)
    rintro x ⟨hx,hnot⟩
    have hm := box_mem M (insert_mem_box (i := 0) (c := t) ht hx)
    have hout : space (read x) ∉ W M := fun h ↦ hnot ⟨hm.2.1,hm.2.2.1,h⟩
    have hn := away_total (F := F) C (x := (t,read x)) ⟨ht,hm.2.1,hm.2.2.1,hout⟩
    exact congrArg (fun a : Coord 5 [⋀^Fin 5]→L[ℝ] ℝ ↦ a coordinateFrame)
      (pull_eq_zero (f := read) (x := x) (pull_eq_zero (f := Prod.mk t) (x := read x) hn))
theorem equal_ends : (∫ x in domain M, endValue (F := F) C 1 x) =
    ∫ x in domain M, endValue (F := F) C 0 x := by
  let A := boxForm (F := F) C
  have hs {x : Coord 6} (hx : x ∈ Icc (lower M) (upper M)) : ContDiffAt ℝ ∞ A x :=
    smooth_pull smooth_unpack.contDiffAt (total_regular C _ (box_mem M hx))
  have h := box_stokes_closed (lower M) (upper M) (lower_le M) A
    (fun x hx ↦ (hs hx).continuousAt.continuousWithinAt) (by
      intro x hx
      have hc : x ∈ Icc (lower M) (upper M) :=
        ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
      refine ⟨(hs hc).differentiableAt (by simp),?_⟩
      change extDeriv (pull unpack (total M F C)) x = 0
      rw [extDeriv_pull smooth_unpack.contDiffAt (total_regular C _ (box_mem M hc))]
      exact pull_eq_zero (total_closed C _ (box_mem M hc)))
  have other {i : Fin 6} (hi : i ≠ 0) {c : ℝ} (hc : c = lower M i ∨ c = upper M i) :
      faceIntegral (lower M) (upper M) A i c = 0 := by
    fin_cases i
    · exact (hi rfl).elim
    · exact time_integral C hc
    · exact space_integral C (.inl rfl) hc
    · exact space_integral C (.inr (.inl rfl)) hc
    · exact space_integral C (.inr (.inr rfl)) hc
    · exact height_integral C hc
  rw [Finset.sum_eq_single (0 : Fin 6) (fun i _ hi ↦ by rw [other hi (.inr rfl),other hi (.inl rfl),sub_self,mul_zero])
    (by simp)] at h
  change (-1:ℝ)^0 * (faceIntegral _ _ A 0 1 - faceIntegral _ _ A 0 0) = 0 at h
  rw [pow_zero,one_mul,sub_eq_zero] at h
  exact (end_integral (F := F) C (t := 1) (by simp)).symm.trans (h.trans (end_integral C (t := 0) (by simp)))
end
end Submission.Obl.Surgery__movingMeridianMoment.MeridianStokes
end
section
namespace Submission.Obl.Surgery__movingMeridianMoment.EndDensities
open Set Filter Topology MeasureTheory NormedSpace
open scoped ContDiff unitInterval
open PhysicalPage CoherentDeletions TypeIISurface MeridianData RelativePage MeridianComparison
open AngularForms Interpolant MeridianStokes TypeIIOrdinaryArea TypeIIFiveCoordinates
open TypeIIVolume TypeIICollar TypeIICompression TypeIIRadial
open Submission.Lib.CubicalGraphStokes (Coord coordinateFrame)
open Submission.Lib.SurgeryVertex (Plane Space Leaf circle sphere circleRow pullCircle pullSphere rowDet)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms (pull_value)
noncomputable section
variable {M : Motion} {F : M.Flags} (C : Cutoff M) {k : ℕ}
theorem frame_eq : @coordinateFrame 5 = ⇑(Pi.basisFun ℝ (Fin 5)) := by
  funext i
  exact (Pi.basisFun_apply ℝ (Fin 5) i).symm
def endLeg (L : Leg M F (k+1)) (B : Primitive (difference C L) (W M)ᶜ)
    (t : ℝ) : Form (Coord 5) (k+1) := pull read (trace t (field C L B))
set_option maxRecDepth 6000 in
theorem end_triple (t : ℝ) (x : Coord 5) : endValue (F := F) C t x =
    Triple.product (endLeg C (phaseLeg M F) (primitiveOne C _) t x)
      (endLeg C (pegLeg M F) (primitiveTwo C _) t x)
      (endLeg C (markLeg M F) (primitiveTwo C _) t x) (Pi.basisFun ℝ (Fin 5)) := by
  unfold endValue total trace
  rw [funext (pull_product (Prod.mk t) _ _ _),pull_product,frame_eq]
  rfl
private theorem surface_pull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → E (k+1)} {x : X} (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0)
    (he : unit k ∘ g =ᶠ[𝓝 x] g) : pull g (angular k) x = pull g (surfaceForm k) x := by
  rw [angular,pull_comp _ hg ((smooth_unit hn).differentiableAt (by simp))]
  unfold pull
  rw [he.self_of_nhds,he.fderiv_eq]
private theorem read_masked {g : D → E (k+1)} {x : Coord 5} (hx : x ∈ domain M)
    (hg : DifferentiableAt ℝ g (read x)) :
    pull read (masked C space g) x = pull (g ∘ read) (angular k) x := by
  rw [pull_masked C read.differentiableAt (fun _ ↦ hg)]
  change C.weight (space (read x)) • _ = _
  rw [(C.inside (space (read x)) hx.2.2).self_of_nhds,one_smul]
theorem bottom (L : Leg M F (k+1)) (B : Primitive (difference C L) (W M)ᶜ)
    {g : Coord 5 → E ((k+1)+1)} (hg : Hslice L 0 ∘ read = g)
    (hu : ∀ y, unit (k+1) (g y) = g y) {x : Coord 5} (hx : x ∈ domain M) :
    endLeg C L B 0 x = pull g (surfaceForm (k+1)) x := by
  have hs := smooth_Hslice L (t := 0) (z := read x) (by simp) ⟨hx.1,hx.2.1,region_good M hx.2.2⟩
  have hd := hs.1.differentiableAt (by simp)
  rw [endLeg,pull_value read (trace_field_zero C L B (x := read x) ⟨hx.1,hx.2.1,trivial⟩),
    slice,read_masked C hx hd,← hg]
  exact surface_pull (hd.comp x read.differentiableAt) hs.2 (Eventually.of_forall fun y ↦ hg ▸ hu y)
theorem top (L : Leg M F (k+1)) (B : Primitive (difference C L) (W M)ᶜ)
    {x : Coord 5} (hx : x ∈ domain M) :
    endLeg C L B 1 x = pull (L.cal ∘ read) (surfaceForm (k+1)) x := by
  have hgood : read x ∈ square good := ⟨hx.1,hx.2.1,region_good M hx.2.2⟩
  have hd := (L.cal_regular _ hgood).differentiableAt (by simp)
  rw [endLeg,pull_value read (trace_field_one C L B (x := read x) ⟨hx.1,hx.2.1,trivial⟩),
    finalForm,read_masked C hx hd]
  apply surface_pull (hd.comp x read.differentiableAt) (L.cal_ne hgood)
  filter_upwards [read.continuous.continuousAt.eventually (L.unit_germ (read x) hx)] with y hy
  exact normalize_eq_self_of_norm_eq_one hy
def rawCircle (M : Motion) (F : M.Flags) (x : Coord 5) : Plane :=
  circle (pos M F .tunnel (read x)).fst
def rawPeg (M : Motion) (F : M.Flags) (x : Coord 5) : E 3 := sphere (pos M F .peg (read x)-peg)
def rawMark (M : Motion) (F : M.Flags) (x : Coord 5) : E 3 := sphere (pos M F .mark (read x)-mark)
private theorem rows_circle (f : Coord 5 → Plane) (x : Coord 5) :
    (fun v ↦ pull f (surfaceForm 1) x ![v]) = ⇑(pullCircle f x) := by
  funext v
  exact circle_measure _ _
private theorem rows_sphere (f : Coord 5 → E 3) (x : Coord 5) :
    (fun v w ↦ pull f (surfaceForm 2) x ![v,w]) = minor (pullSphere f x 0) (pullSphere f x 1) := by
  funext v w
  rw [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,sphere_rows]
  change _ * _ - (pullSphere f x 1 v) * (pullSphere f x 0 w) = _
  rw [mul_comm (pullSphere f x 1 v)]
  rfl
private theorem rows_det (a b c d e : Coord 5 →L[ℝ] ℝ) :
    rowDet ![a,b,c,d,e] = fiveValue a (minor b c) (minor d e) (Pi.basisFun ℝ (Fin 5)) := by
  rw [← det_five,rowDet,← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> rfl
theorem bottom_density {x : Coord 5} (hx : x ∈ domain M) :
    endValue (F := F) C 0 x = 4 * M.density F x := by
  have ec : Hslice (phaseLeg M F) 0 ∘ read = rawCircle M F :=
    funext fun y ↦ StaticReadout.phase_zero _ _
  have ep : Hslice (pegLeg M F) 0 ∘ read = rawPeg M F :=
    funext fun y ↦ StaticReadout.peg_zero _ _
  have em : Hslice (markLeg M F) 0 ∘ read = rawMark M F :=
    funext fun y ↦ StaticReadout.mark_zero _
  rw [end_triple,bottom C _ _ ec (fun _ ↦ normalize_normalize _) hx,
    bottom C _ _ ep (fun _ ↦ normalize_normalize _) hx,bottom C _ _ em (fun _ ↦ normalize_normalize _) hx,
    Triple.value,rows_circle,rows_sphere,rows_sphere,← rows_det]
  rfl
private theorem phase_value {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → ℂ} {x : X} (ha : DifferentiableAt ℝ a x) (hn : ‖a x‖ = 1) :
    (fun v ↦ pull (circleVec ∘ a) (surfaceForm 1) x ![v]) = ⇑(phaseCovector a x) := by
  funext v
  rw [phase_of_unit _ hn,pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,circle_measure,
    fderiv_comp x circleVec.differentiableAt ha,circleVec.fderiv]
  change (2*Real.pi)⁻¹ * ((a x).re*(fderiv ℝ a x v).im - (a x).im*(fderiv ℝ a x v).re) = _
  simp only [cross,div_eq_mul_inv,mul_comm]
private theorem sphere_value {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → AngularForms.Z} {x : X} (hb : DifferentiableAt ℝ b x) :
    (fun v w ↦ pull (sphereVec ∘ b) (surfaceForm 2) x ![v,w]) = spherePull b x := by
  funext v w
  rw [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,sphere_measure,
    fderiv_comp x sphereVec.differentiableAt hb,sphereVec.fderiv]
  let p := b x
  let u := fderiv ℝ b x v
  let q := fderiv ℝ b x w
  change (4*Real.pi)⁻¹ * (p.1.re*(u.1.im*q.2-u.2*q.1.im) +
    p.1.im*(u.2*q.1.re-u.1.re*q.2) + p.2*(u.1.re*q.1.im-u.1.im*q.1.re)) = sphereArea p u q/(4*Real.pi)
  unfold sphereArea cross
  ring
theorem top_density {x : Coord 5} (hx : x ∈ domain M) :
    endValue (F := F) C 1 x = 4 * vertexDensity (filled M) (read.trans chart) x := by
  let K := filled M
  let e := read.trans chart
  have hq : e x ∈ TypeIIPageCoordinates.page K := ⟨⟨hx.2.1,hx.1⟩,hx.2.2⟩
  have hs := (smooth_moving K.vertex ⟨_,hq.1.1⟩ ⟨_,hq.1.2⟩ hq.2).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (movingPhase K) (e x) := hs.fst
  have hb : DifferentiableAt ℝ (movingPeg K) (e x) := hs.snd
  have hc : DifferentiableAt ℝ (movingMark K) (e x) :=
    (TypeIIThirdMeridian.smooth_direction K (e x) hq.2).differentiableAt (by simp)
  have hu := ((TypeIIOrdinaryArea.unit_germ K hq).self_of_nhds).1
  rw [end_triple,top C _ _ hx,top C _ _ hx,top C _ _ hx,Triple.value]
  change 4 * fiveValue (fun v ↦ pull (circleVec ∘ circleMap K e) (surfaceForm 1) x ![v])
    (fun v w ↦ pull (sphereVec ∘ firstSphere K e) (surfaceForm 2) x ![v,w])
    (fun v w ↦ pull (sphereVec ∘ secondSphere K e) (surfaceForm 2) x ![v,w]) _ = _
  rw [phase_value (ha.comp x e.differentiableAt) hu,
    sphere_value (((smooth_compress.differentiable (by simp) _).comp _ hb).comp x e.differentiableAt),
    sphere_value (((smooth_compress.differentiable (by simp) _).comp _ hc).comp x e.differentiableAt)]
  rfl
theorem moment_eq (M : Motion) (F : M.Flags) :
    M.moment F = ∫ x in domain M, vertexDensity (filled M) (read.trans chart) x := by
  obtain ⟨C⟩ := exists_cutoff M
  have he := equal_ends (F := F) C
  rw [setIntegral_congr_fun (measured_domain M) (fun _ hx ↦ top_density (F := F) C hx),
    setIntegral_congr_fun (measured_domain M) (fun _ hx ↦ bottom_density (F := F) C hx),
    integral_const_mul,integral_const_mul] at he
  have hdom : {y : Coord 5 | y 0 ∈ Icc 0 1 ∧ Submission.Lib.SurgeryVertex.pagePoint (Fin.tail y) ∈
      Submission.Lib.SurgeryVertex.body true M.r M.R} = domain M := by
    ext y
    exact and_congr_right fun _ ↦ mem_body M _
  unfold Submission.Lib.SurgeryVertex.Moving.moment
  rw [hdom]
  linarith
theorem abs_moment (M : Motion) (F : M.Flags) : |M.moment F| = 1 := by
  rw [moment_eq,domain_page]
  exact integral_vertexDensity _ _
end
end Submission.Obl.Surgery__movingMeridianMoment.EndDensities
end
section
open Submission.Obl.Surgery__movingMeridianMoment in
theorem Submission.Surgery.movingMeridianMoment : ∃ M : Submission.Lib.SurgeryVertex.Moving, ∀ F : Submission.Lib.SurgeryVertex.Moving.Flags M, Submission.Lib.SurgeryVertex.Moving.moment M F ≠ 0 := by
  obtain ⟨M⟩ := CoherentDeletions.exists_motion
  refine ⟨M, fun F h ↦ ?_⟩
  simpa [h] using EndDensities.abs_moment M F
end

section
open OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2_H2_R1
open Submission.Lib.SurgeryVertex
private theorem moving_body (r R : ℝ) : body true r R =
    {z : Page | z ∈ slab R ∧ r/2 ≤ ‖z.2-MovingCenter.mark‖ ∧ r ≤ ‖z.2-MovingCenter.peg‖ ∧ r ≤ ‖z.2.fst‖} := by
  ext z
  exact and_congr_right fun _ ↦ ⟨fun H ↦ ⟨H .mark,H .peg,H .tunnel⟩,fun H c ↦ by
    cases c
    · exact H.1
    · exact H.2.1
    · exact H.2.2⟩
set_option maxRecDepth 1700 in
set_option maxHeartbeats 2400000 in
theorem movingCriterion : (Classical.choose movingRadii).Nonempty ↔ ∃ M : Moving, ∀ F : M.Flags, M.moment F ≠ 0 := by
  constructor
  · rintro ⟨r,hr⟩
    rw [Classical.choose_spec movingRadii, Set.mem_setOf_eq] at hr
    obtain ⟨R,u,a,b,c,d,e,f,g,h,i,j,k,l,v,w⟩ := hr
    let M : Moving := ⟨r,a,b,R,c,u,d,e,f,g,h,i,j,k,l,v⟩
    refine ⟨M,fun F ↦ ?_⟩
    unfold Moving.moment
    rw [moving_body]
    exact w F.mark F.peg F.smooth_mark F.smooth_peg F.compact_mark F.compact_peg F.separated
      (F.germ .mark) (F.germ .peg) (F.germ .tunnel)
  · rintro ⟨M,hm⟩
    refine ⟨M.r,?_⟩
    rw [Classical.choose_spec movingRadii, Set.mem_setOf_eq]
    refine ⟨M.R,M.move,M.positive,M.small,M.room,M.smooth,M.smooth_inv,M.common,M.trivial,
      M.start,M.seam,M.translate,M.exterior,M.tunnel,M.peg_fixed,?_⟩
    intro m p sm sp cm cp sep hm' hp ht
    let F : M.Flags := ⟨m,p,sm,sp,cm,cp,sep,fun c ↦ by cases c; exact hm'; exact hp; exact ht⟩
    have h := hm F
    unfold Moving.moment at h
    rw [moving_body] at h
    exact h
end

set_option maxRecDepth 1700 in
theorem OMA.solution : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2_H2_R1.H1 := movingCriterion.mpr Submission.Surgery.movingMeridianMoment
