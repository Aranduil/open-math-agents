import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
小重数运动的关联计数。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
/-
Adapted locally from lefttosolve2/open-math-agents, Apache-2.0, see LICENSE.
Source revision a3c0a846f03c683d26c9a163a5392861cf84d3c1
proofs/Erdos89.erdos_89.variants.n_dvd_log_n.lean
Guth–Katz formalization by Ali Uyar and contributors, with the credits below.
Changes for this project: import Mathlib directly, expose the rich point and
energy estimates, generalize the polynomial partition induction to sparse
subsets of the Elekes–Sharir lines with an effective size parameter, omit the final asymptotic deduction and use Point explicitly.
-/

/- The Elekes–Sharir lines in coordinates (height, twice center-x, twice center-y).
We use the reduction and finite Cauchy–Schwarz argument from the OMA Erdős 89
and 100 reductions, including the Erdős 89 reduction credited to @marcusbuffett. -/
/-
Modified by bUbUsHeD: use reflection to identify the negative extension count with
the positive count. Original incidence and triangulation arguments, authorship
notices, and licenses are retained.
-/

/- Adapted for Lean 4.33.1 from Mario Ullrich, Lean-ContMeasurements, revision
 79a7bed5c4335dcef05ed8c2b5da0b7285e37c9c. Source modules GridSimplex, Tucker,
 and BorsukUlam (through borsukUlam_pi).
 https://github.com/mario-ullrich/Lean-ContMeasurements/tree/79a7bed5c4335dcef05ed8c2b5da0b7285e37c9c
 The Apache 2.0 license follows.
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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
section
namespace OMA
open Finset MvPolynomial
open scoped Classical
-- External/GuthKatz
def OddZero (m : ℕ) : Prop :=
  ∀ F : (Fin (m+1) → ℝ) → (Fin m → ℝ), Continuous F →
    (∀ v, F (-v) = -F v) → ∃ v, v ≠ 0 ∧ F v = 0
private noncomputable def majority {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  ∑ u ∈ s.powerset.filter (fun u ↦ s.card < 2*u.card), ∏ a ∈ u, max (f a) 0
private theorem majority_pos {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 < majority s f ↔ s.card < 2*(s.filter fun a ↦ 0 < f a).card := by
  classical
  unfold majority
  rw [sum_pos_iff_of_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ le_max_right _ _)]
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨hus,hm⟩ := mem_filter.mp hu
    apply lt_of_lt_of_le hm
    gcongr
    intro a ha
    refine mem_filter.mpr ⟨mem_powerset.mp hus ha,?_⟩
    by_contra! h
    have hz := prod_eq_zero (f := fun x ↦ max (f x) 0) ha (max_eq_right h)
    linarith
  · intro h
    refine ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩,?_⟩
    exact prod_pos fun a ha ↦ (mem_filter.mp ha).2.trans_le (le_max_left _ _)
private theorem bisected_of_equal {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : majority s f = majority s (fun a ↦ -f a)) :
    2*(s.filter fun a ↦ 0 < f a).card ≤ s.card ∧
    2*(s.filter fun a ↦ f a < 0).card ≤ s.card := by
  classical
  have dis : Disjoint (s.filter fun a ↦ 0 < f a) (s.filter fun a ↦ f a < 0) := by
    refine disjoint_left.mpr fun a ha hb ↦ ?_
    exact (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2
  have total := card_le_card (union_subset (filter_subset (0 < f ·) s) (filter_subset (f · < 0) s))
  rw [card_union_of_disjoint dis] at total
  have iff' := (majority_pos s f).symm.trans ((show 0 < majority s f ↔
      0 < majority s (fun a ↦ -f a) by rw [h]).trans (majority_pos s _))
  simp only [neg_pos] at iff'
  omega
set_option maxHeartbeats 1600000 in
theorem polynomial_bisection_of_odd_zero {m r : ℕ} (bu : OddZero m)
    (S : Fin m → Finset (Fin r → ℝ)) (b : Fin (m+1) → MvPolynomial (Fin r) ℝ)
    (ind : LinearIndependent ℝ b) :
    ∃ v : Fin (m+1) → ℝ, let P := ∑ i, v i • b i
      P ≠ 0 ∧ ∀ j, 2*((S j).filter fun x ↦ 0 < eval x P).card ≤ (S j).card ∧
        2*((S j).filter fun x ↦ eval x P < 0).card ≤ (S j).card := by
  classical
  let w (v : Fin (m+1) → ℝ) (x : Fin r → ℝ) := ∑ i, v i * eval x (b i)
  let F (v : Fin (m+1) → ℝ) (j : Fin m) := majority (S j) (w v) - majority (S j) (w (-v))
  have cont : Continuous F := by
    apply continuous_pi
    intro j
    dsimp [F, majority, w]
    fun_prop
  have odd : ∀ v, F (-v) = -F v := by intro v; ext j; simp [F]
  obtain ⟨v,hv,hzero⟩ := bu F cont odd
  refine ⟨v,?_,?_⟩
  · intro h
    apply hv
    ext i
    exact (linearIndependent_iff'.mp ind univ v h i (mem_univ i))
  · intro j
    have h := congrFun hzero j
    change majority (S j) (w v) - majority (S j) (w (-v)) = 0 at h
    have neg : w (-v) = fun a ↦ -(w v a) := by funext a; simp [w, ← sum_neg_distrib]
    rw [neg] at h
    simpa [w] using bisected_of_equal (S j) (w v) (sub_eq_zero.mp h)
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000 in
theorem polynomial_ham_sandwich {m d r : ℕ} (bu : OddZero m) (hm : m < (d+1)^r)
    (S : Fin m → Finset (Fin r → ℝ)) :
    ∃ P : MvPolynomial (Fin r) ℝ, P ≠ 0 ∧ P.totalDegree ≤ r*d ∧ ∀ j,
      2*((S j).filter fun x ↦ 0 < eval x P).card ≤ (S j).card ∧
      2*((S j).filter fun x ↦ eval x P < 0).card ≤ (S j).card := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (m+1) ↪ (Fin r → Fin (d+1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let f (i : Fin (m+1)) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j ↦ (e i j).val)
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    funext k
    exact Fin.ext (congrArg (fun s : Fin r →₀ ℕ ↦ s k) h)
  let b := (basisMonomials (Fin r) ℝ) ∘ f
  have ind : LinearIndependent ℝ b := (basisMonomials _ _).linearIndependent.comp f hf
  obtain ⟨v,hP,hb⟩ := polynomial_bisection_of_odd_zero bu S b ind
  refine ⟨_,hP,totalDegree_finsetSum_le ?_,hb⟩
  intro i _
  apply (totalDegree_smul_le ..).trans
  change ((basisMonomials (Fin r) ℝ) (f i)).totalDegree ≤ _
  rw [coe_basisMonomials, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : Fin r, d := sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (e i j).isLt
    _ = _ := by simp
def SignPartition {r : ℕ} (S : Finset (Fin r → ℝ)) (j : ℕ) (P : MvPolynomial (Fin r) ℝ) : Prop :=
  ∃ U : Fin (2^j) → Set (Fin r → ℝ), (∀ i, IsOpen (U i)) ∧
    (∀ i k, i ≠ k → Disjoint (U i) (U k)) ∧
    (∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i) ∧
    ∀ i, 2^j * (S.filter fun x ↦ x ∈ U i).card ≤ S.card
private def partitionDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => partitionDegree j + 3 * 2^(j/3+1)
set_option maxHeartbeats 1600000 in
private theorem partition_step_dim {r d : ℕ} {S : Finset (Fin r → ℝ)} {j : ℕ}
    {P : MvPolynomial (Fin r) ℝ}
    (part : SignPartition S j P) (bu : OddZero (2^j)) (hm : 2^j < (d+1)^r) :
    ∃ Q : MvPolynomial (Fin r) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ r*d ∧ SignPartition S (j+1) (P*Q) := by
  classical
  obtain ⟨U,ho,hd,hcov,hs⟩ := part
  let T (i : Fin (2^j)) := S.filter (fun x ↦ x ∈ U i)
  obtain ⟨Q,hQ,hdeg,hbis⟩ := polynomial_ham_sandwich bu hm T
  refine ⟨Q,hQ,hdeg,?_⟩
  let e : Fin (2^j) × Fin 2 ≃ Fin (2^(j+1)) := finProdFinEquiv
  let V (i : Fin (2^j)) (k : Fin 2) := U i ∩
    (if k = 0 then {x : Fin r → ℝ | 0 < eval x Q} else {x | eval x Q < 0})
  refine ⟨fun t ↦ V (e.symm t).1 (e.symm t).2,?_,?_,?_,?_⟩
  · intro t
    apply (ho _).inter
    split
    · exact isOpen_lt continuous_const Q.continuous_eval
    · exact isOpen_lt Q.continuous_eval continuous_const
  · intro t u htu
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    obtain ⟨⟨i',k'⟩,rfl⟩ := e.surjective u
    simp only [Equiv.symm_apply_apply]
    by_cases h : i = i'
    · subst i'
      have hkk : k ≠ k' := by rintro rfl; exact htu rfl
      fin_cases k <;> fin_cases k' <;>
        simp_all [V, Set.disjoint_left]
      all_goals intros; linarith
    · exact (hd i i' h).mono Set.inter_subset_left Set.inter_subset_left
  · intro x
    rw [map_mul, mul_ne_zero_iff, hcov]
    constructor
    · rintro ⟨⟨i,hi⟩,hx⟩
      rcases lt_or_gt_of_ne hx with hn|hp
      · exact ⟨e (i,1), by simp [V,hi,hn]⟩
      · exact ⟨e (i,0), by simp [V,hi,hp]⟩
    · rintro ⟨t,ht⟩
      obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
      simp only [Equiv.symm_apply_apply] at ht
      refine ⟨⟨i,ht.1⟩,?_⟩
      fin_cases k
      · exact ne_of_gt (by simpa [V] using ht.2)
      · exact ne_of_lt (by simpa [V] using ht.2)
  · intro t
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply, pow_succ, Nat.mul_assoc]
    apply le_trans _ (hs i)
    apply Nat.mul_le_mul_left
    fin_cases k
    · simpa [V,T,filter_filter] using (hbis i).1
    · simpa [V,T,filter_filter] using (hbis i).2
end OMA
namespace OMA
open Finset MvPolynomial
set_option maxHeartbeats 1600000 in
theorem line_wall_alternative {r : ℕ} (P : MvPolynomial (Fin r) ℝ) (a v : Fin r → ℝ) :
    (∀ t : ℝ, eval (fun i ↦ a i + t*v i) P = 0) ∨
    ∀ Z : Finset ℝ, (∀ t ∈ Z, eval (fun i ↦ a i + t*v i) P = 0) →
      Z.card ≤ P.totalDegree := by
  classical
  let f (i : Fin r) : Polynomial ℝ := Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)
  let F := eval₂Hom Polynomial.C f
  have hf (i) : (f i).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have degree : (F P).natDegree ≤ P.totalDegree := by
    conv_lhs => rw [P.as_sum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    change (eval₂Hom Polynomial.C f (monomial s (coeff s P))).natDegree ≤ _
    rw [eval₂Hom_monomial]
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, zero_add]
    apply (Polynomial.natDegree_prod_le ..).trans
    apply le_trans _ (le_totalDegree hs)
    apply sum_le_sum
    intro i _
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (hf i))
  have ev (t : ℝ) : (F P).eval t = eval (fun i ↦ a i + t*v i) P := by
    change Polynomial.evalRingHom t (eval₂Hom _ _ _) = _
    rw [map_eval₂Hom]
    apply eval₂Hom_congr
    · ext; simp
    · funext i
      simp [f]
      exact mul_comm _ _
    · rfl
  by_cases h : F P = 0
  · left; intro t; rw [← ev,h,Polynomial.eval_zero]
  · right; intro Z hZ
    apply le_trans _ degree
    apply Polynomial.card_le_degree_of_subset_roots
    intro t ht
    exact (Polynomial.mem_roots h).mpr ((ev t).trans (hZ t ht))
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000 in
theorem line_region_count {r : ℕ} {ι : Type*} [Fintype ι] (U : ι → Set (Fin r → ℝ))
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (P : MvPolynomial (Fin r) ℝ) (hc : ∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i)
    (a v : Fin r → ℝ) :
    (univ.filter (fun i ↦ ∃ t : ℝ, (fun j ↦ a j+t*v j) ∈ U i)).card ≤ P.totalDegree+1 := by
  classical
  let l (t : ℝ) (j : Fin r) := a j + t*v j
  let H := univ.filter (fun i ↦ ∃ t, l t ∈ U i)
  change H.card ≤ _
  have hcont : Continuous l := by unfold l; fun_prop
  obtain hall | hb := line_wall_alternative P a v
  · have emp : H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨t,ht⟩ := (mem_filter.mp hi).2
      exact (hc _).2 ⟨i,ht⟩ (hall t)
    simp [emp]
  let Z := {t : ℝ | eval (l t) P = 0}
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨T,hT,ht⟩ := Set.Infinite.exists_subset_card_eq hinf (P.totalDegree+1)
    have := hb T (fun t h ↦ hT h)
    omega
  let R := hfin.toFinset
  have hR (t : ℝ) : t ∈ R ↔ eval (l t) P = 0 := hfin.mem_toFinset
  have hsize := hb R (fun t h ↦ (hR t).1 h)
  let rank (t : ℝ) := (R.filter (· < t)).card
  have same {t u : ℝ} {i j : ι} (htu : t ≤ u) (hi : l t ∈ U i) (hj : l u ∈ U j)
      (hr : rank t = rank u) : i = j := by
    have mono : R.filter (· < t) ⊆ R.filter (· < u) := by
      intro x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hl.trans_le htu⟩
    have eqf := eq_of_subset_of_card_le mono hr.ge
    have outside (z : ℝ) (hz : z ∈ Set.Icc t u) : eval (l z) P ≠ 0 := by
      intro he
      have hzu : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; exact (hc _).2 ⟨j,hj⟩ he)
      have mem : z ∈ R.filter (· < u) := mem_filter.mpr ⟨(hR z).2 he,hzu⟩
      rw [← eqf] at mem
      exact hz.1.not_gt (mem_filter.mp mem).2
    by_contra hij
    let V := ⋃ k : {k : ι // k ≠ i}, l ⁻¹' U k
    have hV : IsOpen V := isOpen_iUnion (fun k ↦ (ho _).preimage hcont)
    have dis : Disjoint (l ⁻¹' U i) V := by
      apply Set.disjoint_left.mpr
      intro x hx hVx
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hVx
      exact Set.disjoint_left.mp (hd i k k.2.symm) hx hk
    have cov : Set.Icc t u ⊆ (l ⁻¹' U i) ∪ V := by
      intro x hx
      obtain ⟨k,hk⟩ := (hc _).mp (outside _ hx)
      by_cases he : k = i
      · subst k; exact Or.inl hk
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,he⟩,hk⟩)
    have inU := isPreconnected_Icc.subset_left_of_subset_union ((ho i).preimage hcont) hV dis
      cov ⟨t,⟨le_rfl,htu⟩,hi⟩
    exact Set.disjoint_left.mp (hd i j hij) (inU (Set.right_mem_Icc.mpr htu)) hj
  let t (i : ι) : ℝ := if h : ∃ t, l t ∈ U i then h.choose else 0
  have hit (i : ι) (h : i ∈ H) : l (t i) ∈ U i := by
    have hi := (mem_filter.mp h).2
    simpa only [t, dif_pos hi] using hi.choose_spec
  have le : H.card ≤ (range (R.card+1)).card := by
    apply card_le_card_of_injOn (fun i ↦ rank (t i))
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le ..))
    · intro i hi j hj he
      rcases le_total (t i) (t j) with h|h
      · exact same h (hit i hi) (hit j hj) he
      · exact (same h (hit j hj) (hit i hi) he.symm).symm
  rw [card_range] at le
  omega
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
theorem total_line_region_count {r : ℕ} {ι κ : Type*} [Fintype ι] (L : Finset κ)
    (U : ι → Set (Fin r → ℝ)) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (P : MvPolynomial (Fin r) ℝ)
    (hc : ∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i) (a v : κ → Fin r → ℝ) :
    (∑ i, (L.filter (fun l ↦ ∃ t : ℝ, (fun j ↦ a l j+t*v l j) ∈ U i)).card) ≤
      L.card * (P.totalDegree+1) := by
  classical
  let hits (i : ι) (l : κ) := ∃ t : ℝ, (fun j ↦ a l j+t*v l j) ∈ U i
  change (∑ i, (L.filter (hits i)).card) ≤ _
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ L, (P.totalDegree+1) := by
      apply sum_le_sum
      intro l _
      simpa only [card_filter] using line_region_count U ho hd P hc (a l) (v l)
    _ = _ := by simp
end OMA
namespace OMA
open Finset
open scoped Classical
private abbrev XY := ℝ × ℝ
def SzemerediTrotter : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (L S : Finset (ℝ × ℝ)) (k : ℕ), 2 ≤ k →
    (∀ p ∈ S, k ≤ (L.filter fun l ↦ p.2 = l.1+p.1*l.2).card) →
    (S.card : ℝ) ≤ C/(k : ℝ)^3*(L.card : ℝ)^2 + C/k*L.card
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
private abbrev Coord₂ := Fin 2 → ℝ
private def planePartitionDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => planePartitionDegree j + 2*2^(j/2+1)
set_option maxHeartbeats 1600000 in
private theorem plane_partition (bu : ∀ m, OddZero m) (S : Finset Coord₂) (j : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 12*2^(j/2) ∧ SignPartition S j P := by
  have hd (i : ℕ) : planePartitionDegree i + 8 = 4*(2+i%2)*2^(i/2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [planePartitionDegree,pow_succ]
      by_cases hr : i%2 = 1
      · rw [show (i+1)%2 = 0 by omega,show (i+1)/2 = i/2+1 by omega,pow_succ]
        rw [hr] at ih
        omega
      · rw [show (i+1)%2 = 1 by omega,show (i+1)/2 = i/2 by omega]
        rw [show i%2 = 0 by omega] at ih
        omega
  suffices ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ planePartitionDegree j ∧ SignPartition S j P by
    obtain ⟨P,hp,hh,part⟩ := this
    refine ⟨P,hp,hh.trans ?_,part⟩
    nlinarith only [hd j,Nat.mul_le_mul_right (2^(j/2)) (show 4*(2+j%2) ≤ 12 by omega)]
  induction j with
  | zero =>
    exact ⟨1,one_ne_zero,by simp [planePartitionDegree],fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
      fun i k h ↦ False.elim (h (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
  | succ j ih =>
    obtain ⟨P,hp,hh,part⟩ := ih
    have m : 2^j < (2^(j/2+1)+1)^2 := by
      apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide : 2 ≠ 0))
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨Q,hq,hD,hnew⟩ := partition_step_dim part (bu _) m
    exact ⟨P*Q,mul_ne_zero hp hq,(totalDegree_mul ..).trans (Nat.add_le_add hh hD),hnew⟩
private def graphPoint (l : XY) (t : ℝ) : Coord₂ := ![t,l.1+t*l.2]
private def graphInc (p : Coord₂) (l : XY) : Prop := p 1 = l.1 + p 0*l.2
private theorem graph_repr {p : Coord₂} {l : XY} (h : graphInc p l) : p = graphPoint l (p 0) := by
  funext i; fin_cases i
  · rfl
  · exact h
set_option maxHeartbeats 1600000 in
private theorem incidence_pair_bound {X Y : Type*} (S : Finset X) (L : Finset Y)
    (R : X → Y → Prop) (uniq : ∀ a b, a ∈ S → b ∈ S → a ≠ b → ∀ l ∈ L, ∀ m ∈ L,
      R a l → R b l → R a m → R b m → l = m) :
    ∑ a ∈ S, (L.filter (R a)).card ≤ L.card+S.card^2 := by
  classical
  let T (l : Y) := S.filter (fun x ↦ R x l)
  have total : ∑ a ∈ S, (L.filter (R a)).card = ∑ l ∈ L, (T l).card := by
    simp only [card_filter,T]
    rw [sum_comm]
  have pairs : ∑ l ∈ L, (T l).offDiag.card ≤ S.card^2 := by
    rw [← card_biUnion]
    · apply (card_le_card (t := S ×ˢ S) ?_).trans (by rw [card_product,pow_two])
      intro ab hab
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hab
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hl
      exact mem_product.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩
    · intro l hl m hm hne
      refine disjoint_left.mpr fun ab hab hab' ↦ ?_
      obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hab
      obtain ⟨ha',hb',_⟩ := mem_offDiag.mp hab'
      exact hne (uniq ab.1 ab.2 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
        l hl m hm (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp ha').2 (mem_filter.mp hb').2)
  rw [total]
  calc
    _ ≤ ∑ l ∈ L, (1+(T l).offDiag.card) := by
      apply sum_le_sum
      intro l _
      rw [offDiag_card]
      generalize (T l).card = n
      rcases n with _ | n
      · simp
      · nlinarith [Nat.sub_add_cancel (show n+1 ≤ (n+1)*(n+1) by nlinarith)]
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left pairs L.card
private theorem graph_through_two {p q : Coord₂} {l m : XY} (hne : p ≠ q)
    (hp : graphInc p l) (hq : graphInc q l) (hp' : graphInc p m) (hq' : graphInc q m) : l = m := by
  have h : p 0 ≠ q 0 := by
    intro eq
    exact hne ((graph_repr hp).trans ((congrArg (graphPoint l) eq).trans (graph_repr hq).symm))
  unfold graphInc at *
  have z : (p 0-q 0)*(l.2-m.2) = 0 := by linarith
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr h))
  exact Prod.ext (by rw [e] at hp; linarith) e
private theorem two_graphs_meet_once {p q : Coord₂} {l m : XY} (hne : l ≠ m)
    (hp : graphInc p l) (hq : graphInc q l) (hp' : graphInc p m) (hq' : graphInc q m) : p = q :=
  Classical.byContradiction fun he ↦ hne (graph_through_two he hp hq hp' hq')
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
private abbrev RealPoly₂ := MvPolynomial (Fin 2) ℝ
private def planarWall (P : RealPoly₂) (l : XY) := ∀ t : ℝ, eval (graphPoint l t) P = 0
private theorem graph_alt (P : RealPoly₂) (l : XY) :
    planarWall P l ∨ ∀ T : Finset ℝ, (∀ t ∈ T, eval (graphPoint l t) P = 0) → T.card ≤ P.totalDegree := by
  have eq (t : ℝ) : (fun j ↦ ![(0 : ℝ),l.1] j + t*![1,l.2] j) = graphPoint l t := by
    funext i; fin_cases i <;> simp [graphPoint]
  simpa only [planarWall,eq] using line_wall_alternative P ![0,l.1] ![1,l.2]
set_option maxHeartbeats 1600000 in
private theorem plane_wall_cap (P : RealPoly₂) (hP : P ≠ 0) (L : Finset XY) :
    (L.filter (planarWall P)).card ≤ P.totalDegree := by
  classical
  obtain ⟨x,hx⟩ : ∃ x : Coord₂, eval x P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun x ↦ by simp [h])
  let R := {t : ℝ | eval (graphPoint (x 1,0) t) P = 0}
  have hfin : R.Finite := by
    obtain hall|h := graph_alt P (x 1,0)
    · have eq : graphPoint (x 1,0) (x 0) = x := by funext i; fin_cases i <;> simp [graphPoint]
      exact (hx (eq ▸ hall (x 0))).elim
    · by_contra hinf
      obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (P.totalDegree+1)
      have := h T (fun t ht ↦ hT ht)
      omega
  let bad := (L ×ˢ L).image (fun z ↦ (z.2.1-z.1.1)/(z.1.2-z.2.2))
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (bad ∪ hfin.toFinset)
  have ht' : t ∉ bad := fun h ↦ ht (mem_union_left _ h)
  have hx' : t ∉ R := fun h ↦ ht (mem_union_right _ (hfin.mem_toFinset.mpr h))
  let W := L.filter (planarWall P)
  let f (l : XY) := l.1+t*l.2
  have inj : Set.InjOn f W := by
    intro l hl m hm he
    change l.1+t*l.2=m.1+t*m.2 at he
    by_cases eq : l.2 = m.2
    · rw [eq] at he
      exact Prod.ext (by linarith) eq
    · exfalso
      apply ht'
      exact mem_image.mpr ⟨(l,m),mem_product.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hm).1⟩,
        (div_eq_iff (sub_ne_zero.mpr eq)).mpr (by linarith)⟩
  change W.card ≤ _
  rw [← card_image_iff.mpr inj]
  have ev (y : ℝ) : (fun j ↦ ![t,(0 : ℝ)] j + y*![0,1] j) = ![t,y] := by
    funext i; fin_cases i <;> simp
  obtain hall|h := line_wall_alternative P ![t,0] ![0,1]
  · apply False.elim (hx' ?_)
    have he := hall (x 1)
    simpa only [R, Set.mem_ofPred_eq,graphPoint, mul_zero, add_zero,ev] using he
  · apply h
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    rw [ev]
    exact (mem_filter.mp hl).2 t
set_option maxHeartbeats 1600000 in
private theorem planar_wall_points (P : RealPoly₂) (hP : P ≠ 0)
    (Z : Finset Coord₂) (L : Finset XY) (k : ℕ)
    (hz : ∀ p ∈ Z, eval p P = 0) (hr : ∀ p ∈ Z, k ≤ (L.filter (graphInc p)).card) :
    k*Z.card ≤ Z.card + 2*P.totalDegree*L.card := by
  classical
  let W := L.filter (planarWall P)
  let V := L.filter (fun l ↦ ¬planarWall P l)
  have counts (p : Coord₂) : (L.filter (graphInc p)).card =
      (W.filter (graphInc p)).card + (V.filter (graphInc p)).card := by
    simpa [W,V,filter_filter,and_comm] using
      (card_filter_add_card_filter_not (s := L.filter (graphInc p)) (planarWall P)).symm
  have cw : ∑ p ∈ Z, (W.filter (graphInc p)).card ≤ Z.card+W.card^2 := by
    have := incidence_pair_bound W Z (fun l p ↦ graphInc p l) (fun l m _ _ h p _ q _ ↦
      fun h₁ h₂ h₃ h₄ ↦ two_graphs_meet_once h h₁ h₃ h₂ h₄)
    simpa only [card_filter,sum_comm (s := W) (t := Z)] using this
  have cv : ∑ p ∈ Z, (V.filter (graphInc p)).card ≤ V.card*P.totalDegree := by
    have swap : ∑ p ∈ Z, (V.filter (graphInc p)).card =
        ∑ l ∈ V, (Z.filter fun p ↦ graphInc p l).card := by simp_rw [card_filter]; rw [sum_comm]
    rw [swap]
    calc
      _ ≤ ∑ _ ∈ V, P.totalDegree := by
        apply sum_le_sum
        intro l hl
        let T := Z.filter fun p ↦ graphInc p l
        have inj : Set.InjOn (fun p : Coord₂ ↦ p 0) T := by
          intro p hp q hq he
          exact (graph_repr (mem_filter.mp hp).2).trans
            ((congrArg (graphPoint l) he).trans (graph_repr (mem_filter.mp hq).2).symm)
        change T.card ≤ _
        rw [← card_image_iff.mpr inj]
        apply (graph_alt P l).resolve_left (mem_filter.mp hl).2
        intro t ht
        obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
        rw [← graph_repr (mem_filter.mp hp).2]
        exact hz p (mem_filter.mp hp).1
      _ = _ := by simp
  have ck : k*Z.card ≤ ∑ p ∈ Z, (L.filter (graphInc p)).card := by
    simpa [Nat.mul_comm] using sum_le_sum hr
  simp_rw [counts,sum_add_distrib] at ck
  have wD := plane_wall_cap P hP L
  change W.card ≤ _ at wD
  have wL : W.card ≤ L.card := card_filter_le ..
  have vL : V.card ≤ L.card := card_filter_le ..
  nlinarith only [ck,cw,cv,Nat.mul_le_mul wD wL,Nat.mul_le_mul_right P.totalDegree vL]
set_option maxHeartbeats 1600000 in
private theorem plane_cellular_points (S : Finset Coord₂) (L : Finset XY) (k j : ℕ)
    (P : RealPoly₂) (part : SignPartition S j P)
    (hr : ∀ p ∈ S, k ≤ (L.filter (graphInc p)).card) (capK : 4*S.card ≤ k*2^j) :
    4*k*(S.filter fun p ↦ eval p P ≠ 0).card ≤ 4*L.card*(P.totalDegree+1)+k*S.card := by
  classical
  obtain ⟨U,ho,hd,hcov,hcap⟩ := part
  let T (i) := S.filter fun p ↦ p ∈ U i
  let F (i) := L.filter fun l ↦ ∃ t : ℝ, graphPoint l t ∈ U i
  have eq (l : XY) (t : ℝ) : (fun j ↦ ![(0:ℝ),l.1] j+t*![1,l.2] j) = graphPoint l t := by
    funext j; fin_cases j <;> simp [graphPoint]
  have budget : ∑ i, (F i).card ≤ L.card*(P.totalDegree+1) := by
    simpa only [eq,F] using total_line_region_count L U ho hd P hcov
      (fun l ↦ ![0,l.1]) (fun l ↦ ![1,l.2])
  have cell (i) : k*(T i).card ≤ (F i).card+(T i).card^2 := by
    apply le_trans _ (incidence_pair_bound (T i) (F i) graphInc (fun _ _ _ _ hn _ _ _ _ ↦
      graph_through_two hn))
    have deg (p) (hp : p ∈ T i) : k ≤ ((F i).filter (graphInc p)).card := by
      apply (hr p (mem_filter.mp hp).1).trans
      apply card_le_card
      intro l hl
      obtain ⟨hl,inc⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,p 0,graph_repr inc ▸ (mem_filter.mp hp).2⟩,inc⟩
    simpa [Nat.mul_comm] using sum_le_sum deg
  have hc (i) : 4*(T i).card ≤ k := by
    apply Nat.le_of_mul_le_mul_left (c := 2^j) _ (by positivity)
    nlinarith only [Nat.mul_le_mul_left 4 (hcap i),capK]
  let O := S.filter fun p ↦ eval p P ≠ 0
  have cov : O = univ.biUnion T := by
    ext p
    simp only [O,T,mem_filter,hcov,mem_biUnion,mem_univ,true_and]
    grind
  have cnt : ∑ i, (T i).card = O.card := by
    rw [cov,card_biUnion]
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hi hj ↦ Set.disjoint_left.mp (hd i j hij)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have bounds (i) : 4*k*(T i).card ≤ 4*(F i).card + k*(T i).card := by
    nlinarith only [Nat.mul_le_mul_left 4 (cell i),Nat.mul_le_mul_right (T i).card (hc i)]
  have total := sum_le_sum (s := univ) (fun i _ ↦ bounds i)
  simp only [sum_add_distrib, ← mul_sum,cnt] at total
  have sub : O.card ≤ S.card := card_filter_le ..
  change 4*k*O.card ≤ _
  nlinarith only [total,Nat.mul_le_mul_left 4 budget,Nat.mul_le_mul_left k sub]
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000 in
private theorem planar_rich_bound (bu : ∀ m, OddZero m) (S : Finset Coord₂) (L : Finset XY)
    (k : ℕ) (hk : 2 ≤ k) (rich : ∀ p ∈ S, k ≤ (L.filter (graphInc p)).card) :
    (S.card : ℝ) ≤ 10^6/(k : ℝ)^3 * (L.card : ℝ)^2 + 10^6/k * L.card := by
  classical
  let s := S.card
  let m := L.card
  let a := 4*s/k+1
  let j := Nat.log 2 a + 1
  have kp : 0 < k := by omega
  have low : a < 2^j := Nat.lt_pow_succ_log_self (by decide) a
  have high : 2^j ≤ 2*a := by
    dsimp [j]
    rw [pow_succ]
    have ha : a ≠ 0 := Nat.succ_ne_zero _
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 ha)
  have jl : 4*s ≤ k*2^j := by
    have e := Nat.lt_mul_div_succ (4*s) kp
    exact e.le.trans (Nat.mul_le_mul_left k low.le)
  have jh : 2^j*k ≤ 8*s+2*k := by
    have e := Nat.div_mul_le_self (4*s) k
    dsimp [a] at high
    nlinarith only [Nat.mul_le_mul_right k high,e]
  obtain ⟨P,hP,deg,part⟩ := plane_partition bu S j
  let d := P.totalDegree
  let O := S.filter fun x ↦ eval x P ≠ 0
  let Z := S.filter fun x ↦ eval x P = 0
  have out := plane_cellular_points S L k j P part rich jl
  have wall := planar_wall_points P hP Z L k (fun x hx ↦ (mem_filter.mp hx).2)
    (fun x hx ↦ rich x (mem_filter.mp hx).1)
  have sum : Z.card + O.card = s := card_filter_add_card_filter_not ..
  change 4*k*O.card ≤ 4*m*(d+1)+k*s at out
  change k*Z.card ≤ Z.card+2*d*m at wall
  have inc : k*s ≤ 12*(d+1)*m := by
    nlinarith only [out,wall,congrArg (fun x ↦ k*x) sum,Nat.mul_le_mul_right s hk,
      sum,show 0 ≤ O.card by omega,show 0 ≤ m by omega]
  have d1 : d+1 ≤ 13*2^(j/2) := by
    change d ≤ _ at deg
    have one : 0 < 2^(j/2) := by positivity
    omega
  have dy : (2^(j/2))^2 ≤ 2^j := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sq : (d+1)^2*k ≤ 169*(8*s+2*k) := by
    have x := Nat.pow_le_pow_left d1 2
    nlinarith only [Nat.mul_le_mul_right k x,Nat.mul_le_mul_right (169*k) dy,jh]
  have finalN : s^2*k^3 ≤ 24336*m^2*(8*s+2*k) := by
    have x := Nat.pow_le_pow_left inc 2
    nlinarith only [Nat.mul_le_mul_right k x,Nat.mul_le_mul_right (144*m^2) sq]
  change (s : ℝ) ≤ _
  have kr : (0 : ℝ) < k := by exact_mod_cast kp
  have f : (s : ℝ)^2*k^3 ≤ 24336*(m : ℝ)^2*(8*s+2*k) := by exact_mod_cast finalN
  by_cases hs : s = 0
  · rw [hs,Nat.cast_zero]; positivity
  have sp : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  by_cases h : k ≤ s
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos kr 3)]
    apply le_of_mul_le_mul_left (a := (s : ℝ)) _ sp
    have hr : (k : ℝ) ≤ s := by exact_mod_cast h
    nlinarith only [f,mul_le_mul_of_nonneg_right hr (show 0 ≤ 48672*(m : ℝ)^2 by positivity),
      show 0 ≤ (m : ℝ)^2*s by positivity]
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ kr]
    have hr : (s : ℝ) ≤ k := by exact_mod_cast (by omega : s ≤ k)
    have q : ((s : ℝ)*k)^2 ≤ (10^6*(m : ℝ))^2 := by
      apply le_of_mul_le_mul_right (a := (k : ℝ)) _ kr
      nlinarith only [f,mul_le_mul_of_nonneg_right hr (show 0 ≤ 194688*(m : ℝ)^2 by positivity),
        show 0 ≤ (m : ℝ)^2*k by positivity]
    exact le_of_sq_le_sq q (by positivity)
theorem szemeredi_trotter_of_borsuk_ulam (bu : ∀ m, OddZero m) : SzemerediTrotter := by
  classical
  refine ⟨10^6,by norm_num,?_⟩
  intro L S k hk rich
  let f (p : XY) : Coord₂ := ![p.1,p.2]
  have inj : Function.Injective f := fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)
  have h := planar_rich_bound bu (S.image f) L k hk (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact rich p hp)
  simpa only [card_image_iff.mpr inj.injOn] using h
end OMA
section
open Finset
open scoped Pointwise
namespace GridSimplex
variable {n N : ℕ} {s : Finset (Fin n → ℤ)}
noncomputable def grid (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
@[simp]
theorem mem_grid {v : Fin n → ℤ} :
    v ∈ grid n N ↔ ∀ i, -(N : ℤ) ≤ v i ∧ v i ≤ (N : ℤ) := by
  simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc]
theorem neg_mem_grid {v : Fin n → ℤ} (hv : v ∈ grid n N) : -v ∈ grid n N := by
  rw [mem_grid] at hv ⊢
  intro i
  have := hv i
  simp only [Pi.neg_apply]
  omega
theorem zero_mem_grid : (0 : Fin n → ℤ) ∈ grid n N := by simp
def IsBoundary (N : ℕ) (v : Fin n → ℤ) : Prop := ∃ i, v i = (N : ℤ) ∨ v i = -(N : ℤ)
abbrev Label (n : ℕ) := Fin n × Bool
def negLabel (p : Label n) : Label n := (p.1, !p.2)
@[simp]
theorem negLabel_negLabel (p : Label n) : negLabel (negLabel p) = p := by
  simp [negLabel]
@[simp]
theorem negLabel_fst (p : Label n) : (negLabel p).1 = p.1 := rfl
theorem mem_image_negLabel {t : Finset (Label n)} {p : Label n} :
    p ∈ t.image negLabel ↔ negLabel p ∈ t := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    rwa [negLabel_negLabel]
  · intro h
    exact Finset.mem_image.2 ⟨negLabel p, h, negLabel_negLabel p⟩
structure IsSimplex (N : ℕ) (s : Finset (Fin n → ℤ)) : Prop where
  nonempty : s.Nonempty
  subset_grid : s ⊆ grid n N
  chain : IsChain (· ≤ ·) (s : Set (Fin n → ℤ))
  sub_le_one : ∀ x ∈ s, ∀ y ∈ s, ∀ i, y i - x i ≤ 1
theorem IsSimplex.not_lt_zero_of_pos (hs : IsSimplex N s) {x y : Fin n → ℤ} (hx : x ∈ s)
    (hy : y ∈ s) {i : Fin n} (hxi : 0 < x i) : ¬ y i < 0 := by
  intro hyi
  have h := hs.sub_le_one y hy x hx i
  omega
theorem IsSimplex.subset {t : Finset (Fin n → ℤ)} (hs : IsSimplex N s) (hts : t ⊆ s)
    (ht : t.Nonempty) : IsSimplex N t where
  nonempty := ht
  subset_grid := hts.trans hs.subset_grid
  chain := hs.chain.mono (by exact_mod_cast hts)
  sub_le_one x hx y hy i := hs.sub_le_one x (hts hx) y (hts hy) i
theorem isSimplex_singleton {v : Fin n → ℤ} (hv : v ∈ grid n N) :
    IsSimplex N ({v} : Finset (Fin n → ℤ)) where
  nonempty := Finset.singleton_nonempty v
  subset_grid := Finset.singleton_subset_iff.2 hv
  chain := by
    rintro x hx y hy hne
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hne
  sub_le_one := by
    intro x hx y hy i
    rw [Finset.mem_singleton] at hx hy
    subst hx
    subst hy
    omega
def signs (s : Finset (Fin n → ℤ)) : Finset (Label n) :=
  Finset.univ.filter fun p => ∃ x ∈ s, if p.2 then 0 < x p.1 else x p.1 < 0
@[simp]
theorem mem_signs_true {i : Fin n} : (i, true) ∈ signs s ↔ ∃ x ∈ s, 0 < x i := by
  simp [signs]
@[simp]
theorem mem_signs_false {i : Fin n} : (i, false) ∈ signs s ↔ ∃ x ∈ s, x i < 0 := by
  simp [signs]
def directions (s : Finset (Fin n → ℤ)) : Finset (Fin n) := (signs s).image Prod.fst
@[simp]
theorem mem_directions {i : Fin n} : i ∈ directions s ↔ ∃ x ∈ s, x i ≠ 0 := by
  simp only [directions, Finset.mem_image, Prod.exists, exists_and_right]
  simp only [Bool.exists_bool, mem_signs_false, mem_signs_true,
    exists_eq_right]
  grind
theorem signs_subset {t : Finset (Fin n → ℤ)} (hts : t ⊆ s) : signs t ⊆ signs s := by
  intro p hp
  simp only [signs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.imp fun x hx => ⟨hts hx.1, hx.2⟩
theorem IsSimplex.not_mem_signs_negLabel (hs : IsSimplex N s) {p : Label n}
    (hp : p ∈ signs s) : negLabel p ∉ signs s := by
  obtain ⟨i, b⟩ := p
  cases b
  · intro hq
    obtain ⟨x, hx, hxi⟩ := mem_signs_false.1 hp
    obtain ⟨y, hy, hyi⟩ := mem_signs_true.1 hq
    exact hs.not_lt_zero_of_pos hy hx hyi hxi
  · intro hq
    obtain ⟨x, hx, hxi⟩ := mem_signs_true.1 hp
    obtain ⟨y, hy, hyi⟩ := mem_signs_false.1 hq
    exact hs.not_lt_zero_of_pos hx hy hxi hyi
theorem IsSimplex.card_signs (hs : IsSimplex N s) :
    (signs s).card = (directions s).card := by
  refine (Finset.card_image_of_injOn ?_).symm
  rintro ⟨i, b⟩ hp ⟨j, c⟩ hq hij
  simp only at hij
  subst hij
  cases b <;> cases c
  · rfl
  · exact absurd hq (hs.not_mem_signs_negLabel hp)
  · exact absurd hq (hs.not_mem_signs_negLabel hp)
  · rfl
@[simp]
theorem signs_singleton_zero : signs ({0} : Finset (Fin n → ℤ)) = ∅ := by
  ext p
  obtain ⟨i, c⟩ := p
  cases c
  · simp [mem_signs_false]
  · simp [mem_signs_true]
@[simp]
theorem directions_singleton_zero : directions ({0} : Finset (Fin n → ℤ)) = ∅ := by
  rw [directions, signs_singleton_zero, Finset.image_empty]
theorem eq_singleton_zero (hs : IsSimplex N s) (h1 : s.card = 1)
    (hd : (directions s).card = 0) : s = {0} := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
  have hx : x = 0 := by
    ext i
    by_contra h
    have := mem_directions.mpr ⟨x, Finset.mem_singleton_self _, h⟩
    simp [Finset.card_eq_zero.mp hd] at this
  simp [hx]
theorem IsSimplex.neg (hs : IsSimplex N s) : IsSimplex N (-s) where
  nonempty := hs.nonempty.neg
  subset_grid := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
    exact neg_mem_grid (hs.subset_grid hy)
  chain := by
    rintro x hx y hy hne
    obtain ⟨vx, hvx, rfl⟩ := Finset.mem_neg.mp hx
    obtain ⟨vy, hvy, rfl⟩ := Finset.mem_neg.mp hy
    exact (hs.chain hvx hvy (ne_of_apply_ne Neg.neg hne)).symm.imp neg_le_neg neg_le_neg
  sub_le_one := by
    intro x hx y hy i
    obtain ⟨vx, hvx, rfl⟩ := Finset.mem_neg.mp hx
    obtain ⟨vy, hvy, rfl⟩ := Finset.mem_neg.mp hy
    simpa only [Pi.neg_apply, neg_sub_neg] using hs.sub_le_one vy hvy vx hvx i
theorem mem_signs_neg {p : Label n} : p ∈ signs (-s) ↔ negLabel p ∈ signs s := by
  rcases p with ⟨i, b⟩
  cases b <;> simp only [signs, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.false_eq_true, reduceIte, negLabel, Bool.not_false, Bool.not_true,
    Finset.mem_neg] <;>
    constructor <;> rintro ⟨x, hx, h⟩
  all_goals
    first
    | obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, by simpa using h⟩
    | exact ⟨-x, ⟨x, hx, rfl⟩, by simpa using h⟩
theorem signs_neg (s : Finset (Fin n → ℤ)) : signs (-s) = (signs s).image negLabel := by
  ext p
  rw [mem_signs_neg, mem_image_negLabel]
theorem directions_neg (s : Finset (Fin n → ℤ)) : directions (-s) = directions s := by
  rw [directions, directions, signs_neg, Finset.image_image]
  exact Finset.image_congr fun p _ => negLabel_fst p
theorem exists_isLeast_of_isChain {t : Finset (Fin n → ℤ)} (ht : t.Nonempty)
    (hc : IsChain (· ≤ ·) (t : Set (Fin n → ℤ))) : ∃ a ∈ t, ∀ x ∈ t, a ≤ x := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_minimal ht
  exact ⟨a, ha, fun x hx => (hc.total ha hx).elim id (hmin hx)⟩
theorem exists_isGreatest_of_isChain {t : Finset (Fin n → ℤ)} (ht : t.Nonempty)
    (hc : IsChain (· ≤ ·) (t : Set (Fin n → ℤ))) : ∃ b ∈ t, ∀ x ∈ t, x ≤ b := by
  obtain ⟨b, hb, hmax⟩ := Finset.exists_maximal ht
  exact ⟨b, hb, fun x hx => (hc.total hx hb).elim id (hmax hx)⟩
theorem IsSimplex.exists_bot (hs : IsSimplex N s) : ∃ a ∈ s, ∀ x ∈ s, a ≤ x :=
  exists_isLeast_of_isChain hs.nonempty hs.chain
theorem IsSimplex.exists_top (hs : IsSimplex N s) : ∃ b ∈ s, ∀ x ∈ s, x ≤ b :=
  exists_isGreatest_of_isChain hs.nonempty hs.chain
theorem mem_grid_of_le_of_le {u w v : Fin n → ℤ} (hu : u ∈ grid n N) (hv : v ∈ grid n N)
    (huw : u ≤ w) (hwv : w ≤ v) : w ∈ grid n N := by
  rw [mem_grid] at hu hv ⊢
  intro i
  have h1 := hu i
  have h2 := hv i
  have h3 : u i ≤ w i := Pi.le_def.1 huw i
  have h4 : w i ≤ v i := Pi.le_def.1 hwv i
  omega
theorem IsSimplex.eq_or_eq_add_one (hs : IsSimplex N s) {a x : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ y ∈ s, a ≤ y) (hx : x ∈ s) (i : Fin n) : x i = a i ∨ x i = a i + 1 := by
  have h1 : a i ≤ x i := hbot x hx i
  have h2 : x i - a i ≤ 1 := hs.sub_le_one a ha x hx i
  omega
def step (a x : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => a i < x i
@[simp]
theorem mem_step {a x : Fin n → ℤ} {i : Fin n} : i ∈ step a x ↔ a i < x i := by
  simp [step]
theorem step_subset_step {a x y : Fin n → ℤ} (hxy : x ≤ y) : step a x ⊆ step a y := by
  intro i hi
  rw [mem_step] at hi ⊢
  exact lt_of_lt_of_le hi (hxy i)
theorem step_subset_step_base {a w x : Fin n → ℤ} (hwa : w ≤ a) : step a x ⊆ step w x := by
  intro i hi
  rw [mem_step] at hi ⊢
  exact lt_of_le_of_lt (Pi.le_def.1 hwa i) hi
theorem IsSimplex.step_ssubset (hs : IsSimplex N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) (hne : x ≠ y) :
    step a x ⊂ step a y := by
  refine ⟨step_subset_step hxy, fun hsub => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.1 hne
  have hlt : x j < y j := lt_of_le_of_ne (hxy j) hj
  have hax : a j ≤ x j := hbot x hx j
  have hxj : x j = a j := by
    rcases hs.eq_or_eq_add_one ha hbot hy j with h | h <;> omega
  have h1 : j ∉ step a x := by simp [hxj]
  have h2 : j ∈ step a y := by rw [mem_step, ← hxj]; exact hlt
  exact h1 (hsub h2)
theorem step_subset_directions {a x : Fin n → ℤ} (ha : a ∈ s) (hx : x ∈ s) :
    step a x ⊆ directions s := by
  intro i hi
  rw [mem_step] at hi
  rw [mem_directions]
  rcases lt_trichotomy (a i) 0 with h | h | h
  · exact ⟨a, ha, by omega⟩
  · exact ⟨x, hx, by omega⟩
  · exact ⟨a, ha, by omega⟩
theorem IsSimplex.eq_add_ite (hs : IsSimplex N s) {a x : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ y ∈ s, a ≤ y) (hx : x ∈ s) (j : Fin n) :
    x j = a j + (if j ∈ step a x then 1 else 0) := by
  rcases hs.eq_or_eq_add_one ha hbot hx j with h | h
  · rw [if_neg (by simp [h]), h, add_zero]
  · rw [if_pos (by simp [h]), h]
def rank (a x : Fin n → ℤ) : ℕ := (step a x).card
theorem IsSimplex.rank_lt_rank (hs : IsSimplex N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
    rank a x < rank a y :=
  Finset.card_lt_card (hs.step_ssubset ha hbot hx hy hxy.le hxy.ne)
theorem IsSimplex.injOn_rank (hs : IsSimplex N s) {a : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) : Set.InjOn (rank a) s := by
  intro x hx y hy hxy
  by_contra hne
  rcases hs.chain hx hy hne with h | h
  · exact absurd hxy (hs.rank_lt_rank ha hbot hx hy (lt_of_le_of_ne h hne)).ne
  · exact absurd hxy.symm
      (hs.rank_lt_rank ha hbot hy hx (lt_of_le_of_ne h (Ne.symm hne))).ne
theorem IsSimplex.lt_of_rank_lt (hs : IsSimplex N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (h : rank a x < rank a y) :
    x < y := by
  rcases eq_or_ne x y with rfl | hne
  · exact absurd h (lt_irrefl _)
  rcases hs.chain hx hy hne with hle | hle
  · exact lt_of_le_of_ne hle hne
  · exact absurd (hs.rank_lt_rank ha hbot hy hx (lt_of_le_of_ne hle (Ne.symm hne)))
      (by omega)
theorem IsSimplex.card_le_card_step_succ (hs : IsSimplex N s) {a b : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b) :
    s.card ≤ (step a b).card + 1 := by
  have himg : s.image (rank a) ⊆ Finset.range ((step a b).card + 1) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (step_subset_step (htop x hx))))
  calc s.card = (s.image (rank a)).card :=
        (Finset.card_image_of_injOn (hs.injOn_rank ha hbot)).symm
    _ ≤ (Finset.range ((step a b).card + 1)).card := Finset.card_le_card himg
    _ = (step a b).card + 1 := Finset.card_range _
theorem IsSimplex.card_le_card_directions_succ (hs : IsSimplex N s) :
    s.card ≤ (directions s).card + 1 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  exact (hs.card_le_card_step_succ ha hbot htop).trans
    (Nat.succ_le_succ (Finset.card_le_card (step_subset_directions ha hb)))
theorem IsSimplex.card_eq_card_step_succ (hs : IsSimplex N s) {a b : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card + 1) : s.card = (step a b).card + 1 := by
  have h1 := hs.card_le_card_step_succ ha hbot htop
  have h2 : (step a b).card ≤ (directions s).card :=
    Finset.card_le_card (step_subset_directions ha hb)
  omega
theorem IsSimplex.image_rank (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) :
    s.image (rank a) = Finset.range ((step a b).card + 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (step_subset_step (htop x hx))))
  · rw [Finset.card_range, Finset.card_image_of_injOn (hs.injOn_rank ha hbot), hcard]
theorem IsSimplex.exists_rank_eq (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) {r : ℕ} (hr : r ≤ (step a b).card) :
    ∃ z ∈ s, rank a z = r := by
  have hmem : r ∈ s.image (rank a) := by
    rw [hs.image_rank ha hbot htop hcard]
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hr)
  obtain ⟨z, hz, hzr⟩ := Finset.mem_image.1 hmem
  exact ⟨z, hz, hzr⟩
theorem IsSimplex.rank_eq_succ (hs : IsSimplex N s) {a b x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) : rank a y = rank a x + 1 := by
  have hlt : rank a x < rank a y := hs.rank_lt_rank ha hbot hx hy hxy
  by_contra hne
  have hle : rank a x + 1 ≤ (step a b).card := by
    have hy' : rank a y ≤ (step a b).card :=
      Finset.card_le_card (step_subset_step (htop y hy))
    omega
  obtain ⟨z, hz, hzr⟩ := hs.exists_rank_eq ha hbot htop hcard hle
  exact hcons z hz ⟨hs.lt_of_rank_lt ha hbot hx hz (by omega),
    hs.lt_of_rank_lt ha hbot hz hy (by omega)⟩
theorem IsSimplex.exists_step_eq_insert (hs : IsSimplex N s) {a b x y : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    ∃ i ∉ step a x, step a y = insert i (step a x) := by
  have hsub : step a x ⊆ step a y := step_subset_step hxy.le
  have hcards : (step a x).card + 1 = (step a y).card :=
    (hs.rank_eq_succ ha hbot htop hcard hx hy hxy hcons).symm
  obtain ⟨i, hi, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hsub, hcards⟩
  exact ⟨i, hi, hins.symm⟩
theorem IsSimplex.exists_eq_add_single (hs : IsSimplex N s) {a b x y : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    ∃ i, x i + 1 = y i ∧ ∀ j, j ≠ i → x j = y j := by
  obtain ⟨i, hi, hstep⟩ := hs.exists_step_eq_insert ha hbot htop hcard hx hy hxy hcons
  refine ⟨i, ?_, ?_⟩
  · rw [hs.eq_add_ite ha hbot hx i, hs.eq_add_ite ha hbot hy i, hstep]
    simp [hi]
  · intro j hj
    rw [hs.eq_add_ite ha hbot hx j, hs.eq_add_ite ha hbot hy j, hstep]
    simp [Finset.mem_insert, hj]
theorem IsSimplex.insert_vertex (hs : IsSimplex N s) {w : Fin n → ℤ} (hw : w ∈ grid n N)
    (hcomp : ∀ z ∈ s, w ≤ z ∨ z ≤ w)
    (hspan : ∀ z ∈ s, ∀ i, z i - w i ≤ 1 ∧ w i - z i ≤ 1) :
    IsSimplex N (insert w s) where
  nonempty := Finset.insert_nonempty _ _
  subset_grid := Finset.insert_subset_iff.mpr ⟨hw, hs.subset_grid⟩
  chain := by
    rw [Finset.coe_insert]
    exact hs.chain.insert (fun z hz _ => hcomp z hz)
  sub_le_one := by
    intro x hx y hy i
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · omega
    · exact (hspan y hy i).1
    · exact (hspan x hx i).2
    · exact hs.sub_le_one x hx y hy i
theorem bounds_of_insert {w a b : Fin n → ℤ}
    (hchain : IsChain (· ≤ ·) ((insert w s : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))
    (hws : w ∉ s) (ha : a ∈ s) (hb : b ∈ s) (h1 : ¬ w < a) (h2 : ¬ b < w) :
    a ≤ w ∧ w ≤ b := by
  have hc (z) (hz : z ∈ s) : z < w ∨ w < z := by
    have hne : z ≠ w := fun h => hws (h ▸ hz)
    exact (hchain (Finset.mem_insert_of_mem hz) (Finset.mem_insert_self _ _) hne).imp
      (fun h => lt_of_le_of_ne h hne) (fun h => lt_of_le_of_ne h hne.symm)
  exact ⟨((hc a ha).resolve_right h1).le, ((hc b hb).resolve_left h2).le⟩
set_option maxHeartbeats 1600000 in
theorem IsSimplex.exists_eq_top_add_single {w a b : Fin n → ℤ}
    (ht : IsSimplex N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hbw : b < w)
    (hcard : (insert w s).card = (step a w).card + 1) :
    ∃ i, b i + 1 = w i ∧ ∀ j, j ≠ i → b j = w j := by
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans (hbot b hb) hbw.le
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ w := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans (htop z hzs) hbw.le
  refine ht.exists_eq_add_single (Finset.mem_insert_of_mem ha) hbot' htop' hcard
    (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hbw ?_
  rintro z hz ⟨hbz, hzw⟩
  rcases Finset.mem_insert.1 hz with rfl | hzs
  · exact absurd hzw (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le hbz (htop z hzs)) (lt_irrefl b)
set_option maxHeartbeats 1600000 in
theorem IsSimplex.exists_eq_add_single_bot {w a b : Fin n → ℤ}
    (ht : IsSimplex N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) (hwa : w < a)
    (hcard : (insert w s).card = (step w b).card + 1) :
    ∃ i, w i + 1 = a i ∧ ∀ j, j ≠ i → w j = a j := by
  have hbot' : ∀ z ∈ insert w s, w ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hwa (hbot z hzs))
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans hwa.le (htop a ha)
    · exact htop z hzs
  refine ht.exists_eq_add_single (Finset.mem_insert_self _ _) hbot' htop' hcard
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha) hwa ?_
  rintro z hz ⟨hwz, hza⟩
  rcases Finset.mem_insert.1 hz with rfl | hzs
  · exact absurd hwz (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le hza (hbot z hzs)) (lt_irrefl z)
theorem IsSimplex.const_of_insert_bot {w a : Fin n → ℤ} {p : Fin n}
    (ht : IsSimplex N (insert w s)) (hbot : ∀ z ∈ s, a ≤ z)
    (hwp : w p + 1 = a p) : ∀ z ∈ s, z p = a p := by
  intro z hz
  have h1 : z p - w p ≤ 1 :=
    ht.sub_le_one w (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) p
  have h2 : a p ≤ z p := Pi.le_def.1 (hbot z hz) p
  omega
theorem IsSimplex.const_of_insert_top {w b : Fin n → ℤ} {p : Fin n}
    (ht : IsSimplex N (insert w s)) (htop : ∀ z ∈ s, z ≤ b)
    (hwp : b p + 1 = w p) : ∀ z ∈ s, z p = b p := by
  intro z hz
  have h1 : w p - z p ≤ 1 :=
    ht.sub_le_one z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_self _ _) p
  have h2 : z p ≤ b p := Pi.le_def.1 (htop z hz) p
  omega
def raise (x : Fin n → ℤ) (p : Fin n) : Fin n → ℤ := Function.update x p (x p + 1)
def lower (x : Fin n → ℤ) (p : Fin n) : Fin n → ℤ := Function.update x p (x p - 1)
@[simp]
theorem raise_apply_self (x : Fin n → ℤ) (p : Fin n) : raise x p p = x p + 1 := by
  simp [raise]
@[simp]
theorem raise_apply_of_ne (x : Fin n → ℤ) {p j : Fin n} (h : j ≠ p) : raise x p j = x j := by
  simp [raise, h]
@[simp]
theorem lower_apply_self (x : Fin n → ℤ) (p : Fin n) : lower x p p = x p - 1 := by
  simp [lower]
@[simp]
theorem lower_apply_of_ne (x : Fin n → ℤ) {p j : Fin n} (h : j ≠ p) : lower x p j = x j := by
  simp [lower, h]
theorem le_raise (x : Fin n → ℤ) (p : Fin n) : x ≤ raise x p := by
  refine Pi.le_def.2 fun j => ?_
  rcases eq_or_ne j p with rfl | h
  · simp
  · simp [h]
theorem raise_ne_raise {x : Fin n → ℤ} {p q : Fin n} (h : p ≠ q) : raise x p ≠ raise x q :=
  fun hcon => by simpa [h, raise_apply_of_ne x h] using congrFun hcon p
def IsExtremal (N : ℕ) (s : Finset (Fin n → ℤ)) : Prop :=
  ∃ c, (∀ z ∈ s, z c = (N : ℤ)) ∨ ∀ z ∈ s, z c = -(N : ℤ)
theorem IsExtremal.neg (h : IsExtremal N s) : IsExtremal N (-s) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rcases hc with hc | hc
  · refine Or.inr fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hz
    simp [hc y hy]
  · refine Or.inl fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hz
    simp [hc y hy]
theorem IsExtremal.neg_ne (h : IsExtremal N s) (hs : s.Nonempty) (hN : 0 < N) : -s ≠ s := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨z, hz⟩ := hs
  intro hcon
  have hmem : -z ∈ s := hcon ▸ Finset.mem_neg.2 ⟨z, hz, rfl⟩
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  rcases hc with hc | hc
  · have h1 := hc z hz
    have h2 := hc (-z) hmem
    simp only [Pi.neg_apply] at h2
    omega
  · have h1 := hc z hz
    have h2 := hc (-z) hmem
    simp only [Pi.neg_apply] at h2
    omega
set_option maxHeartbeats 1600000 in
theorem IsSimplex.insert_between (hs : IsSimplex N s) {x y w : Fin n → ℤ} (hx : x ∈ s)
    (hy : y ∈ s) (hxw : x ≤ w) (hwy : w ≤ y) (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    IsSimplex N (insert w s) := by
  refine hs.insert_vertex
    (mem_grid_of_le_of_le (hs.subset_grid hx) (hs.subset_grid hy) hxw hwy) ?_ ?_
  · intro z hz
    rcases eq_or_ne z x with rfl | hzx
    · exact Or.inr hxw
    rcases hs.chain hz hx hzx with h | h
    · exact Or.inr (h.trans hxw)
    · have hxz : x < z := lt_of_le_of_ne h (Ne.symm hzx)
      rcases eq_or_ne z y with rfl | hzy
      · exact Or.inl hwy
      rcases hs.chain hz hy hzy with h' | h'
      · exact absurd ⟨hxz, lt_of_le_of_ne h' hzy⟩ (hcons z hz)
      · exact Or.inl (hwy.trans h')
  · intro z hz i
    refine ⟨?_, ?_⟩
    · have h1 : x i ≤ w i := Pi.le_def.1 hxw i
      have h2 : z i - x i ≤ 1 := hs.sub_le_one x hx z hz i
      omega
    · have h1 : w i ≤ y i := Pi.le_def.1 hwy i
      have h2 : y i - z i ≤ 1 := hs.sub_le_one z hz y hy i
      omega
set_option maxHeartbeats 1600000 in
theorem IsSimplex.insert_lower (hs : IsSimplex N s) {a : Fin n → ℤ} {p : Fin n} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hconst : ∀ z ∈ s, z p = a p) (hgrid : -(N : ℤ) ≤ a p - 1) :
    IsSimplex N (insert (lower a p) s) := by
  refine hs.insert_vertex ?_ ?_ ?_
  · rw [mem_grid]
    intro i
    have hai := mem_grid.1 (hs.subset_grid ha) i
    rcases eq_or_ne i p with rfl | hne
    · rw [lower_apply_self]; omega
    · rw [lower_apply_of_ne _ hne]; omega
  · intro z hz
    refine Or.inl (Pi.le_def.2 fun i => ?_)
    have h1 : a i ≤ z i := Pi.le_def.1 (hbot z hz) i
    rcases eq_or_ne i p with rfl | hne
    · rw [lower_apply_self]; omega
    · rw [lower_apply_of_ne _ hne]; omega
  · intro z hz i
    have h1 : a i ≤ z i := Pi.le_def.1 (hbot z hz) i
    have h2 : z i - a i ≤ 1 := hs.sub_le_one a ha z hz i
    rcases eq_or_ne i p with rfl | hne
    · have h3 := hconst z hz
      rw [lower_apply_self]; omega
    · rw [lower_apply_of_ne _ hne]; omega
set_option maxHeartbeats 1600000 in
theorem IsSimplex.insert_raise (hs : IsSimplex N s) {b : Fin n → ℤ} {p : Fin n} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hconst : ∀ z ∈ s, z p = b p) (hgrid : b p + 1 ≤ (N : ℤ)) :
    IsSimplex N (insert (raise b p) s) := by
  refine hs.insert_vertex ?_ ?_ ?_
  · rw [mem_grid]
    intro i
    have hbi := mem_grid.1 (hs.subset_grid hb) i
    rcases eq_or_ne i p with rfl | hne
    · rw [raise_apply_self]; omega
    · rw [raise_apply_of_ne _ hne]; omega
  · intro z hz
    refine Or.inr (Pi.le_def.2 fun i => ?_)
    have h1 : z i ≤ b i := Pi.le_def.1 (htop z hz) i
    rcases eq_or_ne i p with rfl | hne
    · rw [raise_apply_self]; omega
    · rw [raise_apply_of_ne _ hne]; omega
  · intro z hz i
    have h1 : z i ≤ b i := Pi.le_def.1 (htop z hz) i
    have h2 : b i - z i ≤ 1 := hs.sub_le_one z hz b hb i
    rcases eq_or_ne i p with rfl | hne
    · have h3 := hconst z hz
      rw [raise_apply_self]; omega
    · rw [raise_apply_of_ne _ hne]; omega
theorem signs_insert_subset {w : Fin n → ℤ}
    (h : ∀ i, (0 < w i → ∃ z ∈ s, 0 < z i) ∧ (w i < 0 → ∃ z ∈ s, z i < 0)) :
    signs (insert w s) ⊆ signs s := by
  rintro ⟨i, c⟩ hp
  cases c
  · obtain ⟨x, hx, hxi⟩ := mem_signs_false.1 hp
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact mem_signs_false.2 ((h i).2 hxi)
    · exact mem_signs_false.2 ⟨x, hxs, hxi⟩
  · obtain ⟨x, hx, hxi⟩ := mem_signs_true.1 hp
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact mem_signs_true.2 ((h i).1 hxi)
    · exact mem_signs_true.2 ⟨x, hxs, hxi⟩
theorem signs_insert_subset_of_between {x y w : Fin n → ℤ} (hx : x ∈ s) (hy : y ∈ s)
    (hxw : x ≤ w) (hwy : w ≤ y) : signs (insert w s) ⊆ signs s :=
  signs_insert_subset fun i =>
    ⟨fun hpos => ⟨y, hy, lt_of_lt_of_le hpos (Pi.le_def.1 hwy i)⟩,
      fun hneg => ⟨x, hx, lt_of_le_of_lt (Pi.le_def.1 hxw i) hneg⟩⟩
theorem signs_insert_lower_subset {a : Fin n → ℤ} {p : Fin n} (ha : a ∈ s)
    (hconst : ∀ z ∈ s, z p = a p) (hne : a p ≠ 0) :
    signs (insert (lower a p) s) ⊆ signs s := by
  refine signs_insert_subset fun i => ?_
  rcases eq_or_ne i p with rfl | hne'
  · rw [lower_apply_self]
    exact ⟨fun h => ⟨a, ha, by omega⟩, fun h => ⟨a, ha, by omega⟩⟩
  · rw [lower_apply_of_ne _ hne']
    exact ⟨fun h => ⟨a, ha, h⟩, fun h => ⟨a, ha, h⟩⟩
theorem signs_insert_raise_subset {b : Fin n → ℤ} {p : Fin n} (hb : b ∈ s)
    (hconst : ∀ z ∈ s, z p = b p) (hne : b p ≠ 0) :
    signs (insert (raise b p) s) ⊆ signs s := by
  refine signs_insert_subset fun i => ?_
  rcases eq_or_ne i p with rfl | hne'
  · rw [raise_apply_self]
    exact ⟨fun h => ⟨b, hb, by omega⟩, fun h => ⟨b, hb, by omega⟩⟩
  · rw [raise_apply_of_ne _ hne']
    exact ⟨fun h => ⟨b, hb, h⟩, fun h => ⟨b, hb, h⟩⟩
theorem const_of_not_mem_step {a b : Fin n → ℤ} (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) {p : Fin n} (hp : p ∉ step a b) : ∀ z ∈ s, z p = a p := by
  intro z hz
  have h1 : a p ≤ z p := Pi.le_def.1 (hbot z hz) p
  have h2 : z p ≤ b p := Pi.le_def.1 (htop z hz) p
  have h3 : ¬ a p < b p := by simpa [mem_step] using hp
  omega
set_option maxHeartbeats 1600000 in
theorem IsSimplex.not_lt_of_insert {w a b : Fin n → ℤ} (ht : IsSimplex N (insert w s))
    (ha : a ∈ s) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : (directions (insert w s)).card ≤ (step a b).card) : ¬ w < a := by
  intro hwa
  obtain ⟨p, hp⟩ : ∃ p, w p < a p := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hwa.ne
    exact ⟨p, lt_of_le_of_ne (Pi.le_def.1 hwa.le p) hp⟩
  have hab : a p ≤ b p := Pi.le_def.1 (htop a ha) p
  by_cases hmem : p ∈ step a b
  · rw [mem_step] at hmem
    have := ht.sub_le_one w (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) p
    omega
  · have hsub : step a b ⊆ step w b := step_subset_step_base hwa.le
    have hpw : p ∈ step w b := mem_step.2 (by omega)
    have h1 : (step w b).card ≤ (directions (insert w s)).card :=
      Finset.card_le_card (step_subset_directions (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hb))
    have h2 := Finset.card_lt_card (ssubset_iff_of_subset hsub |>.2 ⟨p, hpw, hmem⟩)
    omega
set_option maxHeartbeats 1600000 in
theorem IsSimplex.not_gt_of_insert {w a b : Fin n → ℤ} (ht : IsSimplex N (insert w s))
    (ha : a ∈ s) (hb : b ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (hcard : (directions (insert w s)).card ≤ (step a b).card) : ¬ b < w := by
  intro hbw
  obtain ⟨p, hp⟩ : ∃ p, b p < w p := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hbw.ne
    exact ⟨p, lt_of_le_of_ne (Pi.le_def.1 hbw.le p) hp⟩
  have hab : a p ≤ b p := Pi.le_def.1 (hbot b hb) p
  by_cases hmem : p ∈ step a b
  · rw [mem_step] at hmem
    have := ht.sub_le_one a (Finset.mem_insert_of_mem ha) w (Finset.mem_insert_self _ _) p
    omega
  · have hsub : step a b ⊆ step a w := step_subset_step hbw.le
    have hpw : p ∈ step a w := mem_step.2 (by omega)
    have h1 : (step a w).card ≤ (directions (insert w s)).card :=
      Finset.card_le_card (step_subset_directions (Finset.mem_insert_of_mem ha)
        (Finset.mem_insert_self _ _))
    have h2 := Finset.card_lt_card (ssubset_iff_of_subset hsub |>.2 ⟨p, hpw, hmem⟩)
    omega
theorem IsSimplex.not_between_of_saturated {w a b : Fin n → ℤ}
    (ht : IsSimplex N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) (hws : w ∉ s) (haw : a ≤ w) (hwb : w ≤ b)
    (hcard : s.card = (step a b).card + 1) : False := by
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact haw
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact hwb
    · exact htop z hzs
  have h := ht.card_le_card_step_succ (Finset.mem_insert_of_mem ha) hbot' htop'
  rw [Finset.card_insert_of_notMem hws] at h
  omega
open scoped Classical in
noncomputable def extensions (N : ℕ) (s : Finset (Fin n → ℤ)) (t : Finset (Label n)) :
    Finset (Fin n → ℤ) :=
  (grid n N).filter fun w => w ∉ s ∧ IsSimplex N (insert w s) ∧ signs (insert w s) ⊆ t
theorem mem_extensions {t : Finset (Label n)} {w : Fin n → ℤ} :
    w ∈ extensions N s t ↔ w ∉ s ∧ IsSimplex N (insert w s) ∧ signs (insert w s) ⊆ t := by
  classical
  rw [extensions, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1.subset_grid (Finset.mem_insert_self _ _), h⟩⟩
theorem extensions_neg {t : Finset (Label n)} :
    extensions N (-s) (t.image negLabel) = -(extensions N s t) := by
  classical
  ext w
  rw [Finset.mem_neg, mem_extensions]
  constructor
  · rintro ⟨hws, ht, hsub⟩
    refine ⟨-w, mem_extensions.mpr ⟨by simpa using hws, ?_, ?_⟩, neg_neg w⟩
    · simpa using ht.neg
    · intro p hp
      have h := hsub (x := negLabel p) ?_
      · simpa only [mem_image_negLabel, negLabel_negLabel] using h
      · have he : insert w (-s) = -(insert (-w) s) := by simp
        simpa only [he, mem_signs_neg, negLabel_negLabel] using hp
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hvs, ht, hsub⟩ := mem_extensions.mp hv
    refine ⟨by simpa using hvs, by simpa using ht.neg, ?_⟩
    intro p hp
    rw [mem_image_negLabel]
    apply hsub
    simpa only [← Finset.neg_insert, mem_signs_neg] using hp
theorem card_directions_insert_le {t : Finset (Label n)} {w : Fin n → ℤ}
    (hw : w ∈ extensions N s t) : (directions (insert w s)).card ≤ t.card := by
  obtain ⟨-, ht, hsub⟩ := mem_extensions.1 hw
  rw [← ht.card_signs]
  exact Finset.card_le_card hsub
theorem extensions_eq_empty (hs : IsSimplex N s)
    (hcard : s.card = (directions s).card + 1) : extensions N s (signs s) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hws, ht, -⟩ := mem_extensions.1 hw
  have h1 : (directions (insert w s)).card ≤ (signs s).card := card_directions_insert_le hw
  rw [hs.card_signs] at h1
  have h2 := ht.card_le_card_directions_succ
  rw [Finset.card_insert_of_notMem hws] at h2
  omega
theorem eq_zero_of_not_mem_signs {j : Fin n} (hpos : ((j, true) : Label n) ∉ signs s)
    (hneg : ((j, false) : Label n) ∉ signs s) : ∀ z ∈ s, z j = 0 := by
  intro z hz
  rcases lt_trichotomy (z j) 0 with h | h | h
  · exact absurd (mem_signs_false.2 ⟨z, hz, h⟩) hneg
  · exact h
  · exact absurd (mem_signs_true.2 ⟨z, hz, h⟩) hpos
set_option maxHeartbeats 1600000 in
theorem extensions_eq_singleton_raise (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card + 1) {b : Fin n → ℤ} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) {j : Fin n} (hpos : ((j, true) : Label n) ∉ signs s)
    (hneg : ((j, false) : Label n) ∉ signs s) :
    extensions N s (insert (j, true) (signs s)) = {raise b j} := by
  have hzero := eq_zero_of_not_mem_signs hpos hneg
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  have hbj : b j = 0 := hzero b hb
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hmem : raise b j ∈ extensions N s (insert (j, true) (signs s)) := by
    refine mem_extensions.2 ⟨?_, ?_, ?_⟩
    · intro hcon
      have h := hzero _ hcon
      rw [raise_apply_self] at h
      omega
    · refine hs.insert_raise hb htop (fun z hz => by rw [hzero z hz, hbj]) ?_
      omega
    · rintro ⟨i, d⟩ hq
      by_cases hij : i = j
      · subst hij
        cases d
        · exfalso
          obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · rw [raise_apply_self] at hzi; omega
          · rw [hzero z hzs] at hzi; omega
        · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        cases d
        · obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact mem_signs_false.2 ⟨b, hb, by rwa [raise_apply_of_ne _ hij] at hzi⟩
          · exact mem_signs_false.2 ⟨z, hzs, hzi⟩
        · obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact mem_signs_true.2 ⟨b, hb, by rwa [raise_apply_of_ne _ hij] at hzi⟩
          · exact mem_signs_true.2 ⟨z, hzs, hzi⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun w hw => ?_⟩
  obtain ⟨hws, ht, hsub⟩ := mem_extensions.1 hw
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws
  have hdle : (directions (insert w s)).card ≤ (directions s).card + 1 := by
    rw [← ht.card_signs]
    calc (signs (insert w s)).card ≤ (insert ((j, true) : Label n) (signs s)).card :=
          Finset.card_le_card hsub
      _ ≤ (signs s).card + 1 := Finset.card_insert_le _ _
      _ = (directions s).card + 1 := by rw [hs.card_signs]
  have hdge := ht.card_le_card_directions_succ
  have hdeq : (directions (insert w s)).card = (directions s).card + 1 := by omega
  have hwj : 0 < w j := by
    rcases lt_trichotomy (w j) 0 with h | h | h
    · exfalso
      have hq : ((j, false) : Label n) ∈ signs (insert w s) :=
        mem_signs_false.2 ⟨w, Finset.mem_insert_self _ _, h⟩
      rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
      · exact absurd heq (by simp)
      · exact hneg hq'
    · exfalso
      have hsub' : signs (insert w s) ⊆ signs s := by
        intro q hq
        rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
        · exfalso
          subst heq
          obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · omega
          · rw [hzero z hzs] at hzi; omega
        · exact hq'
      have hdsub : directions (insert w s) ⊆ directions s :=
        Finset.image_subset_image hsub'
      have := Finset.card_le_card hdsub
      omega
    · exact h
  have hbw : b < w := by
    have hne : b ≠ w := by
      intro hcon
      rw [← hcon] at hwj
      omega
    rcases ht.chain (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hne with h | h
    · exact lt_of_le_of_ne h hne
    · exact absurd (Pi.le_def.1 h j) (by omega)
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans (hbot b hb) hbw.le
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ w := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans (htop z hzs) hbw.le
  have hstep : (insert w s).card = (step a w).card + 1 :=
    ht.card_eq_card_step_succ (Finset.mem_insert_of_mem ha) hbot'
      (Finset.mem_insert_self _ _) htop' (by omega)
  obtain ⟨i, hi1, hi2⟩ := ht.exists_eq_top_add_single ha hbot hb htop hbw hstep
  have hij : i = j := by
    by_contra hcon
    have h := hi2 j fun hjj => hcon hjj.symm
    omega
  subst hij
  refine funext fun j' => ?_
  rcases eq_or_ne j' i with rfl | hne
  · rw [raise_apply_self]; omega
  · rw [raise_apply_of_ne _ hne]; exact (hi2 j' hne).symm
set_option maxHeartbeats 1600000 in
theorem extensions_eq_singleton_lower (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card + 1) {a : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) {j : Fin n} (hpos : ((j, true) : Label n) ∉ signs s)
    (hneg : ((j, false) : Label n) ∉ signs s) :
    extensions N s (insert (j, false) (signs s)) = {lower a j} := by
  have htop : ∀ z ∈ -s, z ≤ -a := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hz
    exact neg_le_neg (hbot y hy)
  have hr := extensions_eq_singleton_raise (j := j) hs.neg hN
    (by simpa [directions_neg] using hcard)
    (Finset.mem_neg.mpr ⟨a, ha, rfl⟩) htop
    (by simpa only [mem_signs_neg, negLabel, Bool.not_true] using hneg)
    (by simpa only [mem_signs_neg, negLabel, Bool.not_false] using hpos)
  have he : extensions N (-s) (insert (j, true) (signs (-s))) =
      -(extensions N s (insert (j, false) (signs s))) := by
    simpa [signs_neg, Finset.image_insert, negLabel] using
      extensions_neg (N := N) (s := s) (t := insert (j, false) (signs s))
  have hn := congrArg Neg.neg (he.symm.trans hr)
  have hrl : -(raise (-a) j) = lower a j := by
    ext i
    by_cases h : i = j <;> simp [raise, lower, h]
    ring
  simpa only [neg_neg, Finset.neg_singleton, hrl] using hn
theorem card_extensions_eq_one (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card + 1) {l : Label n} (hl : l ∉ signs s)
    (hl' : negLabel l ∉ signs s) : (extensions N s (insert l (signs s))).card = 1 := by
  obtain ⟨j, d⟩ := l
  have hpos : ((j, true) : Label n) ∉ signs s := by
    cases d
    · simpa [negLabel] using hl'
    · exact hl
  have hneg : ((j, false) : Label n) ∉ signs s := by
    cases d
    · exact hl
    · simpa [negLabel] using hl'
  cases d
  · obtain ⟨a, ha, hbot⟩ := hs.exists_bot
    rw [extensions_eq_singleton_lower hs hN hcard ha hbot hpos hneg, Finset.card_singleton]
  · obtain ⟨b, hb, htop⟩ := hs.exists_top
    rw [extensions_eq_singleton_raise hs hN hcard hb htop hpos hneg, Finset.card_singleton]
@[simp]
theorem rank_self (a : Fin n → ℤ) : rank a a = 0 := by
  simp [rank, step]
set_option maxHeartbeats 1600000 in
theorem card_extensions_eq_two_of_full (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card) (hfull : (step a b).card = s.card) :
    (extensions N s (signs s)).card = 2 := by
  classical
  have hrsub : s.image (rank a) ⊆ Finset.range (s.card + 1) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    rw [← hfull]
    exact Finset.card_le_card (step_subset_step (htop x hx))
  have hrcard : (s.image (rank a)).card = s.card :=
    Finset.card_image_of_injOn (hs.injOn_rank ha hbot)
  have hmiss : (Finset.range (s.card + 1) \ s.image (rank a)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hrsub, Finset.card_range, hrcard]
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hmiss
  have hrmem : r ∈ Finset.range (s.card + 1) ∧ r ∉ s.image (rank a) :=
    Finset.mem_sdiff.1 (by rw [hr]; exact Finset.mem_singleton_self r)
  have hrothers : ∀ c, c ≤ s.card → c ≠ r → ∃ z ∈ s, rank a z = c := by
    intro c hc hcr
    have hcimg : c ∈ s.image (rank a) := by
      by_contra hcon
      have hmem : c ∈ Finset.range (s.card + 1) \ s.image (rank a) :=
        Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), hcon⟩
      rw [hr] at hmem
      exact hcr (Finset.mem_singleton.1 hmem)
    obtain ⟨z, hz, hzc⟩ := Finset.mem_image.1 hcimg
    exact ⟨z, hz, hzc⟩
  have hr0 : r ≠ 0 := by
    intro h
    exact hrmem.2 (Finset.mem_image.2 ⟨a, ha, by rw [rank_self, h]⟩)
  have hrk : r ≠ s.card := by
    intro h
    exact hrmem.2 (Finset.mem_image.2 ⟨b, hb, by rw [h]; exact hfull⟩)
  have hrlt : r < s.card := by
    have := Finset.mem_range.1 hrmem.1
    omega
  obtain ⟨x, hx, hxr⟩ := hrothers (r - 1) (by omega) (by omega)
  obtain ⟨y, hy, hyr⟩ := hrothers (r + 1) (by omega) (by omega)
  have hxy : x < y := hs.lt_of_rank_lt ha hbot hx hy (by omega)
  have hcons : ∀ z ∈ s, ¬(x < z ∧ z < y) := by
    rintro z hz ⟨h1, h2⟩
    have h3 := hs.rank_lt_rank ha hbot hx hz h1
    have h4 := hs.rank_lt_rank ha hbot hz hy h2
    exact hrmem.2 (Finset.mem_image.2 ⟨z, hz, by omega⟩)
  have hstepsub : step a x ⊆ step a y := step_subset_step hxy.le
  have hxc : (step a x).card = r - 1 := hxr
  have hyc : (step a y).card = r + 1 := hyr
  have hdiff : (step a y \ step a x).card = 2 := by
    rw [Finset.card_sdiff_of_subset hstepsub]
    omega
  obtain ⟨p, q, hpq, hpq2⟩ := Finset.card_eq_two.1 hdiff
  have hpmem : p ∈ step a y ∧ p ∉ step a x :=
    Finset.mem_sdiff.1 (by rw [hpq2]; exact Finset.mem_insert_self _ _)
  have hqmem : q ∈ step a y ∧ q ∉ step a x :=
    Finset.mem_sdiff.1 (by rw [hpq2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hcand : ∀ p', p' ∈ step a y → p' ∉ step a x →
      raise x p' ∈ extensions N s (signs s) ∧ step a (raise x p') = insert p' (step a x) := by
    intro p' hp1 hp2
    have hxp : x p' = a p' := by
      have h := hs.eq_add_ite ha hbot hx p'
      rw [if_neg hp2] at h
      omega
    have hyp : y p' = a p' + 1 := by
      have h := hs.eq_add_ite ha hbot hy p'
      rw [if_pos hp1] at h
      omega
    have hle1 : x ≤ raise x p' := le_raise x p'
    have hle2 : raise x p' ≤ y := by
      refine Pi.le_def.2 fun j => ?_
      rcases eq_or_ne j p' with rfl | hne
      · rw [raise_apply_self]; omega
      · rw [raise_apply_of_ne _ hne]; exact Pi.le_def.1 hxy.le j
    have hstep' : step a (raise x p') = insert p' (step a x) := by
      ext j
      rcases eq_or_ne j p' with rfl | hne
      · refine ⟨fun _ => Finset.mem_insert_self _ _, fun _ => ?_⟩
        rw [mem_step, raise_apply_self]
        omega
      · rw [mem_step, raise_apply_of_ne _ hne, Finset.mem_insert]
        simp only [hne, false_or, mem_step]
    refine ⟨mem_extensions.2 ⟨?_, hs.insert_between hx hy hle1 hle2 hcons,
      signs_insert_subset_of_between hx hy hle1 hle2⟩, hstep'⟩
    intro hcon
    have hrank : rank a (raise x p') = r := by
      show (step a (raise x p')).card = r
      rw [hstep', Finset.card_insert_of_notMem hp2]
      omega
    exact hrmem.2 (Finset.mem_image.2 ⟨_, hcon, hrank⟩)
  obtain ⟨hpext, -⟩ := hcand p hpmem.1 hpmem.2
  obtain ⟨hqext, -⟩ := hcand q hqmem.1 hqmem.2
  have hsetf : extensions N s (signs s) = {raise x p, raise x q} := by
    refine Finset.Subset.antisymm (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨hws, ht, hsubs⟩ := mem_extensions.1 hw
      have hdle : (directions (insert w s)).card ≤ (step a b).card := by
        rw [← ht.card_signs]
        calc (signs (insert w s)).card ≤ (signs s).card := Finset.card_le_card hsubs
          _ = (directions s).card := hs.card_signs
          _ = (step a b).card := by omega
      obtain ⟨haw, hwb⟩ :=
        bounds_of_insert ht.chain hws ha hb (ht.not_lt_of_insert ha hb htop hdle)
          (ht.not_gt_of_insert ha hb hbot hdle)
      have hbot' : ∀ z ∈ insert w s, a ≤ z := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzs
        · exact haw
        · exact hbot z hzs
      have htop' : ∀ z ∈ insert w s, z ≤ b := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzs
        · exact hwb
        · exact htop z hzs
      have hrw : rank a w = r := by
        have hwle : rank a w ≤ s.card := by
          rw [← hfull]
          exact Finset.card_le_card (step_subset_step (htop' w (Finset.mem_insert_self _ _)))
        by_contra hcon
        obtain ⟨z, hz, hzr⟩ := hrothers (rank a w) hwle hcon
        have hwz : w = z := ht.injOn_rank (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hz) hzr.symm
        exact hws (by rw [hwz]; exact hz)
      have hxw : x < w := ht.lt_of_rank_lt
        (Finset.mem_insert_of_mem ha) hbot' (Finset.mem_insert_of_mem hx)
        (Finset.mem_insert_self _ _) (by omega)
      have hwy : w < y := ht.lt_of_rank_lt
        (Finset.mem_insert_of_mem ha) hbot' (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hy) (by omega)
      have hsub1 : step a x ⊆ step a w := step_subset_step hxw.le
      have hsub2 : step a w ⊆ step a y := step_subset_step hwy.le
      obtain ⟨i, hi1, hi2⟩ := Finset.exists_eq_insert_iff.2
        ⟨hsub1, show (step a x).card + 1 = (step a w).card by
          have : (step a w).card = r := hrw
          omega⟩
      have hiw : i ∈ step a w := by rw [← hi2]; exact Finset.mem_insert_self _ _
      have hi3 : i ∈ step a y \ step a x := Finset.mem_sdiff.2 ⟨hsub2 hiw, hi1⟩
      rw [hpq2] at hi3
      have hweq : w = raise x i := by
        refine funext fun j => ?_
        have hwj := ht.eq_add_ite (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) j
        have hxj := hs.eq_add_ite ha hbot hx j
        rcases eq_or_ne j i with rfl | hne
        · rw [raise_apply_self, hwj, hxj, if_pos hiw, if_neg hi1]
          omega
        · rw [raise_apply_of_ne _ hne, hwj, hxj]
          have hiff : j ∈ step a w ↔ j ∈ step a x := by
            rw [← hi2]
            simp only [Finset.mem_insert, hne, false_or]
          by_cases hj : j ∈ step a x
          · rw [if_pos (hiff.2 hj), if_pos hj]
          · rw [if_neg fun h => hj (hiff.1 h), if_neg hj]
      rcases Finset.mem_insert.1 hi3 with rfl | hi4
      · rw [hweq]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton] at hi4
        subst hi4
        rw [hweq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact hpext
      · rw [Finset.mem_singleton] at hw'
        subst hw'
        exact hqext
  rw [hsetf, Finset.card_insert_of_notMem (by simpa using raise_ne_raise hpq),
    Finset.card_singleton]
set_option maxHeartbeats 1600000 in
theorem exists_const_direction {a b : Fin n → ℤ}
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card) (hsat : s.card = (step a b).card + 1)
    (hsub : step a b ⊆ directions s) :
    ∃ c, (∀ i, i ∈ directions s → i ∉ step a b → i = c) ∧ (∀ z ∈ s, z c = a c) ∧
      a c ≠ 0 := by
  have hcs : (directions s \ step a b).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcs
  obtain ⟨hcd, hcstep⟩ : c ∈ directions s ∧ c ∉ step a b :=
    Finset.mem_sdiff.1 (by rw [hc]; exact Finset.mem_singleton_self c)
  refine ⟨c, ?_, const_of_not_mem_step hbot htop hcstep, ?_⟩
  · intro i hi1 hi2
    have hmem : i ∈ directions s \ step a b := Finset.mem_sdiff.2 ⟨hi1, hi2⟩
    rw [hc] at hmem
    exact Finset.mem_singleton.1 hmem
  · obtain ⟨z, hz, hzc⟩ := mem_directions.1 hcd
    rwa [const_of_not_mem_step hbot htop hcstep z hz] at hzc
theorem lower_mem_extensions (hs : IsSimplex N s) {a : Fin n → ℤ} {c : Fin n} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hconst : ∀ z ∈ s, z c = a c) (hne : a c ≠ 0)
    (hgrid : -(N : ℤ) ≤ a c - 1) : lower a c ∈ extensions N s (signs s) := by
  refine mem_extensions.2 ⟨?_, hs.insert_lower ha hbot hconst hgrid,
    signs_insert_lower_subset ha hconst hne⟩
  intro hcon
  have h := hconst _ hcon
  rw [lower_apply_self] at h
  omega
theorem raise_mem_extensions (hs : IsSimplex N s) {b : Fin n → ℤ} {c : Fin n} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hconst : ∀ z ∈ s, z c = b c) (hne : b c ≠ 0)
    (hgrid : b c + 1 ≤ (N : ℤ)) : raise b c ∈ extensions N s (signs s) := by
  refine mem_extensions.2 ⟨?_, hs.insert_raise hb htop hconst hgrid,
    signs_insert_raise_subset hb hconst hne⟩
  intro hcon
  have h := hconst _ hcon
  rw [raise_apply_self] at h
  omega
set_option maxHeartbeats 1600000 in
theorem extensions_subset_of_saturated (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card) (hsat : s.card = (step a b).card + 1)
    {c : Fin n} (huniq : ∀ i, i ∈ directions s → i ∉ step a b → i = c) :
    extensions N s (signs s) ⊆ {lower a c, raise b c} := by
  intro w hw
  obtain ⟨hws, ht, hsubs⟩ := mem_extensions.1 hw
  have hdle : (directions (insert w s)).card ≤ (step a b).card + 1 := by
    rw [← ht.card_signs]
    calc (signs (insert w s)).card ≤ (signs s).card := Finset.card_le_card hsubs
      _ = (directions s).card := hs.card_signs
      _ = (step a b).card + 1 := by omega
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws
  have hpos : w < a ∨ b < w := by
    by_cases h1 : w < a
    · exact Or.inl h1
    by_cases h2 : b < w
    · exact Or.inr h2
    exfalso
    obtain ⟨haw, hwb⟩ := bounds_of_insert ht.chain hws ha hb h1 h2
    exact ht.not_between_of_saturated ha hbot htop hws haw hwb hsat
  rcases hpos with hwa | hbw
  · have hbot' : ∀ z ∈ insert w s, w ≤ z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_rfl
      · exact le_of_lt (lt_of_lt_of_le hwa (hbot z hzs))
    have htop' : ∀ z ∈ insert w s, z ≤ b := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_trans hwa.le (htop a ha)
      · exact htop z hzs
    have hstepw : (insert w s).card = (step w b).card + 1 := by
      have h1 : step a b ⊆ step w b := step_subset_step_base hwa.le
      have h2 : (step w b).card ≤ (directions (insert w s)).card :=
        Finset.card_le_card (step_subset_directions (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem hb))
      have h3 := ht.card_le_card_step_succ (Finset.mem_insert_self _ _) hbot' htop'
      have h4 := Finset.card_le_card h1
      omega
    obtain ⟨i, hi1, hi2⟩ := ht.exists_eq_add_single_bot ha hbot htop hwa hstepw
    have hconsti : ∀ z ∈ s, z i = a i := ht.const_of_insert_bot hbot hi1
    have hai : a i ≠ 0 := by
      intro h0
      have hmem : ((i, false) : Label n) ∈ signs (insert w s) :=
        mem_signs_false.2 ⟨w, Finset.mem_insert_self _ _, by omega⟩
      obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 (hsubs hmem)
      rw [hconsti z hz] at hzi
      omega
    have hic : i = c := by
      refine huniq i (mem_directions.2 ⟨a, ha, hai⟩) ?_
      simp only [mem_step]
      have := hconsti b hb
      omega
    subst hic
    have hweq : w = lower a i := by
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hne
      · rw [lower_apply_self]; omega
      · rw [lower_apply_of_ne _ hne]; exact hi2 j hne
    rw [hweq]
    exact Finset.mem_insert_self _ _
  · have hbot' : ∀ z ∈ insert w s, a ≤ z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_trans (hbot b hb) hbw.le
      · exact hbot z hzs
    have htop' : ∀ z ∈ insert w s, z ≤ w := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_rfl
      · exact le_trans (htop z hzs) hbw.le
    have hstepw : (insert w s).card = (step a w).card + 1 := by
      have h1 : step a b ⊆ step a w := step_subset_step hbw.le
      have h2 : (step a w).card ≤ (directions (insert w s)).card :=
        Finset.card_le_card (step_subset_directions (Finset.mem_insert_of_mem ha)
          (Finset.mem_insert_self _ _))
      have h3 := ht.card_le_card_step_succ (Finset.mem_insert_of_mem ha) hbot' htop'
      have h4 := Finset.card_le_card h1
      omega
    obtain ⟨i, hi1, hi2⟩ := ht.exists_eq_top_add_single ha hbot hb htop hbw hstepw
    have hconsti : ∀ z ∈ s, z i = b i := ht.const_of_insert_top htop hi1
    have hbi : b i ≠ 0 := by
      intro h0
      have hmem : ((i, true) : Label n) ∈ signs (insert w s) :=
        mem_signs_true.2 ⟨w, Finset.mem_insert_self _ _, by omega⟩
      obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 (hsubs hmem)
      rw [hconsti z hz] at hzi
      omega
    have hic : i = c := by
      refine huniq i (mem_directions.2 ⟨b, hb, hbi⟩) ?_
      simp only [mem_step]
      have := hconsti a ha
      omega
    subst hic
    have hweq : w = raise b i := by
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hne
      · rw [raise_apply_self]; omega
      · rw [raise_apply_of_ne _ hne]; exact (hi2 j hne).symm
    rw [hweq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
set_option maxHeartbeats 1600000 in
theorem card_extensions_eq_two (hs : IsSimplex N s)
    (hcard : s.card = (directions s).card) (hext : ¬ IsExtremal N s) :
    (extensions N s (signs s)).card = 2 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  have hsub : step a b ⊆ directions s := step_subset_directions ha hb
  have hle : s.card ≤ (step a b).card + 1 := hs.card_le_card_step_succ ha hbot htop
  have hle2 : (step a b).card ≤ (directions s).card := Finset.card_le_card hsub
  rcases eq_or_lt_of_le hle2 with heq | hlt
  · exact card_extensions_eq_two_of_full hs ha hbot hb htop hcard (by omega)
  · have hsat : s.card = (step a b).card + 1 := by omega
    obtain ⟨c, huniq, hconst, hne⟩ :=
      exists_const_direction hbot htop hcard hsat hsub
    have hgrid := mem_grid.1 (hs.subset_grid ha) c
    have hbc : b c = a c := hconst b hb
    have hcN : a c ≠ (N : ℤ) := fun h =>
      hext ⟨c, Or.inl fun z hz => by rw [hconst z hz, h]⟩
    have hcN' : a c ≠ -(N : ℤ) := fun h =>
      hext ⟨c, Or.inr fun z hz => by rw [hconst z hz, h]⟩
    have h1 : lower a c ∈ extensions N s (signs s) :=
      lower_mem_extensions hs ha hbot hconst hne (by omega)
    have h2 : raise b c ∈ extensions N s (signs s) :=
      raise_mem_extensions hs hb htop (fun z hz => by rw [hconst z hz, hbc]) (by omega)
        (by omega)
    have hset : extensions N s (signs s) = {lower a c, raise b c} :=
      Finset.Subset.antisymm
        (extensions_subset_of_saturated hs ha hbot hb htop hcard hsat huniq) (by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw'
          · exact h1
          · rw [Finset.mem_singleton] at hw'
            subst hw'
            exact h2)
    have hne2 : lower a c ∉ ({raise b c} : Finset (Fin n → ℤ)) := by
      simp only [Finset.mem_singleton]
      intro hcon
      have h := congrFun hcon c
      rw [lower_apply_self, raise_apply_self, hbc] at h
      omega
    rw [hset, Finset.card_insert_of_notMem hne2, Finset.card_singleton]
set_option maxHeartbeats 1600000 in
theorem card_extensions_eq_one_of_isExtremal (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card) (hext : IsExtremal N s) :
    (extensions N s (signs s)).card = 1 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  obtain ⟨d, hd⟩ := hext
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hsub : step a b ⊆ directions s := step_subset_directions ha hb
  have hle : s.card ≤ (step a b).card + 1 := hs.card_le_card_step_succ ha hbot htop
  have hle2 : (step a b).card ≤ (directions s).card := Finset.card_le_card hsub
  have hda : a d = (N : ℤ) ∨ a d = -(N : ℤ) := by
    rcases hd with h | h
    · exact Or.inl (h a ha)
    · exact Or.inr (h a ha)
  have hdb : b d = a d := by
    rcases hd with h | h
    · rw [h a ha, h b hb]
    · rw [h a ha, h b hb]
  have hdd : d ∈ directions s := mem_directions.2 ⟨a, ha, by omega⟩
  have hds : d ∉ step a b := by
    simp only [mem_step]
    omega
  have hlt : (step a b).card < (directions s).card :=
    lt_of_le_of_ne hle2 fun hcon => hds (by
      rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hcon.symm)]
      exact hdd)
  have hsat : s.card = (step a b).card + 1 := by omega
  obtain ⟨c, huniq, hconst, hne⟩ := exists_const_direction hbot htop hcard hsat hsub
  have hdc : d = c := huniq d hdd hds
  subst hdc
  have hgrid := mem_grid.1 (hs.subset_grid ha) d
  have hsubset := extensions_subset_of_saturated hs ha hbot hb htop hcard hsat huniq
  rcases hda with hac | hac
  ·
    have h1 : lower a d ∈ extensions N s (signs s) :=
      lower_mem_extensions hs ha hbot hconst hne (by omega)
    have h2 : raise b d ∉ extensions N s (signs s) := by
      intro hcon
      obtain ⟨-, ht, -⟩ := mem_extensions.1 hcon
      have h := mem_grid.1 (ht.subset_grid (Finset.mem_insert_self _ _)) d
      rw [raise_apply_self] at h
      omega
    refine Finset.card_eq_one.2 ⟨lower a d, Finset.Subset.antisymm (fun w hw => ?_)
      (fun w hw => ?_)⟩
    · rcases Finset.mem_insert.1 (hsubset hw) with heq | heq
      · rw [heq]
        exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton] at heq
        subst heq
        exact absurd hw h2
    · rw [Finset.mem_singleton] at hw
      subst hw
      exact h1
  ·
    have h1 : raise b d ∈ extensions N s (signs s) :=
      raise_mem_extensions hs hb htop (fun z hz => by rw [hconst z hz, hdb]) (by omega)
        (by omega)
    have h2 : lower a d ∉ extensions N s (signs s) := by
      intro hcon
      obtain ⟨-, ht, -⟩ := mem_extensions.1 hcon
      have h := mem_grid.1 (ht.subset_grid (Finset.mem_insert_self _ _)) d
      rw [lower_apply_self] at h
      omega
    refine Finset.card_eq_one.2 ⟨raise b d, Finset.Subset.antisymm (fun w hw => ?_)
      (fun w hw => ?_)⟩
    · rcases Finset.mem_insert.1 (hsubset hw) with heq | heq
      · subst heq
        exact absurd hw h2
      · rw [Finset.mem_singleton] at heq
        rw [heq]
        exact Finset.mem_singleton_self _
    · rw [Finset.mem_singleton] at hw
      subst hw
      exact h1
end GridSimplex
end
section
namespace Finset
set_option maxHeartbeats 1600000 in
theorem even_card_of_involutive {α : Type*} [DecidableEq α] {B : Finset α} {f : α → α}
    (hmaps : ∀ x ∈ B, f x ∈ B) (hinv : ∀ x ∈ B, f (f x) = x) (hne : ∀ x ∈ B, f x ≠ x) :
    Even B.card := by
  suffices h : ∀ m : ℕ, ∀ C : Finset α, C.card ≤ m → (∀ x ∈ C, f x ∈ C) →
      (∀ x ∈ C, f (f x) = x) → (∀ x ∈ C, f x ≠ x) → Even C.card from
    h B.card B le_rfl hmaps hinv hne
  intro m
  induction m with
  | zero =>
    intro C hC _ _ _
    rw [Nat.le_zero.1 hC]
    exact ⟨0, rfl⟩
  | succ m ih =>
    intro C hC hmapsC hinvC hneC
    rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ C := hmapsC x hx
      have hxfx : x ≠ f x := fun h => hneC x hx h.symm
      have hfxe : f x ∈ C.erase x := Finset.mem_erase.2 ⟨fun h => hxfx h.symm, hfx⟩
      have hpair : ({x, f x} : Finset α) ⊆ C := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hx
        · rw [Finset.mem_singleton] at hy'
          subst hy'
          exact hfx
      have h2 : 2 ≤ C.card := by
        have h := Finset.card_le_card hpair
        rwa [Finset.card_insert_of_notMem (by simpa using hxfx), Finset.card_singleton] at h
      have hcard : C.card = ((C.erase x).erase (f x)).card + 2 := by
        rw [Finset.card_erase_of_mem hfxe, Finset.card_erase_of_mem hx]
        omega
      have hmapsD : ∀ y ∈ (C.erase x).erase (f x), f y ∈ (C.erase x).erase (f x) := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        obtain ⟨hy1, hy2, hy3⟩ := hy
        refine ⟨fun h => hy2 ?_, fun h => hy1 ?_, hmapsC y hy3⟩
        · rw [← hinvC y hy3, h, hinvC x hx]
        · rw [← hinvC y hy3, h]
      have hsubD : (C.erase x).erase (f x) ⊆ C :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have := ih ((C.erase x).erase (f x)) (by omega) hmapsD
        (fun y hy => hinvC y (hsubD hy)) (fun y hy => hneC y (hsubD hy))
      rw [hcard]
      exact this.add even_two
end Finset
open Finset
open scoped Pointwise
namespace GridSimplex
variable {n N : ℕ} {lam : (Fin n → ℤ) → Label n} {s : Finset (Fin n → ℤ)}
def labels (lam : (Fin n → ℤ) → Label n) (s : Finset (Fin n → ℤ)) : Finset (Label n) :=
  s.image lam
@[simp]
theorem mem_labels {p : Label n} : p ∈ labels lam s ↔ ∃ x ∈ s, lam x = p :=
  Finset.mem_image
theorem card_labels_le : (labels lam s).card ≤ s.card := Finset.card_image_le
theorem labels_subset {t : Finset (Fin n → ℤ)} (hts : t ⊆ s) :
    labels lam t ⊆ labels lam s :=
  Finset.image_subset_image hts
theorem labels_neg_of_antipodal
    (h : ∀ x ∈ s, lam (-x) = negLabel (lam x)) :
    labels lam (-s) = (labels lam s).image negLabel := by
  ext p
  simp only [mem_labels, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
    exact ⟨lam y, ⟨y, hy, rfl⟩, (h y hy).symm ▸ rfl⟩
  · rintro ⟨q, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨-y, Finset.mem_neg.2 ⟨y, hy, rfl⟩, h y hy⟩
structure IsHappy (N : ℕ) (lam : (Fin n → ℤ) → Label n) (s : Finset (Fin n → ℤ)) :
    Prop where
  isSimplex : IsSimplex N s
  signs_subset : signs s ⊆ labels lam s
theorem IsHappy.card_directions_le (h : IsHappy N lam s) :
    (directions s).card ≤ (labels lam s).card := by
  rw [← h.isSimplex.card_signs]
  exact Finset.card_le_card h.signs_subset
theorem IsHappy.shape (h : IsHappy N lam s) :
    (s.card = (directions s).card + 1 ∧ (labels lam s).card = (directions s).card + 1) ∨
      (s.card = (directions s).card + 1 ∧ (labels lam s).card = (directions s).card) ∨
      (s.card = (directions s).card ∧ (labels lam s).card = (directions s).card) := by
  have h1 : (directions s).card ≤ (labels lam s).card := h.card_directions_le
  have h2 : (labels lam s).card ≤ s.card := card_labels_le
  have h3 : s.card ≤ (directions s).card + 1 := h.isSimplex.card_le_card_directions_succ
  omega
structure IsDoor (N : ℕ) (lam : (Fin n → ℤ) → Label n) (σ τ : Finset (Fin n → ℤ)) :
    Prop where
  isSimplex : IsSimplex N τ
  subset : σ ⊆ τ
  card_succ : σ.card + 1 = τ.card
  nonempty : σ.Nonempty
  signs_subset : signs τ ⊆ labels lam σ
theorem IsDoor.happy_left {σ τ : Finset (Fin n → ℤ)} (h : IsDoor N lam σ τ) :
    IsHappy N lam σ where
  isSimplex := h.isSimplex.subset h.subset h.nonempty
  signs_subset := (_root_.GridSimplex.signs_subset h.subset).trans h.signs_subset
theorem IsDoor.happy_right {σ τ : Finset (Fin n → ℤ)} (h : IsDoor N lam σ τ) :
    IsHappy N lam τ where
  isSimplex := h.isSimplex
  signs_subset := h.signs_subset.trans (_root_.GridSimplex.labels_subset h.subset)
open scoped Classical in
noncomputable def happySet (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    Finset (Finset (Fin n → ℤ)) :=
  (grid n N).powerset.filter (IsHappy N lam)
theorem mem_happySet {N : ℕ} : s ∈ happySet N lam ↔ IsHappy N lam s := by
  classical
  rw [happySet, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.isSimplex.subset_grid, h⟩⟩
open scoped Classical in
noncomputable def upDeg (N : ℕ) (lam : (Fin n → ℤ) → Label n)
    (σ : Finset (Fin n → ℤ)) : ℕ :=
  ((happySet N lam).filter (IsDoor N lam σ)).card
open scoped Classical in
noncomputable def downDeg (N : ℕ) (lam : (Fin n → ℤ) → Label n)
    (τ : Finset (Fin n → ℤ)) : ℕ :=
  ((happySet N lam).filter fun σ => IsDoor N lam σ τ).card
noncomputable def deg (N : ℕ) (lam : (Fin n → ℤ) → Label n)
    (σ : Finset (Fin n → ℤ)) : ℕ :=
  upDeg N lam σ + downDeg N lam σ
theorem sum_upDeg_eq_sum_downDeg (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    ∑ σ ∈ happySet N lam, upDeg N lam σ = ∑ τ ∈ happySet N lam, downDeg N lam τ := by
  classical
  simp only [upDeg, downDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm
theorem even_sum_deg (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    Even (∑ σ ∈ happySet N lam, deg N lam σ) := by
  have hsplit : ∑ σ ∈ happySet N lam, deg N lam σ =
      (∑ σ ∈ happySet N lam, upDeg N lam σ) +
        ∑ σ ∈ happySet N lam, downDeg N lam σ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => rfl
  rw [hsplit, ← sum_upDeg_eq_sum_downDeg]
  exact ⟨_, rfl⟩
theorem even_card_odd_deg (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    Even ((happySet N lam).filter fun σ => Odd (deg N lam σ)).card := by
  classical
  exact (Finset.even_sum_iff_even_card_odd _).1 (even_sum_deg N lam)
theorem injOn_lam_of_card (hcard : (labels lam s).card = s.card) : Set.InjOn lam s := by
  refine Finset.injOn_of_card_image_eq ?_
  rw [← labels]
  exact hcard
theorem labels_erase_of_injOn (hinj : Set.InjOn lam s) {w : Fin n → ℤ} (hw : w ∈ s) :
    labels lam (s.erase w) = (labels lam s).erase (lam w) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_labels.1 hp
    obtain ⟨hxw, hxs⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_erase.2
      ⟨fun hcon => hxw (hinj hxs hw hcon), mem_labels.2 ⟨x, hxs, rfl⟩⟩
  · intro hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hp
    obtain ⟨x, hx, rfl⟩ := mem_labels.1 hmem
    exact mem_labels.2 ⟨x, Finset.mem_erase.2 ⟨fun hcon => hne (by rw [hcon]), hx⟩, rfl⟩
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem upDeg_eq_card_extensions (h : IsHappy N lam s) :
    upDeg N lam s = (extensions N s (labels lam s)).card := by
  classical
  have hdoor : ∀ w ∈ extensions N s (labels lam s), IsDoor N lam s (insert w s) := by
    intro w hw
    obtain ⟨hws, ht, hsub⟩ := mem_extensions.1 hw
    exact { isSimplex := ht
            subset := Finset.subset_insert _ _
            card_succ := (Finset.card_insert_of_notMem hws).symm
            nonempty := h.isSimplex.nonempty
            signs_subset := hsub }
  refine (Finset.card_nbij (fun w => insert w s) (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
    (fun τ hτ => ?_)).symm
  · rw [Finset.mem_coe] at hw
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨mem_happySet.2 (hdoor w hw).happy_right, hdoor w hw⟩
  · rw [Finset.mem_coe, mem_extensions] at h₁
    have heq' : insert w₁ s = insert w₂ s := heq
    have hmem : w₁ ∈ insert w₂ s := by
      rw [← heq']
      exact Finset.mem_insert_self w₁ s
    rcases Finset.mem_insert.1 hmem with hcase | hcase
    · exact hcase
    · exact absurd hcase h₁.1
  · rw [Finset.mem_coe, Finset.mem_filter] at hτ
    obtain ⟨w, hws, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hτ.2.subset, hτ.2.card_succ⟩
    refine ⟨w, ?_, hins⟩
    rw [Finset.mem_coe, mem_extensions]
    refine ⟨hws, by rw [hins]; exact hτ.2.isSimplex, by rw [hins]; exact hτ.2.signs_subset⟩
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem downDeg_eq_card_filter (hs : IsSimplex N s) :
    downDeg N lam s =
      (s.filter fun w => (s.erase w).Nonempty ∧ signs s ⊆ labels lam (s.erase w)).card := by
  classical
  refine (Finset.card_nbij (fun w => s.erase w) (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
    (fun σ hσ => ?_)).symm
  · rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hws, hne, hsub⟩ := hw
    have hpos : 0 < s.card := Finset.card_pos.2 ⟨w, hws⟩
    have hd : IsDoor N lam (s.erase w) s :=
      { isSimplex := hs
        subset := Finset.erase_subset _ _
        card_succ := by rw [Finset.card_erase_of_mem hws]; omega
        nonempty := hne
        signs_subset := hsub }
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨mem_happySet.2 hd.happy_left, hd⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact Finset.erase_injOn s h₁.1 h₂.1 heq
  · rw [Finset.mem_coe, Finset.mem_filter] at hσ
    obtain ⟨w, hws, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hσ.2.subset, hσ.2.card_succ⟩
    have hwmem : w ∈ s := by
      rw [← hins]
      exact Finset.mem_insert_self w σ
    have herase : s.erase w = σ := by rw [← hins, Finset.erase_insert hws]
    refine ⟨w, ?_, herase⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hwmem, by rw [herase]; exact hσ.2.nonempty, by rw [herase]; exact hσ.2.signs_subset⟩
def Separates (N : ℕ) (lam : (Fin n → ℤ) → Label n) : Prop :=
  ∀ t : Finset (Fin n → ℤ), IsSimplex N t → ∀ x ∈ t, ∀ y ∈ t, lam x ≠ negLabel (lam y)
theorem Separates.negLabel_not_mem_labels (hsep : Separates N lam) (hs : IsSimplex N s)
    {l : Label n} (hl : l ∈ labels lam s) : negLabel l ∉ labels lam s := by
  intro hcon
  obtain ⟨x, hx, rfl⟩ := mem_labels.1 hl
  obtain ⟨y, hy, hy'⟩ := mem_labels.1 hcon
  exact hsep s hs y hy x hx hy'
theorem IsHappy.labels_eq_signs (h : IsHappy N lam s)
    (hl : (labels lam s).card = (directions s).card) : labels lam s = signs s :=
  (Finset.eq_of_subset_of_card_le h.signs_subset
    (by rw [hl, h.isSimplex.card_signs])).symm
theorem IsHappy.exists_extra_label (h : IsHappy N lam s)
    (hl : (labels lam s).card = (directions s).card + 1) :
    ∃ l, l ∉ signs s ∧ labels lam s = insert l (signs s) := by
  classical
  have hsigns : (signs s).card = (directions s).card := h.isSimplex.card_signs
  have hcs : (labels lam s \ signs s).card = 1 := by
    rw [Finset.card_sdiff_of_subset h.signs_subset]
    omega
  obtain ⟨l, hlset⟩ := Finset.card_eq_one.1 hcs
  obtain ⟨hlmem, hlnot⟩ : l ∈ labels lam s ∧ l ∉ signs s :=
    Finset.mem_sdiff.1 (by rw [hlset]; exact Finset.mem_singleton_self l)
  refine ⟨l, hlnot, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hlmem h.signs_subset) ?_).symm⟩
  rw [Finset.card_insert_of_notMem hlnot]
  omega
theorem subset_labels_erase_iff (hinj : Set.InjOn lam s) (hsub : signs s ⊆ labels lam s)
    {w : Fin n → ℤ} (hw : w ∈ s) :
    signs s ⊆ labels lam (s.erase w) ↔ lam w ∉ signs s := by
  classical
  rw [labels_erase_of_injOn hinj hw]
  constructor
  · intro h hcon
    exact (Finset.mem_erase.1 (h hcon)).1 rfl
  · intro h q hq
    exact Finset.mem_erase.2 ⟨fun hcon => h (hcon ▸ hq), hsub hq⟩
theorem card_filter_lam_eq {l : Label n} [DecidablePred fun w : Fin n → ℤ => lam w = l]
    (hinj : Set.InjOn lam s) (hl : l ∈ labels lam s) :
    (s.filter fun w => lam w = l).card = 1 := by
  obtain ⟨x, hx, hxl⟩ := mem_labels.1 hl
  refine Finset.card_eq_one.2 ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun hy => hinj hy.1 hx (by rw [hy.2, hxl]), fun hy => ⟨hy ▸ hx, hy ▸ hxl⟩⟩
theorem upDeg_eq_one_of_card_eq_succ (hsep : Separates N lam) (hN : 0 < N)
    (h : IsHappy N lam s) (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card + 1) : upDeg N lam s = 1 := by
  obtain ⟨l, hlnot, hlabels⟩ := h.exists_extra_label hl
  rw [upDeg_eq_card_extensions h, hlabels]
  refine card_extensions_eq_one h.isSimplex hN hv hlnot fun hcon => ?_
  have h1 : l ∈ labels lam s := by
    rw [hlabels]
    exact Finset.mem_insert_self _ _
  exact hsep.negLabel_not_mem_labels h.isSimplex h1 (h.signs_subset hcon)
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem downDeg_eq_one_of_card_eq_succ (h : IsHappy N lam s)
    (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card + 1) (h2 : 2 ≤ s.card) :
    downDeg N lam s = 1 := by
  classical
  obtain ⟨l, hlnot, hlabels⟩ := h.exists_extra_label hl
  have hinj : Set.InjOn lam s := injOn_lam_of_card (by omega)
  rw [downDeg_eq_card_filter h.isSimplex]
  have hfilter : (s.filter fun w => (s.erase w).Nonempty ∧ signs s ⊆ labels lam (s.erase w))
      = s.filter fun w => lam w = l := by
    refine Finset.filter_congr fun w hw => ?_
    have hne : (s.erase w).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hw]
      omega
    rw [subset_labels_erase_iff hinj h.signs_subset hw]
    constructor
    · rintro ⟨-, hns⟩
      have hmem : lam w ∈ labels lam s := mem_labels.2 ⟨w, hw, rfl⟩
      rw [hlabels, Finset.mem_insert] at hmem
      rcases hmem with hcase | hcase
      · exact hcase
      · exact absurd hcase hns
    · intro heq
      exact ⟨hne, by rw [heq]; exact hlnot⟩
  rw [hfilter]
  exact card_filter_lam_eq hinj (by rw [hlabels]; exact Finset.mem_insert_self _ _)
open scoped Classical in
theorem downDeg_eq_zero_of_card_eq_one (hs : IsSimplex N s) (h1 : s.card = 1) :
    downDeg N lam s = 0 := by
  classical
  rw [downDeg_eq_card_filter hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcon
  have hpos := Finset.card_pos.2 hcon.1
  rw [Finset.card_erase_of_mem hw, h1] at hpos
  omega
theorem upDeg_eq_zero_of_card_labels_eq (h : IsHappy N lam s)
    (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card) : upDeg N lam s = 0 := by
  rw [upDeg_eq_card_extensions h, h.labels_eq_signs hl, extensions_eq_empty h.isSimplex hv,
    Finset.card_empty]
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem downDeg_eq_two_of_card_labels_eq (h : IsHappy N lam s)
    (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card) : downDeg N lam s = 2 := by
  classical
  have hls : labels lam s = signs s := h.labels_eq_signs hl
  have hlt : (labels lam s).card < s.card := by omega
  obtain ⟨u, hu, v, hv', huv, huvl⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (fun x hx => mem_labels.2 ⟨x, hx, rfl⟩)
  have hvu : v ∈ s.erase u := Finset.mem_erase.2 ⟨fun hc => huv hc.symm, hv'⟩
  have huv' : u ∈ s.erase v := Finset.mem_erase.2 ⟨huv, hu⟩
  have hlabels : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → lam x = lam y →
      labels lam (s.erase x) = labels lam s := by
    intro x hx y hy hxy hxyl
    refine Finset.Subset.antisymm (labels_subset (Finset.erase_subset _ _)) fun q hq => ?_
    obtain ⟨z, hz, rfl⟩ := mem_labels.1 hq
    rcases eq_or_ne z x with rfl | hzx
    · exact mem_labels.2 ⟨y, Finset.mem_erase.2 ⟨fun hc => hxy hc.symm, hy⟩, hxyl.symm⟩
    · exact mem_labels.2 ⟨z, Finset.mem_erase.2 ⟨hzx, hz⟩, rfl⟩
  have hlu : labels lam (s.erase u) = labels lam s := hlabels u hu v hv' huv huvl
  have hlv : labels lam (s.erase v) = labels lam s :=
    hlabels v hv' u hu (fun hc => huv hc.symm) huvl.symm
  have hinj : Set.InjOn lam (s.erase u) := by
    refine injOn_lam_of_card ?_
    rw [hlu, Finset.card_erase_of_mem hu]
    omega
  rw [downDeg_eq_card_filter h.isSimplex]
  have hfilter : (s.filter fun w => (s.erase w).Nonempty ∧ signs s ⊆ labels lam (s.erase w))
      = {u, v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, -, hsub⟩
      have hmem : lam w ∈ labels lam (s.erase w) := by
        rw [← hls] at hsub
        exact hsub (mem_labels.2 ⟨w, hw, rfl⟩)
      obtain ⟨z, hz, hzl⟩ := mem_labels.1 hmem
      obtain ⟨hzw, hzs⟩ := Finset.mem_erase.1 hz
      by_contra hcon
      have hwu : w ≠ u := fun hc => hcon (Or.inl hc)
      have hwv : w ≠ v := fun hc => hcon (Or.inr hc)
      rcases eq_or_ne z u with rfl | hzu
      · exact hwv (hinj (Finset.mem_erase.2 ⟨hwu, hw⟩) hvu (by rw [← hzl, huvl]))
      · exact hzw (hinj (Finset.mem_erase.2 ⟨hzu, hzs⟩) (Finset.mem_erase.2 ⟨hwu, hw⟩) hzl)
    · rintro (rfl | rfl)
      · exact ⟨hu, ⟨v, hvu⟩, by rw [hlu, hls]⟩
      · exact ⟨hv', ⟨u, huv'⟩, by rw [hlv, hls]⟩
  rw [hfilter, Finset.card_insert_of_notMem (by simpa using huv), Finset.card_singleton]
open scoped Classical in
theorem downDeg_eq_zero_of_card_eq (h : IsHappy N lam s)
    (hv : s.card = (directions s).card)
    (hl : (labels lam s).card = (directions s).card) : downDeg N lam s = 0 := by
  classical
  have hls : labels lam s = signs s := h.labels_eq_signs hl
  have hinj : Set.InjOn lam s := injOn_lam_of_card (by omega)
  rw [downDeg_eq_card_filter h.isSimplex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcon
  refine (subset_labels_erase_iff hinj h.signs_subset hw).1 hcon.2 ?_
  rw [← hls]
  exact mem_labels.2 ⟨w, hw, rfl⟩
theorem upDeg_eq_two_of_card_eq (h : IsHappy N lam s) (hv : s.card = (directions s).card)
    (hl : (labels lam s).card = (directions s).card) (hext : ¬ IsExtremal N s) :
    upDeg N lam s = 2 := by
  rw [upDeg_eq_card_extensions h, h.labels_eq_signs hl]
  exact card_extensions_eq_two h.isSimplex hv hext
theorem upDeg_eq_one_of_card_eq (hN : 0 < N) (h : IsHappy N lam s)
    (hv : s.card = (directions s).card)
    (hl : (labels lam s).card = (directions s).card) (hext : IsExtremal N s) :
    upDeg N lam s = 1 := by
  rw [upDeg_eq_card_extensions h, h.labels_eq_signs hl]
  exact card_extensions_eq_one_of_isExtremal h.isSimplex hN hv hext
set_option maxHeartbeats 1600000 in
theorem odd_deg_iff (hsep : Separates N lam) (hN : 0 < N) (h : IsHappy N lam s) :
    Odd (deg N lam s) ↔
      s = {0} ∨ (s.card = (directions s).card ∧ IsExtremal N s) := by
  by_cases hb : s.card = (directions s).card
  ·
    have hl : (labels lam s).card = (directions s).card := by
      rcases h.shape with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · omega
      · exact h2
    have hzero : s ≠ {0} := by
      intro hc
      rw [hc, Finset.card_singleton, directions_singleton_zero, Finset.card_empty] at hb
      omega
    by_cases hext : IsExtremal N s
    · simp only [deg, upDeg_eq_one_of_card_eq hN h hb hl hext,
        downDeg_eq_zero_of_card_eq h hb hl]
      exact ⟨fun _ => Or.inr ⟨hb, hext⟩, fun _ => by decide⟩
    · simp only [deg, upDeg_eq_two_of_card_eq h hb hl hext, downDeg_eq_zero_of_card_eq h hb hl]
      constructor
      · intro hodd
        exact absurd hodd (by decide)
      · rintro (hc | ⟨-, hc⟩)
        · exact absurd hc hzero
        · exact absurd hc hext
  ·
    have hv : s.card = (directions s).card + 1 := by
      rcases h.shape with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    have hnotb : ¬(s.card = (directions s).card ∧ IsExtremal N s) := fun hc => hb hc.1
    rcases h.shape with ⟨-, hl⟩ | ⟨-, hl⟩ | ⟨h1, -⟩
    ·
      by_cases h2 : 2 ≤ s.card
      · have hzero : s ≠ {0} := by
          intro hc
          rw [hc, Finset.card_singleton] at h2
          omega
        simp only [deg, upDeg_eq_one_of_card_eq_succ hsep hN h hv hl,
          downDeg_eq_one_of_card_eq_succ h hv hl h2]
        constructor
        · intro hodd
          exact absurd hodd (by decide)
        · rintro (hc | hc)
          · exact absurd hc hzero
          · exact absurd hc hnotb
      · have h1 : s.card = 1 := by omega
        have hzero : s = {0} := eq_singleton_zero h.isSimplex h1 (by omega)
        simp only [deg, upDeg_eq_one_of_card_eq_succ hsep hN h hv hl,
          downDeg_eq_zero_of_card_eq_one h.isSimplex h1]
        exact ⟨fun _ => Or.inl hzero, fun _ => by decide⟩
    ·
      have hzero : s ≠ {0} := by
        intro hc
        have hpos : 0 < (labels lam s).card :=
          Finset.card_pos.2 (Finset.Nonempty.image h.isSimplex.nonempty lam)
        have hd : (directions s).card = 0 := by
          rw [hc, directions_singleton_zero, Finset.card_empty]
        omega
      simp only [deg, upDeg_eq_zero_of_card_labels_eq h hv hl,
        downDeg_eq_two_of_card_labels_eq h hv hl]
      constructor
      · intro hodd
        exact absurd hodd (by decide)
      · rintro (hc | hc)
        · exact absurd hc hzero
        · exact absurd hc hnotb
    · omega
set_option maxHeartbeats 1600000 in
theorem tucker (hN : 0 < N) (lam : (Fin n → ℤ) → Label n)
    (hlam : ∀ v ∈ grid n N, IsBoundary N v → lam (-v) = negLabel (lam v)) :
    ∃ u ∈ grid n N, ∃ w ∈ grid n N, u ≤ w ∧ (∀ i, w i - u i ≤ 1) ∧
      lam u = negLabel (lam w) := by
  classical
  by_contra hcon
  have hsep : Separates N lam := by
    intro t ht x hx y hy heq
    refine hcon ?_
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨x, ht.subset_grid hx, x, ht.subset_grid hx, le_rfl, fun i => by omega, heq⟩
    rcases ht.chain hx hy hne with hxy | hxy
    · exact ⟨x, ht.subset_grid hx, y, ht.subset_grid hy, hxy,
        fun i => ht.sub_le_one x hx y hy i, heq⟩
    · refine ⟨y, ht.subset_grid hy, x, ht.subset_grid hx, hxy,
        fun i => ht.sub_le_one y hy x hx i, ?_⟩
      rw [heq, negLabel_negLabel]
  have hzerohappy : IsHappy N lam ({0} : Finset (Fin n → ℤ)) :=
    { isSimplex := isSimplex_singleton zero_mem_grid
      signs_subset := by
        rw [signs_singleton_zero]
        exact Finset.empty_subset _ }
  have hzeromem : ({0} : Finset (Fin n → ℤ)) ∈ happySet N lam := mem_happySet.2 hzerohappy
  have hoddset : ((happySet N lam).filter fun t => Odd (deg N lam t)) =
      insert ({0} : Finset (Fin n → ℤ))
        ((happySet N lam).filter fun t => t.card = (directions t).card ∧ IsExtremal N t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ht, hodd⟩
      rcases (odd_deg_iff hsep hN (mem_happySet.1 ht)).1 hodd with hc | hc
      · exact Or.inl hc
      · exact Or.inr ⟨ht, hc⟩
    · rintro (rfl | ⟨ht, hc⟩)
      · exact ⟨hzeromem, (odd_deg_iff hsep hN hzerohappy).2 (Or.inl rfl)⟩
      · exact ⟨ht, (odd_deg_iff hsep hN (mem_happySet.1 ht)).2 (Or.inr hc)⟩
  have hzeronot : ({0} : Finset (Fin n → ℤ)) ∉
      (happySet N lam).filter fun t => t.card = (directions t).card ∧ IsExtremal N t := by
    intro hmem
    have h := (Finset.mem_filter.1 hmem).2.1
    rw [Finset.card_singleton, directions_singleton_zero, Finset.card_empty] at h
    omega
  have hBeven : Even ((happySet N lam).filter
      fun t => t.card = (directions t).card ∧ IsExtremal N t).card := by
    refine Finset.even_card_of_involutive (f := fun t => -t) (fun t ht => ?_)
      (fun t _ => neg_neg t) (fun t ht => ?_)
    · rw [Finset.mem_filter] at ht ⊢
      obtain ⟨ht1, ht2, ht3⟩ := ht
      have hh : IsHappy N lam t := mem_happySet.1 ht1
      have hbd : ∀ z ∈ t, lam (-z) = negLabel (lam z) := by
        intro z hz
        obtain ⟨c, hc⟩ := ht3
        refine hlam z (hh.isSimplex.subset_grid hz) ⟨c, ?_⟩
        rcases hc with hc | hc
        · exact Or.inl (hc z hz)
        · exact Or.inr (hc z hz)
      refine ⟨mem_happySet.2 ⟨hh.isSimplex.neg, ?_⟩, ?_, ht3.neg⟩
      · rw [labels_neg_of_antipodal hbd, signs_neg]
        exact Finset.image_subset_image hh.signs_subset
      · rw [Finset.card_neg, directions_neg]
        exact ht2
    · rw [Finset.mem_filter] at ht
      exact ht.2.2.neg_ne (mem_happySet.1 ht.1).isSimplex.nonempty hN
  have heven := even_card_odd_deg N lam
  rw [hoddset, Finset.card_insert_of_notMem hzeronot] at heven
  obtain ⟨m, hm⟩ := heven
  obtain ⟨m', hm'⟩ := hBeven
  omega
end GridSimplex
end
section
open Metric
namespace CubeLabel
variable {n : ℕ}
open scoped Classical in
noncomputable def maxCoords (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ‖y‖ ≤ |y i|
theorem mem_maxCoords {y : Fin n → ℝ} {i : Fin n} : i ∈ maxCoords y ↔ ‖y‖ ≤ |y i| := by
  classical
  simp [maxCoords]
theorem abs_eq_norm_of_mem {y : Fin n → ℝ} {i : Fin n} (hi : i ∈ maxCoords y) :
    |y i| = ‖y‖ :=
  le_antisymm (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) (mem_maxCoords.1 hi)
theorem maxCoords_nonempty (hn : 0 < n) (y : Fin n → ℝ) : (maxCoords y).Nonempty := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => |y i|)
      Finset.univ_nonempty
  refine ⟨j, mem_maxCoords.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)⟩
  simpa [Real.norm_eq_abs] using hj i (Finset.mem_univ i)
theorem maxCoords_neg (y : Fin n → ℝ) : maxCoords (-y) = maxCoords y := by
  classical
  ext i
  simp [mem_maxCoords]
open scoped Classical in
noncomputable def maxIdx (hn : 0 < n) (y : Fin n → ℝ) : Fin n :=
  (maxCoords y).min' (maxCoords_nonempty hn y)
theorem maxIdx_mem (hn : 0 < n) (y : Fin n → ℝ) : maxIdx hn y ∈ maxCoords y :=
  Finset.min'_mem _ _
theorem abs_maxIdx (hn : 0 < n) (y : Fin n → ℝ) : |y (maxIdx hn y)| = ‖y‖ :=
  abs_eq_norm_of_mem (maxIdx_mem hn y)
theorem maxIdx_neg (hn : 0 < n) (y : Fin n → ℝ) : maxIdx hn (-y) = maxIdx hn y :=
  le_antisymm
    (Finset.min'_le _ _ (by rw [maxCoords_neg]; exact maxIdx_mem hn y))
    (Finset.min'_le _ _ (by rw [← maxCoords_neg]; exact maxIdx_mem hn (-y)))
noncomputable def label (hn : 0 < n) (y : Fin n → ℝ) : GridSimplex.Label n :=
  (maxIdx hn y, if 0 < y (maxIdx hn y) then true else false)
theorem norm_le_of_label_true (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, true)) : ‖y‖ ≤ y i := by
  have hi : maxIdx hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (maxIdx hn y) then true else false) = true := congrArg Prod.snd h
  have hpos : 0 < y (maxIdx hn y) := by
    by_contra hcon
    rw [if_neg hcon] at hs
    exact Bool.noConfusion hs
  rw [← hi, ← abs_maxIdx hn y, abs_of_pos hpos]
theorem le_neg_norm_of_label_false (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, false)) : y i ≤ -‖y‖ := by
  have hi : maxIdx hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (maxIdx hn y) then true else false) = false := congrArg Prod.snd h
  have hnpos : ¬ 0 < y (maxIdx hn y) := by
    intro hcon
    rw [if_pos hcon] at hs
    exact Bool.noConfusion hs
  have habs := abs_maxIdx hn y
  rw [abs_of_nonpos (not_lt.1 hnpos)] at habs
  rw [← hi]
  linarith
theorem label_neg (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    label hn (-y) = GridSimplex.negLabel (label hn y) := by
  have hi := maxIdx_neg hn y
  have habs := abs_maxIdx hn y
  have hnorm : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hne : y (maxIdx hn y) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    linarith
  simp only [label, GridSimplex.negLabel, hi]
  congr 1
  simp only [Pi.neg_apply]
  by_cases hpos : 0 < y (maxIdx hn y)
  · rw [if_pos hpos, if_neg (by linarith), Bool.not_true]
  · have hneg : y (maxIdx hn y) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
    rw [if_neg hpos, if_pos (by linarith), Bool.not_false]
end CubeLabel
open GridSimplex in
set_option maxHeartbeats 1600000 in
theorem borsukUlam_cube {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (hg : ContinuousOn g (closedBall 0 1))
    (hodd : ∀ x : Fin n → ℝ, ‖x‖ = 1 → g (-x) = -g x) :
    ∃ x ∈ closedBall (0 : Fin n → ℝ) 1, g x = 0 := by
  by_contra hcon
  have hzero : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, g x ≠ 0 :=
    fun x hx h0 => hcon ⟨x, hx, h0⟩
  have hK : IsCompact (closedBall (0 : Fin n → ℝ) 1) := isCompact_closedBall 0 1
  have hKne : (closedBall (0 : Fin n → ℝ) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hg)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ‖g x₀‖ := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    exact norm_pos_iff.2 (hzero x₀ hx₀)
  have hlow : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ε ≤ ‖g x‖ := by
    intro x hx
    rw [hε]
    exact isMinOn_iff.1 hmin x hx
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hg) (2 * ε)
      (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max M 1 := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hNdef]
    exact lt_of_lt_of_le Nat.one_pos (le_max_right M 1)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmesh : 1 / (N : ℝ) < δ := by
    have hMN : M ≤ N := by
      rw [hNdef]
      exact le_max_left M 1
    have h1 : (1 : ℝ) / δ < N := lt_of_lt_of_le hM (by exact_mod_cast hMN)
    rw [div_lt_iff₀ hδpos] at h1
    rw [div_lt_iff₀ hNreal, mul_comm]
    exact h1
  obtain ⟨pt, hpt⟩ : ∃ pt : (Fin n → ℤ) → (Fin n → ℝ), ∀ v i, pt v i = (v i : ℝ) / N :=
    ⟨_, fun _ _ => rfl⟩
  have hptmem : ∀ v ∈ grid n N, pt v ∈ closedBall (0 : Fin n → ℝ) 1 := by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, hpt, abs_div, abs_of_pos hNreal, div_le_one hNreal, abs_le]
    have h := (mem_grid.1 hv) i
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hnorm_one : ∀ v ∈ grid n N, IsBoundary N v → ‖pt v‖ = 1 := by
    intro v hv hb
    obtain ⟨c, hc⟩ := hb
    refine le_antisymm ?_ ?_
    · have h := hptmem v hv
      rwa [mem_closedBall, dist_zero_right] at h
    · have hvc : |((v c : ℤ) : ℝ)| = (N : ℝ) := by
        rcases hc with h | h <;> rw [h] <;> push_cast
        · exact abs_of_pos hNreal
        · rw [abs_neg]
          exact abs_of_pos hNreal
      have h1 : |pt v c| = 1 := by
        rw [hpt, abs_div, hvc, abs_of_pos hNreal, div_self (ne_of_gt hNreal)]
      calc (1 : ℝ) = |pt v c| := h1.symm
        _ ≤ ‖pt v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (pt v) c
  obtain ⟨lam, hlamdef⟩ :
      ∃ lam : (Fin n → ℤ) → Label n, ∀ v, lam v = CubeLabel.label hn (g (pt v)) :=
    ⟨_, fun _ => rfl⟩
  have hantip : ∀ v ∈ grid n N, IsBoundary N v → lam (-v) = negLabel (lam v) := by
    intro v hv hb
    have hptneg : pt (-v) = -(pt v) := by
      funext i
      simp only [hpt, Pi.neg_apply]
      push_cast
      ring
    have hgneg : g (pt (-v)) = -(g (pt v)) := by
      rw [hptneg]
      exact hodd _ (hnorm_one v hv hb)
    rw [hlamdef, hlamdef, hgneg]
    exact CubeLabel.label_neg hn (hzero _ (hptmem v hv))
  obtain ⟨u, hu, w, hw, huw, hspan, hlab⟩ := tucker hNpos lam hantip
  obtain ⟨i, hidef⟩ : ∃ i, i = (lam w).1 := ⟨_, rfl⟩
  have hlw : lam w = (i, (lam w).2) := by rw [hidef]
  have hlu : lam u = (i, !(lam w).2) := by rw [hlab, negLabel, hidef]
  have hεu : ε ≤ ‖g (pt u)‖ := hlow _ (hptmem u hu)
  have hεw : ε ≤ ‖g (pt w)‖ := hlow _ (hptmem w hw)
  have hkey : 2 * ε ≤ |g (pt u) i - g (pt w) i| := by
    cases hb : (lam w).2
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, false) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, true) := by
        rw [← hlamdef u, hlu, hb, Bool.not_false]
      have h1 : g (pt w) i ≤ -‖g (pt w)‖ := CubeLabel.le_neg_norm_of_label_false hn hw'
      have h2 : ‖g (pt u)‖ ≤ g (pt u) i := CubeLabel.norm_le_of_label_true hn hu'
      linarith [le_abs_self (g (pt u) i - g (pt w) i)]
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, true) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, false) := by
        rw [← hlamdef u, hlu, hb, Bool.not_true]
      have h1 : ‖g (pt w)‖ ≤ g (pt w) i := CubeLabel.norm_le_of_label_true hn hw'
      have h2 : g (pt u) i ≤ -‖g (pt u)‖ := CubeLabel.le_neg_norm_of_label_false hn hu'
      linarith [neg_abs_le (g (pt u) i - g (pt w) i)]
  have hdistpt : dist (pt u) (pt w) < δ := by
    have hle : dist (pt u) (pt w) ≤ 1 / (N : ℝ) := by
      refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
      have h1 : u j ≤ w j := Pi.le_def.1 huw j
      have h2 : w j - u j ≤ 1 := hspan j
      have hr : |(u j : ℝ) - (w j : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor
        · have h3 : (w j : ℝ) - (u j : ℝ) ≤ 1 := by exact_mod_cast h2
          linarith
        · have h3 : (u j : ℝ) ≤ (w j : ℝ) := by exact_mod_cast h1
          linarith
      rw [Real.dist_eq, hpt, hpt, div_sub_div_same, abs_div, abs_of_pos hNreal]
      gcongr
    linarith
  have hdistlt : dist (g (pt u)) (g (pt w)) < 2 * ε :=
    hδ (pt u) (hptmem u hu) (pt w) (hptmem w hw) hdistpt
  have hdistge : 2 * ε ≤ dist (g (pt u)) (g (pt w)) := by
    refine le_trans hkey ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ i
  linarith
namespace CubeSphere
variable {n : ℕ}
noncomputable def lift (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc x (1 - ‖x‖)
@[simp]
theorem lift_castSucc (x : Fin n → ℝ) (j : Fin n) : lift x j.castSucc = x j := by
  simp [lift]
@[simp]
theorem lift_last (x : Fin n → ℝ) : lift x (Fin.last n) = 1 - ‖x‖ := by
  simp [lift]
theorem norm_le_norm_lift (x : Fin n → ℝ) : ‖x‖ ≤ ‖lift x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have h := norm_le_pi_norm (lift x) j.castSucc
  rwa [lift_castSucc] at h
theorem abs_one_sub_norm_le (x : Fin n → ℝ) : |1 - ‖x‖| ≤ ‖lift x‖ := by
  have h := norm_le_pi_norm (lift x) (Fin.last n)
  rwa [lift_last, Real.norm_eq_abs] at h
theorem half_le_norm_lift (x : Fin n → ℝ) : (1 : ℝ) / 2 ≤ ‖lift x‖ := by
  have h1 := norm_le_norm_lift x
  have h2 := abs_one_sub_norm_le x
  have h3 := le_abs_self (1 - ‖x‖)
  linarith
theorem norm_lift_pos (x : Fin n → ℝ) : 0 < ‖lift x‖ :=
  lt_of_lt_of_le (by norm_num) (half_le_norm_lift x)
theorem lift_neg_of_norm_eq_one {x : Fin n → ℝ} (hx : ‖x‖ = 1) : lift (-x) = -(lift x) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [hx]
  | cast j => simp
theorem continuous_lift : Continuous (lift : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases <;> simp only [lift_last, lift_castSucc] <;> fun_prop
noncomputable def proj (x : Fin n → ℝ) : Fin (n + 1) → ℝ := ‖lift x‖⁻¹ • lift x
theorem norm_proj (x : Fin n → ℝ) : ‖proj x‖ = 1 := by
  rw [proj, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt (norm_lift_pos x))]
theorem proj_neg_of_norm_eq_one {x : Fin n → ℝ} (hx : ‖x‖ = 1) : proj (-x) = -(proj x) := by
  rw [proj, proj, lift_neg_of_norm_eq_one hx, norm_neg, smul_neg]
theorem continuous_proj : Continuous (proj : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  exact ((continuous_norm.comp continuous_lift).inv₀
    (fun x => (norm_lift_pos x).ne')).smul continuous_lift
end CubeSphere
end
theorem OMA.odd_zero (m : ℕ) : OddZero m := by
  intro F hf ho
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => 1, ?_, funext fun i => Fin.elim0 i⟩
    intro h
    have := congrFun h 0
    norm_num at this
  · let g := fun x : Fin m → ℝ => F (CubeSphere.proj x)
    have hg : Continuous g := hf.comp CubeSphere.continuous_proj
    obtain ⟨x, -, hgx⟩ := borsukUlam_cube hm g hg.continuousOn (fun y hy => by
      dsimp [g]
      rw [CubeSphere.proj_neg_of_norm_eq_one hy, ho])
    refine ⟨CubeSphere.proj x, ?_, hgx⟩
    intro h
    have := CubeSphere.norm_proj x
    rw [h, norm_zero] at this
    norm_num at this
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Wall
-- WallRay
abbrev U := Polynomial ℝ
set_option maxHeartbeats 1600000 in
theorem prop_of_wron {a b : U} (ha : a ≠ 0) (h : wronskian a b = 0) :
    ∃ r : ℝ, b = C r * a := by
  have hne : {x : ℝ | a.eval x ≠ 0}.Nonempty := by
    by_contra! hn
    apply ha
    apply Polynomial.funext
    intro x
    simpa using Set.notMem_empty x ∘ (congrArg (fun s : Set ℝ => x ∈ s) hn |>.mp)
  obtain ⟨l,u,hu,hI⟩ := (isOpen_ne_fun a.continuous continuous_const).exists_Ioo_subset hne
  let f := fun x : ℝ => b.eval x / a.eval x
  have hf (x : ℝ) (hx : x ∈ Set.Ioo l u) : HasDerivAt f 0 x := by
    have e := congrArg (Polynomial.eval x) h
    simp only [wronskian, eval_sub, eval_mul, eval_zero] at e
    have hd := (b.hasDerivAt x).div (a.hasDerivAt x) (hI hx)
    rw [show (derivative b).eval x * a.eval x - b.eval x * (derivative a).eval x = 0 by
      linarith, zero_div] at hd
    exact hd
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr hu
  refine ⟨f t, Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hu).mono ?_)⟩
  intro x hx
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) isPreconnected_Ioo
    (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hf y hy).deriv) hx ht
  simp only [Set.mem_ofPred_eq, eval_mul,eval_C]
  exact (div_eq_iff (hI hx)).mp eq
def G (a b : U) : U :=
  a * derivative (wronskian a b) - 2 * derivative a * wronskian a b
def H (a b : U) : U := 2 * a * wronskian a b + X * G a b
def obs (a b : U) : U := wronskian (G a b) (H a b)
set_option maxHeartbeats 1600000 in
theorem frac_of_obs {a b : U} (ha : a ≠ 0) (h : obs a b = 0) :
    ∃ p q r s : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧
        (C p + C q * X) * b = (C r + C s * X) * a := by
  have hsq := pow_ne_zero 2 ha
  have eg : wronskian (a^2) (wronskian a b) = a * G a b := by
    simp only [G, wronskian, sq, derivative_mul]
    ring
  by_cases hg : G a b = 0
  · obtain ⟨s,hs⟩ := prop_of_wron hsq (eg.trans (by rw [hg,mul_zero]))
    have e : wronskian a (b - C s * X * a) = 0 := by
      rw [show wronskian a (b - C s * X * a) = wronskian a b - C s * a^2 by
        simp only [wronskian, map_sub, derivative_mul, derivative_X, derivative_C]
        ring, hs, sub_self]
    obtain ⟨r,hr⟩ := prop_of_wron ha e
    refine ⟨1,0,r,s,Or.inl one_ne_zero,?_⟩
    rw [map_one,map_zero]
    linear_combination hr
  obtain ⟨t,ht⟩ := prop_of_wron hg h
  have eq : wronskian (a^2) (wronskian a ((X - C t)*b)) = 0 := by
    rw [show wronskian (a^2) (wronskian a ((X-C t)*b)) =
        a * (H a b - C t * G a b) by
      simp only [H, G, wronskian, sq, derivative_mul, map_add, map_sub,
        derivative_C, derivative_X, map_zero, derivative_one]
      ring, ht, sub_self, mul_zero]
  obtain ⟨s,hs⟩ := prop_of_wron hsq eq
  have e : wronskian a ((X - C t)*b - C s * X * a) = 0 := by
    rw [show wronskian a ((X - C t)*b - C s * X * a) =
        wronskian a ((X - C t)*b) - C s * a^2 by
      simp only [wronskian, map_sub, derivative_mul, derivative_X, derivative_C]
      ring, hs, sub_self]
  obtain ⟨r,hr⟩ := prop_of_wron ha e
  refine ⟨-t,1,r,s,Or.inr one_ne_zero,?_⟩
  rw [map_neg,map_one]
  linear_combination hr
theorem single_of_obs {a b : U} (hb : b ≠ 0) (h : obs a b = 0)
    {t u : ℝ} (ht : a.eval t ≠ 0) (hu : a.eval u ≠ 0)
    (hbt : b.eval t = 0) (hbu : b.eval u = 0) : t = u := by
  obtain ⟨p,q,r,s,hpq,e⟩ := frac_of_obs (a := a) (by rintro rfl; simp at ht) h
  have root (x : ℝ) (hx : a.eval x ≠ 0) (hy : b.eval x = 0) : r + s*x = 0 := by
    have he := congrArg (eval x) e
    simpa [hy,hx] using he.symm
  by_contra htu
  have hs : s = 0 := (mul_eq_zero.mp (show s*(t-u) = 0 by
    linarith only [root t ht hbt,root u hu hbu])).resolve_right (sub_ne_zero.mpr htu)
  have hr := root t ht hbt
  simp only [hs,zero_mul,add_zero] at hr
  rw [hr,hs,map_zero,zero_mul,add_zero,zero_mul] at e
  have hz := (mul_eq_zero.mp e).resolve_right hb
  have hp := congrArg (eval 0) hz
  have hq := congrArg (eval 1) hz
  simp at hp
  simp [hp] at hq
  exact hpq.elim (· hp) (· hq)
end Erdos89.Wall
end
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Wall
theorem obs_change (a b : U) (r s : ℝ) :
    obs a (C r*b + C s*a) = C r^2 * obs a b := by
  have hw : wronskian a (C r*b + C s*a) = C r * wronskian a b := by
    simp only [wronskian, map_add, derivative_mul, derivative_C]
    ring
  have hg : G a (C r*b + C s*a) = C r * G a b := by
    rw [G,hw,G,derivative_mul,derivative_C]
    ring
  have hh : H a (C r*b + C s*a) = C r * H a b := by
    rw [H,hw,hg,H]
    ring
  unfold obs
  rw [hg,hh]
  simp only [wronskian,derivative_mul,derivative_C]
  ring
def jet (A A₁ A₂ B₁ B₂ B₃ : ℝ) :=
  2*A^2*B₁*B₃ - 6*A*B₁^2*A₂ - 3*(A^2*B₂ - 2*A*B₁*A₁)*B₂
set_option maxHeartbeats 1000000 in
theorem obs_eval {a b : U} {t : ℝ} (hb : b.eval t = 0) :
    (obs a b).eval t = -(a.eval t)^2 *
      jet (a.eval t) ((derivative a).eval t) ((derivative (derivative a)).eval t)
        ((derivative b).eval t) ((derivative (derivative b)).eval t)
        ((derivative (derivative (derivative b))).eval t) := by
  simp only [obs,G,H,wronskian,jet,derivative_mul,map_add,map_sub,derivative_X,
    derivative_ofNat,eval_sub,eval_add,eval_mul,eval_zero,eval_one,eval_ofNat,hb]
  ring
theorem w_degree (a b : U) :
    (wronskian a b).natDegree ≤ a.natDegree + b.natDegree := by
  have ha := natDegree_derivative_le a
  have hb := natDegree_derivative_le b
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by omega)
theorem obs_degree {a b : U} {D : ℕ} (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) :
    (obs a b).natDegree ≤ 8*D + 1 := by
  have hw := w_degree a b
  have hd := natDegree_derivative_le (wronskian a b)
  have he := natDegree_derivative_le a
  have hg : (G a b).natDegree ≤ 4*D := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
        (by simp; omega))
  apply (w_degree ..).trans
  suffices (H a b).natDegree ≤ 4*D+1 by omega
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
      (by simp; omega))
  · exact natDegree_mul_le.trans (by simp; omega)
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
abbrev V := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ
def D (v : V) (f : Poly) : Poly := ∑ i, C (v i) * (pderiv i) f
@[simp] theorem D_add (v : V) (f g : Poly) : D v (f + g) = D v f + D v g := by
  simp [D,mul_add,sum_add_distrib]
@[simp] theorem D_C (v : V) (r : ℝ) : D v (C r) = 0 := by simp [D]
theorem D_mul (v : V) (f g : Poly) : D v (f * g) = D v f * g + f * D v g := by
  simp only [D,pderiv_mul,mul_add,sum_add_distrib,sum_mul,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring
@[simp] theorem D_X (v : V) (i) : D v (X i) = C (v i) := by
  simp [D,pderiv_X, Pi.single_apply]
theorem D_comm (v w : V) (f : Poly) : D v (D w f) = D w (D v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [D]
  | add f g hf hg => simp only [D_add,hf,hg]
  | mul_X f i hf =>
    simp only [D_mul,D_add,D_X,D_C,hf]
    ring
theorem add_D (v w : V) (f : Poly) : D (v+w) f = D v f + D w f := by
  simp [D,add_mul,sum_add_distrib]
theorem scale_D (r : ℝ) (v : V) (f : Poly) : D (r • v) f = C r * D v f := by
  simp [D, mul_sum, mul_assoc]
theorem D_cmul (v : V) (r : ℝ) (f : Poly) : D v (C r*f) = C r * D v f := by
  simp [D_mul]
theorem partial_degree (f : Poly) (i : Fin 3) :
    ((pderiv i) f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => unfold totalDegree
  apply Finset.sup_le
  intro s hs
  have he : s + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hs
    exact mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have h := le_totalDegree he
  simp only [Finsupp.sum_fintype _ (fun (_ : Fin 3) (a : ℕ) => a) (by simp),Finsupp.add_apply,sum_add_distrib,
    Finsupp.single_apply] at h ⊢
  simp at h
  change _ ≤ f.totalDegree - 1
  omega
theorem D_degree (f : Poly) (v : V) : (D v f).totalDegree ≤ f.totalDegree := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (partial_degree ..).trans (Nat.sub_le ..)
theorem some_partial {f : Poly} (h : f.totalDegree ≠ 0) :
    ∃ i : Fin 3, pderiv i f ≠ 0 := by
  by_contra! hn
  apply h
  apply totalDegree_eq_zero_iff_eq_C.mpr
  ext s
  rw [coeff_C]
  split_ifs with e
  · rw [e]
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp (Ne.symm e)
  have he : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr hi)
  have eq := coeff_pderiv (i := i) f (s - Finsupp.single i 1)
  rw [tsub_add_cancel_of_le he,hn,coeff_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (by positivity)
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
structure Ray where
  b : V
  v : V
  zero : b 0 = 0
  one : v 0 = 1
namespace Ray
variable (l : Ray)
def atT (t : ℝ) : V := fun i => l.b i + t*l.v i
@[simp] theorem height (t : ℝ) : l.atT t 0 = t := by
  simp [atT,l.zero,l.one]
def On (x : V) := l.atT (x 0) = x
theorem eq_of_v {l m : Ray} {x : V} (hl : l.On x) (hm : m.On x) (h : l.v = m.v) :
    l = m := by
  have e : l.b = m.b := by
    funext i
    have a := congrFun (hl.trans hm.symm) i
    dsimp only [atT] at a
    rw [h] at a
    exact add_right_cancel a
  cases l; cases m; congr
def line : Poly →+* U :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i))
@[simp] theorem line_C (a : ℝ) : l.line (C a) = Polynomial.C a := by
  simp [line]
@[simp] theorem line_X (i) : l.line (X i) =
    Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i) := by simp [line]
theorem ev (f : Poly) (t : ℝ) :
    (l.line f).eval t = eval (l.atT t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [hf,atT]; exact Or.inl (mul_comm ..)
theorem deriv (f : Poly) : Polynomial.derivative (l.line f) = l.line (D l.v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.derivative_mul,D_mul,map_add,map_mul,map_mul,D_X,hf]
    simp [Polynomial.derivative_mul]
theorem deg (f : Poly) : (l.line f).natDegree ≤ f.totalDegree := by
  have hd (i : Fin 3) :
      (Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i)).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  unfold line
  rw [eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans _ (le_totalDegree hs)
  apply sum_le_sum
  intro i _
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (hd i))
def normal (f : Poly) (w : V) : U := l.line (D w f)
theorem normal_combo (f : Poly) (x y z : V) (r s t : ℝ) :
    l.normal f (r • x + s • y + t • z) =
      Polynomial.C r * l.normal f x + Polynomial.C s * l.normal f y +
      Polynomial.C t * l.normal f z := by
  simp only [normal,add_D,scale_D,map_add,map_mul,line_C]
theorem normal_degree (f : Poly) (w : V) :
    (l.normal f w).natDegree ≤ f.totalDegree :=
  (l.deg _).trans (D_degree ..)
end Ray
end Erdos89.Wall
end
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Wall
-- JetTransfer
def quad {R : Type} [CommRing R] (a b q r s : R) : R :=
  a^2*q - 2*a*b*r + b^2*s
def cube {R : Type} [CommRing R] (a b i j k l : R) : R :=
  a^3*i - 3*a^2*b*j + 3*a*b^2*k - b^3*l
def test {R : Type} [CommRing R] (c q t u r : R) : R :=
  4*c^2*t - 6*c*q*u + 3*q^2*r
def flec (a b q r s i j k l : U) : U :=
  test (wronskian a b) (quad a b q r s) (cube a b i j k l)
    (quad a b (derivative q) (derivative r) (derivative s))
    (a * derivative (derivative b) - b * derivative (derivative a))
variable {a b q r s i j k l : U} {t : ℝ}
theorem test_deriv {c p v y z : U} (hp : p.eval t = 0) (hv : v.eval t = 0) :
    (derivative (test c p v y z)).eval t =
    4 * (c.eval t)^2 * (derivative v).eval t -
    6 * c.eval t * (derivative p).eval t * y.eval t := by
  simp only [test,sq,map_sub,map_add,derivative_mul,derivative_ofNat,
    eval_mul,eval_sub,eval_add,eval_zero,eval_ofNat,hp,hv]
  ring
theorem flec_deriv (hb : b.eval t = 0) (hq : q.eval t = 0) (hi : i.eval t = 0) :
    (derivative (flec a b q r s i j k l)).eval t =
    2*(a.eval t)^3*(derivative b).eval t *
      jet (a.eval t) (r.eval t) (j.eval t) ((derivative b).eval t)
        ((derivative q).eval t) ((derivative i).eval t) := by
  unfold flec
  rw [test_deriv (by simp [quad,hb,hq]) (by simp [cube,hb,hi])]
  simp only [wronskian,quad,cube,jet,show ∀ p : U, p^3 = p*p*p from fun p => by ring,
    sq,map_sub,map_add,derivative_mul,derivative_ofNat,eval_mul,eval_add,
    eval_sub,eval_zero,eval_ofNat,hb,hq,hi]
  ring
private theorem ddeg {f : U} {n : ℕ} (h : f.natDegree ≤ n) :
    (derivative f).natDegree ≤ n := (natDegree_derivative_le f).trans ((Nat.sub_le ..).trans h)
private theorem mdeg {f g : U} {m n : ℕ} (h : f.natDegree ≤ m) (i : g.natDegree ≤ n) :
    (f*g).natDegree ≤ m+n := natDegree_mul_le.trans (Nat.add_le_add h i)
private theorem pdeg {f : U} {m : ℕ} (n : ℕ) (h : f.natDegree ≤ m) :
    (f^n).natDegree ≤ n*m := natDegree_pow_le.trans (Nat.mul_le_mul_left n h)
set_option maxHeartbeats 1600000 in
theorem flec_degree {d : ℕ} (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hr : r.natDegree ≤ d) (hs : s.natDegree ≤ d)
    (hi : i.natDegree ≤ d) (hj : j.natDegree ≤ d) (hk : k.natDegree ≤ d)
    (hl : l.natDegree ≤ d) : (flec a b q r s i j k l).natDegree ≤ 8*d := by
  have m {u v w : U} (hu : u.natDegree ≤ d) (hv : v.natDegree ≤ d)
      (hw : w.natDegree ≤ d) : (quad a b u v w).natDegree ≤ 3*d := by
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le _ _).trans
      exact max_le ((mdeg (pdeg 2 ha) hu).trans (by omega))
        ((mdeg (mdeg (mdeg (show (2:U).natDegree ≤ 0 by simp) ha) hb) hv).trans (by omega))
    · exact (mdeg (pdeg 2 hb) hw).trans (by omega)
  have m3 : (3:U).natDegree ≤ 0 := by simp
  have h : (cube a b i j k l).natDegree ≤ 4*d := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_add_le_of_degree_le
      · apply (natDegree_sub_le _ _).trans
        exact max_le ((mdeg (pdeg 3 ha) hi).trans (by omega))
          ((mdeg (mdeg (mdeg m3 (pdeg 2 ha)) hb) hj).trans (by omega))
      · exact (mdeg (mdeg (mdeg m3 ha) (pdeg 2 hb)) hk).trans (by omega)
    · exact (mdeg (pdeg 3 hb) hl).trans (by omega)
  have hv : (wronskian a b).natDegree ≤ 2*d := (w_degree ..).trans (by omega)
  have ht : (a*derivative (derivative b) - b*derivative (derivative a)).natDegree ≤ 2*d :=
    (natDegree_sub_le ..).trans (max_le ((mdeg ha (ddeg (ddeg hb))).trans (by omega))
      ((mdeg hb (ddeg (ddeg ha))).trans (by omega)))
  have hm := m hq hr hs
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le _ _).trans
    exact max_le ((mdeg (mdeg (show (4:U).natDegree ≤ 0 by simp) (pdeg 2 hv)) h).trans (by omega))
      ((mdeg (mdeg (mdeg (show (6:U).natDegree ≤ 0 by simp) hv) hm)
        (m (ddeg hq) (ddeg hr) (ddeg hs))).trans (by omega))
  · exact (mdeg (mdeg m3 (pdeg 2 hm)) ht).trans (by omega)
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
def N (f : Poly) (x v : V) := eval x (D v f)
def II (f : Poly) (x v w : V) := eval x (D v (D w f))
def III (f : Poly) (x v w z : V) := eval x (D v (D w (D z f)))
variable (f : Poly) (x v w z : V) (a b : ℝ)
theorem flip₂ : II f x v w = II f x w v := by unfold II; rw [D_comm]
theorem flip₃ : III f x v w z = III f x w v z := by unfold III; rw [D_comm v w]
theorem switch₃ : III f x v w z = III f x v z w := by unfold III; rw [D_comm w z]
theorem N_combo : N f x (a • v + b • w) = a*N f x v + b*N f x w := by
  simp only [N,add_D,scale_D,map_add,map_mul,eval_C]
theorem II_combo : II f x z (a • v + b • w) = a*II f x z v + b*II f x z w := by
  simp only [II,add_D,scale_D,D_add,D_cmul,map_add,map_mul,eval_C]
theorem II_square : II f x (a • v + b • w) (a • v + b • w) =
    a^2*II f x v v + 2*a*b*II f x v w + b^2*II f x w w := by
  rw [II_combo,flip₂,flip₂ f x _ w,II_combo,II_combo,flip₂ f x w v]
  ring
theorem III_combo (u : V) : III f x z u (a • v + b • w) =
    a*III f x z u v + b*III f x z u w := by
  simp only [III,add_D,scale_D,D_add,D_cmul,map_add,map_mul,eval_C]
theorem III_square : III f x z (a • v + b • w) (a • v + b • w) =
    a^2*III f x z v v + 2*a*b*III f x z v w + b^2*III f x z w w := by
  rw [III_combo,switch₃,switch₃ f x z _ w,III_combo,III_combo,switch₃ f x z w v]
  ring
theorem III_cube : III f x (a • v + b • w) (a • v + b • w) (a • v + b • w) =
    a^3*III f x v v v + 3*a^2*b*III f x v v w +
    3*a*b^2*III f x v w w + b^3*III f x w w w := by
  rw [III_square,flip₃,flip₃ f x _ v w,flip₃ f x _ w w,switch₃,switch₃ f x v _ w,
    switch₃ f x w _ w,III_combo,III_combo,III_combo,switch₃ f x v w v,
    switch₃ f x w w v,flip₃ f x w v w]
  ring
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
theorem N_three (f : Poly) (x v w z : V) (a b c : ℝ) :
    N f x (a • v + b • w + c • z) = a*N f x v + b*N f x w + c*N f x z := by
  simp only [N,add_D,scale_D,map_add,map_mul,eval_C]
set_option maxHeartbeats 1600000 in
theorem frame (v w e : V) (hv : v 0 = 1) (hw : w 0 = 1) (hn : v ≠ w)
    (hc : ∀ a b c : ℝ, a • v + b • w + c • e = 0 → c = 0) (z : V) :
    ∃ a b c : ℝ, a • v + b • w + c • e = z := by
  have hi : LinearIndependent ℝ ![v,w,e] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc] at hg
    change g 0 • v + g 1 • w + g 2 • e = 0 at hg
    have he := hc _ _ _ hg
    rw [he,zero_smul,add_zero] at hg
    have hh := congrFun hg 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,hw,mul_one,Pi.zero_apply] at hh
    have hg1 : g 1 = -g 0 := by linarith
    rw [hg1,neg_smul,← sub_eq_add_neg,← smul_sub] at hg
    have hg0 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn)
    fin_cases i <;> simp [he,hg1,hg0]
  have htop := hi.span_eq_top_of_card_eq_finrank (by simp [V])
  simp only [Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union] at htop
  apply Submodule.mem_span_triple.mp
  rw [htop]
  exact Submodule.mem_top
structure Cross (l m : Ray) (f : Poly) (x : V) : Prop where
  left : l.On x
  right : m.On x
  ne : l ≠ m
  vanish : l.line f = 0
  other : m.line f = 0
namespace Cross
variable {l m : Ray} {f : Poly} {x : V} (c : Cross l m f x)
include c
theorem swap : Cross m l f x := ⟨c.right,c.left,c.ne.symm,c.other,c.vanish⟩
theorem zero : N f x l.v = 0 ∧ II f x l.v l.v = 0 ∧ III f x l.v l.v l.v = 0 := by
  unfold N II III
  rw [← c.left]
  simp only [← Ray.ev,← Ray.deriv,c.vanish,map_zero,Polynomial.eval_zero,and_self]
theorem basis {e : V} (he : N f x e ≠ 0) (z : V) :
    ∃ a b d : ℝ, a • l.v + b • m.v + d • e = z := by
  apply frame _ _ _ l.one m.one (fun h => c.ne (Ray.eq_of_v c.left c.right h)) _ z
  intro a b d h
  have hN := N_three f x l.v m.v e a b d
  rw [h,c.zero.1,c.swap.zero.1] at hN
  rw [show N f x 0 = 0 by simp [N,D]] at hN
  simpa [he] using hN.symm
theorem tangent {e : V} (he : N f x e ≠ 0) {z : V} (hz : N f x z = 0) :
    ∃ a b : ℝ, a • l.v + b • m.v = z := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he z
  rw [N_three,c.zero.1,c.swap.zero.1] at hz
  have hd : d = 0 := by simpa [he] using hz
  exact ⟨a,b,by simp [hd]⟩
theorem contact {e : V} (he : N f x e ≠ 0) {z : V} (hz : N f x z = 0) :
    test (II f x l.v z) (II f x z z) (III f x z z z)
      (III f x l.v z z) (III f x l.v l.v z) = 0 := by
  obtain ⟨a,b,rfl⟩ := c.tangent he hz
  rw [II_combo,II_square,III_cube,III_square,III_combo,c.zero.2.1,
    c.zero.2.2,c.swap.zero.2.1,c.swap.zero.2.2]
  unfold test
  ring
end Cross
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
namespace Ray
variable (l : Ray) (f : Poly) (e w : V)
def second (w u : V) : U := l.line (D w (D u f))
def third (w u v : V) : U := l.line (D w (D u (D v f)))
def contact : U := flec (l.normal f e) (l.normal f w) (l.second f w w)
  (l.second f w e) (l.second f e e) (l.third f w w w) (l.third f w w e)
  (l.third f w e e) (l.third f e e e)
theorem second_degree (u : V) : (l.second f w u).natDegree ≤ f.totalDegree :=
  (l.normal_degree ..).trans (D_degree ..)
theorem third_degree (u v : V) : (l.third f w u v).natDegree ≤ f.totalDegree :=
  (l.second_degree ..).trans (D_degree ..)
theorem contact_degree : (l.contact f e w).natDegree ≤ 8*f.totalDegree :=
  flec_degree (l.normal_degree ..) (l.normal_degree ..) (l.second_degree ..)
    (l.second_degree ..) (l.second_degree ..) (l.third_degree ..) (l.third_degree ..)
    (l.third_degree ..) (l.third_degree ..)
variable {l f e w}
theorem contact_eval {x : V} (h : l.On x) (f : Poly) (e w : V) :
    (l.contact f e w).eval (x 0) =
      let z := N f x e • w + (-N f x w) • e
      test (II f x l.v z) (II f x z z) (III f x z z z)
        (III f x l.v z z) (III f x l.v l.v z) := by
  unfold On at h
  dsimp only
  rw [II_combo,II_square,III_cube,III_square,III_combo]
  simp only [contact,flec,quad,cube,test,normal,second,third,Polynomial.wronskian,Ray.deriv,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Ray.ev,h,N,II,III]
  ring
end Ray
namespace Cross
variable {l m : Ray} {f : Poly} {x e : V} (c : Cross l m f x)
include c
theorem van_contact (he : N f x e ≠ 0) (w : V) :
    (l.contact f e w).eval (x 0) = 0 := by
  rw [Ray.contact_eval c.left]
  apply c.contact he
  rw [N_combo]
  ring
theorem nonflat (he : N f x e ≠ 0) (hz : II f x l.v m.v = 0) (w : V) :
    (Polynomial.wronskian (l.normal f e) (l.normal f w)).eval (x 0) = 0 := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he w
  rw [Ray.normal_combo (f := f)]
  have ei : l.normal f l.v = 0 := by
    rw [Ray.normal,← Ray.deriv,c.vanish,map_zero]
  have ej : (l.normal f m.v).eval (x 0) = 0 := by
    rw [Ray.normal, Ray.ev,c.left]; exact c.swap.zero.1
  have ek : (Polynomial.derivative (l.normal f m.v)).eval (x 0) = 0 := by
    rw [Ray.normal, Ray.deriv, Ray.ev,c.left]; exact hz
  simp only [Polynomial.wronskian,ei,Polynomial.derivative_mul,Polynomial.derivative_C,
    map_add,map_zero,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
    Polynomial.eval_sub,ej,ek]
  ring
end Cross
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
namespace Cross
variable {l m : Ray} {f : Poly} {x e : V} (c : Cross l m f x)
include c
set_option maxHeartbeats 1600000 in
theorem transfer (he : N f x e ≠ 0) (hg : II f x l.v m.v ≠ 0)
    (hf : m.contact f e l.v = 0) :
    (obs (l.normal f e) (l.normal f m.v)).eval (x 0) = 0 := by
  have hz := c.zero
  have hb : (m.normal f l.v).eval (x 0) = 0 := by
    rw [Ray.normal,Ray.ev,c.right]; exact hz.1
  have hq : (m.second f l.v l.v).eval (x 0) = 0 := by
    rw [Ray.second,Ray.ev,c.right]; exact hz.2.1
  have hi : (m.third f l.v l.v l.v).eval (x 0) = 0 := by
    rw [Ray.third,Ray.ev,c.right]; exact hz.2.2
  unfold Ray.contact at hf
  have hd := congrArg (fun p : U => (Polynomial.derivative p).eval (x 0)) hf
  rw [flec_deriv hb hq hi,map_zero,Polynomial.eval_zero] at hd
  have hm := c.right
  have hl := c.left
  unfold Ray.On at hm hl
  simp only [Ray.normal,Ray.second,Ray.third,Ray.deriv,Ray.ev,hm] at hd
  rw [D_comm m.v l.v,D_comm m.v l.v (D l.v f),D_comm m.v l.v (D l.v (D l.v f)),
    D_comm m.v l.v f,D_comm m.v l.v (D l.v f),D_comm m.v l.v f] at hd
  have hc : 2 * (eval x (D e f))^3 * eval x (D l.v (D m.v f)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ he)) hg
  have hx := (mul_eq_zero.mp hd).resolve_left hc
  rw [obs_eval (by rw [Ray.normal,Ray.ev,hl]; exact c.swap.zero.1)]
  simp only [Ray.normal,Ray.deriv,Ray.ev,hl,hx,mul_zero]
theorem transfer_all (he : N f x e ≠ 0) (hg : II f x l.v m.v ≠ 0)
    (hf : m.contact f e l.v = 0) (z : V) :
    (obs (l.normal f e) (l.normal f z)).eval (x 0) = 0 := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he z
  have ei : l.normal f l.v = 0 := by
    rw [Ray.normal,← Ray.deriv,c.vanish,map_zero]
  rw [Ray.normal_combo,ei,mul_zero,zero_add,obs_change,Polynomial.eval_mul,
    c.transfer he hg hf,mul_zero]
end Cross
end Erdos89.Wall
end
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Wall
-- WallBudget
def common (p : V → U) (t : ℝ) : Prop := (∀ w, (p w).eval t = 0) → ∀ w, p w = 0
theorem common_outside (p : V → U) (n : ℕ) (h : ∀ w, (p w).natDegree ≤ n) :
    ∃ S : Finset ℝ, S.card ≤ n ∧ ∀ t ∉ S, common p t := by
  by_cases h0 : ∀ w, p w = 0
  · exact ⟨∅, by simp,fun _ _ _ => h0⟩
  push Not at h0
  obtain ⟨w,hw⟩ := h0
  exact ⟨(p w).roots.toFinset, (Multiset.toFinset_card_le ..).trans
    ((card_roots' ..).trans (h w)),fun _ ht hz => (ht (Multiset.mem_toFinset.mpr
    ((mem_roots hw).mpr (hz w)))).elim⟩
structure Sheet where
  f : Poly
  e : V
namespace Sheet
variable (s : Sheet) (l : Ray)
def flat (w : V) := wronskian (l.normal s.f s.e) (l.normal s.f w)
def check (w : V) := obs (l.normal s.f s.e) (l.normal s.f w)
structure Clear (t : ℝ) : Prop where
  t₁ : common (s.flat l) t
  t₂ : common (s.check l) t
  t₃ : common (l.contact s.f s.e) t
theorem filter_out : ∃ S : Finset ℝ, S.card ≤ 18*s.f.totalDegree+1 ∧ ∀ t ∉ S, s.Clear l t := by
  obtain ⟨A,hA,a⟩ := common_outside (s.flat l) (2*s.f.totalDegree)
    (fun w => (w_degree ..).trans (by
      have := l.normal_degree s.f w; have := l.normal_degree s.f s.e; omega))
  obtain ⟨B,hB,b⟩ := common_outside (s.check l) (8*s.f.totalDegree+1)
    (fun _ => obs_degree (l.normal_degree ..) (l.normal_degree ..))
  obtain ⟨C,hC,c⟩ := common_outside (l.contact s.f s.e) (8*s.f.totalDegree) (l.contact_degree s.f s.e)
  refine ⟨A ∪ B ∪ C,(card_union_le ..).trans ?_,fun t ht => ?_⟩
  · have := card_union_le A B
    omega
  · simp only [notMem_union] at ht
    exact ⟨a t ht.1.1,b t ht.1.2,c t ht.2⟩
structure Good (x : V) : Prop where
  onRay : l.On x
  contained : l.line s.f = 0
  nz : N s.f x s.e ≠ 0
  clean : s.Clear l (x 0)
end Sheet
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
structure Gate (P : Poly) where
  atPt : V → Sheet
  atLine : Ray → Sheet
  out : Ray → Finset ℝ
  loss (l : Ray) : (out l).card ≤ 19*P.totalDegree + 1
  good {l : Ray} {x : V} : eval x P = 0 → l.On x → x 0 ∉ out l →
    atPt x = atLine l ∧ (atLine l).Good l x
theorem basic_gate (P : Poly) (hp : P ≠ 0) (hd : P.totalDegree = 0) :
    Nonempty (Gate P) := by
  let s : Sheet := ⟨0,0⟩
  refine ⟨fun _ => s,fun _ => s,fun _ => ∅,by simp,?_⟩
  intro l x he
  exfalso
  apply hp
  rw [totalDegree_eq_zero_iff_eq_C.mp hd] at he ⊢
  rw [eval_C] at he
  rw [he,map_zero]
set_option maxHeartbeats 1600000 in
theorem next_gate (P : Poly) (e : V) (g : Gate (D e P))
    (h : (D e P).totalDegree < P.totalDegree) : Nonempty (Gate P) := by
  let s : Sheet := ⟨P,e⟩
  choose E hE he using s.filter_out
  let out (l : Ray) : Finset ℝ :=
    if l.line P ≠ 0 then (l.line P).roots.toFinset
    else if l.line (D e P) ≠ 0 then (l.line (D e P)).roots.toFinset ∪ E l
    else g.out l
  refine ⟨fun x => if eval x (D e P) ≠ 0 then s else g.atPt x,
    fun l => if l.line (D e P) ≠ 0 then s else g.atLine l,out,?_,?_⟩
  · intro l
    dsimp only [out]
    split
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((l.deg _).trans (by omega)))
    split
    · have ha := hE l
      change (E l).card ≤ 18*P.totalDegree+1 at ha
      have hb := ((Polynomial.card_roots' _).trans (l.deg (D e P)))
      have hc := (Multiset.toFinset_card_le _).trans hb
      exact (card_union_le ..).trans (by omega)
    · exact (g.loss l).trans (by omega)
  · intro l x hx hl ho
    change l.atT (x 0) = x at hl
    dsimp only [out] at ho
    by_cases hp : l.line P ≠ 0
    · rw [if_pos hp] at ho
      exact (ho (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
        ((l.ev _ _).trans (by rw [hl,hx]))))).elim
    rw [if_neg hp] at ho
    by_cases hu : l.line (D e P) ≠ 0
    · rw [if_pos hu,notMem_union] at ho
      have hv : eval x (D e P) ≠ 0 := fun h0 => ho.1 (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hu).mpr ((l.ev _ _).trans (by rw [hl,h0]))))
      rw [if_pos hu,if_pos hv]
      exact ⟨rfl, hl,not_not.mp hp,hv,he _ _ ho.2⟩
    · rw [if_neg hu] at ho
      have hv : eval x (D e P) = 0 := by
        rw [← hl,← l.ev,not_not.mp hu,Polynomial.eval_zero]
      rw [if_neg hu, if_neg (not_ne_iff.mpr hv)]
      exact g.good hv hl ho
theorem gate_exists (P : Poly) (hp : P ≠ 0) : Nonempty (Gate P) := by
  by_cases h : P.totalDegree = 0
  · exact basic_gate P hp h
  obtain ⟨i,hi⟩ := some_partial h
  let e : V := Pi.single i 1
  have eD : D e P = pderiv i P := by simp [D,e,Pi.single_apply]
  have hd : (D e P).totalDegree < P.totalDegree := by
    rw [eD]
    exact (partial_degree ..).trans_lt (by omega)
  exact next_gate P e (Classical.choice (gate_exists (D e P) (eD.symm ▸ hi))) hd
termination_by P.totalDegree
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
def Span (l m k : Ray) : Prop := ∃ a b : ℝ, a • l.v + b • m.v = k.v
variable {P : Poly} (g : Gate P)
namespace Gate
def Rigid (l : Ray) : Prop := ∀ w, (g.atLine l).flat l w = 0
structure Hit (l : Ray) (x : V) : Prop where
  wall : eval x P = 0
  onRay : l.On x
  ok : x 0 ∉ g.out l
structure Join (l m : Ray) (x : V) : Prop where
  left : g.Hit l x
  right : g.Hit m x
  ne : l ≠ m
variable {g} {l m k : Ray} {x y : V}
theorem Hit.good (h : g.Hit l x) : (g.atLine l).Good l x :=
  (g.good h.wall h.onRay h.ok).2
theorem Hit.same (h : g.Hit l x) (i : g.Hit m x) : g.atLine l = g.atLine m :=
  (g.good h.wall h.onRay h.ok).1.symm.trans (g.good i.wall i.onRay i.ok).1
theorem Join.cross (p : g.Join l m x) : Cross l m (g.atLine l).f x := by
  refine ⟨p.left.onRay,p.right.onRay,p.ne,p.left.good.contained,?_⟩
  rw [p.left.same p.right]
  exact p.right.good.contained
theorem Hit.null (h : g.Hit l x) (i : g.Hit m x) :
    ((l.normal (g.atLine l).f m.v).eval (x 0)) = 0 := by
  rw [Ray.normal,Ray.ev,h.onRay,h.same i,← i.onRay,← m.ev,← m.deriv,i.good.contained,
    map_zero,Polynomial.eval_zero]
theorem Join.pencil (p : g.Join l m x) (hk : g.Hit k x) : Span l m k := by
  apply p.cross.tangent p.left.good.nz
  have := p.left.null hk
  rwa [Ray.normal,Ray.ev,p.left.onRay] at this
theorem Join.fixed (p : g.Join l m x) (r : g.Rigid l) (q : g.Join l k y) : Span l m k := by
  have h (z : V) (hz : g.Hit l z) :
      (l.normal (g.atLine l).f (g.atLine l).e).eval (z 0) ≠ 0 := by
    rw [Ray.normal,Ray.ev,hz.onRay]
    exact hz.good.nz
  have hne : l.normal (g.atLine l).f (g.atLine l).e ≠ 0 := by
    intro e
    exact h x p.left (by rw [e,Polynomial.eval_zero])
  obtain ⟨a,ha⟩ := prop_of_wron hne (r k.v)
  have ht := q.left.null q.right
  rw [ha,Polynomial.eval_mul,Polynomial.eval_C] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right (h y q.left)
  apply p.cross.tangent p.left.good.nz
  have hu : (l.normal (g.atLine l).f k.v).eval (x 0) = 0 := by
    rw [ha,hz,map_zero,zero_mul,Polynomial.eval_zero]
  rwa [Ray.normal,Ray.ev,p.left.onRay] at hu
theorem Join.transverse (p : g.Join l m x) (r : ¬g.Rigid l) :
    II (g.atLine l).f x l.v m.v ≠ 0 := fun e =>
  r (p.left.good.clean.t₁ (p.cross.nonflat p.left.good.nz e))
set_option maxHeartbeats 1600000 in
theorem Join.one (p : g.Join l m x) (r : ¬g.Rigid l) (q : g.Join l k y)
    (h : Span l k m) : x = y := by
  have hs := p.left.same p.right
  have hc := p.right.good.clean
  rw [← hs] at hc
  have he := p.left.good.nz
  have hd := p.transverse r
  have hv := p.left.good.clean.t₂ (p.cross.transfer_all he hd
    (hc.t₃ (p.cross.swap.van_contact he) l.v)) m.v
  have hne : l.normal (g.atLine l).f m.v ≠ 0 := by
    intro hz
    apply hd
    have a := congrArg (fun t : U => (Polynomial.derivative t).eval (x 0)) hz
    rw [Ray.normal,Ray.deriv,Ray.ev,p.left.onRay,map_zero,Polynomial.eval_zero] at a
    exact a
  have hu (z : V) (hz : g.Hit l z) :
      (l.normal (g.atLine l).f (g.atLine l).e).eval (z 0) ≠ 0 := by
    rw [Ray.normal,Ray.ev,hz.onRay]
    exact hz.good.nz
  have ht : (l.normal (g.atLine l).f m.v).eval (y 0) = 0 := by
    obtain ⟨a,b,h⟩ := h
    have h₁ := q.left.null q.left
    have h₂ := q.left.null q.right
    rw [← h,Ray.normal,add_D,scale_D,scale_D,map_add,map_mul,map_mul,Ray.line_C,Ray.line_C,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul]
    unfold Ray.normal at h₁ h₂
    rw [h₁,h₂,mul_zero,mul_zero,zero_add]
  have heq := single_of_obs hne hv (hu x p.left) (hu y q.left) (p.left.null p.right) ht
  exact p.left.onRay.symm.trans ((congrArg l.atT heq).trans q.left.onRay)
end Gate
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
def AtMost (S : Finset α) (f : α → β) (B : ℕ) : Prop :=
  ∀ T ⊆ S, (∀ r ∈ T, ∀ s ∈ T, f r = f s) → T.card ≤ B
namespace AtMost
variable {f : α → β} {u : α → γ}
theorem mk [DecidableEq β] (h : ∀ r ∈ S, (S.filter fun s => f s = f r).card ≤ B) : AtMost S f B := by
  intro T hT e
  rcases T.eq_empty_or_nonempty with ht|⟨r,hr⟩
  · simp [ht]
  exact (card_le_card (fun s hs => mem_filter.mpr ⟨hT hs,e s hs r hr⟩)).trans (h r (hT hr))
theorem mono (h : AtMost S f B) (hT : T ⊆ S) : AtMost T f B :=
  fun t ht => h t (ht.trans hT)
theorem refine (h : AtMost S f B) (hu : ∀ r ∈ T, ∀ s ∈ T, u r = u s → f r = f s)
    (hT : T ⊆ S) : AtMost T u B :=
  fun t ht e => h t (ht.trans hT) fun r hr s hs => hu r (ht hr) s (ht hs) (e r hr s hs)
theorem charge (h : AtMost S f B) {A : Finset β} (ha : ∀ r ∈ S, f r ∈ A) : S.card ≤ B*A.card :=
  card_le_mul_card_image_of_maps_to ha _ fun _ _ => h _ (filter_subset ..) fun _ hr _ hs =>
    (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm
theorem price [DecidableEq β] (h : AtMost S f B) (hT : S ⊆ T) : S.card ≤ B*(T.image f).card :=
  h.charge fun _ hr => mem_image_of_mem _ (hT hr)
end AtMost
structure Flags (α γ : Type*) where
  a : α → Ray
  b : α → Ray
  x : α → V
  key : α → γ
namespace Flags
variable (F : Flags α γ)
def first (r : α) := (F.x r,F.a r)
def second (r : α) := (F.x r,F.b r)
def rent (r : α) := (F.key r,F.a r)
def flag (r : α) := (F.x r,F.key r,F.a r)
def family (L : Finset Ray) (x : V) := L.filter (fun l => l.On x)
structure Valid (S : Finset α) (L : Finset Ray) (B : ℕ) : Prop where
  left : ∀ r ∈ S, F.a r ∈ L
  right : ∀ r ∈ S, F.b r ∈ L
  hit : ∀ r ∈ S, (F.a r).On (F.x r)
  hit' : ∀ r ∈ S, (F.b r).On (F.x r)
  ne : ∀ r ∈ S, F.a r ≠ F.b r
  inj : ∀ r ∈ S, ∀ s ∈ S, F.a r = F.a s → F.b r = F.b s → r = s
  plane : ∀ r ∈ S, ∀ s ∈ S, F.a r = F.a s →
    (F.key r = F.key s ↔ Span (F.a r) (F.b r) (F.b s))
  cap : AtMost S F.flag B
variable {F}
theorem Valid.restrict (h : F.Valid S L B) (ht : T ⊆ S) {M : Finset Ray}
    (ha : ∀ r ∈ T, F.a r ∈ M) (hb : ∀ r ∈ T, F.b r ∈ M) : F.Valid T M B :=
  ⟨ha,hb,fun r hr => h.hit r (ht hr),fun r hr => h.hit' r (ht hr),
    fun r hr => h.ne r (ht hr),fun r hr s hs => h.inj r (ht hr) s (ht hs),
    fun r hr s hs => h.plane r (ht hr) s (ht hs),h.cap.mono ht⟩
theorem Valid.mono (h : F.Valid S L B) (ht : T ⊆ S) : F.Valid T L B :=
  h.restrict ht (fun r hr => h.left r (ht hr)) (fun r hr => h.right r (ht hr))
theorem Valid.price [DecidableEq β] (h : F.Valid S L B) {f : α → β} (ht : T ⊆ S)
    (he : ∀ r ∈ T, ∀ s ∈ T, f r = f s → F.x r = F.x s ∧ F.key r = F.key s ∧ F.a r = F.a s) :
    T.card ≤ B*(S.image f).card := by
  apply AtMost.price _ ht
  apply h.cap.refine _ ht
  intro r hr s hs h
  obtain ⟨hx,hk,ha⟩ := he r hr s hs h
  exact Prod.ext hx (Prod.ext hk ha)
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
set_option maxHeartbeats 1600000 in
theorem bad_count (g : Gate P) (l : α → Ray) (x : α → V)
    (ha : ∀ r ∈ S, l r ∈ L) (ho : ∀ r ∈ S, (l r).On (x r))
    (hb : AtMost S (fun r => (x r,l r)) b)
    (hT : T ⊆ S) (h : ∀ r ∈ T, x r 0 ∈ g.out (l r)) :
    T.card ≤ b*((19*P.totalDegree + 1)*L.card) := by
  have ht : AtMost T (fun r => (l r,x r 0)) b := by
    apply hb.refine _ hT
    intro r hr s hs he
    obtain ⟨he,ht⟩ := Prod.mk.inj he
    refine Prod.ext ?_ he
    have e := ho r (hT hr)
    unfold Ray.On at e
    rw [he,ht] at e
    exact e.symm.trans (ho s (hT hs))
  have hh : AtMost (T.image (fun r => (l r,x r 0))) Prod.fst (19*P.totalDegree+1) := by
    apply AtMost.mk
    rintro ⟨u,t⟩ _
    apply le_trans _ (g.loss u)
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      change l r = u at hu
      rw [← hu]
      exact h r hr
    · exact fun a ha c hc he => Prod.ext ((mem_filter.mp ha).2.trans
        (mem_filter.mp hc).2.symm) he
  exact (ht.price Subset.rfl).trans (Nat.mul_le_mul_left _ (hh.charge fun p hp => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact ha r (hT hr)))
theorem Valid.primal (h : F.Valid S L B) (ht : T ⊆ S)
    (hi : ∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r)) :
    T.card ≤ B*(S.image F.first).card := by
  apply h.price ht
  intro r hr s hs he
  obtain ⟨hx,ha⟩ := Prod.mk.inj he
  refine ⟨hx, (h.plane r (ht hr) s (ht hs) ha).mpr ((hi r hr).pencil ?_),ha⟩
  rw [hx]
  exact (hi s hs).right
set_option maxHeartbeats 1600000 in
theorem Valid.dual (h : F.Valid S L B) (ht : T ⊆ S)
    (hi : ∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r))
    (hc : AtMost S F.rent R) :
    T.card ≤ R*L.card + B*(S.image F.rent).card := by
  let A := T.filter fun r => g.Rigid (F.a r)
  let D := T.filter fun r => ¬g.Rigid (F.a r)
  rw [← card_filter_add_card_filter_not (s := T) (fun r => g.Rigid (F.a r))]
  apply Nat.add_le_add
  · have hf : AtMost A F.a R := by
      apply hc.refine _ ((filter_subset ..).trans ht)
      intro r hr s hs he
      obtain ⟨hr,hh⟩ := mem_filter.mp hr
      have hs' := (mem_filter.mp hs).1
      refine Prod.ext ((h.plane r (ht hr) s (ht hs') he).mpr ?_) he
      apply (hi r hr).fixed hh (y := F.x s)
      rw [he]
      exact hi s hs'
    exact hf.charge fun r hr => h.left _ (ht (mem_filter.mp hr).1)
  · apply h.price ((filter_subset ..).trans ht)
    intro r hr s hs he
    obtain ⟨hr,hh⟩ := mem_filter.mp hr
    have hs' := (mem_filter.mp hs).1
    obtain ⟨hk,ha⟩ := Prod.mk.inj he
    refine ⟨(hi r hr).one hh (k := F.b s) ?_ ?_,hk,ha⟩
    · rw [ha]
      exact hi s hs'
    · rw [ha]
      exact (h.plane s (ht hs') r (ht hr) ha.symm).mp hk.symm
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
set_option maxHeartbeats 1600000 in
theorem Valid.wall (h : F.Valid S L B) (hp : P ≠ 0)
    (hb : AtMost S F.first b) (hb' : AtMost S F.second b)
    (payment : ∀ g : Gate P, ∀ T ⊆ S, (∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r)) → T.card ≤ n) :
    (S.filter fun r => eval (F.x r) P = 0).card ≤
      2*b*((19*P.totalDegree+1)*L.card) + n := by
  obtain ⟨g⟩ := gate_exists P hp
  let A := S.filter fun r => F.x r 0 ∈ g.out (F.a r)
  let D := S.filter fun r => F.x r 0 ∈ g.out (F.b r)
  let E := S.filter fun r => g.Join (F.a r) (F.b r) (F.x r)
  have ha : A.card ≤ b*((19*P.totalDegree+1)*L.card) :=
    bad_count g F.a F.x h.left h.hit hb (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have hd : D.card ≤ b*((19*P.totalDegree+1)*L.card) :=
    bad_count g F.b F.x h.right h.hit' hb' (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have he : E.card ≤ n := payment _ _ (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have hs : S.filter (fun r => eval (F.x r) P = 0) ⊆ A ∪ D ∪ E := by
    intro r hr
    obtain ⟨hr,hz⟩ := mem_filter.mp hr
    simp only [mem_union,A,D,E,mem_filter,hr,true_and]
    by_cases a : F.x r 0 ∈ g.out (F.a r)
    · exact .inl (.inl a)
    by_cases d : F.x r 0 ∈ g.out (F.b r)
    · exact .inl (.inr d)
    exact .inr ⟨⟨hz,h.hit r hr,a⟩,⟨hz,h.hit' r hr,d⟩,h.ne r hr⟩
  apply (card_le_card hs).trans
  apply (card_union_le ..).trans
  have := card_union_le A D
  rw [mul_assoc 2 b, two_mul]
  omega
set_option maxHeartbeats 1600000 in
theorem Valid.ranged (h : F.Valid S L B)
    (hb : ∀ r ∈ S, (family L (F.x r)).card ≤ b) :
    AtMost S F.first b ∧ AtMost S F.second b := by
  constructor
  · apply AtMost.mk
    intro r hr
    apply le_trans _ (hb r hr)
    apply card_le_card_of_injOn F.b
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h.right s hs,(Prod.mk.inj he).1 ▸ h.hit' s hs⟩
    intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1
      (Prod.mk.inj ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)).2 he
  · apply AtMost.mk
    intro r hr
    apply le_trans _ (hb r hr)
    apply card_le_card_of_injOn F.a
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h.left s hs,(Prod.mk.inj he).1 ▸ h.hit s hs⟩
    intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1 he
      (Prod.mk.inj ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)).2
theorem Valid.per_point (h : F.Valid S L B)
    (hb : ∀ r ∈ S, (family L (F.x r)).card ≤ b) : AtMost S F.x (b^2) := by
  apply AtMost.mk
  intro r hr
  apply le_trans _ (Nat.pow_le_pow_left (hb r hr) 2)
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun t => (F.a t,F.b t))
  · intro s hs
    obtain ⟨hs,e⟩ := mem_filter.mp hs
    rw [← e]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h.left _ hs,h.hit _ hs⟩,
      mem_filter.mpr ⟨h.right _ hs,h.hit' _ hs⟩⟩
  · intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1
      (Prod.mk.inj he).1 (Prod.mk.inj he).2
end Flags
end Erdos89.Wall
end
end
section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
namespace Weighted
open OMA (OddZero)
variable {τ : Type*}
-- PlaneCount
private noncomputable def majority {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  ∑ u ∈ s.powerset.filter (fun u ↦ s.card < 2*u.card), ∏ a ∈ u, max (f a) 0
private theorem majority_pos {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 < majority s f ↔ s.card < 2*(s.filter fun a ↦ 0 < f a).card := by
  classical
  unfold majority
  rw [sum_pos_iff_of_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ le_max_right _ _)]
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨hus,hm⟩ := mem_filter.mp hu
    apply lt_of_lt_of_le hm
    gcongr
    intro a ha
    refine mem_filter.mpr ⟨mem_powerset.mp hus ha,?_⟩
    by_contra! h
    have hz := prod_eq_zero (f := fun x ↦ max (f x) 0) ha (max_eq_right h)
    linarith
  · intro h
    refine ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩,?_⟩
    exact prod_pos fun a ha ↦ (mem_filter.mp ha).2.trans_le (le_max_left _ _)
private theorem bisected_of_equal {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : majority s f = majority s (fun a ↦ -f a)) :
    2*(s.filter fun a ↦ 0 < f a).card ≤ s.card ∧
    2*(s.filter fun a ↦ f a < 0).card ≤ s.card := by
  classical
  have dis : Disjoint (s.filter fun a ↦ 0 < f a) (s.filter fun a ↦ f a < 0) := by
    refine disjoint_left.mpr fun a ha hb ↦ ?_
    exact (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2
  have total := card_le_card (union_subset (filter_subset (0 < f ·) s) (filter_subset (f · < 0) s))
  rw [card_union_of_disjoint dis] at total
  have iff' := (majority_pos s f).symm.trans ((show 0 < majority s f ↔
      0 < majority s (fun a ↦ -f a) by rw [h]).trans (majority_pos s _))
  simp only [neg_pos] at iff'
  omega
set_option maxHeartbeats 1600000 in
theorem polynomial_bisection_of_odd_zero {m r : ℕ} (θ : τ → Fin r → ℝ) (bu : OddZero m)
    (S : Fin m → Finset τ) (b : Fin (m+1) → MvPolynomial (Fin r) ℝ)
    (ind : LinearIndependent ℝ b) :
    ∃ v : Fin (m+1) → ℝ, let P := ∑ i, v i • b i
      P ≠ 0 ∧ ∀ j, 2*((S j).filter fun x ↦ 0 < eval (θ x) P).card ≤ (S j).card ∧
        2*((S j).filter fun x ↦ eval (θ x) P < 0).card ≤ (S j).card := by
  classical
  let w (v : Fin (m+1) → ℝ) (x : τ) := ∑ i, v i * eval (θ x) (b i)
  let F (v : Fin (m+1) → ℝ) (j : Fin m) := majority (S j) (w v) - majority (S j) (w (-v))
  have cont : Continuous F := by
    apply continuous_pi
    intro j
    dsimp [F, majority, w]
    fun_prop
  have odd : ∀ v, F (-v) = -F v := by intro v; ext j; simp [F]
  obtain ⟨v,hv,hzero⟩ := bu F cont odd
  refine ⟨v,?_,?_⟩
  · intro h
    apply hv
    ext i
    exact (linearIndependent_iff'.mp ind univ v h i (mem_univ i))
  · intro j
    have h := congrFun hzero j
    change majority (S j) (w v) - majority (S j) (w (-v)) = 0 at h
    have neg : w (-v) = fun a ↦ -(w v a) := by funext a; simp [w, ← sum_neg_distrib]
    rw [neg] at h
    simpa [w] using bisected_of_equal (S j) (w v) (sub_eq_zero.mp h)
private abbrev Coord := Fin 3 → ℝ
private abbrev Poly₃ := MvPolynomial (Fin 3) ℝ
set_option maxHeartbeats 1600000 in
theorem polynomial_ham_sandwich {m d r : ℕ} (θ : τ → Fin r → ℝ) (bu : OddZero m) (hm : m < (d+1)^r)
    (S : Fin m → Finset τ) :
    ∃ P : MvPolynomial (Fin r) ℝ, P ≠ 0 ∧ P.totalDegree ≤ r*d ∧ ∀ j,
      2*((S j).filter fun x ↦ 0 < eval (θ x) P).card ≤ (S j).card ∧
      2*((S j).filter fun x ↦ eval (θ x) P < 0).card ≤ (S j).card := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (m+1) ↪ (Fin r → Fin (d+1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let f (i : Fin (m+1)) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j ↦ (e i j).val)
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    funext k
    exact Fin.ext (congrArg (fun s : Fin r →₀ ℕ ↦ s k) h)
  let b := (basisMonomials (Fin r) ℝ) ∘ f
  have ind : LinearIndependent ℝ b := (basisMonomials _ _).linearIndependent.comp f hf
  obtain ⟨v,hP,hb⟩ := polynomial_bisection_of_odd_zero θ bu S b ind
  refine ⟨_,hP,totalDegree_finsetSum_le ?_,hb⟩
  intro i _
  apply (totalDegree_smul_le ..).trans
  change ((basisMonomials (Fin r) ℝ) (f i)).totalDegree ≤ _
  rw [coe_basisMonomials, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : Fin r, d := sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (e i j).isLt
    _ = _ := by simp
def SignPartition {r : ℕ} (θ : τ → Fin r → ℝ) (S : Finset τ) (j : ℕ) (P : MvPolynomial (Fin r) ℝ) : Prop :=
  ∃ U : Fin (2^j) → Set (Fin r → ℝ), (∀ i, IsOpen (U i)) ∧
    (∀ i k, i ≠ k → Disjoint (U i) (U k)) ∧
    (∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i) ∧
    ∀ i, 2^j * (S.filter fun x ↦ θ x ∈ U i).card ≤ S.card
private def partitionDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => partitionDegree j + 3 * 2^(j/3+1)
private theorem partition_degree_bound (j : ℕ) :
    partitionDegree j + 18 = 6 * (3+j%3) * 2^(j/3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [partitionDegree, pow_succ]
    by_cases hr : j%3 = 2
    · rw [show (j+1)%3 = 0 by omega, show (j+1)/3 = j/3+1 by omega, pow_succ]
      rw [hr] at ih
      omega
    · rw [show (j+1)%3 = j%3+1 by omega, show (j+1)/3 = j/3 by omega]
      linarith only [ih]
set_option maxHeartbeats 1600000 in
private theorem partition_step_dim {r d : ℕ} {θ : τ → Fin r → ℝ} {S : Finset τ} {j : ℕ}
    {P : MvPolynomial (Fin r) ℝ}
    (part : SignPartition θ S j P) (bu : OddZero (2^j)) (hm : 2^j < (d+1)^r) :
    ∃ Q : MvPolynomial (Fin r) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ r*d ∧ SignPartition θ S (j+1) (P*Q) := by
  classical
  obtain ⟨U,ho,hd,hcov,hs⟩ := part
  let T (i : Fin (2^j)) := S.filter (fun x ↦ θ x ∈ U i)
  obtain ⟨Q,hQ,hdeg,hbis⟩ := polynomial_ham_sandwich θ bu hm T
  refine ⟨Q,hQ,hdeg,?_⟩
  let e : Fin (2^j) × Fin 2 ≃ Fin (2^(j+1)) := finProdFinEquiv
  let V (i : Fin (2^j)) (k : Fin 2) := U i ∩
    (if k = 0 then {x : Fin r → ℝ | 0 < eval x Q} else {x | eval x Q < 0})
  refine ⟨fun t ↦ V (e.symm t).1 (e.symm t).2,?_,?_,?_,?_⟩
  · intro t
    apply (ho _).inter
    split
    · exact isOpen_lt continuous_const Q.continuous_eval
    · exact isOpen_lt Q.continuous_eval continuous_const
  · intro t u htu
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    obtain ⟨⟨i',k'⟩,rfl⟩ := e.surjective u
    simp only [Equiv.symm_apply_apply]
    by_cases h : i = i'
    · subst i'
      have hkk : k ≠ k' := by rintro rfl; exact htu rfl
      fin_cases k <;> fin_cases k' <;>
        simp_all [V, Set.disjoint_left]
      all_goals intros; linarith
    · exact (hd i i' h).mono Set.inter_subset_left Set.inter_subset_left
  · intro x
    rw [map_mul, mul_ne_zero_iff, hcov]
    constructor
    · rintro ⟨⟨i,hi⟩,hx⟩
      rcases lt_or_gt_of_ne hx with hn|hp
      · exact ⟨e (i,1), by simp [V,hi,hn]⟩
      · exact ⟨e (i,0), by simp [V,hi,hp]⟩
    · rintro ⟨t,ht⟩
      obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
      simp only [Equiv.symm_apply_apply] at ht
      refine ⟨⟨i,ht.1⟩,?_⟩
      fin_cases k
      · exact ne_of_gt (by simpa [V] using ht.2)
      · exact ne_of_lt (by simpa [V] using ht.2)
  · intro t
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply, pow_succ, Nat.mul_assoc]
    apply le_trans _ (hs i)
    apply Nat.mul_le_mul_left
    fin_cases k
    · simpa [V,T,filter_filter] using (hbis i).1
    · simpa [V,T,filter_filter] using (hbis i).2
private theorem partition_step {θ : τ → Coord} {S : Finset τ} {j : ℕ} {P : Poly₃}
    (part : SignPartition θ S j P) (bu : OddZero (2^j)) :
    ∃ Q : Poly₃, Q ≠ 0 ∧ Q.totalDegree ≤ 3*2^(j/3+1) ∧ SignPartition θ S (j+1) (P*Q) := by
  classical
  let d := 2^(j/3+1)
  have hm : 2^j < (d+1)^3 := by
    have h : 2^j ≤ d^3 := by
      dsimp [d]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact h.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide))
  exact partition_step_dim part bu hm
set_option maxHeartbeats 1600000 in
theorem polynomial_partition_of_odd_zero (θ : τ → Coord) (bu : ∀ m, OddZero m) (S : Finset τ) (j : ℕ) :
    ∃ P : Poly₃, P ≠ 0 ∧ P.totalDegree ≤ 30*2^(j/3) ∧ SignPartition θ S j P := by
  classical
  suffices h : ∃ P : Poly₃, P ≠ 0 ∧ P.totalDegree ≤ partitionDegree j ∧ SignPartition θ S j P by
    obtain ⟨P,hP,hd,hpart⟩ := h
    refine ⟨P,hP,hd.trans ?_,hpart⟩
    have hb := partition_degree_bound j
    have hrem : j%3 ≤ 2 := by omega
    nlinarith [Nat.mul_le_mul_right (2^(j/3)) (Nat.mul_le_mul_left 6 (Nat.add_le_add_left hrem 3))]
  induction j with
  | zero =>
    exact ⟨1,one_ne_zero,by simp [partitionDegree],fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
      fun i k h ↦ False.elim (h (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
  | succ j ih =>
    obtain ⟨P,hP,hd,hpart⟩ := ih
    obtain ⟨Q,hQ,hdeg,hnew⟩ := partition_step hpart (bu _)
    exact ⟨P*Q,mul_ne_zero hP hQ,(totalDegree_mul ..).trans (Nat.add_le_add hd hdeg),hnew⟩
set_option maxHeartbeats 1600000 in
theorem budget (θ : τ → V) (S : Finset τ)
    (D : ℕ) (hD : 0 < D) : ∃ (j : ℕ) (P : MvPolynomial (Fin 3) ℝ),
    P ≠ 0 ∧ P.totalDegree ≤ D ∧ 2^j ≤ D^3 ∧ D^3 ≤ 60^3 * 2^j ∧ SignPartition θ S j P := by
  classical
  by_cases h : 30 ≤ D
  · let k := Nat.log 2 (D/30)
    have hlow := Nat.pow_log_le_self 2 (by omega : D/30 ≠ 0)
    have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D/30)
    change 2^k ≤ D/30 at hlow
    change D/30 < 2^(k+1) at hhigh
    rw [pow_succ] at hhigh
    have lo : 30*2^k ≤ D := by omega
    have hi : D ≤ 60*2^k := by omega
    obtain ⟨P,hp,hd,hpart⟩ := polynomial_partition_of_odd_zero θ OMA.odd_zero S (k*3)
    refine ⟨k*3,P,hp,hd.trans (by simpa using lo),?_,?_,hpart⟩
    · rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    · simpa [pow_mul, mul_pow] using Nat.pow_le_pow_left hi 3
  · have hpart : SignPartition θ S 0 1 :=
      ⟨fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
        fun i k hk ↦ False.elim (hk (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
    refine ⟨0,1,one_ne_zero,by simp,by simpa using Nat.one_le_pow 3 D hD,?_,hpart⟩
    simpa using Nat.pow_le_pow_left (show D ≤ 60 by omega) 3
end Weighted
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
private abbrev XY := ℝ × ℝ
private def projectXY (c : ℝ) (p : XY) : ℝ := p.1+c*p.2
private theorem generic_projection (T : Finset XY) :
    ∃ c : ℝ, Set.InjOn (projectXY c) T := by
  classical
  let bad := (T ×ˢ T).image fun z ↦ (z.2.1-z.1.1)/(z.1.2-z.2.2)
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c,?_⟩
  intro x hx y hy he
  change x.1+c*x.2 = y.1+c*y.2 at he
  by_cases h : x.2 = y.2
  · exact Prod.ext (by linarith [show c*x.2=c*y.2 by rw [h]]) h
  · exfalso
    apply hc
    apply mem_image.mpr
    refine ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith
def ST (C : ℕ) : Prop := ∀ (F : Finset Ray) (k : ℕ), 2 ≤ k → ∀ S : Finset V,
    (∀ x ∈ S, k ≤ (family F x).card) →
    S.card*k^3 ≤ C*(F.card^2 + k^2*F.card)
set_option maxHeartbeats 1600000 in
theorem projected : ∃ C : ℕ, 1 ≤ C ∧ ST C := by
  obtain ⟨C,hC,st⟩ := OMA.szemeredi_trotter_of_borsuk_ulam OMA.odd_zero
  have hc : 1 ≤ (⌈C⌉₊:ℝ) := hC.trans (Nat.le_ceil _)
  refine ⟨⌈C⌉₊,by exact_mod_cast hc,?_⟩
  intro F k hk S rich
  let xy (x : V) : XY := (x 1,x 2)
  let b (q : Ray) : XY := (q.b 1,q.b 2)
  let v (q : Ray) : XY := (q.v 1,q.v 2)
  let T := S.image xy ∪ F.image b ∪ F.image v
  obtain ⟨c,hc⟩ := generic_projection T
  let pt (x : V) : XY := (x 0,projectXY c (xy x))
  let line (q : Ray) : XY := (projectXY c (b q),projectXY c (v q))
  have pi' : Set.InjOn pt S := by
    intro x hx y hy he
    have hxy := hc (mem_union_left _ (mem_union_left _ (mem_image_of_mem xy hx)))
      (mem_union_left _ (mem_union_left _ (mem_image_of_mem xy hy))) (congrArg Prod.snd he)
    funext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  have li : Set.InjOn line F := by
    intro q hq r hr he
    have hb := hc (mem_union_left _ (mem_union_right _ (mem_image_of_mem b hq)))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem b hr))) (congrArg Prod.fst he)
    have hv := hc (mem_union_right _ (mem_image_of_mem v hq))
      (mem_union_right _ (mem_image_of_mem v hr)) (congrArg Prod.snd he)
    have eb : q.b = r.b := by
      funext i
      fin_cases i
      · exact q.zero.trans r.zero.symm
      · exact congrArg Prod.fst hb
      · exact congrArg Prod.snd hb
    have ev : q.v = r.v := by
      funext i
      fin_cases i
      · exact q.one.trans r.one.symm
      · exact congrArg Prod.fst hv
      · exact congrArg Prod.snd hv
    cases q; cases r; congr
  have h := st (F.image line) (S.image pt) k hk (by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    apply (rich x hx).trans
    apply card_le_card_of_injOn line
    · intro q hq
      obtain ⟨hq,ht⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨mem_image_of_mem line hq,?_⟩
      rw [← ht]
      simp only [line,pt,xy,b,v,projectXY,Ray.height]
      dsimp only [Ray.atT]
      ring
    · exact li.mono (filter_subset ..))
  rw [card_image_iff.mpr li,card_image_iff.mpr pi'] at h
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh : (S.card:ℝ)*(k:ℝ)^3 ≤ (⌈C⌉₊:ℝ)*((F.card:ℝ)^2 + (k:ℝ)^2*F.card) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
    field_simp at h
    nlinarith only [h]
  exact_mod_cast hh
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
structure Cut (F : Flags α γ) (S : Finset α) (L : Finset Ray) (d : ℕ) where
  wall : Poly
  nz : wall ≠ 0
  deg : wall.totalDegree ≤ d
  j : ℕ
  cell : Fin j → Finset α
  rays : Fin j → Finset Ray
  cover : S.card ≤ (S.filter (fun r => eval (F.x r) wall = 0)).card +
    ∑ i, (cell i).card
  sub (i : Fin j) : cell i ⊆ S
  cap (i : Fin j) : (cell i).card*d^3 ≤ 60^3*S.card
  hit (i : Fin j) : ∀ r ∈ cell i, ∀ l ∈ L, l.On (F.x r) → l ∈ rays i
  meet (i : Fin j) : rays i ⊆ L
  separate {i k : Fin j} {r s : α} : r ∈ cell i → s ∈ cell k → F.x r = F.x s → i = k
  load : ∑ i, (rays i).card ≤ L.card*(d+1)
set_option maxHeartbeats 1600000 in
theorem cut_exists (F : Flags α γ) (S : Finset α) (L : Finset Ray)
    {d : ℕ} (hd : 0 < d) : Nonempty (Cut F S L d) := by
  obtain ⟨j,P,hP,he,_,hh,U,ho,hx,hc,hb⟩ := Weighted.budget F.x S d hd
  let W (i : Fin (2^j)) := S.filter fun r => F.x r ∈ U i
  let M (i : Fin (2^j)) := L.filter fun l => ∃ t, l.atT t ∈ U i
  refine ⟨P,hP,he,2^j,W,M,?_,fun _ => filter_subset ..,?_,?_,fun _ => filter_subset ..,?_,?_⟩
  · have h : S ⊆ (S.filter (fun r => eval (F.x r) P = 0)) ∪ univ.biUnion W := by
      intro r hr
      by_cases h : eval (F.x r) P = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
      obtain ⟨i,hi⟩ := (hc _).mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hr,hi⟩⟩)
    exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  · intro i
    calc
      _ ≤ (W i).card*(60^3*2^j) := Nat.mul_le_mul_left _ hh
      _ = 60^3*(2^j*(W i).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hb i)
  · intro i r hr l hl h
    exact mem_filter.mpr ⟨hl,F.x r 0,by rw [h]; exact (mem_filter.mp hr).2⟩
  · intro i k r s hr hs e
    by_contra h
    exact Set.disjoint_left.mp (hx i k h) (mem_filter.mp hr).2
      (show F.x r ∈ U k by rw [e]; exact (mem_filter.mp hs).2)
  · exact (OMA.total_line_region_count L U ho hx P hc Ray.b Ray.v).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right he _))
variable {d : ℕ} (c : Cut F S L d)
theorem Cut.valid (h : F.Valid S L B) (i : Fin c.j) : F.Valid (c.cell i) (c.rays i) B :=
  h.restrict (c.sub i) (fun r hr =>
    c.hit i r hr _ (h.left _ (c.sub i hr)) (h.hit _ (c.sub i hr)))
    fun r hr => c.hit i r hr _ (h.right _ (c.sub i hr)) (h.hit' _ (c.sub i hr))
theorem Cut.same (i : Fin c.j) {r : α} (hr : r ∈ c.cell i) :
    family (c.rays i) (F.x r) = family L (F.x r) := by
  apply Subset.antisymm (filter_subset_filter _ (c.meet _))
  intro l hl
  obtain ⟨h,h'⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨c.hit i r hr l h h',h'⟩
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
theorem few {M t s m d : ℕ} (hs : s*d^3 ≤ 60^3*t) (ht : 0 < t)
    (hm : t*m ≤ 2*s*(M*(d+1))) (hd : 0 < d) (hr : R ≤ d*b) (hM : M ≤ R^2) :
    m ≤ 1000000*b^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t*d^3 by positivity)
  calc
    _ = t*m*d^3 := by ring
    _ ≤ 2*s*(M*(d+1))*d^3 := by gcongr
    _ = 2*(s*d^3)*M*(d+1) := by ring
    _ ≤ 2*(60^3*t)*(d*b)^2*(2*d) := by
      have hm' : M ≤ (d*b)^2 := hM.trans (Nat.pow_le_pow_left hr 2)
      gcongr
      omega
    _ = t*d^3*(864000*b^2) := by ring
    _ ≤ _ := by gcongr; norm_num
theorem cell_saving {C M t s m d : ℕ} (h : s*b ≤ 4*C*(m^2+b^2*m))
    (hs : s*d^3 ≤ 60^3*t) (ht : 0 < t) (hb : 0 < b) (hd : 0 < d)
    (hr : R ≤ d*b) (hr' : d*b ≤ 2*R) (hM : M ≤ R^2)
    (hl : 50000000*C*R*M ≤ t) :
    2*s*(M*(d+1)) ≤ t*m := by
  rcases le_total (2*s*(M*(d+1))) (t*m) with u|u
  · exact u
  have hm := few hs ht u hd hr hM
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ = 2*(s*b)*M*(d+1) := by ring
    _ ≤ 2*(4*C*(m^2+b^2*m))*M*(2*d) := by gcongr; omega
    _ = 16*C*(m+b^2)*m*M*d := by ring
    _ ≤ 16*C*(1000000*b^2+b^2)*m*M*d := by gcongr
    _ = b*(16000016*C*(d*b)*M*m) := by ring
    _ ≤ b*(25000000*C*(2*R)*M*m) := by gcongr; norm_num
    _ = b*(50000000*C*R*M*m) := by ring
    _ ≤ _ := by gcongr
theorem Valid.cell {C : ℕ} (st : ST C) (h : F.Valid S L B)
    (hk : 2 ≤ b) (h₁ : ∀ r ∈ S, b ≤ (family L (F.x r)).card)
    (h₂ : ∀ r ∈ S, (family L (F.x r)).card ≤ 2*b) :
    S.card*b ≤ 4*C*(L.card^2+b^2*L.card) := by
  have u := st L b hk (S.image F.x) (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact h₁ r hr)
  calc
    _ ≤ ((2*b)^2 * (S.image F.x).card)*b :=
      Nat.mul_le_mul_right _ ((h.per_point h₂).price Subset.rfl)
    _ = 4*((S.image F.x).card*b^3) := by ring
    _ ≤ 4*(C*(L.card^2+b^2*L.card)) := by gcongr
    _ = _ := by ring
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
variable {d C : ℕ}
set_option maxHeartbeats 1600000 in
theorem Cut.half (c : Cut F S L d) (st : ST C) (h : F.Valid S L B)
    (hk : 2 ≤ b) (h₁ : ∀ r ∈ S, b ≤ (family L (F.x r)).card)
    (h₂ : ∀ r ∈ S, (family L (F.x r)).card ≤ 2*b)
    (hd : 0 < d) (hr : R ≤ d*b) (hr' : d*b ≤ 2*R) (hM : L.card ≤ R^2)
    (hl : 50000000*C*R*L.card < S.card) :
    2 * ∑ i, (c.cell i).card ≤ S.card := by
  have hpos : 0 < L.card := by
    obtain ⟨r,hr⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hl)
    exact card_pos.mpr ⟨_,h.left _ hr⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L.card*(d+1) by positivity)
  rw [mul_sum,sum_mul]
  calc
    _ ≤ ∑ i, S.card*(c.rays i).card := by
      apply sum_le_sum
      intro i _
      refine cell_saving ((c.valid h i).cell st hk ?_ ?_) (c.cap i) (by omega)
        (by omega) hd hr hr' hM hl.le
      · intro r he
        rw [c.same i he]
        exact h₁ r (c.sub _ he)
      · intro r he
        rw [c.same i he]
        exact h₂ r (c.sub _ he)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ c.load
set_option maxHeartbeats 1600000 in
theorem Valid.one_range (st : ST C) (h : F.Valid S L B)
    (hk : 2 ≤ b) (h₁ : ∀ r ∈ S, b ≤ (family L (F.x r)).card)
    (h₂ : ∀ r ∈ S, (family L (F.x r)).card ≤ 2*b)
    (hb : b ≤ R) (hM : L.card ≤ R^2) (hc : AtMost S F.rent R) :
    S.card ≤ (50000000*C+400)*R*L.card + 2*B*(S.image F.rent).card := by
  by_cases hs : S.card ≤ 50000000*C*R*L.card
  · exact hs.trans (le_add_right ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _)))))
  let d := R/b
  have hpos : 0 < b := by omega
  have hd : 1 ≤ d := Nat.div_pos hb hpos
  have hlo : d*b ≤ R := Nat.div_mul_le_self ..
  have hhi : R ≤ (d+1)*b := (Nat.lt_mul_div_succ R hpos).le.trans_eq (mul_comm ..)
  obtain ⟨c⟩ := cut_exists F S L (show 0 < d+1 by omega)
  have hu : (d+1)*b ≤ 2*R := by rw [add_mul,one_mul]; omega
  have half := c.half st h hk h₁ h₂ (by omega) hhi hu hM (lt_of_not_ge hs)
  obtain ⟨ha,hb'⟩ := h.ranged h₂
  have hw := h.wall c.nz ha hb' (fun _ _ ht hi => h.dual ht hi hc)
  have hn : 2*(2*b)*((19*c.wall.totalDegree+1)*L.card) ≤ 160*R*L.card := by
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    have he := Nat.mul_le_mul_right b c.deg
    nlinarith only [hb,hu,he]
  have cv := c.cover
  rw [add_mul,add_mul, mul_assoc 2 B]
  rw [mul_assoc 400]
  rw [mul_assoc 160] at hn
  omega
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
set_option maxHeartbeats 1600000 in
theorem Valid.dyadic {C U : ℕ} (st : ST C) (h : F.Valid S L B)
    (hV : ∀ r ∈ S, (family L (F.x r)).card ≤ U)
    (hU : U ≤ R) (hM : L.card ≤ R^2) (hc : AtMost S F.rent R) :
    S.card ≤ (Nat.log 2 U + 1) *
      ((50000000*C+400)*R*L.card + 2*B*(S.image F.rent).card) := by
  let v (r : α) := (family L (F.x r)).card
  have lo (r : α) (hr : r ∈ S) : 2 ≤ v r := by
    rw [show 2 = 1+1 from rfl]
    apply one_lt_card.mpr
    exact ⟨F.a r,mem_filter.mpr ⟨h.left _ hr,h.hit _ hr⟩,
      F.b r,mem_filter.mpr ⟨h.right _ hr,h.hit' _ hr⟩,h.ne _ hr⟩
  let f (r : α) := Nat.log 2 (v r)
  let J := range (Nat.log 2 U + 1)
  have hf (r : α) (hr : r ∈ S) : f r ∈ J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hV _ hr)))
  rw [card_eq_sum_card_fiberwise hf]
  conv_rhs => lhs; rw [← card_range (Nat.log 2 U + 1)]
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  let T := S.filter fun r => f r = j
  have hT : T ⊆ S := filter_subset ..
  rcases T.eq_empty_or_nonempty with ht|⟨r,hr⟩
  · simp [show S.filter (fun r => f r = j) = ∅ from ht]
  have h₁ (s : α) (hs : s ∈ T) : 2^j ≤ v s := by
    rw [← (mem_filter.mp hs).2]
    exact Nat.pow_log_le_self _ (by have := lo s (hT hs); omega)
  have h₂ (s : α) (hs : s ∈ T) : v s ≤ 2*2^j := by
    rw [mul_comm,← pow_succ,← (mem_filter.mp hs).2]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hj' : 2 ≤ 2^j := by
    rw [← (mem_filter.mp hr).2]
    exact le_self_pow₀ (by decide) (Nat.log_pos (by decide : 1 < 2) (lo r (hT hr))).ne'
  have hR := (h₁ r hr).trans ((hV _ (hT hr)).trans hU)
  apply ((h.mono hT).one_range st hj' h₁ h₂ hR hM (hc.mono hT)).trans
  gcongr
end Flags
end Erdos89.Wall
end
end
section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
namespace Mesh
variable {Q : ℕ}
-- OppositeCount
abbrev Tick (Q : ℕ) := Fin 3 × Fin (20*Q+1)
abbrev Code (Q : ℕ) := Tick Q → Bool
def bar (j : Tick Q) : Poly := X j.1 - C ((j.2.val:ℝ)/Q - 10)
def grid (Q : ℕ) : Poly := ∏ j : Tick Q, bar j
theorem degree (Q : ℕ) : (grid Q).totalDegree ≤ 63*Q+3 := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ : Tick Q, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      exact (totalDegree_sub ..).trans (by rw [totalDegree_X,totalDegree_C]; decide)
    _ ≤ _ := by simp [Tick]; omega
theorem nz (Q : ℕ) : grid Q ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _ h
  have h := congrArg totalDegree (sub_eq_zero.mp h)
  simp only [totalDegree_X,totalDegree_C,one_ne_zero] at h
def box (c : Code Q) : Set V := ⋂ i : Tick Q,
  if c i then {x | 0 < eval x (bar i)} else {x | eval x (bar i) < 0}
theorem op (c : Code Q) : IsOpen (box c) := by
  apply isOpen_iInter_of_finite
  intro i
  split
  · exact isOpen_lt continuous_const (bar i).continuous_eval
  · exact isOpen_lt (bar i).continuous_eval continuous_const
theorem side {c : Code Q} {x : V} (hx : x ∈ box c) (i : Tick Q) :
    (c i = true ↔ 0 < eval x (bar i)) ∧ (c i = false ↔ eval x (bar i) < 0) := by
  have e := Set.mem_iInter.mp hx i
  cases h : c i
  · have h' : eval x (bar i) < 0 := by simpa [h] using e
    simp [h',not_lt_of_ge h'.le]
  · have h' : 0 < eval x (bar i) := by simpa [h] using e
    simp [h',not_lt_of_ge h'.le]
theorem dis (a b : Code Q) (h : a ≠ b) : Disjoint (box a) (box b) := by
  refine Set.disjoint_left.mpr fun x ha hb => h ?_
  funext i
  simpa using ((side ha i).1.trans (side hb i).1.symm)
theorem cover (x : V) : eval x (grid Q) ≠ 0 ↔ ∃ c : Code Q, x ∈ box c := by
  unfold grid
  rw [map_prod,prod_ne_zero_iff]
  constructor
  · intro h
    refine ⟨fun i => decide (0 < eval x (bar i)), Set.mem_iInter.mpr fun i => ?_⟩
    rcases lt_or_gt_of_ne (h i (mem_univ i)) with h'|h'
    · simp [not_lt_of_ge h'.le,h']
    · simp [h']
  · rintro ⟨c,hc⟩ i _
    cases h : c i
    · exact ((side hc i).2.mp h).ne
    · exact ((side hc i).1.mp h).ne'
set_option maxHeartbeats 1600000 in
theorem width {x y : V} {c : Code Q} (hq : 0 < Q) (hx : x ∈ box c) (hy : y ∈ box c)
    (hb : ‖x‖ ≤ 10) (i : Fin 3) : x i - y i ≤ 1/(Q:ℝ) := by
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  have hm := abs_le.mp (show |x i| ≤ 10 from (norm_le_pi_norm x i).trans hb)
  let k := ⌊(x i+10)*Q⌋₊
  have ht : (k:ℝ) ≤ (x i+10)*Q := Nat.floor_le (mul_nonneg (by linarith) hq'.le)
  have hs : (x i+10)*Q < k+1 := Nat.lt_floor_add_one _
  have hk : k ≤ 20*Q := by
    have : (k:ℝ) ≤ 20*Q := ht.trans (by nlinarith)
    exact_mod_cast this
  let j : Tick Q := (i,⟨k,by omega⟩)
  have he : 0 ≤ eval x (bar j) := by
    rw [bar,map_sub,eval_X,eval_C]
    exact sub_nonneg.mpr (sub_le_iff_le_add.mpr ((div_le_iff₀ hq').mpr ht))
  have hp : c j = true := Bool.eq_true_of_not_eq_false fun h =>
    he.not_gt ((side hx j).2.mp h)
  have hu := (side hy j).1.mp hp
  rw [bar,map_sub,eval_X,eval_C] at hu
  change 0 < y i - ((k:ℝ)/Q-10) at hu
  have hw := (div_lt_iff₀ hq').mp (show (k:ℝ)/Q < y i+10 by linarith)
  rw [le_div_iff₀ hq']
  linarith
end Mesh
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
structure Fine (F : Flags α γ) (S : Finset α) (L : Finset Ray) (d : ℕ) where
  wall : Poly
  nz : wall ≠ 0
  deg : wall.totalDegree ≤ 67*d
  j : ℕ
  cell : Fin j × Mesh.Code d → Finset α
  rays : Fin j × Mesh.Code d → Finset Ray
  cover : S.card ≤ (S.filter (fun r => eval (F.x r) wall = 0)).card +
    ∑ i, (cell i).card
  sub (i : Fin j × Mesh.Code d) : cell i ⊆ S
  cap (i : Fin j × Mesh.Code d) : (cell i).card*d^3 ≤ 60^3*S.card
  hit (i : Fin j × Mesh.Code d) : ∀ r ∈ cell i, ∀ l ∈ L, l.On (F.x r) → l ∈ rays i
  meet (i : Fin j × Mesh.Code d) : rays i ⊆ L
  separate {i k : Fin j × Mesh.Code d} {r s : α} : r ∈ cell i → s ∈ cell k → F.x r = F.x s → i = k
  load : ∑ i, (rays i).card ≤ L.card*(68*d)
  near {i : Fin j × Mesh.Code d} {r s : α} : r ∈ cell i → s ∈ cell i →
    ‖F.x r‖ ≤ 10 → ‖F.x s‖ ≤ 10 → ‖F.x r - F.x s‖ ≤ 1/(d:ℝ)
set_option maxHeartbeats 1600000 in
theorem fine_exists (F : Flags α γ) (S : Finset α) (L : Finset Ray)
    {d : ℕ} (hd : 0 < d) : Nonempty (Fine F S L d) := by
  obtain ⟨j,A,hA,ha,_,hh,V',hv,hv',hc',hb⟩ := Weighted.budget F.x S d hd
  let P := A * Mesh.grid d
  have hP : P ≠ 0 := mul_ne_zero hA (Mesh.nz _)
  have he : P.totalDegree ≤ 67*d :=
    (totalDegree_mul ..).trans (by have := Mesh.degree d; omega)
  let U (i : Fin (2^j) × Mesh.Code d) := V' i.1 ∩ Mesh.box i.2
  have ho (i) : IsOpen (U i) := (hv i.1).inter (Mesh.op _)
  have hx (i k) (h : i ≠ k) : Disjoint (U i) (U k) := by
    by_cases h' : i.1 = k.1
    · exact (Mesh.dis _ _ (fun e => h (Prod.ext h' e))).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact (hv' _ _ h').mono Set.inter_subset_left Set.inter_subset_left
  have hc (x) : eval x P ≠ 0 ↔ ∃ i, x ∈ U i := by
    simp only [P,map_mul,mul_ne_zero_iff,hc',Mesh.cover,Prod.exists,U,Set.mem_inter_iff]
    aesop
  let W (i : Fin (2^j) × Mesh.Code d) := S.filter fun r => F.x r ∈ U i
  let M (i : Fin (2^j) × Mesh.Code d) := L.filter fun l => ∃ t, l.atT t ∈ U i
  refine ⟨P,hP,he,2^j,W,M,?_,fun _ => filter_subset ..,?_,?_,fun _ => filter_subset ..,?_,?_,?_⟩
  · have h : S ⊆ (S.filter (fun r => eval (F.x r) P = 0)) ∪ univ.biUnion W := by
      intro r hr
      by_cases h : eval (F.x r) P = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
      obtain ⟨i,hi⟩ := (hc _).mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hr,hi⟩⟩)
    exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  · intro i
    calc
      _ ≤ (W i).card*(60^3*2^j) := Nat.mul_le_mul_left _ hh
      _ = 60^3*(2^j*(W i).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (card_le_card
        (show W i ⊆ S.filter (fun r => F.x r ∈ V' i.1) from
          fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩))).trans (hb i.1))
  · intro i r hr l hl h
    exact mem_filter.mpr ⟨hl,F.x r 0,by rw [h]; exact (mem_filter.mp hr).2⟩
  · intro i k r s hr hs e
    by_contra h
    exact Set.disjoint_left.mp (hx i k h) (mem_filter.mp hr).2
      (show F.x r ∈ U k by rw [e]; exact (mem_filter.mp hs).2)
  · exact (OMA.total_line_region_count L U ho hx P hc Ray.b Ray.v).trans
      (Nat.mul_le_mul_left _ (by omega))
  · intro i r s hr hs h₁ h₂
    have hu := (mem_filter.mp hr).2.2
    have hw := (mem_filter.mp hs).2.2
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [Mesh.width hd hw hu h₂ k],Mesh.width hd hu hw h₁ k⟩
variable {d : ℕ} (c : Fine F S L d)
theorem Fine.valid (h : F.Valid S L B) (i : Fin c.j × Mesh.Code d) : F.Valid (c.cell i) (c.rays i) B :=
  h.restrict (c.sub i) (fun r hr =>
    c.hit i r hr _ (h.left _ (c.sub i hr)) (h.hit _ (c.sub i hr)))
    fun r hr => c.hit i r hr _ (h.right _ (c.sub i hr)) (h.hit' _ (c.sub i hr))
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
def lines (F : Flags α γ) (T : Finset α) : Finset Ray := T.image F.a ∪ T.image F.b
variable {d C U k : ℕ} {G : Flags α δ}
structure Opposed (F : Flags α γ) (G : Flags α δ) (S : Finset α) (L : Finset Ray)
    (B d k U : ℕ) : Prop where
  front : F.Valid S L B
  back : G.Valid S (G.lines S) B
  turn : ∃ φ : Ray → Ray, ∀ r ∈ S, φ (F.a r) = G.a r ∧ φ (F.b r) = G.b r
  key : ∀ r ∈ S, ∀ s ∈ S, G.key r = G.key s → F.x r = F.x s
  bounded : ∀ r ∈ S, ‖F.x r‖ ≤ 10
  size : AtMost S F.first k
  size' : AtMost S F.second k
  size'' : AtMost S G.rent k
  strip : ∀ T ⊆ S, (∀ r ∈ T, ∀ s ∈ T, ‖F.x r - F.x s‖ ≤ 1/(d:ℝ)) →
    ∀ r ∈ T, (family (G.lines T) (G.x r)).card ≤ U
variable (H : Opposed F G S L B d k U) (c : Fine F S L d)
include H
theorem Opposed.small (i : Fin c.j × Mesh.Code d) :
    (G.lines (c.cell i)).card ≤ (c.rays i).card := by
  obtain ⟨φ,hφ⟩ := H.turn
  apply le_trans _ (card_image_le (s := c.rays i) (f := φ))
  apply card_le_card
  intro y hy
  have sub := c.sub i
  have a := c.valid H.front i
  rcases mem_union.mp hy with h|h
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,a.left _ hr,(hφ r (sub hr)).1⟩
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,a.right _ hr,(hφ r (sub hr)).2⟩
theorem Opposed.cost :
    ∑ i, ((c.cell i).image G.rent).card ≤ (S.image G.rent).card := by
  have hp : (↑(univ : Finset (Fin c.j × Mesh.Code d)) : Set (Fin c.j × Mesh.Code d)).PairwiseDisjoint
      (fun i => (c.cell i).image G.rent) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro y hi hj
    obtain ⟨r,hr,he⟩ := mem_image.mp hi
    obtain ⟨s,hs,hf⟩ := mem_image.mp hj
    exact h (c.separate hr hs (H.key _ (c.sub _ hr) _ (c.sub _ hs)
      (congrArg Prod.fst (he.trans hf.symm))))
  rw [← card_biUnion hp]
  apply card_le_card
  intro y hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  exact image_mono G.rent (c.sub i) hi
theorem Opposed.light (st : ST C) (hu : U ≤ R) (hk : k ≤ R)
    (i : Fin c.j × Mesh.Code d) (hm : (c.rays i).card ≤ R^2) :
    (c.cell i).card ≤ (Nat.log 2 U+1) *
      ((50000000*C+400)*R*(c.rays i).card + 2*B*((c.cell i).image G.rent).card) := by
  have ht := c.sub i
  have ha := H.back.restrict (M := G.lines (c.cell i)) ht
    (fun r hr => mem_union_left _ (mem_image_of_mem _ hr))
    (fun r hr => mem_union_right _ (mem_image_of_mem _ hr))
  have hv := H.strip _ ht (fun r hr s hs =>
    c.near hr hs (H.bounded r (ht hr)) (H.bounded s (ht hs)))
  have hc : AtMost (c.cell i) G.rent R :=
    fun T hT e => (H.size'' T (hT.trans ht) e).trans hk
  apply (ha.dyadic st hv hu ((H.small c i).trans hm) hc).trans
  have := H.small c i
  gcongr
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
variable {d C U k : ℕ} {G : Flags α δ}
set_option maxHeartbeats 1600000 in
theorem heavy_cells {n d R : ℕ} {v m : β → ℕ} (I : Finset β)
    (hd : 0 < d) (hR : 10000*n ≤ R*d)
    (h : ∀ i ∈ I, v i*d^3 ≤ 60^3*b)
    (h' : ∀ i ∈ I, R^2 < m i)
    (hm : ∑ i ∈ I, m i ≤ n^2*(68*d)) : 2 * ∑ i ∈ I, v i ≤ b := by
  by_cases hn : n = 0
  · have hi : I = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      have hmi := (h' i hi).trans_le ((single_le_sum (f := m)
        (fun _ _ => Nat.zero_le _) hi).trans hm)
      rw [hn] at hmi
      simp at hmi)
    simp [hi]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^3*n^2 by positivity)
  calc
    _ = 2*(∑ i ∈ I, v i*d^3)*n^2 := by rw [← sum_mul]; ring
    _ ≤ 2*(∑ _i ∈ I, 60^3*b)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_le_sum h))
    _ = (60^3*2)*b*I.card*n^2 := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ _ := by
      have hu : I.card*R^2 ≤ n^2*(68*d) := by
        rw [← smul_eq_mul,← sum_const]
        exact (sum_le_sum fun i hi => (h' i hi).le).trans hm
      have hI : I.card*(60^3*2) ≤ d^3 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
        apply Nat.le_of_mul_le_mul_right _ (show 0 < 68 by decide)
        calc
          _ ≤ I.card*(10000*n)^2 := by
            nlinarith [show 0 ≤ I.card*n^2 by omega]
          _ ≤ I.card*(R*d)^2 := by gcongr
          _ = I.card*R^2*d^2 := by ring
          _ ≤ n^2*(68*d)*d^2 := by gcongr
          _ = _ := by ring
      convert Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left b hI) using 1 <;> ring
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
variable {d C U k : ℕ} {G : Flags α δ}
set_option maxHeartbeats 1600000 in
theorem Opposed.calc_sum (H : Opposed F G S L B d k U) (c : Fine F S L d)
    (st : ST C) (hd : 0 < d) (hR : 10000*n ≤ R*d) (hu : U ≤ R)
    (hk : k ≤ R) (hl : L.card ≤ n^2) :
    S.card ≤ 2*(S.filter (fun r => eval (F.x r) c.wall = 0)).card +
    2*(Nat.log 2 U+1) *
      ((50000000*C+400)*R*(L.card*(68*d)) + 2*B*(S.image G.rent).card) := by
  let I := (univ : Finset (Fin c.j × Mesh.Code d)).filter fun i => R^2 < (c.rays i).card
  let J := (univ : Finset (Fin c.j × Mesh.Code d)).filter fun i => ¬ R^2 < (c.rays i).card
  have ha : 2*(∑ i ∈ I, (c.cell i).card) ≤ S.card := heavy_cells
    (v := fun i => (c.cell i).card) (m := fun i => (c.rays i).card)
    I hd hR (fun _ _ => c.cap _) (fun _ hi => (mem_filter.mp hi).2)
    ((sum_le_sum_of_subset (filter_subset ..)).trans
      (c.load.trans (Nat.mul_le_mul_right _ hl)))
  have hb : (∑ i ∈ J, (c.cell i).card) ≤ (Nat.log 2 U+1) *
      ((50000000*C+400)*R*(L.card*(68*d)) + 2*B*(S.image G.rent).card) := by
    calc
      _ ≤ ∑ i ∈ J, (Nat.log 2 U+1) * ((50000000*C+400)*R*(c.rays i).card +
          2*B*((c.cell i).image G.rent).card) :=
        sum_le_sum fun i hi => H.light c st hu hk i (le_of_not_gt (mem_filter.mp hi).2)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _
          ((sum_le_sum_of_subset (filter_subset ..)).trans c.load))
            (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (filter_subset ..)).trans (H.cost c))))
  have he : (∑ i ∈ I, (c.cell i).card) + ∑ i ∈ J, (c.cell i).card =
      ∑ i, (c.cell i).card := sum_filter_add_sum_filter_not ..
  have hv := c.cover
  rw [mul_assoc 2 (Nat.log 2 U + 1)]
  omega
end Flags
end Erdos89.Wall
end
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Erdos89.Wall
variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}
namespace Flags
variable {F : Flags α γ} {P : Poly} {g : Gate P}
variable {d C U k : ℕ} {G : Flags α δ}
set_option maxHeartbeats 1600000 in
theorem Opposed.count {A : ℕ} (H : Opposed F G S L B d k U) (st : ST C)
    (hd : 0 < d) (hk : k*d ≤ n) (hu : U ≤ k) (hl : L.card ≤ n^2)
    (hi : (S.image F.first).card ≤ A*n^3) (hj : (S.image G.rent).card ≤ A*n^3) :
    S.card ≤ (6000 + (50000000*C+400)*3000000 + 6*A)*(B+1)*(Nat.log 2 U+1)*n^3 := by
  by_cases he : S = ∅
  · simp [he]
  have hk' : 0 < k := by
    obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr he
    have h := H.size {r} (singleton_subset_iff.mpr hr) (by simp)
    simp at h
    omega
  have hn : d ≤ n := (Nat.le_mul_of_pos_left d hk').trans hk
  let M := 10000*n/d + 1
  have hu' : 10000*n ≤ M*d :=
    (Nat.lt_mul_div_succ _ hd).le.trans_eq (mul_comm ..)
  have hv : M*d ≤ 11000*n := by
    dsimp [M]
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (10000*n) d
    omega
  have hkM : k ≤ M := Nat.le_of_mul_le_mul_right (hk.trans (by omega)) hd
  obtain ⟨c⟩ := fine_exists F S L hd
  have hw := H.front.wall c.nz H.size H.size'
    (fun _ _ ht h => H.front.primal ht h)
  have hx : 2*k*((19*c.wall.totalDegree+1)*L.card) ≤ 3000*n^3 := by
    calc
      _ ≤ 2*k*((19*(67*d)+1*d)*n^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add
          (Nat.mul_le_mul_left _ c.deg) (by omega)) hl)
      _ = 2548*(k*d)*n^2 := by ring
      _ ≤ 3000*n*n^2 := by gcongr; norm_num
      _ = _ := by ring
  have hy : M*(L.card*(68*d)) ≤ 750000*n^3 := by
    calc
      _ = 68*(M*d)*L.card := by ring
      _ ≤ 68*(11000*n)*n^2 := by gcongr
      _ ≤ _ := by ring_nf; omega
  apply (H.calc_sum c st hd hu' (hu.trans hkM) hkM hl).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (hw.trans (Nat.add_le_add hx
    (Nat.mul_le_mul_left B hi)))) (Nat.mul_le_mul_left _ (Nat.add_le_add
      (show (50000000*C+400)*M*(L.card*(68*d)) ≤ (50000000*C+400)*(750000*n^3) from
        (mul_assoc ..).le.trans (Nat.mul_le_mul_left _ hy))
      (Nat.mul_le_mul_left (2*B) hj)))).trans
  ring_nf
  omega
end Flags
end Erdos89.Wall
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
variable {α β : Type*} [DecidableEq β]
-- Comparisons
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2
theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
theorem comparisons_fiber (S : Finset α) (f : α → β) (b : β) :
    ((comparisons S f).filter fun z => f z.1 = b) =
      (S.filter (fun x => f x = b)) ×ˢ (S.filter (fun x => f x = b)) := by
  ext z
  simp only [mem_filter,mem_comparisons,mem_product]
  exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩ => ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
    fun ⟨⟨hx,h⟩,hy,h'⟩ => ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
theorem comparisons_card {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    (comparisons S f).card = ∑ b ∈ B, (S.filter fun x => f x = b).card ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := B)
    (s := comparisons S f) (fun z hz => h z.1 (mem_comparisons.mp hz).1)]
  exact sum_congr rfl fun b _ => by rw [comparisons_fiber, card_product, sq]
section Distances
variable {X : Type*} [MetricSpace X]
def lengthOf (p : X × X) : ℝ := dist p.1 p.2
def energy (P : Finset X) : ℕ := (comparisons P.offDiag lengthOf).card
end Distances
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89
-- Motions
abbrev Segment := ℂ × ℂ
abbrev Comparison := Segment × Segment
def vec (p : Segment) : ℂ := p.2 - p.1
@[simp] theorem norm_vec (p : Segment) : ‖vec p‖ = lengthOf p :=
  (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
theorem vec_ne_zero {P : Finset ℂ} {p : Segment} (hp : p ∈ P.offDiag) : vec p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq
namespace Motion
def act (g : Motion) (z : ℂ) : ℂ := g.u * z + g.v
def domain (P : Finset ℂ) (g : Motion) : Finset ℂ :=
  P.filter fun z => g.act z ∈ P
def k (P : Finset ℂ) (g : Motion) : ℕ := (domain P g).card
theorem mem_domain {P : Finset ℂ} {g : Motion} {z : ℂ} :
    z ∈ domain P g ↔ z ∈ P ∧ g.act z ∈ P := mem_filter
theorem k_le (P : Finset ℂ) (g : Motion) : k P g ≤ P.card :=
  card_le_card (filter_subset ..)
theorem isometry {g : Motion} (hu : ‖g.u‖ = 1) : Isometry g.act := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (g.u*x + g.v) (g.u*y + g.v) = dist x y
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]
theorem eq_of_agree {g h : Motion} {x y : ℂ} (hxy : x ≠ y)
    (hx : g.act x = h.act x) (hy : g.act y = h.act y) : g = h := by
  have du : g.u = h.u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_sub,mul_sub]
    unfold act at hx hy
    linear_combination hx - hy
  have dv : g.v = h.v := by
    unfold act at hx
    rw [du] at hx
    exact add_left_cancel hx
  cases g
  cases h
  exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
def ofPair (z : Comparison) : Motion :=
  ⟨vec z.2 / vec z.1, z.2.1 - (vec z.2 / vec z.1) * z.1.1⟩
theorem first (z : Comparison) : (ofPair z).act z.1.1 = z.2.1 := by
  unfold act ofPair
  simp
theorem second {z : Comparison} (h : vec z.1 ≠ 0) : (ofPair z).act z.1.2 = z.2.2 := by
  have he := div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he
theorem unit {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1 := by
  obtain ⟨h₁,h₂,e⟩ := mem_comparisons.mp h
  have hp : lengthOf z.1 ≠ 0 := by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]
theorem source_matches {P : Finset ℂ} {z : Comparison}
    (h : z ∈ comparisons P.offDiag lengthOf) :
    z.1 ∈ (domain P (ofPair z)).offDiag := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h₁
  obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
  rw [mem_offDiag,mem_domain,mem_domain,first,second (vec_ne_zero h₁)]
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
theorem k_ge_two {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    2 ≤ k P (ofPair z) := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (source_matches h)
  exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
end Motion
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
-- Sparse
def matchesOf (E : Finset Segment) (g : Motion) := E.filter fun a => g.act a.1 = a.2
def pop (E : Finset Segment) (g : Motion) : ℝ := (matchesOf E g).card
def mass (P : Finset ℂ) (g : Motion) : ℝ := k P g
@[simp] theorem mem_matchesOf {E : Finset Segment} {g : Motion} {a : Segment} :
    a ∈ matchesOf E g ↔ a ∈ E ∧ g.act a.1 = a.2 := mem_filter
theorem mass_le (P : Finset ℂ) (g : Motion) : mass P g ≤ (P.card:ℝ) := Nat.cast_le.mpr (k_le ..)
theorem pop_full (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = mass P g := by
  have he : matchesOf (P ×ˢ P) g = (domain P g).image (fun x => (x,g.act x)) := by
    ext a
    simp only [mem_matchesOf,mem_product,mem_image,mem_domain]
    constructor
    · rintro ⟨⟨hx,hy⟩,ha⟩
      exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨hx,hy⟩,rfl⟩
  unfold pop
  rw [he,card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  rfl
def SparseCount (C : ℝ) : Prop :=
  ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P, ∀ (G : Finset Motion) (t N : ℝ),
    2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, t ≤ pop E g) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card
theorem sparse_of_pairs (h :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro P E hE G t N ht hn hp he hu hg
  let f (g : Motion) := (g.u,g.v)
  have inj : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ e
    cases (Prod.mk.inj e).1
    cases (Prod.mk.inj e).2
    rfl
  rw [← card_image_of_injective G inj]
  apply h P E hE _ t N ht hn hp he
  · intro g hmem
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hmem
    exact hu a ha
  intro g hmem
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hmem
  exact hg a ha
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors
namespace Erdos89
-- Boxes
def L (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
section Sum
variable {α : Type*} {G : Finset α} {f : α → ℝ} {A l u : ℝ}
-- Dyadic
set_option maxHeartbeats 1600000 in
theorem dyadic_aux (ha : 0 ≤ A) (hl : 0 < l)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (m : ℕ) (hg : ∀ g ∈ G, l ≤ f g ∧ f g < l*2^m) :
    (∑ g ∈ G, f g ^ 2) ≤ 4*A*m ∧ (∑ g ∈ G, f g)*l ≤ 4*A := by
  induction m generalizing G l with
  | zero =>
    have : G = ∅ := eq_empty_iff_forall_notMem.mpr fun g h => by
      have he := hg g h
      simp only [pow_zero,mul_one] at he
      exact he.2.not_ge he.1
    simp [this,ha]
  | succ m ih =>
    let H := G.filter fun g => f g < l*2
    let J := G.filter fun g => ¬f g < l*2
    have hl' : l ≤ l*2 := by linarith
    have hn := h H (filter_subset _ _) l le_rfl (fun g h => (hg g (mem_filter.mp h).1).1)
    have hm (g) (hh : g ∈ H) := (mem_filter.mp hh).2.le
    have hp := sum_le_card_nsmul H (fun g => f g ^ 2) ((l*2)^2)
      (fun g hh => pow_le_pow_left₀ (hl.le.trans (hg g (mem_filter.mp hh).1).1) (hm g hh) 2)
    have hq := sum_le_card_nsmul H f (l*2) hm
    rw [nsmul_eq_mul] at hp hq
    have hsub : J ⊆ G := filter_subset ..
    obtain ⟨h₁,h₂⟩ := ih (G:=J) (l:=l*2) (hl.trans_le hl')
      (fun K hK t ht => h _ (hK.trans hsub) t (hl'.trans ht)) (by
        intro g hj
        refine ⟨le_of_not_gt (mem_filter.mp hj).2,?_⟩
        apply (hg g (hsub hj)).2.trans_eq
        rw [pow_succ]
        ring)
    have he (v : α → ℝ) : ∑ g ∈ G, v g = ∑ g ∈ H, v g + ∑ g ∈ J, v g :=
      (sum_filter_add_sum_filter_not ..).symm
    constructor
    · rw [he,Nat.cast_succ]
      linarith only [hp,h₁,hn]
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_right hq hl.le,h₂,hn]
set_option maxHeartbeats 1600000 in
theorem dyadic (ha : 0 ≤ A) (hl : 0 < l) (hu : l ≤ u)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → t ≤ u → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (hg : ∀ g ∈ G, l ≤ f g ∧ f g ≤ u) :
    (∑ g ∈ G, f g ^ 2) ≤ 8*A*(1 + Real.log u - Real.log l) ∧
    (∑ g ∈ G, f g)*l ≤ 4*A := by
  have h₂ := Real.log_two_gt_d9
  have hu' := hl.trans_le hu
  let m := ⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
  have hlog := Real.log_le_log hl hu
  have hm : (m:ℝ) ≤ 2*(1+Real.log u-Real.log l) := by
    have hfloor := Nat.floor_le (show 0 ≤ (Real.log u - Real.log l)/Real.log 2 from
      div_nonneg (sub_nonneg.mpr hlog) (by linarith))
    have he : (Real.log u - Real.log l)/Real.log 2 ≤ 2*(Real.log u-Real.log l) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      nlinarith
    unfold m
    push_cast
    linarith
  have hmu : u < l*2^m := by
    rw [← Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
      Real.log_pow]
    have he : (Real.log u-Real.log l)/Real.log 2 < (m:ℝ) := by
      unfold m
      push_cast
      exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by linarith : 0 < Real.log 2)).mp he]
  have h' (H) (hh : H ⊆ G) (t) (ht : l ≤ t) (ht' : ∀ g ∈ H, t ≤ f g) :
      (H.card:ℝ)*t^2 ≤ A := by
    obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
    · simpa [he] using ha
    exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
  obtain ⟨h₁,h₂⟩ := dyadic_aux ha hl h' m
    (fun g hh => ⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*A)).trans_eq
    (by ring)),h₂⟩
end Sum
variable {C : ℝ} {G : Finset Motion} {P : Finset ℂ} {E : Finset Segment}
    {l u : ℝ}
theorem SparseCount.full_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl : 2 ≤ l) (hlu : l ≤ u)
    (hg : ∀ g ∈ G, l ≤ mass P g ∧ mass P g ≤ u) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, mass P g)*l ≤ 4*(C*P.card^3) := by
  apply dyadic (by positivity) (by linarith : 0 < l) hlu _ hg
  intro H hH t ht _ hG
  obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have ht' : 1 ≤ t := by linarith
  have hh := hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
    ((hG g hg').trans (mass_le ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
    (by rw [card_product,Nat.cast_mul,sq]) (fun _ h => hu _ (hH h))
    (fun g h => (hG g h).trans_eq (pop_full P g).symm)
  rw [card_product,Nat.cast_mul] at hh
  exact hh.trans_eq (by ring)
set_option maxHeartbeats 1600000 in
theorem SparseCount.second (hC : SparseCount C) (hc : 0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hg : ∀ g ∈ G, 2 ≤ mass P g) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 16*C*P.card^3 * L P.card := by
  obtain he|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he,sum_empty]
    by_cases h : P.card = 0
    · simp [h]
    have hl : 0 ≤ L P.card := Real.log_nonneg (by
      have : (1:ℝ) ≤ P.card := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith)
    positivity
  have hn := (hg g hg').trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ) := by linarith
  have h := (hC.full_band hc hu le_rfl hn (fun g h => ⟨hg g h,mass_le ..⟩)).1
  apply h.trans
  have hh : 1+Real.log P.card-Real.log 2 ≤ 2*L P.card := by
    rw [L,Real.log_mul (by norm_num) hn'.ne']
    linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
-- StripCut
def twist (i : Bool) (x : ℂ) := if i then conj x else x
@[simp] theorem twist_neg (i : Bool) (x : ℂ) : twist (!i) x = conj (twist i x) := by
  cases i <;> simp [twist]
@[simp] theorem twist_norm (i : Bool) (x : ℂ) : ‖twist i x‖ = ‖x‖ := by
  cases i <;> simp [twist]
theorem twist_sub (i : Bool) (x y : ℂ) : twist i (x-y) = twist i x - twist i y := by
  cases i <;> simp [twist]
theorem twist_iso (i : Bool) : Isometry (twist i) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,← twist_sub,twist_norm,dist_eq_norm]
def reflect (i : Bool) (v : Segment) : Segment := (twist i v.1,twist i v.2)
def orient (i : Bool) (r : Comparison) : Comparison := (reflect i r.1,r.2)
def move (i : Bool) (r : Comparison) : Motion := ofPair (orient i r)
def send (i : Bool) (g : Motion) (x : ℂ) := g.act (twist i x)
def pool (i : Bool) (P : Finset ℂ) := P ∪ P.image (twist i)
def dom (i : Bool) (P : Finset ℂ) (g : Motion) := P.filter fun z => send i g z ∈ P
def freq (i : Bool) (P : Finset ℂ) (g : Motion) := (dom i P g).card
abbrev All (P : Finset ℂ) := comparisons P.offDiag lengthOf
@[simp] theorem send_dist (i : Bool) {g : Motion} (h : ‖g.u‖ = 1) (x y : ℂ) :
    dist (send i g x) (send i g y) = dist x y :=
  ((Motion.isometry h).comp (twist_iso i)).dist_eq ..
theorem orient_mem (i : Bool) (hr : r ∈ All P) : orient i r ∈ All (pool i P) := by
  obtain ⟨hs,ht,he⟩ := mem_comparisons.mp hr
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  refine mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),
    mem_union_right _ (mem_image_of_mem _ hy),(twist_iso i).injective.ne hne⟩,
    offDiag_mono (subset_union_left) ht,((twist_iso i).dist_eq ..).trans he⟩
theorem unit_move (i : Bool) (hr : r ∈ All P) : ‖(move i r).u‖ = 1 :=
  Motion.unit (orient_mem i hr)
theorem send_fst (i : Bool) (r : Comparison) : send i (move i r) r.1.1 = r.2.1 :=
  Motion.first (orient i r)
theorem send_snd (i : Bool) (hr : r ∈ All P) : send i (move i r) r.1.2 = r.2.2 :=
  Motion.second (vec_ne_zero (mem_comparisons.mp (orient_mem i hr)).1)
theorem fst_mem (i : Bool) (hr : r ∈ All P) : r.1.1 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).1,by
    rw [send_fst]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1⟩
theorem snd_mem (i : Bool) (hr : r ∈ All P) : r.1.2 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).2.1,by
    rw [send_snd i hr]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).2.1⟩
theorem freq_two (i : Bool) (hr : r ∈ All P) : 2 ≤ freq i P (move i r) :=
  one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩
theorem freq_le (i : Bool) (P : Finset ℂ) (g : Motion) :
    freq i P g ≤ k (pool i P) g := by
  apply card_le_card_of_injOn (twist i) _ (twist_iso i).injective.injOn
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_domain.mpr ⟨mem_union_right _ (mem_image_of_mem _ a),mem_union_left _ b⟩
theorem pool_size (i : Bool) (P : Finset ℂ) : (pool i P).card ≤ 2*P.card :=
  (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
def alpha (t : ℝ) : ℂ := 1 + t * Complex.I
@[simp] theorem alpha_re (t : ℝ) : (alpha t).re = 1 := by simp [alpha]
@[simp] theorem alpha_im (t : ℝ) : (alpha t).im = t := by simp [alpha]
def Here (s : ℂ) (g : Motion) : Prop :=
  ∃ t : ℝ, |t| ≤ 1 ∧ alpha t * g.u = s * conj (alpha t)
theorem here_of_pos {u : ℂ} (hu : ‖u‖ = 1) (h : 0 ≤ u.re) :
    ∃ t : ℝ, |t| ≤ 1 ∧ alpha t * u = conj (alpha t) := by
  have hp : 0 < 1+u.re := by linarith
  have he : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_pow]
  refine ⟨-u.im/(1+u.re),?_,?_⟩
  · rw [abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith [Complex.abs_im_le_norm u]
  · apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,alpha_re,alpha_im,Complex.conj_re,Complex.conj_im] <;> field_simp <;> nlinarith only [he]
theorem charts (g : Motion) (hu : ‖g.u‖ = 1) : Here 1 g ∨ Here (-1) g := by
  rcases le_total 0 g.u.re with h|h
  · left
    simpa [Here] using here_of_pos hu h
  · obtain ⟨t,ht,he⟩ := here_of_pos (u := -g.u) (by simpa using hu) (by simpa)
    exact .inr ⟨t,ht,by linear_combination -he⟩
def par (s : ℂ) (g : Motion) : ℝ := if h : Here s g then h.choose else 0
theorem par_spec (h : Here s g) :
    |par s g| ≤ 1 ∧ alpha (par s g) * g.u = s * conj (alpha (par s g)) := by
  rw [par,dif_pos h]
  exact h.choose_spec
def pack (t : ℝ) (x : ℂ) : V := ![t,x.re,x.im]
def read (p : V) : ℂ := ⟨p 1,p 2⟩
def loc (s : ℂ) (g : Motion) := pack (par s g) (alpha (par s g)*g.v)
@[simp] theorem read_pack (t : ℝ) (x : ℂ) : read (pack t x) = x := rfl
@[simp] theorem head_pack (t : ℝ) (x : ℂ) : pack t x 0 = t := rfl
theorem unpack (p : V) : pack (p 0) (read p) = p := by
  ext j
  fin_cases j <;> rfl
theorem alpha_one (t : ℝ) : 1 ≤ ‖alpha t‖ :=
  le_trans (by simp [alpha]) (Complex.abs_re_le_norm (alpha t))
theorem alpha_ne (t : ℝ) : alpha t ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans_le (alpha_one _)).ne'
theorem loc_inj (hg : Here s g) (hh : Here s h) (he : loc s g = loc s h) : g = h := by
  have et : par s g = par s h := congrFun he 0
  have ev := congrArg read he
  rw [loc,loc,read_pack,read_pack,et] at ev
  have eu := (par_spec hg).2
  rw [et,← (par_spec hh).2] at eu
  have hu := mul_left_cancel₀ (alpha_ne _) eu
  have hv := mul_left_cancel₀ (alpha_ne _) ev
  cases g; cases h; congr
theorem alpha_send (hg : Here s g) (x : ℂ) :
    alpha (par s g)*g.act x = alpha (par s g)*g.v + s*conj (alpha (par s g))*x := by
  rw [act,mul_add,← mul_assoc,(par_spec hg).2,add_comm]
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
theorem loc_le (hg : Here s g) (hv : ‖g.v‖ ≤ 2) : ‖loc s g‖ ≤ 10 := by
  have ht := (par_spec hg).1
  have hc : ‖alpha (par s g)‖ ≤ 2 := by
    linarith [show ‖alpha (par s g)‖ ≤ 1 + |par s g| by
      simpa using Complex.norm_le_abs_re_add_abs_im (alpha (par s g))]
  have hw : ‖alpha (par s g)*g.v‖ ≤ 4 := by
    rw [norm_mul]
    exact (mul_le_mul hc hv (norm_nonneg _) (by norm_num)).trans (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact ht.trans (by norm_num)
  · exact (Complex.abs_re_le_norm _).trans (hw.trans (by norm_num))
  · exact (Complex.abs_im_le_norm _).trans (hw.trans (by norm_num))
theorem shift_le (i : Bool) (hr : r ∈ All P)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1) : ‖(move i r).v‖ ≤ 2 := by
  change ‖r.2.1 - (move i r).u * twist i r.1.1‖ ≤ 2
  apply (norm_sub_le ..).trans
  rw [norm_mul,unit_move i hr,one_mul,twist_norm]
  linarith [hp _ (mem_offDiag.mp (mem_comparisons.mp hr).1).1,
    hp _ (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1]
theorem norm_read (z : V) : ‖read z‖ ≤ 2*‖z‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  exact add_le_add (norm_le_pi_norm z 1) (norm_le_pi_norm z 2)
set_option maxHeartbeats 1600000 in
theorem near {a : ℝ} (hg : Here s g) (hh : Here s h)
    (hs : ‖s‖ = 1) (hu : ‖h.u‖ = 1) (hv : ‖h.v‖ ≤ 2)
    (he : ‖loc s g - loc s h‖ ≤ a) (hx : ‖x‖ ≤ 1) :
    ‖g.act x - h.act x‖ ≤ 6*a := by
  have ht : ‖alpha (par s g) - alpha (par s h)‖ ≤ a := by
    rw [alpha,alpha,add_sub_add_left_eq_sub,← sub_mul,norm_mul,Complex.norm_I,mul_one,
      ← Complex.ofReal_sub,Complex.norm_real]
    exact (norm_le_pi_norm (loc s g - loc s h) 0).trans he
  have hr : ‖alpha (par s g)*g.v - alpha (par s h)*h.v‖ ≤ 2*a := by
    have hw := (norm_read _).trans (mul_le_mul_of_nonneg_left he (by norm_num))
    exact hw
  have hy : ‖h.act x‖ ≤ 3 := by
    apply (norm_add_le ..).trans
    rw [norm_mul,hu,one_mul]
    linarith
  have ha := (norm_nonneg _).trans he
  apply (le_mul_of_one_le_left (norm_nonneg _) (alpha_one (par s g))).trans
  rw [← norm_mul,show alpha (par s g) * (g.act x - h.act x) =
      (alpha (par s g)*g.v - alpha (par s h)*h.v) +
      s * conj (alpha (par s g)-alpha (par s h)) * x -
      (alpha (par s g)-alpha (par s h))*h.act x by
    rw [map_sub]
    linear_combination alpha_send hg x - alpha_send hh x]
  apply (norm_sub_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  simp only [norm_mul,hs,Complex.norm_conj,one_mul]
  nlinarith [norm_nonneg (alpha (par s g) - alpha (par s h))]
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
def ray (i : Bool) (s : ℂ) (p : Segment) : Ray where
  b := pack 0 (p.2 - s*twist i p.1)
  v := pack 1 (Complex.I * (p.2 + s*twist i p.1))
  zero := rfl
  one := rfl
theorem ray_inj (i : Bool) (hs : ‖s‖ = 1) : Function.Injective (ray i s) := by
  intro p q he
  have h₁ : p.2 - s*twist i p.1 = q.2 - s*twist i q.1 :=
    congrArg (fun r : Ray => read r.b) he
  have h₂ := mul_left_cancel₀ Complex.I_ne_zero
    (show Complex.I * (p.2 + s*twist i p.1) = Complex.I * (q.2 + s*twist i q.1) from
      congrArg (fun r : Ray => read r.v) he)
  refine Prod.ext ((twist_iso i).injective (mul_left_cancel₀
    (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)) ?_)) ?_
  · linear_combination h₂ / 2 - h₁ / 2
  · linear_combination h₂ / 2 + h₁ / 2
theorem ray_at (i : Bool) (s : ℂ) (p : Segment) (t : ℝ) :
    read ((ray i s p).atT t) = alpha t * p.2 - s * conj (alpha t) * twist i p.1 := by
  have eq : read ((ray i s p).atT t) = p.2 - s*twist i p.1 +
      t*(Complex.I*(p.2 + s*twist i p.1)) := by
    apply Complex.ext <;>
      simp [Wall.Ray.atT,ray,read,pack,Complex.mul_re,Complex.mul_im]
  rw [eq]
  simp only [alpha,map_add,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring
theorem ray_on {p : Segment} (hg : Here s g) :
    (ray i s p).On (loc s g) ↔ send i g p.1 = p.2 := by
  have h :
      read ((ray i s p).atT (loc s g 0)) = read (loc s g) ↔ send i g p.1 = p.2 := by
    rw [ray_at,loc,head_pack,read_pack,send]
    constructor
    · intro he
      apply mul_left_cancel₀ (alpha_ne (par s g))
      rw [alpha_send hg]
      linear_combination -he
    · intro he
      rw [← he,alpha_send hg]
      ring
  refine ⟨fun e => h.mp (congrArg read e),fun he => ?_⟩
  unfold Ray.On
  conv_lhs => rw [← unpack ((ray i s p).atT (loc s g 0)),Ray.height,h.mpr he]
  exact unpack _
def src (r : Comparison) := (r.1.1,r.2.1)
def dst (r : Comparison) := (r.1.2,r.2.2)
def flags (i : Bool) (s : ℂ) : Flags Comparison Motion where
  a r := ray i s (src r)
  b r := ray i s (dst r)
  x r := loc s (move i r)
  key r := move (!i) r
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
def chord (l m : Ray) : ℂ := read m.v - read l.v
theorem read_linear (u v : V) (a b : ℝ) :
    read (a • u + b • v) = a*read u + b*read v := by
  apply Complex.ext <;> simp [read,Complex.mul_re,Complex.mul_im]
theorem span_iff (l m w : Ray) :
    Span l m w ↔ ∃ t : ℝ, chord l w = t*chord l m := by
  constructor
  · rintro ⟨a,b,e⟩
    have he := congrFun e 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,l.one,m.one,w.one,mul_one] at he
    have hr : (a:ℂ)+b = 1 := by exact_mod_cast he
    refine ⟨b,?_⟩
    rw [chord,chord,← e,read_linear]
    linear_combination read l.v * hr
  · rintro ⟨t,h⟩
    refine ⟨1-t,t,?_⟩
    have he : (1-t) • l.v + t • m.v = w.v := by
      let A := (1-t) • l.v + t • m.v
      have h₀ : A 0 = w.v 0 := by simp [A,l.one,m.one,w.one]
      have h₁ : read A = read w.v := by
        dsimp only [A]
        rw [read_linear,Complex.ofReal_sub,Complex.ofReal_one]
        unfold chord at h
        linear_combination -h
      exact (unpack A).symm.trans (by rw [h₀,h₁,unpack])
    exact he
theorem chord_ne {l m : Ray} {p : V} (hl : l.On p) (hm : m.On p)
    (h : l ≠ m) : chord l m ≠ 0 := by
  intro e
  have he := (sub_eq_zero.mp e).symm
  apply h
  apply Ray.eq_of_v hl hm
  exact (unpack l.v).symm.trans (by rw [l.one,← m.one,he,unpack])
theorem real_ratio {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a = c * conj a) (hd : b = d * conj b) :
    c = d ↔ ∃ t : ℝ, b = t*a := by
  constructor
  · rintro rfl
    have hx : conj (b/a) = b/a := by
      rw [map_div₀,div_eq_div_iff (show conj a ≠ 0 by simpa using ha) ha]
      linear_combination conj b * hc - conj a * hd
    obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hx
    exact ⟨t,(div_eq_iff ha).mp ht⟩
  · rintro ⟨t,ht⟩
    apply mul_right_cancel₀ (show conj b ≠ 0 by simpa using hb)
    rw [← hd,ht,map_mul,Complex.conj_ofReal]
    linear_combination -(t:ℂ) * hc
theorem unit_eq (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
theorem send_vec (i : Bool) (hr : r ∈ All P) :
    vec r.2 = (move i r).u * twist i (vec r.1) := by
  simp only [vec,twist_sub,mul_sub]
  have h := send_snd i hr
  have h' := send_fst i r
  unfold send Motion.act at h h'
  linear_combination h' - h
theorem paired (i : Bool) (hs : ‖s‖ = 1) (hr : r ∈ All P) :
    chord ((flags i s).a r) ((flags i s).b r) =
      -(s*(move (!i) r).u) * conj (chord ((flags i s).a r) ((flags i s).b r)) := by
  let v := twist i (vec r.1)
  let w := (move (!i) r).u
  have h : vec r.2 = w * conj v := by
    rw [send_vec (!i) hr,twist_neg]
  have he : chord ((flags i s).a r) ((flags i s).b r) =
      Complex.I * (w * conj v + s*v) := by
    rw [← h]
    change Complex.I * (r.2.2+s*twist i r.1.2)-Complex.I*(r.2.1+s*twist i r.1.1) = _
    dsimp only [v,vec]
    rw [twist_sub]
    ring
  rw [he,map_mul,Complex.conj_I,map_add,map_mul,map_mul,starRingEnd_self_apply]
  have hw : ‖w‖ = 1 := unit_move _ hr
  change Complex.I*(w*conj v+s*v) = -(s*w)*(-Complex.I*(conj w*v+conj s*conj v))
  linear_combination -Complex.I*w*conj v * unit_eq hs - Complex.I*s*v * unit_eq hw
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
def HereSet (i : Bool) (s : ℂ) (A : Finset Comparison) :=
  ∀ r ∈ A, Here s (move i r)
theorem flags_left (h : Here s (move i r)) :
    ((flags i s).a r).On ((flags i s).x r) :=
  (ray_on h).mpr (send_fst i r)
theorem flags_right (hr : r ∈ All P) (h : Here s (move i r)) :
    ((flags i s).b r).On ((flags i s).x r) :=
  (ray_on h).mpr (send_snd i hr)
theorem flags_ne (i : Bool) (hs : ‖s‖ = 1) (hr : r ∈ All P) :
    (flags i s).a r ≠ (flags i s).b r := fun e =>
  (mem_offDiag.mp (mem_comparisons.mp hr).1).2.2
    (congrArg Prod.fst (ray_inj i hs e))
set_option maxHeartbeats 1600000 in
theorem flags_plane (hs : ‖s‖ = 1) (hr : r ∈ All P) (hz : z ∈ All P)
    (hu : Here s (move i r)) (hv : Here s (move i z))
    (he : (flags i s).a r = (flags i s).a z) :
    (flags i s).key r = (flags i s).key z ↔
      Span ((flags i s).a r) ((flags i s).b r) ((flags i s).b z) := by
  have h₁ := chord_ne (flags_left hu) (flags_right hr hu) (flags_ne _ hs hr)
  have h₂ := chord_ne (flags_left hv) (flags_right hz hv) (flags_ne _ hs hz)
  rw [span_iff]
  have h := real_ratio h₁ h₂ (paired i hs hr) (paired i hs hz)
  conv_rhs => arg 1; ext; lhs; rw [he]
  rw [← h,neg_inj,mul_right_inj' (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero))]
  change move (!i) r = move (!i) z ↔ _
  constructor
  · exact fun e => congrArg Motion.u e
  intro e
  have hx := ray_inj i hs he
  have ha : r.1.1 = z.1.1 := (Prod.mk.inj hx).1
  have hb : r.2.1 = z.2.1 := (Prod.mk.inj hx).2
  have hm := send_fst (!i) r
  unfold send act at hm
  rw [e,ha,hb,← send_fst (!i) z] at hm
  have f := add_left_cancel hm
  exact (show ∀ g h : Motion, g.u = h.u → g.v = h.v → g = h by
    rintro ⟨a,b⟩ ⟨c,d⟩ h₁ h₂; exact Motion.mk.injEq .. |>.mpr ⟨h₁,h₂⟩) _ _ e f
def Joined (p : Segment) (x : ℂ) : Prop := ∃ t : ℝ, x - p.1 = t*vec p
def LineCap (P : Finset ℂ) (B : ℕ) (p : Segment) : Prop :=
  (P.filter (Joined p)).card ≤ B
set_option maxHeartbeats 1600000 in
theorem simultaneous (hr : r ∈ All P) {x : ℂ}
    (he : send i (move i r) x = send (!i) (move (!i) r) x) :
    Joined r.1 x := by
  let a := twist i (vec r.1)
  let b := twist i (x - r.1.1)
  let u := (move i r).u
  let v := (move (!i) r).u
  have h₁ : u*a = v*conj a := by
    rw [show u*a = vec r.2 from (send_vec i hr).symm,send_vec (!i) hr,twist_neg]
  have h₂ : u*b = v*conj b := by
    have h := (send_fst i r).trans (send_fst (!i) r).symm
    simp only [send,act,twist_neg] at he h
    dsimp only [b,u,v]
    rw [twist_sub,map_sub]
    linear_combination he - h
  have hu : u ≠ 0 := norm_ne_zero_iff.mp ((unit_move i hr).trans_ne one_ne_zero)
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by
    dsimp only [a]; rw [twist_norm]
    exact norm_ne_zero_iff.mpr (vec_ne_zero (mem_comparisons.mp hr).1))
  have hc : conj (b/a) = b/a := by
    rw [map_div₀,div_eq_div_iff (show conj a ≠ 0 by simpa using ha) ha]
    apply mul_left_cancel₀ hu
    linear_combination conj b*h₁ - conj a*h₂
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hc
  refine ⟨t,(twist_iso i).injective ?_⟩
  rw [show twist i (x-r.1.1) = t*twist i (vec r.1) from (div_eq_iff ha).mp ht]
  cases i <;> simp [twist]
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
theorem move_ext (i : Bool) (hr : r ∈ All P) (hz : z ∈ All P)
    (hm : move i r = move i z) (hx : r.1.1 = z.1.1) (hy : r.1.2 = z.1.2) : r = z := by
  exact Prod.ext (Prod.ext hx hy) (Prod.ext
    (by rw [← send_fst i r,← send_fst i z,hm,hx])
    (by rw [← send_snd i hr,← send_snd i hz,hm,hy]))
theorem move_tag (hs : ‖s‖ = 1) (hr : Here s (move i r)) (hz : Here s (move i z))
    (he : (flags i s).first r = (flags i s).first z) :
    move i r = move i z ∧ r.1.1 = z.1.1 :=
  ⟨loc_inj hr hz (Prod.mk.inj he).1,(Prod.mk.inj (ray_inj i hs (Prod.mk.inj he).2)).1⟩
set_option maxHeartbeats 1600000 in
theorem flags_cap (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hl : ∀ r ∈ A, LineCap P B r.1) : AtMost A (flags i s).flag B := by
  intro T ht e
  rcases T.eq_empty_or_nonempty with h|⟨r,hr⟩
  · simp [h]
  have hm (z) (hz : z ∈ T) : move i z = move i r ∧ z.1.1 = r.1.1 := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (e z hz r hr)
    exact move_tag hs (hu _ (ht hz)) (hu _ (ht hr)) (Prod.ext h₁ (Prod.mk.inj h₂).2)
  apply le_trans _ (hl _ (ht hr))
  apply card_le_card_of_injOn (fun z => z.1.2)
  · intro z hz
    have hj := ha (ht hz)
    have eq : move (!i) z = move (!i) r := (Prod.mk.inj (Prod.mk.inj (e z hz r hr)).2).1
    refine mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hj).1).2.1,
      simultaneous (i := i) (ha (ht hr)) ?_⟩
    rw [← (hm z hz).1,← eq,send_snd i hj,send_snd (!i) hj]
  · exact fun z hz w hw h => move_ext i (ha (ht hz)) (ha (ht hw))
      ((hm z hz).1.trans (hm w hw).1.symm) ((hm z hz).2.trans (hm w hw).2.symm) h
def rays (i : Bool) (s : ℂ) (P : Finset ℂ) := (P ×ˢ P).image (ray i s)
theorem rays_le (i : Bool) (s : ℂ) (P : Finset ℂ) : (rays i s P).card ≤ P.card^2 :=
  card_image_le.trans (by rw [card_product,sq])
set_option maxHeartbeats 1600000 in
theorem flags_valid (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hl : ∀ r ∈ A, LineCap P B r.1) : (flags i s).Valid A (rays i s P) B where
  left r hr := mem_image_of_mem (ray i s) (mem_product.mpr
    ⟨(mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).1,
      (mem_offDiag.mp (mem_comparisons.mp (ha hr)).2.1).1⟩)
  right r hr := mem_image_of_mem (ray i s) (mem_product.mpr
    ⟨(mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).2.1,
      (mem_offDiag.mp (mem_comparisons.mp (ha hr)).2.1).2.1⟩)
  hit r hr := flags_left (hu _ hr)
  hit' r hr := flags_right (ha hr) (hu _ hr)
  ne r hr := flags_ne i hs (ha hr)
  inj r _ z _ h₁ h₂ := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (ray_inj i hs h₁)
    obtain ⟨e₃,e₄⟩ := Prod.mk.inj (ray_inj i hs h₂)
    exact Prod.ext (Prod.ext e₁ e₃) (Prod.ext e₂ e₄)
  plane r hr z hz := flags_plane hs (ha hr) (ha hz) (hu _ hr) (hu _ hz)
  cap := flags_cap ha hs hu hl
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
def End (t : Bool) (r : Comparison) : ℂ := if t then r.1.2 else r.1.1
def tag (i t : Bool) (r : Comparison) := (move i r,End t r)
theorem tag_cost (i t : Bool) (ha : A ⊆ All P) (hk : ∀ r ∈ A, freq i P (move i r) ≤ k') :
    AtMost A (tag i t) k' := by
  apply AtMost.mk
  intro r hr
  apply le_trans _ (hk r hr)
  apply card_le_card_of_injOn (End (!t))
  · intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    rw [← (Prod.mk.inj he).1]
    cases t
    · exact snd_mem _ (ha hz')
    · exact fst_mem _ (ha hz')
  · intro z hz w hw he
    obtain ⟨hu,hv⟩ := Prod.mk.inj ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    apply move_ext i (ha (mem_filter.mp hz).1) (ha (mem_filter.mp hw).1) hu
    · cases t; exact hv; exact he
    · cases t; exact he; exact hv
theorem tag_first (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (r : Comparison) (hr : r ∈ A) (z : Comparison) (hz : z ∈ A)
    (he : (flags i s).first r = (flags i s).first z) : tag i false r = tag i false z :=
  let e := move_tag hs (hu r hr) (hu z hz) he
  Prod.ext e.1 e.2
theorem tag_second (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (r : Comparison) (hr : r ∈ A) (z : Comparison) (hz : z ∈ A)
    (he : (flags i s).second r = (flags i s).second z) : tag i true r = tag i true z :=
  Prod.ext (loc_inj (hu r hr) (hu z hz) (Prod.mk.inj he).1)
    (Prod.mk.inj (ray_inj i hs (Prod.mk.inj he).2)).1
theorem tag_rent (i : Bool) (hs : ‖s‖ = 1) (r z : Comparison)
    (he : (flags (!i) s).rent r = (flags (!i) s).rent z) : tag i false r = tag i false z := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext (by simpa only [flags,Bool.not_not,tag] using h₁)
    (Prod.mk.inj (ray_inj (!i) hs h₂)).1
theorem cost_image {γ : Type*} [DecidableEq γ] {f : Comparison → γ} (i : Bool)
    (h : ∀ r ∈ A, ∀ z ∈ A, tag i false r = tag i false z → f r = f z) :
    (A.image f).card ≤ (A.image (tag i false)).card := by
  classical
  rw [← card_attach]
  choose r hr using (fun x : A.image f => mem_image.mp x.2)
  apply card_le_card_of_injOn (fun x => tag i false (r x))
  · exact fun x _ => mem_image_of_mem _ (hr x).1
  · intro x _ y _ he
    exact Subtype.ext ((hr x).2.symm.trans ((h _ (hr x).1 _ (hr y).1 he).trans (hr y).2))
theorem both_cost (i : Bool) (s t : ℂ) (A : Finset Comparison) :
    (A.image (flags i s).first).card ≤ (A.image (tag i false)).card ∧
    (A.image (flags (!i) t).rent).card ≤ (A.image (tag i false)).card := by
  have h (r z : Comparison) (he : tag i false r = tag i false z) :
      move i r = move i z ∧ src r = src z := by
    have hx : r.1.1 = z.1.1 := (Prod.mk.inj he).2
    have hm := (Prod.mk.inj he).1
    exact ⟨hm,Prod.ext hx (by change r.2.1 = z.2.1; rw [← send_fst i r,← send_fst i z,hm,hx])⟩
  constructor <;> apply cost_image <;> intro r _ z _ he <;>
    obtain ⟨hm,hx⟩ := h _ _ he <;>
    simp only [Flags.first,Flags.rent,flags,Bool.not_not,hm,hx]
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
def strip (i : Bool) (P : Finset ℂ) (r : Comparison) (d : ℕ) : Finset ℂ :=
  (dom (!i) P (move (!i) r)).filter fun y =>
    ‖send i (move i r) y - send (!i) (move (!i) r) y‖ ≤ 6/(d:ℝ)
def Within (i : Bool) (s : ℂ) (E : Finset Comparison) (d : ℕ) : Prop :=
  ∀ r ∈ E, ∀ z ∈ E, ‖loc s (move i r) - loc s (move i z)‖ ≤ 1/(d:ℝ)
theorem turn_rays (ha : A ⊆ All P) {t : ℂ} {l : Ray}
    (hf : l ∈ (flags (!i) t).lines A) :
    ∃ z ∈ A, ∃ y ∈ P, send i (move i z) y ∈ P ∧
      l = ray (!i) t (y,send i (move i z) y) := by
  rcases mem_union.mp hf with h|h
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (fst_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_fst]; rfl⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (snd_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_snd i (ha hz)]; rfl⟩
set_option maxHeartbeats 1600000 in
theorem strip_bound (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hw : Within i s A d) {t : ℂ} (hv : HereSet (!i) t A) (hr : r ∈ A) :
    (Flags.family ((flags (!i) t).lines A) ((flags (!i) t).x r)).card ≤
      (strip i P r d).card := by
  let h := move (!i) r
  let f (x : ℂ) := ray (!i) t (x,send (!i) h x)
  apply le_trans _ (card_image_le (s := strip i P r d) (f := f))
  apply card_le_card
  intro l hl
  obtain ⟨hl,ho⟩ := mem_filter.mp hl
  obtain ⟨z,hz,y,hy,he,rfl⟩ := turn_rays ha hl
  have hit : send (!i) h y = send i (move i z) y := (ray_on (hv _ hr)).mp ho
  apply mem_image.mpr
  refine ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hit.symm ▸ he⟩,?_⟩,by dsimp [f]; rw [hit]⟩
  change ‖send i (move i r) y - send (!i) h y‖ ≤ _
  rw [hit]
  apply (near (hu _ hr) (hu _ hz) hs (unit_move _ (ha hz)) (shift_le _ (ha hz) hp)
    (hw _ hr _ hz) (show ‖twist i y‖ ≤ 1 by rw [twist_norm]; exact hp y hy)).trans
  exact le_of_eq (by ring)
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
structure CutSet (A : Finset Comparison) (P : Finset ℂ) (i : Bool) (d k' B U : ℕ) :
    Prop where
  sub : A ⊆ All P
  cap : ∀ r ∈ A, LineCap P B r.1
  low : ∀ r ∈ A, freq i P (move i r) ≤ k'
  nearby : ∀ r ∈ A, (strip i P r d).card ≤ U
theorem CutSet.mono (h : CutSet A P i d k' B U) (he : E ⊆ A) :
    CutSet E P i d k' B U := ⟨he.trans h.sub,fun r hr => h.cap r (he hr),
    fun r hr => h.low r (he hr),fun r hr => h.nearby r (he hr)⟩
set_option maxHeartbeats 1600000 in
theorem CutSet.patches (H : CutSet A P i d k' B U)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    {t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hu : HereSet i s A) (hv : HereSet (!i) t A) :
    (flags i s).Opposed (flags (!i) t) A (rays i s P) B d k' U where
  front := flags_valid H.sub hs hu H.cap
  back := (flags_valid H.sub ht hv H.cap).restrict Subset.rfl
    (fun _ hr => mem_union_left _ (mem_image_of_mem _ hr))
    (fun _ hr => mem_union_right _ (mem_image_of_mem _ hr))
  turn := by
    let f := ray i s
    refine ⟨fun l => ray (!i) t (Function.invFun f l),?_⟩
    intro r _
    have he : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun (ray_inj i hs)
    exact ⟨congrArg (ray (!i) t) (he (src r)),congrArg (ray (!i) t) (he (dst r))⟩
  key := by
    intro r _ z _ e
    have e : move i r = move i z := by simpa only [flags,Bool.not_not] using e
    exact congrArg (loc s) e
  bounded := fun r hr => loc_le (hu r hr) (shift_le i (H.sub hr) hp)
  size := (tag_cost i false H.sub H.low).refine (tag_first hs hu) Subset.rfl
  size' := (tag_cost i true H.sub H.low).refine (tag_second hs hu) Subset.rfl
  size'' := (tag_cost i false H.sub H.low).refine
    (fun r _ z _ => tag_rent i ht r z) Subset.rfl
  strip := fun _ he hw _ hr =>
    (strip_bound hp (he.trans H.sub) hs (fun r h => hu r (he h)) hw
      (fun r h => hv r (he h)) hr).trans (H.nearby _ (he hr))
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
set_option maxHeartbeats 1600000 in
theorem first_budget (sparse_count : ∃ C:ℝ,1≤C ∧ Erdos89.Motion.SparseCount C) :
    ∃ D : ℕ, ∀ (P : Finset ℂ) (A : Finset Comparison) (i : Bool), A ⊆ All P →
      (A.image (tag i false)).card ≤ D*P.card^3 := by
  obtain ⟨C,hC,hs⟩ := sparse_count
  refine ⟨⌈16*C⌉₊,?_⟩
  intro P A i ha
  rcases A.eq_empty_or_nonempty with e|⟨r,hr⟩
  · simp [e]
  let G := A.image (move i)
  let Y := pool i P
  have hG (g : Motion) (hg : g ∈ G) : ‖g.u‖ = 1 ∧ 2 ≤ mass Y g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ⟨unit_move i (ha hz),by
      have := (freq_two i (ha hz)).trans (freq_le i P (move i z))
      change (2:ℝ) ≤ (k (pool i P) (move i z):ℝ)
      exact_mod_cast this⟩
  have hp := (hG _ (mem_image_of_mem _ hr)).2.trans (mass_le ..)
  have hb := (hs.full_band (by linarith) (fun g hg => (hG g hg).1) le_rfl hp
    (fun g hg => ⟨(hG g hg).2,mass_le ..⟩)).2
  have hc : (A.image (tag i false)).card ≤ ∑ g ∈ G, k Y g := by
    have ht : ∀ p ∈ A.image (tag i false), p.1 ∈ G := by
      intro p h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem (move i) hz
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) ht]
    apply sum_le_sum
    intro g _
    apply le_trans _ (freq_le i P g)
    apply card_le_card_of_injOn Prod.snd
    · intro p h
      obtain ⟨h,hg⟩ := mem_filter.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      rw [← hg]
      exact fst_mem i (ha hz)
    · intro p h q hq e
      exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp hq).2.symm) e
  apply hc.trans
  have he : (Y.card:ℝ) ≤ 2*P.card := by exact_mod_cast pool_size i P
  have hc' : (∑ g ∈ G, mass Y g) ≤ (⌈16*C⌉₊:ℝ)*(P.card:ℝ)^3 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
      (show 0 ≤ C by linarith)
    nlinarith only [hb,hm,mul_le_mul_of_nonneg_right (Nat.le_ceil (16*C))
      (show 0 ≤ (P.card:ℝ)^3 by positivity)]
  unfold mass at hc'
  exact_mod_cast hc'
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
theorem by_charts (i : Bool) (ha : A ⊆ All P)
    (h : ∀ E ⊆ A, ∀ s : ℂ, ‖s‖ = 1 → HereSet i s E → E.card ≤ B) :
    A.card ≤ 2*B := by
  let T (s : ℂ) := A.filter fun r => Here s (move i r)
  have hb (s : ℂ) (hs : ‖s‖ = 1) : (T s).card ≤ B :=
    h _ (filter_subset ..) s hs (fun _ hr => (mem_filter.mp hr).2)
  have he : A ⊆ T 1 ∪ T (-1) := by
    intro r hr
    simp only [mem_union,T,mem_filter,hr,true_and]
    exact charts _ (unit_move i (ha hr))
  exact (card_le_card he).trans ((card_union_le ..).trans
    ((Nat.add_le_add (hb _ (by simp)) (hb _ (by simp))).trans_eq (two_mul _).symm))
set_option maxHeartbeats 1600000 in
theorem strip_cut (sparse_count : ∃ C:ℝ,1≤C ∧ Erdos89.Motion.SparseCount C) : ∃ C : ℕ, ∀ {P : Finset ℂ} {A : Finset Comparison}
    {i : Bool} {d k' B U n : ℕ}, P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) →
    0 < d → k'*d ≤ n → U ≤ k' → CutSet A P i d k' B U →
    A.card ≤ C*(B+1)*(Nat.log 2 U+1)*n^3 := by
  obtain ⟨C,hC,st⟩ := Flags.projected
  obtain ⟨D,hD⟩ := first_budget sparse_count
  let K := 6000 + (50000000*C+400)*3000000 + 6*D
  refine ⟨4*K,?_⟩
  intro P A i d k' B U n hn hp hd hk hu H
  rw [show 4*K*(B+1)*(Nat.log 2 U+1)*n^3 =
    2*(2*(K*(B+1)*(Nat.log 2 U+1)*n^3)) by ring]
  apply by_charts i H.sub
  intro E hE s hs he
  apply by_charts (!i) (hE.trans H.sub)
  intro T hT t ht hv
  have hj := hT.trans hE
  have hf := (H.mono hj).patches hp hs ht (fun r hr => he r (hT hr)) hv
  have ha := (hD P T i (hj.trans H.sub)).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hn 3))
  have hb := both_cost i s t T
  refine hf.count st hd hk hu ((rays_le ..).trans (Nat.pow_le_pow_left hn 2))
    (hb.1.trans ha) ?_
  convert hb.2.trans ha using 1 <;> try rfl
  apply congrArg Finset.card
  ext z
  simp only [mem_image]
end Erdos89.Spin
end
end
section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
-- Crowded
def bump (t : ℝ) := max (1 - |t|) 0
def hat (r t : ℝ) := bump (r⁻¹*t) / r
def c := ∫ t, bump t
theorem cont_bump : Continuous bump := by unfold bump; fun_prop
theorem cont_hat (u : ℝ) : Continuous (hat u) := by unfold hat bump; fun_prop
theorem bump_pos (t : ℝ) : 0 ≤ bump t := le_max_right ..
theorem hat_pos (hr : 0 < r) (t : ℝ) : 0 ≤ hat r t := div_nonneg (bump_pos _) hr.le
theorem bump_sup : HasCompactSupport bump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro t ht
  change bump t ≠ 0 at ht
  have h : |t| ≤ 1 := by
    by_contra! h
    exact ht (max_eq_right (by linarith))
  exact abs_le.mp h
theorem c_pos : 0 < c :=
  cont_bump.integral_pos_of_hasCompactSupport_nonneg_nonzero bump_sup
    bump_pos (x := 0) (by norm_num [bump])
theorem hat_integral (hr : 0 < r) : ∫ t, hat r t = c := by
  simp only [hat,integral_div]
  have h := Measure.integral_comp_smul volume bump r⁻¹
  simp only [Module.finrank_self,pow_one,inv_inv,abs_of_pos hr,smul_eq_mul] at h
  rw [h,mul_div_cancel_left₀ _ hr.ne']
  rfl
theorem hat_shift (hr : 0 < r) (x : ℝ) : ∫ t, hat r (t+x) = c :=
  (integral_add_right_eq_self (hat r) x).trans (hat_integral hr)
theorem hat_le (hr : 0 < r) (t : ℝ) : hat r t ≤ 1/r := by
  exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg t,abs_nonneg (r⁻¹*t)])
    zero_le_one) hr.le
theorem hat_ge (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r/2) : 1/(2*r) ≤ hat r t := by
  have e : |r⁻¹*t| ≤ 1/2 := by
    rw [abs_mul,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr]; linarith
  calc
    _ = (1/2)/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_of_le_left (by linarith)) hr.le
theorem hat_support (hr : 0 < r) {t : ℝ} (ht : hat r t ≠ 0) : |t| ≤ r := by
  by_contra! h
  have he : 1 ≤ |r⁻¹*t| := by
    rw [abs_mul,abs_inv,abs_of_pos hr,le_inv_mul_iff₀ hr]
    linarith
  exact ht (by rw [hat,bump,max_eq_right (by linarith),zero_div])
theorem hat_lip (t s : ℝ) :
    |hat 4 t - hat 4 s| ≤ |t-s| := by
  have h := (abs_max_sub_max_le_abs (1-|(4:ℝ)⁻¹*t|) (1-|4⁻¹*s|) 0)
  rw [sub_sub_sub_cancel_left,abs_sub_comm (|4⁻¹*s|)] at h
  have he := abs_abs_sub_abs_le (4⁻¹*t) (4⁻¹*s)
  rw [← mul_sub,abs_mul] at he
  rw [hat,hat,← sub_div,abs_div]
  unfold bump
  norm_num at h he ⊢
  linarith [abs_nonneg (t-s)]
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
abbrev Param := ℝ × ℝ
def proj (x : ℂ) (z : Param) := z.2 + (x.re+z.1*x.im)
def ray (r : ℝ) (x : ℂ) (z : Param) := hat r (proj x z)
def weight (z : Param) := hat 4 z.1
theorem cont_proj (x : ℂ) : Continuous (proj x) := by unfold proj; fun_prop
theorem cont_ray (r : ℝ) (x : ℂ) : Continuous (ray r x) := by unfold ray hat bump proj; fun_prop
theorem cont_weight : Continuous weight := by unfold weight hat bump; fun_prop
theorem wp (z : Param) : 0 ≤ weight z := hat_pos (by norm_num) _
theorem rp (hr : 0 < r) (x : ℂ) (z : Param) : 0 ≤ ray r x z := hat_pos hr _
theorem ws {z : Param} (h : weight z ≠ 0) : |z.1| ≤ 4 := hat_support (by norm_num) h
theorem rs (hr : 0 < r) {z : Param} (h : ray r x z ≠ 0) : |proj x z| ≤ r :=
  hat_support hr h
theorem compact_bound {f : Param → ℝ} (hf : Continuous f)
    (h : ∀ z, f z ≠ 0 → |z.1| ≤ a ∧ |z.2| ≤ b) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -a) (b := a)).prod (isCompact_Icc (a := -b) (b := b)))
  intro z hz
  exact ⟨abs_le.mp (h z hz).1, abs_le.mp (h z hz).2⟩
theorem abs_proj (hr : 0 < r) (hz : ray r x z ≠ 0) (ha : |z.1| ≤ a) :
    |z.2| ≤ r + (|x.re| + a*|x.im|) := by
  have ht : |x.re + z.1*x.im| ≤ |x.re| + a*|x.im| :=
    (abs_add_le ..).trans (by rw [abs_mul]; gcongr)
  have hm := rs hr hz
  unfold proj at hm
  rw [abs_le] at ht hm ⊢
  constructor <;> linarith
theorem weighted (hr : 0 < r) {f : Param → ℝ} (hf : Continuous f) (x : ℂ) :
    Integrable (fun z => weight z * ray r x z * f z) := by
  apply compact_bound (a := 4) (b := r+(|x.re|+4*|x.im|)) (by simp only [weight,ray,hat,bump,proj]; fun_prop)
  intro z hz
  have h := left_ne_zero_of_mul hz
  have h₁ := ws (left_ne_zero_of_mul h)
  exact ⟨h₁,abs_proj hr (right_ne_zero_of_mul h) h₁⟩
theorem weighted_one (hr : 0 < r) (x : ℂ) :
    Integrable (fun z => weight z * ray r x z) := by
  simpa using weighted hr (continuous_const (y := (1:ℝ))) x
theorem wr_mass (hr : 0 < r) (x : ℂ) :
    ∫ z, weight z * ray r x z = c*c := by
  rw [show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod _ (weighted_one hr x)]
  simp only [weight,ray,proj,integral_const_mul,hat_shift hr]
  rw [integral_mul_const,hat_integral (by norm_num)]
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
def meet (x y : ℂ) : ℝ := (x.re-y.re)/(y.im-x.im)
theorem project_diff (hu : 0 < u) (hv : 0 < v)
    (hz : ray u x z * ray v y z ≠ 0) :
    |y.re-x.re + z.1*(y.im-x.im)| ≤ u+v := by
  have h₁ := rs hu (left_ne_zero_of_mul hz)
  have h₂ := rs hv (right_ne_zero_of_mul hz)
  rw [show y.re-x.re + z.1*(y.im-x.im) = proj y z - proj x z by unfold proj; ring]
  exact (abs_sub _ _).trans (by linarith)
theorem slope_le (hu : 0 < u) (hv : 0 < v)
    (hz : ray u x z * ray v y z ≠ 0) (h : y.im-x.im ≠ 0) :
    |z.1 - meet x y| ≤ (u+v)/|y.im-x.im| := by
  rw [le_div_iff₀ (abs_pos.mpr h),← abs_mul,meet,sub_mul,div_mul_cancel₀ _ h]
  rw [show z.1 * (y.im-x.im) - (x.re-y.re) = y.re-x.re+z.1*(y.im-x.im) by ring]
  exact project_diff hu hv hz
theorem pair_int (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    Integrable (fun z => ray u x z * ray v y z) := by
  let M := (u+v)/|y.im-x.im| + |meet x y|
  apply compact_bound (a := M) (b := u+(|x.re|+M*|x.im|)) (by simp only [weight,ray,hat,bump,proj]; fun_prop)
  intro z hz
  have he : |z.1| ≤ M := (abs_sub_abs_le_abs_sub _ _).trans (slope_le hu hv hz h) |>
    sub_le_iff_le_add.mp
  exact ⟨he,abs_proj hu (left_ne_zero_of_mul hz) he⟩
theorem at_zero (hu : 0 < u) (hv : 0 < v) (h : y.im ≠ 0) :
    ∫ z, ray u 0 z * ray v y z = c*c / |y.im| := by
  have hd : y.im-(0:ℂ).im ≠ 0 := by simpa using h
  rw [show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod_symm _ (pair_int hu hv hd)]
  have he (t : ℝ) : ∫ q, ray u 0 (q,t) * ray v y (q,t) = hat u t * (|y.im|⁻¹*c) := by
    simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,integral_const_mul]
    have hc := Measure.integral_comp_smul volume (fun p => hat v (p+(t+y.re))) y.im
    simp only [Module.finrank_self,pow_one,smul_eq_mul,abs_inv,hat_shift hv] at hc
    congr 1
    convert hc using 1
    apply integral_congr_ae
    filter_upwards with q
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const,hat_integral hu]
  ring
theorem pair_mass (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    ∫ z, ray u x z * ray v y z = c*c / |y.im-x.im| := by
  have h' : (y-x).im ≠ 0 := h
  rw [← show (y-x).im = y.im-x.im from rfl,← at_zero hu hv h',
    show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod _ (pair_int hu hv h),
    integral_prod _ (pair_int hu hv (show (y-x).im-(0:ℂ).im ≠ 0 by simpa))]
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_add_right_eq_self (fun t => ray u 0 (q,t) * ray v (y-x) (q,t))
    (x.re + q*x.im)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,Complex.sub_re,
    Complex.sub_im]
  congr 2
  ring
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
def kernel (u v : ℝ) (x y : ℂ) := ∫ z, weight z * ray u x z * ray v y z
theorem kernel_pos (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    0 ≤ kernel u v x y := integral_nonneg fun _ =>
  mul_nonneg (mul_nonneg (wp _) (rp hu _ _)) (rp hv _ _)
theorem kernel_swap (u v : ℝ) (x y : ℂ) : kernel u v x y = kernel v u y x := by
  unfold kernel
  apply integral_congr_ae
  filter_upwards with z
  ring
theorem kernel_top (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * v ≤ c*c := by
  unfold kernel
  rw [← integral_mul_const,← wr_mass hu x]
  apply integral_mono ((weighted hu (cont_ray v y) x).mul_const _) (weighted_one hu x)
  intro z
  dsimp only
  rw [mul_assoc]
  apply mul_le_of_le_one_right (mul_nonneg (wp _) (rp hu _ _))
  exact (le_div_iff₀ hv).mp (hat_le hv _)
theorem support_geom (hu : 0 < u) (hv : 0 < v)
    (hz : weight z * ray u x z * ray v y z ≠ 0) :
    ‖y-x‖ ≤ u+v+5*|y.im-x.im| := by
  have hl := left_ne_zero_of_mul hz
  have hm := ws (left_ne_zero_of_mul hl)
  have hd := project_diff hu hv (mul_ne_zero (right_ne_zero_of_mul hl) (right_ne_zero_of_mul hz))
  have h : |z.1*(y.im-x.im)| ≤ 4*|y.im-x.im| := by rw [abs_mul]; gcongr
  have h' : |y.re-x.re| ≤ u+v+4*|y.im-x.im| := by
    rw [abs_le] at hd h ⊢
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im (y-x)).trans (by
    rw [Complex.sub_re,Complex.sub_im]; linarith)
theorem kernel_zero (hu : 0 < u) (hv : 0 < v)
    (h : u+v+5*|y.im-x.im| < ‖y-x‖) : kernel u v x y = 0 := by
  unfold kernel
  rw [integral_eq_zero_of_ae]
  filter_upwards with z
  by_contra hn
  exact h.not_ge (support_geom hu hv hn)
theorem kernel_chord (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * |y.im-x.im| ≤ c*c := by
  by_cases h : y.im-x.im = 0
  · rw [h,abs_zero,mul_zero]
    exact mul_self_nonneg _
  rw [← le_div_iff₀ (abs_pos.mpr h),← pair_mass hu hv h]
  apply integral_mono (weighted hu (cont_ray v y) x) (pair_int hu hv h)
  intro z
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (rp hu _ _)
    ((hat_le (by norm_num : (0:ℝ) < 4) _).trans (by norm_num))) (rp hv _ _)
theorem kernel_off (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * ‖y-x‖ ≤ 7*(c*c) := by
  by_cases h : u+v+5*|y.im-x.im| < ‖y-x‖
  · rw [kernel_zero hu hv h,zero_mul]
    nlinarith
  have hx := kernel_top hv hu y x
  rw [kernel_swap] at hx
  calc
    _ ≤ kernel u v x y * (u+v+5*|y.im-x.im|) :=
      mul_le_mul_of_nonneg_left (le_of_not_gt h) (kernel_pos hu hv ..)
    _ ≤ _ := by linarith [kernel_top hu hv x y,kernel_chord hu hv x y]
theorem kernel_main (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    |kernel u v x y - hat 4 (meet x y) * (c*c / |y.im-x.im|)| ≤
      (u+v)/|y.im-x.im| * (c*c / |y.im-x.im|) := by
  have hp := pair_int hu hv h
  have hq := weighted hu (cont_ray v y) x
  unfold kernel
  rw [← pair_mass hu hv h,← integral_const_mul,← integral_const_mul,
    ← integral_sub hq (hp.const_mul _)]
  apply le_trans (abs_integral_le_integral_abs ..)
  apply integral_mono (hq.sub (hp.const_mul _)).abs (hp.const_mul _)
  intro z
  simp only [Pi.sub_apply]
  rw [mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (mul_nonneg (rp hu x z) (rp hv y z))]
  by_cases hz : ray u x z * ray v y z = 0
  · rw [hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right ((hat_lip ..).trans (slope_le hu hv hz h))
    (mul_nonneg (rp hu _ _) (rp hv _ _))
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
def gap (r a : ℝ) (x y : ℂ) :=
  kernel r r x y - kernel r a x y - kernel a r x y + kernel a a x y
theorem gap_crude (hr : 0 < r) (ha : r ≤ a) (x y : ℂ) :
    gap r a x y * max r ‖y-x‖ ≤ 14*(c*c) := by
  have hp := hr.trans_le ha
  have h : gap r a x y ≤ kernel r r x y + kernel a a x y := by
    unfold gap
    linarith only [kernel_pos hr hp x y,kernel_pos hp hr x y]
  apply (mul_le_mul_of_nonneg_right h (le_max_of_le_left hr.le)).trans
  rcases max_choice r ‖y-x‖ with e|e <;> rw [e,add_mul]
  · nlinarith only [kernel_top hr hr x y,kernel_top hp hp x y,
      mul_le_mul_of_nonneg_left ha (kernel_pos hp hp x y),mul_self_nonneg c]
  · linarith only [kernel_off hr hr x y,kernel_off hp hp x y]
set_option maxHeartbeats 1600000 in
theorem gap_large (hr : 0 < r) (ha : r ≤ a) (h : 4*a < ‖y-x‖) :
    gap r a x y * ‖y-x‖^2 ≤ 800*a*(c*c) := by
  have hp := hr.trans_le ha
  have hD := norm_nonneg (y-x)
  by_cases ht : 10*|y.im-x.im| < ‖y-x‖
  · rw [gap,kernel_zero hr hr (by linarith),kernel_zero hr hp (by linarith),
      kernel_zero hp hr (by linarith),kernel_zero hp hp (by linarith)]
    simp only [sub_zero,add_zero,zero_mul]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have h₀ : 0 < |y.im-x.im| := by linarith
  have hn := abs_pos.mp h₀
  have e : gap r a x y ≤ (2*a)/|y.im-x.im| * (c*c / |y.im-x.im|) * 4 := by
    have h' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ha h₀.le) (div_nonneg (mul_self_nonneg c) h₀.le)
    unfold gap
    have h₁ := (abs_le.mp (kernel_main hr hr hn)).2
    have h₂ := (abs_le.mp (kernel_main hr hp hn)).1
    have h₃ := (abs_le.mp (kernel_main hp hr hn)).1
    have h₄ := (abs_le.mp (kernel_main hp hp hn)).2
    simp only [div_eq_mul_inv] at h' h₁ h₂ h₃ h₄ ⊢
    linarith only [h',h₁,h₂,h₃,h₄]
  calc
    _ ≤ (2*a)/|y.im-x.im| * (c*c / |y.im-x.im|)*4 * (10*|y.im-x.im|)^2 :=
      mul_le_mul e (pow_le_pow_left₀ hD (le_of_not_gt ht) 2) (sq_nonneg _)
        (by have := c_pos; positivity)
    _ = _ := by field_simp; ring
def toll (a t : ℝ) := min (1/t) (a/t^2)
theorem gap_toll (hr : 0 < r) (ha : r ≤ a) (x y : ℂ) :
    gap r a x y ≤ 800*(c*c) * toll a (max r ‖y-x‖) := by
  have ht : 0 < max r ‖y-x‖ := lt_of_lt_of_le hr (le_max_left _ _)
  have hc := gap_crude hr ha x y
  have hp := mul_self_nonneg c
  rw [toll,mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith only [hc,hp]
  · rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos ht)]
    rcases lt_or_ge (4*a) ‖y-x‖ with h|h
    · rw [max_eq_right (by linarith)]
      linarith only [gap_large hr ha h]
    have hm : max r ‖y-x‖ ≤ 4*a := max_le (by linarith) h
    rw [sq,← mul_assoc]
    apply (mul_le_mul hc hm ht.le (by positivity)).trans
    nlinarith only [mul_nonneg (hr.trans_le ha).le hp]
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
def total (E : Finset ℂ) (r : ℝ) (z : Param) := ∑ x ∈ E, ray r x z
def gram (r a : ℝ) (x y : ℂ) (z : Param) :=
  weight z * (ray r x z - ray a x z) * (ray r y z - ray a y z)
def error (E : Finset ℂ) (r a : ℝ) (z : Param) :=
  weight z * (total E r z - total E a z)^2
theorem gram_int (hr : 0 < r) (ha : 0 < a) (x y : ℂ) :
    Integrable (gram r a x y) ∧ (∫ z, gram r a x y z) = gap r a x y := by
  have e : gram r a x y = fun z => (weight z * ray r x z * ray r y z -
      weight z * ray r x z * ray a y z) -
      (weight z * ray a x z * ray r y z - weight z * ray a x z * ray a y z) := by
    funext z; unfold gram; ring
  rw [e]
  have h₁ := weighted hr (cont_ray r y) x
  have h₂ := weighted hr (cont_ray a y) x
  have h₃ := weighted ha (cont_ray r y) x
  have h₄ := weighted ha (cont_ray a y) x
  refine ⟨(h₁.sub h₂).sub (h₃.sub h₄),?_⟩
  apply (integral_sub' (h₁.sub h₂) (h₃.sub h₄)).trans
  rw [integral_sub' h₁ h₂,integral_sub' h₃ h₄,gap]
  unfold kernel
  ring
theorem error_int (E : Finset ℂ) (hr : 0 < r) (ha : r ≤ a) :
    Integrable (error E r a) ∧
    (∫ z, error E r a z) ≤ 800*(c*c) *
      ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖) := by
  have e : error E r a = fun z => ∑ x ∈ E, ∑ y ∈ E, gram r a x y z := by
    funext z
    simp only [error,gram,total,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,sq]
    ring
  have hm (x y : ℂ) := gram_int hr (hr.trans_le ha) x y
  have hx (x : ℂ) : Integrable (fun z => ∑ y ∈ E, gram r a x y z) :=
    integrable_finsetSum _ (fun y _ => (hm x y).1)
  rw [e]
  refine ⟨integrable_finsetSum _ (fun x _ => hx x),?_⟩
  rw [integral_finsetSum _ (fun x _ => hx x),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [integral_finsetSum _ (fun y _ => (hm x y).1),Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => (hm x y).2.trans_le (gap_toll hr ha x y)
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
def plaque (r : ℝ) (w z : Param) :=
  hat (r/16) (z.1 + -w.1) * hat (r/16) (z.2 + -w.2)
theorem plaque_int (hr : 0 < r) (w : Param) :
    Integrable (plaque r w) ∧ ∫ z, plaque r w z = c*c := by
  have h : 0 < r/16 := by positivity
  constructor
  · apply compact_bound (a := r/16 + |w.1|) (b := r/16 + |w.2|)
      (by unfold plaque hat bump; fun_prop)
    intro z hz
    have ht := hat_support h (left_ne_zero_of_mul hz)
    have hu := hat_support h (right_ne_zero_of_mul hz)
    rw [← sub_eq_add_neg] at ht hu
    constructor
    · linarith [abs_sub_abs_le_abs_sub z.1 w.1]
    · linarith [abs_sub_abs_le_abs_sub z.2 w.2]
  · rw [show (volume : Measure Param) = volume.prod volume from rfl,
      show plaque r w = fun z => (fun t => hat (r/16) (t + -w.1)) z.1 *
        (fun t => hat (r/16) (t + -w.2)) z.2 from rfl]
    exact (integral_prod_mul (fun t => hat (r/16) (t + -w.1))
      (fun t => hat (r/16) (t + -w.2))).trans (by rw [hat_shift h,hat_shift h])
variable {w : Param}
theorem plaque_support (hr : 0 < r) (h : plaque r w z ≠ 0) :
    |z.1-w.1| ≤ r/16 ∧ |z.2-w.2| ≤ r/16 := by
  simp only [sub_eq_add_neg]
  exact ⟨hat_support (by positivity) (left_ne_zero_of_mul h),
    hat_support (by positivity) (right_ne_zero_of_mul h)⟩
theorem ray_ge (hr : 0 < r) (h : plaque r w z ≠ 0) (hx : ‖x‖ ≤ 2)
    (hp : |proj x w| ≤ r/4) : 1/(2*r) ≤ ray r x z := by
  have hm := (Complex.abs_im_le_norm x).trans hx
  obtain ⟨h₁,h₂⟩ := plaque_support hr h
  apply hat_ge hr
  have h3 : |(z.1-w.1)*x.im| ≤ r/16*2 := by rw [abs_mul]; gcongr
  unfold proj at hp ⊢
  rw [abs_le] at hp h₂ h3 ⊢
  constructor <;> linarith
def inside (E : Finset ℂ) (r : ℝ) (w : Param) :=
  E.filter fun x => |proj x w| ≤ r/4
structure Mark (E : Finset ℂ) (r a : ℝ) (x y : ℂ) (w : Param) : Prop where
  slope : |w.1| ≤ 1
  f : x ∈ inside E r w
  s : y ∈ inside E r w
  high : E.card*(4*r) ≤ a * (inside E r w).card
theorem total_nonneg (E : Finset ℂ) (hr : 0 < r) (z : Param) :
    0 ≤ total E r z := Finset.sum_nonneg fun _ _ => rp hr _ _
theorem high (hr : 0 < r) (ha : 0 < a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (h : plaque r w z ≠ 0) (hm : Mark E r a x y w) :
    2 * total E a z ≤ total E r z := by
  calc
    _ ≤ 2 * ∑ _x ∈ E, 1/a := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun _ _ => hat_le ha _)) zero_le_two
    _ ≤ ∑ _x ∈ inside E r w, 1/(2*r) := by
      rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
      field_simp
      linarith [hm.high]
    _ ≤ ∑ x ∈ inside E r w, ray r x z :=
      Finset.sum_le_sum fun x hx => ray_ge hr h (he x (Finset.mem_filter.mp hx).1)
        (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      fun _ _ _ => rp hr _ _
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
theorem marked_near (hr : 0 < r) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    {w : Param} (hm : Mark E r a x y w) (z : Param) :
    plaque r w z ≤ 1024 * (ray r x z * ray r y z) := by
  by_cases h : plaque r w z = 0
  · rw [h]
    exact mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
  have hp (t) : hat (r/16) t ≤ 32 * (1/(2*r)) := (hat_le (by positivity) _).trans_eq (by ring)
  have hf (p) (h' : p ∈ inside E r w) := ray_ge hr h (he _ (Finset.mem_filter.mp h').1)
    (Finset.mem_filter.mp h').2
  calc
    _ ≤ 32*ray r x z * (32*ray r y z) := mul_le_mul
      ((hp _).trans (by gcongr; exact hf _ hm.f)) ((hp _).trans (by gcongr; exact hf _ hm.s))
      (hat_pos (by positivity) _) (mul_nonneg (by norm_num) (rp hr _ _))
    _ = _ := by ring
open Finset in
set_option maxHeartbeats 1600000 in
theorem mark_sum (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S : Finset Segment} {W : Segment → Param}
    (hM : ∀ p ∈ S, Mark E r a p.1 p.2 (W p)) (z : Param) :
    ∑ p ∈ S, plaque r (W p) z ≤ 32768 * error E r a z := by
  have hsub : S ⊆ E ×ˢ E := by
    intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp (hM p hp).f).1,(mem_filter.mp (hM p hp).s).1⟩
  by_cases h : ∀ p ∈ S, plaque r (W p) z = 0
  · rw [sum_eq_zero h]
    exact mul_nonneg (by norm_num) (mul_nonneg (wp _) (sq_nonneg _))
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  have hw : 1/8 ≤ weight z := by
    have hb : |z.1| ≤ (4:ℝ)/2 := by
      linarith [abs_sub_abs_le_abs_sub z.1 (W p).1,(plaque_support hr h).1,(hM p hp).slope]
    simpa only [weight,show (2:ℝ)*4=8 by norm_num] using hat_ge (by norm_num : (0:ℝ)<4) hb
  have ht : total E r z ≤ 2*(total E r z-total E a z) := by
    linarith [high hr (hr.trans_le ha) he h (hM p hp)]
  calc
    _ ≤ ∑ p ∈ S, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum fun _ hp => marked_near hr he (hM _ hp) z
    _ ≤ ∑ p ∈ E ×ˢ E, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
    _ = 1024*(total E r z)^2 := by
      rw [← mul_sum,sum_product,total,sq,sum_mul]
      simp only [mul_sum]
    _ ≤ 1024 * (2*(total E r z-total E a z))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (total_nonneg E hr _) ht 2) (by norm_num)
    _ = 32768 * (1/8*(total E r z-total E a z)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (by norm_num)
open Finset in
set_option maxHeartbeats 1600000 in
theorem crowded (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S : Finset Segment}
    (hM : ∀ p ∈ S, ∃ w, Mark E r a p.1 p.2 w) :
    (S.card:ℝ) ≤ 30000000 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖) := by
  choose! W hw using hM
  have hi := error_int E hr ha
  have h := integral_mono (integrable_finsetSum S (fun p _ => (plaque_int hr (W p)).1))
    (hi.1.const_mul 32768) (mark_sum hr hr' ha he hw)
  rw [integral_finsetSum S (fun p _ => (plaque_int hr (W p)).1)] at h
  simp only [(plaque_int hr _).2,sum_const,nsmul_eq_mul] at h
  have heq := integral_const_mul (μ := (volume : Measure Param)) (32768:ℝ) (error E r a)
  apply le_trans (b := 26214400 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖))
  · apply le_of_mul_le_mul_right _ (show 0 < c*c by have := c_pos; positivity)
    change (S.card:ℝ)*(c*c) ≤ ∫ z, 32768*error E r a z at h
    rw [heq] at h
    linarith [hi.2]
  · apply mul_le_mul_of_nonneg_right (by norm_num)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      have := hr.trans_le ha
      unfold toll
      positivity
end Erdos89.Shade
end
end
section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
open Finset Spin
variable {S : Finset Segment} {d : ℕ}
-- FullCut
def wedge (v w : ℂ) : ℝ := v.im*w.re - v.re*w.im
def Tube (p : Segment) (x : ℂ) (b : ℝ) : Prop :=
  |wedge (vec p) (x - p.1)| ≤ b * ‖vec p‖
def massStrip (E : Finset ℂ) (p : Segment) (b : ℝ) :=
  (E.filter fun x => Tube p x b).card
def Thick (E : Finset ℂ) (r a : ℝ) (p : Segment) : Prop :=
  p ∈ E.offDiag ∧ (E.card:ℝ) * (4*r) ≤ a * massStrip E p (r/8)
set_option maxHeartbeats 1600000 in
theorem tube_mark {p : Segment} (hr : 0 < r) (ha : r ≤ a)
    (ht : Thick E r a p) (h : |(vec p).re| ≤ |(vec p).im|) :
    ∃ w, Mark E r a p.1 p.2 w := by
  have hm := (Complex.norm_le_abs_re_add_abs_im (vec p)).trans
    (show _ ≤ 2*|(vec p).im| by linarith only [h])
  have hp : 0 < |(vec p).im| := by linarith [norm_pos_iff.mpr (vec_ne_zero ht.1)]
  let t := -(vec p).re/(vec p).im
  let w : Param := (t,-(p.1.re+t*p.1.im))
  have he (x : ℂ) : proj x w * (vec p).im = wedge (vec p) (x - p.1) := by
    simp only [proj,w,t,wedge,Complex.sub_re,Complex.sub_im]
    field_simp [abs_pos.mp hp]
    ring
  have hx : proj p.1 w = 0 := by simp [proj,w]
  have hy : proj p.2 w = 0 := (mul_eq_zero.mp (show proj p.2 w * (vec p).im = 0 by
    rw [he]; unfold wedge vec; ring)).resolve_right (abs_pos.mp hp)
  have hu := mem_offDiag.mp ht.1
  refine ⟨w,?_,mem_filter.mpr ⟨hu.1,by rw [hx,abs_zero]; positivity⟩,
    mem_filter.mpr ⟨hu.2.1,by rw [hy,abs_zero]; positivity⟩,ht.2.trans ?_⟩
  · change |t| ≤ 1
    unfold t
    rw [abs_div,abs_neg,div_le_iff₀ hp,one_mul]
    exact h
  · apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, he]
    exact hx'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hm hr.le])
def turn (p : Segment) : Segment := (p.1 * Complex.I,p.2 * Complex.I)
theorem turn_inj : Function.Injective turn := fun _ _ h => Prod.ext
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).1)
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).2)
set_option maxHeartbeats 1600000 in
theorem turn_thick {p : Segment} (hr : 0 < r) (ha : r ≤ a) (ht : Thick E r a p) :
    Thick (E.image (· * Complex.I)) r a (turn p) := by
  have hi : Function.Injective (fun x : ℂ => x*Complex.I) :=
    fun _ _ => mul_right_cancel₀ Complex.I_ne_zero
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ht.1
  refine ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,hi.ne hn⟩,?_⟩
  rw [card_image_of_injective _ hi]
  apply ht.2.trans
  apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ hi.injOn
  intro x h
  obtain ⟨hx,he⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
  change Tube (turn p) (x*Complex.I) _
  have ev : vec (turn p) = vec p * Complex.I := (sub_mul ..).symm
  unfold Tube
  rw [ev,norm_mul,Complex.norm_I,mul_one,
    show x*Complex.I - (turn p).1 = (x-p.1)*Complex.I by rw [sub_mul]; rfl,
    show wedge (vec p * Complex.I) ((x-p.1)*Complex.I) = wedge (vec p) (x-p.1) by
      simp only [wedge,Complex.mul_I_re,Complex.mul_I_im]; ring]
  exact he
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
open Finset Spin
variable {S : Finset Segment} {d : ℕ}
def energy (E : Finset ℂ) (r a : ℝ) :=
  ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖)
theorem turn_energy (E : Finset ℂ) (r a : ℝ) :
    energy (E.image (· * Complex.I)) r a = energy E r a := by
  have hi : Function.Injective (fun x : ℂ => x*Complex.I) :=
    fun _ _ => mul_right_cancel₀ Complex.I_ne_zero
  rw [energy,energy,sum_image hi.injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image hi.injOn]
  simp only [← sub_mul,norm_mul,Complex.norm_I,mul_one]
set_option maxHeartbeats 1600000 in
theorem thick_cost (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (ht : ∀ p ∈ S, Thick E r a p) : (S.card:ℝ) ≤ 60000000*energy E r a := by
  let P (p : Segment) := |(vec p).re| ≤ |(vec p).im|
  let A := S.filter P
  let T := S.filter fun p => ¬P p
  have h₁ : (A.card:ℝ) ≤ 30000000*energy E r a := crowded hr hr' ha he
    (fun p hp => tube_mark hr ha (ht p (mem_filter.mp hp).1) (mem_filter.mp hp).2)
  have h₂ : (T.card:ℝ) ≤ 30000000*energy E r a := by
    rw [← turn_energy,← card_image_of_injective _ turn_inj]
    apply crowded hr hr' ha
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simpa using he x hx
    intro p hp
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp'
    apply tube_mark hr ha (turn_thick hr ha (ht _ hp))
    rw [show vec (turn p) = vec p * Complex.I from (sub_mul ..).symm,
      Complex.mul_I_re,Complex.mul_I_im,abs_neg]
    exact le_of_not_ge h
  have eq : A.card + T.card = S.card := card_filter_add_card_filter_not ..
  rw [← eq,Nat.cast_add]
  linarith
theorem toll_nonneg (ha : 0 ≤ a) (hr : 0 < r) : 0 ≤ toll a r := by
  unfold toll; positivity
theorem toll_anti (ha : 0 ≤ a) (hr : 0 < r) (h : r ≤ u) : toll a u ≤ toll a r := by
  unfold toll; gcongr
theorem energy_le (E : Finset ℂ) (hr : 0 < r) (ha : 0 ≤ a) (hv : 0 < v) (h : v ≤ r) :
    energy E r a ≤ (E.card:ℝ) / r + ∑ p ∈ E.offDiag, toll a (max v (lengthOf p)) := by
  let f (p : Segment) := toll a (max r (lengthOf p))
  have e : energy E r a = ∑ p ∈ E ×ˢ E, f p := by
    rw [sum_product,energy]; simp only [f,lengthOf,dist_eq_norm,norm_sub_rev]
  rw [e,← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  apply add_le_add
  · apply le_trans (b := ∑ _ ∈ E.diag, (1:ℝ)/r)
    · apply sum_le_sum
      intro p _
      exact (min_le_left ..).trans (one_div_le_one_div_of_le hr (le_max_left ..))
    rw [sum_const,nsmul_eq_mul,diag_card,mul_one_div]
  · apply sum_le_sum
    intro p _
    exact toll_anti ha (hv.trans_le (le_max_left _ _)) (max_le_max h le_rfl)
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}
open Finset Spin
variable {S : Finset Segment} {d : ℕ}
theorem wedge_norm (x y : ℂ) : ‖y*conj x - conj y*x‖ = 2*|wedge x y| := by
  have he : y*conj x - conj y*x = -2*Complex.I*(wedge x y:ℂ) := by
    apply Complex.ext <;> simp [wedge,Complex.mul_re,Complex.mul_im]; ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num
theorem wedge_twist (i : Bool) (x y : ℂ) :
    |wedge (twist i x) (twist i y)| = |wedge x y| := by
  cases i
  · rfl
  simp only [twist,if_true]
  rw [show wedge (conj x) (conj y) = -wedge x y by simp [wedge]; ring,abs_neg]
variable {p : Comparison} {P : Finset ℂ} {i : Bool} {m : ℕ}
theorem agree_tube (hr : p ∈ All P) (i : Bool) (x : ℂ) :
    ‖send i (move i p) x - send (!i) (move (!i) p) x‖ * ‖vec p.1‖ =
      2*|wedge (vec p.1) (x-p.1.1)| := by
  let u := (move i p).u
  let v := (move (!i) p).u
  let a := twist i (vec p.1)
  let b := twist i (x-p.1.1)
  have he : u*a = v*conj a := by
    rw [show u*a = vec p.2 from (send_vec i hr).symm,send_vec (!i) hr,twist_neg]
  have hd : send i (move i p) x - send (!i) (move (!i) p) x = u*b-v*conj b := by
    have hm := (send_fst i p).trans (send_fst (!i) p).symm
    simp only [send,Motion.act,twist_neg] at hm ⊢
    dsimp only [u,v,b]
    rw [twist_sub,map_sub]
    linear_combination hm
  have ht : ‖vec p.1‖ = ‖conj a‖ := by simp [a]
  rw [hd,ht,← norm_mul, show (u*b - v*conj b)*conj a = u*(b*conj a - conj b*a) by
    linear_combination conj b * he,norm_mul,show ‖u‖ = 1 from unit_move i hr,one_mul,
    wedge_norm,wedge_twist]
theorem strip_subset (hr : p ∈ All P) (hw : 24/(d:ℝ) ≤ r) :
    strip i P p d ⊆ (dom (!i) P (move (!i) p)).filter fun x => Tube p.1 x (r/8) := by
  intro x hx
  obtain ⟨hm,hc⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm,?_⟩
  have h : 6/(d:ℝ) ≤ 2*(r/8) := by simp only [div_eq_mul_inv] at hw ⊢; linarith only [hw]
  unfold Tube
  linarith only [agree_tube hr i x,mul_le_mul_of_nonneg_right (hc.trans h) (norm_nonneg (vec p.1))]
theorem thick_of_strip (hr : p ∈ All P) (hw : 24/(d:ℝ) ≤ r) (ha : 0 < a)
    (hm : m ≤ (strip i P p d).card)
    (he : (Spin.freq (!i) P (move (!i) p):ℝ)*(4*r) ≤ a*m) :
    Thick (dom (!i) P (move (!i) p)) r a p.1 := by
  exact ⟨mem_offDiag.mpr ⟨fst_mem _ hr,snd_mem _ hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩,
    he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm.trans
      (Finset.card_le_card (strip_subset hr hw)))) ha.le)⟩
end Erdos89.Shade
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
variable {v a l C η F : ℝ}
open Shade
def fiber (i : Bool) (A : Finset Comparison) (g : Motion) :=
  A.filter fun r => move i r = g
theorem mem_fiber : r ∈ fiber i A g ↔ r ∈ A ∧ move i r = g := mem_filter
theorem source_fiber (ha : A ⊆ All P) (hi : r ∈ fiber i A g) :
    r.1 ∈ (dom i P g).offDiag := by
  obtain ⟨hr,rfl⟩ := mem_fiber.mp hi
  exact mem_offDiag.mpr ⟨fst_mem i (ha hr),snd_mem i (ha hr),
    (mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).2.2⟩
theorem source_inj (ha : A ⊆ All P) (i : Bool) (g : Motion) :
    Set.InjOn Prod.fst (↑(fiber i A g) : Set Comparison) := by
  intro r hr z hz e
  obtain ⟨hr,he⟩ := mem_fiber.mp hr
  obtain ⟨hz,hg⟩ := mem_fiber.mp hz
  exact move_ext i (ha hr) (ha hz) (he.trans hg.symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
def twin (i : Bool) (g : Motion) (p : Segment) : Segment :=
  (send i g p.1,send i g p.2)
theorem twin_mem {p : Segment} (hp : p ∈ (dom i P g).offDiag) (hg : ‖g.u‖ = 1) :
    (p,twin i g p) ∈ fiber i (All P) g := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hm : (p,twin i g p) ∈ All P :=
    mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,mem_offDiag.mpr
      ⟨hx',hy',((Motion.isometry hg).comp (twist_iso i)).injective.ne hne⟩,
      (send_dist _ hg _ _).symm⟩
  exact mem_fiber.mpr ⟨hm, Motion.eq_of_agree ((twist_iso i).injective.ne hne)
    (send_fst i _) (send_snd i hm)⟩
theorem fiber_source (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).image Prod.fst = (dom i P g).offDiag := by
  ext p
  exact ⟨fun h => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact source_fiber Subset.rfl hr, fun h => mem_image.mpr ⟨_,twin_mem h hg,rfl⟩⟩
theorem fiber_count (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).card = freq i P g * (freq i P g - 1) := by
  rw [← card_image_iff.mpr (source_inj (P := P) Subset.rfl i g),fiber_source P i hg,
    offDiag_card, Nat.mul_sub, Nat.mul_one, freq]
theorem fiber_sq (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) (h : 2 ≤ freq i P g) :
    (freq i P g:ℝ)^2 ≤ 2*(fiber i (All P) g).card := by
  rw [fiber_count P i hg]
  exact_mod_cast (show freq i P g ^ 2 ≤ 2*(freq i P g*(freq i P g-1)) by
    rw [sq]
    nlinarith only [Nat.mul_le_mul_left (freq i P g) (show freq i P g ≤ 2*(freq i P g-1) by omega)])
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
variable {v a l C η F : ℝ}
open Shade
def tollSum (A : Finset Comparison) (v a : ℝ) :=
  ∑ r ∈ A, toll a (max v (lengthOf r.1))
theorem fiber_toll (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) (v a : ℝ) :
    tollSum (fiber i (All P) g) v a =
      ∑ p ∈ (dom i P g).offDiag, toll a (max v (lengthOf p)) := by
  rw [← fiber_source P i hg, sum_image (source_inj (P := P) Subset.rfl i g)]
  rfl
theorem fiberwise_toll (P : Finset ℂ) (i : Bool) (v a : ℝ) :
    ∑ g ∈ (All P).image (move i), tollSum (fiber i (All P) g) v a =
      tollSum (All P) v a :=
  sum_fiberwise_of_maps_to (fun _ hr => mem_image_of_mem (move i) hr) _
set_option maxHeartbeats 1600000 in
theorem unhappy_fiber (ha : A ⊆ All P) (hp : ∀ y ∈ P, ‖y‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l)
    (hd : (k':ℝ)*(24/d) ≤ l)
    (hA : ∀ r ∈ A, U < (strip i P r d).card ∧ freq (!i) P (move (!i) r) ≤ k')
    (hg : ‖g.u‖ = 1) :
    ((fiber (!i) A g).card:ℝ) ≤ 60000000 *
      (2*((fiber (!i) (All P) g).card:ℝ) / l + tollSum (fiber (!i) (All P) g) v a) := by
  rw [fiber_toll P (!i) hg]
  rcases eq_empty_or_nonempty (fiber (!i) A g) with he|⟨r,hr⟩
  · rw [he,card_empty,Nat.cast_zero]
    have h : 0 ≤ ∑ p ∈ (dom (!i) P g).offDiag, toll a (max v (lengthOf p)) :=
      sum_nonneg fun _ _ => toll_nonneg ha'.le (hv.trans_le (le_max_left ..))
    positivity
  obtain ⟨hr',he⟩ := mem_fiber.mp hr
  let m : ℝ := freq (!i) P g
  have h2 : 2 ≤ freq (!i) P g := he ▸ freq_two (!i) (ha hr')
  have hm' : 0 < m := by dsimp only [m]; positivity
  have hk : m ≤ k' := by
    unfold m; rw [← he]; exact_mod_cast (hA r hr').2
  have h₀ : l ≤ m := hm.trans (Nat.cast_le.mpr (by
    rw [← he]
    exact (hA r hr').1.le.trans (card_filter_le ..)))
  have hv' : v ≤ l/m := (le_div_iff₀ hm').mpr (by nlinarith)
  have hw : 24/(d:ℝ) ≤ l/m := (le_div_iff₀ hm').mpr (by
    nlinarith [show 0 ≤ 24/(d:ℝ) by positivity])
  have hw' : l/m ≤ a := by
    rw [div_le_iff₀ hm']
    have hu : (U:ℝ) ≤ m := by
      unfold m; rw [← he]; exact_mod_cast (hA r hr').1.le.trans (card_filter_le ..)
    nlinarith
  have ht : ∀ p ∈ (fiber (!i) A g).image Prod.fst, Thick (dom (!i) P g) (l/m) a p := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨hz,ez⟩ := mem_fiber.mp hz
    have hh : (freq (!i) P (move (!i) z):ℝ)*(4*(l/m)) ≤ a*U := by
      rw [ez,show (freq (!i) P g:ℝ) = m from rfl]
      convert hU using 1; try rfl
      field_simp
    exact ez ▸ thick_of_strip (ha hz) hw ha' (hA z hz).1.le hh
  rw [← card_image_iff.mpr (source_inj ha (!i) g)]
  have he' : ∀ y ∈ dom (!i) P g, ‖y‖ ≤ 2 := fun y hy => hp _ (mem_filter.mp hy).1
  apply (thick_cost (div_pos hl hm') ((div_le_one hm').mpr h₀) hw' he' ht).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (energy_le _ (div_pos hl hm') ha'.le hv hv').trans
  apply add_le_add_left
  change m / (l/m) ≤ _
  rw [div_div_eq_mul_div,← sq]
  exact div_le_div_of_nonneg_right (fiber_sq P _ hg h2) hl.le
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Wall Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
variable {v a l C η F : ℝ}
set_option maxHeartbeats 1600000 in
theorem unhappy (ha : A ⊆ All P) (hp : ∀ y ∈ P, ‖y‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l) (hd : (k':ℝ)*(24/d) ≤ l)
    (hA : ∀ r ∈ A, U < (strip i P r d).card ∧ freq (!i) P (move (!i) r) ≤ k') :
    (A.card:ℝ) ≤ 60000000 * (2*((All P).card:ℝ)/l + tollSum (All P) v a) := by
  let G := (All P).image (move (!i))
  have hu (g : Motion) (hg : g ∈ G) : ‖g.u‖ = 1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact unit_move _ hz
  have hf {S : Finset Comparison} (h : S ⊆ All P) :
      (S.card:ℝ) = ∑ g ∈ G, ((fiber (!i) S g).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := S) (t := G)
      (f := move (!i)) (fun _ hr => mem_image_of_mem _ (h hr))
  rw [hf ha,hf Subset.rfl, ← fiberwise_toll P (!i), mul_sum,sum_div,
    ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun g hg => unhappy_fiber ha hp hv hl ha' hm hU hb hd hA (hu g hg)
def Cuts (C : ℕ) : Prop :=
  ∀ {P : Finset ℂ} {A : Finset Comparison} {i : Bool} {d b B U n : ℕ}, P.card ≤ n →
    (∀ y ∈ P, ‖y‖ ≤ 1) → 0 < d → b*d ≤ n → U ≤ b → CutSet A P i d b B U →
    A.card ≤ C*(B+1)*(Nat.log 2 U+1)*n^3
theorem cuts (sparse_count : ∃ C:ℝ,1≤C ∧ Erdos89.Motion.SparseCount C) : ∃ C, Cuts C := strip_cut sparse_count
set_option maxHeartbeats 1600000 in
theorem Cuts.double {D : ℕ} (hD : Cuts D) (ha : A ⊆ All P) (hn : P.card ≤ n)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1) (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l) (hd : (k':ℝ)*(24/d) ≤ l)
    (hd' : 0 < d) (hbd : b*d ≤ n) (hu : U ≤ b)
    (hc : ∀ r ∈ A, LineCap P B r.1)
    (h : ∀ r ∈ A, freq i P (move i r) ≤ b ∧ freq (!i) P (move (!i) r) ≤ k') :
    (A.card:ℝ) ≤ (D:ℝ)*(B+1)*((Nat.log 2 U:ℝ)+1)*n^3 +
      60000000 * (2*((All P).card:ℝ)/l + tollSum (All P) v a) := by
  let T (r : Comparison) := (strip i P r d).card ≤ U
  have hT : CutSet (A.filter T) P i d b B U :=
    ⟨(filter_subset ..).trans ha,fun r hr => hc r (mem_filter.mp hr).1,
      fun r hr => (h r (mem_filter.mp hr).1).1,fun _ hr => (mem_filter.mp hr).2⟩
  rw [← card_filter_add_card_filter_not (s:=A) T,Nat.cast_add]
  apply add_le_add
  · exact_mod_cast hD hn hp hd' hbd hu hT
  · exact unhappy (i := i) ((filter_subset ..).trans ha) (fun y hy => (hp y hy).trans (by norm_num))
      hv hl ha' hm hU hb hd fun r hr =>
        ⟨lt_of_not_ge (mem_filter.mp hr).2,(h r (mem_filter.mp hr).1).2⟩
end Erdos89.Spin
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {C H : ℝ} {P : Finset ℂ} {G : Finset Motion}
-- Selective
theorem log_scale {n : ℕ} (hn : (1:ℝ) ≤ n) : 1/2 ≤ L n := by
  rw [L,Real.log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
  linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
theorem log_scale_nonneg (n : ℕ) : 0 ≤ L n := by
  by_cases hn : n = 0
  · simp [L,hn]
  exact le_trans (by norm_num) (log_scale (by exact_mod_cast Nat.pos_of_ne_zero hn))
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
-- MotionCosts
abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf
def left (z : Comparison) := (z.1.1,z.2.1)
def right (z : Comparison) := (z.1.2,z.2.2)
variable {P : Finset ℂ} {S : Finset Comparison} {G : Finset Motion} {C H : ℝ}
theorem left_mem {z : Comparison} (h : z ∈ all P) :
    left z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩
theorem right_mem {z : Comparison} (h : z ∈ all P) :
    right z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
    second (vec_ne_zero h₁)⟩
set_option maxHeartbeats 1600000 in
theorem motion_fibers (hs : S ⊆ all P) (hg : ∀ z ∈ S, ofPair z ∈ G)
    (E F : Motion → Finset Segment) (he : ∀ z ∈ S, left z ∈ E (ofPair z))
    (hf : ∀ z ∈ S, right z ∈ F (ofPair z)) :
    (S.card:ℝ) ≤ ∑ g ∈ G, pop (E g) g * pop (F g) g := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  unfold pop
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (left z,right z))
  · intro z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    have hz : z ∈ S := hz'
    exact mem_product.mpr ⟨mem_matchesOf.mpr ⟨he z hz,(mem_matchesOf.mp (left_mem (hs hz))).2⟩,
      mem_matchesOf.mpr ⟨hf z hz,(mem_matchesOf.mp (right_mem (hs hz))).2⟩⟩
  · intro z _ w _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h₁
    obtain ⟨hc,hd⟩ := Prod.mk.inj h₂
    exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
theorem count_motions (hs : S ⊆ all P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, mass P g ^ 2 := by
  have h := motion_fibers hs (G:=S.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => P ×ˢ P)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hs hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simpa only [pop_full,sq] using h
theorem image_scale (hs : S ⊆ all P) (g) (hg : g ∈ S.image ofPair) :
    ‖g.u‖ = 1 ∧ 2 ≤ mass P g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩
theorem SparseCount.energy_le (hC : SparseCount C) (hc : 0 ≤ C) (P : Finset ℂ) :
    (energy P:ℝ) ≤ 16*C*P.card^3*L P.card := by
  have ht := image_scale (Subset.refl (all P))
  exact (count_motions (Subset.refl (all P))).trans
    (hC.second hc (fun _ h => (ht _ h).1) (fun _ h => (ht _ h).2))
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
theorem log_le_L {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ L n := by
  exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
theorem L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {A B P : Finset ℂ} {G : Finset Motion} {C : ℝ}
-- CrossEnergy
def cross (A B : Finset ℂ) : Finset Comparison :=
  (A.offDiag ×ˢ B.offDiag).filter fun z => lengthOf z.1 = lengthOf z.2
theorem mem_cross {z : Comparison} :
    z ∈ cross A B ↔ z.1 ∈ A.offDiag ∧ z.2 ∈ B.offDiag ∧ lengthOf z.1 = lengthOf z.2 := by
  simp [cross,and_assoc]
theorem cross_cs (A B : Finset ℂ) :
    (cross A B).card ^ 2 ≤ energy A * energy B := by
  let S := distanceSet A ∪ distanceSet B
  have ha : ∀ p ∈ A.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have hb : ∀ p ∈ B.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  let f := fun z : Comparison => lengthOf z.1
  have hf : Set.MapsTo f ↑(cross A B) (↑S : Set ℝ) := fun _ h => ha _ (mem_cross.mp h).1
  have he (d : ℝ) : ((cross A B).filter (fun z => f z = d)) =
      (A.offDiag.filter (fun p => lengthOf p = d)) ×ˢ
        B.offDiag.filter (fun p => lengthOf p = d) := by
    ext z
    simp only [mem_filter,mem_cross,mem_product,f]
    grind
  unfold energy
  rw [comparisons_card ha,comparisons_card hb,card_eq_sum_card_fiberwise hf]
  simp_rw [he,card_product]
  exact sum_mul_sq_le_sq_mul_sq S _ _
theorem SparseCount.energy_sub (hC : SparseCount C) (hc : 0 ≤ C) (ha : A ⊆ P) :
    (energy A:ℝ) ≤ 16*C*A.card^3*L P.card := by
  apply (hC.energy_le hc A).trans
  by_cases h : 1 ≤ A.card
  · exact mul_le_mul_of_nonneg_left (L_mono h (card_le_card ha)) (by positivity)
  have h' : A.card = 0 := by omega
  simp [h']
theorem SparseCount.cross_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (ha : A ⊆ P) (hb : B ⊆ P) :
    ((cross A B).card:ℝ) ≤
      16*C*L P.card * ((A.card:ℝ)*B.card) * Real.sqrt ((A.card:ℝ)*B.card) := by
  have hl := log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply le_trans (b := (energy A:ℝ) * energy B)
  · exact_mod_cast cross_cs A B
  apply (mul_le_mul (hC.energy_sub hc ha) (hC.energy_sub hc hb) (by positivity) (by positivity)).trans_eq
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  ring
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
-- GridLabels
structure Axes (V ι : Type*) [NormedAddCommGroup V] where
  coord : ι → (V →+ ℝ)
  proj : ∀ i x, |coord i x| ≤ ‖x‖
  norm : ∀ x r, 0 ≤ r → (∀ i, |coord i x| ≤ r) → ‖x‖ ≤ 2*r
namespace Axes
variable (e : Axes V ι)
def plane : Axes ℂ Bool where
  coord i := if i then Complex.reCLM.toLinearMap.toAddMonoidHom
             else Complex.imCLM.toLinearMap.toAddMonoidHom
  proj i x := by cases i <;> first | exact Complex.abs_im_le_norm x | exact Complex.abs_re_le_norm x
  norm x r _ h := by
    have hr : |x.re| ≤ r := h true
    have hi : |x.im| ≤ r := h false
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
def cell (x : V) : ι → ℤ := fun i => ⌊e.coord i x⌋
omit [DecidableEq ι] [Fintype ι] in
theorem near {x y : V} (h : e.cell x = e.cell y) : ‖x-y‖ ≤ 2 := by
  apply (e.norm _ 1 zero_le_one ?_).trans_eq (mul_one _)
  intro i
  rw [map_sub,abs_le]
  have he : ⌊e.coord i x⌋ = ⌊e.coord i y⌋ := congrFun h i
  have h₁ := Int.lt_floor_add_one (e.coord i x)
  have h₂ := Int.floor_le (e.coord i x)
  rw [he] at h₁ h₂
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y)]
omit [DecidableEq ι] [Fintype ι] in
theorem gap (x y : V) (i : ι) : |((e.cell x i - e.cell y i:ℤ):ℝ)| ≤ ‖x-y‖ + 1 := by
  have ht := e.proj i (x-y)
  rw [map_sub,abs_le] at ht
  rw [Int.cast_sub,abs_le]
  unfold cell
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x)]
end Axes
def gridCount (ι : Type*) [Fintype ι] (m : ℕ) : ℝ := (2*(m:ℝ)+1)^(Fintype.card ι)
theorem gridCount_one (ι : Type*) [Fintype ι] (m : ℕ) : 1 ≤ gridCount ι m :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m])
theorem grid_card {A : Finset (ι → ℤ)} {m : ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |((x i - y i:ℤ):ℝ)| ≤ m) :
    (A.card:ℝ) ≤ gridCount ι m := by
  rcases eq_empty_or_nonempty A with he | ⟨y,hy⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact zero_le_one.trans (gridCount_one _ _)
  let I := fun i => Icc (y i - (m:ℤ)) (y i + m)
  have hs : A ⊆ Fintype.piFinset I := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have he : |x i-y i| ≤ (m:ℤ) := by exact_mod_cast h x hx y hy i
    have := abs_le.mp he
    apply mem_Icc.mpr
    omega
  have hc (i) : (I i).card = 2*m+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  apply (Nat.cast_le.mpr (card_le_card hs)).trans_eq
  rw [Fintype.card_piFinset]
  simp only [hc,prod_const,card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rfl
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
-- TwoCheap
def disk (P : Finset ℂ) (x : ℂ) (u : ℝ) := P.filter fun y => ‖y-x‖ ≤ u
def Spread (P : Finset ℂ) (H v s : ℝ) : Prop :=
  ∀ x : ℂ, ∀ u : ℝ, v ≤ u → ((disk P x u).card:ℝ) ≤ H*u^s
abbrev Label := Bool → ℤ
def label (u : ℝ) (x : ℂ) := Axes.plane.cell (u⁻¹ • x)
def labels (P : Finset ℂ) (u : ℝ) := P.image (label u)
def patch (P : Finset ℂ) (u : ℝ) (j : Label) :=
  P.filter fun x => ∃ y ∈ P, label u y = j ∧ ‖x-y‖ ≤ u
theorem label_diam (hu : 0 < u) (he : label u x = label u y) : ‖x-y‖ ≤ 2*u := by
  have h := Axes.plane.near he
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu] at h
  linarith
theorem patch_le (hu : 0 < u) (P : Finset ℂ) (y : ℂ) :
    patch P u (label u y) ⊆ disk P y (3*u) := by
  intro x hx
  obtain ⟨hx,z,hz,he,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by linarith [norm_sub_le_norm_sub_add_norm_sub x z y, label_diam hu he]⟩
theorem patch_load (P : Finset ℂ) (hu : 0 < u) (x : ℂ) :
    ((labels P u).filter (fun j => x ∈ patch P u j)).card ≤ 49 := by
  suffices h : (((labels P u).filter (fun j => x ∈ patch P u j)).card:ℝ) ≤ gridCount Bool 3 by
    norm_num [gridCount] at h
    exact_mod_cast h
  apply grid_card
  intro j hj k hk i
  obtain ⟨y,_,rfl,hy⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
  obtain ⟨z,_,rfl,hz⟩ := (mem_filter.mp (mem_filter.mp hk).2).2
  apply (Axes.plane.gap ..).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu]
  have hm : u⁻¹ * ‖y-z‖ ≤ 2 := by
    rw [inv_mul_le_iff₀ hu]
    linarith [norm_sub_le_norm_sub_add_norm_sub y x z,norm_sub_rev x y]
  norm_num; linarith
theorem patch_total (P : Finset ℂ) (hu : 0 < u) :
    (∑ j ∈ labels P u, ((patch P u j).card:ℝ)) ≤ 49*P.card := by
  have e : (∑ j ∈ labels P u, (patch P u j).card) =
      ∑ x ∈ P, ((labels P u).filter (fun j => x ∈ patch P u j)).card := by
    unfold patch
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x hx => sum_congr rfl fun j _ => by simp [hx]
  have h := sum_le_sum (s := P) (fun x _ => patch_load P hu x)
  rw [← e,sum_const,smul_eq_mul,mul_comm] at h
  exact_mod_cast h
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
def short (P : Finset ℂ) (u : ℝ) := (Spin.All P).filter (fun r => lengthOf r.1 ≤ u)
set_option maxHeartbeats 1600000 in
theorem short_cover (P : Finset ℂ) (hu : 0 < u) :
    ((short P u).card:ℝ) ≤
    ∑ i ∈ labels P u, ∑ j ∈ labels P u, ((Motion.cross (patch P u i) (patch P u j)).card:ℝ) := by
  let Q (i j : Label) := Motion.cross (patch P u i) (patch P u j)
  have h {p : Segment} (hp : p ∈ P.offDiag) (hl : lengthOf p ≤ u) :
      ∃ i ∈ labels P u, p ∈ (patch P u i).offDiag := by
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    refine ⟨label u p.1,mem_image_of_mem _ hx,mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hx,p.1,hx,rfl,by simpa using hu.le⟩,
        mem_filter.mpr ⟨hy,p.1,hx,rfl,?_⟩,hn⟩⟩
    rwa [norm_sub_rev,← dist_eq_norm]
  have ht : short P u ⊆ (labels P u).biUnion fun i => (labels P u).biUnion (Q i) := by
    intro r hr
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    obtain ⟨hx,hy,e⟩ := mem_comparisons.mp hr
    obtain ⟨i,hi,ha⟩ := h hx hl
    obtain ⟨j,hj,hb⟩ := h hy (e ▸ hl)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_cross.mpr ⟨ha,hb,e⟩⟩⟩
  have hc : (short P u).card ≤ ∑ i ∈ labels P u, ∑ j ∈ labels P u, (Q i j).card :=
    (card_le_card ht).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  exact_mod_cast hc
set_option maxHeartbeats 1600000 in
theorem Spread.short_count (h : Spread P H v s) (hs : s ≤ 2) (hH : 0 ≤ H)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hu : 0 < u) (hv : v ≤ u) :
    ((short P u).card:ℝ) ≤ 400000*C*L P.card*(P.card:ℝ)^2*H*u^s := by
  let N (i : Label) : ℝ := (patch P u i).card
  have hN (i) (hi : i ∈ labels P u) : N i ≤ 9*H*u^s := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    apply (Nat.cast_le.mpr (card_le_card (patch_le hu P x))).trans
    apply (h x (3*u) (by linarith)).trans
    rw [mul_rpow (by norm_num) hu.le,← mul_assoc,mul_comm 9]
    have h3 : (3:ℝ)^s ≤ 9 := (rpow_le_rpow_of_exponent_le (by norm_num) hs).trans (by norm_num)
    gcongr
  have hn (i : Label) : 0 ≤ N i := Nat.cast_nonneg _
  have hl := log_scale_nonneg P.card
  apply (short_cover P hu).trans
  calc
    _ ≤ ∑ i ∈ labels P u, ∑ j ∈ labels P u, 16*C*L P.card * (N i*N j) * (9*H*u^s) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
        (hc.cross_bound (A := patch P u i) (B := patch P u j) (P := P) hc' (filter_subset ..) (filter_subset ..)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [sq]
      exact mul_le_mul (hN i hi) (hN j hj) (hn j) (by positivity)
    _ = 16*C*L P.card * (∑ i ∈ labels P u, N i)^2 * (9*H*u^s) := by
      rw [sq,sum_mul]
      simp only [mul_sum,sum_mul]
    _ ≤ 16*C*L P.card * ((49:ℝ)*P.card)^2 * (9*H*u^s) := by
      have ht : 0 ≤ ∑ i ∈ labels P u, N i := sum_nonneg fun _ _ => hn _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (patch_total P hu) 2) (by positivity))
        (by positivity)
    _ = ( 345744:ℝ)*C*L P.card*(P.card:ℝ)^2*H*u^s := by ring
    _ ≤ _ := by gcongr; norm_num
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
theorem log2_le (hn : 1 ≤ n) : (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
  have hk : (2:ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have he := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at he
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
theorem many_scales (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) :
    ∃ k : ℕ, (k:ℝ)+1 ≤ 8*L n ∧ 2 ≤ v*2^k := by
  refine ⟨Nat.log 2 n + 2,?_,?_⟩
  · push_cast
    linarith [log2_le hn,log_le_L hn,log_scale (n:=n) (by exact_mod_cast hn)]
  · have hh : (n:ℝ) < 2 ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [show Nat.log 2 n + 2 = Nat.log 2 n + 1 + 1 from rfl,pow_succ]
    nlinarith [mul_lt_mul_of_pos_left hh hv]
variable {α : Type*} {A : Finset α} {f wgt : α → ℝ}
theorem ring_sum {M : ℝ} (hv : 0 < v) (_hM : 0 ≤ M)
    (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i => f i ≤ v), wgt i ≤ M)
    (h : ∀ r : ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i => r < f i ∧ f i ≤ r*2), wgt i ≤ M) (k : ℕ) :
    ∑ i ∈ A.filter (fun i => f i ≤ v*2^k), wgt i ≤ (k+1:ℝ)*M := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← sum_filter_add_sum_filter_not _ (fun i => f i ≤ v*2^k)]
    have hle : v ≤ v*2^k := le_mul_of_one_le_right hv.le (one_le_pow₀ (by norm_num))
    push_cast
    rw [add_mul,one_mul]
    apply add_le_add
    · exact (sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨hi,hf⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hf⟩)
        (fun i hi _ => hw i (mem_filter.mp hi).1)).trans ih
    · rw [filter_filter]
      simpa only [not_le,and_comm] using h _ hle
theorem whole_sum {M : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) (hM : 0 ≤ M)
    (hb : ∀ i ∈ A, f i ≤ 2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i => f i ≤ v), wgt i ≤ M)
    (h : ∀ r : ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i => r < f i ∧ f i ≤ r*2), wgt i ≤ M) :
    ∑ i ∈ A, wgt i ≤ 8*L n*M := by
  obtain ⟨k,hk,hv'⟩ := many_scales hn hv ht
  have hs := ring_sum hv hM hw h₀ h k
  rw [filter_eq_self.mpr (fun i hi => (hb i hi).trans hv')] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hk hM)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
variable {α : Type*} {A : Finset α} {f wgt : α → ℝ}
set_option maxHeartbeats 1600000 in
theorem decay_sum {M D : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hb : ∀ i ∈ A, f i ≤ 2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (hd : ∀ i ∈ A, wgt i * (max v (f i))^s ≤ D)
    (h : ∀ r : ℝ, v ≤ r → ((A.filter fun i => f i ≤ r).card:ℝ) ≤ M*r^s) :
    ∑ i ∈ A, wgt i ≤ 32*L n*M*D := by
  have ht' {T : Finset α} (hT : T ⊆ A) (r : ℝ) (hr : v ≤ r)
      (he : ∀ i ∈ T, r ≤ max v (f i) ∧ f i ≤ r*2) :
      ∑ i ∈ T, wgt i ≤ 4*M*D := by
    have hr' := hv.trans_le hr
    have hc : (T.card:ℝ) ≤ M*(r*2)^s :=
      (Nat.cast_le.mpr (card_le_card (fun i hi => mem_filter.mpr
        ⟨hT hi,(he i hi).2⟩))).trans (h _ (by linarith))
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hr' s)
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ T, D := sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (rpow_le_rpow hr'.le (he i hi).1 hs) (hw i (hT hi))).trans
          (hd i (hT hi))
      _ ≤ M*(r*2)^s*D := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hD
      _ ≤ M*(r^s*4)*D := by
        rw [mul_rpow hr'.le (by norm_num : (0:ℝ) ≤ 2)]
        have hh : (2:ℝ)^s ≤ 4 :=
          (rpow_le_rpow_of_exponent_le (by norm_num) hs').trans (by norm_num)
        gcongr
      _ = _ := by ring
  rw [show 32*L n*M*D = 8*L n*(4*M*D) by ring]
  apply whole_sum hn hv ht (by positivity) hb hw
  · exact ht' (filter_subset ..) v le_rfl fun i hi =>
      ⟨le_max_left ..,by linarith [(mem_filter.mp hi).2]⟩
  intro r hr
  exact ht' (filter_subset ..) r hr fun i hi =>
    ⟨le_max_of_le_right (mem_filter.mp hi).2.1.le,(mem_filter.mp hi).2.2⟩
theorem toll_decay {t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Shade.toll a t * t^(1.05:ℝ) ≤ a^(0.05:ℝ) := by
  rcases le_total t a with h | h
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    apply le_trans _ (rpow_le_rpow ht.le h (by norm_num : (0:ℝ) ≤ 0.05))
    rw [show (1.05:ℝ) = 1+0.05 by norm_num,rpow_add ht,rpow_one]
    apply le_of_eq; field_simp
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have he : (1:ℝ) = 0.05+0.95 := by norm_num
    have ht' : (2:ℝ) = 0.95+1.05 := by norm_num
    calc
      _ = a^(0.05:ℝ)*a^(0.95:ℝ)*t^(1.05:ℝ) := by rw [← rpow_add ha,← he,rpow_one]
      _ ≤ a^(0.05:ℝ)*t^(0.95:ℝ)*t^(1.05:ℝ) := by gcongr
      _ = _ := by rw [mul_assoc,← rpow_add ht,← ht',rpow_two]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
theorem large_log (h : P.card ≤ n) : L P.card ≤ L n := by
  by_cases he : P.card = 0
  · simpa [he,L] using log_scale_nonneg n
  exact L_mono (by omega) h
set_option maxHeartbeats 1600000 in
theorem Spread.toll_rate (hn : 1 ≤ n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hv : 0 < v) (ht : 1 ≤ v*n) (h : Spread P (n*F) v 1.05)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hF : 0 < F) (ha : 0 < a) :
    tollSum (All P) v a ≤ 12800000*C*(L n)^2*n^3*F*a^(0.05:ℝ) := by
  have hl := log_scale_nonneg P.card
  have hl' := log_scale_nonneg n
  let M := 400000*C*L P.card*(P.card:ℝ)^2*(n*F)
  apply le_trans (b := 32*L n*M*a^(0.05:ℝ))
  · unfold tollSum
    refine decay_sum (f := fun r : Comparison => lengthOf r.1) (s:=1.05) (M:=M) hn hv ht
      (by unfold M; positivity) (by positivity) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_comparisons.mp hi).1
      rw [lengthOf,dist_eq_norm]
      linarith [norm_sub_le i.1.1 i.1.2,hp _ hx,hp _ hy]
    · intro i hi
      unfold Shade.toll
      have hm := hv.trans_le (le_max_left v (lengthOf i.1))
      exact le_min (by positivity) (by positivity)
    · exact fun _ _ => toll_decay ha (hv.trans_le (le_max_left ..))
    · exact fun r hr => h.short_count (by norm_num) (by positivity) hc hc' (hv.trans_le hr) hr
  calc
    _ ≤ 32*L n*(400000*C*L n*(n:ℝ)^2*(n*F))*a^(0.05:ℝ) := by
      unfold M
      have hL := large_log hP
      gcongr
    _ = _ := by ring
theorem power_flip {F : ℝ} (hF : 0 < F) : ((F^100)⁻¹)^(0.05:ℝ) = (F^5)⁻¹ := by
  rw [Real.inv_rpow (pow_nonneg hF.le 100), ← Real.rpow_natCast_mul hF.le]
  norm_num
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
variable {K : ℝ}
theorem floor_twice (ht : 2 ≤ u) : u ≤ 2*⌊u⌋₊ := by
  linarith [Nat.lt_floor_add_one u]
structure LowScale (K F : ℝ) (n : ℕ) : Prop where
  big : 100 ≤ F
  wide : F^400 ≤ K
  small : K^2 ≤ n
  logs : L n ≤ F
namespace LowScale
variable (h : LowScale K F n)
include h
theorem fpos : 0 < F := by linarith [h.big]
theorem fp {i : ℕ} (hi : 1 ≤ i) : 100 ≤ F^i :=
  h.big.trans (le_self_pow₀ (by linarith [h.big]) (by omega))
theorem kbig : 100 ≤ K := (h.fp (by decide)).trans h.wide
theorem kpos : 0 < K := by linarith [h.kbig]
theorem kn : K ≤ n := by nlinarith [h.small,h.kbig]
theorem npos : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith [h.kn,h.kbig])
theorem kv : 1 ≤ K⁻¹*n := (le_inv_mul_iff₀ h.kpos).mpr (by simpa using h.kn)
theorem ulog : (Nat.log 2 ⌊F^400⌋₊:ℝ)+1 ≤ 802*log F := by
  have ht : 1 ≤ ⌊F^400⌋₊ := Nat.le_floor (by simp; linarith [h.fp (i:=400) (by decide)])
  have hf := h.fpos
  have hh := Real.log_le_log (show 0 < (⌊F^400⌋₊:ℝ) by positivity)
    (Nat.floor_le (pow_nonneg hf.le 400))
  rw [Real.log_pow] at hh
  have hhh := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [h.big] : 2 ≤ F)
  push_cast at hh
  linarith [log2_le ht,log_two_gt_d9]
theorem lU : F^200 ≤ ⌊F^400⌋₊ ∧ 4*F^200 ≤ (F^100)⁻¹*⌊F^400⌋₊ := by
  have hf := h.fpos
  have hp := h.fp (i:=400) (by decide)
  have hu := floor_twice (show 2 ≤ F^400 by linarith)
  constructor
  · have ht : 2*F^200 ≤ F^400 := by
      rw [show (400:ℕ) = 200+200 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=200) (by decide)]) (by positivity)
    linarith
  rw [le_inv_mul_iff₀ (by positivity)]
  have ht : 8*F^300 ≤ F^400 := by
    rw [show (400:ℕ) = 100+300 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=100) (by decide)]) (by positivity)
  rw [show F^100*(4*F^200) = 4*F^300 by ring]
  linarith
theorem du : 2 ≤ K/F^50 := by
  have hf := h.fpos
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ h.wide
  rw [show (400:ℕ) = 350+50 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=350) (by decide)]) (by positivity)
theorem bd : ⌊K*F^50⌋₊ * ⌊K/F^50⌋₊ ≤ n := by
  have hk := h.kpos
  have hf := h.fpos
  suffices hh : (⌊K*F^50⌋₊:ℝ)*⌊K/F^50⌋₊ ≤ n by exact_mod_cast hh
  apply le_trans _ h.small
  apply (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ K*F^50))
    (Nat.floor_le (by positivity : 0 ≤ K/F^50)) (by positivity) (by positivity)).trans_eq
  field_simp
theorem ub : ⌊F^400⌋₊ ≤ ⌊K*F^50⌋₊ := by
  apply Nat.floor_mono
  exact h.wide.trans (le_mul_of_one_le_right h.kpos.le (by linarith [h.fp (i:=50) (by decide)]))
theorem bv : (⌊K*F^50⌋₊:ℝ)*K⁻¹ ≤ F^200 := by
  have hf := h.fpos
  have hk := h.kpos
  rw [← div_eq_mul_inv,div_le_iff₀ hk,mul_comm _ K]
  exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [h.big]) (by decide : 50 ≤ 200)) hk.le)
theorem bd' : (⌊K*F^50⌋₊:ℝ)*(24/⌊K/F^50⌋₊) ≤ F^200 := by
  have hf := h.fpos
  have hk := h.kpos
  have ht := floor_twice h.du
  have hd : 0 < (⌊K/F^50⌋₊:ℝ) := by linarith [h.du]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  calc
    _ ≤ K*F^50*24 := by gcongr; exact Nat.floor_le (by positivity)
    _ ≤ F^100 * (K*F^50) /2 := by
      linarith [show 0 ≤ K*F^50 by positivity,mul_le_mul_of_nonneg_right (h.fp (i:=100) (by decide))
        (show 0 ≤ K*F^50 by positivity)]
    _ = F^200 * (K/F^50) /2 := by field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg hf.le 200)]
end LowScale
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
variable {K : ℝ}
set_option maxHeartbeats 1600000 in
theorem LowScale.bill (h : LowScale K F n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*F) K⁻¹ 1.05) (hc : SparseCount C) (hc' : 0 ≤ C) :
    2*((All P).card:ℝ)/F^200 + tollSum (All P) K⁻¹ (F^100)⁻¹ ≤ 13000000*C*n^3 := by
  have hf := h.fpos
  have hk := h.kpos
  have hl := log_scale_nonneg n
  have hl' := log_scale_nonneg P.card
  have hn := h.npos
  have ht : (L n)^2 ≤ F^4 := (pow_le_pow_left₀ hl h.logs 2).trans
    (pow_le_pow_right₀ (by linarith [h.big]) (by decide))
  have hu : L P.card ≤ F^200 := (large_log hP).trans (h.logs.trans
    (le_self_pow₀ (by linarith [h.big]) (by decide)))
  have he : ((All P).card:ℝ) ≤ 16*C*n^3*F^200 :=
    (hc.energy_le hc' P).trans (by gcongr)
  have hr := hs.toll_rate hn hP hp (inv_pos.mpr hk) h.kv hc hc' hf
      (by positivity : 0 < (F^100)⁻¹)
  rw [power_flip hf] at hr
  calc
    _ ≤ 2*(16*C*n^3*F^200)/F^200 + (12800000*C*F^4*n^3*F*(F^5)⁻¹) := by
      apply add_le_add
      · gcongr
      · exact hr.trans (by gcongr)
    _ = 12800032*C*n^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num
def LowCost (M : ℝ) : Prop :=
  ∀ {P : Finset ℂ} {A : Finset Comparison} {B n : ℕ} {K F : ℝ},
    LowScale K F n → P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) → Spread P (n*F) K⁻¹ 1.05 →
    A ⊆ All P → (∀ r ∈ A, LineCap P B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i P (move i r):ℝ) ≤ K*F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3
set_option maxHeartbeats 1600000 in
theorem low_cost (sparse_count : ∃ C:ℝ,1≤C ∧ SparseCount C) : ∃ M, 1 ≤ M ∧ LowCost M := by
  obtain ⟨D,hD⟩ := cuts sparse_count
  obtain ⟨C,hC,hc⟩ := sparse_count
  have hc' : 0 ≤ C := by linarith
  refine ⟨(D:ℝ)*802 + 60000000*13000000*C,by linarith [Nat.cast_nonneg (α:=ℝ) D],?_⟩
  intro P A B n K F h hP hp hs ha hh hf
  have hk := h.kpos
  have hp' := h.fpos
  have hd : 0 < ⌊K/F^50⌋₊ := Nat.le_floor (by push_cast; linarith [h.du])
  have hj : 0 ≤ log F := Real.log_nonneg (by linarith [h.big])
  apply (hD.double (i:=false) ha hP hp (inv_pos.mpr hk) (pow_pos hp' 200)
    (by positivity : 0 < (F^100)⁻¹) h.lU.1 h.lU.2 h.bv h.bd' hd h.bd h.ub hh
    (fun z hz => ⟨Nat.le_floor (hf z hz false),Nat.le_floor (hf z hz true)⟩)).trans
  have hj' := h.ulog
  have hb := h.bill hP hp hs hc hc'
  calc
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 + 60000000*(13000000*C*n^3) := by
      gcongr
      linarith
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 +
        60000000*(13000000*C*n^3)*((B:ℝ)+1)*(1+log F) := by
      apply add_le_add le_rfl
      apply le_trans (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ (B:ℝ)+1 by simp))
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring
end Erdos89.Spatial
end
end

open Erdos89
open scoped Classical
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hs
  obtain ⟨M,hM,h⟩ := Spatial.low_cost (Motion.sparse_of_pairs hs)
  refine ⟨M,hM,?_⟩
  intro P A B n k b hb hk hn hl
  exact h (P:=P) (A:=A) (B:=B) (n:=n) (K:=k) (F:=b) ⟨hb,hk,hn,hl⟩
