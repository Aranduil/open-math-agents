import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1_H3_R1
import Mathlib

/-! Erdos99 second-order reduction proof. -/

-- Credit: @Qwert-ly
-- Credit: @sanchan
/- Credit: Naveen Stewart, Erdos-99-Partial, d2bab08b0fbd5537310ec2e859107bbc042dd64d,
Erdos99Proof/Core01.lean and Core02.lean. Apache 2.0.
Via Factory Droid, factory-ahmet-demirbas/erdos99-reduction, 6ac62e9246e8433fd5cec887b956282201c992be,
SkeletonChain/SkeletonSecondOrderA and B, mirrored by Hunter Clinton, HAClinton/erdos99-lean.
Changes here include extraction, splitting the indicator calculation, strengthening
the gradient conclusion to include flat stars, and adding the direct motion proof.
The license follows with typographic quotation marks.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ’License’ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ’Licensor’ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ’Legal Entity’ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ’control’ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ’You’ (or ’Your’) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ’Source’ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ’Object’ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ’Work’ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ’Derivative Works’ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ’Contribution’ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ’submitted’
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ’Not a Contribution.’

      ’Contributor’ shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a ’NOTICE’ text file as part of its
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
      Contributor provides its Contributions) on an ’AS IS’ BASIS,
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
      boilerplate notice, with the fields enclosed by brackets ’[]’
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ’printed page’ as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the ’License’);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ’AS IS’ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

namespace E99.SecondOrder

/- From Erdos99Proof/Core01.lean -/
section Basic

open scoped BigOperators Real
open Filter

noncomputable section

open Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsSeparated (X : Finset Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y

def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)

lemma dist_le_diam {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X) :
    dist x y ≤ diam X :=
  Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy

end

end Basic
section Rows

open scoped BigOperators Real

noncomputable section

open Classical Module

def extV (X : Finset Plane) : (X → Plane) →ₗ[ℝ] (Plane → Plane) where
  toFun u p := if h : p ∈ X then u ⟨p, h⟩ else 0
  map_add' u u' := by ext p i; by_cases h : p ∈ X <;> simp [h]
  map_smul' c u := by ext p i; by_cases h : p ∈ X <;> simp [h]

lemma extV_mem (X : Finset Plane) (u : X → Plane) {p : Plane} (hp : p ∈ X) :
    extV X u p = u ⟨p, hp⟩ := by simp [extV, hp]

end

end Rows
section ConeFarkas

open scoped BigOperators

noncomputable section

open Classical

namespace Locking

section Cone

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*}

def coneOf (g : κ → F) (s : Finset κ) : Set F :=
  {x | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ x = ∑ k ∈ s, c k • g k}

theorem caratheodory_cone (g : κ → F) (s : Finset κ) (x : F) (hx : x ∈ coneOf g s) :
    ∃ t ⊆ s, LinearIndepOn ℝ g (t : Set κ) ∧ x ∈ coneOf g t := by
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hind : LinearIndepOn ℝ g (s : Set κ)
  · exact ⟨s, subset_rfl, hind, hx⟩
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨μ, hμ, i, his, hi⟩ := not_linearIndepOn_finset_iff.1 hind
  obtain ⟨μ, hμ, hpos⟩ : ∃ μ : κ → ℝ, ∑ k ∈ s, μ k • g k = 0 ∧ ∃ i ∈ s, 0 < μ i := by
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨-μ, by simp [neg_smul, Finset.sum_neg_distrib, hμ], i, his, by simp; linarith⟩
    · exact ⟨μ, hμ, i, his, h⟩
  set S := s.filter (fun k => 0 < μ k)
  have hS : S.Nonempty := by
    obtain ⟨i, his, hi⟩ := hpos; exact ⟨i, Finset.mem_filter.2 ⟨his, hi⟩⟩
  obtain ⟨i0, hi0, hmin⟩ := S.exists_min_image (fun k => c k / μ k) hS
  rw [Finset.mem_filter] at hi0
  set τ := c i0 / μ i0
  have hτ : 0 ≤ τ := div_nonneg (hc i0) hi0.2.le
  set c' : κ → ℝ := fun k => c k - τ * μ k
  have hc' : ∀ k ∈ s, 0 ≤ c' k := by
    intro k hk
    by_cases hk0 : 0 < μ k
    · have := hmin k (Finset.mem_filter.2 ⟨hk, hk0⟩)
      have : τ * μ k ≤ c k := by
        rw [div_le_div_iff₀ hi0.2 hk0] at this
        simp only [τ]; rw [div_mul_eq_mul_div, div_le_iff₀ hi0.2]; linarith
      simp only [c']; linarith
    · push Not at hk0
      simp only [c']; nlinarith [hc k]
  have hc'0 : c' i0 = 0 := by simp only [c', τ]; rw [div_mul_cancel₀ _ hi0.2.ne', sub_self]
  have hsum : ∑ k ∈ s, c k • g k = ∑ k ∈ s.erase i0, (max 0 (c' k)) • g k := by
    have h1 : ∑ k ∈ s, c k • g k = ∑ k ∈ s, c' k • g k := by
      simp only [c', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hμ,
        smul_zero, sub_zero]
    rw [h1, ← Finset.add_sum_erase s _ hi0.1, hc'0, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [max_eq_right (hc' k (Finset.mem_of_mem_erase hk))]
  obtain ⟨t, hts, ht, hxt⟩ := ih (s.erase i0) (Finset.erase_ssubset hi0.1)
    ⟨fun k => max 0 (c' k), fun k => le_max_left _ _, hsum⟩
  exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, hxt⟩

lemma isClosed_coneOf_of_indep (g : κ → F) {t : Finset κ} (ht : LinearIndepOn ℝ g (t : Set κ)) :
    IsClosed (coneOf g t) := by
  let L : (t → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ (fun k : t => g k)
  have hL : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.1 ht
  have hemb := LinearMap.isClosedEmbedding_of_injective (f := L) (LinearMap.ker_eq_bot.2 hL)
  have hset : coneOf g t = L '' Set.Ici 0 := by
    ext x; constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun k => c k, fun k => hc k, ?_⟩
      simp [L, Fintype.linearCombination_apply, Finset.sum_attach t (fun k => c k • g k)]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun k => if h : k ∈ t then c ⟨k, h⟩ else 0, fun k => ?_, ?_⟩
      · by_cases hk : k ∈ t
        · simp only [hk, dif_pos]; exact hc ⟨k, hk⟩
        · simp [hk]
      simp only [L, Fintype.linearCombination_apply]
      rw [← Finset.sum_coe_sort t]
      exact Finset.sum_congr rfl fun k _ => by simp
  rw [hset]
  exact hemb.isClosedMap _ isClosed_Ici

lemma coneOf_mono (g : κ → F) {s t : Finset κ} (h : t ⊆ s) : coneOf g t ⊆ coneOf g s := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun k => if k ∈ t then c k else 0, fun k => by by_cases hk : k ∈ t <;> simp [hk, hc], ?_⟩
  rw [← Finset.sum_subset h (fun k _ hk => by simp [hk])]
  exact Finset.sum_congr rfl fun k hk => by simp [hk]

theorem isClosed_coneOf (g : κ → F) (s : Finset κ) : IsClosed (coneOf g s) := by
  have : coneOf g s = ⋃ (t : Finset κ) (_ : t ∈ s.powerset.filter
      (fun t : Finset κ => LinearIndepOn ℝ g (t : Set κ))), coneOf g t := by
    ext x; constructor
    · intro hx
      obtain ⟨t, hts, ht, hxt⟩ := caratheodory_cone g s x hx
      exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hts, ht⟩) hxt
    · intro hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
      exact coneOf_mono g (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1) hxt
  rw [this]
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t ht =>
    isClosed_coneOf_of_indep g (Finset.mem_filter.1 ht).2

lemma convex_coneOf (g : κ → F) (s : Finset κ) : Convex ℝ (coneOf g s) := by
  rintro x ⟨c, hc, rfl⟩ y ⟨d, hd, rfl⟩ α β hα hβ _
  refine ⟨fun k => α * c k + β * d k, fun k => by have := hc k; have := hd k; positivity, ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

lemma smul_mem_coneOf (g : κ → F) (s : Finset κ) {x : F} (hx : x ∈ coneOf g s) {r : ℝ}
    (hr : 0 ≤ r) : r • x ∈ coneOf g s := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun k => r * c k, fun k => mul_nonneg hr (hc k), ?_⟩
  simp only [Finset.smul_sum, mul_smul]

lemma zero_mem_coneOf (g : κ → F) (s : Finset κ) : (0 : F) ∈ coneOf g s :=
  ⟨0, fun _ => le_rfl, by simp⟩

lemma mem_coneOf_of_mem (g : κ → F) {s : Finset κ} {k : κ} (hk : k ∈ s) : g k ∈ coneOf g s := by
  refine ⟨Pi.single k 1, fun j => ?_, ?_⟩
  · by_cases h : j = k
    · subst h; simp
    · simp [h]
  · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd hk h)]
    simp

lemma exists_dual_of_not_mem_coneOf (g : κ → F) (s : Finset κ) {y : F} (hy : y ∉ coneOf g s) :
    ∃ f : F →L[ℝ] ℝ, (∀ x ∈ coneOf g s, 0 ≤ f x) ∧ f y < 0 := by
  obtain ⟨f, u, hfu, hfb⟩ := geometric_hahn_banach_point_closed (convex_coneOf g s)
    (isClosed_coneOf g s) hy
  have hu : u < 0 := by simpa using hfb 0 (zero_mem_coneOf g s)
  refine ⟨f, fun x hx => ?_, hfu.trans hu⟩
  by_contra hneg; push Not at hneg
  have := hfb ((u / f x) • x) (smul_mem_coneOf g s hx (div_nonneg_of_nonpos hu.le hneg.le))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
  exact lt_irrefl _ this

end Cone

variable {ι : Type*} [Fintype ι]

theorem farkas_finite {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a : ι → V →ₗ[ℝ] ℝ) (y : ι → ℝ)
    (h : ∀ η : ι → ℝ, (∀ i, 0 ≤ η i) → ∑ i, η i • a i = 0 → 0 ≤ ∑ i, η i * y i) :
    ∃ w, ∀ i, 0 ≤ a i w + y i := by
  set n := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let A : V →ₗ[ℝ] (ι → ℝ) := LinearMap.pi a
  let g : ι ⊕ (Fin n ⊕ Fin n) → (ι → ℝ) := fun k => match k with
    | Sum.inl i => Pi.single i 1
    | Sum.inr (Sum.inl k) => A (b k)
    | Sum.inr (Sum.inr k) => -A (b k)
  by_cases hy : y ∈ coneOf g Finset.univ
  · obtain ⟨c, hc, hyc⟩ := hy
    refine ⟨-∑ k, (c (Sum.inr (Sum.inl k)) - c (Sum.inr (Sum.inr k))) • b k, fun i => ?_⟩
    have hyi := congrFun hyc i
    simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g,
      Pi.neg_apply, A, LinearMap.pi_apply] at hyi
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)] at hyi
    simp only [map_neg, map_sum, map_smul, smul_eq_mul, Pi.single_eq_same, mul_one] at hyi ⊢
    have := hc (Sum.inl i)
    have e : ∑ x, (c (Sum.inr (Sum.inl x)) - c (Sum.inr (Sum.inr x))) * (a i) (b x) =
        ∑ x, c (Sum.inr (Sum.inl x)) * (a i) (b x) +
          ∑ x, c (Sum.inr (Sum.inr x)) * -(a i) (b x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  · exfalso
    obtain ⟨f, hf, hfy⟩ := exists_dual_of_not_mem_coneOf g Finset.univ hy
    set η : ι → ℝ := fun i => f (Pi.single i 1)
    have hη : ∀ i, 0 ≤ η i := fun i => hf _ (mem_coneOf_of_mem g (Finset.mem_univ (Sum.inl i)))
    have hfA : ∀ k, f (A (b k)) = 0 := by
      intro k
      have h1 := hf _ (mem_coneOf_of_mem g (Finset.mem_univ (Sum.inr (Sum.inl k))))
      have h2 := hf _ (mem_coneOf_of_mem g (Finset.mem_univ (Sum.inr (Sum.inr k))))
      simp only [g, map_neg] at h1 h2
      linarith
    have hfeval : ∀ z : ι → ℝ, f z = ∑ i, η i * z i := by
      intro z
      conv_lhs => rw [pi_eq_sum_univ z]
      simp only [map_sum, map_smul, smul_eq_mul, η]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
    have hsum : ∑ i, η i • a i = 0 := by
      ext w
      have : f (A w) = 0 := by
        rw [← b.sum_repr w, map_sum, map_sum]
        simp [map_smul, hfA]
      rw [hfeval] at this
      simpa [A, LinearMap.pi_apply] using this
    have := h η hη hsum
    rw [hfeval] at hfy
    linarith

end Locking
end
end ConeFarkas
section NegativePlane

open scoped BigOperators

noncomputable section

open Classical

variable {ι : Type*}

def quadForm (S : Finset ι) (W : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, W i j * f i * f j

def bilinForm (S : Finset ι) (W : ι → ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, W i j * f i * g j

def NoNegativePlane (S : Finset ι) (W : ι → ι → ℝ) : Prop :=
  ∀ f g : ι → ℝ, ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → quadForm S W (fun i => a * f i + b * g i) < 0

lemma quadForm_comb (S : Finset ι) (W : ι → ι → ℝ) (f g : ι → ℝ) (a b : ℝ) :
    quadForm S W (fun i => a * f i + b * g i) =
      a ^ 2 * bilinForm S W f f + a * b * (bilinForm S W f g + bilinForm S W g f) +
        b ^ 2 * bilinForm S W g g := by
  unfold quadForm bilinForm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma binary_neg_of_disc {A B C : ℝ} (hA : A < 0) (hD : 0 < 4 * A * C - B ^ 2) (a b : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) : A * a ^ 2 + B * a * b + C * b ^ 2 < 0 := by
  have key : 4 * A * (A * a ^ 2 + B * a * b + C * b ^ 2) =
      (2 * A * a + B * b) ^ 2 + (4 * A * C - B ^ 2) * b ^ 2 := by ring
  have hpos : 0 < (2 * A * a + B * b) ^ 2 + (4 * A * C - B ^ 2) * b ^ 2 := by
    rcases hab with ha | hb
    · by_cases hb : b = 0
      · subst hb
        have : 0 < (2 * A * a) ^ 2 := by
          have : 2 * A * a ≠ 0 := by
            have : A ≠ 0 := hA.ne
            positivity
          positivity
        simpa using this
      · have : 0 < b ^ 2 := by positivity
        have := mul_pos hD this
        nlinarith [sq_nonneg (2 * A * a + B * b)]
    · have : 0 < b ^ 2 := by positivity
      have := mul_pos hD this
      nlinarith [sq_nonneg (2 * A * a + B * b)]
  by_contra h
  push Not at h
  nlinarith

lemma gram_of_negPlane {S : Finset ι} {W : ι → ι → ℝ} {f g : ι → ℝ}
    (h : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → quadForm S W (fun i => a * f i + b * g i) < 0) :
    bilinForm S W f f < 0 ∧
      0 < 4 * bilinForm S W f f * bilinForm S W g g -
        (bilinForm S W f g + bilinForm S W g f) ^ 2 := by
  set A := bilinForm S W f f
  set B := bilinForm S W f g + bilinForm S W g f
  set C := bilinForm S W g g
  have hq : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → A * a ^ 2 + B * a * b + C * b ^ 2 < 0 := by
    intro a b hab
    have := h a b hab
    rw [quadForm_comb] at this
    linarith
  have hA : A < 0 := by simpa using hq 1 0 (Or.inl one_ne_zero)
  refine ⟨hA, ?_⟩
  have h2 := hq B (-2 * A) (Or.inr (by intro h0; apply hA.ne; linarith))
  have : A * B ^ 2 + B * B * (-2 * A) + C * (-2 * A) ^ 2 = A * (4 * A * C - B ^ 2) := by ring
  rw [this] at h2
  by_contra hle
  push Not at hle
  nlinarith

end

end NegativePlane
section MinkowskiPlane

open scoped BigOperators Real

noncomputable section

open Real Finset

def edgeForm (θ x y : ℝ) : ℝ := 2 * x * y / sin θ - cos θ / sin θ * (x ^ 2 + y ^ 2)

def edgeBilin (θ x y x' y' : ℝ) : ℝ :=
  (x * y' + x' * y) / sin θ - cos θ / sin θ * (x * x' + y * y')

def polyForm (k : ℕ) (θ g : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range k, edgeForm (θ m) (g m) (g ((m + 1) % k))

def polyBilin (k : ℕ) (θ g g' : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range k, edgeBilin (θ m) (g m) (g ((m + 1) % k)) (g' m) (g' ((m + 1) % k))

structure ValidGaps (k : ℕ) (θ : ℕ → ℝ) : Prop where
  three_le : 3 ≤ k
  pos : ∀ m < k, 0 < θ m
  lt_pi : ∀ m < k, θ m < π
  sum_eq : ∑ m ∈ range k, θ m = 2 * π

def NoPosPlane {α : Type*} (q : (α → ℝ) → ℝ) : Prop :=
  ∀ f g : α → ℝ, ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < q (fun m => a * f m + b * g m)

lemma edgeForm_comb (θ x y x' y' a b : ℝ) :
    edgeForm θ (a * x + b * x') (a * y + b * y') =
      a ^ 2 * edgeForm θ x y + 2 * (a * b) * edgeBilin θ x y x' y' + b ^ 2 * edgeForm θ x' y' := by
  unfold edgeForm edgeBilin
  ring

lemma polyForm_comb (k : ℕ) (θ g g' : ℕ → ℝ) (a b : ℝ) :
    polyForm k θ (fun m => a * g m + b * g' m) =
      a ^ 2 * polyForm k θ g + 2 * (a * b) * polyBilin k θ g g' + b ^ 2 * polyForm k θ g' := by
  unfold polyForm polyBilin
  simp only [edgeForm_comb, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma noPosPlane_of_factor {α : Type*} (q : (α → ℝ) → ℝ) (c : ℝ) (L₁ L₂ : (α → ℝ) → ℝ)
    (hL : ∀ (a b : ℝ) (f g : α → ℝ), L₁ (fun m => a * f m + b * g m) = a * L₁ f + b * L₁ g)
    (hq : ∀ f, q f = c * L₁ f * L₂ f) : NoPosPlane q := by
  intro f g h
  by_cases hfg : L₁ g ≠ 0 ∨ -L₁ f ≠ 0
  · have := h (L₁ g) (-L₁ f) hfg
    rw [hq, hL] at this
    have h0 : L₁ g * L₁ f + -L₁ f * L₁ g = 0 := by ring
    rw [h0] at this
    simp at this
  · push Not at hfg
    have := h 1 0 (Or.inl one_ne_zero)
    rw [hq, hL] at this
    have h0 : (1 : ℝ) * L₁ f + 0 * L₁ g = 0 := by
      have : L₁ f = 0 := by linarith [hfg.2]
      rw [this]; ring
    rw [h0] at this
    simp at this

lemma edgeForm_merge_eq (α β x y z : ℝ) (h1 : sin α ≠ 0) (h2 : sin β ≠ 0)
    (h3 : sin (α + β) ≠ 0) :
    edgeForm (α + β) x z - edgeForm α x y - edgeForm β y z =
      (sin (α + β) * y - sin β * x - sin α * z) ^ 2 / (sin (α + β) * sin α * sin β) := by
  unfold edgeForm
  have hs := sin_add α β
  have hc := cos_add α β
  field_simp
  rw [hs, hc]
  have e1 := sin_sq_add_cos_sq α
  have e2 := sin_sq_add_cos_sq β
  linear_combination (x ^ 2 * sin β ^ 2) * e1 + (z ^ 2 * sin α ^ 2) * e2

lemma edgeForm_merge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < π) (x y z : ℝ) :
    edgeForm α x y + edgeForm β y z ≤ edgeForm (α + β) x z := by
  have s1 : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have s2 : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have s3 : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  have := edgeForm_merge_eq α β x y z s1.ne' s2.ne' s3.ne'
  have : 0 ≤ (sin (α + β) * y - sin β * x - sin α * z) ^ 2 / (sin (α + β) * sin α * sin β) := by
    positivity
  linarith

lemma edgeForm_triangle (a b x y z : ℝ) (ha : sin a ≠ 0) (hb : sin b ≠ 0)
    (hc : sin (2 * π - a - b) ≠ 0) :
    edgeForm a x y + edgeForm b y z + edgeForm (2 * π - a - b) z x =
      (sin b * x + sin (2 * π - a - b) * y + sin a * z) ^ 2 /
        (sin a * sin b * sin (2 * π - a - b)) := by
  have hs : sin (2 * π - a - b) = -(sin a * cos b + cos a * sin b) := by
    rw [show 2 * π - a - b = -(a + b) + 2 * π by ring, sin_add_two_pi, sin_neg, sin_add]
  have hco : cos (2 * π - a - b) = cos a * cos b - sin a * sin b := by
    rw [show 2 * π - a - b = -(a + b) + 2 * π by ring, cos_add_two_pi, cos_neg, cos_add]
  unfold edgeForm
  rw [hco]
  rw [hs] at hc ⊢
  have hc' : sin a * cos b + cos a * sin b ≠ 0 := fun h => hc (by rw [h]; ring)
  rw [div_neg, neg_mul, mul_neg, div_neg, div_neg]
  field_simp
  have e1 := sin_sq_add_cos_sq a
  have e2 := sin_sq_add_cos_sq b
  linear_combination (-x ^ 2 * sin b ^ 2) * e1 + (-z ^ 2 * sin a ^ 2) * e2

lemma edgeForm_parallelogram (α g₀ g₁ g₂ g₃ : ℝ) (hs : sin α ≠ 0) :
    edgeForm α g₀ g₁ + edgeForm (π - α) g₁ g₂ + edgeForm α g₂ g₃ + edgeForm (π - α) g₃ g₀ =
      2 / sin α * ((g₀ + g₂) * (g₁ + g₃)) := by
  unfold edgeForm
  rw [sin_pi_sub, cos_pi_sub]
  field_simp
  ring

lemma sum_range_succ_mod (k : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range k, G ((m + 1) % k) = ∑ m ∈ range k, G m := by
  rcases k with _ | n
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ' G]
    have h1 : ∀ m ∈ range n, G ((m + 1) % (n + 1)) = G (m + 1) := by
      intro m hm
      rw [Nat.mod_eq_of_lt (by simp at hm; omega)]
    rw [Finset.sum_congr rfl h1, Nat.mod_self]

lemma sum_range_rot (k r : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range k, G ((m + r) % k) = ∑ m ∈ range k, G m := by
  induction r generalizing G with
  | zero =>
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.1 hm)]
  | succ r ih =>
    rw [← ih G, ← sum_range_succ_mod k (fun j => G ((j + r) % k))]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Nat.mod_add_mod]
    congr 2
    omega

lemma polyForm_rot (k r : ℕ) (θ g : ℕ → ℝ) :
    polyForm k (fun m => θ ((m + r) % k)) (fun m => g ((m + r) % k)) = polyForm k θ g := by
  unfold polyForm
  rw [← sum_range_rot k r (fun j => edgeForm (θ j) (g j) (g ((j + 1) % k)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Nat.mod_add_mod]
  congr 3
  omega

lemma ValidGaps.rot {k : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps k θ) (r : ℕ) :
    ValidGaps k (fun m => θ ((m + r) % k)) where
  three_le := hv.three_le
  pos m _ := hv.pos _ (Nat.mod_lt _ (by have := hv.three_le; omega))
  lt_pi m _ := hv.lt_pi _ (Nat.mod_lt _ (by have := hv.three_le; omega))
  sum_eq := by rw [sum_range_rot k r θ]; exact hv.sum_eq

lemma noPosPlane_of_rot {k r : ℕ} {θ : ℕ → ℝ}
    (h : NoPosPlane (polyForm k (fun m => θ ((m + r) % k)))) : NoPosPlane (polyForm k θ) := by
  intro f g hfg
  apply h (fun m => f ((m + r) % k)) (fun m => g ((m + r) % k))
  intro a b hab
  have := hfg a b hab
  rw [← polyForm_rot k r] at this
  exact this

lemma polyForm_le_merge (j : ℕ) (θ g : ℕ → ℝ) (hα : 0 < θ j) (hβ : 0 < θ (j + 1))
    (hαβ : θ j + θ (j + 1) < π) :
    polyForm (j + 2) θ g ≤ polyForm (j + 1) (Function.update θ j (θ j + θ (j + 1))) g := by
  unfold polyForm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : ∑ m ∈ range j, edgeForm (θ m) (g m) (g ((m + 1) % (j + 2))) =
      ∑ m ∈ range j, edgeForm (Function.update θ j (θ j + θ (j + 1)) m) (g m)
        (g ((m + 1) % (j + 1))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    rw [Function.update_of_ne (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [h1, Function.update_self, Nat.mod_eq_of_lt (by omega : j + 1 < j + 2),
    show j + 1 + 1 = j + 2 by ring, Nat.mod_self, Nat.mod_self]
  have := edgeForm_merge hα hβ hαβ (g j) (g (j + 1)) (g 0)
  linarith

lemma ValidGaps.merge {j : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps (j + 2) θ) (hj : 2 ≤ j)
    (hαβ : θ j + θ (j + 1) < π) :
    ValidGaps (j + 1) (Function.update θ j (θ j + θ (j + 1))) where
  three_le := by omega
  pos m hm := by
    rcases eq_or_ne m j with rfl | hne
    · rw [Function.update_self]; linarith [hv.pos m (by omega), hv.pos (m + 1) (by omega)]
    · rw [Function.update_of_ne hne]; exact hv.pos m (by omega)
  lt_pi m hm := by
    rcases eq_or_ne m j with rfl | hne
    · rw [Function.update_self]; exact hαβ
    · rw [Function.update_of_ne hne]; exact hv.lt_pi m (by omega)
  sum_eq := by
    have := hv.sum_eq
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at this
    rw [Finset.sum_range_succ, Function.update_self]
    have h1 : ∑ m ∈ range j, Function.update θ j (θ j + θ (j + 1)) m = ∑ m ∈ range j, θ m :=
      Finset.sum_congr rfl fun m hm => by
        rw [Function.update_of_ne (by have := Finset.mem_range.1 hm; omega)]
    rw [h1]; linarith

lemma polyForm_three (θ g : ℕ → ℝ) :
    polyForm 3 θ g = edgeForm (θ 0) (g 0) (g 1) + edgeForm (θ 1) (g 1) (g 2) +
      edgeForm (θ 2) (g 2) (g 0) := by
  simp [polyForm, Finset.sum_range_succ]

lemma polyForm_four (θ g : ℕ → ℝ) :
    polyForm 4 θ g = edgeForm (θ 0) (g 0) (g 1) + edgeForm (θ 1) (g 1) (g 2) +
      edgeForm (θ 2) (g 2) (g 3) + edgeForm (θ 3) (g 3) (g 0) := by
  simp [polyForm, Finset.sum_range_succ]

lemma noPosPlane_three {θ : ℕ → ℝ} (hv : ValidGaps 3 θ) : NoPosPlane (polyForm 3 θ) := by
  have hsum := hv.sum_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have h2 : θ 2 = 2 * π - θ 0 - θ 1 := by linarith
  have hs : ∀ m < 3, sin (θ m) ≠ 0 := fun m hm =>
    (sin_pos_of_pos_of_lt_pi (hv.pos m hm) (hv.lt_pi m hm)).ne'
  have hs2 := hs 2 (by norm_num)
  rw [h2] at hs2
  refine noPosPlane_of_factor _ (1 / (sin (θ 0) * sin (θ 1) * sin (θ 2)))
    (fun g => sin (θ 1) * g 0 + sin (θ 2) * g 1 + sin (θ 0) * g 2)
    (fun g => sin (θ 1) * g 0 + sin (θ 2) * g 1 + sin (θ 0) * g 2) ?_ ?_
  · intro a b f g; ring
  · intro g
    rw [polyForm_three, h2, edgeForm_triangle _ _ _ _ _ (hs 0 (by norm_num)) (hs 1 (by norm_num))
      hs2]
    ring

lemma noPosPlane_parallelogram {θ : ℕ → ℝ} (hv : ValidGaps 4 θ)
    (h01 : θ 1 = π - θ 0) (h12 : θ 2 = θ 0) (h23 : θ 3 = π - θ 0) :
    NoPosPlane (polyForm 4 θ) := by
  have hs : sin (θ 0) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (hv.pos 0 (by norm_num)) (hv.lt_pi 0 (by norm_num))).ne'
  refine noPosPlane_of_factor _ (2 / sin (θ 0)) (fun g => g 0 + g 2) (fun g => g 1 + g 3) ?_ ?_
  · intro a b f g; ring
  · intro g
    rw [polyForm_four, h01, h12, h23, edgeForm_parallelogram _ _ _ _ _ hs]
    ring

lemma exists_short_pair_or_parallelogram {k : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps k θ) (hk : 4 ≤ k) :
    (∃ m < k, θ m + θ ((m + 1) % k) < π) ∨
      (k = 4 ∧ θ 1 = π - θ 0 ∧ θ 2 = θ 0 ∧ θ 3 = π - θ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hshort, hpar⟩ := hcon
  have hsum2 : ∑ m ∈ range k, (θ m + θ ((m + 1) % k)) = 4 * π := by
    rw [Finset.sum_add_distrib, sum_range_succ_mod k θ, hv.sum_eq]; ring
  have hge : ∑ m ∈ range k, (π : ℝ) ≤ ∑ m ∈ range k, (θ m + θ ((m + 1) % k)) :=
    Finset.sum_le_sum fun m hm => hshort m (Finset.mem_range.1 hm)
  rw [hsum2, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hge
  have hk4 : (k : ℝ) ≤ 4 := by nlinarith [pi_pos]
  have hk' : k = 4 := by
    have : k ≤ 4 := by exact_mod_cast hk4
    omega
  subst hk'
  have hs := hv.sum_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have a0 := hshort 0 (by norm_num)
  have a1 := hshort 1 (by norm_num)
  have a2 := hshort 2 (by norm_num)
  have a3 := hshort 3 (by norm_num)
  norm_num at a0 a1 a2 a3
  apply hpar rfl <;> linarith

theorem polyForm_noPosPlane : ∀ (k : ℕ) (θ : ℕ → ℝ), ValidGaps k θ → NoPosPlane (polyForm k θ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro θ hv
  have hk3 := hv.three_le
  rcases Nat.lt_or_ge k 4 with hk | hk
  · have : k = 3 := by omega
    subst this
    exact noPosPlane_three hv
  rcases exists_short_pair_or_parallelogram hv hk with ⟨m, hm, hshort⟩ | ⟨rfl, h1, h2, h3⟩
  ·
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    set r := m + 2 with hr
    set θ' : ℕ → ℝ := fun i => θ ((i + r) % (j + 2)) with hθ'
    have hv' : ValidGaps (j + 2) θ' := hv.rot r
    have e1 : θ' j = θ m := by
      simp only [θ', r]
      rw [show j + (m + 2) = m + (j + 2) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have e2 : θ' (j + 1) = θ ((m + 1) % (j + 2)) := by
      simp only [θ', r]
      rw [show j + 1 + (m + 2) = (m + 1) + (j + 2) by ring, Nat.add_mod_right]
    have hshort' : θ' j + θ' (j + 1) < π := by rw [e1, e2]; exact hshort
    apply noPosPlane_of_rot (r := r)
    have hmerge := ih (j + 1) (by omega) _ (hv'.merge (by omega) hshort')
    intro f g hfg
    apply hmerge f g
    intro a b hab
    exact lt_of_lt_of_le (hfg a b hab)
      (polyForm_le_merge j θ' _ (hv'.pos j (by omega)) (hv'.pos (j + 1) (by omega)) hshort')
  · exact noPosPlane_parallelogram hv h1 h2 h3

theorem polyForm_minkowski {k : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps k θ) (p g : ℕ → ℝ)
    (hp : 0 < polyForm k θ p) :
    polyForm k θ p * polyForm k θ g ≤ polyBilin k θ p g ^ 2 := by
  by_contra hlt
  push Not at hlt
  apply polyForm_noPosPlane k θ hv p g
  intro a b hab
  rw [polyForm_comb]
  set A := polyForm k θ p
  set B := polyBilin k θ p g
  set C := polyForm k θ g
  have key : A * (A * a ^ 2 + 2 * (a * b) * B + C * b ^ 2) =
      (A * a + B * b) ^ 2 + (A * C - B ^ 2) * b ^ 2 := by ring
  have hpos : 0 < (A * a + B * b) ^ 2 + (A * C - B ^ 2) * b ^ 2 := by
    rcases eq_or_ne b 0 with hb | hb
    · subst hb
      have ha : a ≠ 0 := by tauto
      have : A * a ≠ 0 := mul_ne_zero hp.ne' ha
      simpa using pow_pos (abs_pos.2 this) 2 |>.trans_eq (sq_abs _)
    · have : 0 < (A * C - B ^ 2) * b ^ 2 := mul_pos (by linarith) (by positivity)
      nlinarith [sq_nonneg (A * a + B * b)]
  have : 0 < A * (A * a ^ 2 + 2 * (a * b) * B + C * b ^ 2) := by rw [key]; exact hpos
  have := (pos_iff_pos_of_mul_pos this).1 hp
  linarith

end

end MinkowskiPlane
section HilbertLorentz

open scoped BigOperators

noncomputable section

open Classical

section Core

variable {κ : Type*} [Fintype κ]

def matBil (H : κ → κ → ℝ) (x w : κ → ℝ) : ℝ := ∑ i, ∑ j, H i j * x i * w j

def wNorm (D : κ → ℝ) (x : κ → ℝ) : ℝ := ∑ i, D i * x i ^ 2

def wInner (D : κ → ℝ) (x w : κ → ℝ) : ℝ := ∑ i, D i * x i * w i

lemma matBil_add_smul (H : κ → κ → ℝ) (x w : κ → ℝ) (t : ℝ) :
    matBil H (fun i => x i + t * w i) (fun i => x i + t * w i) =
      matBil H x x + t * (matBil H x w + matBil H w x) + t ^ 2 * matBil H w w := by
  unfold matBil
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matBil_comm (H : κ → κ → ℝ) (hs : ∀ i j, H i j = H j i) (x w : κ → ℝ) :
    matBil H x w = matBil H w x := by
  unfold matBil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]; ring

lemma wNorm_add_smul (D x w : κ → ℝ) (t : ℝ) :
    wNorm D (fun i => x i + t * w i) = wNorm D x + t * (2 * wInner D x w) + t ^ 2 * wNorm D w := by
  unfold wNorm wInner
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma matBil_smul (H : κ → κ → ℝ) (x : κ → ℝ) (c : ℝ) :
    matBil H (fun i => c * x i) (fun i => c * x i) = c ^ 2 * matBil H x x := by
  unfold matBil
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma wNorm_smul (D x : κ → ℝ) (c : ℝ) : wNorm D (fun i => c * x i) = c ^ 2 * wNorm D x := by
  unfold wNorm
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma wNorm_nonneg {D : κ → ℝ} (hD : ∀ i, 0 < D i) (x : κ → ℝ) : 0 ≤ wNorm D x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hD i).le (sq_nonneg _)

lemma eq_zero_of_wNorm_eq_zero {D : κ → ℝ} (hD : ∀ i, 0 < D i) {x : κ → ℝ}
    (hx : wNorm D x = 0) (i : κ) : x i = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hD i).le (sq_nonneg (x i))).1
    hx i (Finset.mem_univ _)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hD i).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h

lemma eq_zero_of_lin_quad_nonpos {a c : ℝ} (h : ∀ t : ℝ, a * t + c * t ^ 2 ≤ 0) : a = 0 := by
  have h1 := h (a / (1 + |c|))
  have hc : 0 < 1 + |c| := by positivity
  have h2 : a * (a / (1 + |c|)) + c * (a / (1 + |c|)) ^ 2 =
      a ^ 2 * (1 + |c| + c) / (1 + |c|) ^ 2 := by
    field_simp
  rw [h2] at h1
  have h3 : 0 < 1 + |c| + c := by have := neg_abs_le c; linarith
  have h4 : a ^ 2 * (1 + |c| + c) ≤ 0 := by
    have := div_nonpos_iff.1 h1
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · nlinarith [sq_nonneg (1 + |c|)]
    · exact h
  have : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg a))

lemma first_variation (H : κ → κ → ℝ) (D : κ → ℝ) (lam : ℝ) (y w : κ → ℝ)
    (hmax : ∀ t : ℝ, matBil H (fun i => y i + t * w i) (fun i => y i + t * w i) ≤
      lam * wNorm D (fun i => y i + t * w i))
    (hy : matBil H y y = lam * wNorm D y) :
    matBil H y w + matBil H w y = lam * (2 * wInner D y w) := by
  have := eq_zero_of_lin_quad_nonpos (a := matBil H y w + matBil H w y - lam * (2 * wInner D y w))
    (c := matBil H w w - lam * wNorm D w) fun t => by
      have h := hmax t
      rw [matBil_add_smul, wNorm_add_smul] at h
      nlinarith
  linarith

def matVec (H : κ → κ → ℝ) (x : κ → ℝ) (i : κ) : ℝ := ∑ j, H i j * x j

lemma matBil_eq_sum_matVec (H : κ → κ → ℝ) (x w : κ → ℝ) :
    matBil H x w = ∑ i, x i * matVec H w i := by
  unfold matBil matVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matBil_eq_sum_matVec' (H : κ → κ → ℝ) (hs : ∀ i j, H i j = H j i) (x w : κ → ℝ) :
    matBil H x w = ∑ j, w j * matVec H x j := by
  rw [matBil_comm H hs, matBil_eq_sum_matVec]

lemma pos_of_eigen_nonneg (H : κ → κ → ℝ) (D : κ → ℝ) (c : ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hconn : ∀ U : Finset κ, U.Nonempty → U ≠ Finset.univ → ∃ i ∈ U, ∃ j ∉ U, 0 < H i j)
    (v : κ → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hv : ∃ i, v i ≠ 0)
    (heig : ∀ i, matVec H v i = c * D i * v i) : ∀ i, 0 < v i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  set U := Finset.univ.filter (fun i => v i = 0)
  have hU : U.Nonempty := ⟨i₀, by simp [U]; linarith [hv0 i₀]⟩
  have hU' : U ≠ Finset.univ := by
    obtain ⟨k, hk⟩ := hv
    intro h
    have : k ∈ U := h ▸ Finset.mem_univ k
    simp [U] at this
    exact hk this
  obtain ⟨i, hi, j, hj, hij⟩ := hconn U hU hU'
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hvj : 0 < v j := lt_of_le_of_ne (hv0 j) (Ne.symm hj)
  have h1 := heig i
  rw [hi, mul_zero] at h1
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  have h2 : 0 < matVec H v i := by
    unfold matVec
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have : 0 ≤ ∑ k ∈ Finset.univ.erase j, H i k * v k := by
      refine Finset.sum_nonneg fun k _ => ?_
      rcases eq_or_ne i k with rfl | hik
      · rw [hi, mul_zero]
      · exact mul_nonneg (hoff i k hik) (hv0 k)
    have : 0 < H i j * v j := mul_pos hij hvj
    linarith
  linarith

theorem nonpos_on_hyperplane_of_bochner (H : κ → κ → ℝ) (hs : ∀ i j, H i j = H j i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hconn : ∀ U : Finset κ, U.Nonempty → U ≠ Finset.univ → ∃ i ∈ U, ∃ j ∉ U, 0 < H i j)
    (h : κ → ℝ) (hh : ∀ i, 0 < h i) (hb : ∀ i, 0 < matVec H h i)
    (hboch : ∀ f, matBil H f f ≤ ∑ i, h i / matVec H h i * matVec H f i ^ 2)
    (x : κ → ℝ) (hx : ∑ i, matVec H h i * x i = 0) : matBil H x x ≤ 0 := by
  set b := matVec H h with hbdef
  set D : κ → ℝ := fun i => b i / h i with hDdef
  have hD : ∀ i, 0 < D i := fun i => div_pos (hb i) (hh i)
  have hDh : ∀ i, D i * h i = b i := fun i => div_mul_cancel₀ _ (hh i).ne'
  by_contra hpos
  push Not at hpos

  set V : Set (κ → ℝ) := {z | ∑ i, b i * z i = 0}
  have hVlin : ∀ z w, z ∈ V → w ∈ V → ∀ t : ℝ, (fun i => z i + t * w i) ∈ V := by
    intro z w hz hw t
    simp only [V, Set.mem_ofPred_eq] at hz hw ⊢
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hz]
    simp only [mul_left_comm (b _) t, ← Finset.mul_sum, hw, mul_zero, add_zero]
  have hVsmul : ∀ z, z ∈ V → ∀ c : ℝ, (fun i => c * z i) ∈ V := by
    intro z hz c
    simp only [V, Set.mem_ofPred_eq] at hz ⊢
    simp only [mul_left_comm (b _) c, ← Finset.mul_sum, hz, mul_zero]

  set R : ℝ := ∑ i, (1 + 1 / D i)
  have hsphere_bdd : ∀ z, wNorm D z = 1 → ‖z‖ ≤ R := by
    intro z hz
    have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => by have := hD i; positivity
    refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
    have hzi : D i * z i ^ 2 ≤ 1 := by
      rw [← hz]
      exact Finset.single_le_sum (f := fun i => D i * z i ^ 2)
        (fun i _ => mul_nonneg (hD i).le (sq_nonneg _)) (Finset.mem_univ i)
    have h1 : z i ^ 2 ≤ 1 / D i := by rw [le_div_iff₀ (hD i)]; linarith
    have h2 : |z i| ≤ 1 + 1 / D i := by
      nlinarith [sq_abs (z i), abs_nonneg (z i), sq_nonneg (|z i| - 1)]
    rw [Real.norm_eq_abs]
    calc |z i| ≤ 1 + 1 / D i := h2
      _ ≤ R := Finset.single_le_sum (f := fun i => 1 + 1 / D i)
          (fun i _ => by have := hD i; positivity) (Finset.mem_univ i)
  have hcontQ : Continuous fun z : κ → ℝ => matBil H z z := by
    unfold matBil; fun_prop
  have hcontN : Continuous fun z : κ → ℝ => wNorm D z := by
    unfold wNorm; fun_prop
  have hcontL : Continuous fun z : κ → ℝ => ∑ i, b i * z i := by fun_prop

  have hnorm : ∀ z, z ≠ 0 → 0 < wNorm D z := by
    intro z hz
    rcases (wNorm_nonneg hD z).lt_or_eq with h | h
    · exact h
    · exact absurd (funext fun i => eq_zero_of_wNorm_eq_zero hD h.symm i) hz
  have hscale : ∀ z, z ≠ 0 → wNorm D (fun i => (wNorm D z)⁻¹ ^ (1/2 : ℝ) * z i) = 1 := by
    intro z hz
    rw [wNorm_smul]
    have := hnorm z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp

  set KV := {z : κ → ℝ | wNorm D z = 1 ∧ ∑ i, b i * z i = 0}
  have hKV : IsCompact KV := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq hcontN continuous_const).inter (isClosed_eq hcontL continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := R)).subset fun z hz => by
        simpa using hsphere_bdd z hz.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [matBil] at hpos
  set x' := fun i => (wNorm D x)⁻¹ ^ (1/2 : ℝ) * x i
  have hx'K : x' ∈ KV := ⟨hscale x hx0, hVsmul x hx _⟩
  obtain ⟨y, hyK, hymax⟩ := hKV.exists_isMaxOn ⟨x', hx'K⟩ hcontQ.continuousOn
  set lam := matBil H y y
  have hlam_pos : 0 < lam := by
    have h1 : matBil H x' x' ≤ lam := hymax hx'K
    have hq : matBil H x' x' = ((wNorm D x)⁻¹ ^ (1/2 : ℝ)) ^ 2 * matBil H x x := matBil_smul _ _ _
    have : 0 < matBil H x' x' := by
      rw [hq]
      have : 0 < (wNorm D x)⁻¹ ^ (1/2 : ℝ) := by have := hnorm x hx0; positivity
      positivity
    linarith

  have hboundV : ∀ z ∈ V, matBil H z z ≤ lam * wNorm D z := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [matBil, wNorm]
    · have hzK : (fun i => (wNorm D z)⁻¹ ^ (1/2 : ℝ) * z i) ∈ KV :=
        ⟨hscale z hz0, hVsmul z hz _⟩
      have h1 := hymax hzK
      simp only [Set.mem_ofPred_eq] at h1
      rw [matBil_smul] at h1
      have hN := hnorm z hz0
      have hc : ((wNorm D z)⁻¹ ^ (1/2 : ℝ)) ^ 2 = (wNorm D z)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hc] at h1
      have := mul_le_mul_of_nonneg_left h1 hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this
      linarith
  have hyN : wNorm D y = 1 := hyK.1
  have hyV : y ∈ V := hyK.2

  have hvar : ∀ w ∈ V, matBil H y w = lam * wInner D y w := by
    intro w hw
    have := first_variation H D lam y w (fun t => hboundV _ (hVlin y w hyV hw t))
      (by rw [hyN, mul_one])
    rw [matBil_comm H hs w y] at this
    linarith
  set r : κ → ℝ := fun i => matVec H y i - lam * D i * y i
  have hr_h : ∑ i, r i * h i = 0 := by
    have h1 : ∑ i, matVec H y i * h i = ∑ i, b i * y i := by
      calc ∑ i, matVec H y i * h i = matBil H h y := by
            rw [matBil_eq_sum_matVec]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∑ i, b i * y i := by
            rw [matBil_eq_sum_matVec' H hs]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ∑ i, lam * D i * y i * h i = lam * ∑ i, b i * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hDh i]; ring
    simp only [r, sub_mul, Finset.sum_sub_distrib, h1, h2]
    rw [show ∑ i, b i * y i = 0 from hyV]; ring
  have hr_w : ∀ w ∈ V, ∑ i, r i * w i = 0 := by
    intro w hw
    have := hvar w hw
    rw [matBil_eq_sum_matVec' H hs] at this
    simp only [r, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ i, lam * D i * y i * w i = lam * wInner D y w := by
      rw [wInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, ← this, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have : Nonempty κ := by
    by_contra hc
    exact hx0 (funext fun i => absurd ⟨i⟩ hc)
  have hbh : 0 < ∑ i, b i * h i :=
    Finset.sum_pos (fun i _ => mul_pos (hb i) (hh i)) ⟨Classical.arbitrary κ, Finset.mem_univ _⟩
  have hr0 : ∀ i, r i = 0 := by
    set α := (∑ i, b i * r i) / ∑ i, b i * h i
    have hwV : (fun i => r i + (-α) * h i) ∈ V := by
      simp only [V, Set.mem_ofPred_eq, mul_add, Finset.sum_add_distrib]
      simp only [mul_left_comm (b _) (-α), ← Finset.mul_sum]
      simp only [α]; field_simp; ring
    have := hr_w _ hwV
    simp only [mul_add, Finset.sum_add_distrib] at this
    have h3 : ∑ i, r i * (-α * h i) = 0 := by
      simp only [mul_left_comm (r _) (-α), ← Finset.mul_sum, hr_h, mul_zero]
    rw [h3, add_zero] at this
    have hsq : ∑ i, r i ^ 2 = 0 := by rw [← this]; simp [sq]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (r i)).1 hsq i
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have heig : ∀ i, matVec H y i = lam * D i * y i := fun i => by
    have := hr0 i; simp only [r] at this; linarith

  have hlam1 : 1 ≤ lam := by
    have h1 := hboch y
    have h2 : ∑ i, h i / b i * matVec H y i ^ 2 = lam ^ 2 * wNorm D y := by
      rw [wNorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heig i]
      have := hh i; have := hb i
      simp only [D]; field_simp
    rw [h2, hyN] at h1
    nlinarith

  set K := {z : κ → ℝ | wNorm D z = 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcontN continuous_const) ?_
    exact (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := R)).subset fun z hz => by
      simpa using hsphere_bdd z hz
  obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨y, hyN⟩ hcontQ.continuousOn
  set mu := matBil H z z
  have hbound : ∀ w, matBil H w w ≤ mu * wNorm D w := by
    intro w
    by_cases hw0 : w = 0
    · subst hw0; simp [matBil, wNorm]
    · have hwK : (fun i => (wNorm D w)⁻¹ ^ (1/2 : ℝ) * w i) ∈ K := hscale w hw0
      have h1 := hzmax hwK
      simp only [Set.mem_ofPred_eq] at h1
      rw [matBil_smul] at h1
      have hN := hnorm w hw0
      have hc : ((wNorm D w)⁻¹ ^ (1/2 : ℝ)) ^ 2 = (wNorm D w)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hc] at h1
      have := mul_le_mul_of_nonneg_left h1 hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this
      linarith
  have habs_ge : ∀ w : κ → ℝ, matBil H w w ≤ matBil H (fun i => |w i|) (fun i => |w i|) := by
    intro w
    unfold matBil
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [mul_assoc, mul_assoc, ← abs_mul_abs_self (w i)]
    · rw [mul_assoc, mul_assoc, ← abs_mul (w i) (w j)]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (hoff i j hij)
  have hwNorm_abs : ∀ w : κ → ℝ, wNorm D (fun i => |w i|) = wNorm D w := by
    intro w; simp [wNorm, sq_abs]

  have hglob_eig : ∀ w, matBil H w w = mu * wNorm D w → ∀ i, matVec H w i = mu * D i * w i := by
    intro w hw
    have hvar' : ∀ v, matBil H w v = mu * wInner D w v := by
      intro v
      have := first_variation H D mu w v (fun t => hbound _) hw
      rw [matBil_comm H hs v w] at this
      linarith
    set r' : κ → ℝ := fun i => matVec H w i - mu * D i * w i
    have : ∑ i, r' i * r' i = 0 := by
      have := hvar' r'
      rw [matBil_eq_sum_matVec' H hs] at this
      simp only [r', sub_mul, Finset.sum_sub_distrib]
      have h2 : ∑ i, mu * D i * w i * r' i = mu * wInner D w r' := by
        rw [wInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2, ← this, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (r' i)).1 this i
      (Finset.mem_univ _)
    have := mul_self_eq_zero.1 this
    simp only [r'] at this
    linarith

  have hmu : mu = 1 := by
    have hzabs : matBil H (fun i => |z i|) (fun i => |z i|) = mu * wNorm D (fun i => |z i|) := by
      apply le_antisymm (hbound _)
      rw [hwNorm_abs, hzK.out, mul_one]
      exact habs_ge z
    have he := hglob_eig _ hzabs
    have h1 : ∑ i, h i * matVec H (fun i => |z i|) i = ∑ i, b i * |z i| := by
      rw [← matBil_eq_sum_matVec, matBil_eq_sum_matVec' H hs]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    have h2 : ∑ i, h i * matVec H (fun i => |z i|) i = mu * ∑ i, b i * |z i| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [he i, ← hDh i]; ring
    have hz0 : ∃ i, z i ≠ 0 := by
      by_contra hc; push Not at hc
      have : wNorm D z = 0 := by simp [wNorm, hc]
      rw [hzK.out] at this; exact one_ne_zero this
    have hpos : 0 < ∑ i, b i * |z i| := by
      obtain ⟨i, hi⟩ := hz0
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hb j).le (abs_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (hb i) (abs_pos.2 hi)⟩
    have : (mu - 1) * ∑ i, b i * |z i| = 0 := by rw [sub_mul, ← h2, h1]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hmu_ge : lam ≤ mu := hzmax hyN
  have hlam : lam = 1 := by linarith

  have hy_glob : matBil H y y = mu * wNorm D y := by rw [hyN, hmu, mul_one]; exact hlam
  have hyabs : matBil H (fun i => |y i|) (fun i => |y i|) = mu * wNorm D (fun i => |y i|) := by
    apply le_antisymm (hbound _)
    rw [hwNorm_abs, hyN, mul_one]
    calc mu = matBil H y y := by rw [hy_glob, hyN, mul_one]
      _ ≤ _ := habs_ge y
  have he1 := hglob_eig _ hy_glob
  have he2 := hglob_eig _ hyabs
  have hlin : ∀ (s : ℝ), ∀ i, matVec H (fun j => (|y j| + s * y j) / 2) i =
      mu * D i * ((|y i| + s * y i) / 2) := by
    intro s i
    have : matVec H (fun j => (|y j| + s * y j) / 2) i =
        (matVec H (fun j => |y j|) i + s * matVec H y i) / 2 := by
      unfold matVec
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, he1 i, he2 i]; ring
  have hypos : ∀ s : ℝ, (s = 1 ∨ s = -1) → (∃ i, (|y i| + s * y i) / 2 ≠ 0) →
      ∀ i, 0 < (|y i| + s * y i) / 2 := by
    intro s hs' hne
    refine pos_of_eigen_nonneg H D mu hoff hconn _ (fun i => ?_) hne (hlin s)
    rcases hs' with rfl | rfl
    · have := neg_abs_le (y i); linarith
    · have := le_abs_self (y i); linarith
  have hyV' : ∑ i, b i * y i = 0 := hyV
  have hy0 : ∃ i, y i ≠ 0 := by
    by_contra hc; push Not at hc
    have : wNorm D y = 0 := by simp [wNorm, hc]
    rw [hyN] at this; exact one_ne_zero this
  by_cases hp : ∃ i, (|y i| + 1 * y i) / 2 ≠ 0
  · by_cases hm : ∃ i, (|y i| + (-1) * y i) / 2 ≠ 0
    · have h1 := hypos 1 (Or.inl rfl) hp
      have h2 := hypos (-1) (Or.inr rfl) hm
      obtain ⟨i⟩ : Nonempty κ := ⟨Classical.choose hy0⟩
      have a1 := h1 i
      have a2 := h2 i
      rcases le_or_gt 0 (y i) with hyi | hyi
      · rw [abs_of_nonneg hyi] at a2; linarith
      · rw [abs_of_neg hyi] at a1; linarith
    · push Not at hm

      have hge : ∀ i, 0 ≤ y i := fun i => by
        have := hm i
        have := neg_abs_le (y i)
        have : |y i| = y i := by linarith
        rw [← this]; exact abs_nonneg _
      obtain ⟨i, hi⟩ := hy0
      have : 0 < ∑ i, b i * y i := Finset.sum_pos' (fun j _ => mul_nonneg (hb j).le (hge j))
        ⟨i, Finset.mem_univ _, mul_pos (hb i) (lt_of_le_of_ne (hge i) (Ne.symm hi))⟩
      linarith
  · push Not at hp
    have hle : ∀ i, y i ≤ 0 := fun i => by
      have := hp i
      have : |y i| = -y i := by linarith
      have := abs_nonneg (y i)
      linarith
    obtain ⟨i, hi⟩ := hy0
    have : ∑ i, b i * y i < 0 := by
      have : 0 < ∑ i, b i * (-y i) := Finset.sum_pos'
        (fun j _ => mul_nonneg (hb j).le (by linarith [hle j]))
        ⟨i, Finset.mem_univ _, mul_pos (hb i) (by
          have := lt_of_le_of_ne (hle i) hi; linarith)⟩
      simp only [mul_neg, Finset.sum_neg_distrib] at this
      linarith
    linarith

end Core

section Finset

variable {ι : Type*}

def extS (S : Finset ι) (f : S → ℝ) (i : ι) : ℝ := if h : i ∈ S then f ⟨i, h⟩ else 0

lemma extS_coe (S : Finset ι) (f : S → ℝ) (i : S) : extS S f i = f i := by
  simp [extS, i.2]

theorem noNegativePlane_of_bochner {S : Finset ι} {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hconn : ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ W i j < 0)
    (h : ι → ℝ) (hh : ∀ i ∈ S, 0 < h i) (hb : ∀ i ∈ S, 0 < -∑ j ∈ S, W i j * h j)
    (hboch : ∀ f : ι → ℝ, -quadForm S W f ≤
      ∑ i ∈ S, h i / (-∑ j ∈ S, W i j * h j) * (∑ j ∈ S, W i j * f j) ^ 2) :
    NoNegativePlane S W := by
  intro f g hfg
  set c : ι → ℝ := fun i => -∑ j ∈ S, W i j * h j

  obtain ⟨x, hxneg, hxc⟩ : ∃ x : ι → ℝ, quadForm S W x < 0 ∧ ∑ i ∈ S, c i * x i = 0 := by
    set α := ∑ i ∈ S, c i * g i
    set β := ∑ i ∈ S, c i * f i
    by_cases hab : α ≠ 0 ∨ -β ≠ 0
    · refine ⟨_, hfg α (-β) hab, ?_⟩
      simp only [mul_add, Finset.sum_add_distrib]
      simp only [mul_left_comm (c _) α, mul_left_comm (c _) (-β), ← Finset.mul_sum]
      ring
    · push Not at hab
      refine ⟨fun i => 1 * f i + 0 * g i, hfg 1 0 (Or.inl one_ne_zero), ?_⟩
      simp only [one_mul, zero_mul, add_zero]
      linarith [hab.2]

  set H : S → S → ℝ := fun i j => -W i j
  have hHs : ∀ i j, H i j = H j i := fun i j => by simp [H, hWs]
  have hHoff : ∀ i j, i ≠ j → 0 ≤ H i j := fun i j hij => by
    have := hneg i i.2 j j.2 (fun h => hij (Subtype.ext h))
    simp only [H]; linarith
  have hHconn : ∀ U : Finset S, U.Nonempty → U ≠ Finset.univ → ∃ i ∈ U, ∃ j ∉ U, 0 < H i j := by
    intro U hU hU'
    set U' : Finset ι := U.map (Function.Embedding.subtype _)
    have hsub : U' ⊆ S := fun i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi; exact j.2
    have hne : U'.Nonempty := hU.map
    have hne' : U' ≠ S := by
      intro heq
      apply hU'
      ext i
      simp only [Finset.mem_univ, iff_true]
      have : (i : ι) ∈ U' := by rw [heq]; exact i.2
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 this
      rwa [show j = i from Subtype.ext hji] at hj
    obtain ⟨i, hi, j, hjS, hjU, hW⟩ := hconn U' hsub hne hne'
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    refine ⟨i', hi', ⟨j, hjS⟩, fun hj => hjU (Finset.mem_map.2 ⟨_, hj, rfl⟩), ?_⟩
    simp only [H]; simpa using hW
  have hsum : ∀ F : ι → ℝ, ∑ i : S, F i = ∑ i ∈ S, F i := fun F => Finset.sum_coe_sort S F
  have hmatVec : ∀ (y : ι → ℝ) (i : S), matVec H (fun j => y j) i = -∑ j ∈ S, W i j * y j := by
    intro y i
    simp only [matVec, H, neg_mul, Finset.sum_neg_distrib]
    rw [hsum (fun j => W i j * y j)]
  have hmatBil : ∀ y : ι → ℝ, matBil H (fun j => y j) (fun j => y j) = -quadForm S W y := by
    intro y
    simp only [matBil, H, quadForm, neg_mul, Finset.sum_neg_distrib]
    rw [hsum (fun i => ∑ j : S, W i j * y i * y j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hsum (fun j => W i j * y i * y j)
  have key := nonpos_on_hyperplane_of_bochner H hHs hHoff hHconn (fun i => h i)
    (fun i => hh i i.2) (fun i => by rw [hmatVec]; exact hb i i.2) (fun f' => by
      have h1 := hboch (extS S f')
      have e2 : matBil H f' f' = -quadForm S W (extS S f') := by
        rw [← hmatBil (extS S f')]; simp only [extS_coe]
      have e3 : ∀ i, matVec H f' i = -∑ j ∈ S, W i j * extS S f' j := fun i => by
        rw [← hmatVec]; simp only [extS_coe]
      rw [e2]
      simp only [e3, hmatVec, neg_sq]
      rw [hsum (fun i => h i / (-∑ j ∈ S, W i j * h j) * (∑ j ∈ S, W i j * extS S f' j) ^ 2)]
      exact h1)
    (fun i => x i) (by
      simp only [hmatVec]
      rw [hsum (fun i => (-∑ j ∈ S, W i j * h j) * x i)]
      exact hxc)
  rw [hmatBil] at key
  linarith

lemma polyBilin_self (k : ℕ) (θ p : ℕ → ℝ) : polyBilin k θ p p = polyForm k θ p := by
  unfold polyBilin polyForm edgeBilin edgeForm
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem noNegativePlane_of_facetForms {S : Finset ι} {W : ι → ι → ℝ}
    (hWs : ∀ i j, W i j = W j i) (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hconn : ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ W i j < 0)
    (h : ι → ℝ) (hh : ∀ i ∈ S, 0 < h i)
    (k : ι → ℕ) (θ : ι → ℕ → ℝ) (hθ : ∀ i ∈ S, ValidGaps (k i) (θ i))
    (G : ι → (ι → ℝ) → ℕ → ℝ)
    (hrow : ∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, W i j * f j = polyBilin (k i) (θ i) (G i h) (G i f))
    (hsym : ∀ f : ι → ℝ, -quadForm S W f = ∑ i ∈ S, h i * polyForm (k i) (θ i) (G i f))
    (harea : ∀ i ∈ S, 0 < polyForm (k i) (θ i) (G i h)) :
    NoNegativePlane S W := by
  have hb : ∀ i ∈ S, -∑ j ∈ S, W i j * h j = polyForm (k i) (θ i) (G i h) := fun i hi => by
    rw [hrow h i hi, polyBilin_self]
  have hb' : ∀ i ∈ S, 0 < -∑ j ∈ S, W i j * h j := fun i hi => (hb i hi).symm ▸ harea i hi
  refine noNegativePlane_of_bochner hWs hneg hconn h hh hb' fun f => ?_
  rw [hsym f]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [hb i hi]
  have hp := harea i hi
  have hmin := polyForm_minkowski (hθ i hi) (G i h) (G i f) hp
  have hW : (∑ j ∈ S, W i j * f j) ^ 2 = polyBilin (k i) (θ i) (G i h) (G i f) ^ 2 := by
    rw [← hrow f i hi, neg_sq]
  rw [hW, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hh i hi).le
  rw [le_div_iff₀ hp]
  linarith

end Finset

end

end HilbertLorentz
section Polytope

open scoped BigOperators

noncomputable section

open Classical

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*}

def polyK (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) : Set Space3 :=
  {x | ∀ k ∈ S, inner ℝ (u k) x ≤ h k}

def polyFacet (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i : ι) : Set Space3 :=
  {x | x ∈ polyK S u h ∧ inner ℝ (u i) x = h i}

def FacetsPresent (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) : Prop :=
  ∀ i ∈ S, ∃ x : Space3, inner ℝ (u i) x = h i ∧ ∀ k ∈ S, k ≠ i → inner ℝ (u k) x < h k

def polytopeHessian (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then
    ∑ k ∈ S.erase i, Metric.diam (polyFacet S u h i ∩ polyFacet S u h k) /
      √(1 - inner ℝ (u i) (u k) ^ 2) * inner ℝ (u i) (u k)
  else
    -(Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) / √(1 - inner ℝ (u i) (u j) ^ 2))

lemma polytopeHessian_symm (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i j : ι) :
    polytopeHessian S u h i j = polytopeHessian S u h j i := by
  unfold polytopeHessian
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), Set.inter_comm, real_inner_comm]

lemma polytopeHessian_offdiag_nonpos (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) {i j : ι}
    (hij : i ≠ j) : polytopeHessian S u h i j ≤ 0 := by
  unfold polytopeHessian
  rw [if_neg hij, neg_nonpos]
  exact div_nonneg Metric.diam_nonneg (Real.sqrt_nonneg _)

end

end Polytope
section PolytopeConnected

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

lemma exists_orth_pair (a b : Space3) :
    ∃ n : Space3, n ≠ 0 ∧ inner ℝ n a = 0 ∧ inner ℝ n b = 0 := by
  let f : Space3 →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi (fun i : Fin 2 => (innerₛₗ ℝ (![a, b] i) : Space3 →ₗ[ℝ] ℝ))
  have hlt : Module.finrank ℝ (Fin 2 → ℝ) < Module.finrank ℝ Space3 := by simp
  have hker := LinearMap.ker_ne_bot_of_finrank_lt hlt (f := f)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h0 := congrFun (LinearMap.mem_ker.1 hn) 0
  have h1 := congrFun (LinearMap.mem_ker.1 hn) 1
  simp [f] at h0 h1
  exact ⟨n, hn0, by rw [real_inner_comm]; exact h0, by rw [real_inner_comm]; exact h1⟩

lemma polyK_isClosed (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) : IsClosed (polyK S u h) := by
  have : polyK S u h = ⋂ k ∈ S, {x | inner ℝ (u k) x ≤ h k} := by
    ext x; simp [polyK]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) continuous_const

lemma polyFacet_isClosed (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i : ι) :
    IsClosed (polyFacet S u h i) :=
  (polyK_isClosed S u h).inter (isClosed_eq (by fun_prop) continuous_const)

lemma eventually_affine_ne_zero (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), a + b * t ≠ 0 := by
  rcases hab with ha | hb
  · have : ∀ᶠ t in 𝓝 (0 : ℝ), a + b * t ≠ 0 := by
      have hc : Continuous fun t : ℝ => a + b * t := by fun_prop
      have := hc.continuousAt (x := 0) |>.eventually_ne (by simpa using ha)
      exact this
    exact nhdsWithin_le_nhds this
  · by_cases ha : a = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ha, zero_add]
      exact mul_ne_zero hb ht
    · have : ∀ᶠ t in 𝓝 (0 : ℝ), a + b * t ≠ 0 := by
        have hc : Continuous fun t : ℝ => a + b * t := by fun_prop
        exact hc.continuousAt (x := 0) |>.eventually_ne (by simpa using ha)
      exact nhdsWithin_le_nhds this

lemma exists_interior_point {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hfac : FacetsPresent S u h) {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ c : Space3, ∀ k ∈ S, inner ℝ (u k) c < h k := by
  choose! p hp1 hp2 using hfac
  refine ⟨(S.card : ℝ)⁻¹ • ∑ i ∈ S, p i, fun k hk => ?_⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  rw [inner_smul_right, inner_sum]
  have hlt : ∑ i ∈ S, inner ℝ (u k) (p i) < ∑ i ∈ S, h k := by
    apply Finset.sum_lt_sum
    · intro i hi
      by_cases hik : k = i
      · subst hik; rw [hp1 k hi]
      · exact (hp2 i hi k hk hik).le
    · obtain ⟨i, hi, hik⟩ : ∃ i ∈ S, k ≠ i := by
        by_cases hka : k = a
        · exact ⟨b, hb, by rw [hka]; exact hab⟩
        · exact ⟨a, ha, hka⟩
      exact ⟨i, hi, hp2 i hi k hk hik⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  calc (S.card : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ (u k) (p i) < (S.card : ℝ)⁻¹ * (S.card * h k) :=
        mul_lt_mul_of_pos_left hlt (inv_pos.2 hcard)
    _ = h k := by field_simp

section Gauge

variable {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}

def gaugeP (S : Finset ι) (hS : S.Nonempty) (u : ι → Space3) (h : ι → ℝ) (c d : Space3) : ℝ :=
  S.sup' hS (fun k => inner ℝ (u k) d / (h k - inner ℝ (u k) c))

def radP (S : Finset ι) (hS : S.Nonempty) (u : ι → Space3) (h : ι → ℝ) (c d : Space3) :
    Space3 :=
  c + (gaugeP S hS u h c d)⁻¹ • d

variable (hS : S.Nonempty) {c : Space3} (hc : ∀ k ∈ S, inner ℝ (u k) c < h k)
include hc

omit hc in
lemma gaugeP_continuous : Continuous (gaugeP S hS u h c) :=
  Continuous.finset_sup'_apply hS fun k _ => by fun_prop

lemma inner_le_gaugeP {k : ι} (hk : k ∈ S) (d : Space3) :
    inner ℝ (u k) d ≤ gaugeP S hS u h c d * (h k - inner ℝ (u k) c) := by
  have h1 := Finset.le_sup' (fun k => inner ℝ (u k) d / (h k - inner ℝ (u k) c)) hk
  rw [← div_le_iff₀ (sub_pos.2 (hc k hk))]
  exact h1

lemma gaugeP_pos (hbdd : Bornology.IsBounded (polyK S u h)) {d : Space3} (hd : d ≠ 0) :
    0 < gaugeP S hS u h c d := by
  by_contra hle
  push Not at hle
  have hall : ∀ k ∈ S, inner ℝ (u k) d ≤ 0 := fun k hk => by
    have := inner_le_gaugeP hS hc hk d
    have := sub_pos.2 (hc k hk)
    nlinarith
  have hmem : ∀ s : ℝ, 0 ≤ s → c + s • d ∈ polyK S u h := fun s hs k hk => by
    rw [inner_add_right, inner_smul_right]
    nlinarith [hall k hk, hc k hk]
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hR0 : ‖c‖ ≤ R := by simpa using hR _ (hmem 0 le_rfl)
  set s := (R + ‖c‖ + 1) / ‖d‖ with hsdef
  have hs0 : 0 ≤ s := div_nonneg (by linarith [norm_nonneg c]) hdn.le
  have h1 := hR _ (hmem s hs0)
  have h2 : ‖s • d‖ ≤ ‖c + s • d‖ + ‖c‖ := by
    calc ‖s • d‖ = ‖(c + s • d) - c‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg hs0, hsdef, div_mul_cancel₀ _ hdn.ne'] at h2
  linarith

lemma radP_mem_polyK (hbdd : Bornology.IsBounded (polyK S u h)) {d : Space3} (hd : d ≠ 0) :
    radP S hS u h c d ∈ polyK S u h := fun k hk => by
  have hg := gaugeP_pos hS hc hbdd hd
  have h1 := inner_le_gaugeP hS hc hk d
  rw [radP, inner_add_right, inner_smul_right]
  have : (gaugeP S hS u h c d)⁻¹ * inner ℝ (u k) d ≤ h k - inner ℝ (u k) c := by
    rw [inv_mul_le_iff₀ hg]; exact h1
  linarith

lemma radP_mem_facet (hbdd : Bornology.IsBounded (polyK S u h)) {d : Space3} (hd : d ≠ 0) :
    ∃ k ∈ S, radP S hS u h c d ∈ polyFacet S u h k := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hS
    (fun k => inner ℝ (u k) d / (h k - inner ℝ (u k) c))
  refine ⟨k, hk, radP_mem_polyK hS hc hbdd hd, ?_⟩
  have hg := gaugeP_pos hS hc hbdd hd
  have hδ := sub_pos.2 (hc k hk)
  have hgk : gaugeP S hS u h c d = inner ℝ (u k) d / (h k - inner ℝ (u k) c) := hkeq
  rw [radP, inner_add_right, inner_smul_right, hgk]
  have hne : inner ℝ (u k) d ≠ 0 := by
    intro h0; rw [hgk, h0, zero_div] at hg; exact lt_irrefl _ hg
  field_simp
  ring

lemma gaugeP_of_mem_facet {i : ι} (hi : i ∈ S) {x : Space3} (hx : x ∈ polyFacet S u h i) :
    gaugeP S hS u h c (x - c) = 1 := by
  apply le_antisymm
  · refine Finset.sup'_le hS _ fun k hk => ?_
    rw [div_le_one (sub_pos.2 (hc k hk)), inner_sub_right]
    linarith [hx.1 k hk]
  · have hδ := sub_pos.2 (hc i hi)
    unfold gaugeP
    refine le_trans ?_ (Finset.le_sup' _ hi)
    simp only [inner_sub_right, hx.2]
    rw [div_self hδ.ne']

lemma radP_of_mem_facet {i : ι} (hi : i ∈ S) {x : Space3} (hx : x ∈ polyFacet S u h i) :
    radP S hS u h c (x - c) = x := by
  rw [radP, gaugeP_of_mem_facet hS hc hi hx, inv_one, one_smul, add_sub_cancel]

end Gauge

lemma exists_generic_facet_point {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} {b : ι}
    (hub : ‖u b‖ = 1) {q₀ : Space3} (hq₀ : inner ℝ (u b) q₀ = h b)
    (hq₀' : ∀ k ∈ S, k ≠ b → inner ℝ (u k) q₀ < h k) {c : Space3} (hcb : inner ℝ (u b) c < h b)
    (N : Finset Space3) (hN : ∀ n ∈ N, n ≠ 0) :
    ∃ q : Space3, inner ℝ (u b) q = h b ∧ (∀ k ∈ S, k ≠ b → inner ℝ (u k) q < h k) ∧
      ∀ n ∈ N, inner ℝ n (q - c) ≠ 0 := by
  have hub2 : inner ℝ (u b) (u b) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hub]; norm_num

  set Pr : Space3 → Space3 := fun v => v - inner ℝ (u b) v • u b with hPr
  have hPr_perp : ∀ v, inner ℝ (u b) (Pr v) = 0 := fun v => by
    simp only [Pr, inner_sub_right, inner_smul_right, hub2, mul_one, sub_self]
  have hPr_symm : ∀ n v, inner ℝ n (Pr v) = inner ℝ (Pr n) v := fun n v => by
    simp only [Pr, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm (u b) n, real_inner_comm v (u b)]
    ring
  set E : Fin 3 → Space3 := fun k => EuclideanSpace.single k 1
  set α : Space3 → ℝ := fun n => inner ℝ n (Pr (E 0))
  set β : Space3 → ℝ := fun n => inner ℝ n (Pr (E 1))
  set γ : Space3 → ℝ := fun n => inner ℝ n (Pr (E 2))
  have hcoef : ∀ n, Pr n ≠ 0 → α n ≠ 0 ∨ β n ≠ 0 ∨ γ n ≠ 0 := by
    intro n hn
    by_contra hcon
    push Not at hcon
    apply hn
    ext k
    have hk : inner ℝ (Pr n) (E k) = 0 := by
      fin_cases k
      · rw [← hPr_symm]; exact hcon.1
      · rw [← hPr_symm]; exact hcon.2.1
      · rw [← hPr_symm]; exact hcon.2.2
    simpa [E, EuclideanSpace.inner_single_right] using hk

  have hs : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ n ∈ N, (α n ≠ 0 ∨ β n ≠ 0) → α n + β n * s ≠ 0 := by
    rw [eventually_all_finset]
    intro n _
    by_cases hab : α n ≠ 0 ∨ β n ≠ 0
    · filter_upwards [eventually_affine_ne_zero _ _ hab] with s hs _ using hs
    · exact Eventually.of_forall fun s h => absurd h hab
  obtain ⟨s, hs⟩ := hs.exists
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ n ∈ N, Pr n ≠ 0 → (α n + β n * s) + γ n * t ≠ 0 := by
    rw [eventually_all_finset]
    intro n hn
    by_cases hP : Pr n ≠ 0
    · have hab : α n + β n * s ≠ 0 ∨ γ n ≠ 0 := by
        by_cases h1 : α n + β n * s ≠ 0
        · exact Or.inl h1
        · right
          rcases hcoef n hP with h2 | h2 | h2
          · exact absurd (hs n hn (Or.inl h2)) h1
          · exact absurd (hs n hn (Or.inr h2)) h1
          · exact h2
      filter_upwards [eventually_affine_ne_zero _ _ hab] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hP
  obtain ⟨t, ht⟩ := ht.exists
  set w : Space3 := Pr (E 0) + s • Pr (E 1) + t • Pr (E 2) with hw
  have hw_perp : inner ℝ (u b) w = 0 := by
    simp only [w, inner_add_right, inner_smul_right, hPr_perp, mul_zero, add_zero]
  have hw_n : ∀ n ∈ N, Pr n ≠ 0 → inner ℝ n w ≠ 0 := by
    intro n hn hP
    have := ht n hn hP
    simp only [w, inner_add_right, inner_smul_right]
    simp only [α, β, γ] at this
    rw [mul_comm s, mul_comm t]
    exact this

  have hε : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∀ n ∈ N, Pr n ≠ 0 → inner ℝ n (q₀ - c) + inner ℝ n w * ε ≠ 0) ∧
      (∀ k ∈ S, k ≠ b → inner ℝ (u k) q₀ + ε * inner ℝ (u k) w < h k) := by
    refine Eventually.and ?_ ?_
    · rw [eventually_all_finset]
      intro n hn
      by_cases hP : Pr n ≠ 0
      · filter_upwards [eventually_affine_ne_zero _ _ (Or.inr (hw_n n hn hP))] with ε hε _
          using hε
      · exact Eventually.of_forall fun ε h => absurd h hP
    · rw [eventually_all_finset]
      intro k hk
      apply nhdsWithin_le_nhds
      by_cases hkb : k = b
      · exact Eventually.of_forall fun ε h => absurd hkb h
      · have hc : Continuous fun ε : ℝ => inner ℝ (u k) q₀ + ε * inner ℝ (u k) w := by fun_prop
        have := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by
          simpa using hq₀' k hk hkb))
        filter_upwards [this] with ε hε _ using hε
  obtain ⟨ε, hε1, hε2⟩ := hε.exists
  refine ⟨q₀ + ε • w, ?_, ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right, hw_perp, mul_zero, add_zero, hq₀]
  · intro k hk hkb
    rw [inner_add_right, inner_smul_right]
    exact hε2 k hk hkb
  · intro n hn
    by_cases hP : Pr n ≠ 0
    · have := hε1 n hn hP
      rw [show q₀ + ε • w - c = (q₀ - c) + ε • w by abel, inner_add_right, inner_smul_right,
        mul_comm]
      exact this
    · push Not at hP

      have hn' : n = inner ℝ (u b) n • u b := by
        have : n - inner ℝ (u b) n • u b = 0 := hP
        exact sub_eq_zero.1 this
      have hcoef0 : inner ℝ (u b) n ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hn'
        exact hN n hn hn'
      rw [hn', inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_add_right,
        inner_smul_right, hw_perp, mul_zero, add_zero, hq₀]
      exact mul_ne_zero hcoef0 (sub_pos.2 hcb).ne'

theorem polytopeHessian_connected_aux {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ polytopeHessian S u h i j < 0 := by
  intro U hUS hU hU'
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haU⟩ := hU
  have haS := hUS haU
  obtain ⟨b, hbS, hbU⟩ : ∃ b ∈ S, b ∉ U := by
    by_contra hc
    push Not at hc
    exact hU' (Finset.Subset.antisymm hUS hc)
  have hab : a ≠ b := fun e => hbU (e ▸ haU)
  have hSne : S.Nonempty := ⟨a, haS⟩
  obtain ⟨c, hc⟩ := exists_interior_point hfac haS hbS hab
  have hfac' := hfac
  choose! pt hpt1 hpt2 using hfac'
  have hpt_facet : ∀ i ∈ S, pt i ∈ polyFacet S u h i := fun i hi =>
    ⟨fun k hk => by
      by_cases hki : k = i
      · subst hki; exact (hpt1 k hi).le
      · exact (hpt2 i hi k hk hki).le, hpt1 i hi⟩

  have hsub : ∀ i ∈ U, ∀ j ∈ S, j ∉ U →
      (polyFacet S u h i ∩ polyFacet S u h j).Subsingleton := by
    intro i hi j hj hjU
    have hiS := hUS hi
    have hij : i ≠ j := fun e => hjU (e ▸ hi)
    have heq : polytopeHessian S u h i j = 0 :=
      le_antisymm (polytopeHessian_offdiag_nonpos S u h hij) (hcon i hi j hj hjU)
    unfold polytopeHessian at heq
    rw [if_neg hij, neg_eq_zero, div_eq_zero_iff] at heq
    rcases heq with hd | hs
    · intro x hx y hy
      have hbdd' : Bornology.IsBounded (polyFacet S u h i ∩ polyFacet S u h j) :=
        hbdd.subset fun z hz => hz.1.1
      have := Metric.dist_le_diam_of_mem hbdd' hx hy
      rw [hd] at this
      exact dist_le_zero.1 this
    · intro x hx y _
      exfalso
      rw [Real.sqrt_eq_zero'] at hs
      set cc := inner ℝ (u i) (u j) with hcc
      have hnorm : ‖u j - cc • u i‖ ^ 2 = 1 - cc ^ 2 := by
        rw [@norm_sub_sq_real, norm_smul, inner_smul_right, hu j hj, hu i hiS, real_inner_comm,
          ← hcc, Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have hzero : u j - cc • u i = 0 := by
        have : ‖u j - cc • u i‖ ^ 2 ≤ 0 := by rw [hnorm]; linarith
        exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
          (le_antisymm this (sq_nonneg _)))
      have hujc : u j = cc • u i := sub_eq_zero.1 hzero
      have e1 : h j = cc * h i := by
        rw [← hx.2.2, hujc, inner_smul_left, RCLike.conj_to_real, hx.1.2]
      have e2 := hpt2 i hiS j hj (Ne.symm hij)
      rw [hujc, inner_smul_left, RCLike.conj_to_real, hpt1 i hiS] at e2
      linarith

  set P : Set Space3 := ⋃ i ∈ U, ⋃ j ∈ S \ U, (polyFacet S u h i ∩ polyFacet S u h j) with hPdef
  have hPfin : P.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet U) fun i hi => ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun j hj => ?_
    have hj' := Finset.mem_sdiff.1 hj
    exact (hsub i hi j hj'.1 hj'.2).finite

  set p := pt a with hp
  have hpF : p ∈ polyFacet S u h a := hpt_facet a haS
  have hpc : p - c ≠ 0 := by
    intro h0
    have : p = c := sub_eq_zero.1 h0
    have := hc a haS
    rw [← ‹p = c›, hp, hpt1 a haS] at this
    exact lt_irrefl _ this
  set nrm : Space3 → Space3 := fun x => Classical.choose (exists_orth_pair (p - c) (x - c))
  have hnrm : ∀ x, nrm x ≠ 0 ∧ inner ℝ (nrm x) (p - c) = 0 ∧ inner ℝ (nrm x) (x - c) = 0 :=
    fun x => Classical.choose_spec (exists_orth_pair (p - c) (x - c))
  set N : Finset Space3 := insert (nrm p) (hPfin.toFinset.image nrm)
  have hN : ∀ n ∈ N, n ≠ 0 := by
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (hnrm p).1
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hn
      exact (hnrm x).1
  obtain ⟨q, hqb, hqk, hqN⟩ := exists_generic_facet_point (S := S) (hu b hbS) (hpt1 b hbS)
    (hpt2 b hbS) (hc b hbS) N hN
  have hqF : q ∈ polyFacet S u h b :=
    ⟨fun k hk => by
      by_cases hkb : k = b
      · subst hkb; exact hqb.le
      · exact (hqk k hk hkb).le, hqb⟩
  have hq_star : inner ℝ (nrm p) (q - c) ≠ 0 := hqN _ (Finset.mem_insert_self _ _)
  have hq_P : ∀ x ∈ P, inner ℝ (nrm x) (q - c) ≠ 0 := fun x hx =>
    hqN _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, hPfin.mem_toFinset.2 hx, rfl⟩))

  set d : ℝ → Space3 := fun t => (1 - t) • (p - c) + t • (q - c) with hd
  have hd0 : d 0 = p - c := by simp [d]
  have hd1 : d 1 = q - c := by simp [d]
  have hdne : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≠ 0 := by
    intro t ht h0
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; rw [hd0] at h0; exact hpc h0
    · have : inner ℝ (nrm p) (d t) = t * inner ℝ (nrm p) (q - c) := by
        simp only [d, inner_add_right, inner_smul_right, (hnrm p).2.1, mul_zero, zero_add]
      rw [h0, inner_zero_right] at this
      exact mul_ne_zero h.ne' hq_star this.symm
  set γ : ℝ → Space3 := fun t => radP S hSne u h c (d t) with hγ
  have hγ0 : γ 0 = p := by
    simp only [γ, hd0]; exact radP_of_mem_facet hSne hc haS hpF
  have hγ1 : γ 1 = q := by
    simp only [γ, hd1]; exact radP_of_mem_facet hSne hc hbS hqF
  have hγcont : ContinuousOn γ (Set.Icc 0 1) := by
    have hdc : Continuous d := by fun_prop
    have hgc : ContinuousOn (fun t => gaugeP S hSne u h c (d t)) (Set.Icc 0 1) :=
      ((gaugeP_continuous hSne).comp hdc).continuousOn
    have hginv : ContinuousOn (fun t => (gaugeP S hSne u h c (d t))⁻¹) (Set.Icc 0 1) :=
      hgc.inv₀ fun t ht => (gaugeP_pos hSne hc hbdd (hdne t ht)).ne'
    exact continuousOn_const.add (hginv.smul hdc.continuousOn)

  have havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ P := by
    intro t ht hP
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      rw [hγ0] at hP
      simp only [P, Set.mem_iUnion, Finset.mem_sdiff] at hP
      obtain ⟨i, hi, j, ⟨hjS, hjU⟩, hpi, hpj⟩ := hP
      have hij : i ≠ j := fun e => hjU (e ▸ hi)
      by_cases hia : i = a
      · subst hia
        have := hpt2 i haS j hjS (Ne.symm hij)
        rw [hpj.2] at this
        exact lt_irrefl _ this
      · have := hpt2 a haS i (hUS hi) hia
        rw [hpi.2] at this
        exact lt_irrefl _ this
    · set y := γ t
      have hg := gaugeP_pos hSne hc hbdd (hdne t ht)
      have hy : d t = gaugeP S hSne u h c (d t) • (y - c) := by
        simp only [y, γ, radP, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
      have : inner ℝ (nrm y) (d t) = t * inner ℝ (nrm y) (q - c) := by
        simp only [d, inner_add_right, inner_smul_right, (hnrm y).2.1, mul_zero, zero_add]
      rw [hy, inner_smul_right, (hnrm y).2.2, mul_zero] at this
      exact mul_ne_zero hpos.ne' (hq_P y hP) this.symm

  set A : Set Space3 := ⋃ i ∈ U, polyFacet S u h i
  set B : Set Space3 := ⋃ j ∈ S \ U, polyFacet S u h j
  have hA : IsClosed A := isClosed_biUnion_finset fun i _ => polyFacet_isClosed S u h i
  have hB : IsClosed B := isClosed_biUnion_finset fun j _ => polyFacet_isClosed S u h j
  have hT1 := hγcont.preimage_isClosed_of_isClosed isClosed_Icc hA
  have hT2 := hγcont.preimage_isClosed_of_isClosed isClosed_Icc hB
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ (Set.Icc 0 1 ∩ γ ⁻¹' A) ∪ (Set.Icc 0 1 ∩ γ ⁻¹' B) := by
    intro t ht
    obtain ⟨k, hk, hkF⟩ := radP_mem_facet hSne hc hbdd (hdne t ht)
    by_cases hkU : k ∈ U
    · exact Or.inl ⟨ht, Set.mem_biUnion hkU hkF⟩
    · exact Or.inr ⟨ht, Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hk, hkU⟩) hkF⟩
  have h0 : (Set.Icc (0 : ℝ) 1 ∩ (Set.Icc 0 1 ∩ γ ⁻¹' A)).Nonempty :=
    ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by
      simp only [Set.mem_preimage, hγ0]; exact Set.mem_biUnion haU hpF⟩
  have h1 : (Set.Icc (0 : ℝ) 1 ∩ (Set.Icc 0 1 ∩ γ ⁻¹' B)).Nonempty :=
    ⟨1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by
      simp only [Set.mem_preimage, hγ1]
      exact Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hbS, hbU⟩) hqF⟩
  obtain ⟨t, ht, ⟨-, htA⟩, ⟨-, htB⟩⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hT1 hT2 hcover h0 h1
  apply havoid t ht
  simp only [Set.mem_preimage, A, B, Set.mem_iUnion] at htA htB
  obtain ⟨i, hi, hti⟩ := htA
  obtain ⟨j, hj, htj⟩ := htB
  exact Set.mem_biUnion hi (Set.mem_biUnion hj ⟨hti, htj⟩)

end

end PolytopeConnected
section MixedVolume

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

variable {ι : Type*}

def vol3 (x y z : Space3) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

lemma vol3_cyc (x y z : Space3) : vol3 y z x = vol3 x y z := by
  unfold vol3; ring

def linkSupport (u : ι → Space3) (nbr : ι → ℕ → ι) (i : ι) (f : ι → ℝ) (m : ℕ) : ℝ :=
  (f (nbr i m) - inner ℝ (u i) (u (nbr i m)) * f i) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2)

def cornerTerm (cij cik cjk ai bi bj bk ci cj ck : ℝ) : ℝ :=
  ai * ((bj - cij * bi) * (ck - cik * ci) + (cj - cij * ci) * (bk - cik * bi) -
    (cjk - cij * cik) * ((bj - cij * bi) * (cj - cij * ci) / (1 - cij ^ 2) +
      (bk - cik * bi) * (ck - cik * ci) / (1 - cik ^ 2)))

lemma cornerTerm_cyc_symm (c12 c13 c23 a1 a2 a3 b1 b2 b3 x1 x2 x3 : ℝ)
    (h12 : 1 - c12 ^ 2 ≠ 0) (h13 : 1 - c13 ^ 2 ≠ 0) (h23 : 1 - c23 ^ 2 ≠ 0) :
    cornerTerm c12 c13 c23 a1 b1 b2 b3 x1 x2 x3 + cornerTerm c23 c12 c13 a2 b2 b3 b1 x2 x3 x1 +
        cornerTerm c13 c23 c12 a3 b3 b1 b2 x3 x1 x2 =
      cornerTerm c12 c13 c23 b1 a1 a2 a3 x1 x2 x3 + cornerTerm c23 c12 c13 b2 a2 a3 a1 x2 x3 x1 +
        cornerTerm c13 c23 c12 b3 a3 a1 a2 x3 x1 x2 := by
  unfold cornerTerm
  field_simp
  ring

lemma edgeBilin_link {θ cij cik cjk sij sik V bi bj bk ci cj ck : ℝ}
    (hsij : sij ^ 2 = 1 - cij ^ 2) (hsik : sik ^ 2 = 1 - cik ^ 2)
    (hsij0 : sij ≠ 0) (hsik0 : sik ≠ 0) (hsin0 : sin θ ≠ 0)
    (hsin : sin θ * (sij * sik) = V) (hcos : cos θ * (sij * sik) = cjk - cij * cik) :
    edgeBilin θ ((bj - cij * bi) / sij) ((bk - cik * bi) / sik) ((cj - cij * ci) / sij)
        ((ck - cik * ci) / sik) =
      cornerTerm cij cik cjk 1 bi bj bk ci cj ck / V := by
  have hV : V ≠ 0 := by rw [← hsin]; exact mul_ne_zero hsin0 (mul_ne_zero hsij0 hsik0)
  have h1 : 1 - cij ^ 2 ≠ 0 := by rw [← hsij]; exact pow_ne_zero 2 hsij0
  have h2 : 1 - cik ^ 2 ≠ 0 := by rw [← hsik]; exact pow_ne_zero 2 hsik0
  have hcos' : cos θ = (cjk - cij * cik) / (sij * sik) := by
    rw [eq_div_iff (mul_ne_zero hsij0 hsik0)]; exact hcos
  have hsin' : sin θ = V / (sij * sik) := by
    rw [eq_div_iff (mul_ne_zero hsij0 hsik0)]; exact hsin
  unfold edgeBilin cornerTerm
  rw [hcos', hsin']
  rw [← hsij, ← hsik]
  field_simp

structure LinkData (S : Finset ι) (u : ι → Space3) (k : ι → ℕ) (nbr : ι → ℕ → ι)
    (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)) : Prop where

  nondeg : ∀ i ∈ S, ∀ m < k i, inner ℝ (u i) (u (nbr i m)) ^ 2 < 1

  sin_ne : ∀ i ∈ S, ∀ m < k i, sin (θ i m) ≠ 0

  sin_eq : ∀ i ∈ S, ∀ m < k i,
    sin (θ i m) * (√(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) *
      √(1 - inner ℝ (u i) (u (nbr i ((m + 1) % k i))) ^ 2)) =
      vol3 (u i) (u (nbr i m)) (u (nbr i ((m + 1) % k i)))

  cos_eq : ∀ i ∈ S, ∀ m < k i,
    cos (θ i m) * (√(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) *
      √(1 - inner ℝ (u i) (u (nbr i ((m + 1) % k i))) ^ 2)) =
      inner ℝ (u (nbr i m)) (u (nbr i ((m + 1) % k i))) -
        inner ℝ (u i) (u (nbr i m)) * inner ℝ (u i) (u (nbr i ((m + 1) % k i)))

  tri_nondeg : ∀ t ∈ T, inner ℝ (u t.1) (u t.2.1) ^ 2 < 1 ∧ inner ℝ (u t.1) (u t.2.2) ^ 2 < 1 ∧
    inner ℝ (u t.2.1) (u t.2.2) ^ 2 < 1

  flags : ∀ F : ι → ι → ι → ℝ,
    ∑ i ∈ S, ∑ m ∈ range (k i), F i (nbr i m) (nbr i ((m + 1) % k i)) =
      ∑ t ∈ T, (F t.1 t.2.1 t.2.2 + F t.2.1 t.2.2 t.1 + F t.2.2 t.1 t.2.1)

def flagForm (u : ι → Space3) (a b c : ι → ℝ) (i j j' : ι) : ℝ :=
  cornerTerm (inner ℝ (u i) (u j)) (inner ℝ (u i) (u j')) (inner ℝ (u j) (u j'))
    (a i) (b i) (b j) (b j') (c i) (c j) (c j') / vol3 (u i) (u j) (u j')

lemma linkMixed_eq_flags {S : Finset ι} {u : ι → Space3} {k : ι → ℕ} {nbr : ι → ℕ → ι}
    {θ : ι → ℕ → ℝ} {T : Finset (ι × ι × ι)}
    (hL : LinkData S u k nbr θ T) (a b c : ι → ℝ) :
    ∑ i ∈ S, a i * polyBilin (k i) (θ i) (linkSupport u nbr i b) (linkSupport u nbr i c) =
      ∑ i ∈ S, ∑ m ∈ range (k i), flagForm u a b c i (nbr i m) (nbr i ((m + 1) % k i)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold polyBilin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  have hk : 0 < k i := by omega
  have hm1 : (m + 1) % k i < k i := Nat.mod_lt _ hk
  have hnd := hL.nondeg i hi m hm'
  have hnd' := hL.nondeg i hi _ hm1
  have hs : ∀ x : ℝ, x ^ 2 < 1 → √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 ∧ √(1 - x ^ 2) ≠ 0 := fun x hx =>
    ⟨Real.sq_sqrt (by linarith), (Real.sqrt_pos.2 (by linarith)).ne'⟩
  obtain ⟨hs1, hs1'⟩ := hs _ hnd
  obtain ⟨hs2, hs2'⟩ := hs _ hnd'
  unfold linkSupport flagForm
  rw [edgeBilin_link hs1 hs2 hs1' hs2' (hL.sin_ne i hi m hm') (hL.sin_eq i hi m hm')
    (hL.cos_eq i hi m hm')]
  unfold cornerTerm
  ring

theorem linkMixed_symm {S : Finset ι} {u : ι → Space3} {k : ι → ℕ} {nbr : ι → ℕ → ι}
    {θ : ι → ℕ → ℝ} {T : Finset (ι × ι × ι)}
    (hL : LinkData S u k nbr θ T) (a b c : ι → ℝ) :
    ∑ i ∈ S, a i * polyBilin (k i) (θ i) (linkSupport u nbr i b) (linkSupport u nbr i c) =
      ∑ i ∈ S, b i * polyBilin (k i) (θ i) (linkSupport u nbr i a) (linkSupport u nbr i c) := by
  rw [linkMixed_eq_flags hL, linkMixed_eq_flags hL, hL.flags, hL.flags]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨p, q, r⟩ := t
  obtain ⟨h1, h2, h3⟩ := hL.tri_nondeg _ ht
  simp only at h1 h2 h3 ⊢
  unfold flagForm
  have e1 : vol3 (u q) (u r) (u p) = vol3 (u p) (u q) (u r) := vol3_cyc _ _ _
  have e2 : vol3 (u r) (u p) (u q) = vol3 (u p) (u q) (u r) := by unfold vol3; ring
  rw [e1, e2]
  rw [real_inner_comm (u p) (u q), real_inner_comm (u p) (u r), real_inner_comm (u q) (u r)]
  rw [← add_div, ← add_div, ← add_div, ← add_div]
  congr 1
  exact cornerTerm_cyc_symm _ _ _ _ _ _ _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)

theorem facetForms_sym_of_row {S : Finset ι} {u : ι → Space3} {k : ι → ℕ} {nbr : ι → ℕ → ι}
    {θ : ι → ℕ → ℝ} {T : Finset (ι × ι × ι)}
    (hL : LinkData S u k nbr θ T) (M : ι → ι → ℝ) (h : ι → ℝ)
    (hrow : ∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, M i j * f j =
      polyBilin (k i) (θ i) (linkSupport u nbr i h) (linkSupport u nbr i f))
    (f : ι → ℝ) :
    -quadForm S M f = ∑ i ∈ S, h i * polyForm (k i) (θ i) (linkSupport u nbr i f) := by
  have e1 : -quadForm S M f = ∑ i ∈ S, f i * (-∑ j ∈ S, M i j * f j) := by
    unfold quadForm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1]
  rw [Finset.sum_congr rfl fun i hi => by rw [hrow f i hi], linkMixed_symm hL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyBilin_self]

end

end MixedVolume
section FacetLinks

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

variable {ι : Type*}

def edgeLen (k : ℕ) (θ p : ℕ → ℝ) (m : ℕ) : ℝ :=
  (p ((m + k - 1) % k) - p m * cos (θ ((m + k - 1) % k))) / sin (θ ((m + k - 1) % k)) +
    (p ((m + 1) % k) - p m * cos (θ m)) / sin (θ m)

theorem polyBilin_eq_sum_edgeLen (k : ℕ) (θ p g : ℕ → ℝ) :
    polyBilin k θ p g = ∑ m ∈ range k, edgeLen k θ p m * g m := by
  set A : ℕ → ℝ := fun m => p ((m + 1) % k) / sin (θ m) - cos (θ m) / sin (θ m) * p m
  set B : ℕ → ℝ := fun m => p m / sin (θ m) - cos (θ m) / sin (θ m) * p ((m + 1) % k)
  have e1 : polyBilin k θ p g =
      ∑ m ∈ range k, A m * g m + ∑ m ∈ range k, B m * g ((m + 1) % k) := by
    unfold polyBilin edgeBilin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [A, B]
    ring
  have e2 : ∑ m ∈ range k, B m * g ((m + 1) % k) =
      ∑ m ∈ range k, B ((m + k - 1) % k) * g m := by
    rw [← sum_range_succ_mod k (fun m => B ((m + k - 1) % k) * g m)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    congr 2
    rcases Nat.lt_or_ge (m + 1) k with h | h
    · rw [Nat.mod_eq_of_lt h, show m + 1 + k - 1 = m + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm']
    · have : m + 1 = k := by omega
      rw [this, Nat.mod_self, show 0 + k - 1 = m by omega, Nat.mod_eq_of_lt hm']
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  have hk : 0 < k := by omega
  have hidx : ((m + k - 1) % k + 1) % k = m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (show k - 1 < k by omega),
        Nat.sub_add_cancel hk,
        Nat.mod_self]
    · rw [show m + k - 1 = (m - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : m - 1 < k), Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hm']
  simp only [A, B, edgeLen, hidx]
  ring

theorem polytopeHessian_row (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) {i : ι} (hi : i ∈ S)
    (f : ι → ℝ) :
    -∑ j ∈ S, polytopeHessian S u h i j * f j =
      ∑ j ∈ S.erase i, Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) *
        ((f j - inner ℝ (u i) (u j) * f i) / √(1 - inner ℝ (u i) (u j) ^ 2)) := by
  rw [← Finset.add_sum_erase S _ hi]
  unfold polytopeHessian
  rw [if_pos rfl, Finset.sum_mul, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  ring

theorem facetRow_of_edges {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} {k : ι → ℕ}
    {nbr : ι → ℕ → ι} {θ : ι → ℕ → ℝ} (h' : ι → ℝ) {i : ι} (hi : i ∈ S)
    (hmem : ∀ m < k i, nbr i m ∈ S.erase i)
    (hinj : ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m')
    (hlen : ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
      Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m)))
    (hzero : ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
      Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0)
    (f : ι → ℝ) :
    -∑ j ∈ S, polytopeHessian S u h i j * f j =
      polyBilin (k i) (θ i) (linkSupport u nbr i h') (linkSupport u nbr i f) := by
  rw [polytopeHessian_row S u h hi, polyBilin_eq_sum_edgeLen]
  set I := (range (k i)).image (nbr i)
  have hI : I ⊆ S.erase i := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
    exact hmem m (Finset.mem_range.1 hm)
  rw [← Finset.sum_subset hI ?_]
  · rw [Finset.sum_image fun m hm m' hm' e =>
      hinj m (Finset.mem_range.1 hm) m' (Finset.mem_range.1 hm') e]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hlen m (Finset.mem_range.1 hm)]
    rfl
  · intro j hj hjI
    rw [hzero j hj fun m hm e => hjI (Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, e⟩),
      zero_mul]

end

end FacetLinks
section SimplicialFan

open scoped BigOperators

noncomputable section

open Classical

variable {ι : Type*}

def finCone (v : ι → Space3) (τ : Finset ι) : Set Space3 :=
  {z | ∃ c : ι → ℝ, (∀ i ∈ τ, 0 ≤ c i) ∧ z = ∑ i ∈ τ, c i • v i}

structure IsSimplicialFan (S : Finset ι) (v : ι → Space3) (T : Finset (Finset ι)) : Prop where
  subset : ∀ τ ∈ T, τ ⊆ S
  card : ∀ τ ∈ T, τ.card = 3
  indep : ∀ τ ∈ T, LinearIndependent ℝ (fun i : τ => v i)
  complete : ∀ z : Space3, ∃ τ ∈ T, z ∈ finCone v τ
  inter : ∀ τ ∈ T, ∀ τ' ∈ T, finCone v τ ∩ finCone v τ' = finCone v (τ ∩ τ')

def FanEdge (T : Finset (Finset ι)) (i j : ι) : Prop :=
  i ≠ j ∧ ∃ τ ∈ T, i ∈ τ ∧ j ∈ τ

lemma finCone_smul (v : ι → Space3) (r : ι → ℝ) (τ : Finset ι) (hr : ∀ i ∈ τ, 0 < r i) :
    finCone (fun i => r i • v i) τ = finCone v τ := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c i * r i, fun i hi => mul_nonneg (hc i hi) (hr i hi).le, ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c i / r i, fun i hi => div_nonneg (hc i hi) (hr i hi).le, ?_⟩
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [smul_smul]
    rw [div_mul_cancel₀ _ (hr i hi).ne']

lemma IsSimplicialFan.smul {S : Finset ι} {v : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S v T) (r : ι → ℝ) (hr : ∀ i ∈ S, 0 < r i) :
    IsSimplicialFan S (fun i => r i • v i) T where
  subset := hfan.subset
  card := hfan.card
  indep := by
    intro τ hτ
    have hli := hfan.indep τ hτ
    have := hli.units_smul (fun i : τ => Units.mk0 (r i) (hr i (hfan.subset τ hτ i.2)).ne')
    convert this using 1
    funext i
    rfl
  complete := by
    intro z
    obtain ⟨τ, hτ, hz⟩ := hfan.complete z
    refine ⟨τ, hτ, ?_⟩
    rwa [finCone_smul v r τ fun i hi => hr i (hfan.subset τ hτ hi)]
  inter := by
    intro τ hτ τ' hτ'
    rw [finCone_smul v r τ fun i hi => hr i (hfan.subset τ hτ hi),
      finCone_smul v r τ' fun i hi => hr i (hfan.subset τ' hτ' hi),
      finCone_smul v r (τ ∩ τ') fun i hi =>
        hr i (hfan.subset τ hτ (Finset.mem_inter.1 hi).1)]
    exact hfan.inter τ hτ τ' hτ'

end

end SimplicialFan
section FanGeometry

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

lemma eq_zero_of_inner_three {a b c d : Space3} (hind : LinearIndependent ℝ ![a, b, c])
    (ha : inner ℝ a d = 0) (hb : inner ℝ b d = 0) (hc : inner ℝ c d = 0) : d = 0 := by
  have hspan := hind.span_eq_top_of_card_eq_finrank (by simp)
  have hd : d ∈ (Submodule.span ℝ (Set.range ![a, b, c]))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;> simp [real_inner_comm, ha, hb, hc]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro r x _ hx; rw [inner_smul_right, hx, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot] at hd
  simpa using hd

lemma indep_pair_normal {a b n : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b ^ 2 < 1) (hn : n ≠ 0) (hna : inner ℝ a n = 0) (hnb : inner ℝ b n = 0) :
    LinearIndependent ℝ ![a, b, n] := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw
  have haa : inner ℝ a a = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.2 hn
  have e1 := congrArg (fun v => inner ℝ a v) hw
  have e2 := congrArg (fun v => inner ℝ b v) hw
  have e3 := congrArg (fun v => inner ℝ n v) hw
  simp only [inner_add_right, inner_smul_right, inner_zero_right] at e1 e2 e3
  rw [real_inner_comm a b] at e2
  rw [real_inner_comm a n, real_inner_comm b n] at e3
  rw [haa, hna] at e1
  rw [hbb, hnb] at e2
  rw [hna, hnb] at e3
  have h2 : w 2 = 0 := by
    have : w 2 * inner ℝ n n = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [h2] at e1 e2
  set c := inner ℝ a b
  have h0 : w 0 * (1 - c ^ 2) = 0 := by linear_combination e1 - c * e2
  have h0' : w 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exfalso; linarith
  have h1 : w 1 = 0 := by rw [h0'] at e2; linarith
  intro i; fin_cases i <;> simp [h0', h1, h2]

lemma eq_smul_normal {a b n d : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b ^ 2 < 1) (hn : n ≠ 0) (hna : inner ℝ a n = 0) (hnb : inner ℝ b n = 0)
    (hda : inner ℝ a d = 0) (hdb : inner ℝ b d = 0) :
    d = (inner ℝ d n / ‖n‖ ^ 2) • n := by
  have hind := indep_pair_normal ha hb hab hn hna hnb
  have hn2 : ‖n‖ ^ 2 ≠ 0 := by positivity
  have := eq_zero_of_inner_three hind (d := d - (inner ℝ d n / ‖n‖ ^ 2) • n)
    (by rw [inner_sub_right, inner_smul_right, hda, hna]; ring)
    (by rw [inner_sub_right, inner_smul_right, hdb, hnb]; ring)
    (by rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
        field_simp; ring)
  exact sub_eq_zero.1 this

lemma eq_comb_of_inner_normal {a b n v : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b ^ 2 < 1) (hn : n ≠ 0) (hna : inner ℝ a n = 0) (hnb : inner ℝ b n = 0)
    (hv : inner ℝ v n = 0) : ∃ α β : ℝ, v = α • a + β • b := by
  have hind := indep_pair_normal ha hb hab hn hna hnb
  set c := inner ℝ a b with hc
  have hd : (1 - c ^ 2) ≠ 0 := by nlinarith
  have haa : inner ℝ a a = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hna' : inner ℝ n a = 0 := by rw [real_inner_comm]; exact hna
  have hnb' : inner ℝ n b = 0 := by rw [real_inner_comm]; exact hnb
  have hnv : inner ℝ n v = 0 := by rw [real_inner_comm]; exact hv
  refine ⟨(inner ℝ a v - c * inner ℝ b v) / (1 - c ^ 2),
    (inner ℝ b v - c * inner ℝ a v) / (1 - c ^ 2), ?_⟩
  have := eq_zero_of_inner_three hind (d := v - ((inner ℝ a v - c * inner ℝ b v) / (1 - c ^ 2)) • a
      - ((inner ℝ b v - c * inner ℝ a v) / (1 - c ^ 2)) • b)
    (by simp only [inner_sub_right, inner_smul_right, haa, ← hc]; field_simp; ring)
    (by simp only [inner_sub_right, inner_smul_right, hbb, real_inner_comm a b, ← hc]
        field_simp; ring)
    (by simp only [inner_sub_right, inner_smul_right, hna', hnb', hnv]; ring)
  rw [sub_sub, sub_eq_zero] at this
  exact this

lemma add_le_one_of_unit {α β c : ℝ} (hc : c < 1) (hunit : α ^ 2 + β ^ 2 + 2 * α * β * c = 1)
    (hpos : ¬ (0 < α ∧ 0 < β)) : α + β ≤ 1 := by
  by_contra h
  push Not at h
  rcases le_or_gt α 0 with h1 | h1
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 (show (0:ℝ) ≤ β by linarith)]
  · have : β ≤ 0 := by
      by_contra h2; exact hpos ⟨h1, by linarith⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1.le this]

lemma eq_of_add_eq_one_of_unit {α β c : ℝ} (hc : c < 1)
    (hunit : α ^ 2 + β ^ 2 + 2 * α * β * c = 1) (hsum : α + β = 1) :
    (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) := by
  have hab : α * β * (1 - c) = 0 := by nlinarith
  have hab' : α * β = 0 := by
    rcases mul_eq_zero.1 hab with h | h
    · exact h
    · exfalso; linarith
  rcases mul_eq_zero.1 hab' with h | h
  · right; constructor <;> linarith
  · left; constructor <;> linarith

lemma finCone_eq_coneOf (v : ι → Space3) (τ : Finset ι) : finCone v τ = Locking.coneOf v τ := by
  ext z; constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun k => if k ∈ τ then c k else 0, fun k => ?_, ?_⟩
    · by_cases hk : k ∈ τ
      · simp only [hk, if_true]; exact hc k hk
      · simp [hk]
    · exact Finset.sum_congr rfl fun k hk => by simp [hk]
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, fun k _ => hc k, rfl⟩

lemma isClosed_finCone (v : ι → Space3) (τ : Finset ι) : IsClosed (finCone v τ) := by
  rw [finCone_eq_coneOf]; exact Locking.isClosed_coneOf v τ

lemma sum_extend_smul (v : ι → Space3) {B τ : Finset ι} (hB : B ⊆ τ) (c : ι → ℝ) :
    ∑ m ∈ τ, (if m ∈ B then c m else 0) • v m = ∑ m ∈ B, c m • v m := by
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hB]

lemma sum_indicator_smul (v : ι → Space3) {τ : Finset ι} {k : ι} (hk : k ∈ τ) :
    ∑ m ∈ τ, (if m = k then (1 : ℝ) else 0) • v m = v k := by
  simp only [ite_smul, zero_smul, one_smul]
  rw [Finset.sum_ite_eq' τ k, if_pos hk]

variable {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}

lemma IsSimplicialFan.coeff_eq_zero (hfan : IsSimplicialFan S u T) {τ : Finset ι} (hτ : τ ∈ T)
    (c : ι → ℝ) (hc : ∑ k ∈ τ, c k • u k = 0) : ∀ k ∈ τ, c k = 0 := by
  have hli := hfan.indep τ hτ
  rw [Fintype.linearIndependent_iff] at hli
  intro k hk
  have := hli (fun i : τ => c i) (by rw [← hc]; exact Finset.sum_coe_sort τ (fun i => c i • u i))
  exact this ⟨k, hk⟩

lemma IsSimplicialFan.ray_not_mem_finCone (hfan : IsSimplicialFan S u T) {k : ι}
    (hk : ∃ σ ∈ T, k ∈ σ) {τ B : Finset ι} (hτ : τ ∈ T) (hB : B ⊆ τ) (hkB : k ∉ B) :
    u k ∉ finCone u B := by
  rintro ⟨c, hc, hck⟩
  obtain ⟨σ, hσ, hkσ⟩ := hk
  by_cases hkτ : k ∈ τ
  · have := hfan.coeff_eq_zero hτ
      (fun m => (if m ∈ B then c m else 0) - if m = k then 1 else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sum_extend_smul u hB, sum_indicator_smul u hkτ, ← hck, sub_self]) k hkτ
    simp [hkB] at this
  · have h1 : u k ∈ finCone u τ :=
      ⟨fun m => if m ∈ B then c m else 0, fun m _ => by
        by_cases hm : m ∈ B
        · simp only [hm, if_true]; exact hc m hm
        · simp [hm], by rw [sum_extend_smul u hB]; exact hck⟩
    have h2 : u k ∈ finCone u σ :=
      ⟨fun m => if m = k then 1 else 0, fun m _ => by dsimp only; split_ifs <;> norm_num,
        (sum_indicator_smul u hkσ).symm⟩
    have h3 : u k ∈ finCone u (τ ∩ σ) := by
      rw [← hfan.inter τ hτ σ hσ]; exact ⟨h1, h2⟩
    obtain ⟨d, _, hdk⟩ := h3
    have hsub : τ ∩ σ ⊆ σ := Finset.inter_subset_right
    have := hfan.coeff_eq_zero hσ
      (fun m => (if m ∈ τ ∩ σ then d m else 0) - if m = k then 1 else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sum_extend_smul u hsub, sum_indicator_smul u hkσ, ← hdk, sub_self]) k hkσ
    simp [hkτ] at this

lemma IsSimplicialFan.exists_cone_other_side (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) {i j : ι} (hi : i ∈ τ) (hj : j ∈ τ) (hij : i ≠ j) {n : Space3} (hn : n ≠ 0)
    (hni : inner ℝ (u i) n = 0) (hnj : inner ℝ (u j) n = 0) :
    ∃ τ' ∈ T, i ∈ τ' ∧ j ∈ τ' ∧ ∃ b ∈ τ', inner ℝ (u b) n < 0 := by
  set z := u i + u j
  set y : ℕ → Space3 := fun m => z - (1 / ((m : ℝ) + 1)) • n
  choose τf hτf hyf using fun m : ℕ => hfan.complete (y m)
  obtain ⟨⟨τ', hτ'⟩, hinf⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (⟨τf m, hτf m⟩ : T))
  have hfib : ∀ m ∈ (fun m : ℕ => (⟨τf m, hτf m⟩ : T)) ⁻¹' {⟨τ', hτ'⟩}, τf m = τ' := by
    intro m hm
    simpa using hm
  have hlim : Tendsto y atTop (𝓝 z) := by
    have : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := z)).sub (this.smul_const n)
    simpa [y] using this
  have hfreq : ∃ᶠ m in atTop, y m ∈ finCone u τ' := by
    rw [Nat.frequently_atTop_iff_infinite]
    refine (Set.infinite_coe_iff.1 hinf).mono fun m hm => ?_
    have := hyf m
    rwa [hfib m hm] at this
  have hz : z ∈ finCone u τ' := (isClosed_finCone u τ').mem_of_frequently_of_tendsto hfreq hlim
  have hzτ : z ∈ finCone u τ :=
    ⟨fun m => (if m = i then 1 else 0) + if m = j then 1 else 0,
      fun m _ => by dsimp only; split_ifs <;> norm_num, by
        simp only [add_smul, Finset.sum_add_distrib]
        rw [sum_indicator_smul u hi, sum_indicator_smul u hj]⟩
  have hzI : z ∈ finCone u (τ ∩ τ') := by rw [← hfan.inter τ hτ τ' hτ']; exact ⟨hzτ, hz⟩
  obtain ⟨d, _, hdz⟩ := hzI
  have hsub : τ ∩ τ' ⊆ τ := Finset.inter_subset_left
  have hrel : ∀ k ∈ τ, (if k ∈ τ ∩ τ' then d k else 0) -
      ((if k = i then (1:ℝ) else 0) + if k = j then 1 else 0) = 0 := by
    refine hfan.coeff_eq_zero hτ _ ?_
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_extend_smul u hsub, sum_indicator_smul u hi, sum_indicator_smul u hj, ← hdz, sub_self]
  have hiτ' : i ∈ τ' := by
    by_contra h
    have := hrel i hi
    simp [h, hij] at this
  have hjτ' : j ∈ τ' := by
    by_contra h
    have := hrel j hj
    simp [h, hij.symm] at this
  refine ⟨τ', hτ', hiτ', hjτ', ?_⟩
  obtain ⟨m, hm⟩ := (Set.infinite_coe_iff.1 hinf).nonempty
  have hym := hyf m
  rw [hfib m hm] at hym
  obtain ⟨β, hβ, hβy⟩ := hym
  by_contra hcon
  push Not at hcon
  have h1 : inner ℝ (y m) n = -(1 / ((m : ℝ) + 1)) * ‖n‖ ^ 2 := by
    simp only [y, z, inner_sub_left, inner_add_left, inner_smul_left, hni, hnj,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    ring
  have h2 : 0 ≤ inner ℝ (y m) n := by
    rw [hβy, sum_inner]
    exact Finset.sum_nonneg fun v hv => by
      rw [inner_smul_left, RCLike.conj_to_real]; exact mul_nonneg (hβ v hv) (hcon v hv)
  have h3 : 0 < ‖n‖ := norm_pos_iff.2 hn
  have h4 : (0 : ℝ) < 1 / ((m : ℝ) + 1) * ‖n‖ ^ 2 := by positivity
  linarith

end

end FanGeometry

/- From Erdos99Proof/Core02.lean -/
section FanApprox

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

variable {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}

lemma edge_dist_le {ui uj ua ub n p₀ p₁ x y : Space3} {hi hj ha hb t : ℝ}
    (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) (hc : inner ℝ ui uj ^ 2 < 1) (hn : n ≠ 0)
    (hni : inner ℝ ui n = 0) (hnj : inner ℝ uj n = 0)
    (hna : 0 < inner ℝ ua n) (hnb : inner ℝ ub n < 0)
    (hi0 : inner ℝ ui p₀ = hi) (hi1 : inner ℝ ui p₁ = hi)
    (hj0 : inner ℝ uj p₀ = hj) (hj1 : inner ℝ uj p₁ = hj)
    (ha0 : inner ℝ ua p₀ = ha) (ha1 : inner ℝ ua p₁ ≤ ha)
    (hb1 : inner ℝ ub p₁ = hb)
    (hxi : inner ℝ ui x = hi + t) (hxj : inner ℝ uj x = hj + t)
    (hxa : inner ℝ ua x ≤ ha + t) (hxb : inner ℝ ub x ≤ hb + t)
    (hyi : inner ℝ ui y = hi + t) (hyj : inner ℝ uj y = hj + t)
    (hya : inner ℝ ua y ≤ ha + t) (hyb : inner ℝ ub y ≤ hb + t) :
    dist x y ≤ ‖p₀ - p₁‖ + t * (((1 - inner ℝ ua ((1 + inner ℝ ui uj)⁻¹ • (ui + uj))) /
      inner ℝ ua n - (1 - inner ℝ ub ((1 + inner ℝ ui uj)⁻¹ • (ui + uj))) / inner ℝ ub n) * ‖n‖) := by
  set c := inner ℝ ui uj with hcdef
  have hc1 : 1 + c ≠ 0 := by nlinarith
  set e : Space3 := (1 + c)⁻¹ • (ui + uj) with he
  have hui' : inner ℝ ui ui = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
  have huj' : inner ℝ uj uj = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
  have hei : inner ℝ ui e = 1 := by
    rw [he, inner_smul_right, inner_add_right, hui', ← hcdef]; exact inv_mul_cancel₀ hc1
  have hej : inner ℝ uj e = 1 := by
    rw [he, inner_smul_right, inner_add_right, huj', real_inner_comm ui uj, ← hcdef, add_comm c 1]
    exact inv_mul_cancel₀ hc1
  set A := inner ℝ ua n
  set B := inner ℝ ub n
  set Ka := 1 - inner ℝ ua e
  set Kb := 1 - inner ℝ ub e

  have hperp : ∀ d : Space3, inner ℝ ui d = 0 → inner ℝ uj d = 0 →
      d = (inner ℝ d n / ‖n‖ ^ 2) • n := fun d h1 h2 => eq_smul_normal hui huj hc hn hni hnj h1 h2
  have key : ∀ w : Space3, inner ℝ ui w = hi + t → inner ℝ uj w = hj + t →
      inner ℝ ua w ≤ ha + t → inner ℝ ub w ≤ hb + t →
      w - t • e - p₀ = (inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2) • n ∧
      inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2 ≤ t * Ka / A ∧
      inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2 + t * Kb / B ≤ inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2 := by
    intro w hwi hwj hwa hwb
    have hd := hperp (w - t • e - p₀)
      (by rw [inner_sub_right, inner_sub_right, inner_smul_right, hei, hwi, hi0]; ring)
      (by rw [inner_sub_right, inner_sub_right, inner_smul_right, hej, hwj, hj0]; ring)
    have hd1 := hperp (p₁ - p₀) (by rw [inner_sub_right, hi0, hi1, sub_self])
      (by rw [inner_sub_right, hj0, hj1, sub_self])
    refine ⟨hd, ?_, ?_⟩
    · have h1 : inner ℝ ua (w - t • e - p₀) ≤ t * Ka := by
        rw [inner_sub_right, inner_sub_right, inner_smul_right, ha0]; simp only [Ka]; linarith
      rw [hd, inner_smul_right] at h1
      rw [le_div_iff₀ hna]; linarith
    · have h2 : inner ℝ ub (w - t • e - p₀) - inner ℝ ub (p₁ - p₀) ≤ t * Kb := by
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_sub_right]
        simp only [Kb]; linarith
      rw [hd, hd1, inner_smul_right, inner_smul_right] at h2
      have : t * Kb / B ≤ inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2 - inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2 := by
        rw [div_le_iff_of_neg hnb]; linarith
      linarith
  obtain ⟨hx1, hx2, hx3⟩ := key x hxi hxj hxa hxb
  obtain ⟨hy1, hy2, hy3⟩ := key y hyi hyj hya hyb
  set σx := inner ℝ (x - t • e - p₀) n / ‖n‖ ^ 2
  set σy := inner ℝ (y - t • e - p₀) n / ‖n‖ ^ 2
  set ρ := inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2
  have hd1 : p₁ - p₀ = ρ • n := eq_smul_normal hui huj hc hn hni hnj
    (by rw [inner_sub_right, hi0, hi1, sub_self]) (by rw [inner_sub_right, hj0, hj1, sub_self])
  have hρ : ρ ≤ 0 := by
    have : inner ℝ ua (p₁ - p₀) ≤ 0 := by rw [inner_sub_right]; linarith
    rw [hd1, inner_smul_right] at this
    by_contra h; push Not at h; nlinarith
  have hxy : x - y = (σx - σy) • n := by
    rw [sub_smul, ← hx1, ← hy1]; abel
  have hp : ‖p₀ - p₁‖ = -ρ * ‖n‖ := by
    rw [← neg_sub, norm_neg, hd1, norm_smul, Real.norm_eq_abs, abs_of_nonpos hρ]
  rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, hp]
  have hab : |σx - σy| ≤ t * Ka / A - ρ - t * Kb / B := by
    rw [abs_le]; constructor <;> linarith
  have hn0 : 0 ≤ ‖n‖ := norm_nonneg _
  have : t * ((Ka / A - Kb / B) * ‖n‖) = (t * Ka / A - t * Kb / B) * ‖n‖ := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_right hab hn0
  linarith

lemma inner_shiftDir {ui uj : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1)
    (hc : inner ℝ ui uj ^ 2 < 1) :
    inner ℝ ui ((1 + inner ℝ ui uj)⁻¹ • (ui + uj)) = 1 ∧
      inner ℝ uj ((1 + inner ℝ ui uj)⁻¹ • (ui + uj)) = 1 := by
  have hc1 : 1 + inner ℝ ui uj ≠ 0 := by nlinarith
  have hui' : inner ℝ ui ui = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
  have huj' : inner ℝ uj uj = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
  constructor
  · rw [inner_smul_right, inner_add_right, hui']; exact inv_mul_cancel₀ hc1
  · rw [inner_smul_right, inner_add_right, huj', real_inner_comm ui uj, add_comm _ (1:ℝ)]
    exact inv_mul_cancel₀ hc1

lemma edge_point_eventually {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} {i j : ι}
    (hu : ∀ k ∈ S, ‖u k‖ = 1) (hiS : i ∈ S) (hjS : j ∈ S) (hc : inner ℝ (u i) (u j) ^ 2 < 1)
    (hcone : ∀ k ∈ S, k ≠ i → k ≠ j → ∀ α β : ℝ, u k = α • u i + β • u j → ¬ (0 ≤ α ∧ 0 ≤ β))
    {p₀ p₁ : Space3} (hne : p₀ ≠ p₁) (hp₀ : ∀ k ∈ S, inner ℝ (u k) p₀ ≤ h k)
    (hp₁ : ∀ k ∈ S, inner ℝ (u k) p₁ ≤ h k)
    (hi0 : inner ℝ (u i) p₀ = h i) (hi1 : inner ℝ (u i) p₁ = h i)
    (hj0 : inner ℝ (u j) p₀ = h j) (hj1 : inner ℝ (u j) p₁ = h j)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p₀ + lam • (p₁ - p₀) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j)) ∈
      polyFacet S u (fun k => h k + t) i ∩ polyFacet S u (fun k => h k + t) j := by
  set c := inner ℝ (u i) (u j) with hcdef
  set e : Space3 := (1 + c)⁻¹ • (u i + u j) with he
  set w := p₀ + lam • (p₁ - p₀) with hw
  obtain ⟨hei, hej⟩ := inner_shiftDir (hu i hiS) (hu j hjS) hc
  have hwk : ∀ k, inner ℝ (u k) w = (1 - lam) * inner ℝ (u k) p₀ + lam * inner ℝ (u k) p₁ := by
    intro k; rw [hw, inner_add_right, inner_smul_right, inner_sub_right]; ring
  have hc1 : c < 1 := by nlinarith
  have hke : ∀ k ∈ S, inner ℝ (u k) p₀ = h k → inner ℝ (u k) p₁ = h k → inner ℝ (u k) e ≤ 1 := by
    intro k hk hk0 hk1
    by_cases hki : k = i
    · subst hki; exact hei.le
    by_cases hkj : k = j
    · subst hkj; exact hej.le
    obtain ⟨n, hn0, hni, hnj⟩ := exists_orth_pair (u i) (u j)
    rw [real_inner_comm] at hni hnj
    have hd := eq_smul_normal (hu i hiS) (hu j hjS) hc hn0 hni hnj (d := p₁ - p₀)
      (by rw [inner_sub_right, hi0, hi1, sub_self]) (by rw [inner_sub_right, hj0, hj1, sub_self])
    set ρ := inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2
    have hρ : ρ ≠ 0 := by
      intro h0; rw [h0, zero_smul, sub_eq_zero] at hd; exact hne hd.symm
    have hkn : inner ℝ (u k) n = 0 := by
      have : inner ℝ (u k) (p₁ - p₀) = 0 := by rw [inner_sub_right, hk0, hk1, sub_self]
      rw [hd, inner_smul_right] at this
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hρ
      · exact h0
    obtain ⟨α, β, hab⟩ := eq_comb_of_inner_normal (hu i hiS) (hu j hjS) hc hn0 hni hnj hkn
    have hpos := hcone k hk hki hkj α β hab
    have hii : inner ℝ (u i) (u i) = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu i hiS]; norm_num
    have hjj : inner ℝ (u j) (u j) = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu j hjS]; norm_num
    have hunit : α ^ 2 + β ^ 2 + 2 * α * β * c = 1 := by
      have h1 : inner ℝ (u k) (u k) = (1:ℝ) := by
        rw [real_inner_self_eq_norm_sq, hu k hk]; norm_num
      rw [hab] at h1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hii, hjj, real_inner_comm (u i) (u j), ← hcdef] at h1
      linarith
    have hval : inner ℝ (u k) e = α + β := by
      have h1 : inner ℝ (u k) e = α * inner ℝ (u i) e + β * inner ℝ (u j) e := by
        rw [hab, inner_add_left, inner_smul_left, inner_smul_left]; simp
      rw [h1, hei, hej]; ring
    rw [hval]
    exact add_le_one_of_unit hc1 hunit fun h' => hpos ⟨h'.1.le, h'.2.le⟩
  have hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ S, inner ℝ (u k) (w + t • e) ≤ h k + t := by
    rw [Filter.eventually_all_finset]
    intro k hk
    by_cases hlt : inner ℝ (u k) w < h k
    · have hcont : Tendsto (fun t : ℝ => inner ℝ (u k) (w + t • e) - t) (𝓝[>] 0)
          (𝓝 (inner ℝ (u k) w)) := by
        have := ((by fun_prop : Continuous fun t : ℝ => inner ℝ (u k) (w + t • e) - t).tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with t ht
      linarith
    · have h0 := hp₀ k hk
      have h1 := hp₁ k hk
      have hwle : inner ℝ (u k) w ≤ h k := by rw [hwk]; nlinarith
      have heq : inner ℝ (u k) w = h k := le_antisymm hwle (not_lt.1 hlt)
      rw [hwk] at heq
      have hk0 : inner ℝ (u k) p₀ = h k := by nlinarith
      have hk1 : inner ℝ (u k) p₁ = h k := by nlinarith
      have := hke k hk hk0 hk1
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [inner_add_right, inner_smul_right, hwk, hk0, hk1]
      nlinarith
  filter_upwards [hK] with t ht
  refine ⟨⟨ht, ?_⟩, ⟨ht, ?_⟩⟩
  · rw [inner_add_right, inner_smul_right, hwk, hi0, hi1, hei]; ring
  · rw [inner_add_right, inner_smul_right, hwk, hj0, hj1, hej]; ring

lemma sum_single_smul (v : ι → Space3) {τ : Finset ι} {k : ι} (hk : k ∈ τ) (a : ℝ) :
    ∑ m ∈ τ, (if m = k then a else 0) • v m = a • v k := by
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' τ k, if_pos hk]

lemma coeff_unique_pair {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b ^ 2 < 1)
    {α β α' β' : ℝ} (h : α • a + β • b = α' • a + β' • b) : α = α' ∧ β = β' := by
  have haa : inner ℝ a a = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have e1 := congrArg (fun v => inner ℝ a v) h
  have e2 := congrArg (fun v => inner ℝ b v) h
  simp only [inner_add_right, inner_smul_right, haa, hbb, real_inner_comm a b] at e1 e2
  set c := inner ℝ a b
  have h1 : (α - α') * (1 - c ^ 2) = 0 := by linear_combination e1 - c * e2
  have h2 : α = α' := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exfalso; nlinarith
  refine ⟨h2, ?_⟩
  subst h2
  have : (β - β') * (1 - c ^ 2) = 0 := by linear_combination e2 - c * e1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exfalso; nlinarith

lemma IsSimplicialFan.inner_sq_lt_one (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {τ : Finset ι} (hτ : τ ∈ T) {a b : ι} (ha : a ∈ τ) (hb : b ∈ τ) (hab : a ≠ b) :
    inner ℝ (u a) (u b) ^ 2 < 1 := by
  have hua := hu a (hfan.subset τ hτ ha)
  have hub := hu b (hfan.subset τ hτ hb)
  set c := inner ℝ (u a) (u b) with hc
  by_contra hcon
  push Not at hcon
  have hcs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm (u a) (u b)
    rw [hua, hub, one_mul] at this; exact this
  have hc2 : c ^ 2 = 1 := by nlinarith [abs_nonneg c, sq_abs c]
  have hsq : ‖u a - c • u b‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hua, hub, real_inner_comm (u a) (u b), ← hc]
    nlinarith
  have hzero : u a - c • u b = 0 := by
    rw [← norm_eq_zero]; exact (pow_eq_zero_iff two_ne_zero).1 hsq
  have := hfan.coeff_eq_zero hτ (fun m => (if m = a then 1 else 0) - if m = b then c else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sum_single_smul u ha, sum_single_smul u hb, one_smul]; exact hzero) a ha
  simp [hab] at this

lemma IsSimplicialFan.indep_three (hfan : IsSimplicialFan S u T) {p q r : ι}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hτ : ({p, q, r} : Finset ι) ∈ T) :
    LinearIndependent ℝ ![u p, u q, u r] := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw
  have hp : p ∈ ({p, q, r} : Finset ι) := by simp
  have hq : q ∈ ({p, q, r} : Finset ι) := by simp
  have hr : r ∈ ({p, q, r} : Finset ι) := by simp
  have key := hfan.coeff_eq_zero hτ
    (fun m => ((if m = p then w 0 else 0) + (if m = q then w 1 else 0)) +
      if m = r then w 2 else 0) (by
      simp only [add_smul, Finset.sum_add_distrib]
      rw [sum_single_smul u hp, sum_single_smul u hq, sum_single_smul u hr]; exact hw)
  have h0 := key p hp
  have h1 := key q hq
  have h2 := key r hr
  simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm] at h0 h1 h2
  intro m; fin_cases m <;> simp [h0, h1, h2]

lemma single_lt_two {ui uj ua : Space3} {α : ℝ} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1)
    (hua : ‖ua‖ = 1) (hc : inner ℝ ui uj ^ 2 < 1) (hz : ui + uj = α • ua) : α < 2 := by
  have h1 : inner ℝ (ui + uj) (ui + uj) = 2 + 2 * inner ℝ ui uj := by
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hui, huj,
      real_inner_comm ui uj]
    ring
  have h2 : inner ℝ (α • ua) (α • ua) = α ^ 2 := by
    simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hua,
      RCLike.conj_to_real]
    ring
  rw [hz, h2] at h1
  have : inner ℝ ui uj < 1 := by nlinarith
  nlinarith

lemma pair_sum_lt_two {ui uj ua ub n : Space3} {αa αb : ℝ} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1)
    (hua : ‖ua‖ = 1) (hub : ‖ub‖ = 1) (hcij : inner ℝ ui uj ^ 2 < 1)
    (hcab : inner ℝ ua ub ^ 2 < 1) (hn : n ≠ 0) (hni : inner ℝ ui n = 0)
    (hnj : inner ℝ uj n = 0) (hna : inner ℝ ua n = 0) (hnb : inner ℝ ub n = 0)
    (hz : ui + uj = αa • ua + αb • ub)
    (hi : ∀ l m : ℝ, ui = l • ua + m • ub → ¬ (0 < l ∧ 0 < m))
    (hj : ∀ l m : ℝ, uj = l • ua + m • ub → ¬ (0 < l ∧ 0 < m))
    (hne : ¬ ((ui = ua ∧ uj = ub) ∨ (ui = ub ∧ uj = ua))) : αa + αb < 2 := by
  obtain ⟨li, mi, hi'⟩ := eq_comb_of_inner_normal hua hub hcab hn hna hnb hni
  obtain ⟨lj, mj, hj'⟩ := eq_comb_of_inner_normal hua hub hcab hn hna hnb hnj
  set c := inner ℝ ua ub with hc
  have hc1 : c < 1 := by nlinarith
  have haa : inner ℝ ua ua = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hua]; norm_num
  have hbb : inner ℝ ub ub = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hub]; norm_num
  have hunit : ∀ v : Space3, ‖v‖ = 1 → ∀ l m : ℝ, v = l • ua + m • ub →
      l ^ 2 + m ^ 2 + 2 * l * m * c = 1 := by
    intro v hv l m hvlm
    have h1 : inner ℝ v v = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    rw [hvlm] at h1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, haa, hbb, real_inner_comm ua ub, ← hc] at h1
    linarith
  have hui1 := hunit ui hui li mi hi'
  have huj1 := hunit uj huj lj mj hj'
  have hcoef : αa = li + lj ∧ αb = mi + mj := by
    refine coeff_unique_pair hua hub hcab ?_
    rw [← hz, hi', hj']; module
  have si := add_le_one_of_unit hc1 hui1 (hi li mi hi')
  have sj := add_le_one_of_unit hc1 huj1 (hj lj mj hj')
  rw [hcoef.1, hcoef.2]
  by_contra hcon
  have ei : li + mi = 1 := by linarith
  have ej : lj + mj = 1 := by linarith
  have hneq : ui ≠ uj := by
    intro h; rw [h, real_inner_self_eq_norm_sq, huj] at hcij; norm_num at hcij
  rcases eq_of_add_eq_one_of_unit hc1 hui1 ei with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases eq_of_add_eq_one_of_unit hc1 huj1 ej with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hneq (by rw [hi', hj', h1, h2, h3, h4])
  · exact hne (Or.inl ⟨by rw [hi', h1, h2]; simp, by rw [hj', h3, h4]; simp⟩)
  · exact hne (Or.inr ⟨by rw [hi', h1, h2]; simp, by rw [hj', h3, h4]; simp⟩)
  · exact hneq (by rw [hi', hj', h1, h2, h3, h4])

lemma IsSimplicialFan.two_term_lt_two (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {τ : Finset ι} (hτ : τ ∈ T) {i j a b : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j)
    (hc : inner ℝ (u i) (u j) ^ 2 < 1) (hne : ¬ FanEdge T i j) (ha : a ∈ τ) (hb : b ∈ τ)
    (hab : a ≠ b) {n : Space3} (hn0 : n ≠ 0) (hni : inner ℝ (u i) n = 0)
    (hnj : inner ℝ (u j) n = 0) {αa αb : ℝ} (hαa : 0 ≤ αa) (hαb : 0 ≤ αb)
    (hpa : 0 < αa → inner ℝ (u a) n = 0) (hpb : 0 < αb → inner ℝ (u b) n = 0)
    (hz : u i + u j = αa • u a + αb • u b) : αa + αb < 2 := by
  have haS := hfan.subset τ hτ ha
  have hbS := hfan.subset τ hτ hb
  rcases eq_or_lt_of_le hαa with h0 | hpa'
  · rw [← h0, zero_smul, zero_add] at hz
    have := single_lt_two (hu i hiS) (hu j hjS) (hu b hbS) hc hz
    linarith
  rcases eq_or_lt_of_le hαb with h0 | hpb'
  · rw [← h0, zero_smul, add_zero] at hz
    have := single_lt_two (hu i hiS) (hu j hjS) (hu a haS) hc hz
    linarith
  have hcab := hfan.inner_sq_lt_one hu hτ ha hb hab
  have hcone : ∀ k ∈ S, ∀ l m : ℝ, u k = l • u a + m • u b → ¬ (0 < l ∧ 0 < m) := by
    intro k hk l m hlm ⟨hl, hm⟩
    by_cases hka : k = a
    · subst hka
      have := (coeff_unique_pair (hu k hk) (hu b hbS) hcab
        (show (1 : ℝ) • u k + (0 : ℝ) • u b = l • u k + m • u b by rw [← hlm]; simp)).2
      linarith
    by_cases hkb : k = b
    · subst hkb
      have := (coeff_unique_pair (hu a haS) (hu k hk) hcab
        (show (0 : ℝ) • u a + (1 : ℝ) • u k = l • u a + m • u k by rw [← hlm]; simp)).1
      linarith
    apply hfan.ray_not_mem_finCone (hused k hk) hτ (B := {a, b})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      (by simp [hka, hkb])
    refine ⟨fun x => if x = a then l else m, fun x hx => by
      dsimp only; split_ifs <;> linarith, ?_⟩
    rw [Finset.sum_pair hab]; simpa [hab.symm] using hlm
  refine pair_sum_lt_two (hu i hiS) (hu j hjS) (hu a haS) (hu b hbS) hc hcab hn0 hni hnj
    (hpa hpa') (hpb hpb') hz (hcone i hiS) (hcone j hjS) ?_
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have e1 := hinj i hiS a haS h1
    have e2 := hinj j hjS b hbS h2
    subst e1; subst e2
    exact hne ⟨hij, τ, hτ, ha, hb⟩
  · have e1 := hinj i hiS b hbS h1
    have e2 := hinj j hjS a haS h2
    subst e1; subst e2
    exact hne ⟨hij, τ, hτ, hb, ha⟩

lemma IsSimplicialFan.nonedge_dist_le (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {g : Finset ι → Space3} {h : ι → ℝ}
    (htight : ∀ τ ∈ T, ∀ k ∈ τ, inner ℝ (u k) (g τ) = h k)
    (hle : ∀ τ ∈ T, ∀ k ∈ S, inner ℝ (u k) (g τ) ≤ h k)
    {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) (hc : inner ℝ (u i) (u j) ^ 2 < 1)
    (hne : ¬ FanEdge T i j) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, ∀ y ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, dist x y ≤ C * t := by
  obtain ⟨τ, hτ, α, hα, hz⟩ := hfan.complete (u i + u j)
  obtain ⟨n, hn0, hni, hnj⟩ := exists_orth_pair (u i) (u j)
  rw [real_inner_comm] at hni hnj
  set sα := ∑ a ∈ τ, α a with hsα
  have hτS := hfan.subset τ hτ

  have hslack : ∀ t : ℝ, ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j,
      ∑ a ∈ τ, α a * (h a + t - inner ℝ (u a) x) ≤ t * (sα - 2) := by
    intro t x ⟨⟨_, hxi⟩, ⟨_, hxj⟩⟩
    have e1 : ∑ a ∈ τ, α a * inner ℝ (u a) x = inner ℝ (u i) x + inner ℝ (u j) x := by
      rw [← inner_add_left, hz, sum_inner]
      exact Finset.sum_congr rfl fun a _ => by rw [inner_smul_left, RCLike.conj_to_real]
    have e2 : ∑ a ∈ τ, α a * h a = inner ℝ (u i) (g τ) + inner ℝ (u j) (g τ) := by
      rw [← inner_add_left, hz, sum_inner]
      exact Finset.sum_congr rfl fun a ha => by
        rw [inner_smul_left, RCLike.conj_to_real, htight τ hτ a ha]
    have e3 : ∑ a ∈ τ, α a * (h a + t - inner ℝ (u a) x) =
        ∑ a ∈ τ, α a * h a + t * sα - ∑ a ∈ τ, α a * inner ℝ (u a) x := by
      rw [hsα, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e3, e1, e2]
    have := hle τ hτ i hiS
    have := hle τ hτ j hjS
    simp only at hxi hxj
    linarith
  have hslack_nonneg : ∀ t : ℝ, ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, ∀ a ∈ τ, 0 ≤ α a * (h a + t - inner ℝ (u a) x) := by
    intro t x ⟨⟨hxK, _⟩, _⟩ a ha
    have := hxK a (hτS ha)
    exact mul_nonneg (hα a ha) (by simp only at this; linarith)
  have hsα0 : 0 ≤ sα := Finset.sum_nonneg fun a ha => hα a ha
  by_cases hA : ∃ a ∈ τ, 0 < α a ∧ inner ℝ (u a) n ≠ 0
  · obtain ⟨a, ha, hαa, hna⟩ := hA
    refine ⟨sα / α a / |inner ℝ (u a) n| * ‖n‖, fun t ht x hx y hy => ?_⟩
    have hbound : ∀ w ∈ polyFacet S u (fun k => h k + t) i ∩
        polyFacet S u (fun k => h k + t) j,
        0 ≤ h a + t - inner ℝ (u a) w ∧ h a + t - inner ℝ (u a) w ≤ t * sα / α a := by
      intro w hw
      have h1 := hslack t w hw
      have h2 := Finset.single_le_sum (hslack_nonneg t w hw) ha
      have h3 := hslack_nonneg t w hw a ha
      refine ⟨(mul_nonneg_iff_of_pos_left hαa).1 h3, ?_⟩
      rw [le_div_iff₀ hαa]; nlinarith
    obtain ⟨hx1, hx2⟩ := hbound x hx
    obtain ⟨hy1, hy2⟩ := hbound y hy
    obtain ⟨⟨_, hxi⟩, ⟨_, hxj⟩⟩ := hx
    obtain ⟨⟨_, hyi⟩, ⟨_, hyj⟩⟩ := hy
    simp only at hxi hxj hyi hyj
    have hd := eq_smul_normal (hu i hiS) (hu j hjS) hc hn0 hni hnj (d := x - y)
      (by rw [inner_sub_right, hxi, hyi, sub_self]) (by rw [inner_sub_right, hxj, hyj, sub_self])
    set σ := inner ℝ (x - y) n / ‖n‖ ^ 2
    have hσ : |σ| * |inner ℝ (u a) n| ≤ t * sα / α a := by
      have : inner ℝ (u a) (x - y) = σ * inner ℝ (u a) n := by
        conv_lhs => rw [hd]
        rw [inner_smul_right]
      rw [← abs_mul, ← this, inner_sub_right, abs_le]
      constructor <;> linarith
    have hpos : 0 < |inner ℝ (u a) n| := abs_pos.2 hna
    rw [dist_eq_norm, hd, norm_smul, Real.norm_eq_abs]
    have : |σ| ≤ t * sα / α a / |inner ℝ (u a) n| := by rw [le_div_iff₀ hpos]; exact hσ
    calc |σ| * ‖n‖ ≤ t * sα / α a / |inner ℝ (u a) n| * ‖n‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = sα / α a / |inner ℝ (u a) n| * ‖n‖ * t := by ring
  · push Not at hA

    have hlt : sα < 2 := by
      obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
      have hp : p ∈ ({p, q, r} : Finset ι) := by simp
      have hq : q ∈ ({p, q, r} : Finset ι) := by simp
      have hr : r ∈ ({p, q, r} : Finset ι) := by simp
      have hsum : ∀ F : ι → Space3, ∑ m ∈ ({p, q, r} : Finset ι), F m = F p + F q + F r := by
        intro F
        rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
          Finset.sum_singleton, add_assoc]
      have hsumR : sα = α p + α q + α r := by
        rw [hsα, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
          Finset.sum_singleton, add_assoc]
      rw [hsum] at hz
      rw [hsumR]
      have two := fun {a b : ι} (ha : a ∈ ({p, q, r} : Finset ι)) (hb : b ∈ ({p, q, r} : Finset ι))
          (hab : a ≠ b) (hz' : u i + u j = α a • u a + α b • u b) =>
        hfan.two_term_lt_two hu hinj hused hτ hiS hjS hij hc hne ha hb hab hn0 hni hnj
          (hα a ha) (hα b hb) (hA a ha) (hA b hb) hz'
      by_cases hr0 : α r = 0
      · rw [hr0, zero_smul, add_zero] at hz
        have := two hp hq hpq hz; linarith
      by_cases hq0 : α q = 0
      · rw [hq0, zero_smul, add_zero] at hz
        have := two hp hr hpr hz; linarith
      by_cases hp0 : α p = 0
      · rw [hp0, zero_smul, zero_add] at hz
        have := two hq hr hqr hz; linarith
      exfalso
      have hpn := hA p hp (lt_of_le_of_ne (hα p hp) (Ne.symm hp0))
      have hqn := hA q hq (lt_of_le_of_ne (hα q hq) (Ne.symm hq0))
      have hrn := hA r hr (lt_of_le_of_ne (hα r hr) (Ne.symm hr0))
      exact hn0 (eq_zero_of_inner_three (hfan.indep_three hpq hpr hqr hτ) hpn hqn hrn)
    refine ⟨0, fun t ht x hx y _ => ?_⟩
    exfalso
    have h1 := hslack t x hx
    have h2 := Finset.sum_nonneg (hslack_nonneg t x hx)
    nlinarith

lemma IsSimplicialFan.polyK_bounded (hfan : IsSimplicialFan S u T) (h : ι → ℝ) :
    Bornology.IsBounded (polyK S u h) := by
  choose τf hτf cf hcf hzf using fun y : Space3 => hfan.complete y
  set B : Space3 → ℝ := fun y => ∑ a ∈ τf y, cf y a * h a
  have hB : ∀ y, ∀ x ∈ polyK S u h, inner ℝ y x ≤ B y := by
    intro y x hx
    conv_lhs => rw [hzf y]
    rw [sum_inner]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (hx a (hfan.subset _ (hτf y) ha)) (hcf y a ha)
  set R : ℝ := ∑ m : Fin 3, (|B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)|)
  have hcoord : ∀ x ∈ polyK S u h, ∀ m : Fin 3, |x m| ≤ R := by
    intro x hx m
    have h1 := hB (EuclideanSpace.single m 1) x hx
    have h2 := hB (-EuclideanSpace.single m 1) x hx
    rw [EuclideanSpace.inner_single_left] at h1
    rw [inner_neg_left, EuclideanSpace.inner_single_left] at h2
    simp only [map_one, one_mul] at h1 h2
    have hle : |B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)| ≤ R :=
      Finset.single_le_sum (f := fun m : Fin 3 =>
        |B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)|)
        (fun _ _ => by positivity) (Finset.mem_univ m)
    rw [abs_le]
    constructor
    · linarith [le_abs_self (B (-EuclideanSpace.single m 1)), abs_nonneg (B (EuclideanSpace.single m 1))]
    · linarith [le_abs_self (B (EuclideanSpace.single m 1)), abs_nonneg (B (-EuclideanSpace.single m 1))]
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨3 * R, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR : 0 ≤ R := le_trans (abs_nonneg _) (hcoord x hx 0)
  calc ‖x‖ = √(∑ m : Fin 3, ‖x m‖ ^ 2) := EuclideanSpace.norm_eq x
    _ ≤ √((3 * R) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simp only [Fin.sum_univ_three, Real.norm_eq_abs]
        have h0 := hcoord x hx 0
        have h1 := hcoord x hx 1
        have h2 := hcoord x hx 2
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), sq_abs (x 0),
          sq_abs (x 1), sq_abs (x 2)]
    _ = 3 * R := Real.sqrt_sq (by positivity)

lemma inner_lt_one_of_ne {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    inner ℝ a b < 1 := by
  have h1 := real_inner_le_norm a b
  rw [ha, hb, mul_one] at h1
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso; apply hab
    have : ‖a - b‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b, h, ha, hb]
      ring
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

lemma facetsPresent_shift (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {g : Finset ι → Space3} {h : ι → ℝ}
    (htight : ∀ τ ∈ T, ∀ k ∈ τ, inner ℝ (u k) (g τ) = h k)
    (hle : ∀ τ ∈ T, ∀ k ∈ S, inner ℝ (u k) (g τ) ≤ h k) {t : ℝ} (ht : 0 < t) :
    FacetsPresent S u (fun k => h k + t) := by
  intro i hi
  obtain ⟨τ, hτ, hiτ⟩ := hused i hi
  refine ⟨g τ + t • u i, ?_, fun k hk hki => ?_⟩
  · rw [inner_add_right, inner_smul_right, htight τ hτ i hiτ, real_inner_self_eq_norm_sq,
      hu i hi]; ring
  · have h1 := inner_lt_one_of_ne (hu k hk) (hu i hi) fun e => hki (hinj k hk i hi e)
    rw [inner_add_right, inner_smul_right]
    have := hle τ hτ k hk
    nlinarith

structure FanSupport (S : Finset ι) (u : ι → Space3) (T : Finset (Finset ι)) (W : ι → ι → ℝ)
    (g : Finset ι → Space3) (h : ι → ℝ) : Prop where
  tight : ∀ τ ∈ T, ∀ k ∈ τ, inner ℝ (u k) (g τ) = h k
  le : ∀ τ ∈ T, ∀ k ∈ S, inner ℝ (u k) (g τ) ≤ h k
  jump : ∀ τ ∈ T, ∀ τ' ∈ T, τ ≠ τ' → ∀ i ∈ τ, ∀ j ∈ τ, i ≠ j → i ∈ τ' → j ∈ τ' →
    ‖g τ - g τ'‖ = -W i j * √(1 - inner ℝ (u i) (u j) ^ 2)

lemma tendsto_of_bounds {f : ℝ → ℝ} {L C : ℝ} (hup : ∀ t, 0 < t → f t ≤ L + C * t)
    (hlow : ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), L - δ ≤ f t) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε / (|C| + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hlow (ε / 2) (by positivity), h1, self_mem_nhdsWithin] with t ht1 ht2 ht3
  have ht3' : (0:ℝ) < t := ht3
  rw [Real.dist_eq, abs_lt]
  have hCt : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht3'.le
  have : |C| * t < ε := by
    rw [lt_div_iff₀ (by positivity)] at ht2
    nlinarith [abs_nonneg C]
  constructor
  · linarith
  · linarith [hup t ht3']

lemma IsSimplicialFan.edge_diam_tendsto (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} {g : Finset ι → Space3} {h : ι → ℝ} (hs : FanSupport S u T W g h)
    {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) (hc : inner ℝ (u i) (u j) ^ 2 < 1)
    (hE : FanEdge T i j) :
    Tendsto (fun t => Metric.diam (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j)) (𝓝[>] (0 : ℝ))
      (𝓝 (-W i j * √(1 - inner ℝ (u i) (u j) ^ 2))) := by
  obtain ⟨_, τ, hτ, hiτ, hjτ⟩ := hE
  have hijτ : ({i, j} : Finset ι) ⊆ τ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : (τ \ {i, j}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hijτ, hfan.card τ hτ, Finset.card_pair hij]
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hcard]; norm_num)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
  obtain ⟨haτ, hane⟩ := ha
  push Not at hane
  obtain ⟨hai, haj⟩ := hane
  have haS := hfan.subset τ hτ haτ
  obtain ⟨n₀, hn₀, hni₀, hnj₀⟩ := exists_orth_pair (u i) (u j)
  rw [real_inner_comm] at hni₀ hnj₀
  have hna₀ : inner ℝ (u a) n₀ ≠ 0 := by
    intro h0
    obtain ⟨α, β, hab⟩ := eq_comb_of_inner_normal (hu i hiS) (hu j hjS) hc hn₀ hni₀ hnj₀ h0
    have := hfan.coeff_eq_zero hτ (fun m => ((if m = a then 1 else 0) - if m = i then α else 0) -
      if m = j then β else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sum_single_smul u haτ, sum_single_smul u hiτ, sum_single_smul u hjτ, one_smul, hab]
        abel) a haτ
    simp [hai, haj] at this
  obtain ⟨n, hn0, hni, hnj, hna⟩ : ∃ n : Space3, n ≠ 0 ∧ inner ℝ (u i) n = 0 ∧
      inner ℝ (u j) n = 0 ∧ 0 < inner ℝ (u a) n := by
    rcases lt_or_gt_of_ne hna₀ with h0 | h0
    · exact ⟨-n₀, neg_ne_zero.2 hn₀, by rw [inner_neg_right, hni₀, neg_zero],
        by rw [inner_neg_right, hnj₀, neg_zero], by rw [inner_neg_right]; linarith⟩
    · exact ⟨n₀, hn₀, hni₀, hnj₀, h0⟩
  obtain ⟨τ', hτ', hiτ', hjτ', b, hbτ', hnb⟩ := hfan.exists_cone_other_side hτ hiτ hjτ hij hn0 hni hnj
  have hbS := hfan.subset τ' hτ' hbτ'
  have hττ' : τ ≠ τ' := by
    intro heq
    subst heq
    have hbi : b ≠ i := by rintro rfl; linarith
    have hbj : b ≠ j := by rintro rfl; linarith
    have hba : b ≠ a := by rintro rfl; linarith
    have h4 : ({i, j, a, b} : Finset ι) ⊆ τ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card h4
    rw [hfan.card τ hτ, Finset.card_insert_of_notMem (by simp [hij, hai.symm, hbi.symm]),
      Finset.card_insert_of_notMem (by simp [haj.symm, hbj.symm]),
      Finset.card_pair hba.symm] at this
    omega
  have hL := hs.jump τ hτ τ' hτ' hττ' i hiτ j hjτ hij hiτ' hjτ'
  rw [← hL]
  set L := ‖g τ - g τ'‖
  set C := ((1 - inner ℝ (u a) ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) / inner ℝ (u a) n -
    (1 - inner ℝ (u b) ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) / inner ℝ (u b) n) * ‖n‖
  have hdist : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, ∀ y ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, dist x y ≤ L + |C| * t := by
    intro t ht x ⟨⟨hxK, hxi⟩, ⟨_, hxj⟩⟩ y ⟨⟨hyK, hyi⟩, ⟨_, hyj⟩⟩
    have hxa := hxK a haS
    have hxb := hxK b hbS
    have hya := hyK a haS
    have hyb := hyK b hbS
    simp only at hxi hxj hyi hyj hxa hxb hya hyb
    have := edge_dist_le (hu i hiS) (hu j hjS) hc hn0 hni hnj hna hnb
      (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ') (hs.tight τ hτ j hjτ)
      (hs.tight τ' hτ' j hjτ') (hs.tight τ hτ a haτ) (hs.le τ' hτ' a haS)
      (hs.tight τ' hτ' b hbτ') hxi hxj hxa hxb hyi hyj hya hyb
    have : t * C ≤ |C| * t := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self C) ht
    linarith
  have hup : ∀ t, 0 < t → Metric.diam (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j) ≤ L + |C| * t := fun t ht =>
    Metric.diam_le_of_forall_dist_le (by positivity) (hdist t ht.le)
  refine tendsto_of_bounds hup fun δ hδ => ?_
  by_cases hLδ : L ≤ δ
  · exact Filter.Eventually.of_forall fun t =>
      le_trans (by linarith : L - δ ≤ 0) Metric.diam_nonneg
  push Not at hLδ
  have hLpos : 0 < L := hδ.trans hLδ
  have hne : g τ ≠ g τ' := fun e => by simp [L, e] at hLpos
  have hcone : ∀ k ∈ S, k ≠ i → k ≠ j → ∀ α β : ℝ, u k = α • u i + β • u j →
      ¬ (0 ≤ α ∧ 0 ≤ β) := by
    intro k hk hki hkj α β hab ⟨hα, hβ⟩
    refine hfan.ray_not_mem_finCone (hused k hk) hτ hijτ (by simp [hki, hkj])
      ⟨fun x => if x = i then α else β, fun x _ => by dsimp only; split_ifs <;> assumption, ?_⟩
    rw [Finset.sum_pair hij]; simpa [hij.symm] using hab
  set l₁ := δ / (2 * L)
  have hl₁ : 0 < l₁ := by positivity
  have hl₁' : l₁ < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have ev1 := edge_point_eventually hu hiS hjS hc hcone hne (fun k hk => hs.le τ hτ k hk)
    (fun k hk => hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
    (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') hl₁ (by linarith)
  have ev2 := edge_point_eventually hu hiS hjS hc hcone hne (fun k hk => hs.le τ hτ k hk)
    (fun k hk => hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
    (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') (lam := 1 - l₁) (by linarith) (by linarith)
  filter_upwards [ev1, ev2, self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
  have hbdd : Bornology.IsBounded (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j) :=
    Metric.isBounded_iff.2 ⟨_, hdist t ht.le⟩
  have hd := Metric.dist_le_diam_of_mem hbdd h1 h2
  have hcalc : dist (g τ + l₁ • (g τ' - g τ) +
      t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j)))
      (g τ + (1 - l₁) • (g τ' - g τ) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) =
      (1 - 2 * l₁) * L := by
    rw [dist_eq_norm]
    have : g τ + l₁ • (g τ' - g τ) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j)) -
        (g τ + (1 - l₁) • (g τ' - g τ) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) =
        (1 - 2 * l₁) • (g τ - g τ') := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have : (1 - 2 * l₁) * L = L - δ := by
    simp only [l₁]; field_simp
  linarith

lemma IsSimplicialFan.diam_div_tendsto (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {W : ι → ι → ℝ}
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    {g : Finset ι → Space3} {h : ι → ℝ} (hs : FanSupport S u T W g h)
    {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) :
    Tendsto (fun t => Metric.diam (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j) / √(1 - inner ℝ (u i) (u j) ^ 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (-W i j)) := by
  by_cases hc : inner ℝ (u i) (u j) ^ 2 < 1
  · have hs0 : 0 < √(1 - inner ℝ (u i) (u j) ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hlim : Tendsto (fun t => Metric.diam (polyFacet S u (fun k => h k + t) i ∩
        polyFacet S u (fun k => h k + t) j)) (𝓝[>] (0 : ℝ))
        (𝓝 (-W i j * √(1 - inner ℝ (u i) (u j) ^ 2))) := by
      by_cases hE : FanEdge T i j
      · exact hfan.edge_diam_tendsto hu hused hs hiS hjS hij hc hE
      · have hW : W i j = 0 := by
          by_contra h0; exact hE (hsupp i hiS j hjS hij h0)
        rw [hW, neg_zero, zero_mul]
        obtain ⟨C, hC⟩ := hfan.nonedge_dist_le hu hinj hused hs.tight hs.le hiS hjS hij hc hE
        refine tendsto_of_bounds (C := |C|) (fun t ht => ?_) fun δ hδ =>
          Filter.Eventually.of_forall fun t =>
            le_trans (by linarith : (0:ℝ) - δ ≤ 0) Metric.diam_nonneg
        rw [zero_add]
        exact Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy =>
          (hC t ht x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le)
    have := hlim.div_const (√(1 - inner ℝ (u i) (u j) ^ 2))
    rwa [mul_div_assoc, div_self hs0.ne', mul_one] at this
  · have hW : W i j = 0 := by
      by_contra h0
      obtain ⟨_, τ, hτ, hiτ, hjτ⟩ := hsupp i hiS j hjS hij h0
      exact hc (hfan.inner_sq_lt_one hu hτ hiτ hjτ hij)
    have : √(1 - inner ℝ (u i) (u j) ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by push Not at hc; linarith)
    simp only [this, div_zero, hW, neg_zero]
    exact tendsto_const_nhds

theorem IsSimplicialFan.matrix_approx_of_support (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {W : ι → ι → ℝ}
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0)
    {g : Finset ι → Space3} {h : ι → ℝ} (hs : FanSupport S u T W g h) :
    ∀ ε > 0, ∃ h' : ι → ℝ, Bornology.IsBounded (polyK S u h') ∧ FacetsPresent S u h' ∧
      ∀ i ∈ S, ∀ j ∈ S, |polytopeHessian S u h' i j - W i j| < ε := by
  intro ε hε
  have hent : ∀ i ∈ S, ∀ j ∈ S, Tendsto (fun t => polytopeHessian S u (fun k => h k + t) i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (W i j)) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      have hdiag : W i i = ∑ k ∈ S.erase i, -W i k * inner ℝ (u i) (u k) := by
        have h1 := congrArg (fun v => inner ℝ (u i) v) (hker i hi)
        simp only [inner_sum, inner_smul_right, inner_zero_right] at h1
        rw [← Finset.add_sum_erase S _ hi, real_inner_self_eq_norm_sq, hu i hi] at h1
        have : ∑ k ∈ S.erase i, -W i k * inner ℝ (u i) (u k) =
            -∑ k ∈ S.erase i, W i k * inner ℝ (u i) (u k) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]; linarith
      rw [hdiag]
      simp only [polytopeHessian]
      refine tendsto_finsetSum _ fun k hk => ?_
      exact (hfan.diam_div_tendsto hu hinj hused hsupp hs hi (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk).symm).mul_const _
    · simp only [polytopeHessian, if_neg hij]
      have := (hfan.diam_div_tendsto hu hinj hused hsupp hs hi hj hij).neg
      rwa [neg_neg] at this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ ∀ i ∈ S, ∀ j ∈ S,
      |polytopeHessian S u (fun k => h k + t) i j - W i j| < ε := by
    refine (eventually_mem_nhdsWithin).and ?_
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro j hj
    exact (Metric.tendsto_nhds.1 (hent i hi j hj) ε hε).mono fun t ht => by
      rwa [Real.dist_eq] at ht
  obtain ⟨t, ht, hall⟩ := hev.exists
  exact ⟨_, hfan.polyK_bounded _, facetsPresent_shift hu hinj hused hs.tight hs.le ht, hall⟩

end

end FanApprox
section FanConvexity

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

def cross3 (a b : Space3) : Space3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def orientedCross (a b c : Space3) : Space3 :=
  if 0 < vol3 a b c then cross3 a b else cross3 b a

lemma cross3_apply_zero (a b : Space3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross3]

lemma cross3_apply_one (a b : Space3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross3]

lemma cross3_apply_two (a b : Space3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross3]

lemma inner_eq_coords (a b : Space3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

lemma inner_cross3 (a b c : Space3) : inner ℝ (cross3 a b) c = vol3 a b c := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two, vol3]; ring

lemma inner_cross3_left (a b : Space3) : inner ℝ (cross3 a b) a = 0 := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

lemma inner_cross3_right (a b : Space3) : inner ℝ (cross3 a b) b = 0 := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

lemma norm_cross3_sq (a b : Space3) : ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (cross3 a b), ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b]
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

lemma cross3_swap (a b : Space3) : cross3 b a = -cross3 a b := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma inner_orientedCross_nonneg (a b c : Space3) : 0 ≤ inner ℝ (orientedCross a b c) c := by
  unfold orientedCross
  split_ifs with h
  · rw [inner_cross3]; exact h.le
  · rw [cross3_swap, inner_neg_left, inner_cross3]; linarith

lemma norm_cross3 {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖cross3 a b‖ = √(1 - inner ℝ a b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (cross3 a b)), norm_cross3_sq, ha, hb]; ring_nf

lemma norm_orientedCross {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (c : Space3) :
    ‖orientedCross a b c‖ = √(1 - inner ℝ a b ^ 2) := by
  unfold orientedCross
  split_ifs
  · exact norm_cross3 ha hb
  · rw [cross3_swap, norm_neg]; exact norm_cross3 ha hb

structure FanGradient (T : Finset (Finset ι)) (u : ι → Space3) (W : ι → ι → ℝ)
    (g : Finset ι → Space3) : Prop where
  cont : ∀ τ ∈ T, ∀ τ' ∈ T, ∀ k ∈ τ, k ∈ τ' → inner ℝ (u k) (g τ) = inner ℝ (u k) (g τ')
  jump : ∀ τ ∈ T, ∀ τ' ∈ T, τ ≠ τ' → ∀ i ∈ τ, ∀ j ∈ τ, i ≠ j → i ∈ τ' → j ∈ τ' →
    ∀ b ∈ τ', b ≠ i → b ≠ j → g τ' - g τ = (-W i j) • orientedCross (u i) (u j) (u b)

variable {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)} {W : ι → ι → ℝ}
  {g : Finset ι → Space3}

def fanFun (T : Finset (Finset ι)) (u : ι → Space3) (g : Finset ι → Space3) (x : Space3) : ℝ :=
  if h : ∃ ρ ∈ T, x ∈ finCone u ρ then inner ℝ (g h.choose) x else 0

lemma FanGradient.fanFun_eq (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    {ρ : Finset ι} (hρ : ρ ∈ T) {x : Space3} (hx : x ∈ finCone u ρ) :
    fanFun T u g x = inner ℝ (g ρ) x := by
  have hex : ∃ ρ ∈ T, x ∈ finCone u ρ := ⟨ρ, hρ, hx⟩
  unfold fanFun
  rw [dif_pos hex]
  obtain ⟨hσ, hxσ⟩ := hex.choose_spec
  set σ := hex.choose
  have hI : x ∈ finCone u (σ ∩ ρ) := by rw [← hfan.inter σ hσ ρ hρ]; exact ⟨hxσ, hx⟩
  obtain ⟨c, -, hc⟩ := hI
  rw [hc, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_inter] at hk
  rw [inner_smul_right, inner_smul_right, real_inner_comm, hg.cont σ hσ ρ hρ k hk.1 hk.2,
    real_inner_comm]

def FanGeneric (S : Finset ι) (u : ι → Space3) (x : Space3) : Prop :=
  x ≠ 0 ∧ ∀ m ∈ S, ∀ s : ℝ, x ≠ s • u m

lemma IsSimplicialFan.edge_of_generic (hfan : IsSimplicialFan S u T) {ρ ρ' : Finset ι}
    (hρ : ρ ∈ T) (hρ' : ρ' ∈ T) {x : Space3} (hx : FanGeneric S u x) (hxρ : x ∈ finCone u ρ)
    (hxρ' : x ∈ finCone u ρ') : ∃ i ∈ ρ ∩ ρ', ∃ j ∈ ρ ∩ ρ', i ≠ j := by
  have hI : x ∈ finCone u (ρ ∩ ρ') := by rw [← hfan.inter ρ hρ ρ' hρ']; exact ⟨hxρ, hxρ'⟩
  obtain ⟨c, -, hc⟩ := hI
  by_contra hcon
  push Not at hcon
  rcases (ρ ∩ ρ').eq_empty_or_nonempty with h0 | ⟨m, hm⟩
  · rw [h0, Finset.sum_empty] at hc; exact hx.1 hc
  · have h1 : ρ ∩ ρ' = {m} := Finset.eq_singleton_iff_unique_mem.2 ⟨hm, fun a ha => hcon a ha m hm⟩
    rw [h1, Finset.sum_singleton] at hc
    exact hx.2 m (hfan.subset ρ hρ (Finset.mem_inter.1 hm).1) (c m) hc

lemma FanGradient.inner_le_of_edge (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {ρ ρ' : Finset ι} (hρ : ρ ∈ T) (hρ' : ρ' ∈ T)
    {i j : ι} (hi : i ∈ ρ ∩ ρ') (hj : j ∈ ρ ∩ ρ') (hij : i ≠ j) {y : Space3}
    (hy : y ∈ finCone u ρ) : inner ℝ (g ρ') y ≤ inner ℝ (g ρ) y := by
  by_cases hrr : ρ' = ρ
  · rw [hrr]
  rw [Finset.mem_inter] at hi hj
  obtain ⟨c, hc0, hc⟩ := hy
  rw [← sub_nonneg, ← inner_sub_left, hc, inner_sum]
  refine Finset.sum_nonneg fun m hm => ?_
  rw [inner_smul_right]
  refine mul_nonneg (hc0 m hm) ?_
  by_cases hmi : m = i
  · subst hmi
    rw [inner_sub_left, real_inner_comm, hg.cont ρ hρ ρ' hρ' m hi.1 hi.2, real_inner_comm,
      sub_self]
  by_cases hmj : m = j
  · subst hmj
    rw [inner_sub_left, real_inner_comm, hg.cont ρ hρ ρ' hρ' m hj.1 hj.2, real_inner_comm,
      sub_self]
  rw [hg.jump ρ' hρ' ρ hρ hrr i hi.2 j hj.2 hij hi.1 hj.1 m hm hmi hmj, inner_smul_left]
  have hW := hneg i (hfan.subset ρ hρ hi.1) j (hfan.subset ρ hρ hj.1) hij
  have := inner_orientedCross_nonneg (u i) (u j) (u m)
  simp only [RCLike.conj_to_real]
  nlinarith

lemma FanGradient.local_max (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {x : Space3} (hx : FanGeneric S u x) :
    ∃ r > 0, ∃ F ⊆ T, ∀ y : Space3, dist y x < r →
      (∀ ρ ∈ F, inner ℝ (g ρ) y ≤ fanFun T u g y) ∧ ∃ ρ ∈ F, fanFun T u g y = inner ℝ (g ρ) y := by
  set F := T.filter (fun ρ => x ∈ finCone u ρ)
  have hU : IsOpen (⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ) :=
    isOpen_biInter_finset fun ρ _ => (isClosed_finCone u ρ).isOpen_compl
  have hxU : x ∈ ⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ := by
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro ρ hρ
    exact (Finset.mem_filter.1 hρ).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  refine ⟨r, hr, F, Finset.filter_subset _ _, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, hyρ⟩ := hfan.complete y
  have hρF : ρ ∈ F := by
    rw [Finset.mem_filter]
    refine ⟨hρ, by_contra fun hxρ => ?_⟩
    have := hball (Metric.mem_ball.2 hy)
    simp only [Set.mem_iInter, Set.mem_compl_iff] at this
    exact this ρ (Finset.mem_filter.2 ⟨hρ, hxρ⟩) hyρ
  have hH := hg.fanFun_eq hfan hρ hyρ
  refine ⟨fun ρ' hρ' => ?_, ρ, hρF, hH⟩
  rw [hH]
  obtain ⟨hρ'T, hxρ'⟩ := Finset.mem_filter.1 hρ'
  obtain ⟨i, hi, j, hj, hij⟩ :=
    hfan.edge_of_generic hρ hρ'T hx (Finset.mem_filter.1 hρF).2 hxρ'
  exact hg.inner_le_of_edge hfan hneg hρ hρ'T hi hj hij hyρ

lemma FanGradient.locally_convex (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {x : Space3} (hx : FanGeneric S u x) :
    ∃ r > 0, ConvexOn ℝ (Metric.ball x r) (fanFun T u g) := by
  obtain ⟨r, hr, F, -, hF⟩ := hg.local_max hfan hneg hx
  refine ⟨r, hr, convex_ball x r, fun y hy z hz a b ha hb hab => ?_⟩
  have hyz : a • y + b • z ∈ Metric.ball x r := convex_ball x r hy hz ha hb hab
  obtain ⟨ρ, hρ, hval⟩ := (hF _ (Metric.mem_ball.1 hyz)).2
  rw [hval, inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := (hF y (Metric.mem_ball.1 hy)).1 ρ hρ
  have h2 := (hF z (Metric.mem_ball.1 hz)).1 ρ hρ
  simp only [smul_eq_mul]
  nlinarith

lemma nonneg_of_locally_convex {φ : ℝ → ℝ}
    (hloc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0, ConvexOn ℝ (Set.Ioo (t - ε) (t + ε)) φ)
    {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ t ∈ Set.Ioo (0 : ℝ) δ, φ t = 0) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ t := by
  have hcont : ContinuousOn φ (Set.Ioo 0 1) := by
    intro t ht
    obtain ⟨ε, hε, hc⟩ := hloc t ht
    have h1 := hc.continuousOn_interior
    rw [interior_Ioo] at h1
    exact ((h1 t ⟨by linarith, by linarith⟩).continuousAt
      (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  intro t1 ht1
  by_contra hneg
  push Not at hneg
  obtain ⟨ht10, ht11⟩ := ht1
  set m := min δ t1 with hm
  have hm0 : 0 < m := lt_min hδ ht10
  have hmδ : m ≤ δ := min_le_left _ _
  have hmt : m ≤ t1 := min_le_right _ _
  set a := m / 3 with ha
  set b := 2 * m / 3 with hb
  have hat : a < t1 := by linarith
  set ψ : ℝ → ℝ := fun t => φ t - φ t1 * (t - a) / (t1 - a) with hψ
  have hsub : Set.Icc a t1 ⊆ Set.Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hψc : ContinuousOn ψ (Set.Icc a t1) := by
    refine ((hcont.mono hsub).sub ?_)
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div continuousOn_const
      fun _ _ => by linarith
  have hψa : ψ a = 0 := by
    simp only [hψ, sub_self, mul_zero, zero_div, sub_zero]
    exact hzero a ⟨by positivity, by linarith⟩
  have hψt : ψ t1 = 0 := by
    simp only [hψ]
    rw [mul_div_assoc, div_self (by linarith), mul_one, sub_self]
  have hψb : 0 < ψ b := by
    simp only [hψ]
    rw [hzero b ⟨by positivity, by linarith⟩, zero_sub, neg_pos]
    apply div_neg_of_neg_of_pos _ (by linarith)
    exact mul_neg_of_neg_of_pos hneg (by linarith)
  obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hat.le) hψc
  set M := ψ c
  have hbI : b ∈ Set.Icc a t1 := ⟨by linarith, by linarith⟩
  have hMpos : 0 < M := lt_of_lt_of_le hψb (hcmax hbI)
  set A := Set.Icc a t1 ∩ ψ ⁻¹' {M} with hA
  have hAc : IsClosed A := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hAne : A.Nonempty := ⟨c, hc, rfl⟩
  have hAbdd : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set m0 := sInf A
  have hm0A : m0 ∈ A := hAc.csInf_mem hAne hAbdd
  have hm0M : ψ m0 = M := hm0A.2
  have hm0a : a < m0 := by
    rcases eq_or_lt_of_le hm0A.1.1 with h | h
    · rw [← h, hψa] at hm0M; linarith
    · exact h
  have hm0t : m0 < t1 := by
    rcases eq_or_lt_of_le hm0A.1.2 with h | h
    · rw [h, hψt] at hm0M; linarith
    · exact h
  obtain ⟨ε, hε, hconv⟩ := hloc m0 (hsub hm0A.1)
  set η := min ε (min (m0 - a) (t1 - m0)) / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < min ε (min (m0 - a) (t1 - m0)) := lt_min hε (lt_min (by linarith) (by linarith))
    linarith
  have hηε : η < ε := by
    have := min_le_left ε (min (m0 - a) (t1 - m0)); linarith
  have hηa : η < m0 - a := by
    have := min_le_right ε (min (m0 - a) (t1 - m0))
    have := min_le_left (m0 - a) (t1 - m0); linarith
  have hηt : η < t1 - m0 := by
    have := min_le_right ε (min (m0 - a) (t1 - m0))
    have := min_le_right (m0 - a) (t1 - m0); linarith
  have hconvin := hconv.2 (show m0 - η ∈ Set.Ioo (m0 - ε) (m0 + ε) from
    ⟨by linarith, by linarith⟩) (show m0 + η ∈ Set.Ioo (m0 - ε) (m0 + ε) from
    ⟨by linarith, by linarith⟩) (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hconvin
  have hmid : 1 / 2 * (m0 - η) + 1 / 2 * (m0 + η) = m0 := by ring
  rw [hmid] at hconvin
  have hl : ψ (m0 - η) ≤ M := hcmax ⟨by linarith, by linarith⟩
  have hr : ψ (m0 + η) ≤ M := hcmax ⟨by linarith, by linarith⟩
  have hlin : ψ m0 ≤ 1 / 2 * ψ (m0 - η) + 1 / 2 * ψ (m0 + η) := by
    simp only [hψ]
    have : φ t1 * (m0 - a) / (t1 - a) = 1 / 2 * (φ t1 * (m0 - η - a) / (t1 - a)) +
        1 / 2 * (φ t1 * (m0 + η - a) / (t1 - a)) := by
      field_simp; ring
    linarith
  have heq : ψ (m0 - η) = M := by linarith
  have hmem : m0 - η ∈ A := ⟨⟨by linarith, by linarith⟩, heq⟩
  have := csInf_le hAbdd hmem
  linarith

lemma exists_normal_two (a b : Space3) :
    ∃ n : Space3, n ≠ 0 ∧ inner ℝ a n = 0 ∧ inner ℝ b n = 0 := by
  set K : Submodule ℝ Space3 := Submodule.span ℝ {a, b}
  have h1 : Module.finrank ℝ K ≤ 2 := by
    have := finrank_span_le_card (R := ℝ) ({a, b} : Set Space3)
    have h2 : ({a, b} : Set Space3).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two
    exact this.trans h2
  have h3 := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace, Fintype.card_fin] at h3
  have hne : Kᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h3; omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨n, hn0, ?_, ?_⟩
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn

open Polynomial in

lemma exists_generic_start (hfan : IsSimplicialFan S u T) {τ : Finset ι} (hτ : τ ∈ T)
    {k : ι} (hk : k ∈ S) :
    ∃ x₀ ∈ finCone u τ, (∀ ρ ∈ T, x₀ ∈ finCone u ρ → ρ = τ) ∧
      ∀ t : ℝ, t < 1 → FanGeneric S u (x₀ + t • (u k - x₀)) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
  have hind := hfan.indep_three hab hac hbc hτ
  choose n hn0 hnk hnm using fun m : ι => exists_normal_two (u k) (u m)
  set P : ι → ℝ[X] := fun m => C (inner ℝ (n m) (u a)) + C (inner ℝ (n m) (u b)) * X +
    C (inner ℝ (n m) (u c)) * X ^ 2 with hP
  have hPeval : ∀ m s, (P m).eval s = inner ℝ (n m) (u a) + inner ℝ (n m) (u b) * s +
      inner ℝ (n m) (u c) * s ^ 2 := by
    intro m s; simp [hP]
  have hPne : ∀ m, P m ≠ 0 := by
    intro m h
    have h0 := congrArg (fun p => Polynomial.coeff p 0) h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simp [hP, Polynomial.coeff_X, Polynomial.coeff_C] at h0 h1 h2
    apply hn0 m
    exact eq_zero_of_inner_three hind (by rw [real_inner_comm]; exact h0)
      (by rw [real_inner_comm]; exact h1) (by rw [real_inner_comm]; exact h2)
  have hfin : (⋃ m ∈ S, {s : ℝ | (P m).IsRoot s}).Finite :=
    Set.Finite.biUnion S.finite_toSet fun m _ => Polynomial.finite_setOfPred_isRoot (hPne m)
  obtain ⟨s, hs0, hsP⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff hfin).nonempty
  simp only [Set.mem_Ioi] at hs0
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Polynomial.IsRoot.def, not_exists] at hsP
  have hPs : ∀ m ∈ S, inner ℝ (n m) (u a) + inner ℝ (n m) (u b) * s +
      inner ℝ (n m) (u c) * s ^ 2 ≠ 0 := fun m hm => by rw [← hPeval]; exact hsP m hm
  have ha : a ∈ ({a, b, c} : Finset ι) := by simp
  have hb : b ∈ ({a, b, c} : Finset ι) := by simp
  have hc : c ∈ ({a, b, c} : Finset ι) := by simp
  set w : ι → ℝ := fun m => ((if m = a then 1 else 0) + (if m = b then s else 0)) +
    if m = c then s ^ 2 else 0 with hw
  set x₀ : Space3 := u a + s • u b + s ^ 2 • u c with hx₀
  have hsum : ∑ m ∈ ({a, b, c} : Finset ι), w m • u m = x₀ := by
    simp only [hw, add_smul, Finset.sum_add_distrib]
    rw [sum_single_smul u ha, sum_single_smul u hb, sum_single_smul u hc, one_smul]
  refine ⟨x₀, ⟨w, fun m _ => by simp only [hw]; split_ifs <;> positivity, hsum.symm⟩, ?_, ?_⟩
  · intro ρ hρ hxρ
    have hI : x₀ ∈ finCone u ({a, b, c} ∩ ρ) := by
      rw [← hfan.inter _ hτ ρ hρ]
      exact ⟨⟨w, fun m _ => by simp only [hw]; split_ifs <;> positivity, hsum.symm⟩, hxρ⟩
    obtain ⟨d, -, hd⟩ := hI
    have hsub : ({a, b, c} : Finset ι) ∩ ρ ⊆ {a, b, c} := Finset.inter_subset_left
    have key := hfan.coeff_eq_zero hτ (fun m => (if m ∈ ({a, b, c} : Finset ι) ∩ ρ then d m else 0) - w m)
      (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [sum_extend_smul u hsub, ← hd, hsum, sub_self])
    have hsubρ : ({a, b, c} : Finset ι) ⊆ ρ := by
      intro m hm
      by_contra hmρ
      have := key m hm
      have hm' : m ∉ ({a, b, c} : Finset ι) ∩ ρ := fun h => hmρ (Finset.mem_inter.1 h).2
      simp only [hm', if_false, zero_sub, neg_eq_zero, hw] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · simp [hab, hac] at this
      · simp [hab.symm, hbc] at this; exact hs0.ne' this
      · simp [hac.symm, hbc.symm] at this; exact hs0.ne' this
    exact (Finset.eq_of_subset_of_card_le hsubρ (by rw [hfan.card _ hτ, hfan.card _ hρ])).symm
  · intro t ht
    have hval : ∀ m ∈ S, inner ℝ (n m) (x₀ + t • (u k - x₀)) ≠ 0 := by
      intro m hm
      have e : inner ℝ (n m) (x₀ + t • (u k - x₀)) = (1 - t) * (inner ℝ (n m) (u a) +
          inner ℝ (n m) (u b) * s + inner ℝ (n m) (u c) * s ^ 2) := by
        have hk' : inner ℝ (n m) (u k) = 0 := by rw [real_inner_comm]; exact hnk m
        simp only [hx₀, inner_add_right, inner_smul_right, inner_sub_right, hk']
        ring
      rw [e]
      exact mul_ne_zero (by linarith) (hPs m hm)
    refine ⟨fun h0 => hval k hk (by rw [h0, inner_zero_right]), fun m hm r hr => hval m hm ?_⟩
    rw [hr, inner_smul_right, real_inner_comm, hnm m, mul_zero]

lemma IsSimplicialFan.exists_ball_cones (hfan : IsSimplicialFan S u T) (x : Space3) :
    ∃ r > 0, ∀ y : Space3, dist y x < r →
      ∃ ρ ∈ T, x ∈ finCone u ρ ∧ y ∈ finCone u ρ := by
  have hU : IsOpen (⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ) :=
    isOpen_biInter_finset fun ρ _ => (isClosed_finCone u ρ).isOpen_compl
  have hxU : x ∈ ⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ := by
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro ρ hρ
    exact (Finset.mem_filter.1 hρ).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, hyρ⟩ := hfan.complete y
  refine ⟨ρ, hρ, by_contra fun hxρ => ?_, hyρ⟩
  have := hball (Metric.mem_ball.2 hy)
  simp only [Set.mem_iInter, Set.mem_compl_iff] at this
  exact this ρ (Finset.mem_filter.2 ⟨hρ, hxρ⟩) hyρ

lemma ray_mem_finCone {τ : Finset ι} {k : ι} (hk : k ∈ τ) : u k ∈ finCone u τ :=
  ⟨fun m => if m = k then 1 else 0, fun m _ => by dsimp only; split_ifs <;> norm_num,
    (sum_indicator_smul u hk).symm⟩

lemma FanGradient.near_ray (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    {k : ι} (hk : ∃ σ ∈ T, k ∈ σ) :
    ∃ r > 0, ∀ y : Space3, dist y (u k) < r → ∃ ρ ∈ T, k ∈ ρ ∧ fanFun T u g y = inner ℝ (g ρ) y := by
  obtain ⟨r, hr, hball⟩ := hfan.exists_ball_cones (u k)
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, hkρ, hyρ⟩ := hball y hy
  refine ⟨ρ, hρ, by_contra fun h => hfan.ray_not_mem_finCone hk hρ subset_rfl h hkρ,
    hg.fanFun_eq hfan hρ hyρ⟩

theorem FanGradient.inner_le (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {τ : Finset ι} (hτ : τ ∈ T) {k : ι} (hk : k ∈ S)
    (hkσ : ∃ σ ∈ T, k ∈ σ) :
    inner ℝ (g τ) (u k) ≤ fanFun T u g (u k) := by
  obtain ⟨x₀, hx₀τ, hx₀uniq, hgen⟩ := exists_generic_start hfan hτ hk
  set v : Space3 := u k - x₀ with hv
  set x : ℝ → Space3 := fun t => x₀ + t • v with hx
  set φ : ℝ → ℝ := fun t => fanFun T u g (x t) - inner ℝ (g τ) (x t) with hφ
  have hdist : ∀ t t' : ℝ, dist (x t') (x t) = |t' - t| * ‖v‖ := by
    intro t t'
    rw [dist_eq_norm]
    have : x t' - x t = (t' - t) • v := by simp only [hx, sub_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs]
  have hxaff : ∀ t1 t2 a b : ℝ, a + b = 1 → x (a * t1 + b * t2) = a • x t1 + b • x t2 := by
    intro t1 t2 a b hab
    simp only [hx, smul_add, smul_smul, add_smul]
    rw [← add_assoc, add_add_add_comm, ← add_smul, hab, one_smul]
    abel
  have hloc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0, ConvexOn ℝ (Set.Ioo (t - ε) (t + ε)) φ := by
    intro t ht
    obtain ⟨r, hr, hconv⟩ := hg.locally_convex hfan hneg (hgen t ht.2)
    refine ⟨r / (‖v‖ + 1), by positivity, convex_Ioo _ _, fun t1 ht1 t2 ht2 a b ha hb hab => ?_⟩
    have hball : ∀ t' ∈ Set.Ioo (t - r / (‖v‖ + 1)) (t + r / (‖v‖ + 1)), x t' ∈ Metric.ball (x t) r := by
      intro t' ht'
      rw [Metric.mem_ball, hdist]
      have h1 : |t' - t| < r / (‖v‖ + 1) := abs_sub_lt_iff.2 ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      have h2 : |t' - t| * ‖v‖ ≤ |t' - t| * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |t' - t| * (‖v‖ + 1) < r := by
        rwa [lt_div_iff₀ (by positivity)] at h1
      linarith
    have hc := hconv.2 (hball t1 ht1) (hball t2 ht2) ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    simp only [hφ]
    rw [hxaff t1 t2 a b hab]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  have hzero : ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, φ t = 0 := by
    obtain ⟨r, hr, hball⟩ := hfan.exists_ball_cones x₀
    refine ⟨r / (‖v‖ + 1), by positivity, fun t ht => ?_⟩
    have hd : dist (x t) (x 0) < r := by
      rw [hdist, sub_zero, abs_of_pos ht.1]
      have h3 : t * (‖v‖ + 1) < r := by rw [← lt_div_iff₀ (by positivity)]; exact ht.2
      nlinarith [norm_nonneg v]
    have hx0 : x 0 = x₀ := by simp [hx]
    rw [hx0] at hd
    obtain ⟨ρ, hρ, hx₀ρ, hxρ⟩ := hball (x t) hd
    rw [hx₀uniq ρ hρ hx₀ρ] at hxρ
    simp only [hφ]
    rw [hg.fanFun_eq hfan hτ hxρ, sub_self]
  obtain ⟨δ, hδ, hz⟩ := hzero
  have hnn := nonneg_of_locally_convex hloc hδ hz

  obtain ⟨r, hr, hray⟩ := hg.near_ray hfan hkσ
  by_contra hcon
  push Not at hcon
  set D := fanFun T u g (u k) - inner ℝ (g τ) (u k) with hD
  have hDneg : D < 0 := by linarith
  set C := ∑ ρ ∈ T, |inner ℝ (g ρ - g τ) v| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun ρ _ => abs_nonneg _
  set η := min (1 / 2) (min (r / (‖v‖ + 1)) (-D / (C + 1))) / 2 with hη
  have hm0 : 0 < min (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1))) :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos (by linarith) (by linarith)))
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 / 2 := by
    have := min_le_left (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1))); linarith
  have hηr : η < r / (‖v‖ + 1) := by
    have := min_le_right (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1)))
    have := min_le_left (r / (‖v‖ + 1)) (-D / (C + 1)); linarith
  have hηD : η < -D / (C + 1) := by
    have := min_le_right (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1)))
    have := min_le_right (r / (‖v‖ + 1)) (-D / (C + 1)); linarith
  have hxt : x (1 - η) = u k - η • v := by
    simp only [hx, hv, sub_smul, one_smul]; abel
  have hd : dist (x (1 - η)) (u k) < r := by
    rw [hxt, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη0]
    have h3 : η * (‖v‖ + 1) < r := by rw [← lt_div_iff₀ (by positivity)]; exact hηr
    nlinarith [norm_nonneg v]
  obtain ⟨ρ, hρ, hkρ, hval⟩ := hray _ hd
  have hφt := hnn (1 - η) ⟨by linarith, by linarith⟩
  have hHk : fanFun T u g (u k) = inner ℝ (g ρ) (u k) := hg.fanFun_eq hfan hρ (ray_mem_finCone hkρ)
  have hexp : φ (1 - η) = D - η * inner ℝ (g ρ - g τ) v := by
    simp only [hφ, hD]
    rw [hval, hHk, hxt, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_sub_left]
    ring
  have hle : |inner ℝ (g ρ - g τ) v| ≤ C :=
    Finset.single_le_sum (f := fun ρ => |inner ℝ (g ρ - g τ) v|) (fun _ _ => abs_nonneg _) hρ
  have h1 : η * (C + 1) < -D := by rw [← lt_div_iff₀ (by linarith)]; exact hηD
  have h2 : -(η * inner ℝ (g ρ - g τ) v) ≤ η * C := by
    have := neg_abs_le (inner ℝ (g ρ - g τ) v)
    nlinarith
  rw [hexp] at hφt
  nlinarith

theorem FanGradient.fanSupport (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) :
    ∃ h : ι → ℝ, FanSupport S u T W g h := by
  refine ⟨fun k => if hk : ∃ σ ∈ T, k ∈ σ then inner ℝ (u k) (g hk.choose) else 0, ?_, ?_, ?_⟩
  · intro τ hτ k hk
    have hex : ∃ σ ∈ T, k ∈ σ := ⟨τ, hτ, hk⟩
    simp only [dif_pos hex]
    exact hg.cont τ hτ _ hex.choose_spec.1 k hk hex.choose_spec.2
  · intro τ hτ k hk
    have hex : ∃ σ ∈ T, k ∈ σ := hused k hk
    simp only [dif_pos hex]
    have h1 := hg.inner_le hfan hneg hτ hk hex
    rw [hg.fanFun_eq hfan hex.choose_spec.1 (ray_mem_finCone hex.choose_spec.2)] at h1
    rw [real_inner_comm (u k), real_inner_comm (u k)] at h1
    exact h1
  · intro τ hτ τ' hτ' hne i hi j hj hij hi' hj'
    have hcard : ((τ'.erase i).erase j).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, hj'⟩),
        Finset.card_erase_of_mem hi', hfan.card τ' hτ']
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
    have hbmem : b ∈ (τ'.erase i).erase j := by rw [hb]; exact Finset.mem_singleton_self b
    simp only [Finset.mem_erase] at hbmem
    obtain ⟨hbj, hbi, hbτ'⟩ := hbmem
    have hiS := hfan.subset τ hτ hi
    have hjS := hfan.subset τ hτ hj
    rw [norm_sub_rev, hg.jump τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hbτ' hbi hbj, norm_smul,
      norm_orientedCross (hu i hiS) (hu j hjS), Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hneg i hiS j hjS hij])]

end

end FanConvexity
section FanCrossing

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

lemma vol3_comb_left (p q : ℝ) (x y b c : Space3) :
    vol3 (p • x + q • y) b c = p * vol3 x b c + q * vol3 y b c := by
  simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma vol3_comb_mid (p q : ℝ) (a x y c : Space3) :
    vol3 a (p • x + q • y) c = p * vol3 a x c + q * vol3 a y c := by
  simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma vol3_comb_right (p q : ℝ) (a b x y : Space3) :
    vol3 a b (p • x + q • y) = p * vol3 a b x + q * vol3 a b y := by
  simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma cramer3 (a b c z : Space3) :
    vol3 a b c • z = vol3 z b c • a + vol3 a z c • b + vol3 a b z • c := by
  ext k; fin_cases k <;> simp [vol3] <;> ring

lemma vol3_eq_inner_cross (a b z : Space3) : vol3 a b z = inner ℝ (cross3 a b) z :=
  (inner_cross3 a b z).symm

lemma vol3_cross_self (a b : Space3) : vol3 a b (cross3 a b) = ‖cross3 a b‖ ^ 2 := by
  rw [vol3_eq_inner_cross, real_inner_self_eq_norm_sq]

lemma vol3_two_form_ab (a b c x y : Space3) :
    vol3 x b c * vol3 a y c - vol3 y b c * vol3 a x c = vol3 a b c * vol3 x y c := by
  unfold vol3; ring

lemma vol3_two_form_bc (a b c x y : Space3) :
    vol3 a x c * vol3 a b y - vol3 a y c * vol3 a b x = vol3 a b c * vol3 x y a := by
  unfold vol3; ring

lemma vol3_two_form_ca (a b c x y : Space3) :
    vol3 a b x * vol3 y b c - vol3 a b y * vol3 x b c = vol3 a b c * vol3 x y b := by
  unfold vol3; ring

lemma vol3_wedge_first (a b c z : Space3) :
    vol3 a b c * vol3 z b (cross3 a b) =
      vol3 z b c * vol3 a b (cross3 a b) + vol3 a b z * vol3 c b (cross3 a b) := by
  simp only [vol3, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

lemma vol3_wedge_second (a b c z : Space3) :
    vol3 a b c * vol3 a z (cross3 a b) =
      vol3 a z c * vol3 a b (cross3 a b) + vol3 a b z * vol3 a c (cross3 a b) := by
  simp only [vol3, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

def stepCross (C0 C1 A0 A1 B0 B1 : ℝ) : ℝ :=
  if C0 < 0 ∧ 0 < C1 ∧ 0 < C1 * A0 - C0 * A1 ∧ 0 < C1 * B0 - C0 * B1 then 1
  else if C1 < 0 ∧ 0 < C0 ∧ 0 < C0 * A1 - C1 * A0 ∧ 0 < C0 * B1 - C1 * B0 then -1 else 0


private lemma twoSign {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : a*d-b*c < 0) :
    ((if 0 < b ∧ 0 < d then 1 else 0) - (if 0 < a ∧ 0 < c then 1 else 0) : ℝ) =
      (if a < 0 ∧ 0 < b then 1 else 0) + (if d < 0 ∧ 0 < c then -1 else 0) := by
  rcases ha.lt_or_gt with A|A <;> rcases hb.lt_or_gt with B|B <;>
    rcases hc.lt_or_gt with C|C <;> rcases hd.lt_or_gt with D|D <;>
    norm_num [A,B,C,D,A.not_gt,B.not_gt,C.not_gt,D.not_gt] <;> nlinarith

private lemma sameSign {a b c p q r : ℝ} (h : a*q + b*r + c*p = 0)
    (e : (0 < p ∧ 0 < q ∧ 0 < r) ∨ (p < 0 ∧ q < 0 ∧ r < 0)) :
    ¬ (0 < a ∧ 0 < b ∧ 0 < c) := by
  rintro ⟨ha,hb,hc⟩
  rcases e with ⟨x,y,z⟩|⟨x,y,z⟩ <;> nlinarith

private lemma dropSign {a b c p q r : ℝ} (h : a*q + b*r + c*p = 0)
    (e : (0 < q ∧ 0 < r ∧ p < 0) ∨ (q < 0 ∧ r < 0 ∧ 0 < p)) :
    (0 < a ∧ 0 < b ∧ 0 < c) ↔ (0 < a ∧ 0 < b) := by
  refine ⟨fun H => ⟨H.1,H.2.1⟩,fun H => ⟨H.1,H.2,?_⟩⟩
  obtain ⟨ha,hb⟩ := H
  rcases e with ⟨x,y,z⟩|⟨x,y,z⟩ <;> by_contra! hh <;> nlinarith


theorem step_indicator_eq {A0 A1 B0 B1 C0 C1 : ℝ} (hA0 : A0 ≠ 0) (hA1 : A1 ≠ 0) (hB0 : B0 ≠ 0)
    (hB1 : B1 ≠ 0) (hC0 : C0 ≠ 0) (hC1 : C1 ≠ 0) (h1 : A0 * B1 - A1 * B0 ≠ 0)
    (h2 : B0 * C1 - B1 * C0 ≠ 0) (h3 : C0 * A1 - C1 * A0 ≠ 0) :
    ((if 0 < A1 ∧ 0 < B1 ∧ 0 < C1 then 1 else 0) -
        (if 0 < A0 ∧ 0 < B0 ∧ 0 < C0 then 1 else 0) : ℝ) =
      stepCross A0 A1 B0 B1 C0 C1 + stepCross B0 B1 C0 C1 A0 A1 +
        stepCross C0 C1 A0 A1 B0 B1 := by
  have e1 : A1 * (B0 * C1 - B1 * C0) + B1 * (C0 * A1 - C1 * A0) +
      C1 * (A0 * B1 - A1 * B0) = 0 := by ring
  have e0 : A0 * (B0 * C1 - B1 * C0) + B0 * (C0 * A1 - C1 * A0) +
      C0 * (A0 * B1 - A1 * B0) = 0 := by ring
  unfold stepCross
  have r1 : A1 * B0 - A0 * B1 = -(A0 * B1 - A1 * B0) := by ring
  have r2 : A1 * C0 - A0 * C1 = (C0 * A1 - C1 * A0) := by ring
  have r3 : B1 * C0 - B0 * C1 = -(B0 * C1 - B1 * C0) := by ring
  have r4 : B1 * A0 - B0 * A1 = (A0 * B1 - A1 * B0) := by ring
  have r5 : C1 * A0 - C0 * A1 = -(C0 * A1 - C1 * A0) := by ring
  have r6 : C1 * B0 - C0 * B1 = (B0 * C1 - B1 * C0) := by ring
  have s1 : A0 * C1 - A1 * C0 = -(C0 * A1 - C1 * A0) := by ring
  have s3 : B0 * A1 - B1 * A0 = -(A0 * B1 - A1 * B0) := by ring
  have s5 : C0 * B1 - C1 * B0 = -(B0 * C1 - B1 * C0) := by ring
  rw [r1, r2, r3, r4, r5, r6, s1, s3, s5]
  generalize A0 * B1 - A1 * B0 = p at *
  generalize B0 * C1 - B1 * C0 = q at *
  generalize C0 * A1 - C1 * A0 = r at *
  have ep : A0 * B1 - A1 * B0 = p := by linarith only [r1]
  have eq : B0 * C1 - B1 * C0 = q := by linarith only [r3]
  have er : C0 * A1 - C1 * A0 = r := by linarith only [r5]
  rcases h1.lt_or_gt with P|P <;> rcases h2.lt_or_gt with Q|Q <;> rcases h3.lt_or_gt with R|R <;>
    simp only [neg_pos, P,Q,R,P.not_gt,Q.not_gt,R.not_gt,and_true,and_false,
      if_false,add_zero,zero_add]
  · simp [sameSign e0 (Or.inr ⟨P,Q,R⟩),sameSign e1 (Or.inr ⟨P,Q,R⟩)]
  · have d0 := dropSign (a := C0) (b := A0) (c := B0) (q := p) (r := q) (p := r)
      (by linarith only [e0]) (Or.inr ⟨P,Q,R⟩)
    have d1 := dropSign (a := C1) (b := A1) (c := B1) (q := p) (r := q) (p := r)
      (by linarith only [e1]) (Or.inr ⟨P,Q,R⟩)
    have hd0 : (0 < A0 ∧ 0 < B0 ∧ 0 < C0) ↔ (0 < A0 ∧ 0 < C0) := by simpa only [and_comm,and_left_comm,and_assoc] using d0
    have hd1 : (0 < A1 ∧ 0 < B1 ∧ 0 < C1) ↔ (0 < A1 ∧ 0 < C1) := by simpa only [and_comm,and_left_comm,and_assoc] using d1
    simp only [hd0, hd1]
    simpa only [add_comm] using twoSign hA0 hA1 hC0 hC1 (by linarith only [er,R])
  · have d0 := dropSign (a := B0) (b := C0) (c := A0) (q := r) (r := p) (p := q)
      (by linarith only [e0]) (Or.inr ⟨R,P,Q⟩)
    have d1 := dropSign (a := B1) (b := C1) (c := A1) (q := r) (r := p) (p := q)
      (by linarith only [e1]) (Or.inr ⟨R,P,Q⟩)
    have hd0 : (0 < A0 ∧ 0 < B0 ∧ 0 < C0) ↔ (0 < C0 ∧ 0 < B0) := by simpa only [and_comm,and_left_comm,and_assoc] using d0
    have hd1 : (0 < A1 ∧ 0 < B1 ∧ 0 < C1) ↔ (0 < C1 ∧ 0 < B1) := by simpa only [and_comm,and_left_comm,and_assoc] using d1
    simp only [hd0, hd1]
    simpa only [add_comm] using twoSign hC0 hC1 hB0 hB1 (by linarith only [eq,Q])
  · have d0 := dropSign (a := A0) (b := B0) (c := C0) (q := q) (r := r) (p := p)
      (by linarith only [e0]) (Or.inl ⟨Q,R,P⟩)
    have d1 := dropSign (a := A1) (b := B1) (c := C1) (q := q) (r := r) (p := p)
      (by linarith only [e1]) (Or.inl ⟨Q,R,P⟩)
    have hd0 : (0 < A0 ∧ 0 < B0 ∧ 0 < C0) ↔ (0 < A0 ∧ 0 < B0) := by simpa only [and_comm,and_left_comm,and_assoc] using d0
    have hd1 : (0 < A1 ∧ 0 < B1 ∧ 0 < C1) ↔ (0 < A1 ∧ 0 < B1) := by simpa only [and_comm,and_left_comm,and_assoc] using d1
    simp only [hd0, hd1]
    simpa only [add_comm] using twoSign hA0 hA1 hB0 hB1 (by linarith only [ep,P])
  · have d0 := dropSign (a := A0) (b := B0) (c := C0) (q := q) (r := r) (p := p)
      (by linarith only [e0]) (Or.inr ⟨Q,R,P⟩)
    have d1 := dropSign (a := A1) (b := B1) (c := C1) (q := q) (r := r) (p := p)
      (by linarith only [e1]) (Or.inr ⟨Q,R,P⟩)
    have hd0 : (0 < A0 ∧ 0 < B0 ∧ 0 < C0) ↔ (0 < B0 ∧ 0 < A0) := by simpa only [and_comm,and_left_comm,and_assoc] using d0
    have hd1 : (0 < A1 ∧ 0 < B1 ∧ 0 < C1) ↔ (0 < B1 ∧ 0 < A1) := by simpa only [and_comm,and_left_comm,and_assoc] using d1
    simp only [hd0, hd1]
    simpa only [add_comm] using twoSign hB0 hB1 hA0 hA1 (by linarith only [ep,P])
  · have d0 := dropSign (a := B0) (b := C0) (c := A0) (q := r) (r := p) (p := q)
      (by linarith only [e0]) (Or.inl ⟨R,P,Q⟩)
    have d1 := dropSign (a := B1) (b := C1) (c := A1) (q := r) (r := p) (p := q)
      (by linarith only [e1]) (Or.inl ⟨R,P,Q⟩)
    have hd0 : (0 < A0 ∧ 0 < B0 ∧ 0 < C0) ↔ (0 < B0 ∧ 0 < C0) := by simpa only [and_comm,and_left_comm,and_assoc] using d0
    have hd1 : (0 < A1 ∧ 0 < B1 ∧ 0 < C1) ↔ (0 < B1 ∧ 0 < C1) := by simpa only [and_comm,and_left_comm,and_assoc] using d1
    simp only [hd0, hd1]
    simpa only [add_comm] using twoSign hB0 hB1 hC0 hC1 (by linarith only [eq,Q])
  · have d0 := dropSign (a := C0) (b := A0) (c := B0) (q := p) (r := q) (p := r)
      (by linarith only [e0]) (Or.inl ⟨P,Q,R⟩)
    have d1 := dropSign (a := C1) (b := A1) (c := B1) (q := p) (r := q) (p := r)
      (by linarith only [e1]) (Or.inl ⟨P,Q,R⟩)
    have hd0 : (0 < A0 ∧ 0 < B0 ∧ 0 < C0) ↔ (0 < C0 ∧ 0 < A0) := by simpa only [and_comm,and_left_comm,and_assoc] using d0
    have hd1 : (0 < A1 ∧ 0 < B1 ∧ 0 < C1) ↔ (0 < C1 ∧ 0 < A1) := by simpa only [and_comm,and_left_comm,and_assoc] using d1
    simp only [hd0, hd1]
    simpa only [add_comm] using twoSign hC0 hC1 hA0 hA1 (by linarith only [er,R])
  · simp [sameSign e0 (Or.inl ⟨P,Q,R⟩),sameSign e1 (Or.inl ⟨P,Q,R⟩)]

def wedgeCross (a b x y : Space3) : ℝ :=
  if vol3 a b x < 0 ∧ 0 < vol3 a b y ∧
      0 < vol3 (vol3 a b y • x - vol3 a b x • y) b (cross3 a b) ∧
      0 < vol3 a (vol3 a b y • x - vol3 a b x • y) (cross3 a b) then 1
  else if vol3 a b y < 0 ∧ 0 < vol3 a b x ∧
      vol3 (vol3 a b y • x - vol3 a b x • y) b (cross3 a b) < 0 ∧
      vol3 a (vol3 a b y • x - vol3 a b x • y) (cross3 a b) < 0 then -1 else 0

def sgnR (D : ℝ) : ℝ := if 0 < D then 1 else -1

lemma sgnR_mul_self (D : ℝ) : sgnR D * sgnR D = 1 := by
  unfold sgnR; split_ifs <;> norm_num

def inCone3 (a b c z : Space3) : Prop :=
  0 < vol3 a b c * vol3 z b c ∧ 0 < vol3 a b c * vol3 a z c ∧ 0 < vol3 a b c * vol3 a b z

lemma iff_of_pos_mul {D X : ℝ} (hD : 0 < D) : (0 < D * X ↔ 0 < X) ∧ (D * X < 0 ↔ X < 0) :=
  ⟨⟨fun h => pos_of_mul_pos_right h hD.le, fun h => mul_pos hD h⟩,
    ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hD h⟩⟩

lemma iff_of_neg_mul {D X : ℝ} (hD : D < 0) : (0 < D * X ↔ X < 0) ∧ (D * X < 0 ↔ 0 < X) :=
  ⟨⟨fun h => by nlinarith, fun h => mul_pos_of_neg_of_neg hD h⟩,
    ⟨fun h => by nlinarith, fun h => mul_neg_of_neg_of_pos hD h⟩⟩

lemma ite_three_congr {P1 P2 Q1 Q2 : Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
    [Decidable Q2] (h1 : P1 ↔ Q1) (h2 : P2 ↔ Q2) :
    (if P1 then (1 : ℝ) else if P2 then -1 else 0) = if Q1 then 1 else if Q2 then -1 else 0 := by
  by_cases a : P1
  · rw [if_pos a, if_pos (h1.1 a)]
  · rw [if_neg a, if_neg (fun b => a (h1.2 b))]
    by_cases c : P2
    · rw [if_pos c, if_pos (h2.1 c)]
    · rw [if_neg c, if_neg (fun b => c (h2.2 b))]

lemma ite_three_neg {P1 P2 Q1 Q2 : Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
    [Decidable Q2] (h1 : P1 ↔ Q2) (h2 : P2 ↔ Q1) (hex : ¬ (Q1 ∧ Q2)) :
    (if P1 then (1 : ℝ) else if P2 then -1 else 0) =
      -1 * if Q1 then 1 else if Q2 then -1 else 0 := by
  by_cases a : Q1
  · have : ¬ Q2 := fun b => hex ⟨a, b⟩
    rw [if_neg (fun b => this (h1.1 b)), if_pos (h2.2 a), if_pos a]; ring
  · rw [if_neg a]
    by_cases c : Q2
    · rw [if_pos (h1.2 c), if_pos c]; ring
    · rw [if_neg (fun b => c (h1.1 b)), if_neg (fun b => a (h2.1 b)), if_neg c]; ring

lemma wedge_sign_abstract {D M p q Z1 Z2 X Y : ℝ} (hD : D ≠ 0) (hM : 0 < M)
    (hZ1 : D * Z1 = M * X) (hZ2 : D * Z2 = M * Y) :
    (if p < 0 ∧ 0 < q ∧ 0 < Z1 ∧ 0 < Z2 then (1 : ℝ)
      else if q < 0 ∧ 0 < p ∧ Z1 < 0 ∧ Z2 < 0 then -1 else 0) =
    sgnR D * (if D * p < 0 ∧ 0 < D * q ∧ 0 < D ^ 2 * X ∧ 0 < D ^ 2 * Y then 1
      else if D * q < 0 ∧ 0 < D * p ∧ 0 < D ^ 2 * (-X) ∧ 0 < D ^ 2 * (-Y) then -1 else 0) := by
  have hD2 : 0 < D ^ 2 := by positivity
  have jX := iff_of_pos_mul hD2 (X := X)
  have jX' := iff_of_pos_mul hD2 (X := -X)
  have jY := iff_of_pos_mul hD2 (X := Y)
  have jY' := iff_of_pos_mul hD2 (X := -Y)
  rw [neg_pos] at jX' jY'
  have kX := iff_of_pos_mul hM (X := X)
  have kY := iff_of_pos_mul hM (X := Y)
  rcases hD.lt_or_gt with hneg | hpos
  · have hs : sgnR D = -1 := by unfold sgnR; rw [if_neg (by linarith)]
    rw [hs]
    have i1 := iff_of_neg_mul hneg (X := p)
    have i2 := iff_of_neg_mul hneg (X := q)
    have iZ1 : (0 < Z1 ↔ X < 0) ∧ (Z1 < 0 ↔ 0 < X) := by
      have := iff_of_neg_mul hneg (X := Z1)
      rw [hZ1, kX.1, kX.2] at this
      exact ⟨this.2.symm, this.1.symm⟩
    have iZ2 : (0 < Z2 ↔ Y < 0) ∧ (Z2 < 0 ↔ 0 < Y) := by
      have := iff_of_neg_mul hneg (X := Z2)
      rw [hZ2, kY.1, kY.2] at this
      exact ⟨this.2.symm, this.1.symm⟩
    refine ite_three_neg ?_ ?_ ?_
    · simp only [i1.1, i2.2, iZ1.1, iZ2.1, jX'.1, jY'.1]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩⟩
    · simp only [i1.2, i2.1, iZ1.2, iZ2.2, jX.1, jY.1]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩⟩
    · rintro ⟨⟨h1, -⟩, ⟨-, h2, -⟩⟩; linarith
  · have hs : sgnR D = 1 := by unfold sgnR; rw [if_pos hpos]
    rw [hs, one_mul]
    have i1 := iff_of_pos_mul hpos (X := p)
    have i2 := iff_of_pos_mul hpos (X := q)
    have iZ1 : (0 < Z1 ↔ 0 < X) ∧ (Z1 < 0 ↔ X < 0) := by
      have := iff_of_pos_mul hpos (X := Z1)
      rw [hZ1, kX.1, kX.2] at this
      exact ⟨this.1.symm, this.2.symm⟩
    have iZ2 : (0 < Z2 ↔ 0 < Y) ∧ (Z2 < 0 ↔ Y < 0) := by
      have := iff_of_pos_mul hpos (X := Z2)
      rw [hZ2, kY.1, kY.2] at this
      exact ⟨this.1.symm, this.2.symm⟩
    refine ite_three_congr ?_ ?_
    · simp only [i1.2, i2.1, iZ1.1, iZ2.1, jX.1, jY.1]
    · simp only [i1.1, i2.2, iZ1.2, iZ2.2, jX'.1, jY'.1]

lemma cross3_ne_zero_of_vol3 {a b c : Space3} (hD : vol3 a b c ≠ 0) : cross3 a b ≠ 0 := by
  intro h; apply hD; rw [vol3_eq_inner_cross, h, inner_zero_left]

lemma vol3_cross_pos {a b : Space3} (h : cross3 a b ≠ 0) : 0 < vol3 a b (cross3 a b) := by
  rw [vol3_cross_self]; positivity

theorem wedgeCross_eq_stepCross {a b c : Space3} (hD : vol3 a b c ≠ 0) (x y : Space3) :
    wedgeCross a b x y = sgnR (vol3 a b c) *
      stepCross (vol3 a b c * vol3 a b x) (vol3 a b c * vol3 a b y)
        (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c)
        (vol3 a b c * vol3 a x c) (vol3 a b c * vol3 a y c) := by
  have hz' : vol3 a b y • x - vol3 a b x • y = vol3 a b y • x + (-vol3 a b x) • y := by
    rw [neg_smul, sub_eq_add_neg]
  have hFc : vol3 a b (vol3 a b y • x - vol3 a b x • y) = 0 := by
    rw [hz', vol3_comb_right]; ring
  have hZ1 : vol3 a b c * vol3 (vol3 a b y • x - vol3 a b x • y) b (cross3 a b) =
      vol3 a b (cross3 a b) * (vol3 a b y * vol3 x b c - vol3 a b x * vol3 y b c) := by
    rw [vol3_wedge_first, hFc, hz', vol3_comb_left]; ring
  have hZ2 : vol3 a b c * vol3 a (vol3 a b y • x - vol3 a b x • y) (cross3 a b) =
      vol3 a b (cross3 a b) * (vol3 a b y * vol3 a x c - vol3 a b x * vol3 a y c) := by
    rw [vol3_wedge_second, hFc, hz', vol3_comb_mid]; ring
  have key := wedge_sign_abstract (p := vol3 a b x) (q := vol3 a b y) hD
    (vol3_cross_pos (cross3_ne_zero_of_vol3 hD)) hZ1 hZ2
  unfold wedgeCross stepCross
  rw [key]
  congr 2 <;> ring_nf

lemma ite_inCone3 (a b c z : Space3) : (if inCone3 a b c z then (1 : ℝ) else 0) =
    if 0 < vol3 a b c * vol3 z b c ∧ 0 < vol3 a b c * vol3 a z c ∧ 0 < vol3 a b c * vol3 a b z
    then 1 else 0 :=
  if_congr Iff.rfl rfl rfl

theorem inCone3_step {a b c x y : Space3} (hD : vol3 a b c ≠ 0)
    (hxa : vol3 x b c ≠ 0) (hxb : vol3 a x c ≠ 0) (hxc : vol3 a b x ≠ 0)
    (hya : vol3 y b c ≠ 0) (hyb : vol3 a y c ≠ 0) (hyc : vol3 a b y ≠ 0)
    (hxy_a : vol3 x y a ≠ 0) (hxy_b : vol3 x y b ≠ 0) (hxy_c : vol3 x y c ≠ 0) :
    ((if inCone3 a b c y then 1 else 0) - (if inCone3 a b c x then 1 else 0) : ℝ) =
      sgnR (vol3 a b c) * (wedgeCross a b x y + wedgeCross b c x y + wedgeCross c a x y) := by
  have c1 : vol3 b c a = vol3 a b c := by unfold vol3; ring
  have c2 : vol3 c a b = vol3 a b c := by unfold vol3; ring
  have e1 := wedgeCross_eq_stepCross hD x y
  have e2 := wedgeCross_eq_stepCross (a := b) (b := c) (c := a) (by rw [c1]; exact hD) x y
  have e3 := wedgeCross_eq_stepCross (a := c) (b := a) (c := b) (by rw [c2]; exact hD) x y
  have r1 : vol3 b c x = vol3 x b c := by unfold vol3; ring
  have r2 : vol3 b c y = vol3 y b c := by unfold vol3; ring
  have r3 : vol3 x c a = vol3 a x c := by unfold vol3; ring
  have r4 : vol3 y c a = vol3 a y c := by unfold vol3; ring
  have r5 : vol3 b x a = vol3 a b x := by unfold vol3; ring
  have r6 : vol3 b y a = vol3 a b y := by unfold vol3; ring
  have r7 : vol3 c a x = vol3 a x c := by unfold vol3; ring
  have r8 : vol3 c a y = vol3 a y c := by unfold vol3; ring
  have r9 : vol3 x a b = vol3 a b x := by unfold vol3; ring
  have r10 : vol3 y a b = vol3 a b y := by unfold vol3; ring
  have r11 : vol3 c x b = vol3 x b c := by unfold vol3; ring
  have r12 : vol3 c y b = vol3 y b c := by unfold vol3; ring
  rw [c1, r1, r2, r3, r4, r5, r6] at e2
  rw [c2, r7, r8, r9, r10, r11, r12] at e3
  rw [e1, e2, e3]
  have hstep := step_indicator_eq (A0 := vol3 a b c * vol3 x b c) (A1 := vol3 a b c * vol3 y b c)
    (B0 := vol3 a b c * vol3 a x c) (B1 := vol3 a b c * vol3 a y c)
    (C0 := vol3 a b c * vol3 a b x) (C1 := vol3 a b c * vol3 a b y)
    (mul_ne_zero hD hxa) (mul_ne_zero hD hya) (mul_ne_zero hD hxb) (mul_ne_zero hD hyb)
    (mul_ne_zero hD hxc) (mul_ne_zero hD hyc)
    (by
      have : vol3 a b c * vol3 x b c * (vol3 a b c * vol3 a y c) -
          vol3 a b c * vol3 y b c * (vol3 a b c * vol3 a x c) =
          vol3 a b c ^ 2 * (vol3 a b c * vol3 x y c) := by
        linear_combination vol3 a b c ^ 2 * vol3_two_form_ab a b c x y
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_c))
    (by
      have : vol3 a b c * vol3 a x c * (vol3 a b c * vol3 a b y) -
          vol3 a b c * vol3 a y c * (vol3 a b c * vol3 a b x) =
          vol3 a b c ^ 2 * (vol3 a b c * vol3 x y a) := by
        linear_combination vol3 a b c ^ 2 * vol3_two_form_bc a b c x y
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_a))
    (by
      have : vol3 a b c * vol3 a b x * (vol3 a b c * vol3 y b c) -
          vol3 a b c * vol3 a b y * (vol3 a b c * vol3 x b c) =
          vol3 a b c ^ 2 * (vol3 a b c * vol3 x y b) := by
        linear_combination vol3 a b c ^ 2 * vol3_two_form_ca a b c x y
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_b))
  rw [ite_inCone3, ite_inCone3]
  have := sgnR_mul_self (vol3 a b c)
  linear_combination hstep - (stepCross (vol3 a b c * vol3 a b x) (vol3 a b c * vol3 a b y)
    (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c) (vol3 a b c * vol3 a x c)
    (vol3 a b c * vol3 a y c) +
    stepCross (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c) (vol3 a b c * vol3 a x c)
      (vol3 a b c * vol3 a y c) (vol3 a b c * vol3 a b x) (vol3 a b c * vol3 a b y) +
    stepCross (vol3 a b c * vol3 a x c) (vol3 a b c * vol3 a y c) (vol3 a b c * vol3 a b x)
      (vol3 a b c * vol3 a b y) (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c)) * this

lemma vol3_smul_left (r : ℝ) (w b c : Space3) : vol3 (r • w) b c = r * vol3 w b c := by
  simp only [vol3, PiLp.smul_apply, smul_eq_mul]; ring

lemma vol3_smul_mid (r : ℝ) (a w c : Space3) : vol3 a (r • w) c = r * vol3 a w c := by
  simp only [vol3, PiLp.smul_apply, smul_eq_mul]; ring

lemma seg_point_eq {p q : ℝ} (hpq : q - p ≠ 0) (x y : Space3) :
    q • x - p • y = (q - p) • (x + (-p / (q - p)) • (y - x)) := by
  ext k
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  ring

theorem wedgeCross_ne_zero {a b x y : Space3} (h : wedgeCross a b x y ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x + t • (y - x) = α • a + β • b := by
  set p := vol3 a b x
  set q := vol3 a b y
  set N := cross3 a b
  set z := q • x - p • y with hz
  have hz' : z = q • x + (-p) • y := by rw [hz, neg_smul, sub_eq_add_neg]
  have hFc : vol3 a b z = 0 := by rw [hz', vol3_comb_right]; ring
  have key : vol3 a b N • z = vol3 z b N • a + vol3 a z N • b := by
    rw [cramer3 a b N z, hFc, zero_smul, add_zero]
  have hNpos : ∀ r : ℝ, r ≠ 0 → vol3 z b N = r → 0 < vol3 a b N := by
    intro r hr hzr
    refine vol3_cross_pos fun hN0 => hr ?_
    rw [← hzr, show N = cross3 a b from rfl, hN0]; unfold vol3; simp
  unfold wedgeCross at h
  have main : ∀ (hpq : q - p ≠ 0), 0 < vol3 a b N →
      0 ≤ vol3 z b N / (vol3 a b N * (q - p)) → 0 ≤ vol3 a z N / (vol3 a b N * (q - p)) →
      0 ≤ -p / (q - p) → -p / (q - p) ≤ 1 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x + t • (y - x) = α • a + β • b := by
    intro hpq hM hα hβ ht0 ht1
    refine ⟨-p / (q - p), ht0, ht1, _, _, hα, hβ, ?_⟩
    have e := seg_point_eq hpq x y
    rw [← hz] at e
    have : (vol3 a b N * (q - p)) • (x + (-p / (q - p)) • (y - x)) =
        vol3 z b N • a + vol3 a z N • b := by
      rw [mul_smul, ← e, key]
    have hne : vol3 a b N * (q - p) ≠ 0 := mul_ne_zero hM.ne' hpq
    calc x + (-p / (q - p)) • (y - x)
        = (vol3 a b N * (q - p))⁻¹ • ((vol3 a b N * (q - p)) •
          (x + (-p / (q - p)) • (y - x))) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by
          rw [this, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  split_ifs at h with h1 h2
  · obtain ⟨hp, hq, hZ1, hZ2⟩ := h1
    have hM := hNpos _ hZ1.ne' rfl
    have hqp : 0 < q - p := by linarith
    refine main hqp.ne' hM (div_nonneg hZ1.le (by positivity)) (div_nonneg hZ2.le (by positivity))
      (div_nonneg (by linarith) hqp.le) ?_
    rw [div_le_one hqp]; linarith
  · obtain ⟨hq, hp, hZ1, hZ2⟩ := h2
    have hM := hNpos _ hZ1.ne rfl
    have hqp : q - p < 0 := by linarith
    refine main hqp.ne hM (div_nonneg_of_nonpos hZ1.le (mul_neg_of_pos_of_neg hM hqp).le)
      (div_nonneg_of_nonpos hZ2.le (mul_neg_of_pos_of_neg hM hqp).le)
      (div_nonneg_of_nonpos (by linarith) hqp.le) ?_
    rw [div_le_one_of_neg hqp]; linarith
  · exact absurd rfl h

theorem wedgeCross_eq_one {a b x y : Space3} (hp : vol3 a b x < 0) (hq : 0 < vol3 a b y)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < vol3 (x + t • (y - x)) b (cross3 a b) ∧
      0 < vol3 a (x + t • (y - x)) (cross3 a b)) : wedgeCross a b x y = 1 := by
  have hqp : 0 < vol3 a b y - vol3 a b x := by linarith
  have e := seg_point_eq hqp.ne' x y
  have ht0 : 0 ≤ -vol3 a b x / (vol3 a b y - vol3 a b x) := div_nonneg (by linarith) hqp.le
  have ht1 : -vol3 a b x / (vol3 a b y - vol3 a b x) ≤ 1 := by rw [div_le_one hqp]; linarith
  obtain ⟨h1, h2⟩ := hseg _ ht0 ht1
  unfold wedgeCross
  rw [if_pos ⟨hp, hq, by rw [e, vol3_smul_left]; exact mul_pos hqp h1,
    by rw [e, vol3_smul_mid]; exact mul_pos hqp h2⟩]

theorem wedgeCross_eq_neg_one {a b x y : Space3} (hp : 0 < vol3 a b x) (hq : vol3 a b y < 0)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < vol3 (x + t • (y - x)) b (cross3 a b) ∧
      0 < vol3 a (x + t • (y - x)) (cross3 a b)) : wedgeCross a b x y = -1 := by
  have hqp : vol3 a b y - vol3 a b x < 0 := by linarith
  have e := seg_point_eq hqp.ne x y
  have ht0 : 0 ≤ -vol3 a b x / (vol3 a b y - vol3 a b x) :=
    div_nonneg_of_nonpos (by linarith) hqp.le
  have ht1 : -vol3 a b x / (vol3 a b y - vol3 a b x) ≤ 1 := by
    rw [div_le_one_of_neg hqp]; linarith
  obtain ⟨h1, h2⟩ := hseg _ ht0 ht1
  unfold wedgeCross
  rw [if_neg (fun h => by linarith [h.1]), if_pos ⟨hq, hp,
    by rw [e, vol3_smul_left]; exact mul_neg_of_neg_of_pos hqp h1,
    by rw [e, vol3_smul_mid]; exact mul_neg_of_neg_of_pos hqp h2⟩]

open MeasureTheory in

theorem exists_avoid_planes {U : Set Space3} (hU : IsOpen U) (hne : U.Nonempty)
    (Ns : Finset Space3) : ∃ x ∈ U, ∀ n ∈ Ns, n ≠ 0 → inner ℝ n x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hnull : ∀ n ∈ Ns, n ≠ 0 → volume {x : Space3 | inner ℝ n x = 0} = 0 := by
    intro n _ hn
    have hker : {x : Space3 | inner ℝ n x = 0} = (LinearMap.ker (innerₛₗ ℝ n) : Set Space3) := by
      ext x; simp
    rw [hker]
    apply Measure.addHaar_submodule
    intro htop
    have : n ∈ LinearMap.ker (innerₛₗ ℝ n) := by rw [htop]; trivial
    simp at this
    exact hn this
  have hsub : U ⊆ ⋃ n ∈ Ns.filter (· ≠ 0), {x : Space3 | inner ℝ n x = 0} := by
    intro x hx
    obtain ⟨n, hn, hn0, hx0⟩ := hcon x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter]
    exact ⟨n, ⟨hn, hn0⟩, hx0⟩
  have h0 : volume (⋃ n ∈ Ns.filter (· ≠ 0), {x : Space3 | inner ℝ n x = 0}) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) (zero_le)
    rw [Finset.sum_eq_zero]
    intro n hn
    rw [Finset.mem_filter] at hn
    exact hnull n hn.1 hn.2
  have hpos := hU.measure_pos volume hne
  exact hpos.ne' (measure_mono_null hsub h0)

end

end FanCrossing

end E99.SecondOrder
namespace E99.SecondOrder

section FanIntegration

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

lemma cross3_add_right (a b c : Space3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma cross3_smul_right (a b : Space3) (r : ℝ) : cross3 a (r • b) = r • cross3 a b := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma cross3_zero_right (a : Space3) : cross3 a 0 = 0 := by
  ext k; fin_cases k <;> simp [cross3]

lemma cross3_self (a : Space3) : cross3 a a = 0 := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma cross3_sum_right (a : Space3) (s : Finset ι) (c : ι → ℝ) (v : ι → Space3) :
    cross3 a (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • cross3 a (v j) := by
  induction s using Finset.induction_on with
  | empty => simp [cross3_zero_right]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, cross3_add_right, cross3_smul_right, ih]

lemma cross3_sum_left (a : Space3) (s : Finset ι) (c : ι → ℝ) (v : ι → Space3) :
    cross3 (∑ j ∈ s, c j • v j) a = ∑ j ∈ s, c j • cross3 (v j) a := by
  rw [cross3_swap, cross3_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cross3_swap a (v j), smul_neg]

variable (S : Finset ι) (u : ι → Space3) (W : ι → ι → ℝ) (d : Space3)

def fanPot (x : Space3) : Space3 :=
  ∑ i ∈ S, ∑ j ∈ S, if inCone3 (u i) (u j) d x then
    (-(1 / 2) * W i j * sgnR (vol3 (u i) (u j) d)) • cross3 (u i) (u j) else 0

def GenPt (x : Space3) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) x ≠ 0) ∧
    ∀ i ∈ S, vol3 (u i) x d ≠ 0

def GenPair (x y : Space3) : Prop :=
  GenPt S u d x ∧ GenPt S u d y ∧ (∀ i ∈ S, vol3 x y (u i) ≠ 0) ∧ vol3 x y d ≠ 0

variable {S u W d}

lemma ite_sub_ite_smul (P Q : Prop) [Decidable P] [Decidable Q] (v : Space3) :
    ((if P then v else 0) - if Q then v else 0) =
      ((if P then (1 : ℝ) else 0) - if Q then 1 else 0) • v := by
  split_ifs <;> simp

theorem fanPot_sub (hd : ∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) d ≠ 0)
    (hWs : ∀ i j, W i j = W j i) (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) {x y : Space3}
    (hxy : GenPair S u d x y) :
    fanPot S u W d y - fanPot S u W d x =
      ∑ i ∈ S, ∑ j ∈ S, (-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) • cross3 (u i) (u j) := by
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hxyu, hxyd⟩ := hxy
  have hterm : ∀ i ∈ S, ∀ j ∈ S,
      ((if inCone3 (u i) (u j) d y then
        (-(1 / 2) * W i j * sgnR (vol3 (u i) (u j) d)) • cross3 (u i) (u j) else 0) -
      if inCone3 (u i) (u j) d x then
        (-(1 / 2) * W i j * sgnR (vol3 (u i) (u j) d)) • cross3 (u i) (u j) else 0) =
      (-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) • cross3 (u i) (u j) +
      (-(1 / 2) * wedgeCross (u j) d x y) • (W i j • cross3 (u i) (u j)) +
      (-(1 / 2) * wedgeCross d (u i) x y) • (W i j • cross3 (u i) (u j)) := by
    intro i hi j hj
    rw [ite_sub_ite_smul]
    by_cases hN : cross3 (u i) (u j) = 0
    · simp [hN]
    have hD := hd i hi j hj hN
    have swap : ∀ z, vol3 z (u j) d = -vol3 (u j) z d := fun z => by unfold vol3; ring
    have step := inCone3_step (x := x) (y := y) hD
      (by rw [swap]; exact neg_ne_zero.2 (hx2 j hj)) (hx2 i hi) (hx1 i hi j hj hN)
      (by rw [swap]; exact neg_ne_zero.2 (hy2 j hj)) (hy2 i hi) (hy1 i hi j hj hN)
      (hxyu i hi) (hxyu j hj) hxyd
    rw [step, smul_smul]
    have hs := sgnR_mul_self (vol3 (u i) (u j) d)
    simp only [smul_smul, ← add_smul]
    congr 1
    linear_combination (-(1 / 2) * W i j * (wedgeCross (u i) (u j) x y +
      wedgeCross (u j) d x y + wedgeCross d (u i) x y)) * hs
  unfold fanPot
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj]
  simp only [Finset.sum_add_distrib]
  have h3 : ∑ i ∈ S, ∑ j ∈ S,
      (-(1 / 2) * wedgeCross d (u i) x y) • (W i j • cross3 (u i) (u j)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.smul_sum, ← cross3_sum_right, hker i hi, cross3_zero_right, smul_zero]
  have h2 : ∑ i ∈ S, ∑ j ∈ S,
      (-(1 / 2) * wedgeCross (u j) d x y) • (W i j • cross3 (u i) (u j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.smul_sum]
    have : ∑ i ∈ S, W i j • cross3 (u i) (u j) = cross3 (∑ i ∈ S, W j i • u i) (u j) := by
      rw [cross3_sum_left]
      exact Finset.sum_congr rfl fun i _ => by rw [hWs]
    rw [this, hker j hj, cross3_swap, cross3_zero_right, neg_zero, smul_zero]
  rw [h2, h3, add_zero, add_zero]

end

end FanIntegration
section FanCones

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*} {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}

lemma cross3_zero_left (a : Space3) : cross3 0 a = 0 := by
  ext k; fin_cases k <;> simp [cross3]

lemma cross3_cross3_self (a b : Space3) :
    cross3 (cross3 a b) a = (inner ℝ a a) • b - (inner ℝ a b) • a := by
  rw [inner_eq_coords a a, inner_eq_coords a b]
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma vol3_ne_zero_of_indep {a b c : Space3} (h : LinearIndependent ℝ ![a, b, c]) :
    vol3 a b c ≠ 0 := by
  intro h0
  have hab : cross3 a b = 0 := eq_zero_of_inner_three h
    (by rw [real_inner_comm, inner_cross3_left]) (by rw [real_inner_comm, inner_cross3_right])
    (by rw [real_inner_comm, inner_cross3, h0])
  have ha : a ≠ 0 := by simpa using h.ne_zero 0
  have key := cross3_cross3_self a b
  rw [hab, cross3_zero_left] at key
  rw [Fintype.linearIndependent_iff] at h
  have h1 := h ![-(inner ℝ a b), inner ℝ a a, 0] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_smul, add_zero, neg_smul]
    rw [key]; abel) 1
  simp only [Matrix.cons_val_one] at h1
  exact ha (inner_self_eq_zero.1 h1)

lemma continuous_vol3_left (b c : Space3) : Continuous fun z => vol3 z b c := by
  have : (fun z => vol3 z b c) = fun z => inner ℝ (cross3 b c) z := by
    funext z; rw [inner_cross3]; unfold vol3; ring
  rw [this]; exact continuous_const.inner continuous_id

lemma continuous_vol3_mid (a c : Space3) : Continuous fun z => vol3 a z c := by
  have : (fun z => vol3 a z c) = fun z => inner ℝ (cross3 c a) z := by
    funext z; rw [inner_cross3]; unfold vol3; ring
  rw [this]; exact continuous_const.inner continuous_id

lemma continuous_vol3_right (a b : Space3) : Continuous fun z => vol3 a b z := by
  have : (fun z => vol3 a b z) = fun z => inner ℝ (cross3 a b) z := by
    funext z; rw [inner_cross3]
  rw [this]; exact continuous_const.inner continuous_id

lemma sum_three {M : Type*} [AddCommMonoid M] (f : ι → M) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∑ k ∈ ({a, b, c} : Finset ι), f k = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

lemma IsSimplicialFan.exists_third (hfan : IsSimplicialFan S u T) {τ : Finset ι} (hτ : τ ∈ T)
    {i j : ι} (hi : i ∈ τ) (hj : j ∈ τ) (hij : i ≠ j) :
    ∃ a, a ≠ i ∧ a ≠ j ∧ τ = {i, j, a} := by
  have hj' : j ∈ τ.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have h1 : ((τ.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hfan.card τ hτ]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have haτ : a ∈ (τ.erase i).erase j := by rw [ha]; simp
  simp only [Finset.mem_erase] at haτ
  refine ⟨a, haτ.2.1, haτ.1, ?_⟩
  rw [← Finset.insert_erase hi, ← Finset.insert_erase hj', ha]

lemma IsSimplicialFan.exists_two_others (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) {k : ι} (hk : k ∈ τ) :
    ∃ p q, p ≠ k ∧ q ≠ k ∧ p ≠ q ∧ τ = {k, p, q} := by
  have h1 : (τ.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hfan.card τ hτ]
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.1 h1
  have hp : p ∈ τ.erase k := by rw [he]; simp
  have hq : q ∈ τ.erase k := by rw [he]; simp
  refine ⟨p, q, (Finset.mem_erase.1 hp).1, (Finset.mem_erase.1 hq).1, hpq, ?_⟩
  rw [← Finset.insert_erase hk, he]

lemma IsSimplicialFan.vol3_ne_zero (hfan : IsSimplicialFan S u T) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hτ : ({a, b, c} : Finset ι) ∈ T) :
    vol3 (u a) (u b) (u c) ≠ 0 :=
  vol3_ne_zero_of_indep (hfan.indep_three hab hac hbc hτ)

def intCone (u : ι → Space3) (τ : Finset ι) : Set Space3 :=
  {z | ∃ c : ι → ℝ, (∀ k ∈ τ, 0 < c k) ∧ z = ∑ k ∈ τ, c k • u k}

lemma intCone_subset_finCone (τ : Finset ι) : intCone u τ ⊆ finCone u τ := by
  rintro z ⟨c, hc, rfl⟩; exact ⟨c, fun k hk => (hc k hk).le, rfl⟩

lemma finCone_mono {B C : Finset ι} (hBC : B ⊆ C) : finCone u B ⊆ finCone u C := by
  rintro z ⟨c, hc, rfl⟩
  refine ⟨fun m => if m ∈ B then c m else 0, fun m _ => ?_, (sum_extend_smul u hBC c).symm⟩
  dsimp only; split_ifs with h
  · exact hc m h
  · exact le_refl 0

lemma mem_finCone_pair {i j : ι} (hij : i ≠ j) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α • u i + β • u j ∈ finCone u {i, j} := by
  refine ⟨fun m => if m = i then α else β, fun m _ => by dsimp only; split_ifs <;> assumption, ?_⟩
  rw [Finset.sum_pair hij]; simp [hij.symm]

lemma mem_intCone_three {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    α • u a + β • u b + γ • u c ∈ intCone u {a, b, c} := by
  refine ⟨fun m => if m = a then α else if m = b then β else γ, fun m hm => ?_, ?_⟩
  · dsimp only; split_ifs <;> assumption
  · rw [sum_three _ hab hac hbc]; simp [hab.symm, hac.symm, hbc.symm]

lemma mem_intCone_three_iff {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : vol3 (u a) (u b) (u c) ≠ 0) (z : Space3) :
    z ∈ intCone u {a, b, c} ↔ 0 < vol3 z (u b) (u c) / vol3 (u a) (u b) (u c) ∧
      0 < vol3 (u a) z (u c) / vol3 (u a) (u b) (u c) ∧
      0 < vol3 (u a) (u b) z / vol3 (u a) (u b) (u c) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [sum_three _ hab hac hbc]
    have e1 : vol3 (w a • u a + w b • u b + w c • u c) (u b) (u c) =
        w a * vol3 (u a) (u b) (u c) := by
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : vol3 (u a) (w a • u a + w b • u b + w c • u c) (u c) =
        w b * vol3 (u a) (u b) (u c) := by
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e3 : vol3 (u a) (u b) (w a • u a + w b • u b + w c • u c) =
        w c * vol3 (u a) (u b) (u c) := by
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, e3, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD,
      mul_div_cancel_right₀ _ hD]
    exact ⟨hw a (by simp), hw b (by simp), hw c (by simp)⟩
  · rintro ⟨h1, h2, h3⟩
    have hz : z = (vol3 z (u b) (u c) / vol3 (u a) (u b) (u c)) • u a +
        (vol3 (u a) z (u c) / vol3 (u a) (u b) (u c)) • u b +
        (vol3 (u a) (u b) z / vol3 (u a) (u b) (u c)) • u c := by
      have hc := cramer3 (u a) (u b) (u c) z
      calc z = (vol3 (u a) (u b) (u c))⁻¹ • (vol3 (u a) (u b) (u c) • z) := by
            rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
        _ = _ := by
            rw [hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul,
              div_eq_inv_mul, div_eq_inv_mul]
    rw [hz]; exact mem_intCone_three hab hac hbc h1 h2 h3

lemma IsSimplicialFan.isOpen_intCone (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) : IsOpen (intCone u τ) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
  have hD := hfan.vol3_ne_zero hab hac hbc hτ
  have : intCone u {a, b, c} = {z | 0 < vol3 z (u b) (u c) / vol3 (u a) (u b) (u c)} ∩
      {z | 0 < vol3 (u a) z (u c) / vol3 (u a) (u b) (u c)} ∩
      {z | 0 < vol3 (u a) (u b) z / vol3 (u a) (u b) (u c)} := by
    ext z; rw [mem_intCone_three_iff hab hac hbc hD]; simp [and_assoc]
  rw [this]
  refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).inter
    (isOpen_lt continuous_const ?_)
  · exact (continuous_vol3_left _ _).div_const _
  · exact (continuous_vol3_mid _ _).div_const _
  · exact (continuous_vol3_right _ _).div_const _

lemma intCone_segment {τ : Finset ι} {x y : Space3} (hx : x ∈ intCone u τ)
    (hy : y ∈ intCone u τ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t • (y - x) ∈ intCone u τ := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  refine ⟨fun k => (1 - t) * c k + t * c' k, fun k hk => ?_, ?_⟩
  · rcases ht1.lt_or_eq with h | h
    · have := mul_pos (sub_pos.2 h) (hc k hk)
      have := mul_nonneg ht0 (hc' k hk).le
      dsimp only; linarith
    · subst h; simp [hc' k hk]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    module

lemma IsSimplicialFan.coeff_zero_of_mem (hfan : IsSimplicialFan S u T) {σ B : Finset ι}
    (hσ : σ ∈ T) (hB : B ⊆ σ) {z : Space3} (hz : z ∈ finCone u B) (c : ι → ℝ)
    (hzc : z = ∑ e ∈ σ, c e • u e) : ∀ e ∈ σ, e ∉ B → c e = 0 := by
  obtain ⟨w, -, hw⟩ := hz
  intro e he heB
  have := hfan.coeff_eq_zero hσ (fun m => (if m ∈ B then w m else 0) - c m) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sum_extend_smul u hB, ← hw, ← hzc, sub_self]) e he
  simpa [heB] using this

lemma IsSimplicialFan.subset_of_int (hfan : IsSimplicialFan S u T) {τ B : Finset ι}
    (hτ : τ ∈ T) {z : Space3} (hz : z ∈ intCone u τ) (hB : B ⊆ τ) (hzB : z ∈ finCone u B) :
    τ ⊆ B := by
  obtain ⟨c, hc, hzc⟩ := hz
  intro k hk
  by_contra hkB
  have := hfan.coeff_zero_of_mem hτ hB hzB c hzc k hk hkB
  linarith [hc k hk]

lemma IsSimplicialFan.not_mem_edge_of_int (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) {z : Space3} (hz : z ∈ intCone u τ) {k l : ι} (hkl : FanEdge T k l)
    (hzkl : z ∈ finCone u {k, l}) : False := by
  obtain ⟨hne, σ, hσ, hk, hl⟩ := hkl
  have hsub : ({k, l} : Finset ι) ⊆ σ := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hI : z ∈ finCone u (τ ∩ σ) := by
    rw [← hfan.inter τ hτ σ hσ]
    exact ⟨intCone_subset_finCone τ hz, finCone_mono hsub hzkl⟩
  have h1 := hfan.subset_of_int hτ hz Finset.inter_subset_left hI
  have hτσ : τ = σ := Finset.eq_of_subset_of_card_le (h1.trans Finset.inter_subset_right)
    (by rw [hfan.card σ hσ, hfan.card τ hτ])
  subst hτσ
  have h2 := Finset.card_le_card (hfan.subset_of_int hτ hz hsub hzkl)
  rw [hfan.card τ hτ] at h2
  have := Finset.card_le_two (a := k) (b := l)
  omega

lemma IsSimplicialFan.edge_mid_not_mem (hfan : IsSimplicialFan S u T) {i j k l : ι}
    (hij : FanEdge T i j) (hkl : FanEdge T k l) (hne : ({k, l} : Finset ι) ≠ {i, j}) :
    u i + u j ∉ finCone u {k, l} := by
  intro hm
  obtain ⟨hij', ρ, hρ, hiρ, hjρ⟩ := hij
  obtain ⟨hkl', σ, hσ, hkσ, hlσ⟩ := hkl
  have hsub : ({k, l} : Finset ι) ⊆ σ := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hrep : ∀ τ : Finset ι, i ∈ τ → j ∈ τ →
      u i + u j = ∑ e ∈ τ, ((if e = i then (1 : ℝ) else 0) + if e = j then 1 else 0) • u e := by
    intro τ hi hj
    simp only [add_smul, Finset.sum_add_distrib]
    rw [sum_indicator_smul u hi, sum_indicator_smul u hj]
  have hmρ : u i + u j ∈ finCone u ρ :=
    ⟨_, fun e _ => by split_ifs <;> norm_num, hrep ρ hiρ hjρ⟩
  have hI : u i + u j ∈ finCone u (ρ ∩ σ) := by
    rw [← hfan.inter ρ hρ σ hσ]; exact ⟨hmρ, finCone_mono hsub hm⟩
  have hiσ : i ∈ σ := by
    by_contra h
    have := hfan.coeff_zero_of_mem hρ Finset.inter_subset_left hI _ (hrep ρ hiρ hjρ) i hiρ
      (fun h' => h (Finset.mem_inter.1 h').2)
    simp [hij'] at this
  have hjσ : j ∈ σ := by
    by_contra h
    have := hfan.coeff_zero_of_mem hρ Finset.inter_subset_left hI _ (hrep ρ hiρ hjρ) j hjρ
      (fun h' => h (Finset.mem_inter.1 h').2)
    simp [hij'.symm] at this
  have hi : i ∈ ({k, l} : Finset ι) := by
    by_contra h
    have := hfan.coeff_zero_of_mem hσ hsub hm _ (hrep σ hiσ hjσ) i hiσ h
    simp [hij'] at this
  have hj : j ∈ ({k, l} : Finset ι) := by
    by_contra h
    have := hfan.coeff_zero_of_mem hσ hsub hm _ (hrep σ hiσ hjσ) j hjσ h
    simp [hij'.symm] at this
  apply hne
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  · rw [Finset.card_pair hij']; exact Finset.card_le_two

lemma IsSimplicialFan.opposite_sides (hfan : IsSimplicialFan S u T) {i j a b : ι}
    (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hab : a ≠ b)
    (hτ : ({i, j, a} : Finset ι) ∈ T) (hτ' : ({i, j, b} : Finset ι) ∈ T) :
    vol3 (u i) (u j) (u a) * vol3 (u i) (u j) (u b) < 0 := by
  have hPa := hfan.vol3_ne_zero hij hai.symm haj.symm hτ
  have hPb := hfan.vol3_ne_zero hij hbi.symm hbj.symm hτ'
  by_contra hcon
  push Not at hcon
  have hprod : 0 < vol3 (u i) (u j) (u a) * vol3 (u i) (u j) (u b) :=
    lt_of_le_of_ne hcon (mul_ne_zero hPa hPb).symm
  set Pb := vol3 (u i) (u j) (u b)
  set α := vol3 (u a) (u j) (u b) / Pb
  set β := vol3 (u i) (u a) (u b) / Pb
  set γ := vol3 (u i) (u j) (u a) / Pb
  have hγ : 0 < γ := by
    have : γ = vol3 (u i) (u j) (u a) * Pb / Pb ^ 2 := by
      simp only [γ]; field_simp
    rw [this]; exact div_pos hprod (by positivity)
  have hua : u a = α • u i + β • u j + γ • u b := by
    have hc := cramer3 (u i) (u j) (u b) (u a)
    calc u a = Pb⁻¹ • (Pb • u a) := by rw [smul_smul, inv_mul_cancel₀ hPb, one_smul]
      _ = _ := by
          rw [hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
          simp only [α, β, γ, div_eq_inv_mul]
  set ε := 1 / (1 + |α| + |β|)
  have hden : 0 < 1 + |α| + |β| := by positivity
  have hε : 0 < ε := by positivity
  have hεα : 0 < 1 + ε * α := by
    have : ε * |α| < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]; linarith [abs_nonneg β]
    nlinarith [neg_abs_le α, abs_nonneg α]
  have hεβ : 0 < 1 + ε * β := by
    have : ε * |β| < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]; linarith [abs_nonneg α]
    nlinarith [neg_abs_le β, abs_nonneg β]
  set w := (1 : ℝ) • u i + (1 : ℝ) • u j + ε • u a
  have hw : w ∈ intCone u {i, j, a} :=
    mem_intCone_three hij hai.symm haj.symm one_pos one_pos hε
  have hw' : w ∈ intCone u {i, j, b} := by
    have : w = (1 + ε * α) • u i + (1 + ε * β) • u j + (ε * γ) • u b := by
      simp only [w, hua]; module
    rw [this]; exact mem_intCone_three hij hbi.symm hbj.symm hεα hεβ (mul_pos hε hγ)
  have hI : w ∈ finCone u ({i, j, a} ∩ {i, j, b}) := by
    rw [← hfan.inter _ hτ _ hτ']
    exact ⟨intCone_subset_finCone _ hw, intCone_subset_finCone _ hw'⟩
  have hsub := hfan.subset_of_int hτ hw Finset.inter_subset_left hI
  have : a ∈ ({i, j, b} : Finset ι) := (Finset.mem_inter.1 (hsub (by simp))).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  · exact hai h
  · exact haj h
  · exact hab h

end

end FanCones
section FanGradientExists

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*} {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)} {W : ι → ι → ℝ}
  {d : Space3}

lemma vol3_eq_inner_mid (a z c : Space3) : vol3 a z c = inner ℝ (cross3 c a) z := by
  rw [inner_cross3]; unfold vol3; ring

lemma exists_genPt_pair (hdS : ∀ i ∈ S, cross3 d (u i) ≠ 0) (hSne : S.Nonempty) {U : Set Space3}
    (hU : IsOpen U) (hne : U.Nonempty) (xs : Finset Space3) (hxs : ∀ x ∈ xs, GenPt S u d x) :
    ∃ y ∈ U, GenPt S u d y ∧ ∀ x ∈ xs, GenPair S u d x y := by
  obtain ⟨y, hyU, hy⟩ := exists_avoid_planes hU hne
    ((S ×ˢ S).image (fun p => cross3 (u p.1) (u p.2)) ∪ S.image (fun i => cross3 d (u i)) ∪
      (xs ×ˢ S).image (fun p => cross3 (u p.2) p.1) ∪ xs.image (fun x => cross3 d x))
  have hgy : GenPt S u d y := by
    refine ⟨fun i hi j hj hN => ?_, fun i hi => ?_⟩
    · rw [vol3_eq_inner_cross]
      exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun p : ι × ι => cross3 (u p.1) (u p.2))
          (show (i, j) ∈ S ×ˢ S from Finset.mem_product.2 ⟨hi, hj⟩))))) hN
    · rw [vol3_eq_inner_mid]
      exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => cross3 d (u i)) hi)))) (hdS i hi)
  refine ⟨y, hyU, hgy, fun x hx => ⟨hxs x hx, hgy, fun i hi => ?_, ?_⟩⟩
  · have e : vol3 x y (u i) = inner ℝ (cross3 (u i) x) y := by
      rw [inner_cross3]; unfold vol3; ring
    rw [e]
    refine hy _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Space3 × ι => cross3 (u p.2) p.1)
        (show (x, i) ∈ xs ×ˢ S from Finset.mem_product.2 ⟨hx, hi⟩)))) ?_
    intro h0
    apply (hxs x hx).2 i hi
    rw [vol3_eq_inner_cross, h0, inner_zero_left]
  · have e : vol3 x y d = inner ℝ (cross3 d x) y := by rw [inner_cross3]; unfold vol3; ring
    rw [e]
    refine hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => cross3 d x) hx)) ?_
    intro h0
    obtain ⟨i0, hi0⟩ := hSne
    apply (hxs x hx).2 i0 hi0
    have : vol3 (u i0) x d = -inner ℝ (cross3 d x) (u i0) := by
      rw [inner_cross3]; unfold vol3; ring
    rw [this, h0, inner_zero_left, neg_zero]

lemma fanPot_eq_of_no_cross
    (hd : ∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) d ≠ 0)
    (hWs : ∀ i j, W i j = W j i) (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) {x y : Space3}
    (hxy : GenPair S u d x y)
    (hno : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      x + t • (y - x) ∉ finCone u {i, j}) :
    fanPot S u W d y = fanPot S u W d x := by
  rw [← sub_eq_zero, fanPot_sub hd hWs hker hxy]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  by_cases hij : i = j
  · subst hij; rw [cross3_self, smul_zero]
  by_cases hW : W i j = 0
  · simp [hW]
  have : wedgeCross (u i) (u j) x y = 0 := by
    by_contra h
    obtain ⟨t, ht0, ht1, α, β, hα, hβ, he⟩ := wedgeCross_ne_zero h
    exact hno i hi j hj hij hW t ht0 ht1 (by rw [he]; exact mem_finCone_pair hij hα hβ)
  simp [this]

lemma double_sum_single {M : Type*} [AddCommMonoid M] (S : Finset ι) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) (A : M) : ∑ i' ∈ S, ∑ j' ∈ S, (if i' = i ∧ j' = j then A else 0) = A := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hj h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hi h

lemma pair_ne_of {i j i' j' : ι} (hij : i' ≠ j') (h1 : ¬ (i' = i ∧ j' = j))
    (h2 : ¬ (i' = j ∧ j' = i)) : ({i', j'} : Finset ι) ≠ {i, j} := by
  intro heq
  have hi' : i' ∈ ({i, j} : Finset ι) := heq ▸ (by simp)
  have hj' : j' ∈ ({i, j} : Finset ι) := heq ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> tauto

lemma dist_add_smul_lt (c v : Space3) {r : ℝ} (hr : 0 < r) :
    dist (c + (r / (2 * (‖v‖ + 1))) • v) c < r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

theorem fan_gradient_exists (hfan : IsSimplicialFan S u T) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    (hWs : ∀ i j, W i j = W j i)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∃ g : Finset ι → Space3, FanGradient T u W g ∧
      ∀ τ ∈ T, ∀ τ' ∈ T, ∀ k ∈ τ, k ∈ τ' → (∀ j ∈ S, W k j = 0) → g τ = g τ' := by

  obtain ⟨τ0, hτ0, -⟩ := hfan.complete 0
  have hSne : S.Nonempty := by
    obtain ⟨a, b, c, -, -, -, he⟩ := Finset.card_eq_three.1 (hfan.card _ hτ0)
    exact ⟨a, hfan.subset _ hτ0 (by rw [he]; simp)⟩

  obtain ⟨d, -, hd0⟩ := exists_avoid_planes isOpen_univ Set.univ_nonempty
    ((S ×ˢ S).image fun p => cross3 (u p.1) (u p.2))
  have hd : ∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) d ≠ 0 :=
    fun i hi j hj hN => by
      rw [vol3_eq_inner_cross]
      exact hd0 _ (Finset.mem_image_of_mem (fun p : ι × ι => cross3 (u p.1) (u p.2))
        (show (i, j) ∈ S ×ˢ S from Finset.mem_product.2 ⟨hi, hj⟩)) hN
  have hdS : ∀ i ∈ S, cross3 d (u i) ≠ 0 := by
    intro i hi h0
    obtain ⟨τ, hτ, hiτ⟩ := hused i hi
    obtain ⟨p, q, hpi, hqi, hpq, rfl⟩ := hfan.exists_two_others hτ hiτ
    have hD := hfan.vol3_ne_zero hpi.symm hqi.symm hpq hτ
    have hp : p ∈ S := hfan.subset _ hτ (by simp)
    apply hd i hi p hp (cross3_ne_zero_of_vol3 hD)
    have : vol3 (u i) (u p) d = inner ℝ (cross3 d (u i)) (u p) := by
      rw [inner_cross3]; unfold vol3; ring
    rw [this, h0, inner_zero_left]

  have hex : ∀ τ ∈ T, ∃ x ∈ intCone u τ, GenPt S u d x := by
    intro τ hτ
    have hne : (intCone u τ).Nonempty := by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
      exact ⟨_, mem_intCone_three (u := u) hab hac hbc one_pos one_pos one_pos⟩
    obtain ⟨x, hx, hgx, -⟩ := exists_genPt_pair hdS hSne (hfan.isOpen_intCone hτ) hne ∅
      (by simp)
    exact ⟨x, hx, hgx⟩
  choose! xτ hxτ hgxτ using hex

  have hconst : ∀ τ ∈ T, ∀ x ∈ intCone u τ, GenPt S u d x →
      fanPot S u W d x = fanPot S u W d (xτ τ) := by
    intro τ hτ x hx hgx
    obtain ⟨y, hy, -, hpair⟩ := exists_genPt_pair hdS hSne (hfan.isOpen_intCone hτ) ⟨x, hx⟩
      {x, xτ τ} (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [hgx, hgxτ τ hτ])
    have key : ∀ z ∈ intCone u τ, GenPair S u d z y → fanPot S u W d y = fanPot S u W d z := by
      intro z hz hzy
      refine fanPot_eq_of_no_cross hd hWs hker hzy fun i hi j hj hij hW t ht0 ht1 hmem => ?_
      exact hfan.not_mem_edge_of_int hτ (intCone_segment hz hy ht0 ht1)
        (hsupp i hi j hj hij hW) hmem
    rw [← key x hx (hpair x (by simp)), key (xτ τ) (hxτ τ hτ) (hpair _ (by simp))]
  refine ⟨fun τ => fanPot S u W d (xτ τ), ?_, ?_⟩
  swap
  ·
    intro τ hτ τ' hτ' k hk hk' hzero
    set P := (S ×ˢ S).filter fun p : ι × ι => p.1 ≠ p.2 ∧ W p.1 p.2 ≠ 0 ∧ p.1 ≠ k ∧ p.2 ≠ k
    have hQ : IsClosed (⋃ p ∈ P, finCone u {p.1, p.2}) :=
      isClosed_biUnion_finset fun p _ => isClosed_finCone u _
    have hkQ : u k ∉ ⋃ p ∈ P, finCone u {p.1, p.2} := by
      simp only [Set.mem_iUnion, not_exists]
      intro p hp hmem
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne, hW, hk1, hk2⟩ := hp
      obtain ⟨-, σ, hσ, hp1, hp2⟩ := hsupp _ h1 _ h2 hne hW
      refine hfan.ray_not_mem_finCone ⟨τ, hτ, hk⟩ hσ (B := {p.1, p.2}) ?_ ?_ hmem
      · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      · simp [Ne.symm hk1, Ne.symm hk2]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hQ.isOpen_compl (u k) hkQ
    have hne_int : ∀ σ ∈ T, k ∈ σ → (intCone u σ ∩ Metric.ball (u k) r).Nonempty := by
      intro σ hσ hkσ
      obtain ⟨p, q, hpk, hqk, hpq, rfl⟩ := hfan.exists_two_others hσ hkσ
      set ε := r / (2 * (‖u p + u q‖ + 1))
      have hε : 0 < ε := by positivity
      refine ⟨(1 : ℝ) • u k + ε • u p + ε • u q,
        mem_intCone_three hpk.symm hqk.symm hpq one_pos hε hε, ?_⟩
      have : (1 : ℝ) • u k + ε • u p + ε • u q = u k + ε • (u p + u q) := by module
      rw [Metric.mem_ball, this]
      exact dist_add_smul_lt _ _ hr
    obtain ⟨x, ⟨hx, hxb⟩, hgx, -⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ).inter Metric.isOpen_ball) (hne_int τ hτ hk) ∅ (by simp)
    obtain ⟨y, ⟨hy, hyb⟩, -, hpair⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ').inter Metric.isOpen_ball) (hne_int τ' hτ' hk') {x}
      (by simpa using hgx)
    have hxy := hpair x (Finset.mem_singleton_self x)
    change fanPot S u W d (xτ τ) = fanPot S u W d (xτ τ')
    rw [← hconst τ hτ x hx hgx, ← hconst τ' hτ' y hy hxy.2.1, eq_comm, ← sub_eq_zero,
      fanPot_sub hd hWs hker hxy]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    by_cases hik : i = k
    · subst i; simp [hzero _ hj]
    by_cases hjk : j = k
    · subst j; simp [hWs i k, hzero _ hi]
    by_cases hij : i = j
    · subst hij; simp [cross3_self]
    by_cases hW : W i j = 0
    · simp [hW]
    have : wedgeCross (u i) (u j) x y = 0 := by
      by_contra h
      obtain ⟨t, ht0, ht1, α, β, hα, hβ, he⟩ := wedgeCross_ne_zero h
      have hmem : x + t • (y - x) ∈ Metric.ball (u k) r :=
        (convex_ball (u k) r).add_smul_sub_mem hxb hyb ⟨ht0, ht1⟩
      apply hball hmem
      simp only [Set.mem_iUnion]
      exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hij, hW, hik, hjk⟩,
        by rw [he]; exact mem_finCone_pair hij hα hβ⟩
    simp [this]
  constructor
  ·
    intro τ hτ τ' hτ' k hk hk'
    set P := (S ×ˢ S).filter fun p : ι × ι => p.1 ≠ p.2 ∧ W p.1 p.2 ≠ 0 ∧ p.1 ≠ k ∧ p.2 ≠ k
    have hQ : IsClosed (⋃ p ∈ P, finCone u {p.1, p.2}) :=
      isClosed_biUnion_finset fun p _ => isClosed_finCone u _
    have hkQ : u k ∉ ⋃ p ∈ P, finCone u {p.1, p.2} := by
      simp only [Set.mem_iUnion, not_exists]
      intro p hp hmem
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne, hW, hk1, hk2⟩ := hp
      obtain ⟨-, σ, hσ, hp1, hp2⟩ := hsupp _ h1 _ h2 hne hW
      refine hfan.ray_not_mem_finCone ⟨τ, hτ, hk⟩ hσ (B := {p.1, p.2}) ?_ ?_ hmem
      · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      · simp [Ne.symm hk1, Ne.symm hk2]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hQ.isOpen_compl (u k) hkQ
    have hne_int : ∀ σ ∈ T, k ∈ σ → (intCone u σ ∩ Metric.ball (u k) r).Nonempty := by
      intro σ hσ hkσ
      obtain ⟨p, q, hpk, hqk, hpq, rfl⟩ := hfan.exists_two_others hσ hkσ
      set ε := r / (2 * (‖u p + u q‖ + 1))
      have hε : 0 < ε := by positivity
      refine ⟨(1 : ℝ) • u k + ε • u p + ε • u q,
        mem_intCone_three hpk.symm hqk.symm hpq one_pos hε hε, ?_⟩
      have : (1 : ℝ) • u k + ε • u p + ε • u q = u k + ε • (u p + u q) := by module
      rw [Metric.mem_ball, this]
      exact dist_add_smul_lt _ _ hr
    obtain ⟨x, ⟨hx, hxb⟩, hgx, -⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ).inter Metric.isOpen_ball) (hne_int τ hτ hk) ∅ (by simp)
    obtain ⟨y, ⟨hy, hyb⟩, -, hpair⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ').inter Metric.isOpen_ball) (hne_int τ' hτ' hk') {x}
      (by simpa using hgx)
    have hxy := hpair x (Finset.mem_singleton_self x)
    show inner ℝ (u k) (fanPot S u W d (xτ τ)) = inner ℝ (u k) (fanPot S u W d (xτ τ'))
    rw [← hconst τ hτ x hx hgx, ← hconst τ' hτ' y hy hxy.2.1, eq_comm, ← sub_eq_zero,
      ← inner_sub_right,
      fanPot_sub hd hWs hker hxy, inner_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right]
    by_cases hik : i = k
    · subst hik; rw [real_inner_comm, inner_cross3_left, mul_zero]
    by_cases hjk : j = k
    · subst hjk; rw [real_inner_comm, inner_cross3_right, mul_zero]
    by_cases hij : i = j
    · subst hij; rw [cross3_self, inner_zero_right, mul_zero]
    by_cases hW : W i j = 0
    · simp [hW]
    have : wedgeCross (u i) (u j) x y = 0 := by
      by_contra h
      obtain ⟨t, ht0, ht1, α, β, hα, hβ, he⟩ := wedgeCross_ne_zero h
      have hmem : x + t • (y - x) ∈ Metric.ball (u k) r :=
        (convex_ball (u k) r).add_smul_sub_mem hxb hyb ⟨ht0, ht1⟩
      apply hball hmem
      simp only [Set.mem_iUnion]
      exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hij, hW, hik, hjk⟩,
        by rw [he]; exact mem_finCone_pair hij hα hβ⟩
    simp [this]
  ·
    intro τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hb hbi hbj
    obtain ⟨a, hai, haj, rfl⟩ := hfan.exists_third hτ hi hj hij
    obtain ⟨b', hb'i, hb'j, rfl⟩ := hfan.exists_third hτ' hi' hj' hij
    have hbb : b = b' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · exact absurd h hbi
      · exact absurd h hbj
      · exact h
    subst hbb
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hiS : i ∈ S := hfan.subset _ hτ (by simp)
    have hjS : j ∈ S := hfan.subset _ hτ (by simp)
    have hPa := hfan.vol3_ne_zero hij hai.symm haj.symm hτ
    have hPb := hfan.vol3_ne_zero hij hbi.symm hbj.symm hτ'
    have hopp := hfan.opposite_sides hij hai haj hbi hbj hab hτ hτ'
    have hN : cross3 (u i) (u j) ≠ 0 := cross3_ne_zero_of_vol3 hPa
    have hNpos : 0 < vol3 (u i) (u j) (cross3 (u i) (u j)) := vol3_cross_pos hN
    have hN'pos : 0 < vol3 (u j) (u i) (cross3 (u j) (u i)) :=
      vol3_cross_pos (by rw [cross3_swap]; exact neg_ne_zero.2 hN)

    set P := (S ×ˢ S).filter fun p : ι × ι =>
      p.1 ≠ p.2 ∧ W p.1 p.2 ≠ 0 ∧ ({p.1, p.2} : Finset ι) ≠ {i, j}
    have hQ : IsClosed (⋃ p ∈ P, finCone u {p.1, p.2}) :=
      isClosed_biUnion_finset fun p _ => isClosed_finCone u _
    have hmQ : u i + u j ∉ ⋃ p ∈ P, finCone u {p.1, p.2} := by
      simp only [Set.mem_iUnion, not_exists]
      intro p hp hmem
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne', hW, hpair⟩ := hp
      exact hfan.edge_mid_not_mem ⟨hij, _, hτ, by simp, by simp⟩ (hsupp _ h1 _ h2 hne' hW)
        hpair hmem
    set O := (⋃ p ∈ P, finCone u {p.1, p.2})ᶜ ∩
      {w | 0 < vol3 w (u j) (cross3 (u i) (u j))} ∩ {w | 0 < vol3 (u i) w (cross3 (u i) (u j))} ∩
      {w | 0 < vol3 w (u i) (cross3 (u j) (u i))} ∩ {w | 0 < vol3 (u j) w (cross3 (u j) (u i))}
    have hO : IsOpen O :=
      (((hQ.isOpen_compl.inter (isOpen_lt continuous_const (continuous_vol3_left _ _))).inter
        (isOpen_lt continuous_const (continuous_vol3_mid _ _))).inter
        (isOpen_lt continuous_const (continuous_vol3_left _ _))).inter
        (isOpen_lt continuous_const (continuous_vol3_mid _ _))
    have hmO : u i + u j ∈ O := by
      refine ⟨⟨⟨⟨hmQ, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · show 0 < vol3 (u i + u j) (u j) (cross3 (u i) (u j))
        have : vol3 (u i + u j) (u j) (cross3 (u i) (u j)) =
            vol3 (u i) (u j) (cross3 (u i) (u j)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hNpos
      · show 0 < vol3 (u i) (u i + u j) (cross3 (u i) (u j))
        have : vol3 (u i) (u i + u j) (cross3 (u i) (u j)) =
            vol3 (u i) (u j) (cross3 (u i) (u j)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hNpos
      · show 0 < vol3 (u i + u j) (u i) (cross3 (u j) (u i))
        have : vol3 (u i + u j) (u i) (cross3 (u j) (u i)) =
            vol3 (u j) (u i) (cross3 (u j) (u i)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hN'pos
      · show 0 < vol3 (u j) (u i + u j) (cross3 (u j) (u i))
        have : vol3 (u j) (u i + u j) (cross3 (u j) (u i)) =
            vol3 (u j) (u i) (cross3 (u j) (u i)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hN'pos
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hmO
    have hne_int : ∀ c, c ≠ i → c ≠ j → ({i, j, c} : Finset ι) ∈ T →
        (intCone u {i, j, c} ∩ Metric.ball (u i + u j) r).Nonempty := by
      intro c hci hcj _
      set ε := r / (2 * (‖u c‖ + 1))
      have hε : 0 < ε := by positivity
      refine ⟨(1 : ℝ) • u i + (1 : ℝ) • u j + ε • u c,
        mem_intCone_three hij hci.symm hcj.symm one_pos one_pos hε, ?_⟩
      have : (1 : ℝ) • u i + (1 : ℝ) • u j + ε • u c = (u i + u j) + ε • u c := by module
      rw [Metric.mem_ball, this]
      exact dist_add_smul_lt _ _ hr
    obtain ⟨x, ⟨hx, hxb⟩, hgx, -⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ).inter Metric.isOpen_ball) (hne_int a hai haj hτ) ∅ (by simp)
    obtain ⟨y, ⟨hy, hyb⟩, -, hpair⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ').inter Metric.isOpen_ball) (hne_int b hbi hbj hτ') {x}
      (by simpa using hgx)
    have hxy := hpair x (Finset.mem_singleton_self x)
    have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • (y - x) ∈ O := fun t ht0 ht1 =>
      hball ((convex_ball _ r).add_smul_sub_mem hxb hyb ⟨ht0, ht1⟩)

    have hsum : fanPot S u W d y - fanPot S u W d x =
        (-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) • cross3 (u i) (u j) +
        (-(1 / 2) * W j i * wedgeCross (u j) (u i) x y) • cross3 (u j) (u i) := by
      rw [fanPot_sub hd hWs hker hxy]
      rw [← double_sum_single S hiS hjS ((-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) •
          cross3 (u i) (u j)),
        ← double_sum_single S hjS hiS ((-(1 / 2) * W j i * wedgeCross (u j) (u i) x y) •
          cross3 (u j) (u i)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' hi' => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      by_cases h1 : i' = i ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := h1
        rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => hij h.1), add_zero]
      by_cases h2 : i' = j ∧ j' = i
      · obtain ⟨rfl, rfl⟩ := h2
        rw [if_neg h1, if_pos ⟨rfl, rfl⟩, zero_add]
      rw [if_neg h1, if_neg h2, add_zero]
      by_cases hij' : i' = j'
      · subst hij'; rw [cross3_self, smul_zero]
      by_cases hW : W i' j' = 0
      · simp [hW]
      have : wedgeCross (u i') (u j') x y = 0 := by
        by_contra h
        obtain ⟨t, ht0, ht1, α, β, hα, hβ, he⟩ := wedgeCross_ne_zero h
        apply (hseg t ht0 ht1).1.1.1.1
        simp only [Set.mem_iUnion]
        exact ⟨(i', j'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi', hj'⟩, hij', hW,
          pair_ne_of hij' h1 h2⟩, by rw [he]; exact mem_finCone_pair hij' hα hβ⟩
      simp [this]
    have hsegij : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 < vol3 (x + t • (y - x)) (u j) (cross3 (u i) (u j)) ∧
        0 < vol3 (u i) (x + t • (y - x)) (cross3 (u i) (u j)) :=
      fun t ht0 ht1 => ⟨(hseg t ht0 ht1).1.1.1.2, (hseg t ht0 ht1).1.1.2⟩
    have hsegji : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 < vol3 (x + t • (y - x)) (u i) (cross3 (u j) (u i)) ∧
        0 < vol3 (u j) (x + t • (y - x)) (cross3 (u j) (u i)) :=
      fun t ht0 ht1 => ⟨(hseg t ht0 ht1).1.2, (hseg t ht0 ht1).2⟩
    have hxs := ((mem_intCone_three_iff hij hai.symm haj.symm hPa x).1 hx).2.2
    have hys := ((mem_intCone_three_iff hij hbi.symm hbj.symm hPb y).1 hy).2.2
    have hswap : ∀ z, vol3 (u j) (u i) z = -vol3 (u i) (u j) z := fun z => by unfold vol3; ring
    show fanPot S u W d (xτ {i, j, b}) - fanPot S u W d (xτ {i, j, a}) =
      (-W i j) • orientedCross (u i) (u j) (u b)
    rw [← hconst _ hτ x hx hgx, ← hconst _ hτ' y hy hxy.2.1, hsum, hWs j i, cross3_swap (u i) (u j)]
    rcases hPb.lt_or_gt with hPbneg | hPbpos
    ·
      have hPapos : 0 < vol3 (u i) (u j) (u a) := by
        by_contra h; push Not at h; nlinarith [mul_nonneg_of_nonpos_of_nonpos h hPbneg.le]
      have hx0 : 0 < vol3 (u i) (u j) x := by
        rcases div_pos_iff.1 hxs with h | h
        · exact h.1
        · exact absurd h.2 (not_lt.2 hPapos.le)
      have hy0 : vol3 (u i) (u j) y < 0 := by
        rcases div_pos_iff.1 hys with h | h
        · exact absurd h.2 (not_lt.2 hPbneg.le)
        · exact h.1
      rw [wedgeCross_eq_neg_one hx0 hy0 hsegij,
        wedgeCross_eq_one (by rw [hswap]; linarith) (by rw [hswap]; linarith) hsegji]
      unfold orientedCross
      rw [if_neg (not_lt.2 hPbneg.le), cross3_swap (u i) (u j)]
      module
    ·
      have hPaneg : vol3 (u i) (u j) (u a) < 0 := by
        by_contra h; push Not at h; nlinarith [mul_nonneg h hPbpos.le]
      have hx0 : vol3 (u i) (u j) x < 0 := by
        rcases div_pos_iff.1 hxs with h | h
        · exact absurd h.2 (not_lt.2 hPaneg.le)
        · exact h.1
      have hy0 : 0 < vol3 (u i) (u j) y := by
        rcases div_pos_iff.1 hys with h | h
        · exact h.1
        · exact absurd h.2 (not_lt.2 hPbpos.le)
      rw [wedgeCross_eq_one hx0 hy0 hsegij,
        wedgeCross_eq_neg_one (by rw [hswap]; linarith) (by rw [hswap]; linarith) hsegji]
      unfold orientedCross
      rw [if_pos hPbpos]
      module

end

end FanGradientExists
section FacetFrame

open scoped BigOperators Real

noncomputable section

open Classical Real

lemma exists_frame {a : Space3} (ha : ‖a‖ = 1) : ∃ e1 e2 : Space3,
    inner ℝ e1 a = 0 ∧ inner ℝ e2 a = 0 ∧
    (∀ x : Space3, x = inner ℝ a x • a + inner ℝ e1 x • e1 + inner ℝ e2 x • e2) ∧
    (∀ x y : Space3, vol3 a x y = inner ℝ e1 x * inner ℝ e2 y - inner ℝ e2 x * inner ℝ e1 y) := by
  obtain ⟨n, hn0, hna, -⟩ := exists_orth_pair a a
  set e := ‖n‖⁻¹ • n with he_def
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have hE : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he_def, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnpos.ne']; norm_num
  have hP : inner ℝ a e = 0 := by
    rw [he_def, inner_smul_right, real_inner_comm, hna, mul_zero]
  have hA : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hP' : inner ℝ e a = 0 := by rw [real_inner_comm]; exact hP
  rw [inner_eq_coords] at hE hP hA
  refine ⟨e, cross3 a e, hP', inner_cross3_left a e, fun x => ?_, fun x y => ?_⟩
  · ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coords]
    fin_cases k
    · simp only [Fin.zero_eta, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]
      linear_combination (-(x 0) * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 0) * hA +
        (-(x 0) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * a 0) * hE +
        (x 0 * (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * a 0 - (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * e 0) * hP
    · simp only [Fin.mk_one, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]
      linear_combination (-(x 1) * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 1) * hA +
        (-(x 1) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * a 1) * hE +
        (x 1 * (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * a 1 - (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * e 1) * hP
    · simp only [Fin.reduceFinMk, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]
      linear_combination (-(x 2) * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 2) * hA +
        (-(x 2) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * a 2) * hE +
        (x 2 * (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * a 2 - (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * e 2) * hP
  · simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two, vol3]
    linear_combination (norm := skip) (-(vol3 a x y)) * hE + (vol3 e x y) * hP
    simp only [vol3]; ring

def planeC (e1 e2 x : Space3) : ℂ := ⟨inner ℝ e1 x, inner ℝ e2 x⟩

section Frame

variable {a e1 e2 : Space3}
  (hC : ∀ x : Space3, x = inner ℝ a x • a + inner ℝ e1 x • e1 + inner ℝ e2 x • e2)
  (hV : ∀ x y : Space3, vol3 a x y = inner ℝ e1 x * inner ℝ e2 y - inner ℝ e2 x * inner ℝ e1 y)

include hC in
lemma frame_inner (x y : Space3) : inner ℝ x y =
    inner ℝ a x * inner ℝ a y + inner ℝ e1 x * inner ℝ e1 y + inner ℝ e2 x * inner ℝ e2 y := by
  conv_lhs => rw [hC x]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]

include hC in
lemma planeC_norm_sq (x : Space3) : ‖planeC e1 e2 x‖ ^ 2 = ‖x‖ ^ 2 - inner ℝ a x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq, frame_inner hC x x]
  simp only [planeC]
  ring

include hC in
lemma planeC_norm_of_unit {x : Space3} (hx : ‖x‖ = 1) :
    ‖planeC e1 e2 x‖ = √(1 - inner ℝ a x ^ 2) := by
  have := planeC_norm_sq hC x
  rw [hx, one_pow] at this
  rw [← this, Real.sqrt_sq (norm_nonneg _)]

lemma planeC_re_im (x : Space3) :
    ‖planeC e1 e2 x‖ * Real.cos (Complex.arg (planeC e1 e2 x)) = inner ℝ e1 x ∧
      ‖planeC e1 e2 x‖ * Real.sin (Complex.arg (planeC e1 e2 x)) = inner ℝ e2 x :=
  ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

include hV in

lemma sin_arg_sub (x y : Space3) :
    Real.sin (Complex.arg (planeC e1 e2 y) - Complex.arg (planeC e1 e2 x)) *
      (‖planeC e1 e2 x‖ * ‖planeC e1 e2 y‖) = vol3 a x y := by
  obtain ⟨h1, h2⟩ := planeC_re_im (e1 := e1) (e2 := e2) x
  obtain ⟨h3, h4⟩ := planeC_re_im (e1 := e1) (e2 := e2) y
  rw [hV, ← h1, ← h2, ← h3, ← h4, Real.sin_sub]
  ring

include hC in

lemma cos_arg_sub (x y : Space3) :
    Real.cos (Complex.arg (planeC e1 e2 y) - Complex.arg (planeC e1 e2 x)) *
      (‖planeC e1 e2 x‖ * ‖planeC e1 e2 y‖) = inner ℝ x y - inner ℝ a x * inner ℝ a y := by
  obtain ⟨h1, h2⟩ := planeC_re_im (e1 := e1) (e2 := e2) x
  obtain ⟨h3, h4⟩ := planeC_re_im (e1 := e1) (e2 := e2) y
  rw [frame_inner hC x y, ← h1, ← h2, ← h3, ← h4, Real.cos_sub]
  ring

include hC in

lemma frame_ext {v w : Space3} (h0 : inner ℝ a v = inner ℝ a w) (h1 : inner ℝ e1 v = inner ℝ e1 w)
    (h2 : inner ℝ e2 v = inner ℝ e2 w) : v = w := by
  rw [hC v, hC w, h0, h1, h2]

end Frame

end

end FacetFrame
section CircleOrder

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

lemma exists_sorted_enum {ι : Type*} {N : Finset ι} (hN : N.Nonempty) (φ : ι → ℝ)
    (hinj : Set.InjOn φ N) :
    ∃ e : ℕ → ι, (∀ m < N.card, e m ∈ N) ∧
      (∀ m < N.card, ∀ m' < N.card, m < m' → φ (e m) < φ (e m')) ∧
      (∀ j ∈ N, ∃ m < N.card, e m = j) := by
  set s := N.image φ with hs_def
  have hs : s.card = N.card := Finset.card_image_of_injOn hinj
  set f := s.orderEmbOfFin hs
  have hmem : ∀ m : Fin N.card, ∃ j ∈ N, φ j = f m := fun m =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem s hs m)
  choose g hgN hgφ using hmem
  have hpos : 0 < N.card := Finset.card_pos.2 hN
  refine ⟨fun m => if h : m < N.card then g ⟨m, h⟩ else g ⟨0, hpos⟩, ?_, ?_, ?_⟩
  · intro m hm
    simp only [hm, dif_pos]
    exact hgN _
  · intro m hm m' hm' hlt
    simp only [hm, hm', dif_pos, hgφ]
    exact f.strictMono (Fin.mk_lt_mk.2 hlt)
  · intro j hj
    have : φ j ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem φ hj
    obtain ⟨m, hm⟩ := this
    refine ⟨m, m.2, ?_⟩
    simp only [m.2, dif_pos, Fin.eta]
    exact hinj (hgN m) hj (by rw [hgφ, hm])

lemma sin_pos_lt_pi_of_lt_two_pi {x : ℝ} (h2 : x ≤ 2 * π) (hs : 0 < Real.sin x) :
    x < π := by
  by_contra hc
  push Not at hc
  have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := x - 2 * π) (by linarith) (by linarith)
  rw [Real.sin_sub_two_pi] at this
  linarith

lemma sin_pos_lt_neg_pi {x : ℝ} (h0 : x < 0) (hs : 0 < Real.sin x) :
    x < -π := by
  have := sin_pos_lt_pi_of_lt_two_pi (x := x + 2 * π) (by linarith)
    (by rwa [Real.sin_add_two_pi])
  linarith

lemma sin_pos_of_lt_neg_pi {x : ℝ} (h1 : x < -π) (h2 : -(2 * π) < x) : 0 < Real.sin x := by
  rw [← Real.sin_add_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma circle_cycle {ι : Type*} {N : Finset ι} (hN : N.Nonempty) (φ : ι → ℝ)
    (hφ : ∀ j ∈ N, -π < φ j ∧ φ j ≤ π) (hinj : Set.InjOn φ N)
    (hnext : ∀ j ∈ N, ∃ b ∈ N, 0 < Real.sin (φ b - φ j) ∧
      ∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ j) ∧ 0 < Real.sin (φ b - φ l))) :
    ∃ (k : ℕ) (e : ℕ → ι) (θ : ℕ → ℝ), ValidGaps k θ ∧ (∀ m < k, e m ∈ N) ∧
      (∀ m < k, ∀ m' < k, e m = e m' → m = m') ∧ (∀ j ∈ N, ∃ m < k, e m = j) ∧
      (∀ m < k, ∃ n : ℤ, θ m = φ (e ((m + 1) % k)) - φ (e m) + n * (2 * π)) ∧
      (∀ m < k, ∀ b ∈ N, 0 < Real.sin (φ b - φ (e m)) →
        (∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ (e m)) ∧ 0 < Real.sin (φ b - φ l))) →
          b = e ((m + 1) % k)) ∧
      (∀ ψ : ℝ, -π < ψ → ψ ≤ π → ∃ m < k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ θ m ∧
        ∃ n : ℤ, ψ = φ (e m) + t + n * (2 * π)) := by
  obtain ⟨e, heN, hmono, hsurj⟩ := exists_sorted_enum hN φ hinj
  set k := N.card with hk_def
  have hkpos : 0 < k := Finset.card_pos.2 hN
  set F : ℕ → ℝ := fun m => φ (e m) with hF
  have hFr : ∀ m < k, -π < F m ∧ F m ≤ π := fun m hm => hφ _ (heN m hm)
  have hFle : ∀ m < k, ∀ m' < k, m ≤ m' → F m ≤ F m' := by
    intro m hm m' hm' hle
    rcases hle.lt_or_eq with h | h
    · exact (hmono m hm m' hm' h).le
    · rw [h]
  have heinj : ∀ m < k, ∀ m' < k, e m = e m' → m = m' := by
    intro m hm m' hm' he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hmono m hm m' hm' h; rw [he] at this; exact lt_irrefl _ this
    · have := hmono m' hm' m hm h; rw [he] at this; exact lt_irrefl _ this

  have hsucc_lt : ∀ m < k, (m + 1) % k < k := fun m _ => Nat.mod_lt _ hkpos

  have key : ∀ m < k, ∀ b ∈ N, 0 < Real.sin (φ b - φ (e m)) →
      (∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ (e m)) ∧ 0 < Real.sin (φ b - φ l))) →
        b = e ((m + 1) % k) := by
    intro m hm b hb hsb hnone
    obtain ⟨m', hm', rfl⟩ := hsurj b hb
    have hmm' : m' ≠ m := by
      rintro rfl; simp at hsb
    by_contra hne
    have hm'n : m' ≠ (m + 1) % k := fun h => hne (by rw [h])
    apply hnone (e ((m + 1) % k)) (heN _ (hsucc_lt m hm))
    have hb1 := hFr m' hm'
    have hj1 := hFr m hm
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hm'n ⊢
      have hn1 := hFr (m + 1) hlt
      have hjn : F m < F (m + 1) := hmono m hm (m + 1) hlt (by omega)
      rcases Nat.lt_or_gt_of_ne hm'n with h1 | h1
      ·
        have h2 : m' < m := by omega
        have hbj : F m' < F m := hmono m' hm' m hm h2
        have hd := sin_pos_lt_neg_pi (x := F m' - F m) (by linarith) hsb
        refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
          sin_pos_of_lt_neg_pi (by linarith) (by linarith)⟩
      · have hnb : F (m + 1) < F m' := hmono (m + 1) hlt m' hm' h1
        have hd := sin_pos_lt_pi_of_lt_two_pi (x := F m' - F m) (by linarith) hsb
        exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
    · have hmk : m + 1 = k := by omega
      rw [hmk, Nat.mod_self] at hm'n ⊢
      have h0 := hFr 0 hkpos
      have h2 : 0 < m' := Nat.pos_of_ne_zero hm'n
      have h3 : m' < m := by omega
      have hnb : F 0 < F m' := hmono 0 hkpos m' hm' h2
      have hbj : F m' < F m := hmono m' hm' m hm h3
      have hd := sin_pos_lt_neg_pi (x := F m' - F m) (by linarith) hsb
      exact ⟨sin_pos_of_lt_neg_pi (by linarith) (by linarith),
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

  set θ : ℕ → ℝ := fun m => if m + 1 < k then F (m + 1) - F m else F 0 - F m + 2 * π with hθ
  have hθcong : ∀ m < k, ∃ n : ℤ, θ m = φ (e ((m + 1) % k)) - φ (e m) + n * (2 * π) := by
    intro m hm
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · refine ⟨0, ?_⟩
      simp only [hθ, hlt, if_true, Nat.mod_eq_of_lt hlt, hF]; simp
    · refine ⟨1, ?_⟩
      have hmk : m + 1 = k := by omega
      simp only [hθ, hmk, Nat.mod_self, hF]; simp
  have hθsin : ∀ m < k, 0 < Real.sin (θ m) := by
    intro m hm
    obtain ⟨b, hb, hsb, hnone⟩ := hnext (e m) (heN m hm)
    have hbe := key m hm b hb hsb hnone
    obtain ⟨n, hn⟩ := hθcong m hm
    rw [hn, ← hbe, Real.sin_add_int_mul_two_pi]
    exact hsb
  have hθpos : ∀ m < k, 0 < θ m ∧ θ m ≤ 2 * π := by
    intro m hm
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · have := hmono m hm (m + 1) hlt (by omega)
      have h1 := hFr m hm
      have h2 := hFr (m + 1) hlt
      simp only [hθ, hlt, if_true]
      constructor <;> linarith
    · have := hFle 0 hkpos m hm (Nat.zero_le _)
      have h1 := hFr m hm
      have h2 := hFr 0 hkpos
      simp only [hθ, show ¬ (m + 1 < k) by omega, if_false]
      constructor <;> linarith
  have hθlt : ∀ m < k, θ m < π := fun m hm =>
    sin_pos_lt_pi_of_lt_two_pi (hθpos m hm).2 (hθsin m hm)
  have hsum : ∑ m ∈ range k, θ m = 2 * π := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', Finset.sum_range_succ]
    have h1 : ∑ m ∈ range k', θ m = ∑ m ∈ range k', (F (m + 1) - F m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have : m + 1 < k := by rw [hk']; simp at hm; omega
      simp only [hθ, this, if_true]
    rw [h1, Finset.sum_range_sub]
    simp only [hθ, show ¬ (k' + 1 < k) by omega, if_false]
    ring
  have hk3 : 3 ≤ k := by
    by_contra hc
    push Not at hc
    have : ∑ m ∈ range k, θ m < ∑ m ∈ range k, π :=
      Finset.sum_lt_sum_of_nonempty (by simp; omega) fun m hm => hθlt m (Finset.mem_range.1 hm)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
    nlinarith [Real.pi_pos]
  refine ⟨k, e, θ, ⟨hk3, fun m hm => (hθpos m hm).1, hθlt, hsum⟩, heN, heinj, hsurj, hθcong, key,
    ?_⟩

  intro ψ hψ1 hψ2
  have h0 := hFr 0 hkpos
  by_cases hψ0 : ψ < F 0
  · refine ⟨k - 1, by omega, ψ + 2 * π - F (k - 1), ?_, ?_, -1, by push_cast; ring⟩
    · have := hFr (k - 1) (by omega); linarith
    · simp only [hθ, show ¬ (k - 1 + 1 < k) by omega, if_false]
      linarith
  · push Not at hψ0
    set A := (range k).filter (fun m => F m ≤ ψ) with hA
    have hAne : A.Nonempty := ⟨0, by simp [hA, hkpos, hψ0]⟩
    set m := A.max' hAne with hm_def
    have hmA : m ∈ A := A.max'_mem hAne
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hmA
    refine ⟨m, hmA.1, ψ - F m, by linarith [hmA.2], ?_, 0, by push_cast; ring⟩
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · simp only [hθ, hlt, if_true]
      have : ¬ (F (m + 1) ≤ ψ) := by
        intro h
        have : m + 1 ∈ A := by simp [hA, hlt, h]
        have := A.le_max' _ this
        omega
      push Not at this
      linarith
    · simp only [hθ, show ¬ (m + 1 < k) by omega, if_false]
      linarith

end

end CircleOrder
section FanLink

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

variable {ι : Type*} {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}

lemma vol3_self_mid' (a c : Space3) : vol3 a a c = 0 := by unfold vol3; ring

lemma vol3_self_right' (a b : Space3) : vol3 a b b = 0 := by unfold vol3; ring

lemma vol3_self_out' (a b : Space3) : vol3 a b a = 0 := by unfold vol3; ring

lemma IsSimplicialFan.inner_sq_lt_one_of_edge (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) {i j : ι} (hij : FanEdge T i j) : inner ℝ (u i) (u j) ^ 2 < 1 := by
  obtain ⟨hne, τ, hτ, hiτ, hjτ⟩ := hij
  exact hfan.inner_sq_lt_one hu hτ hiτ hjτ hne

lemma ne_of_vol3_pos {a b c : Space3} (h : 0 < vol3 a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [vol3_self_mid'] at h; exact lt_irrefl _ h
  · rw [vol3_self_out'] at h; exact lt_irrefl _ h
  · rw [vol3_self_right'] at h; exact lt_irrefl _ h

lemma ne_idx_of_vol3_pos {i j b : ι} (h : 0 < vol3 (u i) (u j) (u b)) : i ≠ j ∧ i ≠ b ∧ j ≠ b := by
  obtain ⟨h1, h2, h3⟩ := ne_of_vol3_pos h
  exact ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e])⟩

lemma IsSimplicialFan.exists_next (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {i j : ι} (hij : FanEdge T i j) :
    ∃ b, ({i, j, b} : Finset ι) ∈ T ∧ 0 < vol3 (u i) (u j) (u b) := by
  have hc := hfan.inner_sq_lt_one_of_edge hu hij
  obtain ⟨hne, τ, hτ, hiτ, hjτ⟩ := hij
  have hi := hfan.subset τ hτ hiτ
  have hj := hfan.subset τ hτ hjτ
  set n := -cross3 (u i) (u j) with hn_def
  have hn : n ≠ 0 := by
    intro h0
    have h1 : cross3 (u i) (u j) = 0 := neg_eq_zero.1 h0
    have h2 := norm_cross3_sq (u i) (u j)
    rw [h1, hu i hi, hu j hj, norm_zero] at h2
    nlinarith
  have hni : inner ℝ (u i) n = 0 := by
    rw [hn_def, inner_neg_right, real_inner_comm, inner_cross3_left, neg_zero]
  have hnj : inner ℝ (u j) n = 0 := by
    rw [hn_def, inner_neg_right, real_inner_comm, inner_cross3_right, neg_zero]
  obtain ⟨τ', hτ', hiτ', hjτ', b, hbτ', hb⟩ :=
    hfan.exists_cone_other_side hτ hiτ hjτ hne hn hni hnj
  have hv : 0 < vol3 (u i) (u j) (u b) := by
    rw [hn_def, inner_neg_right, real_inner_comm, inner_cross3] at hb
    linarith
  obtain ⟨-, hbi, hbj⟩ := ne_idx_of_vol3_pos hv
  obtain ⟨a, hai, haj, rfl⟩ := hfan.exists_third hτ' hiτ' hjτ' hne
  have hba : b = a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbτ'
    rcases hbτ' with h | h | h
    · exact absurd h.symm hbi
    · exact absurd h.symm hbj
    · exact h
  subst hba
  exact ⟨b, hτ', hv⟩

lemma IsSimplicialFan.no_between (hfan : IsSimplicialFan S u T) {i j b l : ι}
    (hτ : ({i, j, b} : Finset ι) ∈ T) (hv : 0 < vol3 (u i) (u j) (u b)) (hl : FanEdge T i l)
    (h1 : 0 < vol3 (u i) (u j) (u l)) (h2 : 0 < vol3 (u i) (u l) (u b)) : False := by
  obtain ⟨hij, hib, hjb⟩ := ne_idx_of_vol3_pos hv
  set D := vol3 (u i) (u j) (u b)
  set V' := vol3 (u l) (u j) (u b)
  set ε := D / (2 * (|V'| + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hεV : ε * |V'| ≤ D / 2 := by
    rw [hε_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg V']
  set z := (1 : ℝ) • u i + ε • u l with hz_def
  have hz : z ∈ intCone u {i, j, b} := by
    rw [mem_intCone_three_iff hij hib hjb hv.ne']
    refine ⟨div_pos ?_ hv, div_pos ?_ hv, div_pos ?_ hv⟩
    · rw [hz_def, vol3_comb_left]
      have := neg_abs_le V'
      nlinarith
    · rw [hz_def, vol3_comb_mid, vol3_self_mid']
      nlinarith
    · rw [hz_def, vol3_comb_right, vol3_self_out']
      nlinarith
  exact hfan.not_mem_edge_of_int hτ hz hl (mem_finCone_pair hl.1 zero_le_one hε.le)

theorem IsSimplicialFan.exists_link_at (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {i : ι} (hi : i ∈ S) :
    ∃ (k : ℕ) (e : ℕ → ι) (θ : ℕ → ℝ), ValidGaps k θ ∧
      (∀ m < k, e m ∈ S.erase i) ∧
      (∀ m < k, ∀ m' < k, e m = e m' → m = m') ∧
      (∀ m < k, inner ℝ (u i) (u (e m)) ^ 2 < 1) ∧
      (∀ m < k, Real.sin (θ m) * (√(1 - inner ℝ (u i) (u (e m)) ^ 2) *
        √(1 - inner ℝ (u i) (u (e ((m + 1) % k))) ^ 2)) =
          vol3 (u i) (u (e m)) (u (e ((m + 1) % k)))) ∧
      (∀ m < k, Real.cos (θ m) * (√(1 - inner ℝ (u i) (u (e m)) ^ 2) *
        √(1 - inner ℝ (u i) (u (e ((m + 1) % k))) ^ 2)) =
          inner ℝ (u (e m)) (u (e ((m + 1) % k))) -
            inner ℝ (u i) (u (e m)) * inner ℝ (u i) (u (e ((m + 1) % k)))) ∧
      (∀ m < k, ({i, e m, e ((m + 1) % k)} : Finset ι) ∈ T) ∧
      (∀ m < k, 0 < vol3 (u i) (u (e m)) (u (e ((m + 1) % k)))) ∧
      (∀ j b, ({i, j, b} : Finset ι) ∈ T → 0 < vol3 (u i) (u j) (u b) →
        ∃ m < k, e m = j ∧ e ((m + 1) % k) = b) ∧
      (∀ x : Space3, ∃ m < k, ∃ γ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        x = γ • u i + α • u (e m) + β • u (e ((m + 1) % k))) := by
  obtain ⟨e1, e2, he1a, he2a, hC, hV⟩ := exists_frame (hu i hi)
  have haa : inner ℝ (u i) (u i) = 1 := by
    rw [real_inner_self_eq_norm_sq, hu i hi]; norm_num
  set N := S.filter (fun j => FanEdge T i j) with hN_def
  have hmemN : ∀ {j}, j ∈ N ↔ j ∈ S ∧ FanEdge T i j := by intro j; simp [hN_def]
  set z : ι → ℂ := fun j => planeC e1 e2 (u j) with hz_def
  set φ : ι → ℝ := fun j => Complex.arg (z j) with hφ_def
  have hnd : ∀ j ∈ N, inner ℝ (u i) (u j) ^ 2 < 1 := fun j hj =>
    hfan.inner_sq_lt_one_of_edge hu (hmemN.1 hj).2
  have hznorm : ∀ j ∈ N, ‖z j‖ = √(1 - inner ℝ (u i) (u j) ^ 2) := fun j hj =>
    planeC_norm_of_unit hC (hu j (hmemN.1 hj).1)
  have hzpos : ∀ j ∈ N, 0 < ‖z j‖ := fun j hj => by
    rw [hznorm j hj]; exact Real.sqrt_pos.2 (by linarith [hnd j hj])
  have hsinv : ∀ j l, Real.sin (φ l - φ j) * (‖z j‖ * ‖z l‖) = vol3 (u i) (u j) (u l) :=
    fun j l => sin_arg_sub hV (u j) (u l)
  have hcosv : ∀ j l, Real.cos (φ l - φ j) * (‖z j‖ * ‖z l‖) =
      inner ℝ (u j) (u l) - inner ℝ (u i) (u j) * inner ℝ (u i) (u l) :=
    fun j l => cos_arg_sub hC (u j) (u l)
  have hsign : ∀ j ∈ N, ∀ l ∈ N, (0 < Real.sin (φ l - φ j) ↔ 0 < vol3 (u i) (u j) (u l)) := by
    intro j hj l hl
    rw [← hsinv j l]
    have := mul_pos (hzpos j hj) (hzpos l hl)
    exact (mul_pos_iff_of_pos_right this).symm
  have hNne : N.Nonempty := by
    obtain ⟨τ, hτ, hiτ⟩ := hused i hi
    obtain ⟨p, q, hpi, -, -, rfl⟩ := hfan.exists_two_others hτ hiτ
    exact ⟨p, hmemN.2 ⟨hfan.subset _ hτ (by simp), hpi.symm, _, hτ, by simp, by simp⟩⟩
  have hφr : ∀ j ∈ N, -π < φ j ∧ φ j ≤ π := fun j _ =>
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hinj : Set.InjOn φ N := by
    intro j hj l hl hφeq
    by_contra hjl
    have hjN := hmemN.1 hj
    have hlN := hmemN.1 hl
    set r := ‖z l‖ / ‖z j‖ with hr_def
    have hr : 0 < r := div_pos (hzpos l hl) (hzpos j hj)
    obtain ⟨hj1, hj2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u j)
    obtain ⟨hl1, hl2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u l)
    have hφeq' : Complex.arg (planeC e1 e2 (u l)) = Complex.arg (planeC e1 e2 (u j)) :=
      hφeq.symm
    have hzj : ‖planeC e1 e2 (u j)‖ ≠ 0 := (hzpos j hj).ne'
    have hre : inner ℝ e1 (u l) = r * inner ℝ e1 (u j) := by
      rw [← hj1, ← hl1, hφeq']; simp only [hr_def, hz_def]; field_simp
    have him : inner ℝ e2 (u l) = r * inner ℝ e2 (u j) := by
      rw [← hj2, ← hl2, hφeq']; simp only [hr_def, hz_def]; field_simp
    set γ := inner ℝ (u i) (u l) - r * inner ℝ (u i) (u j) with hγ
    have hlin : u l = γ • u i + r • u j := by
      apply frame_ext hC
      · simp only [inner_add_right, inner_smul_right, haa, hγ]; ring
      · simp only [inner_add_right, inner_smul_right, he1a, hre]; ring
      · simp only [inner_add_right, inner_smul_right, he2a, him]; ring
    obtain ⟨hij, τ, hτ, hiτ, hjτ⟩ := hjN.2
    obtain ⟨hil, σ, hσ, hiσ, hlσ⟩ := hlN.2
    by_cases hγ0 : 0 ≤ γ
    · apply hfan.ray_not_mem_finCone ⟨σ, hσ, hlσ⟩ hτ (B := {i, j})
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by simp; exact ⟨hil.symm, Ne.symm hjl⟩)
      rw [hlin]
      exact mem_finCone_pair hij hγ0 hr.le
    · push Not at hγ0
      apply hfan.ray_not_mem_finCone ⟨τ, hτ, hjτ⟩ hσ (B := {i, l})
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by simp; exact ⟨hij.symm, hjl⟩)
      have : u j = (-γ / r) • u i + (1 / r) • u l := by
        rw [hlin, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        field_simp
        simp
      rw [this]
      exact mem_finCone_pair hil (div_nonneg (by linarith) hr.le) (by positivity)
  have hbN : ∀ {j b}, ({i, j, b} : Finset ι) ∈ T → 0 < vol3 (u i) (u j) (u b) → j ∈ N ∧ b ∈ N := by
    intro j b hT hv
    obtain ⟨hij, hib, -⟩ := ne_idx_of_vol3_pos hv
    exact ⟨hmemN.2 ⟨hfan.subset _ hT (by simp), hij, _, hT, by simp, by simp⟩,
      hmemN.2 ⟨hfan.subset _ hT (by simp), hib, _, hT, by simp, by simp⟩⟩
  have hnone : ∀ {j b}, ({i, j, b} : Finset ι) ∈ T → 0 < vol3 (u i) (u j) (u b) →
      ∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ j) ∧ 0 < Real.sin (φ b - φ l)) := by
    intro j b hT hv l hl ⟨h1, h2⟩
    obtain ⟨hjN, hbN'⟩ := hbN hT hv
    exact hfan.no_between hT hv (hmemN.1 hl).2 ((hsign j hjN l hl).1 h1)
      ((hsign l hl b hbN').1 h2)
  have hnext' : ∀ j ∈ N, ∃ b ∈ N, 0 < Real.sin (φ b - φ j) ∧
      ∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ j) ∧ 0 < Real.sin (φ b - φ l)) := by
    intro j hj
    obtain ⟨b, hbT, hbv⟩ := hfan.exists_next hu (hmemN.1 hj).2
    have hb := (hbN hbT hbv).2
    exact ⟨b, hb, (hsign j hj b hb).2 hbv, hnone hbT hbv⟩
  obtain ⟨k, e, θ, hval, heN, heinj, hsurj, hcong, hkey, hsector⟩ :=
    circle_cycle hNne φ hφr hinj hnext'
  have hkpos : 0 < k := by have := hval.three_le; omega
  have hmodN : ∀ m < k, e ((m + 1) % k) ∈ N := fun m _ => heN _ (Nat.mod_lt _ hkpos)
  have hsucc : ∀ m < k, ({i, e m, e ((m + 1) % k)} : Finset ι) ∈ T ∧
      0 < vol3 (u i) (u (e m)) (u (e ((m + 1) % k))) := by
    intro m hm
    have hj := heN m hm
    obtain ⟨b, hbT, hbv⟩ := hfan.exists_next hu (hmemN.1 hj).2
    have hb := (hbN hbT hbv).2
    have := hkey m hm b hb ((hsign _ hj b hb).2 hbv) (hnone hbT hbv)
    rw [← this]
    exact ⟨hbT, hbv⟩
  refine ⟨k, e, θ, hval, ?_, heinj, fun m hm => hnd _ (heN m hm), ?_, ?_,
    fun m hm => (hsucc m hm).1, fun m hm => (hsucc m hm).2, ?_, ?_⟩
  · intro m hm
    obtain ⟨h1, h2⟩ := hmemN.1 (heN m hm)
    exact Finset.mem_erase.2 ⟨h2.1.symm, h1⟩
  · intro m hm
    obtain ⟨n, hn⟩ := hcong m hm
    rw [hn, Real.sin_add_int_mul_two_pi, ← hznorm _ (heN m hm), ← hznorm _ (hmodN m hm)]
    exact hsinv _ _
  · intro m hm
    obtain ⟨n, hn⟩ := hcong m hm
    rw [hn, Real.cos_add_int_mul_two_pi, ← hznorm _ (heN m hm), ← hznorm _ (hmodN m hm)]
    exact hcosv _ _
  · intro j b hT hv
    obtain ⟨hjN, hbN'⟩ := hbN hT hv
    obtain ⟨m, hm, rfl⟩ := hsurj j hjN
    exact ⟨m, hm, rfl, (hkey m hm b hbN' ((hsign _ hjN _ hbN').2 hv) (hnone hT hv)).symm⟩
  · intro x
    by_cases hx0 : planeC e1 e2 x = 0
    · refine ⟨0, hkpos, inner ℝ (u i) x, 0, 0, le_refl _, le_refl _, ?_⟩
      have h1 : inner ℝ e1 x = 0 := by
        have := congrArg Complex.re hx0; simpa [planeC] using this
      have h2 : inner ℝ e2 x = 0 := by
        have := congrArg Complex.im hx0; simpa [planeC] using this
      apply frame_ext hC
      · simp only [inner_add_right, inner_smul_right, haa]; ring
      · simp only [inner_add_right, inner_smul_right, he1a, h1]; ring
      · simp only [inner_add_right, inner_smul_right, he2a, h2]; ring
    · set ψ := Complex.arg (planeC e1 e2 x) with hψ_def
      obtain ⟨m, hm, t, ht0, htθ, n, hψ⟩ :=
        hsector ψ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      have hja := heN m hm
      have hjb := hmodN m hm
      obtain ⟨n', hn'⟩ := hcong m hm
      have hθ0 := hval.pos m hm
      have hθπ := hval.lt_pi m hm
      have hθs : 0 < Real.sin (θ m) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
      have hst : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
      have hsθt : 0 ≤ Real.sin (θ m - t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hza := hzpos _ hja
      have hzb := hzpos _ hjb
      set W := ‖planeC e1 e2 x‖ with hW
      have hW0 : 0 ≤ W := norm_nonneg _
      set α := W * Real.sin (θ m - t) / (Real.sin (θ m) * ‖z (e m)‖) with hα
      set β := W * Real.sin t / (Real.sin (θ m) * ‖z (e ((m + 1) % k))‖) with hβ
      refine ⟨m, hm, inner ℝ (u i) x - α * inner ℝ (u i) (u (e m)) -
        β * inner ℝ (u i) (u (e ((m + 1) % k))), α, β, by positivity, by positivity, ?_⟩
      obtain ⟨hx1, hx2⟩ := planeC_re_im (e1 := e1) (e2 := e2) x
      obtain ⟨ha1, ha2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u (e m))
      obtain ⟨hb1, hb2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u (e ((m + 1) % k)))
      have hψ' : ψ = (φ (e m) + t) + n * (2 * π) := by rw [hψ]
      have hφb : φ (e ((m + 1) % k)) = (φ (e m) + θ m) + ((-n' : ℤ) : ℝ) * (2 * π) := by
        rw [hn']; push_cast; ring
      have hcψ : Real.cos ψ = Real.cos (φ (e m) + t) := by
        rw [hψ', Real.cos_add_int_mul_two_pi]
      have hsψ : Real.sin ψ = Real.sin (φ (e m) + t) := by
        rw [hψ', Real.sin_add_int_mul_two_pi]
      have hcb : Real.cos (φ (e ((m + 1) % k))) = Real.cos (φ (e m) + θ m) := by
        rw [hφb, Real.cos_add_int_mul_two_pi]
      have hsb : Real.sin (φ (e ((m + 1) % k))) = Real.sin (φ (e m) + θ m) := by
        rw [hφb, Real.sin_add_int_mul_two_pi]
      apply frame_ext hC
      · simp only [inner_add_right, inner_smul_right, haa]; ring
      · simp only [inner_add_right, inner_smul_right, he1a]
        rw [← hx1, ← ha1, ← hb1]
        simp only [hφ_def, hz_def] at hcb
        rw [hcψ, hcb, hα, hβ]
        field_simp
        rw [Real.cos_add, Real.cos_add, Real.sin_sub]
        ring
      · simp only [inner_add_right, inner_smul_right, he2a]
        rw [← hx2, ← ha2, ← hb2]
        simp only [hφ_def, hz_def] at hsb
        rw [hsψ, hsb, hα, hβ]
        field_simp
        rw [Real.sin_add, Real.sin_add, Real.sin_sub]
        ring

lemma sum_rot3 {P : Finset (ι × ι × ι)} (key : ι → ℕ)
    (hrot : ∀ t ∈ P, (t.2.1, t.2.2, t.1) ∈ P)
    (hdist : ∀ t ∈ P, key t.1 ≠ key t.2.1 ∧ key t.1 ≠ key t.2.2 ∧ key t.2.1 ≠ key t.2.2)
    (F : ι → ι → ι → ℝ) :
    ∑ t ∈ P, F t.1 t.2.1 t.2.2 =
      ∑ t ∈ P.filter (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2),
        (F t.1 t.2.1 t.2.2 + F t.2.1 t.2.2 t.1 + F t.2.2 t.1 t.2.1) := by
  set Q := P.filter (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2) with hQ
  set B := P.filter (fun t => key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1) with hB
  set C := P.filter (fun t => key t.2.1 < key t.1 ∧ key t.2.1 < key t.2.2) with hC
  have hrot2 : ∀ t ∈ P, (t.2.2, t.1, t.2.1) ∈ P := fun t ht => hrot _ (hrot t ht)
  have hB' : (P.filter (fun t => ¬ (key t.1 < key t.2.1 ∧ key t.1 < key t.2.2))).filter
      (fun t => key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1) = B := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun t ht => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun h' => by omega, h⟩
  have hC' : (P.filter (fun t => ¬ (key t.1 < key t.2.1 ∧ key t.1 < key t.2.2))).filter
      (fun t => ¬ (key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1)) = C := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hdist t ht
    constructor
    · intro ⟨ha, hb⟩; omega
    · intro h; omega
  have hsplit : ∑ t ∈ P, F t.1 t.2.1 t.2.2 =
      ∑ t ∈ Q, F t.1 t.2.1 t.2.2 + ∑ t ∈ B, F t.1 t.2.1 t.2.2 + ∑ t ∈ C, F t.1 t.2.1 t.2.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not P
      (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2),
      ← Finset.sum_filter_add_sum_filter_not
      (P.filter (fun t => ¬ (key t.1 < key t.2.1 ∧ key t.1 < key t.2.2)))
      (fun t => key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1), hB', hC', add_assoc]
  have hBQ : ∑ t ∈ B, F t.1 t.2.1 t.2.2 = ∑ t ∈ Q, F t.2.1 t.2.2 t.1 := by
    symm
    refine Finset.sum_nbij' (fun t => (t.2.1, t.2.2, t.1)) (fun t => (t.2.2, t.1, t.2.1))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [hQ, hB, Finset.mem_filter] at ht ⊢
      exact ⟨hrot t ht.1, ht.2⟩
    · intro t ht
      simp only [hQ, hB, Finset.mem_filter] at ht ⊢
      exact ⟨hrot2 t ht.1, ht.2⟩
    · intro t _; rfl
    · intro t _; rfl
    · intro t _; rfl
  have hCQ : ∑ t ∈ C, F t.1 t.2.1 t.2.2 = ∑ t ∈ Q, F t.2.2 t.1 t.2.1 := by
    symm
    refine Finset.sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [hQ, hC, Finset.mem_filter] at ht ⊢
      exact ⟨hrot2 t ht.1, ht.2.2, ht.2.1⟩
    · intro t ht
      simp only [hQ, hC, Finset.mem_filter] at ht ⊢
      exact ⟨hrot t ht.1, ht.2.2, ht.2.1⟩
    · intro t _; rfl
    · intro t _; rfl
    · intro t _; rfl
  rw [hsplit, hBQ, hCQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem IsSimplicialFan.exists_links (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) :
    ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T' : Finset (ι × ι × ι)),
      (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T' ∧
      (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
      (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
      (∀ i ∈ S, ∀ m < k i, ({i, nbr i m, nbr i ((m + 1) % k i)} : Finset ι) ∈ T) ∧
      (∀ i ∈ S, ∀ m < k i, 0 < vol3 (u i) (u (nbr i m)) (u (nbr i ((m + 1) % k i)))) ∧
      (∀ i ∈ S, ∀ x : Space3, ∃ m < k i, ∃ γ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        x = γ • u i + α • u (nbr i m) + β • u (nbr i ((m + 1) % k i))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ => 0, fun i => (IsEmpty.false i).elim, fun _ _ => 0, ∅, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;> try (intro i; exact (IsEmpty.false i).elim)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro i; exact (IsEmpty.false i).elim)
    · intro F
      have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun i => (IsEmpty.false i).elim
      simp [hS]
  have hloc := fun i (hi : i ∈ S) => hfan.exists_link_at hu hused hi
  choose! k nbr θ hval hmem hinj hnd hsin hcos hcone hpos hconv hsec using hloc
  set key : ι → ℕ := fun j => if h : j ∈ S then (S.equivFin ⟨j, h⟩ : ℕ) else 0 with hkey
  have hkeyinj : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b := by
    intro a ha b hb hab
    simp only [hkey, ha, hb, dif_pos] at hab
    have := S.equivFin.injective (Fin.ext hab)
    simpa using this
  set P := (S ×ˢ S ×ˢ S).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset ι) ∈ T ∧
    0 < vol3 (u t.1) (u t.2.1) (u t.2.2)) with hP
  have hmemP : ∀ {t : ι × ι × ι}, t ∈ P ↔ ({t.1, t.2.1, t.2.2} : Finset ι) ∈ T ∧
      0 < vol3 (u t.1) (u t.2.1) (u t.2.2) := by
    intro t
    simp only [hP, Finset.mem_filter, Finset.mem_product]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨hfan.subset _ h.1 (by simp), hfan.subset _ h.1 (by simp),
        hfan.subset _ h.1 (by simp)⟩, h⟩
  set T' := P.filter (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2) with hT'
  have hflagP : ∀ F : ι → ι → ι → ℝ,
      ∑ i ∈ S, ∑ m ∈ range (k i), F i (nbr i m) (nbr i ((m + 1) % k i)) =
        ∑ t ∈ P, F t.1 t.2.1 t.2.2 := by
    intro F
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1, nbr a.1 a.2, nbr a.1 ((a.2 + 1) % k a.1)))
      ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_sigma, Finset.mem_range] at ha
      exact hmemP.2 ⟨hcone a.1 ha.1 a.2 ha.2, hpos a.1 ha.1 a.2 ha.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_sigma, Finset.mem_range] at ha hb
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2, -⟩ := hab
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h1 h2 ha hb
      subst h1
      have := hinj a1 ha.1 a2 ha.2 b2 hb.2 h2
      subst this
      rfl
    · intro t ht
      obtain ⟨hT, hv⟩ := hmemP.1 ht
      have ha : t.1 ∈ S := hfan.subset _ hT (by simp)
      obtain ⟨m, hm, h1, h2⟩ := hconv t.1 ha t.2.1 t.2.2 hT hv
      refine ⟨⟨t.1, m⟩, Finset.mem_sigma.2 ⟨ha, Finset.mem_range.2 hm⟩, ?_⟩
      simp only [h1, h2]
    · intro a _; rfl
  refine ⟨k, nbr, θ, T', hval, ⟨hnd, ?_, hsin, hcos, ?_, ?_⟩, hmem, hinj, hcone, hpos, hsec⟩
  · intro i hi m hm
    exact (Real.sin_pos_of_pos_of_lt_pi ((hval i hi).pos m hm) ((hval i hi).lt_pi m hm)).ne'
  · intro t ht
    obtain ⟨hT, hv⟩ := hmemP.1 (Finset.mem_filter.1 ht).1
    obtain ⟨h12, h13, h23⟩ := ne_idx_of_vol3_pos hv
    exact ⟨hfan.inner_sq_lt_one hu hT (by simp) (by simp) h12,
      hfan.inner_sq_lt_one hu hT (by simp) (by simp) h13,
      hfan.inner_sq_lt_one hu hT (by simp) (by simp) h23⟩
  · intro F
    rw [hflagP F]
    refine sum_rot3 key ?_ ?_ F
    · intro t ht
      obtain ⟨hT, hv⟩ := hmemP.1 ht
      refine hmemP.2 ⟨?_, ?_⟩
      · have : ({t.2.1, t.2.2, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simpa only [this] using hT
      · simpa only [vol3_cyc] using hv
    · intro t ht
      obtain ⟨hT, hv⟩ := hmemP.1 ht
      obtain ⟨h12, h13, h23⟩ := ne_idx_of_vol3_pos hv
      have h1 : t.1 ∈ S := hfan.subset _ hT (by simp)
      have h2 : t.2.1 ∈ S := hfan.subset _ hT (by simp)
      have h3 : t.2.2 ∈ S := hfan.subset _ hT (by simp)
      exact ⟨fun h => h12 (hkeyinj _ h1 _ h2 h), fun h => h13 (hkeyinj _ h1 _ h3 h),
        fun h => h23 (hkeyinj _ h2 _ h3 h)⟩

end

end FanLink
section RegularFan

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

namespace RegularFan

variable {ι : Type*} (S : Finset ι) (v : ι → Space3) (u : ι → ℝ)

def Feas (a : Space3) : Prop := ∀ m ∈ S, inner ℝ a (v m) ≤ u m

def act (a : Space3) : Finset ι := S.filter (fun m => inner ℝ a (v m) = u m)

def Generic : Prop := ∀ a : Space3, LinearIndependent ℝ (fun m : act S v u a => v m)

def PosSpan : Prop := ∀ d : Space3, d ≠ 0 → ∃ m ∈ S, 0 < inner ℝ d (v m)

def cones : Finset (Finset ι) :=
  S.powerset.filter (fun τ => τ.card = 3 ∧ ∃ a, Feas S v u a ∧ act S v u a = τ)

variable {S v u}

lemma act_subset (a : Space3) : act S v u a ⊆ S := Finset.filter_subset _ _

lemma mem_act {a : Space3} {m : ι} : m ∈ act S v u a ↔ m ∈ S ∧ inner ℝ a (v m) = u m := by
  simp [act]

lemma mem_cones_of {a : Space3} (ha : Feas S v u a) (h3 : (act S v u a).card = 3) :
    act S v u a ∈ cones S v u := by
  simp only [cones, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨act_subset a, h3, a, ha, rfl⟩

lemma card_act_le (hgen : Generic S v u) (a : Space3) : (act S v u a).card ≤ 3 := by
  have := (hgen a).fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using this

lemma exists_perp (A : Finset ι) (hA : A.card < 3) :
    ∃ d : Space3, d ≠ 0 ∧ ∀ m ∈ A, inner ℝ d (v m) = 0 := by
  set K : Submodule ℝ Space3 := Submodule.span ℝ ((A.image v : Finset Space3) : Set Space3)
  have hK : K ≠ ⊤ := by
    intro hK
    have h1 := finrank_span_finset_le_card (R := ℝ) (A.image v)
    have h2 : Set.finrank ℝ ((A.image v : Finset Space3) : Set Space3) = 3 := by
      unfold Set.finrank
      change Module.finrank ℝ K = 3
      rw [hK, finrank_top, finrank_euclideanSpace_fin]
    have h3 := Finset.card_image_le (s := A) (f := v)
    omega
  have hKo : Kᗮ ≠ ⊥ := fun h => hK (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  refine ⟨d, hd0, fun m hm => ?_⟩
  have hvm : v m ∈ K := Submodule.subset_span (by simp; exact ⟨m, hm, rfl⟩)
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal hvm hd

lemma exists_dual {A : Finset ι} (hli : LinearIndependent ℝ (fun m : A => v m)) {k : ι}
    (hk : k ∈ A) : ∃ d : Space3, inner ℝ d (v k) = 1 ∧ ∀ m ∈ A, m ≠ k → inner ℝ d (v m) = 0 := by
  set w : A → Space3 := fun m => v m
  set K : Submodule ℝ Space3 := Submodule.span ℝ (w '' {x | x ≠ ⟨k, hk⟩})
  have hnot : w ⟨k, hk⟩ ∉ K := hli.notMem_span_image (by simp)
  obtain ⟨y, hy, z, hz, hyz⟩ := K.exists_add_mem_mem_orthogonal (v k)
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hnot
    simp only [add_zero] at hyz
    change v k ∈ K
    rw [hyz]; exact hy
  have hzk : inner ℝ z (v k) = ‖z‖ ^ 2 := by
    rw [hyz, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal hy hz, zero_add]
  have hn : ‖z‖ ^ 2 ≠ 0 := by positivity
  refine ⟨(‖z‖ ^ 2)⁻¹ • z, ?_, fun m hm hmk => ?_⟩
  · rw [real_inner_smul_left, hzk, inv_mul_cancel₀ hn]
  · have hvm : v m ∈ K := Submodule.subset_span ⟨⟨m, hm⟩, by simpa using hmk, rfl⟩
    rw [real_inner_smul_left, real_inner_comm, Submodule.inner_right_of_mem_orthogonal hvm hz,
      mul_zero]

lemma eventually_feas {a d : Space3} (ha : Feas S v u a)
    (hd : ∀ m ∈ act S v u a, inner ℝ d (v m) ≤ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Feas S v u (a + s • d) := by
  unfold Feas
  rw [Filter.eventually_all_finset]
  intro m hm
  have hval : ∀ s : ℝ, inner ℝ (a + s • d) (v m) = inner ℝ a (v m) + s * inner ℝ d (v m) := by
    intro s; rw [inner_add_left, real_inner_smul_left]
  by_cases hma : m ∈ act S v u a
  · have hm' := (mem_act.1 hma).2
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hval, hm']
    have := hd m hma
    have hs' : (0 : ℝ) < s := hs
    nlinarith
  · have hlt : inner ℝ a (v m) < u m :=
      lt_of_le_of_ne (ha m hm) fun h => hma (mem_act.2 ⟨hm, h⟩)
    have ht : Tendsto (fun s : ℝ => inner ℝ a (v m) + s * inner ℝ d (v m)) (𝓝[>] 0)
        (𝓝 (inner ℝ a (v m))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun s : ℝ => inner ℝ a (v m) + s * inner ℝ d (v m)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ht.eventually_lt_const hlt] with s hs
    rw [hval]; exact hs.le

lemma tilt {a d : Space3} (ha : Feas S v u a) (hd : ∀ m ∈ act S v u a, inner ℝ d (v m) = 0)
    (hpos : ∃ m ∈ S, 0 < inner ℝ d (v m)) :
    ∃ t : ℝ, Feas S v u (a + t • d) ∧ act S v u a ⊆ act S v u (a + t • d) ∧
      (act S v u a).card < (act S v u (a + t • d)).card := by
  set Q := S.filter (fun m => 0 < inner ℝ d (v m))
  have hQ : Q.Nonempty := by
    obtain ⟨m, hm, hmd⟩ := hpos; exact ⟨m, Finset.mem_filter.2 ⟨hm, hmd⟩⟩
  obtain ⟨m0, hm0, hmin⟩ := Q.exists_min_image
    (fun m => (u m - inner ℝ a (v m)) / inner ℝ d (v m)) hQ
  obtain ⟨hm0S, hm0d⟩ := Finset.mem_filter.1 hm0
  set t := (u m0 - inner ℝ a (v m0)) / inner ℝ d (v m0)
  have hval : ∀ m, inner ℝ (a + t • d) (v m) = inner ℝ a (v m) + t * inner ℝ d (v m) := by
    intro m; rw [inner_add_left, real_inner_smul_left]
  have ht0 : 0 ≤ t := div_nonneg (by linarith [ha m0 hm0S]) hm0d.le
  have hfeas : Feas S v u (a + t • d) := by
    intro m hm
    rw [hval]
    by_cases hmd : 0 < inner ℝ d (v m)
    · have := hmin m (Finset.mem_filter.2 ⟨hm, hmd⟩)
      rw [le_div_iff₀ hmd] at this
      linarith
    · push Not at hmd
      nlinarith [ha m hm]
  have hsub : act S v u a ⊆ act S v u (a + t • d) := by
    intro m hm
    obtain ⟨hmS, hmu⟩ := mem_act.1 hm
    refine mem_act.2 ⟨hmS, ?_⟩
    rw [hval, hd m hm, hmu, mul_zero, add_zero]
  have hm0new : m0 ∈ act S v u (a + t • d) := by
    refine mem_act.2 ⟨hm0S, ?_⟩
    rw [hval]
    simp only [t]
    field_simp
    ring
  have hm0old : m0 ∉ act S v u a := fun h => by
    have := hd m0 h; linarith
  refine ⟨t, hfeas, hsub, Finset.card_lt_card ?_⟩
  exact (Finset.ssubset_iff_of_subset hsub).2 ⟨m0, hm0new, hm0old⟩

theorem exists_cone_superset (hgen : Generic S v u) (hspan : PosSpan S v) {a : Space3}
    (ha : Feas S v u a) {B : Finset ι} (hB : B ⊆ act S v u a) :
    ∃ τ ∈ cones S v u, B ⊆ τ := by
  suffices h : ∀ n, ∀ a, Feas S v u a → B ⊆ act S v u a → S.card - (act S v u a).card = n →
      ∃ τ ∈ cones S v u, B ⊆ τ from h _ a ha hB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hB hn
    rcases (card_act_le hgen a).lt_or_eq with hlt | heq
    · obtain ⟨d, hd0, hd⟩ := exists_perp (v := v) (act S v u a) hlt
      obtain ⟨t, hfeas, hsub, hcard⟩ := tilt ha hd (hspan d hd0)
      have hle := Finset.card_le_card (act_subset (S := S) (v := v) (u := u) (a + t • d))
      exact ih _ (by omega) _ hfeas (hB.trans hsub) rfl
    · exact ⟨_, mem_cones_of ha heq, hB⟩

lemma isCompact_feas (hspan : PosSpan S v) : IsCompact {a | Feas S v u a} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : {a | Feas S v u a} = ⋂ m ∈ S, {a : Space3 | inner ℝ a (v m) ≤ u m} := by
      ext a; simp [Feas]
    rw [this]
    exact isClosed_biInter fun m _ => isClosed_le (by fun_prop) continuous_const
  · set g : Space3 → ℝ := fun d => ∑ m ∈ S, max 0 (inner ℝ d (v m))
    have hgc : Continuous g := by fun_prop
    obtain ⟨d0, hd0, hmin⟩ := (isCompact_sphere (0 : Space3) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) hgc.continuousOn
    have hpos : ∀ d : Space3, d ≠ 0 → 0 < g d := by
      intro d hd
      obtain ⟨m, hm, hmd⟩ := hspan d hd
      exact lt_of_lt_of_le (lt_max_of_lt_right hmd)
        (Finset.single_le_sum (f := fun m => max 0 (inner ℝ d (v m)))
          (fun _ _ => le_max_left _ _) hm)
    have hd0' : d0 ≠ 0 := by
      intro h; rw [h] at hd0; simp at hd0
    set c := g d0
    have hc : 0 < c := hpos d0 hd0'
    set U := ∑ m ∈ S, max 0 (u m)
    have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => le_max_left _ _
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨U / c, fun a ha => ?_⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero, zero_mul]; exact hU
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have hsph : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : Space3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
    have h1 : c ≤ g (‖a‖⁻¹ • a) := hmin hsph
    have h2 : g a = ‖a‖ * g (‖a‖⁻¹ • a) := by
      simp only [g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_max_of_nonneg _ _ hna.le, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ hna.ne', one_mul, mul_zero]
    have h3 : g a ≤ U :=
      Finset.sum_le_sum fun m hm => max_le_max le_rfl (ha m hm)
    nlinarith

lemma finCone_mono {σ τ : Finset ι} (h : σ ⊆ τ) : finCone v σ ⊆ finCone v τ := by
  rintro z ⟨c, hc, rfl⟩
  refine ⟨fun m => if m ∈ σ then c m else 0, fun m _ => ?_, ?_⟩
  · by_cases hm : m ∈ σ
    · simp only [hm, if_true]; exact hc m hm
    · simp [hm]
  · symm
    rw [← Finset.sum_subset h]
    · exact Finset.sum_congr rfl fun m hm => by simp [hm]
    · intro m _ hm; simp [hm]

theorem complete (hgen : Generic S v u) (hspan : PosSpan S v) (hu : ∀ m ∈ S, 0 ≤ u m)
    (z : Space3) : ∃ τ ∈ cones S v u, z ∈ finCone v τ := by
  have hne : ({a | Feas S v u a} : Set Space3).Nonempty :=
    ⟨0, fun m hm => by simpa using hu m hm⟩
  obtain ⟨a0, ha0, hmax⟩ := (isCompact_feas (u := u) hspan).exists_isMaxOn hne
    (f := fun a => inner ℝ a z) (by fun_prop)
  set M := inner ℝ a0 z
  have hmax' : ∀ a, Feas S v u a → inner ℝ a z ≤ M := fun a ha => hmax ha
  suffices h : ∀ n, ∀ a, Feas S v u a → inner ℝ a z = M → S.card - (act S v u a).card = n →
      ∃ τ ∈ cones S v u, z ∈ finCone v τ from h _ a0 ha0 rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha haM hn
    have hval : ∀ (s : ℝ) (d w : Space3), inner ℝ (a + s • d) w = inner ℝ a w + s * inner ℝ d w :=
      fun s d w => by rw [inner_add_left, real_inner_smul_left]
    rcases (card_act_le hgen a).lt_or_eq with hlt | heq
    · obtain ⟨d, hd0, hd⟩ := exists_perp (v := v) (act S v u a) hlt

      have hdz : inner ℝ d z = 0 := by
        by_contra hne0
        obtain ⟨e, he, hez⟩ : ∃ e : Space3, (∀ m ∈ act S v u a, inner ℝ e (v m) = 0) ∧
            0 < inner ℝ e z := by
          rcases lt_or_gt_of_ne hne0 with h | h
          · refine ⟨-d, fun m hm => by rw [inner_neg_left, hd m hm, neg_zero], ?_⟩
            rw [inner_neg_left]; linarith
          · exact ⟨d, hd, h⟩
        obtain ⟨s, hs, hspos⟩ := ((eventually_feas ha fun m hm => (he m hm).le).and
          self_mem_nhdsWithin).exists
        have := hmax' _ hs
        rw [hval] at this
        have hspos' : (0 : ℝ) < s := hspos
        nlinarith
      obtain ⟨t, hfeas, hsub, hcard⟩ := tilt ha hd (hspan d hd0)
      have hle := Finset.card_le_card (act_subset (S := S) (v := v) (u := u) (a + t • d))
      exact ih _ (by omega) _ hfeas (by rw [hval, hdz, mul_zero, add_zero, haM]) rfl
    · refine ⟨_, mem_cones_of ha heq, ?_⟩
      set A := act S v u a
      have hli := hgen a
      have : Nonempty A := by
        have : 0 < A.card := by omega
        obtain ⟨m, hm⟩ := Finset.card_pos.1 this
        exact ⟨⟨m, hm⟩⟩
      have hspanA := hli.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_coe, finrank_euclideanSpace_fin]; exact heq)
      have hz : z ∈ Submodule.span ℝ (Set.range fun m : A => v m) := by
        rw [hspanA]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
      have hcnn : ∀ k : A, 0 ≤ c k := by
        intro k
        by_contra hk
        push Not at hk
        obtain ⟨d, hdk, hd⟩ := exists_dual hli k.2
        have hdz : inner ℝ d z = c k := by
          rw [← hc, inner_sum]
          rw [Finset.sum_eq_single k]
          · rw [real_inner_smul_right, hdk, mul_one]
          · intro m _ hmk
            rw [real_inner_smul_right, hd m m.2 (fun h => hmk (Subtype.ext h)), mul_zero]
          · simp
        have hstep : ∀ m ∈ A, inner ℝ (-d) (v m) ≤ 0 := by
          intro m hm
          rw [inner_neg_left]
          by_cases hmk : m = k
          · rw [hmk, hdk]; norm_num
          · rw [hd m hm hmk, neg_zero]
        obtain ⟨s, hs, hspos⟩ := ((eventually_feas ha hstep).and self_mem_nhdsWithin).exists
        have := hmax' _ hs
        rw [hval, inner_neg_left, hdz] at this
        have hspos' : (0 : ℝ) < s := hspos
        nlinarith
      refine ⟨fun m => if h : m ∈ A then c ⟨m, h⟩ else 0, fun m hm => by
        simp only [hm, dif_pos]; exact hcnn _, ?_⟩
      rw [← hc, ← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun m _ => by simp

theorem inter {τ τ' : Finset ι} (hτ : τ ∈ cones S v u) (hτ' : τ' ∈ cones S v u) :
    finCone v τ ∩ finCone v τ' = finCone v (τ ∩ τ') := by
  apply Set.Subset.antisymm
  · rintro z ⟨⟨c, hc, hzc⟩, ⟨d, hd, hzd⟩⟩
    obtain ⟨-, -, a, ha, rfl⟩ := Finset.mem_filter.1 hτ
    obtain ⟨-, -, a', ha', rfl⟩ := Finset.mem_filter.1 hτ'
    set A := act S v u a
    set A' := act S v u a'
    have e1 : inner ℝ a z = ∑ m ∈ A, c m * u m := by
      rw [hzc, inner_sum]
      exact Finset.sum_congr rfl fun m hm => by rw [real_inner_smul_right, (mem_act.1 hm).2]
    have e2 : inner ℝ a z = ∑ m ∈ A', d m * inner ℝ a (v m) := by
      rw [hzd, inner_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [real_inner_smul_right]
    have e3 : inner ℝ a' z = ∑ m ∈ A', d m * u m := by
      rw [hzd, inner_sum]
      exact Finset.sum_congr rfl fun m hm => by rw [real_inner_smul_right, (mem_act.1 hm).2]
    have e4 : inner ℝ a' z ≤ ∑ m ∈ A, c m * u m := by
      rw [hzc, inner_sum]
      exact Finset.sum_le_sum fun m hm => by
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (ha' m (act_subset a hm)) (hc m hm)
    have hsum : ∑ m ∈ A', d m * (u m - inner ℝ a (v m)) = 0 := by
      apply le_antisymm
      · have : ∑ m ∈ A', d m * (u m - inner ℝ a (v m)) =
            ∑ m ∈ A', d m * u m - ∑ m ∈ A', d m * inner ℝ a (v m) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        linarith
      · exact Finset.sum_nonneg fun m hm =>
          mul_nonneg (hd m hm) (by linarith [ha m (act_subset a' hm)])
    rw [Finset.sum_eq_zero_iff_of_nonneg fun m hm =>
      mul_nonneg (hd m hm) (by linarith [ha m (act_subset a' hm)])] at hsum
    have hzero : ∀ m ∈ A', m ∉ A → d m = 0 := by
      intro m hm hmA
      have hlt : inner ℝ a (v m) < u m :=
        lt_of_le_of_ne (ha m (act_subset a' hm)) fun h => hmA (mem_act.2 ⟨act_subset a' hm, h⟩)
      rcases mul_eq_zero.1 (hsum m hm) with h | h
      · exact h
      · linarith
    refine ⟨d, fun m hm => hd m (Finset.mem_inter.1 hm).2, ?_⟩
    rw [hzd]
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro m hm hmn
    have : m ∉ A := fun h => hmn (Finset.mem_inter.2 ⟨h, hm⟩)
    rw [hzero m hm this, zero_smul]
  · exact Set.subset_inter (finCone_mono Finset.inter_subset_left)
      (finCone_mono Finset.inter_subset_right)

theorem isSimplicialFan (hgen : Generic S v u) (hspan : PosSpan S v) (hu : ∀ m ∈ S, 0 ≤ u m) :
    IsSimplicialFan S v (cones S v u) where
  subset τ hτ := Finset.mem_powerset.1 (Finset.mem_filter.1 hτ).1
  card τ hτ := (Finset.mem_filter.1 hτ).2.1
  indep τ hτ := by
    obtain ⟨-, -, a, -, rfl⟩ := Finset.mem_filter.1 hτ
    exact hgen a
  complete z := complete hgen hspan hu z
  inter τ hτ τ' hτ' := inter hτ hτ'

variable (S v u) in

def StrictWit (B : Finset ι) (a : Space3) : Prop :=
  ∀ m ∈ S, (m ∈ B → inner ℝ a (v m) = u m) ∧ (m ∉ B → inner ℝ a (v m) < u m)

variable (v) in

def HasDual (B : Finset ι) : Prop :=
  ∀ j ∈ B, ∃ d : Space3, inner ℝ d (v j) = 1 ∧ ∀ m ∈ B, m ≠ j → inner ℝ d (v m) = 0

lemma hasDual_single {i : ι} (h : ∃ d : Space3, inner ℝ d (v i) = 1) : HasDual v {i} := by
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst hj
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd, fun m hm hmj => absurd (Finset.mem_singleton.1 hm) hmj⟩

lemma hasDual_pair {i j : ι} (h1 : ∃ d : Space3, inner ℝ d (v i) = 1 ∧ inner ℝ d (v j) = 0)
    (h2 : ∃ d : Space3, inner ℝ d (v j) = 1 ∧ inner ℝ d (v i) = 0) : HasDual v {i, j} := by
  intro l hl
  rcases Finset.mem_insert.1 hl with rfl | hl
  · obtain ⟨d, hd1, hd2⟩ := h1
    refine ⟨d, hd1, fun m hm hml => ?_⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact absurd rfl hml
    · rw [Finset.mem_singleton.1 hm]; exact hd2
  · rw [Finset.mem_singleton.1 hl]
    obtain ⟨d, hd1, hd2⟩ := h2
    refine ⟨d, hd1, fun m hm hml => ?_⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hd2
    · exact absurd (Finset.mem_singleton.1 hm) hml

lemma exists_cone_of_active (hgen : Generic S v u) (hspan : PosSpan S v) {B : Finset ι}
    (hBS : B ⊆ S) (h : ∃ a, Feas S v u a ∧ ∀ m ∈ B, m ∈ S → inner ℝ a (v m) = u m) :
    ∃ τ ∈ cones S v u, B ⊆ τ := by
  obtain ⟨a, ha, hB⟩ := h
  exact exists_cone_superset hgen hspan ha fun m hm =>
    mem_act.2 ⟨hBS hm, hB m hm (hBS hm)⟩

theorem eventually_wit_perturb {k : ι → ℕ} (hk : ∀ m, 1 ≤ k m) {B : Finset ι} {a0 : Space3}
    (hwit : StrictWit S v u B a0) (hdual : HasDual v B) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a, Feas S v (fun m => u m + t ^ k m) a ∧
      ∀ m ∈ B, m ∈ S → inner ℝ a (v m) = u m + t ^ k m := by
  choose D hD1 hD2 using hdual
  set a : ℝ → Space3 := fun t => a0 + ∑ j ∈ B.attach, (t ^ k j.1) • D j.1 j.2 with ha_def
  have hval : ∀ t m, inner ℝ (a t) (v m) =
      inner ℝ a0 (v m) + ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) := by
    intro t m
    simp only [ha_def, inner_add_left, sum_inner, real_inner_smul_left]
  have hB : ∀ t, ∀ m ∈ B, inner ℝ (a t) (v m) = inner ℝ a0 (v m) + t ^ k m := by
    intro t m hm
    rw [hval, Finset.sum_eq_single ⟨m, hm⟩]
    · rw [hD1, mul_one]
    · intro j _ hj
      rw [hD2 j.1 j.2 m hm (fun h => hj (Subtype.ext h.symm)), mul_zero]
    · simp
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m ∈ S, m ∉ B →
      inner ℝ (a t) (v m) - (u m + t ^ k m) < 0 := by
    rw [Filter.eventually_all_finset]
    intro m hm
    by_cases hmB : m ∈ B
    · exact Filter.Eventually.of_forall fun _ h => absurd hmB h
    have hlt := (hwit m hm).2 hmB
    have hcont : Continuous fun t : ℝ => inner ℝ a0 (v m) +
        ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) - (u m + t ^ k m) := by fun_prop
    have h0 : (fun t : ℝ => inner ℝ a0 (v m) +
        ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) - (u m + t ^ k m)) 0 =
        inner ℝ a0 (v m) - u m := by
      simp only
      rw [zero_pow (by have := hk m; omega)]
      rw [Finset.sum_eq_zero fun j _ => by rw [zero_pow (by have := hk j.1; omega), zero_mul]]
      ring
    have ht : Tendsto (fun t : ℝ => inner ℝ a0 (v m) +
        ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) - (u m + t ^ k m)) (𝓝[>] 0)
        (𝓝 (inner ℝ a0 (v m) - u m)) := by
      rw [← h0]; exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    filter_upwards [ht.eventually_lt_const (by linarith : inner ℝ a0 (v m) - u m < 0)] with t ht
      hmB'
    rw [hval]; exact ht
  filter_upwards [hev] with t ht
  refine ⟨a t, fun m hm => ?_, fun m hm hmS => ?_⟩
  · by_cases hmB : m ∈ B
    · rw [hB t m hmB, (hwit m hm).1 hmB]
    · linarith [ht m hm hmB]
  · rw [hB t m hm, (hwit m hmS).1 hm]

lemma eventually_notMem_finset (F : Finset ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ F := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b ∈ F, t ≠ b := by
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases hb : b = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hb]; exact ne_of_gt ht
    · exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hb))
  filter_upwards [this] with t ht htF
  exact ht t htF rfl

lemma finite_bad_params {k : ι → ℕ} (hk : ∀ m, 1 ≤ k m) (hinj : Set.InjOn k (S : Set ι))
    {R : Finset ι} (hR : R ⊆ S) (hdep : ¬ LinearIndependent ℝ (fun m : R => v m)) :
    ∃ F : Finset ℝ, ∀ t, t ∉ F → ¬ ∃ a : Space3, ∀ m ∈ R, inner ℝ a (v m) = u m + t ^ k m := by
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set p : Polynomial ℝ := ∑ i : R, Polynomial.C (g i) *
    (Polynomial.C (u i) + Polynomial.X ^ k i) with hp
  have hcoeff : p.coeff (k i0) = g i0 := by
    rw [hp, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i0]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X_pow]
      have := hk i0.1
      rw [if_neg (by omega)]; simp
    · intro i _ hi
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X_pow]
      have h1 := hk i0.1
      have h2 : k i0.1 ≠ k i.1 := fun h =>
        hi (Subtype.ext (hinj (hR i.2) (hR i0.2) h.symm))
      rw [if_neg (by omega), if_neg h2]; ring
    · simp
  have hp0 : p ≠ 0 := fun h => hi0 (by rw [← hcoeff, h, Polynomial.coeff_zero])
  refine ⟨p.roots.toFinset, fun t ht ⟨a, ha⟩ => ht ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
  have : p.eval t = inner ℝ a (∑ i : R, g i • v i) := by
    rw [hp, Polynomial.eval_finsetSum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, ha i i.2]
    simp
  rw [this, hg, inner_zero_right]

theorem eventually_generic {k : ι → ℕ} (hk : ∀ m, 1 ≤ k m) (hinj : Set.InjOn k (S : Set ι)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Generic S v (fun m => u m + t ^ k m) := by
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ R ∈ S.powerset,
      ¬ LinearIndependent ℝ (fun m : R => v m) →
        ¬ ∃ a : Space3, ∀ m ∈ R, inner ℝ a (v m) = u m + t ^ k m := by
    rw [Filter.eventually_all_finset]
    intro R hR
    by_cases hdep : LinearIndependent ℝ (fun m : R => v m)
    · exact Filter.Eventually.of_forall fun _ h => absurd hdep h
    obtain ⟨F, hF⟩ := finite_bad_params (u := u) hk hinj (Finset.mem_powerset.1 hR) hdep
    filter_upwards [eventually_notMem_finset F] with t ht _
    exact hF t ht
  filter_upwards [hall] with t ht a
  by_contra hdep
  exact ht _ (Finset.mem_powerset.2 (act_subset a)) hdep ⟨a, fun m hm => (mem_act.1 hm).2⟩

end RegularFan

end

end RegularFan
section PolytopeFan

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

lemma posSpan_of_bounded {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hbdd : Bornology.IsBounded (polyK S u h)) {x0 : Space3} (hx0 : x0 ∈ polyK S u h) :
    RegularFan.PosSpan S u := by
  intro d hd
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  set t := (R + ‖x0‖ + 1) / ‖d‖ with ht
  have hR0 : 0 ≤ R := by
    have := hR hx0
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith [norm_nonneg x0]
  have htpos : 0 ≤ t := by positivity
  have hmem : x0 + t • d ∈ polyK S u h := by
    intro m hm
    rw [inner_add_right, inner_smul_right]
    have h1 : inner ℝ (u m) d ≤ 0 := by rw [real_inner_comm]; exact hcon m hm
    have := hx0 m hm
    have := mul_nonpos_of_nonneg_of_nonpos htpos h1
    linarith
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 : ‖t • d‖ = R + ‖x0‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htpos, ht, div_mul_cancel₀ _ hdpos.ne']
  have h3 : ‖t • d‖ ≤ ‖x0 + t • d‖ + ‖x0‖ := by
    have := norm_sub_le (x0 + t • d) x0
    simp only [add_sub_cancel_left] at this
    linarith
  linarith

lemma eventually_not_active {S : Finset ι} {u : ι → Space3} {g : ι → ℝ}
    (hspan : RegularFan.PosSpan S u) {kk : ι → ℕ} (hk : ∀ m, 1 ≤ kk m) {B : Finset ι}
    (hbad : ¬ ∃ a, RegularFan.Feas S u g a ∧ ∀ m ∈ B, inner ℝ a (u m) = g m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ ∃ a, RegularFan.Feas S u (fun m => g m + t ^ kk m) a ∧
      ∀ m ∈ B, inner ℝ a (u m) = g m + t ^ kk m := by
  set G : Space3 → ℝ := fun a => ∑ m ∈ S, max (inner ℝ a (u m) - g m) 0 +
    ∑ m ∈ B, |inner ℝ a (u m) - g m| with hG
  have hGc : Continuous G := by
    simp only [hG]
    fun_prop
  have hG0 : ∀ a, 0 ≤ G a := fun a =>
    add_nonneg (Finset.sum_nonneg fun m _ => le_max_right _ _)
      (Finset.sum_nonneg fun m _ => abs_nonneg _)
  have hGpos : ∀ a, 0 < G a := by
    intro a
    rcases (hG0 a).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hbad
      have h' := h.symm
      rw [hG, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun m _ => le_max_right _ _)
        (Finset.sum_nonneg fun m _ => abs_nonneg _)] at h'
      obtain ⟨h1, h2⟩ := h'
      rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => le_max_right _ _] at h1
      rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => abs_nonneg _] at h2
      refine ⟨a, fun m hm => ?_, fun m hm => ?_⟩
      · have := h1 m hm
        have := le_max_left (inner ℝ a (u m) - g m) 0
        linarith
      · have := h2 m hm
        rw [abs_eq_zero, sub_eq_zero] at this
        exact this
  set Kc := {a | RegularFan.Feas S u (fun m => g m + 1) a} with hKc
  have hKcc : IsCompact Kc := RegularFan.isCompact_feas hspan

  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ a ∈ Kc, δ ≤ G a := by
    rcases Kc.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun a ha => by rw [he] at ha; exact absurd ha (Set.notMem_empty a)⟩
    · obtain ⟨a0, ha0, hmin⟩ := hKcc.exists_isMinOn hne hGc.continuousOn
      exact ⟨G a0, hGpos a0, fun a ha => hmin ha⟩
  set c := min 1 (δ / (2 * ((S.card : ℝ) + B.card + 1))) with hc
  have hcpos : 0 < c := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hcpos] with t ht
  obtain ⟨ht0, htc⟩ := ht
  have ht1 : t ≤ 1 := le_trans htc.le (min_le_left _ _)
  have htδ : t < δ / (2 * ((S.card : ℝ) + B.card + 1)) := lt_of_lt_of_le htc (min_le_right _ _)
  have hpow : ∀ m, t ^ kk m ≤ t := fun m => by
    calc t ^ kk m ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (hk m)
      _ = t := pow_one t
  have hpow0 : ∀ m, 0 ≤ t ^ kk m := fun m => by positivity
  rintro ⟨a, ha, hB⟩
  have haK : a ∈ Kc := fun m hm => by
    have := ha m hm
    have := hpow m
    simp only at this ⊢
    linarith
  have h1 : G a ≤ ∑ m ∈ S, t + ∑ m ∈ B, t := by
    simp only [hG]
    gcongr with m hm m hm
    · refine max_le ?_ ht0.le
      have := ha m hm
      have := hpow m
      linarith
    · rw [hB m hm, add_sub_cancel_left, abs_of_nonneg (hpow0 m)]
      exact hpow m
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h2 := hδG a haK
  have h3 : ((S.card : ℝ) + B.card) * t < δ := by
    have hpos : (0 : ℝ) < 2 * ((S.card : ℝ) + B.card + 1) := by positivity
    rw [lt_div_iff₀ hpos] at htδ
    nlinarith
  linarith

theorem polytope_refined_fan {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ (c0 : Space3) (T : Finset (Finset ι)), (∀ m ∈ S, inner ℝ (u m) c0 < h m) ∧
      IsSimplicialFan S u T ∧ (∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) ∧
      ∀ τ ∈ T, ∃ x ∈ polyK S u h, ∀ m ∈ τ, inner ℝ (u m) x = h m := by
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have : polyK S u h = Set.univ := by ext x; simp [polyK, hS]
    rw [this] at hbdd
    exact NormedSpace.unbounded_univ ℝ Space3 hbdd
  obtain ⟨i0, hi0⟩ := hSne
  have hwit : ∀ i ∈ S, ∃ x ∈ polyK S u h, inner ℝ (u i) x = h i ∧
      ∀ m ∈ S, m ≠ i → inner ℝ (u m) x < h m := by
    intro i hi
    obtain ⟨x, hxi, hxo⟩ := hfac i hi
    refine ⟨x, fun m hm => ?_, hxi, hxo⟩
    by_cases hmi : m = i
    · subst hmi; exact hxi.le
    · exact (hxo m hm hmi).le
  obtain ⟨x0, hx0, -, -⟩ := hwit i0 hi0
  have hspan := posSpan_of_bounded hbdd hx0
  have hui0 : u i0 ≠ 0 := by
    intro h0; have := hu i0 hi0; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨j0, hj0, hj0pos⟩ := hspan (-u i0) (neg_ne_zero.2 hui0)
  have hij : i0 ≠ j0 := by
    rintro rfl
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hu i0 hi0] at hj0pos
    norm_num at hj0pos
  obtain ⟨c0, hc0⟩ := exists_interior_point hfac hi0 hj0 hij
  set h' : ι → ℝ := fun m => h m - inner ℝ (u m) c0 with hh'
  have hh'pos : ∀ m ∈ S, 0 < h' m := fun m hm => by simp only [hh']; linarith [hc0 m hm]
  have hshift : ∀ a m, inner ℝ (u m) (a + c0) = inner ℝ a (u m) + inner ℝ (u m) c0 := by
    intro a m; rw [inner_add_right, real_inner_comm]

  obtain ⟨kk, hk, hkinj⟩ : ∃ kk : ι → ℕ, (∀ m, 1 ≤ kk m) ∧ Set.InjOn kk (S : Set ι) := by
    refine ⟨fun m => if h : m ∈ S then (S.equivFin ⟨m, h⟩ : ℕ) + 1 else 1,
      fun m => by dsimp only; split_ifs <;> omega, ?_⟩
    intro m hm m' hm' h
    simp only [Finset.mem_coe] at hm hm'
    simp only [hm, hm', dif_pos, add_left_inj] at h
    have := S.equivFin.injective (Fin.ext h)
    simpa using this
  set Good : ℝ → Finset ι → Prop := fun t B =>
    ∃ a, RegularFan.Feas S u (fun m => h' m + t ^ kk m) a ∧
      ∀ m ∈ B, m ∈ S → inner ℝ a (u m) = h' m + t ^ kk m with hGood
  have hev_ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ S, Good t {i} := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨x, -, hxi, hxo⟩ := hwit i hi
    refine RegularFan.eventually_wit_perturb hk (a0 := x - c0) ?_
      (RegularFan.hasDual_single ⟨u i, ?_⟩)
    · intro m hm
      have e : inner ℝ (x - c0) (u m) = inner ℝ (u m) x - inner ℝ (u m) c0 := by
        rw [inner_sub_left, real_inner_comm x, real_inner_comm c0]
      refine ⟨fun hmB => ?_, fun hmB => ?_⟩
      · rw [Finset.mem_singleton] at hmB; subst hmB
        rw [e, hxi]
      · rw [Finset.mem_singleton] at hmB
        rw [e]; simp only [hh']; linarith [hxo m hm hmB]
    · rw [real_inner_self_eq_norm_sq, hu i hi]; norm_num
  have hev_bad : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ B ∈ S.powerset,
      (¬ ∃ a, RegularFan.Feas S u h' a ∧ ∀ m ∈ B, inner ℝ a (u m) = h' m) →
      ¬ ∃ a, RegularFan.Feas S u (fun m => h' m + t ^ kk m) a ∧
        ∀ m ∈ B, inner ℝ a (u m) = h' m + t ^ kk m := by
    rw [Filter.eventually_all_finset]
    intro B _
    by_cases hbad : ∃ a, RegularFan.Feas S u h' a ∧ ∀ m ∈ B, inner ℝ a (u m) = h' m
    · exact Filter.Eventually.of_forall fun _ h => absurd hbad h
    · filter_upwards [eventually_not_active hspan hk hbad] with t ht _
      exact ht
  obtain ⟨t, ht, hgen, hr, hb⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((RegularFan.eventually_generic (S := S) (v := u) (u := h') hk hkinj).and
      (hev_ray.and hev_bad))).exists
  have ht0 : (0 : ℝ) < t := ht
  set g : ι → ℝ := fun m => h' m + t ^ kk m with hg
  have hg0 : ∀ m ∈ S, 0 ≤ g m := fun m hm => by
    have := hh'pos m hm; have : 0 ≤ t ^ kk m := by positivity
    simp only [hg]; linarith
  refine ⟨c0, RegularFan.cones S u g, hc0, RegularFan.isSimplicialFan hgen hspan hg0, ?_, ?_⟩
  · intro i hi
    obtain ⟨τ, hτ, hiτ⟩ := RegularFan.exists_cone_of_active hgen hspan
      (Finset.singleton_subset_iff.2 hi) (hr i hi)
    exact ⟨τ, hτ, hiτ (Finset.mem_singleton_self i)⟩
  · intro τ hτ
    have hτ' := hτ
    simp only [RegularFan.cones, Finset.mem_filter] at hτ'
    obtain ⟨hτS, -, a, ha, hact⟩ := hτ'
    by_cases hgood : ∃ a, RegularFan.Feas S u h' a ∧ ∀ m ∈ τ, inner ℝ a (u m) = h' m
    · obtain ⟨b, hb1, hb2⟩ := hgood
      refine ⟨b + c0, fun m hm => ?_, fun m hm => ?_⟩
      · rw [hshift]; have := hb1 m hm; simp only [hh'] at this; linarith
      · rw [hshift, hb2 m hm]; simp only [hh']; ring
    · exfalso
      apply hb τ hτS hgood
      refine ⟨a, ha, fun m hm => ?_⟩
      rw [← hact] at hm
      exact (RegularFan.mem_act.1 hm).2

end

end PolytopeFan
section FacetLinksProof

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

variable {ι : Type*}

lemma perp_two_smul (a e d : Space3) (ha : inner ℝ a d = 0) (he : inner ℝ e d = 0) :
    ‖cross3 a e‖ ^ 2 • d = inner ℝ (cross3 a e) d • cross3 a e := by
  rw [norm_cross3_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [inner_eq_coords] at ha he
  ext k
  simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_coords]
  fin_cases k
  · simp only [Fin.zero_eta, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 0 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 0) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 0 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 0) * he
  · simp only [Fin.mk_one, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 1 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 1) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 1 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 1) * he
  · simp only [Fin.reduceFinMk, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 2 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 2) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 2 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 2) * he

lemma gram_edge_identity {ui uj ub y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) :
    (1 - inner ℝ ui uj ^ 2) * (inner ℝ ub y - inner ℝ ui ub * inner ℝ ui y) -
      (inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) * (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) =
      vol3 ui uj ub * vol3 y ui uj := by
  have hA : inner ℝ ui ui = 1 := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
  have hB : inner ℝ uj uj = 1 := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
  rw [inner_eq_coords] at hA hB
  simp only [inner_eq_coords, vol3]
  linear_combination (-((uj 0 * uj 0 + uj 1 * uj 1 + uj 2 * uj 2) *
      (ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
      (uj 0 * y 0 + uj 1 * y 1 + uj 2 * y 2) * (ub 0 * uj 0 + ub 1 * uj 1 + ub 2 * uj 2))) * hA +
    (-((ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
      (ui 0 * y 0 + ui 1 * y 1 + ui 2 * y 2) * (ub 0 * ui 0 + ub 1 * ui 1 + ub 2 * ui 2))) * hB

lemma edge_half_right {ui uj ub y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) {θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hnd : inner ℝ ui uj ^ 2 < 1) (hnd' : inner ℝ ui ub ^ 2 < 1)
    (hsin : Real.sin θ * (√(1 - inner ℝ ui uj ^ 2) * √(1 - inner ℝ ui ub ^ 2)) = vol3 ui uj ub)
    (hcos : Real.cos θ * (√(1 - inner ℝ ui uj ^ 2) * √(1 - inner ℝ ui ub ^ 2)) =
      inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) :
    ((inner ℝ ub y - inner ℝ ui ub * inner ℝ ui y) / √(1 - inner ℝ ui ub ^ 2) -
      (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) / √(1 - inner ℝ ui uj ^ 2) * Real.cos θ) /
        Real.sin θ = vol3 y ui uj / √(1 - inner ℝ ui uj ^ 2) := by
  set sj := √(1 - inner ℝ ui uj ^ 2) with hsj_def
  set sb := √(1 - inner ℝ ui ub ^ 2) with hsb_def
  have hsj : 0 < sj := Real.sqrt_pos.2 (by linarith)
  have hsb : 0 < sb := Real.sqrt_pos.2 (by linarith)
  have hsj2 : sj ^ 2 = 1 - inner ℝ ui uj ^ 2 := Real.sq_sqrt (by linarith)
  have hV : vol3 ui uj ub ≠ 0 := by
    rw [← hsin]; exact mul_ne_zero hs (mul_ne_zero hsj.ne' hsb.ne')
  have hsθ : Real.sin θ = vol3 ui uj ub / (sj * sb) := by
    rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')]; exact hsin
  have hcθ : Real.cos θ = (inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) / (sj * sb) := by
    rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')]; exact hcos
  have key := gram_edge_identity (ub := ub) (y := y) hui huj
  rw [← hsj2] at key
  rw [hsθ, hcθ]
  field_simp
  linear_combination key

lemma edge_half_left {ui uj ua y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) {θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hnd : inner ℝ ui uj ^ 2 < 1) (hnd' : inner ℝ ui ua ^ 2 < 1)
    (hsin : Real.sin θ * (√(1 - inner ℝ ui ua ^ 2) * √(1 - inner ℝ ui uj ^ 2)) = vol3 ui ua uj)
    (hcos : Real.cos θ * (√(1 - inner ℝ ui ua ^ 2) * √(1 - inner ℝ ui uj ^ 2)) =
      inner ℝ ua uj - inner ℝ ui ua * inner ℝ ui uj) :
    ((inner ℝ ua y - inner ℝ ui ua * inner ℝ ui y) / √(1 - inner ℝ ui ua ^ 2) -
      (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) / √(1 - inner ℝ ui uj ^ 2) * Real.cos θ) /
        Real.sin θ = -vol3 y ui uj / √(1 - inner ℝ ui uj ^ 2) := by
  set sj := √(1 - inner ℝ ui uj ^ 2) with hsj_def
  set sa := √(1 - inner ℝ ui ua ^ 2) with hsa_def
  have hsj : 0 < sj := Real.sqrt_pos.2 (by linarith)
  have hsa : 0 < sa := Real.sqrt_pos.2 (by linarith)
  have hsj2 : sj ^ 2 = 1 - inner ℝ ui uj ^ 2 := Real.sq_sqrt (by linarith)
  have hV : vol3 ui ua uj ≠ 0 := by
    rw [← hsin]; exact mul_ne_zero hs (mul_ne_zero hsa.ne' hsj.ne')
  have hsθ : Real.sin θ = vol3 ui ua uj / (sa * sj) := by
    rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')]; exact hsin
  have hcθ : Real.cos θ = (inner ℝ ua uj - inner ℝ ui ua * inner ℝ ui uj) / (sa * sj) := by
    rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')]; exact hcos
  have key := gram_edge_identity (ub := ua) (y := y) hui huj
  rw [← hsj2, real_inner_comm ua uj] at key
  have hswap : vol3 ui uj ua = -vol3 ui ua uj := by unfold vol3; ring
  rw [hswap] at key
  rw [hsθ, hcθ]
  field_simp
  linear_combination key

lemma facet_inter_diam {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {i j a b : ι} (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hnd : inner ℝ (u i) (u j) ^ 2 < 1) {xm xp : Space3}
    (hxm : xm ∈ polyK S u h) (hxmi : inner ℝ (u i) xm = h i) (hxmj : inner ℝ (u j) xm = h j)
    (hxma : inner ℝ (u a) xm = h a)
    (hxp : xp ∈ polyK S u h) (hxpi : inner ℝ (u i) xp = h i) (hxpj : inner ℝ (u j) xp = h j)
    (hxpb : inner ℝ (u b) xp = h b)
    (hva : 0 < vol3 (u i) (u a) (u j)) (hvb : 0 < vol3 (u i) (u j) (u b)) :
    Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) =
        vol3 (xp - xm) (u i) (u j) / √(1 - inner ℝ (u i) (u j) ^ 2) ∧
      0 ≤ vol3 (xp - xm) (u i) (u j) ∧
      xp - xm = (vol3 (xp - xm) (u i) (u j) / (1 - inner ℝ (u i) (u j) ^ 2)) •
        cross3 (u i) (u j) := by
  set A := cross3 (u i) (u j) with hA_def
  set s2 := 1 - inner ℝ (u i) (u j) ^ 2 with hs2_def
  have hs2pos : 0 < s2 := by linarith
  have hA2 : ‖A‖ ^ 2 = s2 := by rw [hA_def, norm_cross3_sq, hu i hi, hu j hj]; ring
  have hperp : ∀ d, inner ℝ (u i) d = 0 → inner ℝ (u j) d = 0 → d = (inner ℝ A d / s2) • A := by
    intro d h1 h2
    have := perp_two_smul (u i) (u j) d h1 h2
    rw [← hA_def, hA2] at this
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hs2pos.ne', one_smul]
  have hvolA : ∀ x, vol3 x (u i) (u j) = inner ℝ A x := by
    intro x; rw [hA_def, inner_cross3]; exact (vol3_cyc x (u i) (u j)).symm
  have hAb : inner ℝ (u b) A = vol3 (u i) (u j) (u b) := by
    rw [real_inner_comm, hA_def, inner_cross3]
  have hAa : inner ℝ (u a) A = -vol3 (u i) (u a) (u j) := by
    rw [real_inner_comm, hA_def, inner_cross3]; unfold vol3; ring
  set W := vol3 (xp - xm) (u i) (u j) with hW_def
  have hd0 : xp - xm = (W / s2) • A := by
    rw [hW_def, hvolA]
    exact hperp _ (by rw [inner_sub_right, hxpi, hxmi, sub_self])
      (by rw [inner_sub_right, hxpj, hxmj, sub_self])
  have hWnn : 0 ≤ W := by
    have h1 : 0 ≤ inner ℝ (u b) (xp - xm) := by
      rw [inner_sub_right, hxpb]; linarith [hxm b hb]
    rw [hd0, inner_smul_right, hAb] at h1
    have := nonneg_of_mul_nonneg_left h1 hvb
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by linarith [h.2])
  have hseg : polyFacet S u h i ∩ polyFacet S u h j = segment ℝ xm xp := by
    rw [segment_eq_image']
    ext y
    constructor
    · rintro ⟨⟨hyK, hyi⟩, ⟨-, hyj⟩⟩
      set μ := inner ℝ A (y - xm) / s2 with hμ
      have hy : y - xm = μ • A := hperp _ (by rw [inner_sub_right, hyi, hxmi, sub_self])
        (by rw [inner_sub_right, hyj, hxmj, sub_self])
      have hμ0 : 0 ≤ μ := by
        have h1 : inner ℝ (u a) (y - xm) ≤ 0 := by
          rw [inner_sub_right, hxma]; linarith [hyK a ha]
        rw [hy, inner_smul_right, hAa] at h1
        nlinarith
      have hμ1 : μ ≤ W / s2 := by
        have h1 : inner ℝ (u b) (y - xp) ≤ 0 := by
          rw [inner_sub_right, hxpb]; linarith [hyK b hb]
        have : y - xp = (μ - W / s2) • A := by
          rw [sub_smul, ← hy, ← hd0]; abel
        rw [this, inner_smul_right, hAb] at h1
        nlinarith
      by_cases hW0 : W = 0
      · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
        have : μ = 0 := by rw [hW0, zero_div] at hμ1; linarith
        rw [this, zero_smul, sub_eq_zero] at hy
        simp [hy]
      · have hWpos : 0 < W / s2 := div_pos (lt_of_le_of_ne hWnn (Ne.symm hW0)) hs2pos
        refine ⟨μ / (W / s2), ⟨div_nonneg hμ0 hWpos.le, (div_le_one hWpos).2 hμ1⟩, ?_⟩
        simp only
        rw [hd0, smul_smul, div_mul_cancel₀ _ hWpos.ne', ← hy]
        abel
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hlin : ∀ k, inner ℝ (u k) (xm + t • (xp - xm)) =
          (1 - t) * inner ℝ (u k) xm + t * inner ℝ (u k) xp := by
        intro k; rw [inner_add_right, inner_smul_right, inner_sub_right]; ring
      have hK : xm + t • (xp - xm) ∈ polyK S u h := by
        intro k hk
        rw [hlin]
        have := hxm k hk; have := hxp k hk
        nlinarith
      refine ⟨⟨hK, ?_⟩, ⟨hK, ?_⟩⟩
      · rw [hlin, hxmi, hxpi]; ring
      · rw [hlin, hxmj, hxpj]; ring
  refine ⟨?_, hWnn, hd0⟩
  rw [hseg, ← convexHull_pair, convexHull_diam, Metric.diam_pair, dist_comm, dist_eq_norm, hd0,
    norm_smul, Real.norm_of_nonneg (div_nonneg hWnn hs2pos.le)]
  have hAn : ‖A‖ = √s2 := by rw [← hA2, Real.sqrt_sq (norm_nonneg _)]
  rw [hAn]
  have hsq : √s2 ^ 2 = s2 := Real.sq_sqrt hs2pos.le
  have hsqpos : 0 < √s2 := Real.sqrt_pos.2 hs2pos
  rw [eq_div_iff hsqpos.ne', mul_assoc, ← sq, hsq, div_mul_cancel₀ _ hs2pos.ne']

lemma not_present_comb {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hfac : FacetsPresent S u h) (hu : ∀ i ∈ S, ‖u i‖ = 1) {k a b : ι} (hk : k ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hka : k ≠ a) (hkb : k ≠ b) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : u k = α • u a + β • u b) {y : Space3} (hyk : inner ℝ (u k) y = h k)
    (hya : inner ℝ (u a) y = h a) (hyb : inner ℝ (u b) y = h b) : False := by
  obtain ⟨x, hxk, hxo⟩ := hfac k hk
  have hxa := hxo a ha (Ne.symm hka)
  have hxb := hxo b hb (Ne.symm hkb)
  have e1 : inner ℝ (u k) x = α * inner ℝ (u a) x + β * inner ℝ (u b) x := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : h k = α * h a + β * h b := by
    rw [← hyk, ← hya, ← hyb, hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push Not at hc
    have := hu k hk
    rw [hcomb, hc.1, hc.2, zero_smul, zero_smul, add_zero, norm_zero] at this
    exact zero_ne_one this
  rcases hne with h1 | h1
  · have : 0 < α := lt_of_le_of_ne hα (Ne.symm h1)
    nlinarith
  · have : 0 < β := lt_of_le_of_ne hβ (Ne.symm h1)
    nlinarith

lemma facet_inter_subsingleton {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hfac : FacetsPresent S u h) {i j a b : ι} (hi : i ∈ S)
    (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b)
    (hai : a ≠ i) (hbi : b ≠ i) (hV : vol3 (u i) (u a) (u b) ≠ 0) {x : Space3}
    (hx : x ∈ polyK S u h) (hxi : inner ℝ (u i) x = h i) (hxa : inner ℝ (u a) x = h a)
    (hxb : inner ℝ (u b) x = h b) {γ α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : u j = γ • u i + α • u a + β • u b) :
    (polyFacet S u h i ∩ polyFacet S u h j).Subsingleton := by
  have hlin : ∀ y, inner ℝ (u j) y =
      γ * inner ℝ (u i) y + α * inner ℝ (u a) y + β * inner ℝ (u b) y := by
    intro y
    rw [hcomb, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have key : ∀ y ∈ polyFacet S u h i ∩ polyFacet S u h j,
      α * (h a - inner ℝ (u a) y) = 0 ∧ β * (h b - inner ℝ (u b) y) = 0 := by
    rintro y ⟨⟨hyK, hyi⟩, ⟨-, hyj⟩⟩
    have h1 := hlin y
    have h2 := hlin x
    have h3 := hx j hj
    have h4 : 0 ≤ α * (h a - inner ℝ (u a) y) := mul_nonneg hα (by linarith [hyK a ha])
    have h5 : 0 ≤ β * (h b - inner ℝ (u b) y) := mul_nonneg hβ (by linarith [hyK b hb])
    rw [hyj, hyi] at h1
    rw [hxi, hxa, hxb] at h2
    constructor <;> nlinarith
  rintro y1 hy1 y2 hy2
  obtain ⟨⟨hy1K, hy1i⟩, ⟨-, hy1j⟩⟩ := hy1
  obtain ⟨⟨hy2K, hy2i⟩, ⟨-, hy2j⟩⟩ := hy2
  have k1 := key y1 ⟨⟨hy1K, hy1i⟩, ⟨hy1K, hy1j⟩⟩
  have k2 := key y2 ⟨⟨hy2K, hy2i⟩, ⟨hy2K, hy2j⟩⟩
  by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0
  ·
    exfalso
    rw [hα0, hβ0, zero_smul, zero_smul, add_zero, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi hi hji hji hγ (le_refl 0)
        (by rw [hcomb, zero_smul, add_zero]) hy1j hy1i hy1i
    · push Not at hγ
      obtain ⟨w, hwi, hwo⟩ := hfac i hi
      have hw := hwo j hj hji
      rw [hcomb, real_inner_smul_left, hwi] at hw
      rw [hcomb, real_inner_smul_left, hy1i] at hy1j
      linarith
  ·
    exfalso
    have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hy1b : inner ℝ (u b) y1 = h b := by
      have := k1.2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hβ0
      · linarith
    rw [hα0, zero_smul, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi hb hji hjb hγ hβ hcomb hy1j hy1i hy1b
    · push Not at hγ
      refine not_present_comb hfac hu hb hj hi (Ne.symm hjb) hbi (α := 1 / β) (β := -γ / β)
        (by positivity) (div_nonneg (by linarith) hβ) ?_ hy1b hy1j hy1i
      rw [hcomb, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hβ0, one_smul,
        add_comm, ← add_assoc, ← add_smul]
      have : -γ / β + β⁻¹ * γ = 0 := by field_simp; ring
      rw [this, zero_smul, zero_add]
  ·
    exfalso
    have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hy1a : inner ℝ (u a) y1 = h a := by
      have := k1.1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hα0
      · linarith
    rw [hβ0, zero_smul, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi ha hji hja hγ hα hcomb hy1j hy1i hy1a
    · push Not at hγ
      refine not_present_comb hfac hu ha hj hi (Ne.symm hja) hai (α := 1 / α) (β := -γ / α)
        (by positivity) (div_nonneg (by linarith) hα) ?_ hy1a hy1j hy1i
      rw [hcomb, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hα0, one_smul,
        add_comm, ← add_assoc, ← add_smul]
      have : -γ / α + α⁻¹ * γ = 0 := by field_simp; ring
      rw [this, zero_smul, zero_add]
  ·
    have ha1 : inner ℝ (u a) y1 = h a := by
      rcases mul_eq_zero.1 k1.1 with h | h
      · exact absurd h hα0
      · linarith
    have ha2 : inner ℝ (u a) y2 = h a := by
      rcases mul_eq_zero.1 k2.1 with h | h
      · exact absurd h hα0
      · linarith
    have hb1 : inner ℝ (u b) y1 = h b := by
      rcases mul_eq_zero.1 k1.2 with h | h
      · exact absurd h hβ0
      · linarith
    have hb2 : inner ℝ (u b) y2 = h b := by
      rcases mul_eq_zero.1 k2.2 with h | h
      · exact absurd h hβ0
      · linarith
    set d := y2 - y1 with hd
    have hdi : inner ℝ (u i) d = 0 := by rw [hd, inner_sub_right, hy1i, hy2i, sub_self]
    have hda : inner ℝ (u a) d = 0 := by rw [hd, inner_sub_right, ha1, ha2, sub_self]
    have hdb : inner ℝ (u b) d = 0 := by rw [hd, inner_sub_right, hb1, hb2, sub_self]
    have hp := perp_two_smul (u i) (u a) d hdi hda
    have hAb : inner ℝ (u b) (cross3 (u i) (u a)) = vol3 (u i) (u a) (u b) := by
      rw [real_inner_comm, inner_cross3]
    have h1 := congrArg (fun v => inner ℝ (u b) v) hp
    simp only [inner_smul_right, hdb, mul_zero, hAb] at h1
    have h2 : inner ℝ (cross3 (u i) (u a)) d = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hV
    rw [h2, zero_smul] at hp
    have hA : cross3 (u i) (u a) ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hAb; exact hV hAb.symm
    have hA2 : ‖cross3 (u i) (u a)‖ ^ 2 ≠ 0 := by positivity
    have := (smul_eq_zero.1 hp).resolve_left hA2
    rw [hd, sub_eq_zero] at this
    exact this.symm

lemma inner_cross3_cross3 (a b v : Space3) :
    inner ℝ (cross3 a b) (cross3 a v) =
      inner ℝ a a * inner ℝ b v - inner ℝ a v * inner ℝ a b := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

lemma mod_pred_succ {k m : ℕ} (hm : m < k) : ((m + 1) % k + k - 1) % k = m := by
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h, show m + 1 + k - 1 = m + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hm]
  · have : m + 1 = k := by omega
    rw [this, Nat.mod_self, show 0 + k - 1 = m by omega, Nat.mod_eq_of_lt hm]

lemma succ_mod_pred {k m : ℕ} (hm : m < k) : ((m + k - 1) % k + 1) % k = m := by
  have hk : 0 < k := by omega
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    rw [show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (show k - 1 < k by omega),
      Nat.sub_add_cancel hk, Nat.mod_self]
  · rw [show m + k - 1 = (m - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : m - 1 < k), Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hm]

lemma sum_range_pred_mod (k : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range k, G ((m + k - 1) % k) = ∑ m ∈ range k, G m := by
  rw [← sum_range_succ_mod k (fun m => G ((m + k - 1) % k))]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mod_pred_succ (Finset.mem_range.1 hm)]

lemma polyForm_eq_polyBilin (k : ℕ) (θ p : ℕ → ℝ) : polyForm k θ p = polyBilin k θ p p := by
  unfold polyForm polyBilin
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold edgeForm edgeBilin
  ring

lemma facet_area_pos {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hfac : FacetsPresent S u h) {i : ι} (hi : i ∈ S) (c0 : Space3) {k : ℕ}
    {nbr : ι → ℕ → ι} {θ : ℕ → ℝ} (hk : 0 < k) (x : ℕ → Space3)
    (hxi : ∀ m < k, inner ℝ (u i) (x m) = h i)
    (hxj : ∀ m < k, inner ℝ (u (nbr i m)) (x m) = h (nbr i m))
    (hxb : ∀ m < k, inner ℝ (u (nbr i ((m + 1) % k))) (x m) = h (nbr i ((m + 1) % k)))
    (hmem : ∀ m < k, nbr i m ∈ S.erase i)
    (hnd : ∀ m < k, inner ℝ (u i) (u (nbr i m)) ^ 2 < 1)
    (hlen : ∀ m < k, edgeLen k θ (linkSupport u nbr i (fun l => h l - inner ℝ (u l) c0)) m =
      vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) /
        √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2))
    (hW : ∀ m < k, 0 ≤ vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)))
    (hdir : ∀ m < k, x m - x ((m + k - 1) % k) =
      (vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) /
        (1 - inner ℝ (u i) (u (nbr i m)) ^ 2)) • cross3 (u i) (u (nbr i m)))
    (hsec : ∀ d : Space3, ∃ m < k, ∃ γ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      d = γ • u i + α • u (nbr i m) + β • u (nbr i ((m + 1) % k))) :
    0 < polyForm k θ (linkSupport u nbr i (fun l => h l - inner ℝ (u l) c0)) := by
  set h' : ι → ℝ := fun l => h l - inner ℝ (u l) c0 with hh'
  set p := linkSupport u nbr i h' with hp
  have haa : inner ℝ (u i) (u i) = 1 := by rw [real_inner_self_eq_norm_sq, hu i hi]; norm_num
  obtain ⟨w, hwi, hwo⟩ := hfac i hi
  set v := w - c0 with hv
  set z := cross3 (u i) v with hz
  set c : ℕ → ℝ := fun m => inner ℝ (u i) (u (nbr i m)) with hc
  set W : ℕ → ℝ := fun m => vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) with hWdef
  set lam : ℕ → ℝ := fun m => W m / (1 - c m ^ 2) with hlam
  have hs2 : ∀ m < k, 0 < 1 - c m ^ 2 := fun m hm => by simp only [hc]; linarith [hnd m hm]
  have hjS : ∀ m < k, nbr i m ∈ S := fun m hm => (Finset.mem_erase.1 (hmem m hm)).2
  have hji : ∀ m < k, nbr i m ≠ i := fun m hm => (Finset.mem_erase.1 (hmem m hm)).1
  have hgap : ∀ m < k, 0 < h (nbr i m) - inner ℝ (u (nbr i m)) w := fun m hm => by
    have := hwo (nbr i m) (hjS m hm) (hji m hm); linarith

  have hterm : ∀ m < k, edgeLen k θ p m * p m =
      lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) +
        inner ℝ (x m - x ((m + k - 1) % k)) z := by
    intro m hm
    have hsq : √(1 - c m ^ 2) ^ 2 = 1 - c m ^ 2 := Real.sq_sqrt (hs2 m hm).le
    have hspos : 0 < √(1 - c m ^ 2) := Real.sqrt_pos.2 (hs2 m hm)
    have hz' : inner ℝ (x m - x ((m + k - 1) % k)) z =
        lam m * (inner ℝ (u (nbr i m)) v - c m * inner ℝ (u i) v) := by
      rw [hdir m hm, real_inner_smul_left, hz, inner_cross3_cross3, haa]
      simp only [hlam, hWdef, hc]
      ring
    rw [hlen m hm, hz']
    have e2 : lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) +
        lam m * (inner ℝ (u (nbr i m)) v - c m * inner ℝ (u i) v) =
        lam m * (h' (nbr i m) - c m * h' i) := by
      simp only [hh', hv, inner_sub_right, hwi]; ring
    rw [e2]
    show W m / √(1 - c m ^ 2) * ((h' (nbr i m) - c m * h' i) / √(1 - c m ^ 2)) =
      lam m * (h' (nbr i m) - c m * h' i)
    rw [div_mul_div_comm, ← sq, hsq]
    simp only [hlam]
    ring
  have hsumz : ∑ m ∈ range k, inner ℝ (x m - x ((m + k - 1) % k)) z = 0 := by
    simp only [inner_sub_left, Finset.sum_sub_distrib]
    rw [sum_range_pred_mod k (fun m => inner ℝ (x m) z), sub_self]
  have hpf : polyForm k θ p =
      ∑ m ∈ range k, lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) := by
    rw [polyForm_eq_polyBilin, polyBilin_eq_sum_edgeLen,
      Finset.sum_congr rfl fun m hm => hterm m (Finset.mem_range.1 hm), Finset.sum_add_distrib,
      hsumz, add_zero]
  have hlam0 : ∀ m < k, 0 ≤ lam m := fun m hm => div_nonneg (hW m hm) (hs2 m hm).le
  rw [hpf]
  by_contra hcon
  push Not at hcon
  have hzero : ∀ m < k, lam m = 0 := by
    intro m hm
    have hle := Finset.sum_eq_zero_iff_of_nonneg
      (s := range k) (f := fun m => lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w))
      (fun m hm => mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
    have hsum0 : ∑ m ∈ range k, lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) = 0 :=
      le_antisymm hcon (Finset.sum_nonneg fun m hm =>
        mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
    have := hle.1 hsum0 m (Finset.mem_range.2 hm)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (hgap m hm).ne'
  have hstep : ∀ m < k, x m = x ((m + k - 1) % k) := by
    intro m hm
    have := hdir m hm
    have h0 : W m / (1 - c m ^ 2) = 0 := hzero m hm
    simp only [hWdef, hc] at h0
    rw [h0, zero_smul, sub_eq_zero] at this
    exact this
  have hall : ∀ m < k, x m = x 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [hstep (n + 1) hn, show n + 1 + k - 1 = n + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : n < k)]
      exact ih (by omega)
  obtain ⟨m, hm, γ, α, β, hα, hβ, hd⟩ := hsec (w - x 0)
  have hm1 : (m + 1) % k < k := Nat.mod_lt _ hk
  have hda : inner ℝ (u (nbr i m)) (w - x 0) < 0 := by
    rw [inner_sub_right, ← hall m hm, hxj m hm]; linarith [hgap m hm]
  have hdb : inner ℝ (u (nbr i ((m + 1) % k))) (w - x 0) < 0 := by
    rw [inner_sub_right, ← hall m hm, hxb m hm]; linarith [hgap _ hm1]
  have hdi : inner ℝ (u i) (w - x 0) = 0 := by
    rw [inner_sub_right, hwi, hxi 0 hk, sub_self]
  have hnorm : ‖w - x 0‖ ^ 2 = α * inner ℝ (u (nbr i m)) (w - x 0) +
      β * inner ℝ (u (nbr i ((m + 1) % k))) (w - x 0) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hd]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hdi]
    ring
  have h1 : ‖w - x 0‖ ^ 2 ≤ 0 := by
    rw [hnorm]
    have := mul_nonpos_of_nonneg_of_nonpos hα hda.le
    have := mul_nonpos_of_nonneg_of_nonpos hβ hdb.le
    linarith
  have h2 : w - x 0 = 0 := by
    have := sq_nonneg ‖w - x 0‖
    exact norm_eq_zero.1 (by nlinarith)
  rw [h2, inner_zero_right] at hda
  exact lt_irrefl _ hda

lemma vol3_sub_left (a b c d : Space3) : vol3 (a - b) c d = vol3 a c d - vol3 b c d := by
  simp only [vol3, PiLp.sub_apply]; ring

theorem polytope_facetLinks_proof {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T ∧
        (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
        (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
        (∀ i ∈ S, ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m))) ∧
        (∀ i ∈ S, ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (linkSupport u nbr i h')) := by
  obtain ⟨c0, T, hc0, hfan, hused, hvert⟩ := polytope_refined_fan hu hbdd hfac
  choose! vx hvxK hvx using hvert
  obtain ⟨k, nbr, θ, T', hval, hL, hmem, hinj, hcone, hpos, hsec⟩ := hfan.exists_links hu hused
  set h' : ι → ℝ := fun l => h l - inner ℝ (u l) c0 with hh'
  set X : ι → ℕ → Space3 := fun i m => vx {i, nbr i m, nbr i ((m + 1) % k i)} with hX
  have hkpos : ∀ i ∈ S, 0 < k i := fun i hi => by have := (hval i hi).three_le; omega
  have hm1 : ∀ i ∈ S, ∀ m < k i, (m + 1) % k i < k i := fun i hi m _ =>
    Nat.mod_lt _ (hkpos i hi)
  have hXK : ∀ i ∈ S, ∀ m < k i, X i m ∈ polyK S u h := fun i hi m hm =>
    hvxK _ (hcone i hi m hm)
  have hXi : ∀ i ∈ S, ∀ m < k i, inner ℝ (u i) (X i m) = h i := fun i hi m hm =>
    hvx _ (hcone i hi m hm) i (by simp)
  have hXj : ∀ i ∈ S, ∀ m < k i, inner ℝ (u (nbr i m)) (X i m) = h (nbr i m) := fun i hi m hm =>
    hvx _ (hcone i hi m hm) _ (by simp)
  have hXb : ∀ i ∈ S, ∀ m < k i, inner ℝ (u (nbr i ((m + 1) % k i))) (X i m) =
      h (nbr i ((m + 1) % k i)) := fun i hi m hm => hvx _ (hcone i hi m hm) _ (by simp)
  have hnS : ∀ i ∈ S, ∀ m < k i, nbr i m ∈ S := fun i hi m hm =>
    (Finset.mem_erase.1 (hmem i hi m hm)).2

  have hlink : ∀ i ∈ S, ∀ l (y : Space3), inner ℝ (u i) y = h i → inner ℝ (u (nbr i l)) y =
      h (nbr i l) → linkSupport u nbr i h' l =
        (inner ℝ (u (nbr i l)) (y - c0) - inner ℝ (u i) (u (nbr i l)) * inner ℝ (u i) (y - c0)) /
          √(1 - inner ℝ (u i) (u (nbr i l)) ^ 2) := by
    intro i hi l y hyi hyl
    simp only [linkSupport, hh', inner_sub_right, hyi, hyl]

  have hE : ∀ i ∈ S, ∀ m < k i,
      edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
        vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) ∧
      Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m)) =
        vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) ∧
      0 ≤ vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) ∧
      X i m - X i ((m + k i - 1) % k i) =
        (vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          (1 - inner ℝ (u i) (u (nbr i m)) ^ 2)) • cross3 (u i) (u (nbr i m)) := by
    intro i hi m hm
    set mp := (m + k i - 1) % k i with hmp_def
    have hmp : mp < k i := Nat.mod_lt _ (hkpos i hi)
    have hmpm : (mp + 1) % k i = m := succ_mod_pred hm
    have hva : 0 < vol3 (u i) (u (nbr i mp)) (u (nbr i m)) := by
      have := hpos i hi mp hmp; rwa [hmpm] at this
    have hvb := hpos i hi m hm
    have hXmpj : inner ℝ (u (nbr i m)) (X i mp) = h (nbr i m) := by
      have := hXb i hi mp hmp; rwa [hmpm] at this
    obtain ⟨hdiam, hW, hdir⟩ := facet_inter_diam hu hi (hnS i hi m hm) (hnS i hi mp hmp)
      (hnS i hi _ (hm1 i hi m hm)) (hL.nondeg i hi m hm) (hXK i hi mp hmp) (hXi i hi mp hmp)
      hXmpj (hXj i hi mp hmp) (hXK i hi m hm) (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm)
      hva hvb
    refine ⟨?_, hdiam, hW, hdir⟩
    have t2 : (linkSupport u nbr i h' ((m + 1) % k i) -
        linkSupport u nbr i h' m * Real.cos (θ i m)) / Real.sin (θ i m) =
        vol3 (X i m - c0) (u i) (u (nbr i m)) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) := by
      rw [hlink i hi _ (X i m) (hXi i hi m hm) (hXb i hi m hm),
        hlink i hi m (X i m) (hXi i hi m hm) (hXj i hi m hm)]
      exact edge_half_right (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi m hm)
        (hL.nondeg i hi m hm) (hL.nondeg i hi _ (hm1 i hi m hm)) (hL.sin_eq i hi m hm)
        (hL.cos_eq i hi m hm)
    have t1 : (linkSupport u nbr i h' mp - linkSupport u nbr i h' m * Real.cos (θ i mp)) /
        Real.sin (θ i mp) =
        -vol3 (X i mp - c0) (u i) (u (nbr i m)) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) := by
      rw [hlink i hi mp (X i mp) (hXi i hi mp hmp) (hXj i hi mp hmp),
        hlink i hi m (X i mp) (hXi i hi mp hmp) hXmpj]
      have hs := hL.sin_eq i hi mp hmp
      have hc := hL.cos_eq i hi mp hmp
      rw [hmpm] at hs hc
      exact edge_half_left (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi mp hmp)
        (hL.nondeg i hi m hm) (hL.nondeg i hi mp hmp) hs hc
    unfold edgeLen
    rw [← hmp_def, t1, t2, vol3_sub_left (X i m) (X i mp)]
    rw [vol3_sub_left (X i m) c0, vol3_sub_left (X i mp) c0]
    ring
  refine ⟨h', fun i hi => by simp only [hh']; linarith [hc0 i hi], k, nbr, θ, T', hval, hL, hmem,
    hinj, fun i hi m hm => (hE i hi m hm).1.trans (hE i hi m hm).2.1.symm, ?_, ?_⟩
  · intro i hi j hj hnot
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.1 hj
    obtain ⟨m, hm, γ, α, β, hα, hβ, hcomb⟩ := hsec i hi (u j)
    have hb := hm1 i hi m hm
    apply Metric.diam_subsingleton
    exact facet_inter_subsingleton hu hfac hi hjS (hnS i hi m hm) (hnS i hi _ hb) hji
      (Ne.symm (hnot m hm)) (Ne.symm (hnot _ hb)) (Finset.mem_erase.1 (hmem i hi m hm)).1
      (Finset.mem_erase.1 (hmem i hi _ hb)).1 (hpos i hi m hm).ne' (hXK i hi m hm)
      (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm) hα hβ hcomb
  · intro i hi
    exact facet_area_pos hu hfac hi c0 (hkpos i hi) (X i) (hXi i hi) (hXj i hi) (hXb i hi)
      (hmem i hi) (hL.nondeg i hi) (fun m hm => (hE i hi m hm).1)
      (fun m hm => (hE i hi m hm).2.2.1) (fun m hm => (hE i hi m hm).2.2.2) (hsec i hi)

end

end FacetLinksProof
section FanTheorem

open scoped BigOperators

noncomputable section

open Classical

variable {ι : Type*}

theorem noNegativePlane_of_approx {S : Finset ι} {W : ι → ι → ℝ}
    (happrox : ∀ ε > 0, ∃ M : ι → ι → ℝ, NoNegativePlane S M ∧
      ∀ i ∈ S, ∀ j ∈ S, |M i j - W i j| < ε) :
    NoNegativePlane S W := by
  intro f g hneg
  obtain ⟨hA, hD⟩ := gram_of_negPlane hneg

  choose M hM hMW using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  have hconv : ∀ i ∈ S, ∀ j ∈ S,
      Filter.Tendsto (fun n => M n i j) Filter.atTop (nhds (W i j)) := by
    intro i hi j hj
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |M n i j - W i j| < 1 / ((n : ℝ) + 1) := hMW n i hi j hj
      _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
      _ < ε := hN
  have hbil : ∀ p q : ι → ℝ, Filter.Tendsto (fun n => bilinForm S (M n) p q) Filter.atTop
      (nhds (bilinForm S W p q)) := by
    intro p q
    unfold bilinForm
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    exact ((hconv i hi j hj).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hAt := hbil f f
  have hCt := hbil g g
  have hBt := (hbil f g).add (hbil g f)
  have hDt := ((tendsto_const_nhds (x := (4 : ℝ))).mul hAt |>.mul hCt).sub (hBt.pow 2)
  have e1 := hAt.eventually (gt_mem_nhds hA)
  have e2 := hDt.eventually (lt_mem_nhds hD)
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  apply hM n f g
  intro a b hab
  rw [quadForm_comb]
  have := binary_neg_of_disc hn1 hn2 a b hab
  linarith

theorem noNegativePlane_of_diag_congr {S : Finset ι} {W : ι → ι → ℝ} (r : ι → ℝ)
    (hr : ∀ i ∈ S, r i ≠ 0) (h : NoNegativePlane S (fun i j => r i * W i j * r j)) :
    NoNegativePlane S W := by
  intro f g hneg
  apply h (fun i => f i / r i) (fun i => g i / r i)
  intro a b hab
  have := hneg a b hab
  convert this using 1
  unfold quadForm
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hri := hr i hi
  have hrj := hr j hj
  field_simp

theorem polytopeHessian_connected {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ polytopeHessian S u h i j < 0 :=
  polytopeHessian_connected_aux hu hbdd hfac

theorem polytope_facetLinks {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T ∧
        (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
        (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
        (∀ i ∈ S, ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m))) ∧
        (∀ i ∈ S, ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (linkSupport u nbr i h')) :=
  polytope_facetLinks_proof hu hbdd hfac

theorem polytope_facetForms {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (θ : ι → ℕ → ℝ) (G : ι → (ι → ℝ) → ℕ → ℝ),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧
        (∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, polytopeHessian S u h i j * f j =
          polyBilin (k i) (θ i) (G i h') (G i f)) ∧
        (∀ f : ι → ℝ, -quadForm S (polytopeHessian S u h) f =
          ∑ i ∈ S, h' i * polyForm (k i) (θ i) (G i f)) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (G i h')) := by
  obtain ⟨h', hh', k, nbr, θ, T, hθ, hL, hmem, hinj, hlen, hzero, harea⟩ :=
    polytope_facetLinks hu hbdd hfac
  have hrow : ∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, polytopeHessian S u h i j * f j =
      polyBilin (k i) (θ i) (linkSupport u nbr i h') (linkSupport u nbr i f) :=
    fun f i hi => facetRow_of_edges h' hi (hmem i hi) (hinj i hi) (hlen i hi) (hzero i hi) f
  exact ⟨h', hh', k, θ, fun i f => linkSupport u nbr i f, hθ, hrow,
    facetForms_sym_of_row hL _ h' hrow, harea⟩

theorem polytopeHessian_noNegativePlane {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    NoNegativePlane S (polytopeHessian S u h) := by
  obtain ⟨h', hh', k, θ, G, hθ, hrow, hsym, harea⟩ := polytope_facetForms hu hbdd hfac
  exact noNegativePlane_of_facetForms (polytopeHessian_symm S u h)
    (fun i _ j _ hij => polytopeHessian_offdiag_nonpos S u h hij)
    (polytopeHessian_connected hu hbdd hfac) h' hh' k θ hθ G hrow hsym harea

theorem fan_support_exists {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∃ (g : Finset ι → Space3) (h : ι → ℝ), FanSupport S u T W g h := by
  obtain ⟨g, hg, -⟩ := fan_gradient_exists hfan hused hWs hsupp hker
  obtain ⟨h, hs⟩ := hg.fanSupport hfan hu hused hneg
  exact ⟨g, h, hs⟩

theorem fan_matrix_approx {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∀ ε > 0, ∃ h : ι → ℝ, Bornology.IsBounded (polyK S u h) ∧ FacetsPresent S u h ∧
      ∀ i ∈ S, ∀ j ∈ S, |polytopeHessian S u h i j - W i j| < ε := by
  obtain ⟨g, h, hs⟩ := fan_support_exists hfan hu hused hWs hneg hsupp hker
  exact hfan.matrix_approx_of_support hu hinj hused hsupp hker hs

theorem fan_theorem_unit {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    NoNegativePlane S W := by
  apply noNegativePlane_of_approx
  intro ε hε
  obtain ⟨h, hbdd, hfac, hclose⟩ := fan_matrix_approx hfan hu hinj hused hWs hneg hsupp hker ε hε
  exact ⟨_, polytopeHessian_noNegativePlane hu hbdd hfac, hclose⟩

theorem fan_theorem {S : Finset ι} {v : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S v T) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) (hv : ∀ i ∈ S, v i ≠ 0)
    (hray : ∀ i ∈ S, ∀ j ∈ S, ∀ c : ℝ, 0 < c → v i = c • v j → i = j)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • v j = 0) :
    NoNegativePlane S W := by
  set r : ι → ℝ := fun i => ‖v i‖
  have hr : ∀ i ∈ S, 0 < r i := fun i hi => norm_pos_iff.2 (hv i hi)
  apply noNegativePlane_of_diag_congr r fun i hi => (hr i hi).ne'
  set u : ι → Space3 := fun i => (r i)⁻¹ • v i
  have hfan' : IsSimplicialFan S u T := hfan.smul _ fun i hi => inv_pos.2 (hr i hi)
  have hu : ∀ i ∈ S, ‖u i‖ = 1 := by
    intro i hi
    simp only [u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr i hi)]
    exact inv_mul_cancel₀ (hr i hi).ne'
  refine fan_theorem_unit hfan' hu ?_ hused ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    apply hray i hi j hj (r i / r j) (div_pos (hr i hi) (hr j hj))
    have := congrArg (fun w => r i • w) hij
    simp only [u, smul_smul, mul_inv_cancel₀ (hr i hi).ne', one_smul] at this
    rw [this, div_eq_mul_inv]
  · intro i j
    simp only [hWs i j]
    ring
  · intro i hi j hj hij
    have := hneg i hi j hj hij
    have := (hr i hi).le
    have := (hr j hj).le
    have : 0 ≤ r i * r j := by positivity
    nlinarith
  · intro i hi j hj hij hW
    apply hsupp i hi j hj hij
    intro h0
    apply hW
    simp [h0]
  · intro i hi
    have := hker i hi
    calc ∑ j ∈ S, (r i * W i j * r j) • u j = r i • ∑ j ∈ S, W i j • v j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [u, smul_smul]
          congr 1
          field_simp [(hr j hj).ne']
      _ = 0 := by rw [this, smul_zero]

end

end FanTheorem
section LiftedFan

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

def liftedForm (X : Finset Plane) (lam mu : Plane → Plane → ℝ) (s t : Plane → ℝ) : ℝ :=
  (1 / 2) * ∑ x ∈ X, ∑ y ∈ X, lam x y * ((s x - s y) ^ 2 + (t x - t y) ^ 2) -
    ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x + t y) ^ 2

def liftPt (x : Plane) : Space3 := !₂[x 0, x 1, 1]

def liftVec : Plane ⊕ Plane → Space3
  | Sum.inl x => liftPt x
  | Sum.inr x => -liftPt x

def liftedMatrix (X : Finset Plane) (lam mu : Plane → Plane → ℝ) :
    Plane ⊕ Plane → Plane ⊕ Plane → ℝ
  | Sum.inl x, Sum.inl y => (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y
  | Sum.inr x, Sum.inr y => (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y
  | Sum.inl x, Sum.inr y => -mu x y
  | Sum.inr x, Sum.inl y => -mu x y

lemma sum_sum_antisymm (X : Finset Plane) (g : Plane → Plane → ℝ)
    (hg : ∀ x y, g x y = -g y x) : ∑ x ∈ X, ∑ y ∈ X, g x y = 0 := by
  have h : ∑ x ∈ X, ∑ y ∈ X, g x y = -∑ x ∈ X, ∑ y ∈ X, g x y := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hg x y
  linarith

lemma sum_ite_mul_eq (X : Finset Plane) {x : Plane} (hx : x ∈ X) (c a : ℝ) (b : Plane → ℝ) :
    ∑ y ∈ X, (if x = y then c else 0) * a * b y = c * a * b x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro h; exact absurd hx h

theorem liftedForm_eq_quadForm (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x) (s t : Plane → ℝ) :
    liftedForm X lam mu s t = quadForm (X.disjSum X) (liftedMatrix X lam mu) (Sum.elim s t) := by
  unfold quadForm
  rw [Finset.sum_disjSum]
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, liftedMatrix]
  have hrow : ∀ x ∈ X, ∀ f : Plane → ℝ,
      ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * f x * f y =
        ∑ y ∈ X, ((lam x y - mu x y) * f x * f x - lam x y * f x * f y) := by
    intro x hx f
    simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_mul_eq X hx, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← sub_eq_zero]
  unfold liftedForm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have : ∀ x ∈ X,
      ((1 / 2) * ∑ y ∈ X, lam x y * ((s x - s y) ^ 2 + (t x - t y) ^ 2) -
        ∑ y ∈ X, mu x y * (s x + t y) ^ 2) -
      ((∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * s x * s y +
          ∑ y ∈ X, -mu x y * s x * t y) +
        (∑ y ∈ X, -mu x y * t x * s y +
          ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * t x * t y)) =
      ∑ y ∈ X, ((1 / 2) * lam x y * (s y ^ 2 - s x ^ 2 + t y ^ 2 - t x ^ 2) +
        (mu x y * t x ^ 2 - mu x y * t y ^ 2) + (mu x y * t x * s y - mu x y * s x * t y)) := by
    intro x hx
    rw [hrow x hx s, hrow x hx t, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_congr rfl this]
  apply sum_sum_antisymm
  intro x y
  rw [hlams y x, hmus y x]
  ring

@[simp] lemma liftPt_apply_zero (x : Plane) : liftPt x 0 = x 0 := rfl
@[simp] lemma liftPt_apply_one (x : Plane) : liftPt x 1 = x 1 := rfl
@[simp] lemma liftPt_apply_two (x : Plane) : liftPt x 2 = 1 := rfl

lemma liftPt_ne_zero (x : Plane) : liftPt x ≠ 0 := by
  intro h
  have := congrArg (fun w : Space3 => w 2) h
  simp at this

lemma liftVec_ne_zero (i : Plane ⊕ Plane) : liftVec i ≠ 0 := by
  cases i with
  | inl x => exact liftPt_ne_zero x
  | inr x => simpa [liftVec] using liftPt_ne_zero x

lemma liftPt_eq_iff (x y : Plane) : liftPt x = liftPt y ↔ x = y := by
  constructor
  · intro h
    have h0 := congrArg (fun w : Space3 => w 0) h
    have h1 := congrArg (fun w : Space3 => w 1) h
    simp only [liftPt_apply_zero, liftPt_apply_one] at h0 h1
    ext k; fin_cases k <;> simp [h0, h1]
  · rintro rfl; rfl

lemma liftVec_ray (i j : Plane ⊕ Plane) (c : ℝ) (hc : 0 < c) (h : liftVec i = c • liftVec j) :
    i = j := by
  have h2 := congrArg (fun w : Space3 => w 2) h
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      simp [liftVec] at h2
      subst h2
      simp only [liftVec, one_smul, liftPt_eq_iff] at h
      rw [h]
    | inr y =>
      simp [liftVec] at h2
      linarith
  | inr x =>
    cases j with
    | inl y =>
      simp [liftVec] at h2
      linarith
    | inr y =>
      simp [liftVec] at h2
      subst h2
      simp only [liftVec, one_smul, neg_inj, liftPt_eq_iff] at h
      rw [h]

lemma liftedMatrix_symm (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x) (i j : Plane ⊕ Plane) :
    liftedMatrix X lam mu i j = liftedMatrix X lam mu j i := by
  cases i <;> cases j <;> simp only [liftedMatrix] <;>
    first
    | (rw [hmus])
    | (split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all)

lemma liftedMatrix_offdiag_nonpos (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y) (i j : Plane ⊕ Plane) (hij : i ≠ j) :
    liftedMatrix X lam mu i j ≤ 0 := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      simp [liftedMatrix, hxy, hlam0 x y]
    | inr y => simp [liftedMatrix, hmu0 x y]
  | inr x =>
    cases j with
    | inl y => simp [liftedMatrix, hmu0 x y]
    | inr y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      simp [liftedMatrix, hxy, hlam0 x y]

lemma liftedMatrix_support (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (i j : Plane ⊕ Plane) (hij : i ≠ j) (hW : liftedMatrix X lam mu i j ≠ 0) :
    (∃ x y, dist x y = 1 ∧
      ((i = Sum.inl x ∧ j = Sum.inl y) ∨ (i = Sum.inr x ∧ j = Sum.inr y))) ∨
    (∃ x y, dist x y = diam X ∧
      ((i = Sum.inl x ∧ j = Sum.inr y) ∨ (i = Sum.inr x ∧ j = Sum.inl y))) := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      refine Or.inl ⟨x, y, ?_, Or.inl ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hxy, hlam1 x y h])
    | inr y =>
      refine Or.inr ⟨x, y, ?_, Or.inl ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hmuD x y h])
  | inr x =>
    cases j with
    | inl y =>
      refine Or.inr ⟨x, y, ?_, Or.inr ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hmuD x y h])
    | inr y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      refine Or.inl ⟨x, y, ?_, Or.inr ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hxy, hlam1 x y h])

theorem liftedMatrix_ker (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (i : Plane ⊕ Plane) (hi : i ∈ X.disjSum X) :
    ∑ j ∈ X.disjSum X, liftedMatrix X lam mu i j • liftVec j = 0 := by
  have key : ∀ x ∈ X, ∀ F : Plane → ℝ,
      ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * F y +
        ∑ y ∈ X, -mu x y * -F y =
      ∑ y ∈ X, lam x y * (F x - F y) - ∑ y ∈ X, mu x y * (F x - F y) := by
    intro x hx F
    have h1 : ∑ y ∈ X, (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) * F y =
        (∑ z ∈ X, (lam x z - mu x z)) * F x := by
      have := sum_ite_mul_eq X hx (∑ z ∈ X, (lam x z - mu x z)) 1 F
      simpa using this
    have e : ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * F y =
        ∑ y ∈ X, (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) * F y -
          ∑ y ∈ X, lam x y * F y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, h1]
    simp only [neg_mul_neg, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  have hcoord : ∀ x ∈ X, ∀ k : Fin 2,
      ∑ y ∈ X, lam x y * (x k - y k) = ∑ y ∈ X, mu x y * (x k - y k) := by
    intro x hx k
    have := congrArg (fun w : Plane => w k) (heq x hx)
    simpa using this
  have hF : ∀ x ∈ X, ∀ k : Fin 3,
      ∑ y ∈ X, lam x y * (liftPt x k - liftPt y k) =
        ∑ y ∈ X, mu x y * (liftPt x k - liftPt y k) := by
    intro x hx k
    fin_cases k
    · simpa using hcoord x hx 0
    · simpa using hcoord x hx 1
    · simp
  rcases i with x | x
  · have hx : x ∈ X := by simpa using hi
    ext k
    rw [Finset.sum_disjSum]
    have := key x hx (fun y => liftPt y k)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, liftedMatrix, liftVec]
    linarith [hF x hx k]
  · have hx : x ∈ X := by simpa using hi
    ext k
    rw [Finset.sum_disjSum]
    have := key x hx (fun y => liftPt y k)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, liftedMatrix, liftVec]
    have h2 : ∑ y ∈ X, -mu x y * liftPt y k +
        ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) *
          -liftPt y k =
        -(∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) *
            liftPt y k + ∑ y ∈ X, -mu x y * -liftPt y k) := by
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
      ring
    linarith [hF x hx k]

lemma dist_sq_coords (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma diam_pair_inner_le {X : Finset Plane} {x y z : Plane} (hy : y ∈ X) (hz : z ∈ X)
    (hxy : dist x y = diam X) :
    (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) ≤ diam X ^ 2 ∧
      ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) = diam X ^ 2 → z = x) := by
  have ha : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = diam X ^ 2 := by
    rw [← dist_sq_coords, hxy]
  have hb : (z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 ≤ diam X ^ 2 := by
    rw [← dist_sq_coords]
    have h1 := dist_le_diam hz hy
    have h0 := dist_nonneg (x := z) (y := y)
    nlinarith
  refine ⟨by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)], fun heq => ?_⟩
  have h0 : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  have e0 : z 0 = x 0 := by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  have e1 : z 1 = x 1 := by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  ext k; fin_cases k
  · exact e0
  · exact e1

lemma inner_liftPt (a : Space3) (z : Plane) :
    inner ℝ a (liftPt z) = a 0 * z 0 + a 1 * z 1 + a 2 := by
  rw [inner_eq_coords]; simp

lemma inner_liftVec_inl (a : Space3) (z : Plane) :
    inner ℝ a (liftVec (Sum.inl z)) = a 0 * z 0 + a 1 * z 1 + a 2 := inner_liftPt a z

lemma inner_liftVec_inr (a : Space3) (z : Plane) :
    inner ℝ a (liftVec (Sum.inr z)) = -(a 0 * z 0 + a 1 * z 1 + a 2) := by
  simp only [liftVec, inner_neg_right, inner_liftPt]

lemma liftVec_posSpan {X : Finset Plane} (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    RegularFan.PosSpan (X.disjSum X) liftVec := by
  intro d hd
  by_contra h
  push Not at h
  have hz : ∀ x ∈ X, d 0 * x 0 + d 1 * x 1 + d 2 = 0 := by
    intro x hx
    have h1 := h (Sum.inl x) (by simpa using hx)
    have h2 := h (Sum.inr x) (by simpa using hx)
    rw [inner_liftVec_inl] at h1
    rw [inner_liftVec_inr] at h2
    linarith
  apply hcol
  rcases X.eq_empty_or_nonempty with hX | ⟨p0, hp0⟩
  · rw [hX, Finset.coe_empty]; exact collinear_empty ℝ _
  by_cases h01 : d 0 = 0 ∧ d 1 = 0
  · exfalso
    have h2 : d 2 = 0 := by have := hz p0 hp0; rw [h01.1, h01.2] at this; linarith
    apply hd
    ext i; fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h2
  have hn : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    rcases not_and_or.1 h01 with h0 | h0
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (d 1)]
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (d 0)]
  rw [collinear_iff_of_mem (Finset.mem_coe.2 hp0)]
  refine ⟨!₂[-d 1, d 0], fun p hp => ?_⟩
  have hp' := hz p (Finset.mem_coe.1 hp)
  have hp0' := hz p0 hp0
  refine ⟨(d 0 * (p 1 - p0 1) - d 1 * (p 0 - p0 0)) / (d 0 ^ 2 + d 1 ^ 2), ?_⟩
  ext i; fin_cases i
  · simp only [vadd_eq_add]
    simp
    field_simp
    linear_combination (d 0) * (hp' - hp0')
  · simp only [vadd_eq_add]
    simp
    field_simp
    linear_combination (d 1) * (hp' - hp0')

def liftHt (ε : ℝ) : Plane ⊕ Plane → ℝ :=
  Sum.elim (fun x => 1 + ε * (x 0 ^ 2 + x 1 ^ 2)) (fun x => 1 + ε * (x 0 ^ 2 + x 1 ^ 2))

lemma strictWit_swap {X : Finset Plane} {ε : ℝ} {B : Finset (Plane ⊕ Plane)} {a : Space3}
    (h : RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) B a) :
    RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) (B.image Sum.swap) (-a) := by
  intro m hm
  have hm' : m.swap ∈ X.disjSum X := by cases m <;> simpa using hm
  obtain ⟨h1, h2⟩ := h m.swap hm'
  have hinner : inner ℝ (-a) (liftVec m) = inner ℝ a (liftVec m.swap) := by
    cases m <;> simp [liftVec, inner_neg_left, inner_neg_right]
  have hht : liftHt ε m = liftHt ε m.swap := by cases m <;> rfl
  have hmem : m ∈ B.image Sum.swap ↔ m.swap ∈ B := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro hb; exact ⟨_, hb, Sum.swap_swap _⟩
  rw [hinner, hht, hmem]
  exact ⟨h1, h2⟩

lemma circle_wit {X : Finset Plane} {ε : ℝ} (hε : 0 < ε) (c : Plane) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hc : ε * (c 0 ^ 2 + c 1 ^ 2) < 1) (B : Finset (Plane ⊕ Plane))
    (hB : ∀ z ∈ X, (Sum.inl z ∈ B → (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 = ρ) ∧
      (Sum.inl z ∉ B → ρ < (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2))
    (hBr : ∀ z, Sum.inr z ∉ B) :
    RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) B
      !₂[2 * ε * c 0, 2 * ε * c 1, 1 - ε * (c 0 ^ 2 + c 1 ^ 2) + ε * ρ] := by
  rintro (z | z) hz
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inl]
    simp only [liftHt, Sum.elim_inl]
    obtain ⟨h1, h2⟩ := hB z hz'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h1 h
      simp
      linear_combination (-ε) * this
    · have := h2 h
      simp
      nlinarith
  · refine ⟨fun h => absurd h (hBr z), fun _ => ?_⟩
    rw [inner_liftVec_inr]
    simp only [liftHt, Sum.elim_inr]
    simp
    nlinarith [mul_nonneg hε.le (sq_nonneg (z 0 + c 0)), mul_nonneg hε.le (sq_nonneg (z 1 + c 1)),
      mul_nonneg hε.le hρ]

lemma coords_eq_of_sq_eq_zero {x y : Plane} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 0) :
    x = y := by
  have h0 : x 0 = y 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have h1 : x 1 = y 1 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma liftPt_dual {x y : Plane} (hxy : x ≠ y) :
    ∃ d : Space3, inner ℝ d (liftPt x) = 1 ∧ inner ℝ d (liftPt y) = 0 := by
  set n := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
  have hn : n ≠ 0 := fun h => hxy (coords_eq_of_sq_eq_zero h)
  refine ⟨!₂[(x 0 - y 0) / n, (x 1 - y 1) / n, -((x 0 - y 0) * y 0 + (x 1 - y 1) * y 1) / n],
    ?_, ?_⟩
  · rw [inner_liftPt]; simp; field_simp; ring
  · rw [inner_liftPt]; simp; field_simp; ring

lemma liftVec_dual_single (i : Plane ⊕ Plane) : ∃ d : Space3, inner ℝ d (liftVec i) = 1 := by
  rcases i with z | z
  · exact ⟨!₂[0, 0, 1], by rw [inner_liftVec_inl]; simp⟩
  · exact ⟨!₂[0, 0, -1], by rw [inner_liftVec_inr]; simp⟩

lemma liftVec_dual (i j : Plane ⊕ Plane) (h : Sum.elim id id i ≠ Sum.elim id id j) :
    ∃ d : Space3, inner ℝ d (liftVec i) = 1 ∧ inner ℝ d (liftVec j) = 0 := by
  rcases i with x | x <;> rcases j with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h
  · exact liftPt_dual h
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨d, h1, by simp [liftVec, inner_neg_right, h2]⟩
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨-d, by simp [liftVec, inner_neg_right, h1], by simp [liftVec, h2]⟩
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨-d, by simp [liftVec, inner_neg_right, h1], by simp [liftVec, inner_neg_right, h2]⟩

lemma lifted_hasDual_pair {i j : Plane ⊕ Plane} (h : Sum.elim id id i ≠ Sum.elim id id j) :
    RegularFan.HasDual liftVec {i, j} := by
  convert RegularFan.hasDual_pair (liftVec_dual i j h) (liftVec_dual j i (Ne.symm h))

lemma diam_wit_eventually {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : dist x y = diam X) (hD : 0 < diam X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε)
      {Sum.inl x, Sum.inr y} a := by
  set D := diam X
  have hD2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = D ^ 2 := by rw [← dist_sq_coords, hxy]
  have hDne : D ^ 2 ≠ 0 := by positivity
  set sx := x 0 ^ 2 + x 1 ^ 2
  set sy := y 0 ^ 2 + y 1 ^ 2
  set q : Plane → ℝ := fun z =>
    (x 0 - y 0) * (z 0 - (x 0 + y 0) / 2) + (x 1 - y 1) * (z 1 - (x 1 + y 1) / 2)
  set A : Plane → ℝ := fun z => 2 / D ^ 2 * q z
  set Bc : Plane → ℝ := fun z => (sx + sy) / D ^ 2 * q z + (sx - sy) / 2
  set a : ℝ → Space3 := fun ε =>
    !₂[(2 / D ^ 2 + ε * (sx + sy) / D ^ 2) * (x 0 - y 0),
      (2 / D ^ 2 + ε * (sx + sy) / D ^ 2) * (x 1 - y 1),
      ε * (sx - sy) / 2 - (2 / D ^ 2 + ε * (sx + sy) / D ^ 2) *
        ((x 0 - y 0) * (x 0 + y 0) / 2 + (x 1 - y 1) * (x 1 + y 1) / 2)]
  have hval : ∀ ε z, inner ℝ (a ε) (liftPt z) = A z + ε * Bc z := by
    intro ε z
    rw [inner_liftPt]
    simp [a, A, Bc, q]
    field_simp
    ring
  have hqx : q x = D ^ 2 / 2 := by simp only [q]; linear_combination hD2 / 2
  have hqy : q y = -(D ^ 2 / 2) := by simp only [q]; linear_combination -hD2 / 2
  have hlim : ∀ {p r s w : ℝ}, p < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε * s < r + ε * w := by
    intro p r s w hpr
    have h1 : Tendsto (fun ε : ℝ => p + ε * s) (𝓝[>] 0) (𝓝 p) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => p + ε * s) := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => r + ε * w) (𝓝[>] 0) (𝓝 r) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => r + ε * w) := by fun_prop
      simpa using this.tendsto 0
    exact h1.eventually_lt h2 hpr
  have key : ∀ z ∈ X, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (z ≠ x → A z + ε * Bc z < 1 + ε * (z 0 ^ 2 + z 1 ^ 2)) ∧
      (z ≠ y → -1 + ε * (-(z 0 ^ 2 + z 1 ^ 2)) < A z + ε * Bc z) := by
    intro z hz
    refine Filter.Eventually.and ?_ ?_
    · by_cases hzx : z = x
      · exact Filter.Eventually.of_forall fun _ h => absurd hzx h
      · obtain ⟨hle, heq⟩ := diam_pair_inner_le hy hz hxy
        have hlt : (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) < D ^ 2 :=
          lt_of_le_of_ne hle fun h => hzx (heq h)
        have : A z < 1 := by
          simp only [A, q]
          rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
          nlinarith
        filter_upwards [hlim (s := Bc z) (w := z 0 ^ 2 + z 1 ^ 2) this] with ε hε _
        exact hε
    · by_cases hzy : z = y
      · exact Filter.Eventually.of_forall fun _ h => absurd hzy h
      · obtain ⟨hle, heq⟩ := diam_pair_inner_le hx hz (by rw [dist_comm]; exact hxy)
        have hlt : (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1) < D ^ 2 :=
          lt_of_le_of_ne hle fun h => hzy (heq h)
        have : -1 < A z := by
          simp only [A, q]
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          nlinarith
        filter_upwards [hlim (s := -(z 0 ^ 2 + z 1 ^ 2)) (w := Bc z) this] with ε hε _
        exact hε
  rw [← Filter.eventually_all_finset] at key
  filter_upwards [key] with ε hε
  refine ⟨a ε, ?_⟩
  rintro (z | z) hz
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inl, ← inner_liftPt, hval]
    simp only [liftHt, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false]
    refine ⟨fun h => ?_, fun h => (hε z hz').1 h⟩
    subst h
    simp only [A, Bc, hqx]
    field_simp
    ring
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inr, ← inner_liftPt, hval]
    simp only [liftHt, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      reduceCtorEq, false_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      simp only [A, Bc, hqy]
      field_simp
      ring
    · have := (hε z hz').2 h
      linarith

lemma diam_pos_of_not_collinear {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) : 0 < diam X := by
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ X, ∃ q ∈ X, p ≠ q := by
    by_contra h
    push Not at h
    apply hcol
    rcases X.eq_empty_or_nonempty with hX | ⟨p, hp⟩
    · rw [hX, Finset.coe_empty]; exact collinear_empty ℝ _
    · refine (collinear_singleton (k := ℝ) p).subset fun q hq => ?_
      exact (h q hq p hp).symm ▸ rfl
  have h1 := hsep p hp q hq hpq
  have h2 := dist_le_diam hp hq
  linarith

lemma lifted_base_witnesses {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    ∃ ε > 0,
      (∀ x ∈ X, ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x} a) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
        ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inl y} a) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
        ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inr y} a) := by
  set Mx := ∑ x ∈ X, (x 0 ^ 2 + x 1 ^ 2)
  have hMx : ∀ x ∈ X, x 0 ^ 2 + x 1 ^ 2 ≤ Mx := fun x hx =>
    Finset.single_le_sum (f := fun x : Plane => x 0 ^ 2 + x 1 ^ 2)
      (fun _ _ => by positivity) hx
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε * (1 + Mx) < 1 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    have h : Tendsto (fun ε : ℝ => ε * (1 + Mx)) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => ε * (1 + Mx)) := by fun_prop
      simpa using this.tendsto 0
    exact h.eventually_lt_const one_pos
  have hD := diam_pos_of_not_collinear hsep hcol
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
      ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inr y} a := by
    rw [Filter.eventually_all_finset]
    intro x hx
    rw [Filter.eventually_all_finset]
    intro y hy
    by_cases h : dist x y = diam X
    · filter_upwards [diam_wit_eventually hx hy h hD] with ε hε _
      exact hε
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, ⟨hε, hεM⟩, hdiam⟩ := (hev1.and hev2).exists
  have hMx0 : 0 ≤ Mx := Finset.sum_nonneg fun _ _ => by positivity
  have hsmall : ∀ c : Plane, c 0 ^ 2 + c 1 ^ 2 ≤ Mx → ε * (c 0 ^ 2 + c 1 ^ 2) < 1 := by
    intro c hc
    nlinarith
  refine ⟨ε, hε, fun x hx => ?_, fun x hx y hy hxy => ?_, hdiam⟩
  · refine ⟨_, circle_wit hε x 0 le_rfl (hsmall x (hMx x hx)) {Sum.inl x} (fun z hz => ?_)
      (by simp)⟩
    simp only [Finset.mem_singleton, Sum.inl.injEq]
    refine ⟨fun h => by subst h; ring, fun h => ?_⟩
    by_contra hle
    push Not at hle
    exact h (coords_eq_of_sq_eq_zero (le_antisymm hle (by positivity)))
  · have hxy' : x ≠ y := by
      intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
    have hd2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by rw [← dist_sq_coords, hxy]; norm_num
    set c : Plane := !₂[(x 0 + y 0) / 2, (x 1 + y 1) / 2]
    have hc0 : c 0 = (x 0 + y 0) / 2 := by simp [c]
    have hc1 : c 1 = (x 1 + y 1) / 2 := by simp [c]
    have hcM : c 0 ^ 2 + c 1 ^ 2 ≤ Mx := by
      rw [hc0, hc1]
      nlinarith [hMx x hx, hMx y hy, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    refine ⟨_, circle_wit hε c (1 / 4) (by norm_num) (hsmall c hcM) {Sum.inl x, Sum.inl y}
      (fun z hz => ?_) (by simp)⟩
    rw [hc0, hc1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with rfl | rfl
      · linear_combination hd2 / 4
      · linear_combination hd2 / 4
    · push Not at h
      have h1 := hsep z hz x hx h.1
      have h2 := hsep z hz y hy h.2
      have e1 := dist_sq_coords z x
      have e2 := dist_sq_coords z y
      have : 1 ≤ dist z x ^ 2 := by nlinarith
      have : 1 ≤ dist z y ^ 2 := by nlinarith
      nlinarith

theorem lifted_fan_exists {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    ∃ T : Finset (Finset (Plane ⊕ Plane)), IsSimplicialFan (X.disjSum X) liftVec T ∧
      (∀ i ∈ X.disjSum X, ∃ τ ∈ T, i ∈ τ) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
        FanEdge T (Sum.inl x) (Sum.inl y) ∧ FanEdge T (Sum.inr x) (Sum.inr y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
        FanEdge T (Sum.inl x) (Sum.inr y) ∧ FanEdge T (Sum.inr x) (Sum.inl y)) := by
  set S := X.disjSum X with hS
  obtain ⟨ε, hε, hray, hunit, hdiam⟩ := lifted_base_witnesses hsep hcol

  obtain ⟨k, hk, hkinj⟩ : ∃ k : Plane ⊕ Plane → ℕ, (∀ m, 1 ≤ k m) ∧ Set.InjOn k (S : Set _) := by
    refine ⟨fun m => if h : m ∈ S then (S.equivFin ⟨m, h⟩ : ℕ) + 1 else 1,
      fun m => by dsimp only; split_ifs <;> omega, ?_⟩
    intro m hm m' hm' h
    simp only [Finset.mem_coe] at hm hm'
    simp only [hm, hm', dif_pos, add_left_inj] at h
    have := S.equivFin.injective (Fin.ext h)
    simpa using this

  set Good : ℝ → Finset (Plane ⊕ Plane) → Prop := fun t B =>
    ∃ a, RegularFan.Feas S liftVec (fun m => liftHt ε m + t ^ k m) a ∧
      ∀ m ∈ B, m ∈ S → inner ℝ a (liftVec m) = liftHt ε m + t ^ k m with hGood
  have hperturb : ∀ {B : Finset (Plane ⊕ Plane)} {a0 : Space3},
      RegularFan.StrictWit S liftVec (liftHt ε) B a0 → RegularFan.HasDual liftVec B →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Good t B := fun hw hd => RegularFan.eventually_wit_perturb hk hw hd
  have hne : ∀ {x y : Plane}, x ≠ y → ∀ (i j : Plane ⊕ Plane),
      (i = Sum.inl x ∨ i = Sum.inr x) → (j = Sum.inl y ∨ j = Sum.inr y) →
      Sum.elim id id i ≠ Sum.elim id id j := by
    intro x y hxy i j hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simpa using hxy
  have hev_ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, Good t {Sum.inl x} ∧ Good t {Sum.inr x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    obtain ⟨a, ha⟩ := hray x hx
    refine (hperturb ha (RegularFan.hasDual_single (liftVec_dual_single _))).and ?_
    have hsw := strictWit_swap ha
    simp only [Finset.image_singleton, Sum.swap_inl] at hsw
    exact hperturb hsw (RegularFan.hasDual_single (liftVec_dual_single _))
  have hev_unit : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
      Good t {Sum.inl x, Sum.inl y} ∧ Good t {Sum.inr x, Sum.inr y} := by
    rw [Filter.eventually_all_finset]; intro x hx
    rw [Filter.eventually_all_finset]; intro y hy
    by_cases hxy : dist x y = 1
    · have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
      obtain ⟨a, ha⟩ := hunit x hx y hy hxy
      have h1 := hperturb ha (lifted_hasDual_pair (hne hxy' _ _ (Or.inl rfl) (Or.inl rfl)))
      have hsw := strictWit_swap ha
      simp only [Finset.image_insert, Finset.image_singleton, Sum.swap_inl] at hsw
      have h2 := hperturb hsw (lifted_hasDual_pair (hne hxy' _ _ (Or.inr rfl) (Or.inr rfl)))
      filter_upwards [h1, h2] with t ht1 ht2 _
      exact ⟨ht1, ht2⟩
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
  have hD := diam_pos_of_not_collinear hsep hcol
  have hev_diam : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
      Good t {Sum.inl x, Sum.inr y} := by
    rw [Filter.eventually_all_finset]; intro x hx
    rw [Filter.eventually_all_finset]; intro y hy
    by_cases hxy : dist x y = diam X
    · have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; linarith
      obtain ⟨a, ha⟩ := hdiam x hx y hy hxy
      filter_upwards [hperturb ha (lifted_hasDual_pair (hne hxy' _ _ (Or.inl rfl) (Or.inr rfl)))]
        with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
  obtain ⟨t, ht, hgen, hr, hu, hd⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and ((RegularFan.eventually_generic (S := S) (v := liftVec) (u := liftHt ε)
      hk hkinj).and (hev_ray.and (hev_unit.and hev_diam)))).exists
  have ht0 : (0 : ℝ) < t := ht
  set u : Plane ⊕ Plane → ℝ := fun m => liftHt ε m + t ^ k m
  have hspan := liftVec_posSpan hcol
  have hu0 : ∀ m ∈ S, 0 ≤ u m := by
    intro m _
    have : 0 ≤ liftHt ε m := by
      rcases m with z | z <;> simp only [liftHt, Sum.elim_inl, Sum.elim_inr] <;> positivity
    have : 0 ≤ t ^ k m := by positivity
    simp only [u]; linarith
  have hcone : ∀ {B : Finset (Plane ⊕ Plane)}, B ⊆ S → Good t B →
      ∃ τ ∈ RegularFan.cones S liftVec u, B ⊆ τ :=
    fun hBS hB => RegularFan.exists_cone_of_active hgen hspan hBS hB
  have hedge : ∀ {i j : Plane ⊕ Plane}, i ∈ S → j ∈ S → i ≠ j → Good t {i, j} →
      FanEdge (RegularFan.cones S liftVec u) i j := by
    intro i j hi hj hij hB
    obtain ⟨τ, hτ, hBτ⟩ := hcone (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) hB
    exact ⟨hij, τ, hτ, hBτ (by simp), hBτ (by simp)⟩
  refine ⟨RegularFan.cones S liftVec u, RegularFan.isSimplicialFan hgen hspan hu0, ?_, ?_, ?_⟩
  · intro i hi
    have hB : Good t {i} := by
      rcases i with x | x
      · exact (hr x (by simpa [hS] using hi)).1
      · exact (hr x (by simpa [hS] using hi)).2
    obtain ⟨τ, hτ, hiτ⟩ := hcone (Finset.singleton_subset_iff.2 hi) hB
    exact ⟨τ, hτ, hiτ (Finset.mem_singleton_self i)⟩
  · intro x hx y hy hxy
    have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
    obtain ⟨h1, h2⟩ := hu x hx y hy hxy
    exact ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h1,
      hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h2⟩
  · intro x hx y hy hxy
    refine ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (hd x hx y hy hxy),
      ?_⟩
    have h2 := hd y hy x hx (by rw [dist_comm]; exact hxy)
    have : ({Sum.inr x, Sum.inl y} : Finset (Plane ⊕ Plane)) = {Sum.inl y, Sum.inr x} :=
      Finset.pair_comm _ _
    exact hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (this ▸ h2)

theorem lifted_form_no_negative_plane_of_fan {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (s₁ t₁ s₂ t₂ : Plane → ℝ) :
    ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      liftedForm X lam mu (fun x => a * s₁ x + b * s₂ x) (fun x => a * t₁ x + b * t₂ x) < 0 := by
  obtain ⟨T, hfan, hused, hunit, hdiam⟩ := lifted_fan_exists hsep hcol
  have hnp : NoNegativePlane (X.disjSum X) (liftedMatrix X lam mu) := by
    refine fan_theorem hfan hused (fun i _ => liftVec_ne_zero i)
      (fun i _ j _ c hc h => liftVec_ray i j c hc h) (liftedMatrix_symm X lam mu hlams hmus)
      (fun i _ j _ hij => liftedMatrix_offdiag_nonpos X lam mu hlam0 hmu0 i j hij) ?_
      (fun i hi => liftedMatrix_ker X lam mu heq i hi)
    intro i hi j hj hij hW
    rcases liftedMatrix_support X lam mu hlam1 hmuD i j hij hW with
      ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).1
    · exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).2
    · exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).1
    · exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).2
  intro hneg
  apply hnp (Sum.elim s₁ t₁) (Sum.elim s₂ t₂)
  intro a b hab
  have := hneg a b hab
  rw [liftedForm_eq_quadForm X lam mu hlams hmus] at this
  convert this using 2
  ext i
  cases i <;> rfl

end

end LiftedFan
section StressSign

open scoped BigOperators Real

noncomputable section

open Classical

theorem lifted_form_no_negative_plane {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (s₁ t₁ s₂ t₂ : Plane → ℝ) :
    ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      liftedForm X lam mu (fun x => a * s₁ x + b * s₂ x) (fun x => a * t₁ x + b * t₂ x) < 0 :=
  lifted_form_no_negative_plane_of_fan hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
    s₁ t₁ s₂ t₂

lemma liftedForm_one_anti (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hmus : ∀ x y, mu x y = mu y x) (s : Plane → ℝ) (a b : ℝ) :
    liftedForm X lam mu (fun x => a * 1 + b * s x) (fun x => a * 1 + b * (-s x)) =
      b ^ 2 * (∑ x ∈ X, ∑ y ∈ X, lam x y * (s x - s y) ^ 2 -
        ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) ^ 2) -
      4 * a ^ 2 * ∑ x ∈ X, ∑ y ∈ X, mu x y := by
  have hanti : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) = 0 := by
    have h : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) =
        -∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) := by
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hmus]; ring
    linarith
  have e1 : ∀ x y, (a * 1 + b * s x - (a * 1 + b * s y)) ^ 2 +
      (a * 1 + b * -s x - (a * 1 + b * -s y)) ^ 2 = 2 * (b ^ 2 * (s x - s y) ^ 2) := by
    intro x y; ring
  have e2 : ∀ x y, (a * 1 + b * s x + (a * 1 + b * -s y)) ^ 2 =
      4 * a ^ 2 + 4 * a * b * (s x - s y) + b ^ 2 * (s x - s y) ^ 2 := by
    intro x y; ring
  have key : liftedForm X lam mu (fun x => a * 1 + b * s x) (fun x => a * 1 + b * (-s x)) =
      ∑ x ∈ X, ∑ y ∈ X, (b ^ 2 * (lam x y * (s x - s y) ^ 2 - mu x y * (s x - s y) ^ 2) -
        4 * a ^ 2 * mu x y - 4 * a * b * (mu x y * (s x - s y))) := by
    unfold liftedForm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [e1, e2]; ring
  rw [key]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hanti, mul_zero, sub_zero]

theorem stress_sign {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (z : Plane → Plane) :
    ∑ x ∈ X, ∑ y ∈ X, mu x y * ‖z x - z y‖ ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, lam x y * ‖z x - z y‖ ^ 2 := by

  have hnorm : ∀ x y : Plane, ‖z x - z y‖ ^ 2 = (z x 0 - z y 0) ^ 2 + (z x 1 - z y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [sq_abs]
  have hcoord : ∀ k : Fin 2,
      ∑ x ∈ X, ∑ y ∈ X, mu x y * (z x k - z y k) ^ 2 ≤
        ∑ x ∈ X, ∑ y ∈ X, lam x y * (z x k - z y k) ^ 2 := by
    intro k
    set s : Plane → ℝ := fun x => z x k
    by_contra hlt
    push Not at hlt
    set M := ∑ x ∈ X, ∑ y ∈ X, mu x y
    have hM : 0 < M := by
      rcases (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hmu0 x y :
          0 ≤ M).eq_or_lt with h0 | h0
      · exfalso
        have hz : ∀ x ∈ X, ∀ y ∈ X, mu x y = 0 := by
          intro x hx y hy
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            Finset.sum_nonneg fun y _ => hmu0 x y).1 h0.symm x hx
          exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hmu0 x y).1 h1 y hy
        have : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by rw [hz x hx y hy]; ring
        have hl : 0 ≤ ∑ x ∈ X, ∑ y ∈ X, lam x y * (s x - s y) ^ 2 :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
            mul_nonneg (hlam0 x y) (sq_nonneg _)
        simp only [s] at this hl
        linarith
      · exact h0
    apply lifted_form_no_negative_plane hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
      (fun _ => 1) (fun _ => 1) s (fun x => -s x)
    intro a b hab
    rw [liftedForm_one_anti X lam mu hmus s a b]
    rcases hab with ha | hb
    · by_cases hb : b = 0
      · subst hb
        have : 0 < a ^ 2 := by positivity
        nlinarith
      · have : 0 < b ^ 2 := by positivity
        have : 0 ≤ a ^ 2 := sq_nonneg a
        nlinarith
    · have : 0 < b ^ 2 := by positivity
      have : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
  have h0 := hcoord 0
  have h1 := hcoord 1
  simp only [hnorm, mul_add, Finset.sum_add_distrib]
  linarith

end

end StressSign

noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace
variable {ι : Type*} {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
  {W : ι → ι → ℝ} {g : Finset ι → Space3}

-- Use the two sides of a loaded wall to witness distinct gradients.
private lemma different (F : IsSimplicialFan S u T) (G : FanGradient T u W g)
    {i j : ι} (E : FanEdge T i j) (N : W i j ≠ 0) :
    ∃ a ∈ T, ∃ b ∈ T, g a ≠ g b := by
  obtain ⟨ij,t,ht,hi,hj⟩ := E
  obtain ⟨a,ai,aj,rfl⟩ := F.exists_third ht hi hj ij
  have hv := F.vol3_ne_zero ij ai.symm aj.symm ht
  have hn := cross3_ne_zero_of_vol3 hv
  obtain ⟨n,nn,ni,nj,na⟩ : ∃ n : Space3, n ≠ 0 ∧ inner ℝ (u i) n = 0 ∧
      inner ℝ (u j) n = 0 ∧ 0 < inner ℝ (u a) n := by
    rcases hv.lt_or_gt with h|h
    · refine ⟨-cross3 (u i) (u j),neg_ne_zero.mpr hn,?_,?_,?_⟩
      · rw [inner_neg_right,real_inner_comm,inner_cross3_left,neg_zero]
      · rw [inner_neg_right,real_inner_comm,inner_cross3_right,neg_zero]
      · rw [inner_neg_right,real_inner_comm,inner_cross3]; exact neg_pos.mpr h
    · exact ⟨cross3 (u i) (u j),hn,by rw [real_inner_comm,inner_cross3_left],
        by rw [real_inner_comm,inner_cross3_right],by rw [real_inner_comm,inner_cross3]; exact h⟩
  obtain ⟨s,hs,si,sj,b,hb,nb⟩ := F.exists_cone_other_side ht hi hj ij nn ni nj
  have bi : b ≠ i := by rintro rfl; linarith
  have bj : b ≠ j := by rintro rfl; linarith
  have ne : ({i,j,a} : Finset ι) ≠ s := by
    intro eq
    rw [← eq] at hb
    have ba : b = a := by simpa [bi,bj] using hb
    rw [ba] at nb
    linarith
  refine ⟨_,hs,_,ht,fun eq => ?_⟩
  have H := G.jump _ ht _ hs ne i hi j hj ij si sj b hb bi bj
  rw [eq,sub_self] at H
  have bad := (smul_eq_zero.mp H.symm).resolve_left (neg_ne_zero.mpr N)
  unfold orientedCross at bad
  split_ifs at bad
  · exact hn bad
  · rw [cross3_swap] at bad
    exact hn (neg_eq_zero.mp bad)

private lemma flatMax (F : IsSimplicialFan S u T) (G : FanGradient T u W g)
    (neg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (used : ∀ i ∈ S, ∃ t ∈ T, i ∈ t)
    {k : ι} (hk : k ∈ S) {a : Space3}
    (flat : ∀ t ∈ T, k ∈ t → g t = a)
    {t : Finset ι} (ht : t ∈ T) (eq : inner ℝ (g t - a) (u k) = 0) : g t = a := by
  by_contra h
  let v := g t - a
  obtain ⟨r,hr,ball⟩ := F.exists_ball_cones (u k)
  let c := r / (2 * (‖v‖ + 1))
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨b,hb,kb,d,hd,he⟩ := ball (u k + c • v) (dist_add_smul_lt _ _ hr)
  have kb' : k ∈ b := by
    by_contra hn
    exact F.ray_not_mem_finCone (used k hk) hb subset_rfl hn kb
  have le : inner ℝ v (u k + c • v) ≤ 0 := by
    rw [he,inner_sum]
    apply Finset.sum_nonpos
    intro i hi
    rw [real_inner_smul_right]
    apply mul_nonpos_of_nonneg_of_nonpos (hd i hi)
    have ii := F.subset _ hb hi
    have hh := G.inner_le F neg ht ii (used i ii)
    rw [G.fanFun_eq F hb (ray_mem_finCone hi),flat _ hb kb'] at hh
    unfold v
    rw [inner_sub_left]
    exact sub_nonpos.mpr hh
  change inner ℝ v (u k) = 0 at eq
  rw [inner_add_right,eq,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq] at le
  exact (mul_pos cp (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2)).not_ge le

private def sg (x y : Plane) : ℝ := if dist x y = 1 then 1 else -1
private def edge (X : Finset Plane) (x y : Plane) := dist x y = 1 ∨ dist x y = diam X
private def ramp (X : Finset Plane) (v : Plane → Plane) : Prop :=
  ∃ (h : Plane → ℝ) (f : Plane → Plane),
    (∀ p ∈ X, 0 ≤ h p) ∧ (∀ p ∈ X, v p ≠ 0 → 0 < h p) ∧
    (∀ p ∈ X, v p ≠ 0 → ∀ q ∈ X, edge X p q →
      inner ℝ (p-q) (f p) = h p - sg p q * h q) ∧
    ∀ p ∈ X, v p ≠ 0 → ∀ q ∈ X, h q = 0 → ∀ r ∈ X, h r = 0 →
      inner ℝ (p-q) (v p) = 0 → inner ℝ (p-r) (v p) = 0 → q = r

-- A nonzero normal determines a line. Any two orthogonal displacements
-- from p that have the same nonzero projection on b are equal.
private lemma dot2 (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two,mul_comm]

private lemma uniq (x y a b : Plane) (ha : a ≠ 0)
    (hx : inner ℝ x a = 0) (hy : inner ℝ y a = 0)
    (hn : inner ℝ x b ≠ 0) (he : inner ℝ x b = inner ℝ y b) : x = y := by
  have det : x 0*y 1 - x 1*y 0 = 0 := by
    rw [dot2] at hx hy
    by_contra h
    apply ha
    ext i
    fin_cases i
    · change a 0 = 0
      apply (mul_eq_zero.mp (show (x 0*y 1 - x 1*y 0)*a 0 = 0 by
        linear_combination y 1 * hx - x 1 * hy)).resolve_left h
    · change a 1 = 0
      exact (mul_eq_zero.mp (show (x 0*y 1 - x 1*y 0)*a 1 = 0 by
        linear_combination x 0 * hy - y 0 * hx)).resolve_left h
  simp only [dot2] at hn he
  ext i
  fin_cases i
  · apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (x 0*b 0 + x 1*b 1)*(x 0-y 0) = 0 from ?_)).resolve_left hn
    linear_combination x 0 * he + b 1 * det
  · apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (x 0*b 0 + x 1*b 1)*(x 1-y 1) = 0 from ?_)).resolve_left hn
    linear_combination x 1 * he - b 0 * det

variable {X : Finset Plane}


/- The width of the gradient set in direction (p,1) is h p. Off the
stress support each of the two antipodal stars has one gradient. Their
difference gives the linear functional needed on the incident edges. -/
private lemma makeRamp (sep : IsSeparated X) (nc : ¬ Collinear ℝ (X : Set Plane))
    (hd : 1 < diam X) (v : Plane → Plane) (l m : Plane → Plane → ℝ)
    (lp : ∀ x y, 0 ≤ l x y) (mp : ∀ x y, 0 ≤ m x y)
    (ls : ∀ x y, l x y = l y x) (ms : ∀ x y, m x y = m y x)
    (lu : ∀ x y, dist x y ≠ 1 → l x y = 0) (md : ∀ x y, dist x y ≠ diam X → m x y = 0)
    (bal : ∀ x ∈ X, ∑ y ∈ X, l x y • (x-y) = ∑ y ∈ X, m x y • (x-y))
    (fixed : ∀ x ∈ X, v x ≠ 0 → ∀ y ∈ X, l x y = 0 ∧ m x y = 0)
    (mass : ∃ x ∈ X, ∃ y ∈ X, m x y ≠ 0) : ramp X v := by
  obtain ⟨T,F,U,E,D⟩ := lifted_fan_exists sep nc
  let S := X.disjSum X
  let W := liftedMatrix X l m
  have N : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0 :=
    fun i _ j _ hij => liftedMatrix_offdiag_nonpos X l m lp mp i j hij
  have L : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j := by
    intro i hi j hj hij hW
    rcases liftedMatrix_support X l m lu md i j hij hW with
      ⟨x,y,hxy,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨x,y,hxy,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (E x (by simpa [S] using hi) y (by simpa [S] using hj) hxy).1
    · exact (E x (by simpa [S] using hi) y (by simpa [S] using hj) hxy).2
    · exact (D x (by simpa [S] using hi) y (by simpa [S] using hj) hxy).1
    · exact (D x (by simpa [S] using hi) y (by simpa [S] using hj) hxy).2
  obtain ⟨g,G,H⟩ := fan_gradient_exists F U (liftedMatrix_symm X l m ls ms) L
    (liftedMatrix_ker X l m bal)
  obtain ⟨x,hx,y,hy,hm⟩ := mass
  obtain ⟨t,ht,s,hs,ne⟩ := different F G (D x hx y hy (by_contra fun h => hm (md x y h))).1
    (show -m x y ≠ 0 from neg_ne_zero.mpr hm)
  let A := fanFun T liftVec g
  let h := fun p => A (liftPt p) + A (-liftPt p)
  have bounds (p : Plane) (hp : p ∈ X) (b) (hb : b ∈ T) :
      -A (-liftPt p) ≤ inner ℝ (g b) (liftPt p) ∧ inner ℝ (g b) (liftPt p) ≤ A (liftPt p) := by
    have hj : Sum.inr p ∈ S := by simp [S,hp]
    have hh : inner ℝ (g b) (-liftPt p) ≤ A (-liftPt p) := G.inner_le F N hb hj (U _ hj)
    rw [inner_neg_right] at hh
    have hi : Sum.inl p ∈ S := by simp [S,hp]
    exact ⟨by linarith only [hh],G.inner_le F N hb hi (U _ hi)⟩
  have pos (p : Plane) (hp : p ∈ X) : 0 ≤ h p := by
    obtain ⟨l₁,l₂⟩ := bounds p hp t ht
    unfold h
    linarith
  have coeff (p : Plane) (hp : p ∈ X) (vp : v p ≠ 0) :
      ∃ b : Plane, 0 < h p ∧
        (∀ q ∈ X, h q = 0 → inner ℝ (p-q) b = h p) ∧
        (∀ q ∈ X, edge X p q → inner ℝ (p-q) b = h p - sg p q * h q) := by
    have hi : Sum.inl p ∈ S := by simp [S,hp]
    have hj : Sum.inr p ∈ S := by simp [S,hp]
    obtain ⟨a,ha,pa⟩ := U _ hi
    obtain ⟨b,hb,pb⟩ := U _ hj
    have hz : ∑ q ∈ X, (l p q - m p q) = 0 :=
      Finset.sum_eq_zero fun q hq => by rw [(fixed p hp vp q hq).1,(fixed p hp vp q hq).2,sub_zero]
    have zero (k) (hk : k ∈ S) : W (.inl p) k = 0 ∧ W (.inr p) k = 0 := by
      cases k with
      | inl q | inr q =>
        obtain ⟨e,f⟩ := fixed p hp vp q (by simpa [S] using hk)
        simp [W,liftedMatrix,hz,e,f]
    have fa : ∀ r ∈ T, Sum.inl p ∈ r → g r = g a :=
      fun r hr pr => H r hr a ha _ pr pa (fun k hk => (zero k hk).1)
    have fb : ∀ r ∈ T, Sum.inr p ∈ r → g r = g b :=
      fun r hr pr => H r hr b hb _ pr pb (fun k hk => (zero k hk).2)
    have eqA (i) (e : FanEdge T (Sum.inl p) i) : inner ℝ (g a) (liftVec i) = A (liftVec i) := by
      obtain ⟨_,r,hr,pr,ir⟩ := e
      exact (congrArg (fun z => inner ℝ z (liftVec i)) (fa r hr pr).symm).trans
        (G.fanFun_eq F hr (ray_mem_finCone ir)).symm
    have eqB (i) (e : FanEdge T (Sum.inr p) i) : inner ℝ (g b) (liftVec i) = A (liftVec i) := by
      obtain ⟨_,r,hr,pr,ir⟩ := e
      rw [← fb r hr pr]
      exact (G.fanFun_eq F hr (ray_mem_finCone ir)).symm
    have pp : 0 < h p := by
      by_contra! hh
      unfold h at hh
      have same (r) (hr : r ∈ T) : g r = g a := by
        apply flatMax F G N U hi fa hr
        change inner ℝ (g r - g a) (liftPt p) = 0
        rw [inner_sub_left]
        linarith [(bounds p hp r hr).1,(bounds p hp r hr).2,(bounds p hp a ha).1,(bounds p hp a ha).2]
      exact ne ((same t ht).trans (same s hs).symm)
    let d := g a - g b
    let B : Plane := !₂[d 0,d 1]
    have db (q) : inner ℝ (p-q) B = inner ℝ d (liftPt p) - inner ℝ d (liftPt q) := by
      rw [dot2,inner_liftPt,inner_liftPt]
      simp [B]; ring
    have active (q : Plane) (e : inner ℝ (g a) (liftPt q) = A (liftPt q))
        (f : inner ℝ (g b) (-liftPt q) = A (-liftPt q)) : inner ℝ d (liftPt q) = h q := by
      rw [inner_neg_right] at f
      unfold d h
      rw [inner_sub_left,e,← f]; ring
    have base := active p (G.fanFun_eq F ha (ray_mem_finCone pa)).symm
      (G.fanFun_eq F hb (ray_mem_finCone pb)).symm
    refine ⟨B,pp,?_,?_⟩
    · intro q hq h0
      rw [db,base,show d = g a - g b from rfl,inner_sub_left]
      unfold h at h0
      linarith [(bounds q hq a ha).1,(bounds q hq a ha).2,(bounds q hq b hb).1,(bounds q hq b hb).2]
    · intro q hq he
      rw [db,base,sg]
      rcases he with e|e
      · obtain ⟨e₁,e₂⟩ := E p hp q hq e
        rw [if_pos e,one_mul,active q (eqA _ e₁) (eqB _ e₂)]
      · obtain ⟨e₁,e₂⟩ := D p hp q hq e
        have i : inner ℝ (g a) (-liftPt q) = A (-liftPt q) := eqA _ e₁
        have j : inner ℝ (g b) (liftPt q) = A (liftPt q) := eqB _ e₂
        rw [inner_neg_right] at i
        rw [if_neg ((hd.trans_eq e.symm).ne' : dist p q ≠ 1)]
        unfold d h
        rw [inner_sub_left,j,← i]; ring
  choose! f hf using coeff
  refine ⟨h,f,pos,fun p hp vp => (hf p hp vp).1,fun p hp vp => (hf p hp vp).2.2,?_⟩
  intro p hp vp q hq eq r hr er oq or'
  obtain ⟨pp,ez,_⟩ := hf p hp vp
  have ee := uniq (p-q) (p-r) (v p) (f p) vp oq or' (by rw [ez q hq eq]; exact pp.ne')
    ((ez q hq eq).trans (ez r hr er).symm)
  exact sub_right_inj.mp ee

private def good (X : Finset Plane) (v z : Plane → Plane) :=
  ∀ p ∈ X, ∀ q ∈ X, edge X p q →
    inner ℝ (p-q) (v p-v q) = 0 ∧
    inner ℝ (v p-v q) (z p-z q) = sg p q * ‖v p-v q‖ ^ 2

private def opens (X : Finset Plane) (v : Plane → Plane) :=
  ∃ w : Plane → Plane, ∀ p ∈ X, ∀ q ∈ X, edge X p q →
    (v p = v q ∧ w p = w q) ∨
    0 < sg p q * (2 * inner ℝ (p-q) (w p-w q) + ‖v p-v q‖ ^ 2)

private lemma rev {p q : Plane} (e : edge X p q) : edge X q p := by
  unfold edge
  rw [dist_comm]
  exact e

private lemma srev (p q : Plane) : sg q p = sg p q := by
  unfold sg; rw [dist_comm]

private lemma selectBase (h : Plane → ℝ) (v z : Plane → Plane)
    (unique : ∀ p ∈ X, v p ≠ 0 → ∀ q ∈ X, h q = 0 → ∀ r ∈ X, h r = 0 →
      inner ℝ (p-q) (v p) = 0 → inner ℝ (p-r) (v p) = 0 → q = r) :
    ∃ b : Plane → Plane,
      (∀ p ∈ X, v p ≠ 0 → ∀ q ∈ X, h q = 0 → inner ℝ (p-q) (v p) = 0 → b p = z q) ∧
      ∀ p q, (∀ r, inner ℝ (p-r) (v p) = 0 ↔ inner ℝ (q-r) (v q) = 0) → b p = b q := by
  let P (p r : Plane) := r ∈ X ∧ h r = 0 ∧ inner ℝ (p-r) (v p) = 0
  let f (R : Plane → Prop) := if e : ∃ r, R r then z e.choose else 0
  refine ⟨fun p => f (P p),?_,?_⟩
  · intro p hp vp q hq h0 he
    have ex : ∃ r, P p r := ⟨q,hq,h0,he⟩
    dsimp only [f]
    rw [dif_pos ex]
    obtain ⟨hr,e,i⟩ := ex.choose_spec
    exact congrArg z (unique p hp vp _ hr e q hq h0 i he)
  · intro p q e
    exact congrArg f (funext fun r => propext (by simp only [P,e r]))

private lemma tiny {a b c : ℝ} (ha : 0 ≤ a) (hb : a = 0 → 0 ≤ b)
    (hc : a = 0 → b = 0 → 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a + t*b + t^2*c := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rcases (hb rfl).eq_or_lt with e|e
    · subst b
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using mul_pos (pow_pos (show 0 < t from ht) 2) (hc rfl rfl)
    · have C : Continuous (fun t : ℝ => b + t*c) := by fun_prop
      have l := (C.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      filter_upwards [self_mem_nhdsWithin,l.eventually (Ioi_mem_nhds (show 0 < b+0*c by simpa using e))]
        with t ht ht'
      nlinarith only [mul_pos (show 0 < t from ht) (show 0 < b+t*c from ht')]
  · have C : Continuous (fun t : ℝ => a+t*b+t^2*c) := by fun_prop
    exact ((C.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (Ioi_mem_nhds (show 0 < a+0*b+(0:ℝ)^2*c by simpa using h))

private lemma squareId (x y : ℝ) (a b : Plane) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    s * (-(x-s*y)*x*‖a‖^2 - (y-s*x)*y*‖b‖^2 + ‖x • a - y • b‖^2) =
      x*y*‖a-s • b‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]
  rcases hs with rfl|rfl <;> ring

/- On the unpinned vertices put a = v/h. The constant coefficient in the
signed test is the square in squareId. On its zero set the next coefficient
is twice the squared relative speed. A small dilation takes care of the
remaining unit pairs. The parameter here chooses w before the motion. -/
private lemma corrected {v z : Plane → Plane} (H : good X v z) (R : ramp X v) :
    opens X v := by
  obtain ⟨h,f,nn,pos,grad,unique⟩ := R
  obtain ⟨b,base,same⟩ := selectBase h v z unique
  let a := fun p => (h p)⁻¹ • v p
  have va (p) (hp : p ∈ X) : h p • a p = v p := by
    by_cases e : v p = 0
    · simp [a,e]
    · exact smul_inv_smul₀ (pos p hp e).ne' _
  have vz (p) (hp : p ∈ X) (hp0 : h p = 0) : v p = 0 :=
    by_contra fun e => (pos p hp e).ne' hp0
  let u := fun p => z p - b p
  let k := fun p => inner ℝ (a p) (u p)
  let d := fun p => if v p = 0 then (0 : Plane) else p
  let w := fun (t : ℝ) p =>
    (-h p * ‖a p‖^2 / 2 + t*k p) • f p + t^2 • d p
  have fixed (p) (e : v p = 0) (t) : w t p = 0 := by simp [w,k,a,d,e]
  have rate (p) (hp : p ∈ X) (q) (hq : q ∈ X) (e : edge X p q) (t : ℝ) :
      inner ℝ (p-q) (w t p) =
        (-h p * ‖a p‖^2 / 2 + t*k p)*(h p-sg p q*h q) + t^2*inner ℝ (p-q) (d p) := by
    by_cases ep : v p = 0
    · simp [fixed p ep,k,d,a,ep]
    · unfold w
      rw [inner_add_right,real_inner_smul_right,grad p hp ep q hq e,
        real_inner_smul_right]
  have all (p) (hp : p ∈ X) (q) (hq : q ∈ X) (e : edge X p q)
      (vp : v p ≠ 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < sg p q * (2 * inner ℝ (p-q) (w t p-w t q) + ‖v p-v q‖^2) := by
    let s := sg p q
    let A := h p*h q*‖a p-s • a q‖^2
    let B := 2*s*((h p-s*h q)*k p+(h q-s*h p)*k q)
    let C := 2*s*inner ℝ (p-q) (d p-d q)
    have ss : s = 1 ∨ s = -1 := by unfold s sg; split <;> simp
    have pp := pos p hp vp
    obtain ⟨ort,work⟩ := H p hp q hq e
    have calcB (ha : A = 0) : B = 2*‖v p-v q‖^2 ∧ (v p = v q → s = 1) := by
      rcases (nn q hq).eq_or_lt with h0|pq
      · have eq := vz q hq h0.symm
        rw [eq,sub_zero] at ort work
        rw [eq,sub_zero]
        have bu := base p hp vp q hq h0.symm ort
        have ew : h p*k p = s*‖v p‖^2 := by
          unfold k u
          rw [bu,← real_inner_smul_left,va p hp]
          exact work
        refine ⟨?_,fun he => (vp he).elim⟩
        have kq : k q = 0 := by simp [k,a,eq]
        unfold B
        rw [← h0,kq]
        rcases ss with hs|hs <;> rw [hs] at ew ⊢ <;> linarith
      have ab : a p = s • a q := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp ha).resolve_left (mul_pos pp pq).ne')))
      have rel : a q = s • a p := by
        rw [ab,smul_smul,show s*s = 1 by rcases ss with hs|hs <;> rw [hs] <;> norm_num,one_smul]
      have ap : a p ≠ 0 := fun he => vp (by rw [← va p hp,he,smul_zero])
      have diff : v p-v q = (h p-s*h q) • a p := by
        rw [sub_smul, mul_comm s (h q), ← smul_smul, ← rel, va p hp, va q hq]
      by_cases hv : v p = v q
      · have hn := (smul_eq_zero.mp (diff.symm.trans (sub_eq_zero.mpr hv))).resolve_right ap
        rcases ss with hs|hs
        · rw [hs] at hn
          have hh : h p = h q := by linarith
          simp [B,hv,hs,hh]
        · rw [hs] at hn
          linarith
      have dn : h p-s*h q ≠ 0 := fun he => sub_ne_zero.mpr hv (by rw [diff,he,zero_smul])
      rw [diff,real_inner_smul_right] at ort
      have o := (mul_eq_zero.mp ort).resolve_left dn
      have bb : b p = b q := by
        apply same
        intro r
        have hsub : q - r = (p - r) - (p - q) := by abel
        have e1 : inner ℝ (p - r) (v p) = h p * inner ℝ (p - r) (a p) := by
          rw [← va p hp, real_inner_smul_right]
        have e2 : inner ℝ (q - r) (v q) = h q * s * inner ℝ (p - r) (a p) := by
          rw [← va q hq, real_inner_smul_right, rel, real_inner_smul_right, hsub,
            inner_sub_left, o, sub_zero]
          ring
        rw [e1, e2]
        constructor
        · intro h0
          rcases mul_eq_zero.mp h0 with h|h
          · exact absurd h pp.ne'
          · rw [h]; ring
        · intro h0
          have hs0 : s ≠ 0 := by rcases ss with hs|hs <;> rw [hs] <;> norm_num
          have hI : inner ℝ (p - r) (a p) = 0 := by
            rcases mul_eq_zero.mp h0 with h|h
            · rcases mul_eq_zero.mp h with h1|h1
              · exact absurd h1 pq.ne'
              · exact absurd h1 hs0
            · exact h
          rw [hI, mul_zero]
      have eq : (h p-s*h q)*k p+(h q-s*h p)*k q = s*‖v p-v q‖^2 := by
        have kp : k p = inner ℝ (a p) (z p - b q) := by simp only [k, u, bb]
        have kq : k q = s * inner ℝ (a p) (z q - b q) := by
          simp only [k, u, rel, real_inner_smul_left]
        have hs2 : s * s = 1 := by rcases ss with hs|hs <;> rw [hs] <;> norm_num
        have hsq : s ^ 2 = 1 := by rw [sq, hs2]
        have hL : (h p-s*h q)*k p+(h q-s*h p)*k q =
            inner ℝ (a p) ((h p - s*h q) • (z p - z q)) := by
          simp only [kp, kq, inner_smul_right, inner_sub_right]
          ring_nf
          rw [hsq]
          ring
        rw [hL]
        calc inner ℝ (a p) ((h p - s*h q) • (z p - z q))
            = inner ℝ ((h p - s*h q) • a p) (z p - z q) := by
              rw [real_inner_smul_right]
              exact (real_inner_smul_left (a p) (z p - z q) (h p - s*h q)).symm
          _ = inner ℝ (v p - v q) (z p - z q) := by rw [← diff]
          _ = s * ‖v p - v q‖^2 := work
      refine ⟨?_,fun he => (hv he).elim⟩
      unfold B
      rw [eq]
      rcases ss with hs|hs <;> rw [hs] <;> ring
    have lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < A+t*B+t^2*C := by
      apply tiny (mul_nonneg (mul_nonneg pp.le (nn q hq)) (sq_nonneg _))
      · intro ha; rw [(calcB ha).1]; positivity
      intro ha hb
      rw [(calcB ha).1] at hb
      have eq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hb).resolve_left (by norm_num))))
      have pq : p ≠ q := by
        rintro rfl
        have := grad p hp vp p hp e
        simp [sg] at this
        linarith
      unfold C d
      rw [(calcB ha).2 eq,if_neg vp,if_neg (show v q ≠ 0 from eq ▸ vp),real_inner_self_eq_norm_sq]
      exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr pq)) 2)
    filter_upwards [lt] with t ht
    have idn := squareId (h p) (h q) (a p) (a q) s ss
    rw [va p hp,va q hq] at idn
    rw [inner_sub_right,rate p hp q hq e,show inner ℝ (p-q) (w t q) =
      -inner ℝ (q-p) (w t q) by rw [← inner_neg_left,neg_sub],rate q hq p hp (rev e),srev p q]
    unfold A B C at ht
    rw [inner_sub_right,show inner ℝ (p-q) (d q) = -inner ℝ (q-p) (d q) by
      rw [← inner_neg_left,neg_sub]] at ht
    unfold s at ht idn
    linarith only [ht,idn]
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ X, ∀ q ∈ X, edge X p q → v p ≠ 0 →
      0 < sg p q * (2 * inner ℝ (p-q) (w t p-w t q) + ‖v p-v q‖^2) := by
    refine (Finset.eventually_all X).mpr fun p hp => (Finset.eventually_all X).mpr fun q hq => ?_
    by_cases e : edge X p q ∧ v p ≠ 0
    · filter_upwards [all p hp q hq e.1 e.2] with t ht _ _; exact ht
    · exact Eventually.of_forall fun _ a b => (e ⟨a,b⟩).elim
  obtain ⟨t,ht⟩ := ev.exists
  refine ⟨w t,fun p hp q hq e => ?_⟩
  by_cases ep : v p = 0
  · by_cases eq : v q = 0
    · exact Or.inl ⟨ep.trans eq.symm,(fixed p ep t).trans (fixed q eq t).symm⟩
    · right
      have h' := ht q hq p hp (rev e) eq
      rw [srev p q,norm_sub_rev,show q-p = -(p-q) by abel,show w t q-w t p = -(w t p-w t q) by abel,
        inner_neg_neg] at h'
      exact h'
  exact Or.inr (ht p hp q hq e ep)

private lemma obstruction {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : Finset ι) (a : ι → V →ₗ[ℝ] ℝ) (y : ι → ℝ)
    (no : ¬ ∃ w, ∀ i ∈ E, 0 < a i w + y i) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ E → c i = 0) ∧
      (∃ i ∈ E, c i ≠ 0) ∧ (∀ w, ∑ i ∈ E, c i * a i w = 0) ∧ ∑ i ∈ E, c i * y i ≤ 0 := by
  let A : Option E → (V × ℝ) →ₗ[ℝ] ℝ := fun o => match o with
    | none => LinearMap.snd ℝ V ℝ
    | some i => (a i).comp (LinearMap.fst ℝ V ℝ) + y i • LinearMap.snd ℝ V ℝ
  have h : ¬ ∃ w, ∀ i, 0 ≤ A i w + (-1) := by
    rintro ⟨⟨w,t⟩,hw⟩
    have ht : 0 < t := by have hh : 0 ≤ t + -1 := hw none; linarith
    apply no
    refine ⟨t⁻¹ • w,fun i hi => ?_⟩
    have hh : 0 ≤ a i w + y i * t + -1 := hw (some ⟨i,hi⟩)
    rw [map_smul,smul_eq_mul,inv_mul_eq_div,div_add' _ _ _ ht.ne',lt_div_iff₀ ht]
    linarith
  have fail := mt (Locking.farkas_finite A (fun _ => -1)) h
  push Not at fail
  obtain ⟨c,hc,eq,neg⟩ := fail
  have row (w : V) (t : ℝ) : c none*t + ∑ i : E, c (some i)*(a i w + y i*t) = 0 := by
    have e := congrArg (fun f : (V × ℝ) →ₗ[ℝ] ℝ => f (w,t)) eq
    simpa only [Fintype.sum_option,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,LinearMap.zero_apply,A,LinearMap.comp_apply,LinearMap.fst_apply,
      LinearMap.snd_apply] using e
  have last : c none + ∑ i : E, c (some i)*y i = 0 := by simpa using row 0 1
  let d := fun i => if h : i ∈ E then c (some ⟨i,h⟩) else 0
  refine ⟨d,fun i => by unfold d; split; exact hc _; exact le_rfl,
    fun i hi => dif_neg hi,?_,?_,?_⟩
  · by_contra! hz
    have z (i : E) : c (some i) = 0 := by simpa [d,i.2] using hz i i.2
    simp [z] at last
    simp [Fintype.sum_option,z,last] at neg
  · intro w
    rw [← Finset.sum_coe_sort E]
    simpa [d] using row w 0
  · rw [← Finset.sum_coe_sort E]
    have eq' : (∑ i : E, c (some i)*y i) ≤ 0 := by linarith [hc none]
    simpa [d] using eq'

private lemma sum_pairs_inner (c : Plane → Plane → ℝ) {x0 : Plane} (hx0 : x0 ∈ X) (w : Plane) :
    ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0)
      = inner ℝ (∑ q ∈ X, (c x0 q + c q x0) • (x0 - q)) w := by
  simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) (if p = x0 then w else 0) =
      ∑ q ∈ X, c x0 q * inner ℝ (x0 - q) w := by
    rw [Finset.sum_eq_single x0 (fun p _ hp => by simp [hp]) (fun h => absurd hx0 h)]
    simp
  have h2 : ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) (if q = x0 then w else 0) =
      ∑ q ∈ X, c q x0 * inner ℝ (q - x0) w := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single x0 (fun q _ hq => by simp [hq]) (fun h => absurd hx0 h)]
    simp
  rw [h1, h2, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, show q - x0 = -(x0 - q) by abel, inner_neg_left]
  simp; ring



private def energy (X : Finset Plane) (c : Plane → Plane → ℝ) (v z : Plane → Plane) :=
  ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (v p-v q) (z p-z q)

private lemma polar {c : Plane → Plane → ℝ} (v z : Plane → Plane)
    (ps : ∀ w, 0 ≤ energy X c w w) (e : energy X c v v ≤ 0) :
    energy X c v z = 0 := by
  have H (t : ℝ) : 0 ≤ energy X c v v + 2*t*energy X c v z + t^2*energy X c z z := by
    refine (ps (fun p => v p + t • z p)).trans_eq ?_
    unfold energy
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [add_sub_add_comm,← smul_sub,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (z p-z q) (v p-v q)]
    ring
  let b := energy X c v z
  let d := energy X c z z
  have hd : 0 ≤ d := ps z
  have hp : 0 < d+1 := by linarith
  have le : 0 ≤ 2*(-b/(d+1))*b+(-b/(d+1))^2*d :=
    by linarith only [H (-b/(d+1)),e]
  field_simp at le
  change b = 0
  nlinarith [mul_nonneg (sq_nonneg b) hd]

/- If no correction is strict everywhere, separate the affine constraints.
The stress sign theorem and polarization force v to be constant on each
loaded edge. Restricting the stress to one velocity level preserves balance. -/
private lemma alternative {v z : Plane → Plane} (H : good X v z)
    (sep : IsSeparated X) (nc : ¬ Collinear ℝ (X : Set Plane)) (hd : 1 < diam X)
    (no : ¬ opens X v) : ∃ o, ramp X (fun x => v x-o) := by
  let E := (X ×ˢ X).filter fun i => edge X i.1 i.2
  let A : Plane × Plane → (X → Plane) →ₗ[ℝ] ℝ := fun i =>
    (2 * sg i.1 i.2) • (innerₛₗ ℝ (i.1-i.2)).comp
      (((LinearMap.proj i.1 : (Plane → Plane) →ₗ[ℝ] Plane) - LinearMap.proj i.2).comp (extV X))
  let y := fun i : Plane × Plane => sg i.1 i.2 * ‖v i.1-v i.2‖^2
  have app (p q) (w : X → Plane) : A (p,q) w =
      2*sg p q*inner ℝ (p-q) (extV X w p-extV X w q) := rfl
  obtain ⟨c,cn,cs,cm,ca,cy⟩ := obstruction E A y (by
    rintro ⟨w,hw⟩
    refine no ⟨extV X w,fun p hp q hq e => Or.inr ?_⟩
    have h := hw (p,q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,e⟩)
    rw [app] at h
    change 0 < _ + sg p q * ‖v p-v q‖^2 at h
    linarith)
  have sum (f : Plane × Plane → ℝ) : ∑ i ∈ E, c i*f i =
      ∑ p ∈ X, ∑ q ∈ X, c (p,q)*f (p,q) := by
    calc
      _ = ∑ i ∈ X ×ˢ X, c i*f i := Finset.sum_subset (Finset.filter_subset _ _)
        fun i _ hn => by rw [cs i hn,zero_mul]
      _ = _ := by rw [Finset.sum_product]
  let w := fun p q => c (p,q)*sg p q
  let K := fun p q => c (p,q)+c (q,p)
  let l := fun p q => if dist p q = 1 then K p q else 0
  let m := fun p q => if dist p q = 1 then 0 else K p q
  let r := fun p q => l p q - m p q
  have lp (p q) : 0 ≤ l p q := by unfold l K; split; exact add_nonneg (cn _) (cn _); exact le_rfl
  have mp (p q) : 0 ≤ m p q := by unfold m K; split; exact le_rfl; exact add_nonneg (cn _) (cn _)
  have ls (p q) : l p q = l q p := by unfold l K; rw [dist_comm,add_comm]
  have ms (p q) : m p q = m q p := by unfold m K; rw [dist_comm,add_comm]
  have lu (p q) (h : dist p q ≠ 1) : l p q = 0 := if_neg h
  have md (p q) (h : dist p q ≠ diam X) : m p q = 0 := by
    unfold m K
    split
    · rfl
    next hu =>
      rw [cs (p,q) (fun he => (Finset.mem_filter.mp he).2.elim hu h),
        cs (q,p) (fun he => (Finset.mem_filter.mp he).2.elim
          (fun h1 => hu (by rw [dist_comm]; exact h1))
          (fun h2 => h (by rw [dist_comm]; exact h2))), add_zero]
  have rw' (p q) : r p q = w p q+w q p := by
    unfold r l m K w
    rw [srev p q]
    unfold sg; split <;> ring
  have bal (x) (hx : x ∈ X) : ∑ q ∈ X, l x q • (x-q) = ∑ q ∈ X, m x q • (x-q) := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    have expand (p q) : l p q - m p q = w p q + w q p := rw' p q
    simp only [← sub_smul,expand]
    apply ext_inner_right ℝ
    intro a
    rw [inner_zero_left,← sum_pairs_inner w hx]
    let f := fun i : X => if (i : Plane) = x then a else 0
    have hh := ca f
    rw [sum] at hh
    have he (p) (hp : p ∈ X) : extV X f p = if p = x then a else 0 := extV_mem X f hp
    have hh' : (∑ p ∈ X, ∑ q ∈ X, c (p,q)* A (p,q) f) =
        2 * ∑ p ∈ X, ∑ q ∈ X, w p q * inner ℝ (p-q)
          ((if p = x then a else 0) - if q = x then a else 0) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
      rw [app,he p hp,he q hq]
      unfold w; ring
    linarith only [hh,hh']
  have ps (f) : 0 ≤ energy X r f f := by
    have hh := stress_sign sep nc l m lp mp ls ms lu md bal f
    unfold energy r
    simp only [real_inner_self_eq_norm_sq,sub_mul,Finset.sum_sub_distrib]
    exact sub_nonneg.mpr hh
  have ze : energy X r v v ≤ 0 := by
    have eq : energy X r v v = 2 * ∑ i ∈ E, c i*y i := by
      unfold energy
      simp only [rw',real_inner_self_eq_norm_sq,add_mul,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun p q => w q p * ‖v p - v q‖ ^ 2),sum,two_mul]
      congr 1
      · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [norm_sub_rev]; exact mul_assoc _ _ _
    linarith only [eq,cy]
  have pol := polar v z ps ze
  have term (p) (hp : p ∈ X) (q) (hq : q ∈ X) :
      r p q * inner ℝ (v p-v q) (z p-z q) = K p q * ‖v p-v q‖^2 := by
    by_cases e : edge X p q
    · rw [(H p hp q hq e).2]
      unfold r l m sg; split <;> ring
    · have e' : ¬ edge X q p := mt rev e
      rw [rw']
      unfold w K
      rw [cs (p,q) (fun h => e (Finset.mem_filter.mp h).2),cs (q,p) (fun h => e' (Finset.mem_filter.mp h).2)]
      ring
  have kn (p q) : 0 ≤ K p q * ‖v p-v q‖^2 :=
    mul_nonneg (add_nonneg (cn _) (cn _)) (sq_nonneg _)
  have fixed (p) (hp : p ∈ X) (q) (hq : q ∈ X) (ne : v p ≠ v q) : l p q = 0 ∧ m p q = 0 := by
    have e : ∑ a ∈ X, ∑ b ∈ X, K a b * ‖v a-v b‖^2 = 0 :=
      Eq.trans (Finset.sum_congr rfl fun a ha =>
        Finset.sum_congr rfl fun b hb => (term a ha b hb).symm) pol
    have ei := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => kn i j).mp e p hp
    have k0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => kn p j).mp ei q hq)).resolve_right
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 2).ne'
    simp [l,m,k0]

  have mass : ∃ x ∈ X, ∃ y ∈ X, m x y ≠ 0 := by
    by_contra! none
    have uni (i : Plane × Plane) (hi : i ∈ E) (ci : c i ≠ 0) : dist i.1 i.2 = 1 := by
      obtain ⟨h,_⟩ := Finset.mem_filter.mp hi
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp h
      by_contra hne
      have mm := none i.1 hp i.2 hq
      unfold m K at mm
      rw [if_neg hne] at mm
      have eq : c i + c (i.2,i.1) = 0 := mm
      exact ci (by linarith [cn i,cn (i.2,i.1)])
    let idX := fun x : X => (x : Plane)
    have eq : ∑ i ∈ E, c i*A i idX = ∑ i ∈ E, 2*c i := by
      apply Finset.sum_congr rfl
      rintro ⟨p,q⟩ hi
      by_cases h : c (p,q) = 0
      · rw [h,zero_mul,mul_zero]
      have u : dist p q = 1 := uni (p,q) hi h
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
      rw [app,extV_mem X idX hp,extV_mem X idX hq,sg,if_pos u]
      change c (p,q)*(2*1*inner ℝ (p-q) (p-q)) = _
      rw [real_inner_self_eq_norm_sq,← dist_eq_norm,u]; ring
    obtain ⟨i,hi,ci⟩ := cm
    have hp : 0 < ∑ j ∈ E, 2*c j := Finset.sum_pos' (fun j _ => mul_nonneg (by norm_num) (cn _))
      ⟨i,hi,mul_pos (by norm_num) (lt_of_le_of_ne (cn _) ci.symm)⟩
    exact hp.ne ((ca idX).symm.trans eq)
  obtain ⟨p,hp,q,hq,hm⟩ := mass
  let cut := fun (a : Plane → Plane → ℝ) x y => if v x = v p then a x y else 0
  have sym (a : Plane → Plane → ℝ) (s : ∀ x y, a x y = a y x)
      (sub : ∀ x y, a x y ≠ 0 → x ∈ X ∧ y ∈ X ∧ v x = v y) :
      ∀ x y, cut a x y = cut a y x := by
    intro x y
    unfold cut
    rw [← s x y]
    by_cases e : a x y = 0
    · simp [e]
    rw [(sub x y e).2.2]
  have supp (x y) (h : l x y ≠ 0 ∨ m x y ≠ 0) : x ∈ X ∧ y ∈ X ∧ v x = v y := by
    have k : K x y ≠ 0 := by
      intro e; simp [l,m,e] at h
    have xy : x ∈ X ∧ y ∈ X := by
      by_contra bad
      exact k (by unfold K; rw [cs (x,y) (fun he => bad (Finset.mem_product.mp
        (Finset.mem_filter.mp he).1)),cs (y,x) (fun he => bad (Finset.mem_product.mp
          (Finset.mem_filter.mp he).1).symm),add_zero])
    exact ⟨xy.1,xy.2,by_contra fun ne => by
      obtain ⟨a,b⟩ := fixed x xy.1 y xy.2 ne
      exact h.elim (· a) (· b)⟩
  refine ⟨v p,makeRamp sep nc hd _ (cut l) (cut m)
    (fun x y => by unfold cut; split; exact lp _ _; exact le_rfl)
    (fun x y => by unfold cut; split; exact mp _ _; exact le_rfl)
    (sym l ls (fun x y h => supp x y (Or.inl h)))
    (sym m ms (fun x y h => supp x y (Or.inr h)))
    (fun x y e => by simp [cut,lu x y e])
    (fun x y e => by simp [cut,md x y e]) ?_ ?_ ⟨p,hp,q,hq,by simpa [cut] using hm⟩⟩
  · intro x hx
    by_cases e : v x = v p
    · simpa only [cut,if_pos e] using bal x hx
    · simp [cut,e]
  · intro x hx ne y hy
    simp [cut,sub_ne_zero.mp ne]

private def rot : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[-x 1,x 0]
  map_add' := by intro a b; ext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro a b; ext i; fin_cases i <;> simp

private lemma twist (d v w : Plane) (s : ℝ) (hd : d ≠ 0)
    (hv : inner ℝ d v = 0) (hw : inner ℝ d w = s*inner ℝ d (rot v)) :
    inner ℝ v (-rot w) = s * ‖v‖^2 := by
  have hn := (pow_pos (norm_pos_iff.mpr hd) 2).ne'
  rw [← real_inner_self_eq_norm_sq] at hn ⊢
  apply mul_left_cancel₀ hn
  rw [inner_neg_right]
  simp only [dot2] at hv hw ⊢
  change d 0*w 0+d 1*w 1 = s*(d 0*(-v 1)+d 1*v 0) at hw
  change _ * (-(v 0*(-w 1)+v 1*w 0)) = _
  linear_combination (d 1*v 0-d 0*v 1)*hw + (d 0*w 1-d 1*w 0-s*(d 0*v 0+d 1*v 1))*hv

private def rows (X : Finset Plane) (j : Bool) (p q : Plane) : (X → Plane) →ₗ[ℝ] ℝ :=
  let P : (X → Plane) →ₗ[ℝ] Plane :=
    (((LinearMap.proj p : (Plane → Plane) →ₗ[ℝ] Plane) - LinearMap.proj q).comp (extV X))
  if j then sg p q • (innerₛₗ ℝ (p-q)).comp (rot.comp P)
  else (innerₛₗ ℝ (p-q)).comp P

private def symrow (X : Finset Plane) (j : Bool) : Sym2 Plane → (X → Plane) →ₗ[ℝ] ℝ :=
  Sym2.lift ⟨rows X j,by
    intro p q
    apply LinearMap.ext
    intro v
    cases j
    · change inner ℝ (p-q) (extV X v p-extV X v q) =
        inner ℝ (q-p) (extV X v q-extV X v p)
      rw [show p-q = -(q-p) by abel,show extV X v p-extV X v q = -(extV X v q-extV X v p) by abel,
        inner_neg_neg]
    · change sg p q * inner ℝ (p-q) (rot (extV X v p-extV X v q)) =
        sg q p * inner ℝ (q-p) (rot (extV X v q-extV X v p))
      rw [srev p q,show p-q = -(q-p) by abel,show extV X v p-extV X v q = -(extV X v q-extV X v p)
        by abel,map_neg,inner_neg_neg]⟩

/- First solve for a flex v with Bv in the range of A. The quotient by
that range costs exactly the number of dependent rows. The extra two
coordinates fix the translation. -/
private lemma count {E : Finset (Sym2 Plane)} (he : E.card + 2 < 2*X.card)
    (x : X) (A B : (X → Plane) →ₗ[ℝ] (E → ℝ)) :
    ∃ v w, A v = 0 ∧ A w = B v ∧ v x = 0 ∧ v ≠ 0 := by
  let F := (((LinearMap.range A).mkQ.comp B).prod
    (LinearMap.proj x : (X → Plane) →ₗ[ℝ] Plane)).comp (LinearMap.ker A).subtype
  have hn : ¬ Function.Injective F := by
    intro hf
    have hh := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_prod,finrank_euclideanSpace_fin] at hh
    have h₁ := A.finrank_range_add_finrank_ker
    have h₂ := (LinearMap.range A).finrank_quotient_add_finrank
    rw [Module.finrank_pi,Fintype.card_coe] at h₂
    rw [Module.finrank_pi_fintype] at h₁
    simp only [finrank_euclideanSpace_fin,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
      smul_eq_mul] at h₁
    omega
  obtain ⟨v,ev,nv⟩ : ∃ v, F v = 0 ∧ v ≠ 0 := by
    by_contra! h
    exact hn (fun a b e => sub_eq_zero.mp (h (a-b) (by rw [map_sub,e,sub_self])))
  have p : (LinearMap.range A).mkQ (B v.val) = 0 := congrArg Prod.fst ev
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at p
  obtain ⟨w,hw⟩ := p
  exact ⟨v,w,v.property,hw,congrArg Prod.snd ev,fun h => nv (Subtype.ext h)⟩

private lemma findFlex (hd : 1 < diam X)
    (hc : (SimpleGraph.fromRel (fun x y : X => dist (x : Plane) y = 1)).Connected)
    (E : Finset (Sym2 Plane)) (he : E.card + 2 < 2*X.card)
    (mem : ∀ p ∈ X, ∀ q ∈ X, edge X p q → s(p,q) ∈ E) :
    ∃ v z, good X v z ∧ ∃ p ∈ X, ∃ q ∈ X, dist p q = 1 ∧ v p ≠ v q := by
  let A := fun j : Bool => LinearMap.pi (fun i : E => symrow X j i)
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨v,w,hv,hw,hx,hn⟩ := count he x (A false) (A true)
  let f := extV X v
  refine ⟨f,fun p => -rot (extV X w p),?_,?_⟩
  · intro p hp q hq e
    let i : E := ⟨s(p,q),mem p hp q hq e⟩
    have h : inner ℝ (p-q) (f p-f q) = 0 := congrFun hv i
    have h' : inner ℝ (p-q) (extV X w p-extV X w q) = sg p q * inner ℝ (p-q) (rot (f p-f q)) :=
      congrFun hw i
    have ne : p ≠ q := by
      rintro rfl
      simp [edge,(zero_lt_one.trans hd).ne] at e
    refine ⟨h,?_⟩
    rw [show -rot (extV X w p) - -rot (extV X w q) = -rot (extV X w p-extV X w q) by rw [map_sub]; abel]
    exact twist _ _ _ _ (sub_ne_zero.mpr ne) h h'
  · by_contra! h
    apply hn
    have conn : ∀ i j : X, (SimpleGraph.fromRel (fun x y : X => dist (x : Plane) y = 1)).Reachable i j →
        f i = f j := by
      rintro i j ⟨path⟩
      induction path with
      | nil => rfl
      | @cons a b c adj _ ih =>
        apply Eq.trans _ ih
        apply h a a.2 b b.2
        rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_,u|u⟩
        · exact u
        · exact (dist_comm _ _).trans u
    funext i
    have hh := conn i x (hc.preconnected i x)
    unfold f at hh
    rw [extV_mem X v i.2,extV_mem X v x.2,hx] at hh
    exact hh

private lemma finish (hd : 1 < diam X) (nc : ¬ Collinear ℝ (X : Set Plane)) (sep : IsSeparated X)
    (v z : Plane → Plane) (H : good X v z) :
    ∃ o : Plane, opens X (fun p => v p-o) := by
  by_cases h : opens X v
  · exact ⟨0,by simpa using h⟩
  obtain ⟨o,r⟩ := alternative H sep nc hd h
  refine ⟨o,corrected (z := z) ?_ r⟩
  intro p hp q hq e
  simpa only [sub_sub_sub_cancel_right] using H p hp q hq e

end
end E99.SecondOrder

open E99.SecondOrder

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R2_H2_R1_H3_R1.H2 := by
  intro X
  dsimp only
  intro hd nc sep _ _ hc hcount
  let U := ((X ×ˢ X).filter fun i => dist i.1 i.2 = 1).image (fun i => s(i.1,i.2))
  let D := ((X ×ˢ X).filter fun i => i.1 ≠ i.2 ∧ dist i.1 i.2 = diam X).image (fun i => s(i.1,i.2))
  have cnt : (U ∪ D).card + 2 < 2*X.card :=
    lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_union_le U D) 2) hcount
  obtain ⟨v,z,H,p,hp,q,hq,e,ne⟩ := findFlex hd hc (U ∪ D) cnt (by
    intro a ha b hb ab
    have h : (a,b) ∈ X ×ˢ X := Finset.mem_product.mpr ⟨ha,hb⟩
    rcases ab with u|d
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨h,u⟩,rfl⟩)
    · have n : a ≠ b := dist_pos.mp ((zero_lt_one.trans hd).trans_eq d.symm)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨h,n,d⟩,rfl⟩))
  obtain ⟨o,w,hw⟩ := finish hd nc sep v z H
  refine ⟨fun a => v a-o,w,?_,p,hp,q,hq,Or.inl e,Or.inl (fun h => ne (sub_left_inj.mp h))⟩
  intro a ha b hb ab
  rcases hw a ha b hb ab with ⟨h,k⟩|h
  · exact Or.inl ⟨sub_eq_zero.mpr h,sub_eq_zero.mpr k⟩
  · refine Or.inr (Or.inr ⟨?_,h⟩)
    rw [sub_sub_sub_cancel_right]
    exact (H a ha b hb ab).1
