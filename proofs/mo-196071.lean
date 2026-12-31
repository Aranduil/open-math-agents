import OMAStatements.S_mo_196071

/-
下列 OAI 命名空间中的引理改编自 OpenAI Math，原项目使用 Apache License 2.0。
https://github.com/openai/math/tree/main/lean/OAI
本文件选取光滑曲线、同痕延拓及 Sard 定理所需部分，合并并移植到 Lean 4.33.1。
奇点处的嵌套圆盘构造和球面上的证明在 ShrinkArc 命名空间。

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

namespace OAI.Analysis.PeriodicSmoothing

noncomputable section
open Function Filter _root_.Topology Set Metric MeasureTheory ContinuousLinearMap
open scoped _root_.Topology ContDiff Convolution

abbrev ParameterPlane := ℝ × ℝ

variable {E : Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev haarMeasure : Measure ParameterPlane := Measure.addHaar

abbrev mollify (f : ParameterPlane→E) (Φ : ContDiffBump (0 : ParameterPlane)) : ParameterPlane→E :=
  Φ.normed haarMeasure ⋆[lsmul ℝ ℝ, haarMeasure] f

omit [CompleteSpace E] in
lemma mollify.contDiff {f : ParameterPlane→E} (F : Continuous f)
    (Φ : ContDiffBump (0 : ParameterPlane)) :
    ContDiff ℝ ∞ (mollify f Φ) :=
  Φ.hasCompactSupport_normed.contDiff_convolution_left _ Φ.contDiff_normed F.locallyIntegrable

omit [CompleteSpace E] in
lemma mollify.periodic {f : ParameterPlane→E} {l : ℝ} (F : ∀ t, Periodic (fun x => f (t, x)) l)
    (Φ : ContDiffBump (0 : ParameterPlane)) (t : ℝ) :
    Periodic (fun x => mollify f Φ (t, x)) l := fun x => integral_congr_ae (Eventually.of_forall (fun y => by dsimp only; rw [show (t, x+l)-y = (t-y.1, x-y.2+l) from Prod.ext rfl (by change x+l-y.2 = x-y.2+l; abel), show f _ = _ from F (t-y.1) (x-y.2)]; rfl))

def PositiveSlopeAt (f : ParameterPlane→E) (x : ParameterPlane) : Prop :=
  ∃ (r : ℝ), 0 < r ∧ ∃ (B : E→L[ℝ]ℝ),
    ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, a.1 = b.1 → a.2 < b.2 → b.2-a.2 ≤ B (f b)-B (f a)

lemma mollify.lower_bound {f : ParameterPlane→E} {x : ParameterPlane} (hf : Continuous f) {r : ℝ}
    (Φ : ContDiffBump (0 : ParameterPlane))
    (U:Φ.rOut < r/2) {B : E→L[ℝ]ℝ}
    (e : ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, a.1 = b.1 → a.2 < b.2 → b.2-a.2 ≤
        B (f b)-B (f a))
    (a b : ParameterPlane)(u : a ∈ Metric.ball x (r/2))(v : b ∈ Metric.ball x (r/2))(p : a.1 =
        b.1)(h : a.2 < b.2) :
    b.2-a.2 ≤ B (mollify f Φ b)-B (mollify f Φ a) := by
  let K := Φ.normed haarMeasure
  have k (x) : Integrable (fun t => K t • f (x-t)) haarMeasure :=
    (Φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) (Φ.contDiff_normed (n := 1)).continuous (hf.locallyIntegrable) x)
  have L x : B (mollify f Φ x) = ∫ t, B (K t • f (x-t)) ∂haarMeasure :=
    (B.integral_comp_comm (k x)).symm
  let q := b.2-a.2
  have Q : Integrable (fun t : ParameterPlane => K t • q) haarMeasure :=
    Φ.integrable_normed.smul_const q
  change q ≤ _
  calc
    q = _ := (Φ.integral_normed_smul haarMeasure q).symm
    _ ≤ ∫ t, (B (K t • f (b-t))- B (K t • f (a-t))) ∂haarMeasure := by
      refine integral_mono Q ((B.integrable_comp (k b)).sub (B.integrable_comp (k a))) (fun t => ?_)
      change K t • q ≤ _
      by_cases eq : K t = 0
      · simp [eq]
      have i : t∈ Metric.ball (0:ParameterPlane) Φ.rOut := by rw [← Φ.support_normed_eq (μ:=haarMeasure)]; exact eq
      have l (c : ParameterPlane)(m : c ∈ Metric.ball x (r/2)) : c - t ∈ Metric.ball x r := by
        apply lt_of_le_of_lt (dist_triangle _ c _)
        rw [show dist (c-t) c = dist t 0 from ?_]; apply lt_of_lt_of_le (add_lt_add (lt_trans i U) m) (by linarith)
        simp [dist_eq_norm]
      have R := e (a-t) (l a u) (b-t) (l b v) (by simp [p]) (by simpa using h)
      rw [map_smul, map_smul, ← smul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (Φ.nonneg_normed t)
      exact le_trans (le_of_eq (by dsimp [q]; abel)) R
    _ = _ := by rw [L,L,integral_sub (B.integrable_comp (k b)) (B.integrable_comp (k a))]

lemma mollify.dist_lt {f : ParameterPlane→E} {S : Set ParameterPlane} (hf : Continuous f)
    (v : IsCompact S) {ε : ℝ} (t : 0 < ε) :
    ∃ d > 0, ∀Φ : ContDiffBump (0 : ParameterPlane), Φ.rOut < d→∀x ∈ S, dist (mollify f Φ x) (f x) <
      ε := by
  obtain ⟨d, u, k⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((show IsCompact (cthickening 1 S) from v.cthickening).uniformContinuousOn_of_continuous
        hf.continuousOn) (ε/2) (half_pos t)
  refine ⟨min 1 d, lt_min one_pos u, fun Φ o x p => lt_of_le_of_lt
      (Φ.dist_normed_convolution_le hf.aestronglyMeasurable ?_) (half_lt_self t)⟩
  intro y i
  have v : dist y x < d := lt_trans i (lt_of_lt_of_le o (min_le_right ..)); have w : dist y x ≤ 1 := (lt_trans i (lt_of_lt_of_le o (min_le_left ..))).le
  exact (k _ (mem_cthickening_of_dist_le _ x _ _ p w) _ (self_subset_cthickening S p) v).le

lemma mollify.uniform_slope_bound {f : ParameterPlane→E} {S : Set ParameterPlane}
    (hf : Continuous f) (v : IsCompact S) (j : ∀ x ∈ S, PositiveSlopeAt f x) :
    ∃ d > 0, ∀ x ∈ S, ∃ B : E→L[ℝ]ℝ, ∀ a ∈ Metric.ball x d, ∀ b ∈ Metric.ball x d, a.1 = b.1→a.2 <
      b.2→
      b.2-a.2 ≤ B (f b)-B (f a) ∧ ∀Φ : ContDiffBump (0 : ParameterPlane), Φ.rOut < d→ b.2-a.2 ≤
        B (mollify f Φ b)-B (mollify f Φ a) := by
  choose l p B w using fun x : S => j x x.prop
  obtain ⟨D, u, g⟩ :=
    lebesgue_number_lemma_of_metric v (fun x : S => isOpen_ball (x := x.val) (ε := l x/3))
    (fun x k => mem_iUnion.mpr ⟨(⟨x, k⟩ : S), mem_ball_self (show 0 < l _/3 from div_pos (p ⟨x, k⟩) (by norm_num))⟩)

  refine ⟨D/6, by linarith, fun x t => ?_⟩
  obtain ⟨i, s⟩ := g x t
  have h1(x y : ParameterPlane)(_x : True) : True := trivial
  let y : ParameterPlane := x+(D/2, 0)
  have Y : dist y x=D/2 := by rw [dist_eq_norm, show y-x=(D/2,0) by unfold y; abel]; simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos u, (half_pos u).le]
  have M : D/6 ≤ l i / 2 := by
    have z : dist x i < l i/3 := s (mem_ball_self u)
    have t : dist y i < l i/3 := s (by rw [mem_ball, Y]; linarith)
    linarith [dist_triangle_right y x i]
  refine ⟨B i, fun a n b d c r => ⟨w i _ ?_ _ ?_ c r, fun k j => mollify.lower_bound hf k (j.trans_le M) a b ?_ ?_ c r (e := w i)⟩⟩ <;>
    apply (Metric.ball_subset_ball ?_) (s ((Metric.ball_subset_ball (by linarith : D/6 ≤ D)) (by assumption))) <;> linarith [p i]

end

end OAI.Analysis.PeriodicSmoothing

namespace OAI.Analysis.PeriodicSmoothing

noncomputable section
open Function Filter _root_.Topology Set Metric MeasureTheory ContinuousLinearMap
open scoped _root_.Topology ContDiff Convolution

variable {E : Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev PeriodicFamily (L : ℝ) (f : ParameterPlane→E) : Prop := ∀t, Periodic (fun x => f (t, x)) L

omit [CompleteSpace E] in
lemma PeriodicFamily.positiveSlopeAt_add_zsmul {L} {f : ParameterPlane→E} (F : PeriodicFamily L f)
    {x : ParameterPlane} (p : PositiveSlopeAt f x) (n : ℤ) :
    PositiveSlopeAt f (x.1, x.2+n • L) := by
  let N : ParameterPlane := (0, n • L); have l (x : ParameterPlane) : f (x-N) = f x := by
    rcases x with ⟨c, d⟩; simpa [N] using (F c).sub_zsmul_eq (x := d) n
  rcases p with ⟨r, v, B, p⟩
  have b{z : ParameterPlane}(i : z ∈ Metric.ball (x.1, x.2+n • L) r) : z - N ∈ Metric.ball x r := by
    erw [mem_ball, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at i; rwa [show z-N-x = z-(x.1, x.2+n • L) from ?_]; have : x+N = (x.1, x.2+n • L) := Prod.ext (add_zero _) rfl; rw [← this]; abel
  refine ⟨r, v, B, fun a i c j u y => ?_⟩
  convert (p _ (b i) _ (b j) (show _ = _ from by simpa using u) (by simpa using y)) using 1
  · change a.1 = c.1 at u
    change _ = (c.2-_)-(a.2-_); abel
  simp_rw [l]

abbrev InjectiveWithinPeriod (L : ℝ) (f : ParameterPlane→E) (t : ℝ) : Prop :=
  ∀ a b : ℝ, a < b→ b < a+L → f (t, a) ≠ f (t, b)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
lemma injectiveWithinPeriod_iff_half {L : ℝ} (a : 0 < L) {f : ParameterPlane→E} (t : ℝ)
    (p : Periodic (fun x => f (t, x)) L) :
    InjectiveWithinPeriod L f t ↔
    ∀ x ∈ Icc 0 L, ∀ b : ℝ, 0 < b→ b ≤ L/2→ f (t, x) ≠ f (t, x+b) := by
  constructor
  · intro i x u b l r; exact i x _ (by linarith) (by linarith)
  intro s A B i h
  have l (x : ℝ) (b : ℝ)(v : 0 < b)(r : b ≤ L/2) : f (t, x) ≠ f (t, x+b) := by
    obtain ⟨n, v', _⟩ := existsUnique_add_zsmul_mem_Ico a x 0
    have g := s (x+n • L) (Ico_subset_Icc_self (by simpa only [zero_add] using v')) _ v r
    rwa [show x+n • L+b =
        x+b+n •
        L by abel, show f (t, x+b+n • L) = _ from p.zsmul n (x+b), show f (t, x+n • L) = _ from p.zsmul n x] at g
  rcases le_or_gt (B-A) (L/2) with p'|q
  · convert l A (B-A) (by linarith) p' using 2; (first | abel_nf)
  intro y; have u := l B (A+L-B) (by linarith) (by linarith)
  have U := p A
  apply u
  rw [show B+(A+L-B) = A+L from by abel]
  exact (U.trans y).symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma uniform_separation {f : ParameterPlane→E} (e : Continuous f) {L : ℝ} (h : 0 < L) {K : Set ℝ}
    (k : IsCompact K) (u : ∀t ∈ K, InjectiveWithinPeriod L f t) {δ : ℝ} (v : 0 < δ) :
    ∃ ε > 0, ∀t ∈ K, ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc δ (L/2), ε ≤ dist (f (t, a)) (f (t, a+b)) := by
  let D := K ×ˢ (Icc 0 L ×ˢ Icc δ (L/2))
  have d : IsCompact D := k.prod (isCompact_Icc.prod isCompact_Icc)
  let g := fun x : ℝ × ParameterPlane => dist (f (x.1, x.2.1)) (f (x.1, x.2.1+x.2.2))
  by_cases m : D.Nonempty
  · obtain ⟨r, w, U⟩ := d.exists_isMinOn m (show Continuous g from by unfold g; fun_prop).continuousOn
    exact ⟨g r, dist_pos.mpr (u r.1 w.1 _ _ (lt_add_of_pos_right _ (v.trans_le w.2.2.1))
          (by linarith [w.2.2.2])), fun t i a x b y => U (show (t, a, b) ∈ D from ⟨i, x, y⟩)⟩
  exact ⟨1, zero_lt_one, fun t i a x b y => False.elim (m ⟨(t, a, b), i, x, y⟩)⟩

open scoped Manifold

theorem exists_smooth_approximation {f : ParameterPlane→E} (h : Continuous f) {L : ℝ}
    (F : PeriodicFamily L f) (l : 0 < L)
    {K : Set ℝ}(k : IsCompact K)(i : ∀t ∈ K, InjectiveWithinPeriod L f t)(s : ∀x : ParameterPlane,
        x.1 ∈ K → PositiveSlopeAt f x)
    {A W : Set ℝ}(q : IsClosed A)(w : IsOpen W)(r : A ⊆ W)(b : ∀x : ParameterPlane,
        x.1 ∈ W→ ContDiffAt ℝ ∞ f x)
    {ε : ℝ}(p : 0 < ε) :
    ∃ g : ParameterPlane→E, ContDiff ℝ ∞ g ∧ PeriodicFamily L g ∧
      (∀ x : ParameterPlane, x.1 ∈ A → f=ᶠ[𝓝 x] g) ∧ (∀x : ParameterPlane, x.1 ∈
          K→PositiveSlopeAt g x ∧ dist (f x) (g x) < ε) ∧
      ∀ t ∈ K, InjectiveWithinPeriod L g t := by
  let V := Icc (0 : ℝ) (L+L)
  let S := K ×ˢ V
  have P0 : IsCompact S := k.prod isCompact_Icc
  obtain ⟨d, kd, ℰ⟩ := mollify.uniform_slope_bound h P0 (fun x n => s x n.1)
  obtain ⟨a, v, c⟩ := uniform_separation h l k i (δ := d) kd
  obtain ⟨y, t, Z⟩ := mollify.dist_lt h P0 (lt_min p (div_pos v (by norm_num : 0 < (3 : ℝ))))
  obtain ⟨θ, θ0, B⟩ := exists_between (lt_min kd t)
  let φ : ContDiffBump (0 : ParameterPlane) := ⟨θ/2, θ, half_pos θ0, half_lt_self θ0⟩
  let e : φ.rOut < min d y := B
  obtain ⟨J, j, j', j₂⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ) w.isClosed_compl q
      (show Disjoint Wᶜ A from disjoint_compl_left.mono_right r) (n := (⊤ : ENat))
  let g := fun x : ParameterPlane => (1-J x.1) • mollify f φ x+J x.1 • f x
  have gx (x : ParameterPlane) : ContDiffAt ℝ ∞ g x := by
    by_cases e : x.1 ∈ W
    · exact ((contDiffAt_const.sub ((contMDiff_iff_contDiff.mp J.contMDiff).contDiffAt.comp _
              contDiffAt_fst)).smul ((mollify.contDiff h φ).contDiffAt)).add
        (((contMDiff_iff_contDiff.mp J.contMDiff).contDiffAt.comp _ contDiffAt_fst).smul (b x e))
    apply ((mollify.contDiff h φ).contDiffAt).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := x)) |>.eventually
        (j.filter_mono (nhds_le_nhdsSet (show x.1 ∈ Wᶜ from e)))] with y m
    simp [g, m]
  have gp : PeriodicFamily L g := fun t => by
    intro x
    change (1-J t)• _+J t • f (t, x+L) = _
    simp_rw [show f (t, x+L) = f (t, x) from F t x, show mollify f φ (t, x+L) = mollify f φ (t, x) from mollify.periodic F φ t x]; rfl
  have cost (x : ParameterPlane)(i : x ∈ S) : dist (f x) (g x) < min ε (a/3) := by
    rw [dist_eq_norm, show f x-g x = (1-J x.1) • (f x-mollify f φ x) from ?_, norm_smul]
    · obtain ⟨α, β⟩ := j₂ x.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by change 0 ≤ 1-J x.1; linarith)]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
      · linarith
      rw [← dist_eq_norm, dist_comm]; exact Z _ (lt_of_lt_of_le e (min_le_right ..)) _ i
    · change _-(_+_) = _; simp [sub_smul, smul_sub]; abel
  have localCone (x : ParameterPlane)(h : x ∈ S) :
      ∃ B : E →L[ℝ] ℝ, ∀a ∈ Metric.ball x d, ∀b ∈ Metric.ball x d, a.1 = b.1→ a.2 < b.2→ b.2-a.2 ≤
        B (g b)-B (g a) := by
    obtain ⟨B, D⟩ := ℰ x h
    refine ⟨B, fun a i b k r l => ?_⟩
    obtain ⟨R, Y⟩ := D a i b k r l; specialize Y φ (lt_of_lt_of_le e (min_le_left ..))
    change _ ≤ B ((1-J b.1) • _ + J b.1 • _) - B ((1-J a.1) • _ + J a.1 • _)
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, r]
    simp only [smul_eq_mul]
    obtain ⟨H, T⟩ := j₂ b.1; nlinarith
  refine ⟨g, contDiff_iff_contDiffAt.mpr gx, gp, ?_, ?_,
      fun t m => (injectiveWithinPeriod_iff_half l t (gp t)).2 ?_⟩
  · intro x e
    filter_upwards [(continuousAt_fst (p := x)).eventually (j'.filter_mono
          (nhds_le_nhdsSet e))] with y i
    simp [g, i]
  · rintro ⟨t, x⟩ n
    obtain ⟨m, b, _⟩ := existsUnique_add_zsmul_mem_Ico l x 0
    let r : ParameterPlane := (t, x+m • L)
    have R : r ∈ S := ⟨n, b.1, (b.2.trans_le (by linarith)).le⟩
    obtain ⟨B, M⟩ := localCone r R
    refine ⟨by simpa [r] using gp.positiveSlopeAt_add_zsmul (x := r) (⟨d, kd, B, M⟩ : PositiveSlopeAt g r) (-m), ?_⟩
    rw [← show f r = f (t, x) from F t |>.zsmul m x, ← show g r = g (t, x) from gp t |>.zsmul m x]
    exact lt_of_lt_of_le (cost _ R) (min_le_left ..)
  intro a' j b h w
  by_cases z : b < d
  · let u : ParameterPlane := (t, a'); have s : u ∈ S := ⟨m, j.1, j.2.trans (by linarith)⟩
    obtain ⟨B, s'⟩ := localCone u s
    have k : (t, a'+b) ∈ Metric.ball u d :=
      (show Prod.mk t (a'+b) ∈ Metric.ball (t,
            a')
          d from by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos h] using (show _ ∧ _ from And.intro kd z))
    intro p
    have w := s' (t, a') (mem_ball_self kd) (t, a'+b) k rfl (show a' < _ by simpa); rw [p, sub_self] at w; linarith
  intro p
  have k := cost (t, a') (show (t, a') ∈ S from ⟨m, j.1, j.2.trans (by linarith)⟩)
  have z' := cost (t, a'+b) (show (t, a'+b) ∈ S from ⟨m, by linarith[j.1], by linarith[j.2]⟩)
  have W := le_trans (c t m a' j b ⟨le_of_not_gt z, w⟩) (dist_triangle_right _ _ (g (t, a'+b)))
  rw [p] at k
  have L := min_le_right ε (a/3); linarith

omit [CompleteSpace E] in
lemma deriv_ne_zero {f : ParameterPlane→E} {x : ParameterPlane} (p : PositiveSlopeAt f x)
    (q : DifferentiableAt ℝ (fun t => f (x.1, t)) x.2) :
    deriv (fun t => f (x.1, t)) x.2 ≠ 0 := by
  obtain ⟨r, h, B, u⟩ := p
  intro v
  let g := fun t => B (f (x.1, t))
  have R : HasDerivAt g 0 x.2 := Eq.mp ?_ (B.hasFDerivAt.comp_hasDerivAt _ q.hasDerivAt)
  have d := (hasDerivAt_iff_tendsto_slope_left_right.mp R).2
  have s : ∀ᶠ t in 𝓝[>] x.2, 1 ≤ slope g x.2 t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show x.2 < x.2+r by linarith)),
        self_mem_nhdsWithin] with y m w
    have w : x.2 < y := w; change y < x.2+r at m
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr w), one_mul]
    exact u _ (mem_ball_self h) _ (show (x.1, y) ∈ Metric.ball x r from by simp [mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr w), h]; linarith) rfl w
  exact not_lt_of_ge (ge_of_tendsto d s) zero_lt_one
  congr 1; rw [v, map_zero]

end

end OAI.Analysis.PeriodicSmoothing

end

section

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter
noncomputable section
section
universe uE uF uG uM uN uP
variable (E : Type uE) (F : Type uF) (G : Type uG) (M : Type uM) (N : Type uN) (P : Type uP)
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P]

abbrev SmoothPartialEquiv := _root_.PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞

end

namespace PartialDiffeomorph
universe uE uF uG uM uN uP
variable (E : Type uE) (F : Type uF) (G : Type uG) (M : Type uM) (N : Type uN) (P : Type uP)
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P]

variable {M N P E F G}
variable (φ : SmoothPartialEquiv E F M N) (ψ : SmoothPartialEquiv F G N P)

@[simp] lemma symm_source : φ.symm.source = φ.target := rfl

@[simp] lemma symm_target : φ.symm.target = φ.source := rfl

@[simp] lemma trans_source : (φ.trans ψ).source = φ.source ∩ φ ⁻¹' ψ.source := rfl

@[simp] lemma trans_target : (φ.trans ψ).target = ψ.target ∩ ψ.symm ⁻¹' φ.target := rfl

@[simp] lemma trans_apply (x : M) : φ.trans ψ x = ψ (φ x) := rfl

@[simp] lemma trans_symm_apply (y : P) : (φ.trans ψ).symm y = φ.symm (ψ.symm y) := rfl

@[simp] lemma symm_symm : φ.symm.symm = φ := rfl

lemma continuousOn : ContinuousOn φ φ.source := φ.contMDiffOn.continuousOn

lemma mem_target {x : M} (hx : x ∈ φ.source) : φ x ∈ φ.target := φ.map_source hx

lemma mem_source {y : N} (hy : y ∈ φ.target) : φ.symm y ∈ φ.source := φ.map_target hy

lemma continuousAt {x : M} (hx : x ∈ φ.source) : ContinuousAt φ x :=
  (continuousOn φ).continuousAt (φ.open_source.mem_nhds hx)

lemma contMDiffAt {x : M} (hx : x ∈ φ.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ x :=
  φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)

lemma mdifferentiableAt {x : M} (hx : x ∈ φ.source) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ x :=
  (contMDiffAt φ hx).mdifferentiableAt (by simp)

@[simp] lemma symm_apply_apply {x : M} (hx : x ∈ φ.source) : φ.symm (φ x) = x := φ.left_inv hx

@[simp] lemma apply_symm_apply {y : N} (hy : y ∈ φ.target) : φ (φ.symm y) = y := φ.right_inv hy

lemma injOn_source : InjOn φ φ.source := φ.toPartialEquiv.injOn

lemma symm_comp_eventuallyEq_id {x : M} (hx : x ∈ φ.source) : φ.symm ∘ φ =ᶠ[𝓝 x] id :=
  Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx) fun _ hy => φ.left_inv hy

lemma comp_symm_eventuallyEq_id {y : N} (hy : y ∈ φ.target) : φ ∘ φ.symm =ᶠ[𝓝 y] id :=
  symm_comp_eventuallyEq_id φ.symm hy

lemma eventually_iff_comp {x : M} (hx : x ∈ φ.source) {R : N → Prop} :
    (∀ᶠ y in 𝓝 (φ x), R y) ↔ ∀ᶠ z in 𝓝 x, R (φ z) := by
  refine ⟨(continuousAt φ hx).eventually, fun h => ?_⟩
  have : ∀ᶠ y in 𝓝 (φ x), R (φ (φ.symm y)) :=
    (continuousAt φ.symm (mem_target φ hx)).eventually (by rwa [symm_apply_apply φ hx])
  filter_upwards [this, comp_symm_eventuallyEq_id φ (mem_target φ hx)] with z hz heq
  simpa only [show φ (φ.symm z) = z from heq] using hz

variable (E M)

def ofChartAt [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) : SmoothPartialEquiv E E M E where
  __ := (chartAt E x).toPartialEquiv
  open_source := (chartAt E x).open_source
  open_target := (chartAt E x).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

@[simp] lemma mem_ofChartAt_source [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) :
    x ∈ (ofChartAt E M x).source :=
  mem_chart_source E x

@[simp] lemma ofChartAt_apply [IsManifold 𝓘(ℝ, E) ∞ M] (x y : M) :
    ofChartAt E M x y = chartAt E x y := rfl

def refl : SmoothPartialEquiv E E M M :=
  (Diffeomorph.refl 𝓘(ℝ, E) M ∞).toPartialDiffeomorph

@[simp] lemma refl_apply (x : M) : refl E M x = x := rfl

@[simp] lemma refl_symm_apply (x : M) : (refl E M).symm x = x := rfl

@[simp] lemma refl_source : (refl E M).source = Set.univ := rfl

@[simp] lemma refl_target : (refl E M).target = Set.univ := rfl

variable {E M} (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)

@[simp] lemma ofDiffeomorph_source : f.toPartialDiffeomorph.source = Set.univ := rfl

@[simp] lemma ofDiffeomorph_target : f.toPartialDiffeomorph.target = Set.univ := rfl

@[simp] lemma ofDiffeomorph_symm_apply (x : N) : f.toPartialDiffeomorph.symm x = f.symm x := rfl

@[simp] lemma ofDiffeomorph_apply (x : M) : f.toPartialDiffeomorph x = f x := rfl

abbrev tangent (x : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x

lemma tangent_trans {x : M} (hx : x ∈ (φ.trans ψ).source) :
    tangent (φ.trans ψ) x = (tangent ψ (φ x)).comp (tangent φ x) := by
  obtain ⟨hx, hy⟩ := hx
  exact mfderiv_comp x (mdifferentiableAt ψ hy) (mdifferentiableAt φ hx)

lemma tangent_congr (φ' : SmoothPartialEquiv E F M N) {x : M} (h : (φ : M → N) =ᶠ[𝓝 x] φ') :
    tangent φ x = tangent φ' x := by
  exact h.mfderiv_eq

lemma tangent_symm_comp {x : M} (hx : x ∈ φ.source) :
    (tangent φ.symm (φ x)).comp (tangent φ x) = ContinuousLinearMap.id ℝ E := by
  rw [← tangent_trans φ φ.symm ⟨hx, mem_target φ hx⟩, tangent_congr _ (refl E M)
      (symm_comp_eventuallyEq_id φ hx)]
  exact mfderiv_id

lemma tangent_comp_symm {x : M} (hx : x ∈ φ.source) :
    (tangent φ x).comp (tangent φ.symm (φ x)) = ContinuousLinearMap.id ℝ F := by
  simpa only [symm_symm, symm_apply_apply φ hx] using tangent_symm_comp φ.symm (mem_target φ hx)

section Tangent
variable {x : M}

def tangentIso (hx : x ∈ φ.source) : E ≃L[ℝ] F where
  __ := tangent φ x
  invFun := tangent φ.symm (φ x)
  left_inv v := DFunLike.congr_fun (tangent_symm_comp φ hx) v
  right_inv v := DFunLike.congr_fun (tangent_comp_symm φ hx) v
  continuous_toFun := (tangent φ x).continuous
  continuous_invFun := (tangent φ.symm (φ x)).continuous

@[simp] lemma tangentIso_toContinuousLinearMap (hx : x ∈ φ.source) :
    (tangentIso φ hx).toContinuousLinearMap = tangent φ x := rfl

@[simp] lemma tangentIso_apply (hx : x ∈ φ.source) (v : E) :
    tangentIso φ hx v = tangent φ x v := rfl

end Tangent

lemma tangent_refl (x : M) : tangent (refl E M) x = ContinuousLinearMap.id ℝ E :=
  mfderiv_id

lemma isOpen_image {U : Set M} (hU : IsOpen U) (hs : U ⊆ φ.source) : IsOpen (φ '' U) := by
  exact φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hs

lemma isOpen_preimage_inter {V : Set N} (hV : IsOpen V) : IsOpen (φ.source ∩ (φ ⁻¹' V)) :=
  (continuousOn φ).isOpen_inter_preimage φ.open_source hV

variable (d : E ≃L[ℝ] F)

def ofLinearEquiv : SmoothPartialEquiv E F E F :=
  d.toDiffeomorph.toPartialDiffeomorph

@[simp] lemma ofLinearEquiv_apply (x : E) : ofLinearEquiv d x = d x := rfl

@[simp] lemma ofLinearEquiv_symm_apply (x : F) : (ofLinearEquiv d).symm x = d.symm x := rfl

@[simp] lemma ofLinearEquiv_source : (ofLinearEquiv d).source = Set.univ := rfl

@[simp] lemma ofLinearEquiv_target : (ofLinearEquiv d).target = Set.univ := rfl

@[simp] lemma tangent_ofLinearEquiv (x : E) :
    tangent (ofLinearEquiv d) x = d.toContinuousLinearMap := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) d x = _
  rw [mfderiv_eq_fderiv]
  exact d.hasFDerivAt.fderiv

def restrSource (U : Set M) (ho : IsOpen U) : SmoothPartialEquiv E F M N where
  __ := φ.toPartialEquiv.restr U
  open_source := φ.open_source.inter ho
  open_target := isOpen_preimage_inter φ.symm ho
  contMDiffOn_toFun := φ.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := φ.symm.contMDiffOn.mono inter_subset_left

variable (U : Set M) (ho : IsOpen U)

@[simp] lemma restrSource_source : (restrSource φ U ho).source = φ.source ∩ U := rfl

@[simp] lemma restrSource_target : (restrSource φ U ho).target = φ.target ∩ φ.symm ⁻¹' U := rfl

@[simp] lemma restrSource_apply (x : M) : restrSource φ U ho x = φ x := rfl

@[simp] lemma restrSource_symm_apply (x : N) : (restrSource φ U ho).symm x = φ.symm x := rfl

@[simp] lemma tangent_restrSource (x : M) : tangent (restrSource φ U ho) x = tangent φ x := rfl

end PartialDiffeomorph

end
end OAI.Geometry.Manifold

namespace PartialDiffeomorph

export OAI.Geometry.Manifold.PartialDiffeomorph
  (symm_source symm_target trans_source trans_target trans_apply trans_symm_apply symm_symm
   continuousOn mem_target mem_source continuousAt contMDiffAt mdifferentiableAt symm_apply_apply apply_symm_apply injOn_source
   symm_comp_eventuallyEq_id comp_symm_eventuallyEq_id eventually_iff_comp ofChartAt mem_ofChartAt_source ofChartAt_apply refl refl_apply
   refl_symm_apply refl_source refl_target ofDiffeomorph_source ofDiffeomorph_target ofDiffeomorph_symm_apply ofDiffeomorph_apply tangent
   tangent_trans tangent_congr tangent_symm_comp tangent_comp_symm tangentIso
   tangentIso_toContinuousLinearMap tangentIso_apply tangent_refl isOpen_image
   isOpen_preimage_inter ofLinearEquiv ofLinearEquiv_apply ofLinearEquiv_symm_apply ofLinearEquiv_source
   ofLinearEquiv_target tangent_ofLinearEquiv restrSource restrSource_source restrSource_target restrSource_apply
   restrSource_symm_apply tangent_restrSource)

end PartialDiffeomorph

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E : Type*} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

namespace PartialDiffeomorph

def restrOpen (Φ : _root_.PartialDiffeomorph I J M N ∞)
    (s : Set M) (hs : IsOpen s) : _root_.PartialDiffeomorph I J M N ∞ where
  __ := Φ.toOpenPartialHomeomorph.restrOpen s hs
  contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := Φ.symm.contMDiffOn.mono inter_subset_left

end PartialDiffeomorph

namespace IsLocalDiffeomorphAt

theorem exists_source_subset {f : M → N} {x} (h : _root_.IsLocalDiffeomorphAt I J ∞ f x)
    {s : Set M} (u : s ∈ 𝓝 x) :
    ∃ Φ : _root_.PartialDiffeomorph I J M N ∞,
      x ∈ Φ.source ∧ EqOn f Φ Φ.source ∧ Φ.source ⊆ s :=
  let ⟨a, b, e⟩ := h
  ⟨restrOpen a (interior s) isOpen_interior, ⟨b, mem_interior_iff_mem_nhds.mpr u⟩,
    fun _ y => e y.1, fun _ y => interior_subset y.2⟩

lemma congr {f g : M → N} {x} (h : _root_.IsLocalDiffeomorphAt I J ∞ f x)
    (e : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J ∞ g x :=
  let ⟨Φ,i,a,b⟩ := exists_source_subset h (show {y | g y = f y} ∈ 𝓝 x from e)
  ⟨Φ, i, fun _ t => (show _ = _ from b t).trans (a t)⟩

lemma eventually {f : M → N} {x} (h : _root_.IsLocalDiffeomorphAt I J ∞ f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt I J ∞ f y :=
  let ⟨Φ, i, t⟩ := h
  Eventually.mono (eventually_mem_set.mpr (Φ.open_source.mem_nhds i)) fun _ u => ⟨_, u, t⟩

end IsLocalDiffeomorphAt

end

end OAI.Geometry.Manifold

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

theorem isLocalDiffeomorphAt_of_invertible_fderiv [CompleteSpace E] {f : E → F} {x : E}
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) (p : (fderiv ℝ f x).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  obtain ⟨d, hd⟩ := p
  have ht : ContDiffAt ℝ ∞ f x := mem_of_mem_nhds hs
  have hp : HasFDerivAt f (d : E →L[ℝ] F) x := hd.symm ▸ (ht.differentiableAt (by simp)).hasFDerivAt
  let e := ht.toOpenPartialHomeomorph f hp (by simp)
  have he : x ∈ e.source := ht.mem_toOpenPartialHomeomorph_source hp _
  have hf : (e : E → F) = f := rfl
  have h : ∀ᶠ z in 𝓝 x, (fderiv ℝ f z).IsInvertible := by
    apply (ht.continuousAt_fderiv _).eventually
    · rw [← hd]
      exact d.nhds
    · simp
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hs h)
  let Φ : SmoothPartialEquiv E F E F := {
    __ := e.toPartialEquiv.restr U
    open_source := e.open_source.inter ho
    open_target := e.isOpen_inter_preimage_symm ho
    contMDiffOn_toFun := fun y hy => by
      have h : ContDiffAt ℝ ∞ f y := (hU hy.2).1
      change ContMDiffWithinAt _ _ _ (e : E → F) _ _
      rw [hf]; exact h.contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := fun y hy => by
      obtain ⟨hs, L, hL⟩ := hU hy.2
      change ContDiffAt ℝ ∞ f (e.symm y) at hs
      have hq := hs.differentiableAt (by simp)
      have hl : HasFDerivAt e (L : E →L[ℝ] F) (e.symm y) := by
        rw [hf, hL]; exact hq.hasFDerivAt
      rw [← hf] at hs
      exact (e.contDiffAt_symm hy.1 hl hs).contMDiffAt.contMDiffWithinAt }
  exact ⟨Φ, ⟨he, hx⟩, fun _ _ => rfl⟩

end

end OAI.Geometry.Manifold

namespace OAI.Geometry.Manifold.LocalDiffeomorphism

open Filter Set _root_.Topology Function
open scoped Function ContDiff _root_.Topology _root_.Manifold
noncomputable section

variable {E : Type*} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

private theorem isOpenMap_domRestrict {U : Set M} (open_U : IsOpen U) (f : M → N)
   (ld : IsLocalDiffeomorphOn I J ∞ f U) : IsOpenMap (U.domRestrict f) := by
 intro D h
 refine isOpen_iff_mem_nhds.mpr ?_
 rintro y ⟨⟨x, Hx⟩, Dx, rfl⟩
 obtain ⟨Φ, H, L, K⟩ :=
   IsLocalDiffeomorphAt.exists_source_subset (ld ⟨x, Hx⟩) (u :=
       (open_U.isOpenMap_subtype_val D h).mem_nhds (Set.mem_image_of_mem _ Dx))
 let I := Φ.toOpenPartialHomeomorph
 have im : I '' Φ.source ∈ 𝓝 (f x) := by
   rw [L H]; change I '' I.source ∈ 𝓝 (I x)
   rw [I.image_source_eq_target]; exact I.open_target.mem_nhds (I.map_source H)
 change U.domRestrict f '' D ∈ 𝓝 (f x)
 refine mem_of_superset im ?_
 rintro _ ⟨z, hz, rfl⟩
 obtain ⟨w, dw, rfl'⟩ := K hz
 exact ⟨w, dw, (congrArg f rfl').trans (L hz)⟩

lemma exists_partialDiffeomorph_of_isOpen [Nonempty M] {U : Set M} (open_U : IsOpen U) (f : M → N)
   (ld : IsLocalDiffeomorphOn I J ∞ f U) (inj : InjOn f U) :
   ∃ Φ : PartialDiffeomorph I J M N ∞, Φ.source = U ∧ (Φ : M → N) = f := by
 let φ :=
   OpenPartialHomeomorph.ofContinuousOpenRestrict inj.toPartialEquiv ld.contMDiffOn.continuousOn
     (isOpenMap_domRestrict open_U f ld) open_U
 have B : (φ : M → N) = f := rfl
 have inv : ContMDiffOn J I ∞ φ.symm φ.target := by
   intro y hy
   let x := φ.symm y
   have H : x ∈ U := φ.map_target hy
   have eq : f x = y := φ.right_inv hy
   obtain ⟨ψ, b, c, d⟩ := IsLocalDiffeomorphAt.exists_source_subset (ld ⟨x, H⟩) (open_U.mem_nhds H)
   let E := ψ.toOpenPartialHomeomorph
   have ey : E x = y := (c b).symm.trans eq
   have eyT : y ∈ E.target := ey ▸ E.map_source b
   have G : (φ.symm : N→M) =ᶠ[𝓝 y] E.symm := by
     filter_upwards [E.open_target.mem_nhds eyT, φ.open_target.mem_nhds hy] with z hz iz
     apply inj (φ.map_target iz) (d (E.map_target hz))
     exact (φ.right_inv iz).trans ((c (E.map_target hz)).trans (E.right_inv hz)).symm
   exact ((ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds eyT)).congr_of_eventuallyEq
       G).contMDiffWithinAt
 refine ⟨{φ with
         contMDiffOn_toFun := ld.contMDiffOn
         contMDiffOn_invFun := inv}, rfl, rfl⟩

lemma exists_partialDiffeomorph_of_isCompact [Nonempty M] [T2Space N] {U : Set M} (K : IsCompact U)
    (f : M → N)
   (ld : IsLocalDiffeomorphOn I J ∞ f U) (inj : InjOn f U) :
   ∃ Φ : PartialDiffeomorph I J M N ∞, U ⊆ Φ.source ∧ (Φ : M → N) = f := by
 have loc (x : M) (hx : x ∈ U) : ∃ u ∈ 𝓝 x, InjOn f u := by
   obtain ⟨e, H, K⟩ := ld ⟨x, by assumption⟩
   exact ⟨_, e.open_source.mem_nhds H, e.toPartialEquiv.injOn.congr K.symm⟩
 obtain ⟨t, ot, s, p⟩ := inj.exists_isOpen_superset K
     (fun x hx => (ld ⟨x, hx⟩).contMDiffAt.continuousAt) loc
 let d : Set M := {x | _root_.IsLocalDiffeomorphAt I J ∞ f x }
 have od : IsOpen d := isOpen_iff_mem_nhds.mpr fun x hx => IsLocalDiffeomorphAt.eventually hx
 obtain ⟨Φ, e, h⟩ :=
   exists_partialDiffeomorph_of_isOpen (I := I) (J := J) (ot.inter od) f (fun z => z.prop.2)
     (p.mono inter_subset_left)
 refine ⟨Φ, e ▸ subset_inter s (fun x hx => ld ⟨x, hx⟩), h⟩

end

end OAI.Geometry.Manifold.LocalDiffeomorphism

namespace OAI.Geometry.Manifold.EmbeddingChart

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
variable {f : M → N} {U K : Set M} {x : M}

variable [T2Space N]

end

end OAI.Geometry.Manifold.EmbeddingChart

end

section

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

lemma invertible_of_embeddings {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (h : Function.Injective L)
    (j : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    L.IsInvertible := by
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ F
  have k : (LinearMap.range L.toLinearMap) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((LinearEquiv.ofInjective L.toLinearMap h).finrank_eq.symm.trans
        (le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) h) j))
  exact ⟨_, ContinuousLinearEquiv.coe_ofBijective L (LinearMap.ker_eq_bot.mpr h) k⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem partial_identity
    {f : ℝ × E → E} {t : ℝ} {x : E}
    (h : DifferentiableAt ℝ f (t, x))
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    (fderiv ℝ (fun y => (y.1, f y)) (t, x)).IsInvertible := by
  let L := fderiv ℝ f (t, x)
  have q : ∀ e : E, L (0, e) = e := by
    have e := h.hasFDerivAt.comp x (f := fun w => (t, w))
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    have a := e.unique ((hasFDerivAt_id x).congr_of_eventuallyEq d)
    exact fun e => DFunLike.congr_fun a e
  erw [((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.prodMk h.hasFDerivAt).fderiv]
  refine invertible_of_embeddings _ ?_ le_rfl
  intro p s h
  have a : p.1 = s.1 := by
    have hh := congrArg Prod.fst h; exact hh
  have b : L p = L s := congrArg Prod.snd h
  have g : p - s = (0, p.2 - s.2) := Prod.ext (sub_eq_zero.mpr a) rfl
  exact Prod.ext a (sub_eq_zero.mp <| by rw [← q (p.2-s.2), ← g,map_sub,b,sub_self])

abbrev TimeProductModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def timedChart (a : Manifold.SmoothPartialEquiv E E M E) :
    PartialDiffeomorph (TimeProductModel E) 𝓘(ℝ, ℝ × E) (ℝ × M) (ℝ × E) ∞ where
  __ := (OpenPartialHomeomorph.refl ℝ).prod a.toOpenPartialHomeomorph
  contMDiffOn_toFun {p} h := ((contMDiff_fst.contMDiffAt (x := p)).prodMk_space
    ((a.contMDiffAt h.2).comp p contMDiff_snd.contMDiffAt)).contMDiffWithinAt
  contMDiffOn_invFun {p} h := ((contDiff_fst.contMDiff.contMDiffAt (x := p)).prodMk
    ((a.symm.contMDiffAt h.2).comp p contDiff_snd.contMDiff.contMDiffAt)).contMDiffWithinAt

variable [IsManifold 𝓘(ℝ, E) ∞ M]

lemma timed_local {f : ℝ × M → M} {t : ℝ} {x : M}
    (h : ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (fun y => (y.1, f y))
      (t, x) := by
  let a := ofChartAt E M x
  have i : x ∈ a.source := mem_ofChartAt_source ..
  let g : ℝ × E → E := fun p => a (f (p.1, a.symm p.2))
  have iy := a.mem_target i
  let y₀ := (t, a x)
  have n : f (t, x) ∈ a.source := d.self_of_nhds.symm ▸ i
  have θ : Tendsto (fun p : ℝ × E => (p.1, a.symm p.2)) (𝓝 y₀) (𝓝 (t, x)) := by
    have v : ContinuousAt _ y₀ :=
      continuousAt_fst.prodMk ((a.symm.continuousAt iy).comp (x := y₀)
          (f := Prod.snd) continuousAt_snd)
    simpa [ContinuousAt, y₀, i, Function.comp] using v
  have u : ∀ᶠ p in 𝓝 y₀, ContDiffAt ℝ ∞ g p := by
    have e := h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds n)
    filter_upwards [continuousAt_snd (p := y₀) |>.eventually (a.open_target.mem_nhds iy),
      θ.eventually h, θ.eventually e] with p v z w
    have q := (a.contMDiffAt (x := f (p.1, a.symm p.2)) w).comp _ z
    exact (q.comp₂ contDiff_fst.contMDiff.contMDiffAt
      ((a.symm.contMDiffAt v).comp p contDiff_snd.contMDiff.contMDiffAt)).contDiffAt
  have l : ∀ᶠ w in 𝓝 (a x), g (t, w) = w := by
    have e := (a.symm.continuousAt iy).eventually (a.symm_apply_apply i |>.symm ▸ d)
    filter_upwards [e, a.open_target.mem_nhds iy] with w v m
    exact (congrArg a v).trans (a.apply_symm_apply m)
  let := FiniteDimensional.complete ℝ E
  let k := fun p : ℝ × E => (p.1, g p)
  have b : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ k y₀ :=
    Manifold.isLocalDiffeomorphAt_of_invertible_fderiv (u.mono (fun _ v => contDiffAt_fst.prodMk v))
      (partial_identity (u.self_of_nhds.differentiableAt (by simp)) l)
  let A := timedChart a
  have j := A.isLocalDiffeomorphAt _ _ _ (x := (t, x)) ⟨trivial, i⟩
  have e := A.symm.isLocalDiffeomorphAt _ _ _ (x := k y₀)
    (show k y₀ ∈ _ from ⟨trivial, show g (t, a x) ∈ a.target by rw [l.self_of_nhds]; exact iy⟩)
  apply Manifold.IsLocalDiffeomorphAt.congr ((j.comp _ _ b).comp _ _ e)
  filter_upwards [continuousAt_snd (p := (t, x)) |>.eventually (a.open_source.mem_nhds i),
    h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds n)] with y v z
  show (y.1, f y) = (y.1, a.symm (a (f (y.1, a.symm (a y.2)))))
  rw [a.symm_apply_apply v]
  exact Prod.ext rfl (a.symm_apply_apply z).symm

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

structure FamilyInverse (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M]
    (f g : ℝ × M → M) (t : ℝ) : Prop where
  gf : ∀ x, g (t, f (t, x)) = x
  fg : ∀ x, f (t, g (t, x)) = x
  smooth : ∀ x : M, ContMDiffAt (TimeProductModel E) 𝓘(ℝ, E) ∞ f (t, x)
  inverse_smooth : ∀ x : M, ContMDiffAt (TimeProductModel E) 𝓘(ℝ, E) ∞ g (t, x)

namespace FamilyInverse

variable {t : ℝ} {f : ℝ × M → M}

def preserveTime (f : ℝ × M → M) : ℝ × M → ℝ × M := fun y => (y.1, f y)

lemma smooth_inverse {g : ℝ × M → M} {s : ℝ} {x}
    (e : ∀ᶠ p in 𝓝 (s, x), g (p.1, f p) = p.2)
    (h : IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f) (s, x)) :
    ContMDiffAt (TimeProductModel E) 𝓘(ℝ, E) ∞ g (preserveTime f (s, x)) := by
  apply (contMDiff_snd.contMDiffAt.comp _ h.localInverse_contMDiffAt).congr_of_eventuallyEq
  have v : h.localInverse (preserveTime f (s, x)) = (s, x) :=
    h.localInverse_left_inv h.localInverse_mem_target
  filter_upwards [h.localInverse_contMDiffAt.continuousAt.eventually
      (by rw [v]; exact e : ∀ᶠ p in 𝓝 _, g (p.1, f p) = p.2),
    h.localInverse_eventuallyEq_right] with p a b
  exact (congrArg g (show preserveTime f (h.localInverse p) = p from b)).symm.trans a

end FamilyInverse

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

lemma tube_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y}
    (m : IsCompact K)
    {x : X} {p : X × Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ b in 𝓝 (x, y), p b) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ K, p (a, y) := by
  have g : {x} ×ˢ K ⊆ interior {b | p b} := by
    rintro ⟨a, y⟩ ⟨e, b⟩
    cases show a = x from e
    exact mem_interior_iff_mem_nhds.mpr (h y b)
  obtain ⟨U, V, e, _, u, v, k⟩ :=
    generalized_tube_lemma isCompact_singleton m isOpen_interior g
  filter_upwards [e.mem_nhds (u rfl)] with a ha y hy
  exact interior_subset (k (show (a, y) ∈ _ from ⟨ha, v hy⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace FamilyInverse

variable {t : ℝ} {f : ℝ × M → M}

private lemma inj_compact [T2Space M] {K : Set M} (m : IsCompact K)
    (h : ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, InjOn (fun x => f (s, x)) K := by
  suffices ∀ᶠ s in 𝓝 t, ∀ z ∈ (K ×ˢ K), f (s, z.1) = f (s, z.2) → z.1 = z.2 from
    this.mono fun s w x k y j v => w (x, y) ⟨k, j⟩ v
  let a := fun z : ℝ × M × M => (z.1, z.2.1)
  let b := fun z : ℝ × M × M => (z.1, z.2.2)
  have q : Continuous a := continuous_fst.prodMk continuous_snd.fst
  have r : Continuous b := continuous_fst.prodMk continuous_snd.snd
  apply tube_compact (m.prod m) (p := fun z => f (a z) = f (b z) → z.2.1 = z.2.2)
  rintro ⟨x, y⟩ _
  have l : ContinuousAt a (t, x, y) := q.continuousAt
  have j : ContinuousAt b (t, x, y) := r.continuousAt
  by_cases k : x = y
  · obtain ⟨Φ, i, u⟩ := h x
    have o : Φ.source ∈ 𝓝 (t, x) := Φ.open_source.mem_nhds i
    have n : Φ.source ∈ 𝓝 (b (t,x,y)) := by subst y; exact o
    filter_upwards [l.eventually o, j.eventually n] with z m v w
    have g := Φ.toPartialEquiv.injOn m v <|
      (u m).symm.trans ((show preserveTime f (a z) = preserveTime f (b z) from Prod.ext rfl w).trans (u v))
    have e := congrArg Prod.snd g
    exact e
  have g : ContinuousAt (preserveTime f ∘ a) (t, x, y) :=
    ContinuousAt.comp (g := preserveTime f) (f := a) (x := (t, x, y)) (h x).contMDiffAt.continuousAt l
  have u : ContinuousAt (preserveTime f ∘ b) (t, x, y) :=
    ContinuousAt.comp (g := preserveTime f) (f := b) (x := (t, x, y)) (h y).contMDiffAt.continuousAt j
  have v : ∀ᶠ z in 𝓝 (t, x, y), f (a z) ≠ f (b z) :=
    (g.snd.prodMk u.snd).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by
      show f (t, x) ≠ f (t, y)
      rwa [d, d]))
  exact v.mono fun _ hv w => (hv w).elim

private lemma onto_compact {K : Set M} (m : IsCompact K)
    (h : ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ∃ y, f (s, y) = x := by
  apply tube_compact m (p := fun z => ∃ x, f (z.1, x) = z.2)
  intro x _
  have n : preserveTime f (t, x) = (t, x) := Prod.ext rfl (d x)
  rw [← n]
  filter_upwards [(h x).localInverse_open_source.mem_nhds
    (h x).localInverse_mem_source] with z w
  let y := (h x).localInverse z
  use y.2
  have g : preserveTime f y = z := (h x).localInverse_right_inv w
  nth_rewrite 1 [← show y.1 = z.1 by have e := congrArg Prod.fst g; exact e]
  exact congrArg Prod.snd g

theorem exists_compact_family [FiniteDimensional ℝ E] [T2Space M] [WeaklyLocallyCompactSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {K : Set M} (k : IsCompact K)
    (p : ∀ x ∉ K, ∀ s, f (s, x) = x)
    (h : ∀ x, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ x, f (t, x) = x) :
    ∃ g, (∀ x ∉ K, ∀ s, g (s, x) = x) ∧ ∀ᶠ s in 𝓝 t, FamilyInverse E f g s := by
  have l :
      ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f)
        (t, x) :=
    fun x => timed_local (h x) (Eventually.of_forall d)
  obtain ⟨L, u, w⟩ := exists_compact_superset k
  have e : ∀ᶠ s in 𝓝 t, MapsTo (fun x => f (s, x)) K L := by
    apply tube_compact k (p := fun z => f z ∈ L)
    intro x m
    filter_upwards [(h x).self_of_nhds.continuousAt.eventually (isOpen_interior.mem_nhds
      ((d x).symm ▸ w m : f (t, x) ∈ interior L))] with y hy using interior_subset hy
  have n := w.trans interior_subset
  classical
  let g : ℝ × M → M :=
    fun q => if q.2 ∉ K then q.2 else if m : ∃ y, f (q.1, y) = q.2 then m.choose else q.2
  have a (x) (hx : x ∉ K) (s : ℝ) : g (s, x) = x := if_pos hx
  have b : ∀ᶠ s in 𝓝 t, Injective (fun x => f (s, x)) := by
    filter_upwards [e, inj_compact u l d] with s m g x y z
    change f (s, x) = f (s, y) at z
    by_cases u : x ∈ K
    · by_cases k' : y ∈ L; exact g (n u) k' z
      rw [p y (fun i => k' (n i)) s] at z; exact False.elim (k' (z ▸ m u))
    by_cases r : y ∈ K
    · rw [p x u] at z
      exact g (z.symm ▸ m r) (n r) ((p x u _).trans z)
    rw [p _ u, p _ r] at z; exact z
  have c : ∀ᶠ s in 𝓝 t, Surjective (fun x => f (s, x)) := by
    filter_upwards [onto_compact k l d] with s m y
    by_cases q : y ∈ K; exact m y q
    exact ⟨y, p y q s⟩
  have gf : ∀ᶠ s in 𝓝 t, ∀ x, g (s, f (s, x)) = x := by
    filter_upwards [b] with s b x
    by_cases m : f (s, x) ∈ K
    · let i : ∃ y, f (s, y) = f (s, x) := ⟨_, rfl⟩
      exact (if_neg (not_not.mpr m)).trans ((dif_pos i).trans (b i.choose_spec))
    rw [a _ m]; exact b (p _ m s)
  have r :
      ∀ᶠ s in 𝓝 t, ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞
        (preserveTime f) (s, x) := by
    filter_upwards [tube_compact k (p := IsLocalDiffeomorphAt _ _ _ _)
        (fun y _ => Manifold.IsLocalDiffeomorphAt.eventually (l y))] with s q x
    by_cases m : x ∈ K; exact q x m
    apply Manifold.IsLocalDiffeomorphAt.congr
      (((Diffeomorph.refl (TimeProductModel E) (ℝ × M) ∞).isLocalDiffeomorph (s, x)))
    filter_upwards [continuousAt_snd (p := (s, x)) |>.eventually
        (k.isClosed.isOpen_compl.mem_nhds m)] with y v
    exact Prod.ext rfl (p _ v _)
  refine ⟨g, a, ?_⟩
  filter_upwards [r, gf.eventually_nhds, c] with s hs u v
  refine ⟨u.self_of_nhds, ?_, fun y => (hs y).contMDiffAt.snd, ?_⟩
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e, u.self_of_nhds]
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e]; apply smooth_inverse _ (hs x)
    filter_upwards [(continuousAt_fst (p := (s, x))).eventually u] with z a
    exact a _

end FamilyInverse

end

end OAI.Geometry.Skein.SeparatingCut

end

section

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem partial_identity
    {f : B × E → E} {t : B} {x : E}
    (h : DifferentiableAt ℝ f (t, x))
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    (fderiv ℝ (fun y => (y.1, f y)) (t, x)).IsInvertible := by
  let L := fderiv ℝ f (t, x)
  have q : ∀ e : E, L (0, e) = e := by
    have e := h.hasFDerivAt.comp x (f := fun w => (t, w))
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    have a := e.unique ((hasFDerivAt_id x).congr_of_eventuallyEq d)
    exact fun e => DFunLike.congr_fun a e
  erw [((ContinuousLinearMap.fst ℝ B E).hasFDerivAt.prodMk h.hasFDerivAt).fderiv]
  refine invertible_of_embeddings _ ?_ le_rfl
  intro p s h
  have a : p.1 = s.1 := by
    have hh := congrArg Prod.fst h; exact hh
  have b : L p = L s := congrArg Prod.snd h
  have g : p - s = (0, p.2 - s.2) := Prod.ext (sub_eq_zero.mpr a) rfl
  exact Prod.ext a (sub_eq_zero.mp <| by rw [← q (p.2-s.2), ← g,map_sub,b,sub_self])

abbrev ProductModel (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (𝓘(ℝ, B).prod 𝓘(ℝ, E))

def timedChart (a : SmoothPartialEquiv E E M E) :
    _root_.PartialDiffeomorph (ProductModel B E) 𝓘(ℝ, B × E) (B × M) (B × E) ∞ where
  __ := (OpenPartialHomeomorph.refl B).prod a.toOpenPartialHomeomorph
  contMDiffOn_toFun {p} h := ((contMDiff_fst.contMDiffAt (x := p)).prodMk_space
    ((a.contMDiffAt h.2).comp p contMDiff_snd.contMDiffAt)).contMDiffWithinAt
  contMDiffOn_invFun {p} h := ((contDiff_fst.contMDiff.contMDiffAt (x := p)).prodMk
    ((a.symm.contMDiffAt h.2).comp p contDiff_snd.contMDiff.contMDiffAt)).contMDiffWithinAt

section Local
variable [IsManifold 𝓘(ℝ, E) ∞ M]

lemma local_product_diffeomorph {f : B × M → M} {t : B} {x : M}
    (h : ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (fun y => (y.1, f y)) (t, x) := by
  let a := ofChartAt E M x
  have i : x ∈ a.source := mem_ofChartAt_source ..
  let g : B × E → E := fun p => a (f (p.1, a.symm p.2))
  have iy := a.mem_target i
  let y₀ := (t, a x)
  have n : f (t, x) ∈ a.source := d.self_of_nhds.symm ▸ i
  have θ : Tendsto (fun p : B × E => (p.1, a.symm p.2)) (𝓝 y₀) (𝓝 (t, x)) := by
    have v : ContinuousAt _ y₀ :=
      continuousAt_fst.prodMk ((a.symm.continuousAt iy).comp (x := y₀)
          (f := Prod.snd) continuousAt_snd)
    simpa [ContinuousAt, y₀, i, Function.comp] using v
  have u : ∀ᶠ p in 𝓝 y₀, ContDiffAt ℝ ∞ g p := by
    have e := h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds n)
    filter_upwards [continuousAt_snd (p := y₀) |>.eventually (a.open_target.mem_nhds iy),
      θ.eventually h, θ.eventually e] with p v z w
    have q := (a.contMDiffAt (x := f (p.1, a.symm p.2)) w).comp _ z
    exact (q.comp₂ contDiff_fst.contMDiff.contMDiffAt
      ((a.symm.contMDiffAt v).comp p contDiff_snd.contMDiff.contMDiffAt)).contDiffAt
  have l : ∀ᶠ w in 𝓝 (a x), g (t, w) = w := by
    have e := (a.symm.continuousAt iy).eventually (a.symm_apply_apply i |>.symm ▸ d)
    filter_upwards [e, a.open_target.mem_nhds iy] with w v m
    exact (congrArg a v).trans (a.apply_symm_apply m)
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ B
  let k := fun p : B × E => (p.1, g p)
  have b : IsLocalDiffeomorphAt 𝓘(ℝ, B × E) 𝓘(ℝ, B × E) ∞ k y₀ :=
    isLocalDiffeomorphAt_of_invertible_fderiv (u.mono (fun _ v => contDiffAt_fst.prodMk v))
      (IsotopyExtension.partial_identity (u.self_of_nhds.differentiableAt (by simp)) l)
  let A := IsotopyExtension.timedChart (B := B) a
  have j := A.isLocalDiffeomorphAt _ _ _ (x := (t, x)) ⟨trivial, i⟩
  have e := A.symm.isLocalDiffeomorphAt _ _ _ (x := k y₀)
    (show k y₀ ∈ _ from ⟨trivial, show g (t, a x) ∈ a.target by rw [l.self_of_nhds]; exact iy⟩)
  apply IsLocalDiffeomorphAt.congr ((j.comp _ _ b).comp _ _ e)
  filter_upwards [continuousAt_snd (p := (t, x)) |>.eventually (a.open_source.mem_nhds i),
    h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds n)] with y v z
  show (y.1, f y) = (y.1, a.symm (a (f (y.1, a.symm (a y.2)))))
  rw [a.symm_apply_apply v]
  exact Prod.ext rfl (a.symm_apply_apply z).symm

end Local

structure InverseFamilyAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M]
    (f g : B × M → M) (t : B) : Prop where
  left_inv : ∀ x, g (t, f (t, x)) = x
  right_inv : ∀ x, f (t, g (t, x)) = x
  smooth : ∀ x : M, ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ f (t, x)
  smooth_inv : ∀ x : M, ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ g (t, x)

namespace InverseFamilyAt

variable {t : B} {f : B × M → M}

def withParameter (f : B × M → M) : B × M → B × M := fun y => (y.1, f y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
lemma smooth_inverse {g : B × M → M} {s : B} {x}
    (e : ∀ᶠ p in 𝓝 (s, x), g (p.1, f p) = p.2)
    (h : _root_.IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f)
        (s, x)) :
    ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ g (withParameter f (s, x)) := by
  apply (contMDiff_snd.contMDiffAt.comp _ h.localInverse_contMDiffAt).congr_of_eventuallyEq
  have v : h.localInverse (withParameter f (s, x)) = (s, x) :=
    h.localInverse_left_inv h.localInverse_mem_target
  filter_upwards [h.localInverse_contMDiffAt.continuousAt.eventually
      (by rw [v]; exact e : ∀ᶠ p in 𝓝 _, g (p.1, f p) = p.2),
    h.localInverse_eventuallyEq_right] with p a b
  exact (congrArg g (show withParameter f (h.localInverse p) = p from b)).symm.trans a

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
private lemma inj_compact [T2Space M] {K : Set M} (m : IsCompact K)
    (h : ∀ x, _root_.IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, InjOn (fun x => f (s, x)) K := by
  suffices ∀ᶠ s in 𝓝 t, ∀ z ∈ (K ×ˢ K), f (s, z.1) = f (s, z.2) → z.1 = z.2 from
    this.mono fun s w x k y j v => w (x, y) ⟨k, j⟩ v
  let a := fun z : B × M × M => (z.1, z.2.1)
  let b := fun z : B × M × M => (z.1, z.2.2)
  have q : Continuous a := continuous_fst.prodMk continuous_snd.fst
  have r : Continuous b := continuous_fst.prodMk continuous_snd.snd
  apply tube_compact (m.prod m) (p := fun z => f (a z) = f (b z) → z.2.1 = z.2.2)
  rintro ⟨x, y⟩ _
  have l : ContinuousAt a (t, x, y) := q.continuousAt
  have j : ContinuousAt b (t, x, y) := r.continuousAt
  by_cases k : x = y
  · obtain ⟨Φ, i, u⟩ := h x
    have o : Φ.source ∈ 𝓝 (t, x) := Φ.open_source.mem_nhds i
    have n : Φ.source ∈ 𝓝 (b (t,x,y)) := by subst y; exact o
    filter_upwards [l.eventually o, j.eventually n] with z m v w
    have g := Φ.toPartialEquiv.injOn m v <|
      (u m).symm.trans ((show withParameter f (a z) = withParameter f (b z) from Prod.ext rfl w).trans (u v))
    have e := congrArg Prod.snd g
    exact e
  have g : ContinuousAt (withParameter f ∘ a) (t, x, y) :=
    ContinuousAt.comp (g := withParameter f) (f := a) (x := (t, x, y)) (h x).contMDiffAt.continuousAt l
  have u : ContinuousAt (withParameter f ∘ b) (t, x, y) :=
    ContinuousAt.comp (g := withParameter f) (f := b) (x := (t, x, y)) (h y).contMDiffAt.continuousAt j
  have v : ∀ᶠ z in 𝓝 (t, x, y), f (a z) ≠ f (b z) :=
    (g.snd.prodMk u.snd).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by
      show f (t, x) ≠ f (t, y)
      rwa [d, d]))
  exact v.mono fun _ hv w => (hv w).elim

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
private lemma onto_compact {K : Set M} (m : IsCompact K)
    (h : ∀ x, _root_.IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ∃ y, f (s, y) = x := by
  apply tube_compact m (p := fun z => ∃ x, f (z.1, x) = z.2)
  intro x _
  have n : withParameter f (t, x) = (t, x) := Prod.ext rfl (d x)
  rw [← n]
  filter_upwards [(h x).localInverse_open_source.mem_nhds
    (h x).localInverse_mem_source] with z w
  let y := (h x).localInverse z
  use y.2
  have g : withParameter f y = z := (h x).localInverse_right_inv w
  nth_rewrite 1 [← show y.1 = z.1 by have e := congrArg Prod.fst g; exact e]
  exact congrArg Prod.snd g

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem around_compact  [T2Space M] [WeaklyLocallyCompactSpace M]
     {K : Set M} (k : IsCompact K)
    (p : ∀ x ∉ K, ∀ s, f (s, x) = x)
    (h : ∀ x, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ x, f (t, x) = x) :
    ∃ g, (∀ x ∉ K, ∀ s, g (s, x) = x) ∧ ∀ᶠ s in 𝓝 t, InverseFamilyAt E f g s := by
  have l :
      ∀ x, IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f) (t, x) :=
    fun x => local_product_diffeomorph (h x) (Eventually.of_forall d)
  obtain ⟨L, u, w⟩ := exists_compact_superset k
  have e : ∀ᶠ s in 𝓝 t, MapsTo (fun x => f (s, x)) K L := by
    apply tube_compact k (p := fun z => f z ∈ L)
    intro x m
    filter_upwards [(h x).self_of_nhds.continuousAt.eventually (isOpen_interior.mem_nhds
      ((d x).symm ▸ w m : f (t, x) ∈ interior L))] with y hy using interior_subset hy
  have n := w.trans interior_subset
  classical
  let g : B × M → M :=
    fun q => if q.2 ∉ K then q.2 else if m : ∃ y, f (q.1, y) = q.2 then m.choose else q.2
  have a (x) (hx : x ∉ K) (s : B) : g (s, x) = x := if_pos hx
  have b : ∀ᶠ s in 𝓝 t, Injective (fun x => f (s, x)) := by
    filter_upwards [e, inj_compact u l d] with s m g x y z
    change f (s, x) = f (s, y) at z
    by_cases u : x ∈ K
    · by_cases k' : y ∈ L; exact g (n u) k' z
      rw [p y (fun i => k' (n i)) s] at z; exact False.elim (k' (z ▸ m u))
    by_cases r : y ∈ K
    · rw [p x u] at z
      exact g (z.symm ▸ m r) (n r) ((p x u _).trans z)
    rw [p _ u, p _ r] at z; exact z
  have c : ∀ᶠ s in 𝓝 t, Surjective (fun x => f (s, x)) := by
    filter_upwards [onto_compact k l d] with s m y
    by_cases q : y ∈ K; exact m y q
    exact ⟨y, p y q s⟩
  have gf : ∀ᶠ s in 𝓝 t, ∀ x, g (s, f (s, x)) = x := by
    filter_upwards [b] with s b x
    by_cases m : f (s, x) ∈ K
    · let i : ∃ y, f (s, y) = f (s, x) := ⟨_, rfl⟩
      exact (if_neg (not_not.mpr m)).trans ((dif_pos i).trans (b i.choose_spec))
    rw [a _ m]; exact b (p _ m s)
  have r :
      ∀ᶠ s in 𝓝 t, ∀ x, IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞
        (withParameter f) (s, x) := by
    filter_upwards [tube_compact k (p := _root_.IsLocalDiffeomorphAt _ _ _ _)
        (fun y _ => IsLocalDiffeomorphAt.eventually (l y))] with s q x
    by_cases m : x ∈ K; exact q x m
    apply IsLocalDiffeomorphAt.congr (((Diffeomorph.refl (ProductModel B E)
            (B × M) ∞).isLocalDiffeomorph (s, x)))
    filter_upwards [continuousAt_snd (p := (s, x)) |>.eventually
        (k.isClosed.isOpen_compl.mem_nhds m)] with y v
    exact Prod.ext rfl (p _ v _)
  refine ⟨g, a, ?_⟩
  filter_upwards [r, gf.eventually_nhds, c] with s hs u v
  refine ⟨u.self_of_nhds, ?_, fun y => (hs y).contMDiffAt.snd, ?_⟩
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e, u.self_of_nhds]
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e]; apply smooth_inverse _ (hs x)
    filter_upwards [(continuousAt_fst (p := (s, x))).eventually u] with z a
    exact a _

section

def diffeomorph (t : B) (g) (h : InverseFamilyAt E f g t) : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M where
  toFun x := f (t, x)
  invFun x := g (t, x)
  left_inv := h.left_inv
  right_inv := h.right_inv
  contMDiff_toFun x := (h.smooth x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt
  contMDiff_invFun x := (h.smooth_inv x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt

end

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] {k : D → B}

def along (f : B×M→M) (k : D→B) (p : D×M) := f (k p.1, p.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ D] in
lemma reparametrize {g : B × M → M} {s : D} (h : InverseFamilyAt E f g (k s))
    (hk : ContDiffAt ℝ ∞ k s) :
    InverseFamilyAt E (along f k) (along g k) s where
  left_inv := h.left_inv
  right_inv := h.right_inv
  smooth x := (h.smooth x).comp₂ (x := (s, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := f)
    (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt) contMDiff_snd.contMDiffAt
  smooth_inv x := (h.smooth_inv x).comp₂ (x := (s, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := g)
    (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt) contMDiff_snd.contMDiffAt

end InverseFamilyAt

end

end OAI.Geometry.Manifold.IsotopyExtension

end

section

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology OAI.Geometry.Manifold.PartialDiffeomorph Skein
  Skein.SeparatingCut
noncomputable section

namespace JetGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

def spatialDerivative (f : X→X) (x : X) : E →L[ℝ] E := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) f x

variable {a : SmoothPartialEquiv E E X E}
    {f g : X→X} {v : X→ℝ} {x : X}

def chartInterpolate (a : SmoothPartialEquiv E E X E) (v : X→ℝ) (f g : X→X) (x : X) : X :=
  a.symm (a (f x)+v x•(a (g x)-a (f x)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma smul_small {g : X→E}
    (w : MDifferentiableAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) v x)
    (h : MDifferentiableAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) g x)
    (e : g x = 0) :
    mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (v•g) x = v x•(mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) g x) := by

  let G : ℝ×E→E := fun z => z.1•z.2
  have m : HasFDerivAt G (v x•ContinuousLinearMap.snd ℝ ℝ E) (v x, g x) := by
    have k := (hasFDerivAt_fst (𝕜 := ℝ) (p := (v x, g x))).smul hasFDerivAt_snd
    simp only [e] at k

    have a : (ContinuousLinearMap.fst ℝ ℝ E).smulRight (0 : E) = 0 :=
      ContinuousLinearMap.ext fun y=> by simp
    rw [a, add_zero] at k
    rw [e]; exact k
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (G ∘ fun y => (v y, g y)) _ = _
  have u := mfderiv_prodMk w h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at u
  rw [mfderiv_comp x m.differentiableAt.mdifferentiableAt (w.prodMk_space h),
      mfderiv_eq_fderiv, m.fderiv];erw [u]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma derivative_chartInterpolate
    (u : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ f x) (w : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ g x)
    (q : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ v x) (e : g x = f x) (d : f x ∈ a.source) :
    spatialDerivative (E := E) (chartInterpolate a v f g) x = spatialDerivative (E := E) f x +
      v x • (spatialDerivative (E := E) g x-spatialDerivative (E := E) f x) := by
  let l := a ∘ f
  let r := a ∘ g
  have l' := (a.contMDiffAt d).comp x u
  have r' := (a.contMDiffAt (e.symm ▸ d)).comp x w
  have p : (r-l) x = 0 := sub_eq_zero.mpr (congrArg a e)
  have s : (l+v•(r-l)) x = a (f x) := by change l x + v x•(r-l) x=_; rw [p,smul_zero,add_zero];rfl
  let o:(∞:WithTop ℕ∞)≠0 := by simp
  let z : E →L[ℝ] E := a.tangent (f x)
  have l₂ : mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) l x = z.comp (spatialDerivative (E := E) f x) :=
    mfderiv_comp x (a.mdifferentiableAt o d) (u.mdifferentiableAt o)
  have r₂ : (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) r x : E →L[ℝ] E) = z.comp (spatialDerivative (E := E) g x) := by
    dsimp only [r]; rw [mfderiv_comp x (a.mdifferentiableAt o (e.symm ▸ d)) (w.mdifferentiableAt o), e];rfl

  have k : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (v•(r-l)) x := q.smul (r'.sub l')
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (a.symm ∘ (l+v•(r-l))) _ = _
  erw [mfderiv_comp x (a.symm.mdifferentiableAt o (s.symm ▸ a.mem_target d))
      ((l'.add k).mdifferentiableAt o),
    mfderiv_add (l'.mdifferentiableAt o) (k.mdifferentiableAt o),
    smul_small (q.mdifferentiableAt o) ((r'.sub l').mdifferentiableAt o) p,
    mfderiv_sub (r'.mdifferentiableAt o) (l'.mdifferentiableAt o), l₂, r₂, s]
  change (a.symm.tangent _).comp (z.comp (spatialDerivative (E := E) f x) +
      (v x•(z.comp (spatialDerivative (E := E) g x) - z.comp (spatialDerivative (E := E) f x)))) = _
  apply ContinuousLinearMap.ext
  intro y
  change a.symm.tangent _ (z ((spatialDerivative (E := E) f x) y)+v x•(z
        ((spatialDerivative (E := E) g x) y)-z ((spatialDerivative (E := E) f x) y))) =
    (spatialDerivative (E := E) f x) y + v x•((spatialDerivative (E := E) g x) y-(spatialDerivative (E := E) f x) y)
  rw [map_add, map_smul, map_sub]
  repeat rw [show ∀y, a.symm.tangent (a (f x)) (z y) = y from fun y => DFunLike.congr_fun (a.tangent_symm_comp d) y]

abbrev JetFlow (B X : Type*) := B×X → X

abbrev TangentEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

structure JetCondition (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (B X : Type*) where
  K : Set X
  values : JetFlow B X
  allowedDerivative : (B×X) → TangentEnd E → Prop
  affine : ∀p (l r : TangentEnd E) (t : ℝ), allowedDerivative p l → allowedDerivative p r → allowedDerivative p (l+t•(r-l))

variable {P : JetCondition E B X} {d : B}

def MatchesJet (P : JetCondition E B X) (f : JetFlow B X) (p : B×X) : Prop :=
  p.2 ∈ P.K → f p = P.values p ∧ P.allowedDerivative p (spatialDerivative (fun y => f (p.1, y)) p.2)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma matchesJet_congr {p : B×X} {f g : JetFlow B X}
    (e : f =ᶠ[𝓝 p] g) : MatchesJet P f p → MatchesJet P g p := by
  intro h m
  have a := h m
  have u : (fun x => f (p.1,x)) =ᶠ[𝓝 p.2] (fun x => g (p.1,x)) :=
    (((continuous_const (y := p.1)).prodMk continuous_id').continuousAt (x := p.2)).eventually e
  have w :
      spatialDerivative (E := E) (fun y => f (p.1, y)) p.2 = spatialDerivative
        (fun y => g (p.1, y)) p.2 := by
    apply ContinuousLinearMap.ext
    intro x
    have hu := EventuallyEq.mfderiv_eq (I := (𝓘(ℝ,E))) (I' := (𝓘(ℝ,E))) u
    exact DFunLike.congr_fun hu x
  rw [← w]
  exact ⟨e.self_of_nhds.symm.trans a.1, a.2⟩

abbrev SmoothAt (f : JetFlow B X) (p : B×X) := ContMDiffAt (ProductModel B E) (𝓘(ℝ,E)) ∞ f p

structure LocalSolution (P : JetCondition E B X) (d : B) (f : JetFlow B X) (x : X) : Prop where
  initial_eq_id : ∀ᶠ y in 𝓝 x, f (d, y) = y
  smooth_near : ∀ᶠ z in 𝓝 (d, x), SmoothAt (E := E) f z
  matches_jet : ∀ᶠ z in 𝓝 (d, x), MatchesJet P f z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma LocalSolution.eventually_localSolution {f : JetFlow B X} (s : LocalSolution P d f x) :
    ∀ᶠ y in 𝓝 x, LocalSolution P d f y :=
  (s.initial_eq_id.eventually_nhds.and
      ((((continuous_const (y := d)).prodMk continuous_id').continuousAt (x := x)).eventually
    (s.smooth_near.eventually_nhds.and s.matches_jet.eventually_nhds))).mono fun _ i => ⟨i.1, i.2.1, i.2.2⟩

structure CompactFamily (U : Set X) (d : B) (f : JetFlow B X) : Prop where
  initial_eq_id : ∀x, f (d, x) = x
  smooth_near : ∀x, ∀ᶠ z in 𝓝 (d, x), SmoothAt (E := E) f z
  compact_support : ∃T : Set X, IsCompact T ∧ T ⊆ U ∧ ∀ x ∉ T, ∀s, f (s, x) = x

abbrev LocallyMatches (P : JetCondition E B X) (d : B) (f : JetFlow B X) (x : X) :=
  ∀ᶠ z in 𝓝 (d, x), MatchesJet P f z

variable {f g : JetFlow B X} (a : SmoothPartialEquiv E E X E)

open scoped Classical in

def blend (v : X→ℝ) (f g : JetFlow B X) : JetFlow B X := fun p =>
  if v p.2 = 0 then f p else a.symm (a (f p)+v p.2•(a (g p)-a (f p)))

def interpolate (v : X→ℝ) (f g : JetFlow B X) : JetFlow B X := fun p =>
  a.symm (a (f p)+v p.2•(a (g p)-a (f p)))

variable {T U : Set X} (v : X→ℝ) (w : CompactFamily (E := E) U d f)
    (k : ∀x ∈ T, LocalSolution P d g x)
    (p : T ⊆ a.source)
    (s : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v)
    (h : support v ⊆ T)
    (c : IsCompact T) [T2Space X]
include w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
lemma blend_eq_interpolate (i : x ∈ a.source) :
    blend a v f g =ᶠ[𝓝 (d, x)] interpolate a v f g := by
  classical
  unfold blend interpolate
  filter_upwards [(w.smooth_near x).self_of_nhds.continuousAt.eventually
    (a.open_source.mem_nhds ((w.initial_eq_id x).symm ▸ i))] with q b
  split_ifs with k
  · rw [k, zero_smul, add_zero, a.symm_apply_apply b]
  rfl

omit w
include h c
omit [FiniteDimensional ℝ E] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma blend_off_support (i : x ∉ T) :
    blend a v f g =ᶠ[𝓝 (d, x)] f := by
  classical
  filter_upwards [(continuousAt_snd (p := (d, x))).eventually
    (c.isClosed.isOpen_compl.mem_nhds i)] with u q using
    if_pos (notMem_support.mp (fun m => q (h m)))

include w k s p
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma compactFamily_blend (o : T ⊆ U) : CompactFamily (E := E) U d (blend a v f g) := by
  classical
  have n (x) :
      (blend a v f g) (d, x) = x ∧ ∀ᶠz in 𝓝 (d, x), SmoothAt (E := E) (blend a v f g) z := by
    by_cases b : x ∈ T
    · have u := blend_eq_interpolate (g := g) a v w (p b)
      let i := (k x b)
      have j : a (f (d, x))+v (d, x).2•(a (g (d, x))-a (f (d, x))) = a x := by
        rw [w.initial_eq_id, i.initial_eq_id.self_of_nhds, sub_self, smul_zero, add_zero]
      constructor
      · rw [u.self_of_nhds, interpolate, j, a.symm_apply_apply (p b)]
      let al : B×X→E := fun z => a (f z)+v z.2•(a (g z)-a (f z))

      have m : ∀ᶠz in 𝓝 (d, x), ContMDiffAt (ProductModel B E) (𝓘(ℝ,E)) ∞ al z := by
        filter_upwards [w.smooth_near x, i.smooth_near,
            (w.smooth_near x).self_of_nhds.continuousAt.eventually
            (a.open_source.mem_nhds ((w.initial_eq_id x).symm ▸ p b)),
            i.smooth_near.self_of_nhds.continuousAt.eventually
            (a.open_source.mem_nhds (i.initial_eq_id.self_of_nhds.symm ▸ p b))]
          with z l r ha hb using
          ((a.contMDiffAt ha).comp z l).add ((s.comp contMDiff_snd).contMDiffAt.smul
            (((a.contMDiffAt hb).comp z r).sub ((a.contMDiffAt ha).comp z l)))

      filter_upwards [m, u.eventually_nhds, m.self_of_nhds.continuousAt.eventually
        (a.open_target.mem_nhds (show al (d, x) ∈ _ from (show a x = al (d, x) from j.symm) ▸ a.mem_target (p b)))] with y i t u
      exact ((a.symm.contMDiffAt u).comp y i).congr_of_eventuallyEq t
    have u := blend_off_support (f := f) (g := g) (d := d) a v h c b
    refine ⟨u.self_of_nhds.trans (w.initial_eq_id x), ?_⟩
    filter_upwards [u.eventually_nhds, w.smooth_near x] with y t l using l.congr_of_eventuallyEq t

  obtain ⟨D, l, b, m⟩ := w.compact_support
  exact ⟨fun x => (n x).1, fun x => (n x).2, D∪T, l.union c, union_subset b o,
    fun x r t =>
      (blend_off_support (d := t) _ v h c (fun k => r (Or.inr k))).self_of_nhds.trans (m x (fun k => r (Or.inl k)) t)⟩

omit [FiniteDimensional ℝ B] in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma locallyMatches_blend (u : LocallyMatches P d f x) :
    LocallyMatches P d (blend a v f g) x := by
  classical
  by_cases b : x ∈ T
  · let i := k x b
    filter_upwards [u, i.matches_jet, (blend_eq_interpolate (g := g) a v w (p b)).eventually_nhds,
      w.smooth_near x, i.smooth_near, (w.smooth_near x).self_of_nhds.continuousAt.eventually
        (a.open_source.mem_nhds ((w.initial_eq_id x).symm ▸ p b))]
      with z l r t n n' e
    apply matchesJet_congr (f := interpolate a v f g) (EventuallyEq.symm t)
    intro d
    have y : g z = f z := (r d).1.trans (l d).1.symm
    refine ⟨by rw [interpolate, y, sub_self, smul_zero, add_zero, a.symm_apply_apply e, (l d).1], ?_⟩
    change P.allowedDerivative z (spatialDerivative (chartInterpolate a v (fun y => f (z.1, y))
          (fun y => g (z.1, y))) z.2)

    let j : ContMDiffAt (𝓘(ℝ,E)) (ProductModel B E) ∞ (fun y : X => (z.1, y)) z.2 :=
      contMDiff_const.prodMk contMDiff_id |>.contMDiffAt
    erw [derivative_chartInterpolate (n.comp z.2 j) (n'.comp z.2 j) s.contMDiffAt y e]
    exact P.affine z _ _ _ (l d).2 (r d).2
  filter_upwards [u, (blend_off_support (d := d) (f := f) (g := g) a v h c
        b).eventually_nhds] with q l j
    using matchesJet_congr (f := f) (EventuallyEq.symm j) l

omit w c s
omit [T2Space X] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma locallyMatches_blend_of_one (q : ∀ᶠ y in 𝓝 x, v y = 1) :
    LocallyMatches P d (blend a v f g) x := by
  classical
  have b := h (mem_support.mpr (show v x ≠ 0 from q.self_of_nhds ▸ one_ne_zero))
  let i := k x b
  have u : blend a v f g =ᶠ[𝓝 (d, x)] g := by
    filter_upwards [(continuousAt_snd (p := (d, x))).eventually q,
      i.smooth_near.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds (i.initial_eq_id.self_of_nhds.symm ▸ p b))]
      with z u l
    simp [blend, u];exact a.symm_apply_apply l
  filter_upwards [u.eventually_nhds, i.matches_jet] with z e d using matchesJet_congr (f := g) (EventuallyEq.symm e) d
omit k p h

omit [FiniteDimensional ℝ B] in

theorem exists_compactFamily [SigmaCompactSpace X] (U : Set X) (P : JetCondition E B X) (d : B)
    (m : IsCompact P.K) (u0 : P.K ⊆ interior U)
    (l : ∀x ∈ P.K, ∃f : JetFlow B X, LocalSolution P d f x) :
    ∃ f : JetFlow B X, CompactFamily (E := E) U d f ∧ ∀x ∈ P.K, LocallyMatches P d f x := by
  classical
  have := ChartedSpace.locallyCompactSpace E X
  have step (x : X) :
      ∃D∈𝓝 x, x ∈ P.K → ∀f : JetFlow B X, CompactFamily (E := E) U d f → ∃t,
        CompactFamily (E := E) U d t ∧
      ∀y, LocallyMatches P d f y ∨ y ∈ D → LocallyMatches P d t y := by
    by_cases i : x ∈ P.K
    swap
    · exact ⟨_, univ_mem, fun h => False.elim (i h)⟩
    obtain ⟨g, u⟩ := l x i
    let a := ofChartAt E X x

    obtain ⟨T, ⟨j, c⟩, e⟩ := (compact_basis_nhds x).eventually_iff.mp
      (u.eventually_localSolution.and <| Eventually.and (a.open_source.mem_nhds (mem_ofChartAt_source _ _ _))
        (show ∀ᶠ y in 𝓝 x, y ∈ U from mem_interior_iff_mem_nhds.mp (u0 i)))
    obtain ⟨L, ⟨k, c'⟩, p⟩ := (compact_basis_nhds x).mem_iff.mp (interior_mem_nhds.mpr j)
    obtain ⟨v, w, -, h, q⟩ := exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ,E)) (n:=⊤) isOpen_interior
      c'.isClosed p
    let r : ∀y ∈ T, LocalSolution P d g y := fun y i => (e i).1
    let t : T ⊆ a.source := fun {y} i => (e i).2.1
    let s : support v ⊆ T := h.symm ▸ interior_subset
    refine ⟨{y|∀ᶠ z in 𝓝 y,v z=1},((show ∀ᶠy in 𝓝 x,v y=1 from eventually_of_mem k fun y i=>
      (q y).mp i)).eventually_nhds, fun _ f u => ?_⟩
    exact ⟨_, compactFamily_blend a v u r t w s c (fun {y} i => (e i).2.2),
        fun y i => i.elim (locallyMatches_blend a v u r t w s c)
      (fun j => locallyMatches_blend_of_one a v r t s j)⟩
  choose V h k using step
  show ∃f, CompactFamily (E := E) U d f ∧ _
  obtain ⟨T, n, c⟩ := m.elim_nhds_subcover V (fun x _ => h x)

  suffices ∃f, CompactFamily (E := E) U d f ∧ ∀x∈⋃y ∈ T, V y, LocallyMatches P d f x by
    exact this.imp fun _ b => ⟨b.1, fun _ i => b.2 _ (c i)⟩
  clear c
  induction T using Finset.induction with
  | empty =>
    exact ⟨Prod.snd, ⟨fun _ => rfl, fun _ => Eventually.of_forall
          fun _ => contMDiff_snd.contMDiffAt,
      ∅,isCompact_empty, empty_subset _, fun _ _ _=>rfl⟩,by simp⟩
  | @insert y S _ ih =>
    obtain ⟨f, w, t⟩ := ih (fun z i => n z (Finset.mem_insert_of_mem i))
    obtain ⟨g, u, s⟩ := k y (n y (Finset.mem_insert_self ..)) f w
    refine ⟨g, u, fun x i => s _ ?_⟩
    obtain ⟨z, r, b⟩ := mem_iUnion₂.mp i
    exact (Finset.mem_insert.mp r).elim (fun h => Or.inr (h ▸ b))
      (fun i => Or.inl (t x (mem_iUnion₂.mpr ⟨z, i, b⟩)))

end JetGluing

end

end OAI.Geometry.Manifold.IsotopyExtension

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function NNReal
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut JetGluing InverseFamilyAt
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [SigmaCompactSpace X] [T2Space X]

lemma exists_smooth_cutoff (W : Set B) (d : B) (w : W∈𝓝 d) {U : Set B} (u : U∈𝓝 d) :
    ∃ k : B→B, ContDiff ℝ ∞ k ∧ k =ᶠ[𝓝 d] id ∧
      (∃ L : Set B, IsCompact L ∧ L ⊆ U ∧ ∀x ∉ L, k x = d) ∧ (∀x, k x ∈ W) := by
  let := FiniteDimensional.proper ℝ B
  obtain ⟨r, h, s⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem w u)
  let V := Metric.ball d (r/2)
  let Q := Metric.closedBall d (r/4)
  have one : Q ⊆ V := Metric.closedBall_subset_ball (by linarith : r/4 < r/2)
  obtain ⟨f, g, t, m, n⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, B) (n:=⊤) (s := V) Metric.isOpen_ball (t := Q)
    Metric.isClosed_closedBall one
  let k (x : B) := (1-f x) • d + f x • x
  have off {x:B} (hx:x∉V) : k x=d := by simp [k,notMem_support.mp (show x∉support f from m.symm ▸ hx)]
  refine ⟨k, ((contDiff_const.sub g.contDiff).smul contDiff_const).add
      (g.contDiff.smul contDiff_id), ?_, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds d (show 0 < r/4 by linarith)] with y hi
    simp [k, (n y).mp hi]
  · refine ⟨Metric.closedBall d (r/2), isCompact_closedBall _ _, ?_,
        fun x i => off (mt (Metric.ball_subset_closedBall ·) i)⟩
    exact (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans (s.trans inter_subset_right)
  · intro x; apply s.trans inter_subset_left
    by_cases i : x ∈ V
    · have j := t (mem_range_self x)
      exact convex_ball d r (Metric.mem_ball_self h) (Metric.ball_subset_ball
          (by linarith : r/2 ≤ r) i)
        (sub_nonneg.mpr j.2) j.1 (sub_add_cancel (1 : ℝ) _)
    rw [off i]; exact Metric.mem_ball_self h

abbrev ExtendsJet (P : JetCondition E B X) (t : B) (e : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X) :=
  ∀x ∈ P.K, e x = P.values (t, x) ∧ P.allowedDerivative (t, x) (spatialDerivative e x)

structure JetExtension (P : JetCondition E B X) (d : B) (U : Set X) (C : Set B)
    (e : B → X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X) : Prop where
  start : e d = Diffeomorph.refl _ _ _
  extends_jet : ∀ᶠ t in 𝓝 d, ExtendsJet P t (e t)
  smooth : ContMDiff (ProductModel B E) 𝓘(ℝ, E) ∞ (fun p : B×X => e p.1 p.2)
  smooth_inv : ContMDiff (ProductModel B E) 𝓘(ℝ, E) ∞ (fun p : B×X => (e p.1).symm p.2)
  compact_support : ∃K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀x ∉ K, ∀t, e t x = x
  compact_parameter_support : ∃K : Set B, IsCompact K ∧ K ⊆ C ∧ ∀t ∉ K, e t = Diffeomorph.refl _ _ _

theorem exists_jetExtension (U : Set X) (d : B) (C : Set B) (c : C∈𝓝 d)
    (P : JetCondition E B X) (p : IsCompact P.K) (q : P.K ⊆ interior U)
    (l : ∀x ∈ P.K, ∃f : JetFlow B X, LocalSolution P d f x) : ∃ e, JetExtension P d U C e := by
  have := ChartedSpace.locallyCompactSpace E X
  obtain ⟨f, w, r⟩ := exists_compactFamily U P d p q l
  obtain ⟨T, i, j, a⟩ := w.compact_support
  obtain ⟨g, -, u⟩ := InverseFamilyAt.around_compact i a w.smooth_near w.initial_eq_id
  let W := {t|InverseFamilyAt E f g t}
  obtain ⟨k, z, v, s, o⟩ := exists_smooth_cutoff W d u c
  have hh (t : B) :=
    InverseFamilyAt.reparametrize (show InverseFamilyAt E f g (k t) from o t)
      (z.contDiffAt (x := t))
  let e := fun t => InverseFamilyAt.diffeomorph (f := along f k) t (along g k) (hh t)
  have he (t) (x : X) : e t x = f (k t, x) := rfl
  refine ⟨e, ?_⟩; constructor
  · apply Diffeomorph.ext; intro x; rw [he, v.self_of_nhds]; exact w.initial_eq_id _
  · filter_upwards [v, tube_compact p (p := MatchesJet P f) (x := d) r] with t j m x i
    have q0 : spatialDerivative (E := E) (e t) x = spatialDerivative (fun y => f (t, y)) x := by
      congr
      case e_f => funext y; rw [he,j]; rfl
    rw [q0, he, j]
    exact m x i i
  · exact fun p => (hh p.1).smooth p.2
  · exact fun p => (hh p.1).smooth_inv p.2
  · exact ⟨T, i, j, fun x i t => (he t x).trans (a x i _)⟩
  · refine s.imp fun K n => ?_
    refine ⟨n.1, n.2.1, fun t i => Diffeomorph.ext ?_⟩
    intro x; rw [he, n.2.2 t i]; exact w.initial_eq_id x

end

end OAI.Geometry.Manifold.IsotopyExtension

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut JetGluing InverseFamilyAt
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [SigmaCompactSpace X] [T2Space X]

end

end OAI.Geometry.Manifold.IsotopyExtension

end

section

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

abbrev unitIntervalSet := Icc (0 : ℝ) 1

abbrev PlaneCurve := ℝ→ℂ

structure IsJordanCurve (f : PlaneCurve) : Prop where
 period : Periodic f 1
 cont : Continuous f
 injective_mod_period : ∀ x y : ℝ, x < y → y < x+1 → f x ≠ f y

def HasPositiveSecants (F : ℝ→ ℝ→ ℂ) (r s : ℝ) : Prop :=
 ∃ (N M : Set ℝ), N ∈ nhdsWithin r unitIntervalSet ∧ M ∈ nhds s ∧
 ∃ (ℓ : ℂ→L[ℝ]ℝ)(ε : ℝ), 0 < ε ∧ ∀ t ∈ N, ∀ x ∈ M, ∀ y ∈ M, x ≤ y → ε * (y-x) ≤ ℓ (F t y)-ℓ (F t x)

structure RegularIsotopy (F : ℝ→ PlaneCurve) : Prop where
 cont : ContinuousOn (Function.uncurry F) (unitIntervalSet ×ˢ univ)
 curve : ∀ t ∈ unitIntervalSet, IsJordanCurve (F t)
 positive_secants : ∀ t ∈ unitIntervalSet, ∀ s, HasPositiveSecants F t s

def RegularlyIsotopic (f g : PlaneCurve) : Prop :=
  ∃ F : ℝ → PlaneCurve, RegularIsotopy F ∧ F 0 = f ∧ F 1 = g

structure PeriodicPartition (n : ℕ) where
 knots : ℤ → ℝ
 strictMono : StrictMono knots
 add_period : ∀ k, knots (k+(n : ℤ)) = knots k+1

structure IsPiecewiseLinear {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) : Prop where
 affine_on_interval : ∀ k : ℤ, ∀ u ∈ unitIntervalSet, f (((1-u)*c.knots k) + u*(c.knots (k+1))) =
                            (1-u) • f (c.knots k) + u • f (c.knots (k+1))

def cross (x y : ℂ) : ℝ := x.re*y.im-x.im*y.re

def InGeneralPosition {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) : Prop :=
 ∀ x y z : ℤ, x < y → y < z → z < x+n → cross (f (c.knots y) - f (c.knots x)) (f (c.knots z) -
     f (c.knots x)) ≠ 0

def earTriangle {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) (k : ℤ) :=
  convexHull ℝ ({f (c.knots (k-1)), f (c.knots k), f (c.knots (k+1))} : Set ℂ)

def IsEar {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) (k : ℤ) : Prop :=
 ∀ y : ℝ, y ∈ Set.Ioo (c.knots (k+1)) (c.knots (k-1+n)) → f y ∉ earTriangle c f k

def IsSimplePolygon {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) :=
  IsJordanCurve f ∧ IsPiecewiseLinear c f ∧ InGeneralPosition c f

def HasEarTheorem : Prop :=
  ∀{n : ℕ} (c : PeriodicPartition n)(f : PlaneCurve), IsSimplePolygon c f → 4 ≤ n → ∃ k, IsEar c f k

def HasPolygonalApproximation : Prop :=
  ∀ (f : PlaneCurve), IsJordanCurve f → ContDiff ℝ ∞ f → (∀ x : ℝ, deriv f x ≠ 0) →
            ∃ n : ℕ, ∃ c : PeriodicPartition n, ∃ g : PlaneCurve, 3 ≤ n ∧ RegularlyIsotopic f g ∧
              IsSimplePolygon c g

def HasEarRemoval : Prop :=
  ∀{n : ℕ} (c : PeriodicPartition (n+1))(f : PlaneCurve), IsSimplePolygon c f → 3 ≤ n →
                ∀ k, IsEar c f k → ∃ d : PeriodicPartition n, ∃ g : PlaneCurve,
                  RegularlyIsotopic f g ∧ IsSimplePolygon d g

def IsotopicToCircle (f : PlaneCurve) : Prop :=
  ∃ g : PlaneCurve, IsJordanCurve g ∧ ContDiff ℝ ∞ g ∧ (∀ x : ℝ, deriv g x ≠ 0) ∧
                range g = Metric.sphere 0 1 ∧ RegularlyIsotopic f g

def TriangleIsotopy : Prop := ∀ f c, IsSimplePolygon (n := 3) c f→ IsotopicToCircle f

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

noncomputable section
open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex

variable {n m : ℕ} {f g : PlaneCurve}
namespace PeriodicPartition
variable (c : PeriodicPartition n)

lemma sub_period (k : ℤ) : c.knots (k-(n : ℤ)) = c.knots k - 1 := by
 have h := c.add_period (k-(n : ℤ)); simp only [sub_add_cancel] at h; linarith

lemma add_mul_period (k i : ℤ) : c.knots (k+i*n) = c.knots k + i := by
 induction i using Int.induction_on with
 | zero => simp
 | succ i ih => push_cast; rw [show k+(i+1)*n=(k+i*n)+n from by ring,c.add_period,ih]; push_cast; ring
 | pred i ih => push_cast; rw [show k+(-↑i-1)*n=k+ -↑i*n-n from by ring,c.sub_period,ih]; push_cast; ring

lemma period (p : Periodic f 1) (k i : ℤ) : f (c.knots (k+i*n)) = f (c.knots k) := by
 rw [add_mul_period]; simpa [zsmul_eq_mul] using p.zsmul i (c.knots k)

lemma knot_lt_succ (k : ℤ) : c.knots k < c.knots (k+1) := c.strictMono (lt_add_one _)

lemma unbounded (x : ℝ) : ∃ i j : ℤ, c.knots i < x ∧ x < c.knots j := by
 obtain ⟨i, hi⟩ := exists_int_lt (x - c.knots 0)
 obtain ⟨j, hj⟩ := exists_int_gt (x-c.knots 0)
 exact ⟨0 + i * n, 0+j*n, by rw [add_mul_period]; linarith, by rw [add_mul_period]; linarith⟩

lemma exists_interval (x : ℝ) : ∃ i : ℤ, c.knots i ≤ x ∧ x < c.knots (i+1) := by
 obtain ⟨i, j, u, v⟩ := c.unbounded x
 have P (k : ℕ) : x < c.knots (i+k) → ∃ j, c.knots j ≤ x ∧ x < c.knots (j+1) := by
   induction k with
   | zero => push_cast; simp only [add_zero]; intro v; linarith
   | succ k ih =>
      push_cast; rw [←add_assoc]; intro x'
      by_cases h : c.knots (i+k) ≤ x
      · exact ⟨i+k, h, x'⟩
      exact ih (not_le.mp h)
 exact P (Int.toNat (j-i)) (by
    have o : i ≤ j := le_of_lt (c.strictMono.lt_iff_lt.mp (lt_trans u v))
    rwa [Int.toNat_of_nonneg (sub_nonneg.mpr o), add_sub_cancel])

def interval (k : ℤ) := Icc (c.knots k) (c.knots (k+1))

lemma left_mem_interval (k : ℤ) : c.knots k ∈ c.interval k := left_mem_Icc.mpr (c.knot_lt_succ k).le

lemma right_mem_interval (k : ℤ) : c.knots (k+1) ∈ c.interval k :=
  right_mem_Icc.mpr (c.knot_lt_succ k).le

def fraction (k : ℤ) (x : ℝ) := (x-c.knots k)/(c.knots (k+1)-c.knots k)

@[simp] lemma fraction_left (k : ℤ) : c.fraction k (c.knots k) = 0 := by simp [fraction]

@[simp] lemma fraction_right (k : ℤ) : c.fraction k (c.knots (k+1)) = 1 := by
  simp [fraction, (sub_pos.mpr (c.knot_lt_succ k)).ne']

lemma fraction_mem {k : ℤ} {x : ℝ} (h : x ∈ c.interval k) : c.fraction k x ∈ unitIntervalSet :=
  ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_pos.mpr (c.knot_lt_succ k)).le,
      (div_le_one (sub_pos.mpr (c.knot_lt_succ k))).mpr (sub_le_sub_right h.2 _)⟩

def point (k : ℤ) (x : ℝ) := ((1-x)*c.knots k+x*c.knots (k+1))

lemma point_mem {k : ℤ} {x : ℝ} (h : x ∈ unitIntervalSet) : c.point k x ∈ c.interval k :=
  ⟨by unfold point; nlinarith [h.1, h.2, c.knot_lt_succ k], by unfold point;nlinarith[h.1, h.2, c.knot_lt_succ k]⟩

@[simp] lemma point_fraction (x : ℝ) (k : ℤ) : c.point k (c.fraction k x) = x := by
 dsimp [point, fraction]; field_simp [(sub_pos.mpr (c.knot_lt_succ k)).ne']; ring

@[simp] lemma fraction_point (x : ℝ) (k : ℤ) : c.fraction k (c.point k x) = x := by
 dsimp [point, fraction]; field_simp [(sub_pos.mpr (c.knot_lt_succ k)).ne']; ring

variable (u : ℤ→ℂ)

def interpolate (k : ℤ) (x : ℝ) : ℂ := (1-c.fraction k x) • u k + c.fraction k x • u (k+1)

theorem continuous_interpolate (k : ℤ) : Continuous (c.interpolate u k) := by
  unfold interpolate fraction;fun_prop

@[simp] lemma interpolate_left (k : ℤ) : c.interpolate u k (c.knots k) = u k := by simp[interpolate]

@[simp] lemma interpolate_right (k : ℤ) : c.interpolate u k (c.knots (k+1)) = u (k+1) := by
  simp[interpolate]

variable {u}

private lemma interpolate_agree {k l : ℤ} {x : ℝ} (p : k ≤ l) (h : x ∈ c.interval k)
    (q : x ∈ c.interval l) :
    c.interpolate u k x = c.interpolate u l x := by
 classical
 rcases p.eq_or_lt with p|p
 · subst l; rfl
 obtain h0 : c.knots l ≤ c.knots (k+1) := q.1.trans h.2
 obtain J := c.strictMono.le_iff_le.mp h0
 obtain rfl : l=k+1 := by omega
 rw [show x = c.knots (k+1) from le_antisymm h.2 q.1]; simp

variable (u)

def polygonalCurve : PlaneCurve := fun x => c.interpolate u ((c.exists_interval x).choose) x

lemma polygonalCurve_eq {k : ℤ} {x : ℝ} (h : x ∈ c.interval k) :
    c.polygonalCurve u x = c.interpolate u k x := by
 have J := (c.exists_interval x).choose_spec
 have J : x ∈ c.interval _ := ⟨J.1, J.2.le⟩
 rcases le_total k (c.exists_interval x).choose with p|p
 · exact (interpolate_agree c p h J).symm
 exact interpolate_agree c p J h

@[simp] lemma polygonalCurve_knot (k : ℤ) : c.polygonalCurve u (c.knots k) = u k := by
  rw [polygonalCurve_eq c u (left_mem_interval ..), interpolate_left]

lemma continuous_polygonalCurve : Continuous (c.polygonalCurve u) := by
 apply continuous_iff_continuousAt.mpr; intro x
 obtain ⟨k, a, h⟩ := c.exists_interval x

 have J (k : ℤ) : ContinuousOn (c.polygonalCurve u) (c.interval k) :=
   (c.continuous_interpolate u k).continuousOn.congr (fun y p => polygonalCurve_eq c u p)
 rcases a.eq_or_lt with a|a
 · subst x; refine ContinuousWithinAt.continuousAt (((J (k-1)).union_of_isClosed (J k) isClosed_Icc isClosed_Icc) _ (Or.inr (c.left_mem_interval _))) ?_
   unfold interval; simp only [sub_add_cancel]
   rw [Icc_union_Icc_eq_Icc (c.strictMono.monotone (show k-1 ≤ k by omega)) h.le]
   exact Icc_mem_nhds (c.strictMono (show k-1 < k from sub_one_lt _)) (c.knot_lt_succ k)
 exact ((J k) _ ⟨a.le, h.le⟩).continuousAt (Icc_mem_nhds a h)

lemma piecewiseLinear_polygonalCurve : IsPiecewiseLinear c (c.polygonalCurve u) := by
 refine ⟨fun k x h => ?_⟩; change c.polygonalCurve u (c.point k x) = _
 rw[polygonalCurve_eq c u (c.point_mem h)]
 simp only [interpolate, fraction_point, polygonalCurve_knot]

theorem periodic_polygonalCurve (p : Periodic u (n : ℤ)) :
    Periodic (c.polygonalCurve u) 1 := fun x => by
 obtain ⟨k, h, w⟩ := c.exists_interval x
 have e : c.knots (k+n+1)=c.knots (k+1)+1 := by rw [show k+n+1=k+1+n by omega,c.add_period]
 rw[polygonalCurve_eq c u (k := k+n) (?_ : x+1 ∈ c.interval (k+n)), polygonalCurve_eq c u (k := k)
     (show x ∈ c.interval k from ⟨h, w.le⟩)]
 · have H : c.fraction (k+n) (x+1) = c.fraction k x := by unfold fraction; rw[c.add_period,e]; ring
   simp only [interpolate, H, p k, show k+n+1 = k+1+n by omega, p (k+1)]
 constructor
 · rw [c.add_period]; linarith
 rw [e]; linarith

end PeriodicPartition

lemma IsPiecewiseLinear.eq_polygonalCurve {c : PeriodicPartition n} (k : IsPiecewiseLinear c f) :
    f = c.polygonalCurve (f∘c.knots) := by
 funext x
 obtain ⟨i, p, j⟩ := c.exists_interval x
 let h : x ∈ c.interval i := ⟨p, j.le⟩
 rw [c.polygonalCurve_eq _ h, PeriodicPartition.interpolate]
 exact ((congrArg f (c.point_fraction x i)).symm).trans (k.affine_on_interval i _
     (c.fraction_mem h))

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies.PolygonalApproximation

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

variable {f g : PlaneCurve} {L : ℂ} {z : ℝ}

lemma continuous_dslope (h : ContDiff ℝ ∞ f) : Continuous (uncurry (dslope f)) :=
  continuous_iff_continuousAt.mpr (by
 rintro ⟨x, y⟩
 rcases eq_or_ne y x with e|e
 · subst y
   apply Metric.nhds_basis_closedBall.tendsto_right_iff.mpr
   intro ε H
   have j : HasStrictDerivAt f (deriv f x) x := h.hasStrictDerivAt (by simp)
   have Y := hasDerivAtFilter_iff_isLittleO.mp j
   have q := Y.bound H
   have v : Continuous (deriv f) := h.continuous_deriv (by simp)
   filter_upwards [q, continuousAt_fst.eventually (v.continuousAt
         (closedBall_mem_nhds _ H))] with ⟨a, b⟩ w u
   change dist (dslope f a b) (dslope f x x) ≤ _
   rcases eq_or_ne b a with i|i
   · subst b; simpa using u
   rw[dslope_same, dist_eq_norm]
   change ‖f a - f b - (a-b) • deriv f x‖ ≤ ε * ‖a-b‖ at w
   have R : (a-b) • (dslope f a b - deriv f x) = f a-f b - (a-b) • deriv f x := by
     rw[smul_sub]; congr 1
     rw[show a-b=-(b-a) by ring, neg_smul, sub_smul_dslope]; simp
   rw [← R, norm_smul] at w
   apply (le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (sub_ne_zero.mpr i.symm)))
   rwa[mul_comm] at w
 have d : ContinuousAt (fun p : ℝ×ℝ => slope f p.1 p.2) (x, y) := by
   change ContinuousAt (fun p : ℝ×ℝ => _⁻¹ • (f p.2 - f p.1)) _
   refine (ContinuousAt.smul (ContinuousAt.inv₀ (continuousAt_snd.sub continuousAt_fst) ?_)
        ((h.continuous.continuousAt.comp continuousAt_snd).sub (h.continuous.continuousAt.comp continuousAt_fst)))
   exact sub_ne_zero.mpr e
 refine d.congr ?_
 filter_upwards [(isOpen_ne_fun continuous_snd continuous_fst).mem_nhds e] with p w
 exact (dslope_of_ne f w).symm)

def HasPeriodShift (f : PlaneCurve) (L : ℂ) := ∀x, f (x+1) = f x+L

namespace HasPeriodShift
variable (T : HasPeriodShift f L)
include T
lemma periodic_sub_linear : Periodic (fun x : ℝ => f x - x • L) 1 :=
  fun x => by simp only []; rw[T x, add_smul, one_smul]; abel

lemma add_int (x : ℝ) (i : ℤ) : f (x + i) = f x + i • L := by
 have h := T.periodic_sub_linear.zsmul i x
 simp only [zsmul_eq_mul, mul_one] at h
 simp only [add_smul, Int.cast_smul_eq_zsmul] at h
 rw[← sub_add_cancel (f (x+(i : ℝ))) (x • L + i • L), h]; abel

lemma dslope_add_int (x y : ℝ) (i : ℤ) : dslope f (x+i) (y+i) = dslope f x y := by
 let φ(a b : ℝ) : Prop := dslope f (a+i) (b+i) = dslope f a b
 by_cases h : y = x
 · subst y
   rw[dslope_same, dslope_same]
   rw [←deriv_comp_add_const, funext (fun w : ℝ => T.add_int w i), deriv_add_const]
 rw [dslope_of_ne _ (show y+i ≠ x+i by simpa using h), dslope_of_ne _ h]
 change _⁻¹ • (f _-f _) = _⁻¹ • (f _-f _)
 rw[T.add_int x, T.add_int y]
 congr 1 <;> abel_nf

omit T in
private lemma exists_int_shift (x : ℝ) : ∃ i : ℤ, x+i ∈ unitIntervalSet := by
 obtain ⟨m, q, -⟩ := existsUnique_add_zsmul_mem_Ico (a := (1 : ℝ)) zero_lt_one x 0
 exact ⟨m, Ico_subset_Icc_self (by simpa [zsmul_eq_mul] using q)⟩

lemma dslope_uniform_bound (p : ContDiff ℝ ∞ f) {ε : ℝ} (j : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, a ≤ b → b-a < δ → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖dslope f a b-dslope f x y‖ < ε := by
 let U := Icc (-1 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 3
 obtain ⟨d, h, v⟩ := Metric.uniformContinuousOn_iff.mp
        ((show IsCompact U from isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (continuous_dslope p).continuousOn) ε j
 refine ⟨min d 1, lt_min h zero_lt_one, fun a b l r x hx y hy => ?_⟩
 obtain ⟨k, L, M⟩ := exists_int_shift a
 let w : ℝ := k
 have L : 0 ≤ a+w := L
 have M : a+w ≤ 1 := M
 have R : b-a < d := lt_of_lt_of_le r (min_le_left ..)
 replace r : b-a < 1 := lt_of_lt_of_le r (min_le_right ..)
 have W (x : ℝ)(hx : x ∈ Icc a b) : x+w ∈ Icc (-1 : ℝ) 3 := ⟨by linarith[hx.1], by linarith[hx.2]⟩
 have Z : dist (a+w, b+w) (x+w, y+w) < d := by
    rw [Prod.dist_eq, max_lt_iff]
    dsimp only; rw [Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith[hx.2], by linarith[hx.1]⟩,
        abs_lt.mpr ⟨by linarith[hy.2], by linarith[hy.1]⟩⟩
 have K :=
   v _ (show (a+w, b+w) ∈ U from ⟨W _ (left_mem_Icc.mpr l), W _ (right_mem_Icc.mpr l)⟩) _
     (show (x+w, y+w) ∈ U from ⟨W _ hx, W _ hy⟩) Z
 change dist (dslope f (a+↑k) (b+k)) (dslope f (x+↑k ) (y+k)) < ε at K
 rwa [T.dslope_add_int, T.dslope_add_int, dist_eq_norm] at K

lemma exists_dslope_lower_bound (p : ContDiff ℝ ∞ f) (u : ∀ x, deriv f x ≠ 0)
    (o : ∀ x y : ℝ, x < y→ y ≤ x+1/2 → f x ≠ f y) :
    ∃ b : ℝ, 0 < b ∧ ∀ x t : ℝ, t ∈ Icc 0 (1/2 : ℝ) → b ≤ ‖dslope f x (x+t)‖ := by
 let V := unitIntervalSet ×ˢ Icc 0 (1/2 : ℝ)
 obtain ⟨⟨x, t⟩, ⟨h, q⟩, r⟩ :=
   (show IsCompact V from isCompact_Icc.prod isCompact_Icc).exists_isMinOn
     (show V.Nonempty from ⟨(0, 0), by norm_num[V, unitIntervalSet]⟩)
     (show ContinuousOn (fun v : ℝ×ℝ => ‖dslope f v.1 (v.1+v.2)‖) V from ((continuous_dslope p).comp
         (continuous_fst.prodMk (continuous_fst.add continuous_snd))).norm.continuousOn)
 refine ⟨_, norm_pos_iff.mpr (show dslope f x (x+t) ≠ 0 from ?_), fun X T' v => ?_⟩
 · dsimp only at h q; rcases q.1.eq_or_lt with j|j
   · subst t; simpa using u x
   rw[dslope_of_ne f (by linarith)]
   intro R; specialize o x (x+t) (by linarith) (by linarith[q.2]); apply o
   apply (sub_eq_zero.mp _).symm
   exact (smul_eq_zero.mp (show _ • (f (x+t)-f x) = 0 from R)).resolve_left
     (ne_of_gt (inv_pos.2 (sub_pos.mpr (by linarith))))
 obtain ⟨i, y⟩ := exists_int_shift X
 specialize r (show (X+i, T') ∈ V from ⟨y, v⟩)
 change _ ≤ ‖dslope f (X+i) (X+i+T')‖ at r
 rwa[show X+(i : ℝ)+T' = X+T'+i by ring, T.dslope_add_int] at r

end HasPeriodShift

end

end OAI.Topology.Schoenflies.PolygonalApproximation

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

namespace PolygonalApproximation
variable {f : PlaneCurve} {L : ℂ} {σ : ℝ}

lemma polygonalCurve_add_period {n : ℕ} (c : PeriodicPartition n) {f : ℤ→ℂ} {L : ℂ}
    (p : ∀ i : ℤ, f (i+n) = f i+L) :
    HasPeriodShift (c.polygonalCurve f) L := fun x => by
 obtain ⟨k, h, w⟩ := c.exists_interval x
 have e : c.knots (k+n+1)=c.knots (k+1)+1 := by rw [show k+n+1=k+1+n by omega,c.add_period]
 rw[c.polygonalCurve_eq f (k := k+n) (?_ : x+1 ∈ c.interval (k+n)), c.polygonalCurve_eq f (k := k)
     (show x ∈ c.interval k from ⟨h, w.le⟩)]
 · have H : c.fraction (k+n) (x+1) = c.fraction k x := by unfold PeriodicPartition.fraction; rw[c.add_period,e]; ring
   simp only [PeriodicPartition.interpolate, H, p k, show k+n+1 = k+1+n by omega, p (k+1), smul_add, sub_smul, one_smul]; abel
 constructor
 · rw [c.add_period]; linarith
 rw [e]; linarith

variable (n : ℕ) [NeZero n]

def uniformPartition : PeriodicPartition n where
 knots x := (x : ℝ)/n
 strictMono i j v := div_lt_div_of_pos_right (by exact_mod_cast v) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
 add_period x := by
   push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

variable {n}
namespace Mesh
variable {n : ℕ} [NeZero n]

abbrev VertexPerturbation (n : ℕ) := ZMod n → ℂ

variable (f) (i : ℤ)

def perturbedSample (v : VertexPerturbation n) := f ((uniformPartition n).knots i)+v i

@[simp] lemma perturbedSample_add_period (T : HasPeriodShift f L) (v : VertexPerturbation n) :
    perturbedSample f (i+n) v = perturbedSample f i v+L := by
 unfold perturbedSample; rw[(uniformPartition n).add_period, T]; push_cast; simp; abel

variable {f i}

lemma knot_spacing {n : ℕ} [NeZero n] (k : ℤ) :
    (uniformPartition n).knots (k+1) - (uniformPartition n).knots k = 1 / (n : ℝ) := by
  unfold uniformPartition; push_cast; ring

def HasLipschitzBound (b : ℝ) (f : PlaneCurve) := ∀ x y : ℝ, x ≤ y → ‖f y-f x‖ ≤ b*(y-x)

omit [NeZero n] in
lemma lipschitz_of_piecewise (c : PeriodicPartition n) (u : PlaneCurve) {b : ℝ}
    (θ : ∀ k : ℤ, ∀ x ∈ c.interval k, ∀ y ∈ c.interval k, x ≤ y→‖u y-u x‖ ≤ b*(y-x)) :
    HasLipschitzBound b u :=
  fun x y l => by
 suffices H : ∀ i j : ℤ, x ∈ c.interval i→y ∈ c.interval j→ i ≤ j→‖u y-u x‖ ≤ b*(y-x) by
   obtain ⟨i, v, h⟩ := c.exists_interval x; obtain ⟨j, p, q⟩ := c.exists_interval y
   have E := c.strictMono.lt_iff_lt.mp (lt_of_le_of_lt (le_trans v l) q)
   exact H i j ⟨v, h.le⟩ ⟨p, q.le⟩ (by omega)
 intro i j
 suffices T :
     ∀ w : ℕ, ∀ x : ℝ, x ∈ c.interval i→∀ y : ℝ, y ∈ c.interval (i+w)→x ≤ y→‖u y-u x‖ ≤ b*(y-x) by
  intro X Y p
  apply T (j-i).toNat _ X _ _ l
  rwa[Int.toNat_of_nonneg (sub_nonneg.mpr p), add_sub_cancel]
 intro w; induction w with
 | zero => simpa using θ i
 | succ w ih =>
  intro x h y q k
  push_cast at q
  rw[←add_assoc] at q
  have E := c.strictMono.monotone (show i + 1 ≤ i + w + 1 by omega)
  have A := θ (i+w+1) (c.knots (i+w+1)) (c.left_mem_interval _) y q q.1
  have B := ih x h (c.knots (i+w+1)) (c.right_mem_interval (i+w)) (le_trans h.2 E)
  exact calc
    _ ≤ ‖u y-u (c.knots (i+w+1))‖+‖u (c.knots (i+w+1))-u x‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by linarith

omit [NeZero n] in
lemma polygonalCurve_sub (c : PeriodicPartition n) (v : ℤ→ℂ) {x y} (p : x ∈ c.interval i)
    (q : y ∈ c.interval i) :
    c.polygonalCurve v y-c.polygonalCurve v x = (y-x) • (((c.knots (i+1)-c.knots i)⁻¹) •
        (v (i+1)-v i)) := by
 simp only [c.polygonalCurve_eq v p, c.polygonalCurve_eq v q, PeriodicPartition.interpolate,
     PeriodicPartition.fraction]
 module

theorem exists_approximation_radius (T : HasPeriodShift f L) (p : ContDiff ℝ ∞ f) (e : ℝ)
    (hem : 0 < e) :
 ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀[NeZero n] (_ : 1/(n : ℝ) < δ), ∃ w : ℝ, w > 0 ∧ ∀ v :
   VertexPerturbation n, (∀j,‖v j‖ ≤ w) → HasLipschitzBound e
   (((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v)) - f) := by
 obtain ⟨δ, m, k⟩ := T.dslope_uniform_bound p (show 0 < e/2 by linarith)
 refine ⟨δ, m, fun n _ b => ⟨e/4 * (1/(n : ℝ)), mul_pos (by linarith)
       (by exact div_pos one_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))),
       fun v h => lipschitz_of_piecewise (uniformPartition n) _ ?_ ⟩⟩
 intro i x hx y hy O
 let a := (uniformPartition n).knots i
 let d := (uniformPartition n).knots (i+1)
 let φ : ℂ := dslope f a d
 let ψ : ℂ := dslope f x y
 have M : a < d := (uniformPartition n).knot_lt_succ i
 let t := v (↑(i+1) : ZMod n)-v i
 have Y : (d-a)⁻¹ • (perturbedSample f (i+1) v-perturbedSample f i v) = φ+(d-a)⁻¹ • t := by
   change (d-a)⁻¹ • ((f d + _) - (f a + _)) = _
   have R : ((f d + v (↑(i+1) : ZMod n)) - (f a +v i)) = (f d-f a)+t := by dsimp[t]; abel
   rw [R, smul_add, ← sub_smul_dslope f a d, inv_smul_smul₀ (sub_pos.mpr M).ne']
 have W :
     ((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v) - f) y -
       ((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v) - f) x =
       (y-x) • ((φ-ψ)+(d-a)⁻¹ • t) := by
   simp only[Pi.sub_apply]; rw [sub_sub_sub_comm _ (f y), polygonalCurve_sub _ _ hx hy, ← sub_smul_dslope f x y]
   change (y-x) • ((d-a)⁻¹ • _) - _ = _
   rw[Y]
   dsimp only[ψ]; module
 have e1 : ‖φ-ψ‖ ≤ e/2 := (k a d M.le (by rw[knot_spacing]; exact b) x hx y hy).le
 have e2 : ‖(d-a)⁻¹ • t‖ ≤ e/2 := by
   rw[norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sub_pos.2 M)), ←div_eq_inv_mul,
       div_le_iff₀ (sub_pos.2 M), show d-a = 1/(n : ℝ) from knot_spacing i ]
   have U : ‖t‖ ≤ ‖v (↑(i+1) : ZMod n)‖ + ‖v i‖ := norm_sub_le ..
   calc
     ‖t‖ ≤ ‖v (↑(i+1) : ZMod n)‖ + ‖v i‖ := U
     _ ≤ (e/4 * (1/(n : ℝ))) + (e/4 * (1/(n : ℝ))) := add_le_add (h _) (h _)
     _ ≤ _ := le_of_eq (by ring)
 have D := norm_add_le (φ - ψ) ((d-a)⁻¹ • t)
 rw [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr O), mul_comm]
 exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr O)

end Mesh
end PolygonalApproximation

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies.PolygonalApproximation

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

namespace Mesh
variable {n : ℕ} [NeZero n] {f : PlaneCurve}

lemma dense_nonvanishing {I : Type*} [Countable I] (G : I→VertexPerturbation n→ℝ)
 (c:∀ i, AnalyticOnNhd ℝ (G i) univ) (x:∀ i: I, ∃ v,G i v ≠ 0) : Dense {v : VertexPerturbation n|∀i, G i v≠0}:= by
 let U:=fun i=> {v | G i v ≠ 0}
 have H : ∀i : I, Dense (U i) := fun i => by
   rw [dense_iff_inter_open]; intro V vobs o
   by_contra! j
   obtain ⟨y, Y⟩ := o
   obtain ⟨z, k⟩ := x i
   apply k
   rw[(c i).eq_of_eventuallyEq (g := (fun _ => 0)) analyticOnNhd_const
       (show G i =ᶠ[𝓝 y] (fun _ => 0) from ?_)]
   filter_upwards [vobs.mem_nhds Y] with w l
   by_contra r
   apply (Set.notMem_empty w)
   exact j ▸ (show w ∈ V∩U i from ⟨l, r⟩)
 rw[show {v|∀i,G i v≠0} = ⋂i,U i from ?_]
 exact dense_iInter_of_isOpen (fun i => isOpen_ne_fun (continuous_iff_continuousAt.mpr
       (fun v => ((c i) v trivial).continuousAt)) continuous_const) H
 ext v; simp [U]

lemma exists_small_nonvanishing {I : Type*} [Countable I] (G : I→VertexPerturbation n→ℝ)
 (c : ∀ i, AnalyticOnNhd ℝ (G i) univ) (x : ∀ i : I, ∃ v, G i v ≠ 0) {δ : ℝ} (ht : 0 < δ) :
 ∃ v : VertexPerturbation n, (∀i,‖v i‖ < δ) ∧ ∀i, G i v ≠ 0 := by
 obtain ⟨v, a, b⟩ :=
   (dense_nonvanishing G c x).inter_open_nonempty (ball 0 δ) isOpen_ball
     (by exact ⟨0, by simpa using ht⟩)
 exact ⟨v, fun i => lt_of_le_of_lt (norm_le_pi_norm ..) ((mem_ball_zero_iff.mp a)), b⟩

def signedArea (i j k : ZMod n) (a b c : ℂ) : VertexPerturbation n→ℝ :=
  fun v => cross ((v j+b)-(v i+a)) ((v k+c)-(v i+a))

lemma analytic_signedArea (i j k : ZMod n) (a b c : ℂ) :
    AnalyticOnNhd ℝ (signedArea i j k a b c) univ := by
 intro v _
 unfold signedArea cross
 simp only [← Complex.reCLM_apply, ← Complex.imCLM_apply]

 have y (i : ZMod n) (c : ℂ) : AnalyticAt ℝ (fun u : VertexPerturbation n => u i + c) v :=
   ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt v).add analyticAt_const
 have U := (y j b).sub (y i a)
 have V := (y k c).sub (y i a)
 exact (((Complex.reCLM.analyticAt _).comp U).mul ((Complex.imCLM.analyticAt _).comp V)).sub
   ((((Complex.imCLM.analyticAt _).comp U).mul ((Complex.reCLM.analyticAt _).comp V)))

omit [NeZero n] in
lemma exists_area_ne_zero (i j k : ZMod n) (r : j ≠ i) (l : k ≠ i) (p : k ≠ j) (a b c : ℂ) :
    ∃ v, signedArea i j k a b c v ≠ 0 := by
 classical
 let B : ZMod n → ℂ := fun t => if t = i then -a else if t = j then 1-b else Complex.I-c
 refine ⟨B, ?_⟩
 simp [signedArea, B, r, l, p, cross]

theorem exists_general_position (n : ℕ) [NeZero n] (f : PlaneCurve) {w : ℝ} (h : 0 < w) :
 ∃ v : VertexPerturbation n, (∀i,‖v i‖ ≤ w) ∧ InGeneralPosition (uniformPartition n)
   ((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v)) := by
 let I := {p : ℤ×ℤ×ℤ // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < p.1+n}
 let A (i : ℤ) := f ((uniformPartition n).knots i)
 let G : I→VertexPerturbation n→ℝ :=
   fun p => signedArea p.1.1 p.1.2.1 p.1.2.2 (A p.1.1) (A p.1.2.1) (A p.1.2.2)
 have B {i j : ℤ} (l : i < j)(p : j < i+n) : (j : ZMod n) ≠ (i : ZMod n) := by
   intro e; have u : (n : ℤ) ∣ j-i := (ZMod.intCast_eq_intCast_iff_dvd_sub i j n).mp e.symm
   have q := Int.le_of_dvd (show 0 < j-i by omega) u; omega
 obtain ⟨v, Q, Y⟩ := exists_small_nonvanishing G (by rintro ⟨⟨i, j, k⟩, l, p, q⟩; apply analytic_signedArea)
    (by rintro ⟨⟨i, j, k⟩, l, p, q⟩; exact exists_area_ne_zero _ _ _ (B l (by omega)) (B (by omega) q) (B p (by omega)) _ _ _) h
 refine ⟨v, fun i => (Q i).le, fun i j k l p q => ?_⟩
 simp only [PeriodicPartition.polygonalCurve_knot]
 simpa only [G, signedArea, A, perturbedSample, add_comm (f _)] using Y (⟨(i, j, k), l, p, q⟩ : I)

end Mesh

end

end OAI.Topology.Schoenflies.PolygonalApproximation

namespace OAI.Topology.Schoenflies.PolygonalApproximation

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

open Mesh
variable {f g : PlaneCurve} {L : ℂ} {n : ℕ} {b t : ℝ}

def interpolateCurves (f g : PlaneCurve) (t : ℝ) : PlaneCurve := fun a => f a + t • ((g - f) a)

lemma interpolateCurves_sub {x y : ℝ} :
    interpolateCurves f g t y-interpolateCurves f g t x = f y - f x +
      (t • ((g - f) y - (g - f) x)) := by
  unfold interpolateCurves; rw[smul_sub]; abel

lemma secant_error_le (w : HasLipschitzBound b (g-f)) (j : t ∈ unitIntervalSet) {x y : ℝ}
    (O : x ≤ y) :
    ‖interpolateCurves f g t y-interpolateCurves f g t x - (f y - f x)‖ ≤ b * (y-x) := by
 rw [interpolateCurves_sub]; simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg j.1]
 exact (mul_le_of_le_one_left (norm_nonneg _) j.2).trans (w x y O)

lemma hasPositiveSecants {b : ℝ} (v : ContDiff ℝ ∞ f) (pos : 0 < b) (q : HasLipschitzBound b (g-f))
    (d : ∀x, b*2 ≤ ‖deriv f x‖) (x t : ℝ) :
    HasPositiveSecants (interpolateCurves f g) t x := by
 let u := deriv f x; let ℓ := innerSL ℝ u
 let k := 3/2*b * ‖u‖
 have e : b*2 ≤ ‖u‖ := d x
 have w : 0<‖u‖ := by linarith
 have R : ℓ u = ‖u‖*‖u‖ := by simp [ℓ,pow_two]
 have W : ‖ℓ‖ = ‖u‖ := innerSL_apply_norm _ u
 have c : ∀ᶠ y : ℝ×ℝ in 𝓝 (x, x), k < ℓ (dslope f y.1 y.2) :=
   (ℓ.continuous.comp (continuous_dslope v)).continuousAt.eventually
    (lt_mem_nhds (show k<ℓ (dslope f x x) by rw[dslope_same]; change k < ℓ u; rw[R]; exact mul_lt_mul_of_pos_right (by linarith) w))
 obtain ⟨U, p, V, q', r⟩ := mem_nhds_prod_iff.mp c
 refine ⟨unitIntervalSet, U∩V, self_mem_nhdsWithin, inter_mem p q', ℓ, k - b * ‖u‖, sub_pos.mpr ?_,
     fun a A y Y z Z o => ?_⟩
 · change b * _ < _ * _; apply mul_lt_mul_of_pos_right _ w; nlinarith
 have j : k ≤ ℓ (dslope f y z) := le_of_lt (r (a := (y, z)) ⟨Y.1, Z.2⟩)
 have S := ℓ.le_opNorm (interpolateCurves f g a z-interpolateCurves f g a y - (f z - f y))
 have D := S.trans (mul_le_mul_of_nonneg_left (secant_error_le q A o) (norm_nonneg ℓ))
 let m := (z-y) * ℓ (dslope f y z)
 have h : ℓ (f z) - ℓ (f y) = m := by
   rw [← map_sub, ← sub_smul_dslope, map_smul]; rfl
 simp only [map_sub, W, Real.norm_eq_abs] at D
 replace D := (neg_le_abs _).trans D
 dsimp[m] at h
 have B := mul_le_mul_of_nonneg_left j (sub_nonneg.mpr o)
 nlinarith

structure IsStabilityRadius (f : PlaneCurve) (b : ℝ) : Prop where
 positive_secants (g : PlaneCurve) (c : HasLipschitzBound b (g-f)) (x t : ℝ) : HasPositiveSecants (interpolateCurves f g) t x
 lower_lipschitz_bound (g : PlaneCurve) (c : HasLipschitzBound b (g-f)) (x t : ℝ) (T : ℝ) (d : T ∈ unitIntervalSet) (l : t ∈ Icc 0 (1/2 : ℝ)) : b * t ≤ ‖interpolateCurves f g T (x+t)-interpolateCurves f g T x‖

lemma exists_stability_radius (T : HasPeriodShift f L) (d : ContDiff ℝ ∞ f) (p : ∀a, deriv f a ≠ 0)
    (o : ∀ x y : ℝ, x < y→y ≤ x+1/2→f x ≠ f y) :
    ∃ b : ℝ, 0 < b ∧ IsStabilityRadius f b := by
 obtain ⟨b, h, K⟩ := T.exists_dslope_lower_bound d p o
 refine ⟨b/2, half_pos h, fun g c x t => (hasPositiveSecants d (half_pos h) c ?_ x t), ?_⟩
 · intro x
   simpa using K x 0 (by norm_num)
 intro g c x t T d p
 have U := K x t p
 have O : x ≤ x+t := by linarith[p.1]
 have j := secant_error_le c d O; let z := interpolateCurves f g T
 have L := norm_le_norm_sub_add (f (x+t)-f x) (z (x+t)-z x)
 rw[norm_sub_rev (_ - _) (_ - _)] at L
 have l : b*t ≤ ‖f (x+t)-f x‖:= calc
   _ ≤ t * ‖dslope f x (x+t)‖ := by simpa only [mul_comm b t] using mul_le_mul_of_nonneg_left U p.1
   _ = _ := by rw [← sub_smul_dslope f x (x+t),add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1]
 simp only [add_sub_cancel_left] at j
 dsimp[z] at L
 linarith

lemma IsStabilityRadius.regularIsotopy (ℓ : IsStabilityRadius f b) (e : 0 < b) (g : PlaneCurve)
    (q : HasLipschitzBound b (g-f)) (d : ContDiff ℝ ∞ f) (h : Periodic f 1) (c : Continuous g)
    (r : Periodic g 1) :
    RegularIsotopy (interpolateCurves f g) := by
 refine ⟨(d.continuous.comp continuous_snd |>.add (continuous_fst.smul
         ((c.comp continuous_snd).sub (d.continuous.comp continuous_snd)))).continuousOn,
     fun T v => ?_, fun T _ x => ℓ.positive_secants g q x T⟩
 refine { period x := by simp only [interpolateCurves, Pi.sub_apply, h x, r x], cont := (d.continuous.add ((continuous_const (y := T)).smul (c.sub d.continuous))), injective_mod_period := ?_ }
 intro x y m u H
 by_cases k : y-x ≤ 1/2
 · have J := ℓ.lower_lipschitz_bound g q x (y-x) T v ⟨by linarith, k⟩
   rw [add_sub_cancel, H, sub_self, norm_zero] at J
   nlinarith
 have R : interpolateCurves f g T (x+1) = interpolateCurves f g T x := by simp only[interpolateCurves,Pi.sub_apply,r x,h x]
 have J := ℓ.lower_lipschitz_bound g q y (x+1-y) T v (show _ ∈ _ from ⟨by linarith, by linarith⟩)
 rw [add_sub_cancel, R, H, sub_self, norm_zero] at J
 nlinarith

lemma exists_fine_partition (δ : ℝ) (H : 0 < δ) : ∃ n : ℕ, 3 ≤ n ∧ 1/(n : ℝ) < δ := by
 obtain ⟨n, h⟩ := exists_nat_gt (1/δ)
 use n+3, by omega
 rw [div_lt_iff₀ (by exact_mod_cast Nat.zero_lt_succ (n+2) : (0 : ℝ) < (n+3 : ℕ))]
 rw [div_lt_iff₀ H] at h
 push_cast; nlinarith

lemma exists_polygonal_approximation : HasPolygonalApproximation := by
 intro f p d u
 have t : HasPeriodShift f 0 := fun x => by rw[p.period]; simp
 obtain ⟨b, B, J⟩ :=
   exists_stability_radius t d u (fun x y h k => p.injective_mod_period _ _ h (by linarith))
 obtain ⟨δ, E, K⟩ := exists_approximation_radius t d b B
 obtain ⟨n, a, e⟩ := exists_fine_partition δ E
 have : NeZero n := ⟨by omega⟩
 obtain ⟨w, m, h⟩ := @K n _ e
 obtain ⟨v, W, s⟩ := exists_general_position n f m
 let g := (uniformPartition n).polygonalCurve (fun i => perturbedSample f i v)
 let c := (uniformPartition n).continuous_polygonalCurve (fun i => perturbedSample f i v)
 have r : Periodic g 1 := fun x => by exact ((polygonalCurve_add_period (uniformPartition n) (perturbedSample_add_period f · t _)) x).trans (add_zero _)
 have j := J.regularIsotopy B g (h v W) d p.period c r
 have L : interpolateCurves f g 1 = g := by ext x; simp [interpolateCurves]
 exact ⟨n, uniformPartition n, g, a, ⟨interpolateCurves f g, j, by ext x; simp [interpolateCurves], L⟩, L ▸ j.curve 1 (right_mem_Icc.mpr zero_le_one), (uniformPartition n).piecewiseLinear_polygonalCurve _, s⟩

end

end OAI.Topology.Schoenflies.PolygonalApproximation

end

section

namespace OAI.Topology.Schoenflies

noncomputable section
open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex RealInnerProductSpace

variable {n : ℕ} {f : PlaneCurve} {c : PeriodicPartition n}
namespace PeriodicPartition
variable (c)

def slope (f : PlaneCurve) (k : ℤ) : ℂ :=
  (c.knots (k+1) - c.knots k)⁻¹ • (f (c.knots (k+1))-f (c.knots k))

end PeriodicPartition

namespace IsPiecewiseLinear
variable (u : IsPiecewiseLinear c f)
include u
lemma sub_eq_smul_slope {x y : ℝ} {k : ℤ} (h : x ∈ c.interval k) (p : y ∈ c.interval k) :
    f x - f y = (x-y) • c.slope f k := by
 rw [show f x = c.interpolate (f∘c.knots) k x from (congrFun u.eq_polygonalCurve x).trans
     (c.polygonalCurve_eq _ h), show f y = c.interpolate (f∘c.knots) k
     y from (congrFun u.eq_polygonalCurve y).trans (c.polygonalCurve_eq _ p)]
 unfold PeriodicPartition.slope PeriodicPartition.interpolate PeriodicPartition.fraction; dsimp only [Function.comp_apply]
 field_simp [(sub_pos.mpr (c.knot_lt_succ k)).ne']; module

lemma norm_slope_pos (hn : 2 ≤ n) (t : IsJordanCurve f) (k : ℤ) : 0 < ‖c.slope f k‖ := by
 apply norm_pos_iff.mpr
 intro z
 apply t.injective_mod_period _ _ (c.knot_lt_succ k) _ (sub_eq_zero.mp
     ((u.sub_eq_smul_slope (c.left_mem_interval _) (c.right_mem_interval _)).trans (by simp [z])))
 rw [← c.add_period]
 exact c.strictMono (show k+1 < k+n by omega)

open RealInnerProductSpace in
private lemma slopes_not_opposite {k l : ℤ} (h : k+1 = l) (N : 3 ≤ n) (q : IsJordanCurve f) :
    ‖c.slope f l‖ • c.slope f k ≠ ‖c.slope f k‖ • (-c.slope f l) := by
 intro Z
 let m := c.knots l
 let U := c.knots k; let V := c.knots (l+1)
 let P := c.slope f k; let Q := c.slope f l
 have z : ‖Q‖ • P = -(‖P‖ • Q) := by rw [← smul_neg]; exact Z
 have a : 0 < ‖P‖ := u.norm_slope_pos (by omega) q _
 have b : 0 < ‖Q‖ := u.norm_slope_pos (by omega) q _
 let x := (m-U)/‖Q‖
 let y := (V-m)/‖P‖
 have m0 : U < m := c.strictMono (show k < l by omega)
 have m1 : m < V := c.knot_lt_succ l
 have m2 : V < U+1 := by
   change c.knots (l+1) < c.knots k+1
   rw [← c.add_period]; apply c.strictMono; omega
 let t := min x y
 have p : 0 < t := lt_min (div_pos (sub_pos.mpr m0) b) (div_pos (sub_pos.mpr m1) a)
 let r := m-t*‖Q‖
 let s := m+t*‖P‖
 have i0 : r < m := sub_lt_self _ (mul_pos p b)
 have i1 : m < s := lt_add_of_pos_right _ (mul_pos p a)
 have i2 : U ≤ r := by
    dsimp only [r]; linarith [(le_div_iff₀ b).mp (show t ≤ x from min_le_left ..)]
 have i3 : s ≤ V := by
    dsimp only [s]; linarith [(le_div_iff₀ a).mp (show t ≤ y from min_le_right ..)]
 have t' := u.sub_eq_smul_slope (c.left_mem_interval l) (show s ∈ c.interval l from ⟨i1.le, i3⟩)
 have x' :=
   u.sub_eq_smul_slope (c.right_mem_interval k) (show r ∈ c.interval k from ⟨i2, h ▸ i0.le⟩)
 apply q.injective_mod_period r s (by linarith) (by linarith)
 rw [h] at x'
 change f m-f r = _ • P at x'
 change f m-f s = _ • Q at t'
 apply sub_right_inj.mp (show f m-f r = f m-f s from ?_)
 rw [t', x', show m-r = t * ‖Q‖ by dsimp only [r];ring, show m-s = -(t*‖P‖) by dsimp only [s];ring]
 simp only [mul_smul, z, neg_smul, smul_neg]

lemma exists_positive_projection (t : IsJordanCurve f) (N : 3 ≤ n) (k l : ℤ) (d : k+1 = l) :
    ∃ ℓ : ℂ→L[ℝ]ℝ,
     0 < ℓ (c.slope f k) ∧ 0 < ℓ (c.slope f l) := by
 let a := c.slope f k
 let b := c.slope f l
 have P := u.slopes_not_opposite d N t
 have q : ‖a‖*‖b‖+⟪a, b⟫ > 0 := by
   have h : ⟪a, -b⟫< ‖a‖*‖-b‖ := inner_lt_norm_mul_iff_real.mpr (by rw [norm_neg]; exact P)
   rw [norm_neg, inner_neg_right] at h; linarith
 have i : 0 < ‖a‖ := u.norm_slope_pos (by omega) t _
 have j : 0 < ‖b‖ := u.norm_slope_pos (by omega) t _
 refine ⟨innerSL ℝ (‖b‖ • a + ‖a‖ • b), ?_, ?_⟩
 · change 0 < ⟪_, a⟫
   rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, real_inner_comm a b]; nlinarith
 change 0<⟪_, b⟫
 rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm]; nlinarith

end IsPiecewiseLinear

private lemma slope_bound_on_intervals {F : ℝ→PlaneCurve} (k l : ℤ) (i : k+1 = l) (t : ℝ)
    (S : IsPiecewiseLinear c (F t))
    {ℓ : ℂ→L[ℝ]ℝ} {e : ℝ} (p : e ≤ ℓ (c.slope (F t) k)) (q : e ≤ ℓ (c.slope (F t) l)) :
    ∀ x ∈ Set.Icc (c.knots k) (c.knots (l+1)), ∀ y ∈ Set.Icc (c.knots k) (c.knots (l+1)),
      x ≤ y → e*(y-x) ≤ ℓ (F t y)-ℓ (F t x) := by
 have K {r : ℤ}{x y : ℝ} (u : e≤ℓ (c.slope (F t) r)) (h : x ∈ c.interval r) (w : y ∈ c.interval r)
     (p : x ≤ y) :
    e*(y-x) ≤ ℓ (F t y)-ℓ (F t x) := by
   rw [←map_sub, S.sub_eq_smul_slope w h, map_smul, smul_eq_mul]; nlinarith
 intro x m y n d
 by_cases v : x ≥ c.knots l
 · exact K q ⟨v, m.2⟩ ⟨v.trans d, n.2⟩ d
 push Not at v
 rcases le_total y (c.knots l) with e|u
 · exact K p (show x ∈ c.interval k from ⟨m.1, i ▸ v.le⟩) ⟨n.1, i ▸ e⟩ d
 have h :=
   K p (show x ∈ c.interval k from ⟨m.1, i ▸ v.le⟩) (show c.knots l ∈
       c.interval k from i ▸ c.right_mem_interval _) v.le
 have w := K q (c.left_mem_interval l) (show y ∈ c.interval l from ⟨u, n.2⟩) u
 linarith

lemma RegularIsotopy.of_piecewiseLinear {F : ℝ→ PlaneCurve} (d : 3 ≤ n)
    (U : ∀ t ∈ unitIntervalSet, IsPiecewiseLinear c (F t)) (V : ∀t ∈ unitIntervalSet,
      IsJordanCurve (F t))
    (q : ContinuousOn (Function.uncurry F) (unitIntervalSet ×ˢ univ)) : RegularIsotopy F := by
 refine ⟨q, V, fun t v s => ?_⟩
 obtain ⟨i, a, k⟩ := c.exists_interval s
 obtain ⟨ℓ, x, y⟩ := (U t v).exists_positive_projection (V t v) d (i-1) i (by omega)
 let Q := min (ℓ (c.slope (F t) (i-1))) (ℓ (c.slope (F t) i))/2
 have p : 0 < Q := half_pos (lt_min x y)
 have j (x : ℤ) : ContinuousOn (fun t => ℓ (c.slope (F t) x)) unitIntervalSet := by
    have z (u : ℝ) : ContinuousOn (fun t => F t u) unitIntervalSet :=
      q.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, mem_univ _⟩)
    exact ℓ.continuous.comp_continuousOn ((show ContinuousOn (fun t :
            ℝ => (c.knots (x+1)-c.knots x)⁻¹) _ from continuousOn_const).smul
        ((z (c.knots (x+1))).sub (z (c.knots x))))
 let N:Set ℝ:= unitIntervalSet ∩ {t| Q<ℓ (c.slope (F t) (i-1)) ∧ Q<ℓ (c.slope (F t) i)}
 let M := Ioo (c.knots (i-1)) (c.knots (i+1))
 refine ⟨N, M, ?_, Ioo_mem_nhds ((c.strictMono (show i-1 < i by omega)).trans_le a) k, ℓ, Q, p, ?_⟩
 · apply inter_mem self_mem_nhdsWithin
   have H : Q < min (ℓ (c.slope (F t) (i-1))) (ℓ (c.slope (F t) i)) := by unfold Q at *; linarith
   filter_upwards [(j (i-1) t v) (Ioi_mem_nhds (lt_min_iff.mp H).1),
       (j i t v) (Ioi_mem_nhds (lt_min_iff.mp H).2)] with t h v using And.intro h v
 · intro t w u U' v' vZ
   exact slope_bound_on_intervals (i-1) i (by omega) t (U t w.1) w.2.1.le w.2.2.le u
     (Ioo_subset_Icc_self U') v' (Ioo_subset_Icc_self vZ)

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

variable {f g h : PlaneCurve}

lemma HasPositiveSecants.reparam {a : ℝ→ ℝ} {F : ℝ→PlaneCurve} {t x : ℝ}
    (s : HasPositiveSecants F (a t) x)
   (q : Tendsto a (𝓝[unitIntervalSet] t) (𝓝[unitIntervalSet] (a t))) : HasPositiveSecants
     (F∘a) t x := by
 obtain ⟨N, M, v, m, ℓ, e, u, h⟩ := s
 exact ⟨a ⁻¹' N, M, q v, m, ℓ, e, u, fun t k => h _ k⟩

lemma RegularIsotopy.reparam {F : ℝ→ PlaneCurve} (f : RegularIsotopy F) {a : ℝ→ℝ}
    (c : ContinuousOn a unitIntervalSet) (d : MapsTo a unitIntervalSet unitIntervalSet) :
    RegularIsotopy (F∘a) := by
 refine ⟨?_, fun t k => f.curve _ (d k), fun t k x => (f.positive_secants _ (d k) x).reparam ?_⟩
 · exact f.cont.comp ( (c.comp continuous_fst.continuousOn mapsTo_fst_prod).prodMk
       continuous_snd.continuousOn) (fun z k => ⟨d k.1, k.2⟩ )
 · exact (c t k).tendsto_nhdsWithin d

private def startTime (t : ℝ) : ℝ := min 1 (3*t)

private def endTime (t : ℝ) : ℝ := max 0 (3*t-2)

private theorem startTime_mapsTo : MapsTo startTime unitIntervalSet unitIntervalSet := by
 intro t v; exact ⟨le_min zero_le_one (by linarith [v.1]), min_le_left ..⟩

private theorem endTime_mapsTo : MapsTo endTime unitIntervalSet unitIntervalSet := by
 intro t v; exact ⟨le_max_left .., max_le zero_le_one (by linarith [v.2])⟩

private lemma RegularIsotopy.positive_secants_congr {F G : ℝ→PlaneCurve} {r : ℝ} {p : Set ℝ}
    (q : EqOn F G p)
      {x : ℝ} (s : HasPositiveSecants F x r) (h : p∈𝓝[unitIntervalSet] x) :
        HasPositiveSecants G x r := by
  obtain ⟨N, M, v, m, l, e, u, k⟩ := s
  exact ⟨N∩p, M, inter_mem v h, m, l, e, u, fun t v => by rw[← q v.2]; exact k t v.1⟩

lemma RegularlyIsotopic.trans (p : RegularlyIsotopic f g) (q : RegularlyIsotopic g h) :
    RegularlyIsotopic f h := by
 classical
 obtain ⟨F, a, b, c⟩ := p
 obtain ⟨G, u, v, l⟩ := q
 let F' := F ∘ startTime; let G' := G ∘ endTime
 have f0 : RegularIsotopy F' := a.reparam (by unfold startTime; fun_prop) startTime_mapsTo
 have f1 : RegularIsotopy G' := u.reparam (by unfold endTime; fun_prop) endTime_mapsTo
 let V := fun x : ℝ => if x ≤ 1/2 then F' x else G' x
 have cau {x : ℝ} (h : x < 2/3 ∧ 1/3 < x) : F' x = G' x := by
   dsimp [F', G', startTime, endTime]
   rw [min_eq_left (by linarith [h.2]), max_eq_left (by linarith [h.1]), c, v]
 have P : EqOn F' V (Iio (2/3)) := by
   intro x u
   by_cases p : x ≤ 1/2
   · exact (if_pos p).symm
   exact Eq.trans (cau (show x < 2/3 ∧ 1/3 < x from ⟨u, by linarith [lt_of_not_ge p]⟩))
     (if_neg p).symm
 have Q : EqOn G' V (Ioi (1/3)) := by
   intro x u
   by_cases p : x ≤ 1/2
   · exact Eq.trans (cau (show x < 2/3 ∧ 1/3 < x from ⟨by linarith, u⟩)).symm (if_pos p).symm
   exact (if_neg p).symm
 refine ⟨V, ⟨?_, fun x i => ?_, fun x i y => ?_⟩, ?_, ?_⟩
 · intro z h
   by_cases q : z.1 ≤ 1/2
   · apply (f0.cont z h).congr_of_eventuallyEq_of_mem _ h
     filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt
           (Iio_mem_nhds (show z.1 < 2/3 by linarith)))] with t j
     exact (congrFun (P j) t.2).symm
   · apply (f1.cont z h).congr_of_eventuallyEq_of_mem _ h
     filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt
           (Ioi_mem_nhds (show 1/3 < z.1 by linarith [lt_of_not_ge q])))] with t j
     exact (congrFun (Q j) t.2).symm
 · by_cases p : x ≤ 1/2
   · rw [← P (show x < 2/3 by linarith)]; exact f0.curve _ i
   rw [← Q (show 1/3 < x by linarith [lt_of_not_ge p])]; exact f1.curve _ i
 · by_cases p : x ≤ 1/2
   · exact RegularIsotopy.positive_secants_congr P (f0.positive_secants _ i y)
       (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
   exact RegularIsotopy.positive_secants_congr Q (f1.positive_secants _ i y)
     (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith [lt_of_not_ge p])))
 · dsimp [V, F', startTime]; norm_num [b]
 dsimp [V, G', endTime]; norm_num [l]

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open scoped ContDiff NNReal _root_.Topology Function Complex
open Set Function Filter _root_.Topology Metric
noncomputable section

variable {n : ℕ} {c : PeriodicPartition n} {f g h : PlaneCurve}

private def earFraction (c : PeriodicPartition n) : ℝ :=
  (c.knots 0 - c.knots (-1))/(c.knots 1 - c.knots (-1))

private def chordPoint (c : PeriodicPartition n) (f : PlaneCurve) : ℂ :=
  (1 - earFraction c) • f (c.knots (-1)) + earFraction c • f (c.knots 1)

private theorem earFraction_mem (c : PeriodicPartition n) : earFraction c ∈ Ioo 0 1 := by
 have X : c.knots (-1) < c.knots 1 := c.strictMono (by norm_num)
 exact ⟨div_pos (sub_pos.mpr (c.strictMono (by norm_num))) (sub_pos.mpr X),
     (div_lt_one (sub_pos.mpr X)).mpr (by linarith [c.strictMono (show (0 : ℤ) < 1 by norm_num)])⟩

private def flattenedVertex (c : PeriodicPartition n) (f : PlaneCurve) (k : ℤ) : ℂ := by
 classical exact if f (c.knots k) = f (c.knots 0) then chordPoint c f else f (c.knots k)

private theorem flattenedVertex_periodic {c : PeriodicPartition n} (p : Periodic f 1) :
    Periodic (flattenedVertex c f) (n : ℤ) := by
 intro i; simp only [flattenedVertex, c.add_period, p (c.knots i)]

private theorem flattenedVertex_of_ne (x : IsJordanCurve f) {i : ℤ} (h : 0 < i) (v : i < (n : ℤ)) :
    flattenedVertex c f i = f (c.knots i) := by
 have t : i < (0:ℤ)+n := by simpa using v
 exact if_neg ((x.injective_mod_period _ _ (c.strictMono h)
       ((c.add_period 0) ▸ (c.strictMono t))).symm)

@[simp] private theorem flattenedVertex_zero (c : PeriodicPartition n) (f : PlaneCurve) :
    flattenedVertex c f 0 = chordPoint c f := by
  simp[flattenedVertex]

@[simp] private theorem flattenedVertex_one (r : IsJordanCurve f) (h : 3 ≤ n) :
    flattenedVertex c f 1 = f (c.knots 1) :=
  flattenedVertex_of_ne r (by norm_num) (by omega)

@[simp] private theorem flattenedVertex_neg_one (r : IsJordanCurve f) (h : 3 ≤ n) :
    flattenedVertex c f (-1) = f (c.knots (-1)) := by
 have t : (0:ℤ)< -1+n := by omega
 exact if_neg (r.injective_mod_period _ _ (c.strictMono (by norm_num))
     ((c.add_period (-1)) ▸ c.strictMono t))

private abbrev flattenEar (c : PeriodicPartition n) (f : PlaneCurve) :=
  c.polygonalCurve (flattenedVertex c f)

private lemma flattenEar_off_arc (q : IsJordanCurve f) (u : IsPiecewiseLinear c f) (r : 3 ≤ n) :
 EqOn (flattenEar c f) f (Icc (c.knots 1) (c.knots (-1+n))) := by
 intro x hx
 obtain ⟨k, h, v⟩ := c.exists_interval x
 have kl : (1 : ℤ) ≤ k := by
    have H : 1 < k+1 := c.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hx.1 v)
    omega
 have ku : k ≤ -1+n := c.strictMono.le_iff_le.mp (h.trans hx.2)
 rcases lt_or_eq_of_le ku with i|i
 · let h0 : x ∈ c.interval k := ⟨h, v.le⟩
   refine (c.polygonalCurve_eq _ h0).trans (Eq.trans ?_
       (((congrFun u.eq_polygonalCurve x).trans (c.polygonalCurve_eq _ h0)).symm))
   simp only [PeriodicPartition.interpolate, Function.comp_apply, flattenedVertex_of_ne (c := c)
       (i := k) q (by omega) (by omega), flattenedVertex_of_ne (c := c) (i := k+1) q (by omega)
       (by omega)]
 subst k
 have v0 : x = c.knots (-1+n) := le_antisymm hx.2 h
 unfold flattenEar; rw [v0, c.polygonalCurve_knot]; exact flattenedVertex_of_ne q (by omega) (by omega)

private lemma slope_flattenEar (k : ℤ) (q : IsJordanCurve f) (_u : IsPiecewiseLinear c f)
    (r : 3 ≤ n)
   (h : k = -1 ∨ k = 0) : c.slope (flattenEar c f) k = (c.knots 1-c.knots (-1))⁻¹ •
     (f (c.knots 1)-f (c.knots (-1))) := by
 unfold PeriodicPartition.slope
 let K := c.knots 0 - c.knots (-1); let L := c.knots 1 - c.knots 0
 have A : 0 < K := sub_pos.mpr (c.strictMono (by norm_num)); have B : 0 < L := sub_pos.mpr (c.strictMono (by norm_num));
 have e : c.knots 1-c.knots (-1)=K+L := by dsimp[K,L]; ring
 have T : 0<K+L:=by linarith
 rcases h with h|h
 · subst h; simp only [Int.reduceNeg, neg_add_cancel, c.polygonalCurve_knot, flattenedVertex_neg_one q r, flattenedVertex_zero, chordPoint, earFraction]
   rw [e]; change K⁻¹ • ((1-(K/(K+L))) • _ + (K/(K+L)) • _- _) = _
   have h {y z : ℂ} : K⁻¹ • ((1-(K/(K+L))) • y + (K/(K+L)) • z-y) = (K+L)⁻¹ • (z-y) := by
     apply Complex.ext <;> simp only [Complex.smul_im, Complex.sub_im, Complex.add_im, Complex.smul_re, Complex.sub_re, Complex.add_re, smul_eq_mul] <;> field_simp <;> ring
   exact h
 subst h; simp only [zero_add, c.polygonalCurve_knot, flattenedVertex_zero, flattenedVertex_one q r, chordPoint, earFraction]
 rw [e]; change L⁻¹ • (_-((1-(K/(K+L))) • _ + (K/(K+L)) • _)) = _
 have h {y z : ℂ} : L⁻¹ • (z-((1-(K/(K+L))) • y + (K/(K+L)) • z)) = (K+L)⁻¹ • (z-y) := by
    apply Complex.ext <;> simp only [Complex.smul_im, Complex.sub_im, Complex.add_im, Complex.smul_re, Complex.sub_re, Complex.add_re, smul_eq_mul] <;> field_simp <;> ring
 exact h

lemma IsPiecewiseLinear.flattenEar_sub {f : PlaneCurve} (u : IsPiecewiseLinear c f)
    (p : IsJordanCurve f) (r : 4 ≤ n)
   {x y : ℝ} (h : x ∈ Set.Icc (c.knots (-1)) (c.knots 1))(j : y ∈ Set.Icc (c.knots (-1))
       (c.knots 1)) :
   flattenEar c f x - flattenEar c f y =
      (x-y) • ( (c.knots 1-c.knots (-1))⁻¹ • (f (c.knots 1)-f (c.knots (-1)))) := by
 let g := flattenEar c f; let v := ((c.knots 1-c.knots (-1))⁻¹ • (f (c.knots 1)-f (c.knots (-1))))
 have A (x : ℝ) (h : x ∈ Set.Icc (c.knots (-1)) (c.knots 1)) :
     g x = g (c.knots 0)+(x-c.knots 0) • v := by
   have S {k} (a : k = -1 ∨ k = 0) (w : x ∈ c.interval k) (m : c.knots 0 ∈ c.interval k) :
       g x-g (c.knots 0) = (x-c.knots 0) • v := by
     rw [(c.piecewiseLinear_polygonalCurve (flattenedVertex c f)).sub_eq_smul_slope w m]
     exact congrArg _ (slope_flattenEar k p u (by omega) a)

   rcases le_total x (c.knots 0) with k|k
   all_goals rw [add_comm (g (c.knots 0))]

   · exact eq_add_of_sub_eq (S (Or.inl rfl) (show x ∈ c.interval (-1) from ⟨h.1, by simpa using k⟩)
         (by simpa only [neg_add_cancel] using c.right_mem_interval (-1)))
   · exact eq_add_of_sub_eq (S (Or.inr rfl) (show x ∈ c.interval 0 from ⟨k, by simpa using h.2⟩)
         (c.left_mem_interval 0))
 change g x-g y = (x-y) • v
 rw [A x h, A y j, show x-y = (x-c.knots 0)-(y-c.knots 0) by ring]; module

namespace DualBasis
variable {v w : ℂ} {e f : ℝ}

lemma exists_functional (d : cross v w ≠ 0) (x y : ℝ) : ∃ ξ : ℂ→L[ℝ]ℝ, ξ v = x ∧ ξ w = y := by
 let a : ℝ := x*w.im-y*v.im
 let b : ℝ := v.re*y-w.re*x
 refine ⟨(a/cross v w) • Complex.reCLM + (b/cross v w) • Complex.imCLM, ?_, ?_⟩
 all_goals simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
 all_goals field_simp
 all_goals dsimp [cross, a, b]; ring

end DualBasis

private lemma ne_of_injOn {x : ℝ} (p : Periodic f 1) (h : InjOn f (Ico x (x+1))) {a b : ℝ}
    (u : a < b) (v : b < a+1) :
    f a ≠ f b := by
 intro e

 let k : ℤ := ⌊a-x⌋
 have m : x≤ a-(k:ℝ) := by dsimp[k]; linarith [Int.floor_le (a-x)]
 have w : a-(k:ℝ)< x+1:= by dsimp[k]; linarith [Int.lt_floor_add_one (a-x)]
 have R (x : ℝ)(k : ℤ) : f (x-(k : ℝ)) = f x := by
   simpa [sub_eq_add_neg, zsmul_eq_mul] using p.zsmul (-k) x
 by_cases n : b-(k : ℝ) < x+1
 · exact (show a - k ≠ b-(k : ℝ) from by intro h; linarith) (h ⟨m, w⟩ ⟨by linarith, n⟩ (by rwa [R, R]))
 have j : b-(k+1 : ℤ) ∈ Ico x (x+1) := by
   push Not at n
   push_cast; constructor <;> linarith
 have X := h ⟨m, w⟩ j (show f _ = f _ by rwa[R, R]); push_cast at X; linarith

private lemma exists_chord_projection (x : IsJordanCurve f) (u : IsPiecewiseLinear c f)
    (k : InGeneralPosition c f) (h : 4 ≤ n) :
 ∃ ℓ : ℂ→L[ℝ]ℝ, ∀ t ∈ Icc (c.knots (-1)) (c.knots 1),
    ℓ (f t) = ℓ (f (c.knots (-1)))+(t-c.knots (-1)) ∧ ℓ (flattenEar c f t)=ℓ (f t) := by
 let A := f (c.knots (-1)); let B := f (c.knots 0); let C := f (c.knots 1)
 obtain ⟨ℓ, L, H⟩ :
     ∃ ℓ : ℂ→L[ℝ]ℝ, ℓ (B-A) = c.knots 0-c.knots (-1) ∧ ℓ (C-A) = c.knots 1-c.knots (-1) :=
   DualBasis.exists_functional (k (-1) 0 1 (by norm_num) (by norm_num) (by omega)) _ _
 have a : flattenEar c f (c.knots (-1))=A := by unfold flattenEar; rw [PeriodicPartition.polygonalCurve_knot, flattenedVertex_neg_one x (by omega)]
 have v (t : ℝ)(b : t ∈ Set.Icc (c.knots (-1)) (c.knots 1)) :
     ℓ (flattenEar c f t) = ℓ A + (t-c.knots (-1)) := by
   have y := u.flattenEar_sub x h b (left_mem_Icc.mpr (c.strictMono.monotone (by norm_num)))
   have j : ℓ (f (c.knots 1)-f (c.knots (-1))) = _ := H
   rw [← a]
   have z := congrArg ℓ y
   simp only [map_sub, map_smul, smul_eq_mul] at L H z j
   have Q : c.knots 1 - c.knots (-1) ≠ 0 := (sub_pos.mpr (c.strictMono (by norm_num))).ne'
   unfold A B C at *
   rw[j, inv_mul_cancel₀ Q, mul_one] at z; linarith
 refine ⟨ℓ, fun t b => ?_⟩
 have R : ℓ (f t) = ℓ (f (c.knots (-1))) + (t-c.knots (-1)) := by
    have M {k : ℤ} (h : ℓ (c.slope f k) = 1) (v : t ∈ c.interval k) :
        ℓ (f t)=ℓ (f (c.knots k))+ (t-c.knots k) := by
       rw [← sub_eq_iff_eq_add']
       have m := congrArg ℓ (u.sub_eq_smul_slope v (c.left_mem_interval k)); simp only [map_sub, map_smul, h, smul_eq_mul, mul_one] at m; linarith
    rcases le_total t (c.knots 0) with p|q
    · have U : ℓ (c.slope f (-1)) = 1 := by
         unfold PeriodicPartition.slope; simp only [neg_add_cancel, map_smul, smul_eq_mul]
         erw [L]; exact inv_mul_cancel₀ (sub_pos.mpr (c.strictMono (by norm_num))).ne'
      exact M U ⟨b.1, by simpa using p⟩
    · have L' : c.knots 0-c.knots (-1) = ℓ (f (c.knots 0))-ℓ (f (c.knots (-1))) :=
        ((map_sub ℓ B A).symm.trans L).symm
      have H' : ℓ (f (c.knots 1))- ℓ (f (c.knots 0)) = c.knots 1-c.knots 0 := by
         have B : ℓ (f (c.knots 1))-ℓ (f (c.knots (-1))) = c.knots 1-c.knots (-1) := (map_sub ℓ C A).symm.trans H; linarith
      have U : ℓ (c.slope f 0) = 1 := by
         unfold PeriodicPartition.slope; simp only [zero_add, map_smul, smul_eq_mul, map_sub, H']; exact inv_mul_cancel₀ (sub_pos.mpr (c.strictMono (by norm_num))).ne'
      rw[M U (show t ∈ c.interval 0 from ⟨q, by simpa using b.2⟩)]
      linarith
 exact ⟨R, (v t b).trans R.symm⟩

private lemma mem_earTriangle (r : 4 ≤ n) (q : IsJordanCurve f) (k : IsPiecewiseLinear c f) (t : ℝ)
    (u : t ∈ Set.Icc (c.knots (-1)) (c.knots 1)) :
    f t ∈ earTriangle c f 0 ∧ flattenEar c f t ∈ earTriangle c f 0 := by
 let U := earTriangle c f 0
 let A := c.knots (-1); let Z := c.knots 0; let B := c.knots 1
 have Q := convex_convexHull ℝ ({f A, f Z, f B} : Set ℂ)
 have D : convexHull ℝ ({f A,f Z,f B} : Set ℂ)=U := by simp [A,B,Z,U,earTriangle]
 rw [D] at Q
 have I {x : ℝ}(p : x ∈ ({A, Z, B} : Set ℝ)) : f x ∈ U := by
    rw [←D]; apply subset_convexHull; rcases (show x=A∨x=Z∨x=B from p) with p|p|p <;> simp [p]
 have J {x : ℤ} {L : PlaneCurve} (u : t ∈ c.interval x)(h : IsPiecewiseLinear c L)(v :
       L (c.knots x) ∈ U)(w : L (c.knots (x+1)) ∈ U) :
     L t ∈ U := by
    have Q0 := c.fraction_mem u
    have s := Q v w (sub_nonneg.mpr Q0.2) Q0.1 (sub_add_cancel ..)
    rw [←(h.affine_on_interval x _ Q0)] at s; exact (c.point_fraction t x) ▸ s
 have e (i : ℤ) : flattenEar c f (c.knots i) = flattenedVertex c f i := c.polygonalCurve_knot ..
 have m : flattenedVertex c f 0 ∈ U := by
   obtain ⟨p, v⟩ := earFraction_mem c
   rw [flattenedVertex_zero]; exact Q (I (.inl rfl)) (I (.inr (.inr rfl))) (sub_nonneg.mpr v.le) p.le (sub_add_cancel ..)
 rcases le_total t Z with p|p
 · have u : t ∈ c.interval (-1) := ⟨u.1, by simpa [Z] using p⟩
   constructor
   · refine J u k (I (.inl rfl)) (I (.inr (.inl ?_))); simp [Z]
   refine J u (c.piecewiseLinear_polygonalCurve _) ?_ ?_
   · rw[e, flattenedVertex_neg_one q (by omega)]; exact I (.inl rfl)
   rw[e]; simpa only [neg_add_cancel] using m
 have v : t ∈ c.interval 0 := ⟨p, by simpa using u.2⟩
 constructor
 · exact J v k (I (.inr (.inl rfl))) (by simpa only [zero_add] using I (x := B) (.inr (.inr rfl)))
 refine J v (c.piecewiseLinear_polygonalCurve _) ?_ ?_
 · rw [e]; exact m
 rw [e, zero_add, flattenedVertex_one q (by omega)]; exact I (.inr (.inr rfl))

private def flattening (c : PeriodicPartition n) (f : PlaneCurve) (r : ℝ) : PlaneCurve :=
  (1-r)• f + r • flattenEar c f

private lemma flattening_periodic (h : IsJordanCurve f) (r : ℝ) :
    Periodic (flattening c f r) 1 := by
 intro z; simp only [flattening, Pi.add_apply, Pi.smul_apply, h.period z, (c.periodic_polygonalCurve _ (flattenedVertex_periodic h.period)) z]

private lemma eq_of_eq_at_time (h : IsJordanCurve f) (p : IsPiecewiseLinear c f) (r : 4 ≤ n)
    (t : ℝ) :
    EqOn (flattening c f t) f (Set.Icc (c.knots 1) (c.knots (-1+n))) := by
 intro x k; simp only [flattening, Pi.add_apply, Pi.smul_apply, flattenEar_off_arc h p (by omega) k]
 module

private lemma flattening_injective {t : ℝ} (x : t ∈ unitIntervalSet) (u : IsPiecewiseLinear c f)
    (p : IsJordanCurve f)
    (k : InGeneralPosition c f) (h : 4 ≤ n) (d : IsEar c f 0) : ∀ a b : ℝ, a < b → b < a+1 →
      flattening c f t a ≠ flattening c f t b := by
 let A := c.knots (-1); let X := c.knots 1; let Y := c.knots (-1+n)
 obtain ⟨ℓ, L⟩ := exists_chord_projection p u k h
 have M (s : ℝ) (v : s ∈ Set.Icc A X) : ℓ (flattening c f t s) = ℓ (f A)+ (s-A) := by
    have H := L s v; simp only [flattening, Pi.add_apply, Pi.smul_apply, map_add, map_smul, H.2, H.1, smul_eq_mul]; dsimp only [A]; ring
 have Z (s : ℝ)(v : s ∈ Set.Icc A X) : flattening c f t s ∈ earTriangle c f 0 := by
    obtain ⟨a, b⟩ := mem_earTriangle h p u s v
    exact convex_convexHull _ _ a b (sub_nonneg.mpr x.2) x.1 (sub_add_cancel ..)
 have B (s : ℝ)(v : s ∈ Set.Ioo X Y) : flattening c f t s ∉ earTriangle c f 0 := by
    rw [eq_of_eq_at_time p u h _ (Ioo_subset_Icc_self v : s ∈ Set.Icc X Y)]
    exact d s (by simpa only [zero_add, zero_sub] using v)
 have G : Y = A+1 := c.add_period (-1)
 intro y z v yv
 apply ne_of_injOn (flattening_periodic p t) (x := A) ?_ v yv
 intro a i b j eq
 rw [← G] at i j
 by_cases e : a ≤ X <;> by_cases r : b ≤ X
 · linarith [(M a ⟨i.1, e⟩), (M b ⟨j.1, r⟩), show ℓ (flattening c f t a)=ℓ (flattening c f t b) from congrArg ℓ eq]
 · exact False.elim (B b ⟨lt_of_not_ge r, j.2⟩ (eq ▸ Z a ⟨i.1, e⟩))
 · exact False.elim (B a ⟨lt_of_not_ge e, i.2⟩ (eq.symm ▸ Z b ⟨j.1, r⟩))
 push Not at *
 rw [eq_of_eq_at_time p u h t (show a ∈ Set.Icc X Y from ⟨e.le, i.2.le⟩),
     eq_of_eq_at_time p u h t (show b ∈ Set.Icc X Y from ⟨r.le, j.2.le⟩)] at eq
 by_contra q
 cases lt_or_gt_of_ne q with
 | inl w=> exact p.injective_mod_period _ _ w (by linarith [j.2,i.1]) eq
 | inr w=> exact p.injective_mod_period _ _ w (by linarith [i.2,j.1]) eq.symm

private lemma isotopic_flattenEar (h : 4 ≤ n) (f : PlaneCurve) (q : IsJordanCurve f)
    (p : IsPiecewiseLinear c f) (k : InGeneralPosition c f) (d : IsEar c f 0) :
    RegularlyIsotopic f (flattenEar c f) := by
 unfold RegularlyIsotopic
 refine ⟨flattening c f, RegularIsotopy.of_piecewiseLinear (c := c) (by omega) (fun t i => ?_)
     (fun t i => ⟨flattening_periodic q t, ?_, flattening_injective i p q k h d⟩)
     ?_, by simp[flattening], by simp[flattening]⟩
 · refine ⟨fun z v h => ?_⟩
   simp only [flattening, Pi.add_apply, Pi.smul_apply, p.affine_on_interval z v h,
       (c.piecewiseLinear_polygonalCurve (flattenedVertex c f)).affine_on_interval z v h]
   module
 · exact (continuous_const.smul q.cont).add (continuous_const.smul (c.continuous_polygonalCurve _))
 apply Continuous.continuousOn
 show Continuous (fun x : ℝ×ℝ => (1-x.1) • f x.2 + x.1 • flattenEar c f x.2)
 exact ((continuous_const.sub continuous_fst).smul (q.cont.comp continuous_snd)).add
   (continuous_fst.smul ((c.continuous_polygonalCurve _).comp continuous_snd))

private def skipVertex (n : ℕ) (i : ℤ) := i+1+i/n

private lemma skipVertex_add_period (h : 3 ≤ n) (i : ℤ) :
    skipVertex n (i+n) = skipVertex n i+(n+1 : ℤ) := by
 unfold skipVertex; have p := Int.add_mul_ediv_right i 1 (show (n : ℤ) ≠ 0 from by omega); rw [one_mul] at p; rw [p]; omega

private lemma skipVertex_add_mul (h : 3 ≤ n) (i k : ℤ) :
    skipVertex n (i+k*n) = skipVertex n i+k*(n+1) := by
 unfold skipVertex; rw[Int.add_mul_ediv_right _ _ (by omega)]; ring

private lemma skipVertex_strictMono (h : 3 ≤ n) : StrictMono (skipVertex n) := by
 intro i j m; unfold skipVertex
 have := Int.ediv_le_ediv (show 0 < (n : ℤ) by omega) m.le; omega

private lemma skipVertex_eq (_h : 3 ≤ n) {i : ℤ} (u : 0 ≤ i) (v : i < (n : ℤ)) :
    skipVertex n i = i+1 := by
  simp [skipVertex, Int.ediv_eq_zero_of_lt u v]

private def removeKnot (c : PeriodicPartition (n+1)) (h : 3 ≤ n) : PeriodicPartition n where
 knots i := c.knots (skipVertex n i)
 strictMono := c.strictMono.comp (skipVertex_strictMono h)
 add_period i:= by simp only [skipVertex_add_period h, ← Nat.cast_add_one]; exact c.add_period _

private lemma exists_residue (r : 3 ≤ n) (k : ℤ) : ∃ i j : ℤ, 0 ≤ i ∧ i < (n : ℤ) ∧ k = i+j*n := by
 refine ⟨k%n, k/n, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), ?_⟩
 rw [mul_comm, add_comm]; exact (Int.mul_ediv_add_emod ..).symm

private lemma exists_shifted_residue (r : 3 ≤ n) (k : ℤ) :
    ∃ i j : ℤ, -1 ≤ i ∧ i < (n : ℤ)-1 ∧ k = i+j*n := by
 obtain ⟨i, t, a, b, e⟩ := exists_residue r (k+1); exact ⟨i-1, t, by omega, by omega, by omega⟩

private lemma skipVertex_neg_one (h : 3 ≤ n) : skipVertex n (-1)=-1 := by
 have u : skipVertex n (-1+n) = skipVertex n (-1)+(n+1 : ℤ) := skipVertex_add_period h _
 rw [skipVertex_eq h (by omega) (by omega)] at u; omega

private lemma piecewiseLinear_removeKnot {c : PeriodicPartition (n+1)} (γ : IsJordanCurve f)
    (S : IsPiecewiseLinear c f) (r : 3 ≤ n) :
    IsPiecewiseLinear (removeKnot c r) (flattenEar c f) := by
 let g := flattenEar c f
 have v : Periodic g 1 := c.periodic_polygonalCurve _ (flattenedVertex_periodic γ.period)
 have u (x:ℝ)(j:ℤ) : g (x+j)=g x := by simpa [zsmul_eq_mul] using v.zsmul j x
 have k (x : ℤ) (a : -1 ≤ x) (b : x < (n : ℤ)-1) (t : ℝ)(h : t ∈ unitIntervalSet) :
     g ((removeKnot c r).point x t) = (1-t) • g ((removeKnot c r).knots x)+t • g
       ((removeKnot c r).knots (x+1)) := by
   unfold PeriodicPartition.point
   change g (((1-t)*c.knots (skipVertex n x)+ t*c.knots (skipVertex n (x+1)))) =
     (1-t) • g (c.knots (skipVertex n x))+ t • g (c.knots (skipVertex n (x+1)))
   rcases a.eq_or_lt with a|a
   · subst a
     rw [skipVertex_neg_one r, skipVertex_eq r (by omega : (-1 : ℤ)+1 ≥ 0)
         (by omega : (-1 : ℤ)+1 < n)]
     rw [show (-1 : ℤ)+1+1 = 1 from by norm_num]
     let A := c.knots (-1); let B := c.knots 1
     have z : A < B := c.strictMono (show (-1 : ℤ) < 1 by omega)
     have d (x : ℝ) (g : x ∈ Set.Icc A B) := S.flattenEar_sub γ (by omega) g (left_mem_Icc.mpr z.le)
     have V := d ((1-t)*A+t*B) (by constructor <;> nlinarith[h.1, h.2]); have W := d B (right_mem_Icc.mpr z.le)
     change g _ - g A = ((1-t)*A+t*B-A) • _ at V
     change g B - g A = (B-A) • _ at W
     change g _ = (1-t) • g A+ t • g B

     suffices U:g ((1-t)*A+t*B)-g A=t • (g B-g A) by rw [eq_add_of_sub_eq U]; module
     rw[V, W]; module
   have l : 0 ≤ x := by omega
   rw[skipVertex_eq r l (by omega), skipVertex_eq r (by omega : 0 ≤ x+1 )
       (by omega : x+1 < (n : ℤ))]
   exact (c.piecewiseLinear_polygonalCurve (flattenedVertex c f)).affine_on_interval (x+1) t h
 refine ⟨fun x t h => ?_⟩
 obtain ⟨i, j, a, b, y⟩ := exists_shifted_residue r x
 let C := removeKnot c r
 change g _ = (1-t) • g (C.knots x)+ t • g (C.knots (x+1))
 change g (((1-t)*C.knots x)+t*C.knots (x+1)) = _
 simp only [y, show i+j*n+1 = i+1+j*n from by ring, C.add_mul_period]
 rw [show (1-t)*(C.knots i+(j : ℝ))+_ = ((1-t)*C.knots i+t*C.knots (i+1)) + (j : ℝ) from ?_]
 · simp only [u]; exact k i a b t h
 ring

private lemma generalPosition_removeKnot {c : PeriodicPartition (n+1)} (P : IsJordanCurve f)
    (q : InGeneralPosition c f) (r : 3 ≤ n) :
    InGeneralPosition (removeKnot c r) (flattenEar c f) := by
 let s := flattenEar c f
 have X := c.periodic_polygonalCurve _ (flattenedVertex_periodic (c := c) P.period)
 have H (x : ℤ) : s ((removeKnot c r).knots x) = f (c.knots (skipVertex n x)) := by
   obtain ⟨i, j, a, b, u⟩ := exists_residue r x
   change c.polygonalCurve _ (c.knots (skipVertex n x)) = _; rw [u, skipVertex_add_mul r, ← Nat.cast_add_one, c.period X, c.period P.period]
   have iV := skipVertex_eq r a b
   rw [PeriodicPartition.polygonalCurve_knot]; rw [iV]; exact flattenedVertex_of_ne P (by omega) (by omega)
 intro i j k u v w
 dsimp only [s] at H; simp only [H]
 apply q
 · exact skipVertex_strictMono r u
 · exact skipVertex_strictMono r v
 erw [← skipVertex_add_period r]; exact skipVertex_strictMono r w

private lemma remove_first_ear (h : 3 ≤ n) (c : PeriodicPartition (n+1)) (f : PlaneCurve)
    (q : IsSimplePolygon c f) (D : IsEar c f 0) :
    ∃ d : PeriodicPartition n, ∃ g : PlaneCurve, RegularlyIsotopic f g ∧ IsSimplePolygon d g := by
 let g := flattenEar c f
 obtain ⟨p, S, V⟩ := q
 have W := isotopic_flattenEar (c := c) (by omega) f p S V D
 refine ⟨removeKnot c h, g, W, ⟨?_, piecewiseLinear_removeKnot p S h,
       generalPosition_removeKnot p V h⟩⟩
 obtain ⟨T, u, -, j⟩ := W
 unfold g; rw [←j]; exact u.curve _ (by simp[unitIntervalSet])

private def rotatePartition (c : PeriodicPartition n) (k : ℤ) : PeriodicPartition n where
 knots i := c.knots (k+i)
 strictMono i j p := c.strictMono (by omega)
 add_period i:=by rw [← add_assoc]; exact c.add_period _

private lemma isEar_rotate (_h : 3 ≤ n) (c : PeriodicPartition (n+1)) (f : PlaneCurve)
    (k : IsSimplePolygon c f)
   (j : ℤ)(w : IsEar c f j) : IsSimplePolygon (rotatePartition c j) f ∧
     IsEar (rotatePartition c j) f 0 := by
 refine ⟨⟨k.1, ⟨?zoom⟩, ?t⟩, ?ear⟩
 case zoom =>
   intro i v h; convert k.2.1.affine_on_interval (j+i) v h using 1 <;>
     simp only [rotatePartition, ←add_assoc]
 case t =>
   intro x y z P Q h
   apply k.2.2 (j+x) (j+y) (j+z) (by omega) (by omega) (by omega)
 intro s h
 have e := w s (show s ∈ Ioo (c.knots (j+1)) (c.knots (j-1+↑(n+1))) from ?_)
 · simpa only [earTriangle, rotatePartition, zero_sub, add_zero, zero_add, ←sub_eq_add_neg] using e
 · simpa only [rotatePartition, zero_add, zero_sub, ← add_assoc, ←sub_eq_add_neg] using h

theorem remove_ear : HasEarRemoval := by
 intro n c f p h k w
 obtain ⟨a, b⟩ := isEar_rotate h c f p k w
 exact remove_first_ear h _ _ a b

end

end OAI.Topology.Schoenflies

end

section

namespace OAI.Topology.Schoenflies.BarycentricCoordinates

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

section Affine
variable {A B C x : ℂ}
variable (A B C)

def left (x : ℂ) : ℝ := cross (x-B) (C-B) / cross (A-B) (C-B)

def right (x : ℂ) : ℝ := left C B A x

def height (x : ℂ) : ℝ := left A B C x + right A B C x

def InOpenCone (x : ℂ) : Prop := 0 < left A B C x ∧ 0 < right A B C x

def InOpenTriangle (x : ℂ) : Prop := InOpenCone A B C x ∧ height A B C x < 1

variable {A B C}

lemma cross_skew (x y) : cross x y = -cross y x := by unfold cross; ring

lemma cross_ne_zero_swap (k : cross (A-B) (C-B) ≠ 0) : cross (C-B) (A-B) ≠ 0 := by
  rwa [cross_skew, neg_ne_zero]

@[simp] lemma left_origin : left A B C B = 0 := by simp [left, cross]

lemma left_first (k : cross (A-B) (C-B) ≠ 0) : left A B C A = 1 := div_self k

@[simp] lemma left_third : left A B C C = 0 := by simp [left, cross]; ring_nf; tauto

lemma left_affine (P Q : ℂ) (a c : ℝ) (k : a+c = 1) :
    left A B C (a • P + c • Q) = a * left A B C P+c * left A B C Q := by
 unfold left; rw [← mul_div_assoc, ←mul_div_assoc, ←add_div]
 congr 1; simp only [cross, add_re, add_im, sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
 rw [eq_sub_of_add_eq k]; ring

lemma right_affine (P Q : ℂ) (a c : ℝ) (k : a+c = 1) :
    right A B C (a • P+c • Q) = a*right A B C P+c*right A B C Q :=
  left_affine P Q a c k

lemma height_affine (P Q : ℂ) (a c : ℝ) (k : a+c = 1) :
    height A B C (a • P+c • Q) = a*height A B C P+c*height A B C Q := by
 unfold height; rw [left_affine _ _ _ _ k, right_affine _ _ _ _ k]; ring

lemma decompose (k : cross (A-B) (C-B) ≠ 0) (x : ℂ) :
    x-B = left A B C x • (A-B)+right A B C x • (C-B) := by
 have w (x:ℂ) : right A B C x= cross (A-B) (x-B) / cross (A-B) (C-B) := by rw[right,left,cross_skew (x-B),cross_skew (C-B),neg_div_neg_eq]
 rw [w, left]; apply Complex.ext
 · simp only [add_re, smul_re, smul_eq_mul]; field_simp; unfold cross; ring
 simp only [add_im, smul_im, smul_eq_mul]; field_simp; unfold cross; ring

lemma height_first (k : cross (A-B) (C-B) ≠ 0) : height A B C A = 1 := by
  unfold height right; rw[left_first k, left_third, add_zero]

lemma mem_right_side (k : cross (A-B) (C-B) ≠ 0) {y} (v : left A B C y = 0)
 (m : 0 ≤ right A B C y) (n : height A B C y ≤ 1) : y ∈ segment ℝ B C := by
 have w : y-B=right A B C y • (C-B) := by rw [decompose k y,v,zero_smul,zero_add]
 refine ⟨1-right A B C y, right A B C y, ?_, m, ?_, ?_⟩
 · rwa [height, v, zero_add, ←sub_nonneg] at n
 · ring
 rw [sub_smul, one_smul]; rw [smul_sub] at w; grind

end Affine

variable {A B C x P Q : ℂ} {E : Set (ℂ × ℂ)} {V : Set ℂ}

private lemma height_swap (x : ℂ) : height A B C x = height C B A x := add_comm ..

private lemma inOpenCone_iff (k : cross (A-B) (C-B) ≠ 0) (h : height A B C x < 1)
 (a : ∀s ∈ segment ℝ B A, s ∈ segment ℝ P Q → s = A)
 (c : ∀s ∈ segment ℝ B C, s ∈ segment ℝ P Q → s = C)
 (p : x ∈ segment ℝ P Q) :
      InOpenCone A B C x ↔ 0 ≤ left A B C x ∧ 0 ≤ right A B C x := by
 refine ⟨fun t => ⟨t.1.le, t.2.le⟩, ?_⟩
 rintro ⟨q, l⟩
 rcases eq_or_lt_of_le q with q|q
 · have w := c x (mem_right_side k q.symm l h.le) p
   exact (not_lt_of_ge ((height_swap (A := C) (C := A) (B := B) x).symm.trans (by
             rw [w]; exact height_first (cross_ne_zero_swap k))).ge h).elim
 rcases eq_or_lt_of_le l with l|l
 · have w :=
     a x (mem_right_side (cross_ne_zero_swap k) l.symm q.le ((height_swap x).trans_lt h).le) p
   exact (not_lt_of_ge ((show height A B C x = 1 by rw [w]; exact height_first k).ge) h).elim
 exact ⟨q, l⟩

@[simp] private lemma continuous_left (A B C) : Continuous (left A B C) := by
  unfold left cross; fun_prop

private lemma inOpenTriangle_of_segment {s r : ℂ} (k : cross (A-B) (C-B) ≠ 0)
 (a : ∀s ∈ segment ℝ B A, s ∈ segment ℝ P Q → s = A)
 (c : ∀s ∈ segment ℝ B C, s ∈ segment ℝ P Q → s = C)
 (q : s ∈ segment ℝ P Q) (v : r ∈ segment ℝ P Q) (j : InOpenTriangle A B C s)
 (m : height A B C r ≤ height A B C s) : InOpenTriangle A B C r := by
 let T := segment ℝ s r
 have t : T ⊆ segment ℝ P Q := (convex_segment ..).segment_subset q v
 have H : ∀z : T, height A B C z.val < 1 := by
   rintro ⟨z, α, β, u, w, e, rfl⟩
   rw [height_affine _ _ _ _ e]
   nlinarith [j.2]
 let U : Set T := {z | InOpenCone A B C z.val}
 let : PreconnectedSpace T :=
   isPreconnected_iff_preconnectedSpace.mp (convex_segment ..).isPreconnected
 have V : ∀z : T, z ∈ U := fun z => (?_ : U = univ) ▸ trivial
 · exact ⟨V ⟨r, right_mem_segment ..⟩, m.trans_lt j.2⟩
 apply IsClopen.eq_univ ?_ ⟨⟨s, left_mem_segment ..⟩, j.1⟩
 have D : U={z:T| 0≤left A B C z.val ∧ 0≤right A B C z.val} := by
    ext z; exact inOpenCone_iff k (H z) a c (t z.prop)
 refine ⟨D ▸ ?_, ?_⟩
 · exact (isClosed_le continuous_const ((continuous_left ..).comp continuous_subtype_val)).inter
     (isClosed_le continuous_const ((continuous_left ..).comp continuous_subtype_val))
 exact (isOpen_lt continuous_const ((continuous_left ..).comp continuous_subtype_val)).inter
     (isOpen_lt continuous_const ((continuous_left ..).comp continuous_subtype_val))

structure IncidentEdges (B A C : ℂ) (V : Set ℂ) (E : Set (ℂ × ℂ)) : Prop where
 noncollinear : cross (A-B) (C-B) ≠ 0
 finite : V.Finite
 endpoints_mem (p q : ℂ) : (p, q) ∈ E → p ∈ V ∧ q ∈ V
 incident_or_disjoint (p q : ℂ) : (p, q) ∈ E → segment ℝ p q ⊆ segment ℝ B A ∨ segment ℝ p q ⊆ segment ℝ B C ∨
        (∀y ∈ segment ℝ B A, y ∈ segment ℝ p q → y = A) ∧
        (∀y ∈ segment ℝ B C, y ∈ segment ℝ p q → y = C)
 endpoint_of_height_one (p : ℂ) : p ∈ V → height A B C p = 1 → p = A ∨ p = C
 not_both_height_one (p q : ℂ) : (p, q) ∈ E → ¬(height A B C p = 1 ∧ height A B C q = 1)

def OffEdges (E : Set (ℂ × ℂ)) (x : ℂ) : Prop := ∀ p q : ℂ, (p, q) ∈ E→ x ∉ segment ℝ p q

lemma notMem_right_side (k : InOpenCone A B C x) : x ∉ segment ℝ B C := by
 rintro ⟨e, f, d, h, u, r⟩
 have l := left_affine (A := A) B C e f u (B := B) (C := C)
 rw [r] at l; simp only [left_origin, left_third, mul_zero, add_zero] at l; exact ne_of_gt k.1 l

lemma notMem_left_side (k : InOpenCone A B C x) : x ∉ segment ℝ B A :=
  notMem_right_side (A := C) (C := A) (show InOpenCone C B A x from ⟨k.2, k.1⟩)

private lemma segment_meets_openTriangle (_t : cross (A-B) (C-B) ≠ 0) (hx : InOpenCone A B C x)
    (hp : height A B C P < 1) (w : height A B C x = 1) :
 ∃ y ∈ segment ℝ P x, InOpenTriangle A B C y := by
 let U : ℝ→ℂ := fun t => t • P+(1-t) • x
 have k := (show Continuous U by unfold U; fun_prop)
 have m : U 0=x := by simp [U]
 have q : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ 0 < t ∧ InOpenCone A B C (U t) := by
    have h : IsOpen {z| InOpenCone A B C z} := (isOpen_lt continuous_const (continuous_left ..)).inter
                 (isOpen_lt continuous_const (continuous_left ..))
    have k₁ : ∀ᶠ t in 𝓝 0, InOpenCone A B C (U t) :=
      k.continuousAt (h.mem_nhds (x := U 0) (m.symm ▸ hx))
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) <
            1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds,
        k₁.filter_mono nhdsWithin_le_nhds] with u u' v i
    exact ⟨v, u', i⟩
 obtain ⟨v, h, n, Q⟩ := q.exists
 refine ⟨_, ⟨v, 1-v, n.le, by linarith, by ring, rfl⟩, Q, ?_⟩
 rw [height_affine _ _ _ _ (by ring), w]
 nlinarith

private lemma offEdges_or_lower_vertex (H : IncidentEdges B A C V E) (k : InOpenTriangle A B C x) :
    (OffEdges E x) ∨ ∃ p ∈ V, InOpenTriangle A B C p ∧ height A B C p ≤ height A B C x := by
 by_cases M : OffEdges E x
 · left; exact M
 unfold OffEdges at M
 push Not at M
 obtain ⟨p, q, m, b⟩ := M
 obtain (a|c|⟨a,c⟩) := H.incident_or_disjoint p q m
 · exact absurd (a b) (notMem_left_side k.1)
 · exact absurd (c b) (notMem_right_side k.1)
 right
 have l : height A B C p ≤ height A B C x ∨ height A B C q ≤ height A B C x := by
   obtain ⟨i, j, e, h, s, r⟩ := b; rw [←r, height_affine _ _ _ _ s]
   by_contra! R; obtain ⟨R, S⟩ := R
   rcases le_total (height A B C p) (height A B C q) with u|u
   · rw [eq_sub_of_add_eq s] at R; nlinarith [mul_nonneg h (sub_nonneg.mpr u)]
   rw [eq_sub_of_add_eq (show j+i = 1 by linarith)] at S; nlinarith [mul_nonneg e (sub_nonneg.mpr u)]
 cases l with
 | inl l=> exact ⟨_,(H.endpoints_mem p q m).1,inOpenTriangle_of_segment H.noncollinear a c b (left_mem_segment ..) k l,l⟩
 | inr l=> exact ⟨_,(H.endpoints_mem p q m).2,inOpenTriangle_of_segment H.noncollinear a c b (right_mem_segment ..) k l,l⟩

lemma collinear_of_height (d : cross (A-B) (C-B) ≠ 0) (h : height A B C x = 1) :
    cross (x-A) (C-A) = 0 := by
 unfold height right left at h
 rw [cross_skew (C-B), div_neg_eq_neg_div] at h
 field_simp at h
 unfold cross at *
 simp only [Complex.sub_re, Complex.sub_im] at *
 nlinarith [h]

lemma height_diagonal (d : cross (A-B) (C-B) ≠ 0) (h : x ∈ openSegment ℝ A C) :
    InOpenCone A B C x ∧ height A B C x = 1 := by
 obtain ⟨i, j, u, v, e, rfl⟩ := h
 have l : left A B C (i • A+j • C) = i := by rw [left_affine _ _ _ _ e,left_third,left_first d]; ring
 have r : right A B C (i • A+j • C)=j := by rw [right_affine _ _ _ _ e]; unfold right; rw [left_third,left_first (cross_ne_zero_swap d)]; ring
 exact ⟨⟨lt_of_lt_of_le u l.ge, lt_of_lt_of_le v r.ge⟩, by rw [height, l, r]; exact e⟩

lemma inOpenCone_ray {p} (k : InOpenCone A B C x) (h : p ∈ openSegment ℝ B x) :
    InOpenCone A B C p ∧ height A B C p < height A B C x := by
 obtain ⟨i, j, u, v, e, rfl⟩ := h
 have l : left A B C (i • B+j • x)=j * left A B C x := by rw [left_affine _ _ _ _ e,left_origin]; ring
 have w : right A B C (i • B+j • x)=j * right A B C x := by rw [right,left_affine _ _ _ _ e,left_origin]; simp [right]
 refine ⟨⟨?_, ?_⟩, ?_⟩
 · exact l ▸ mul_pos v k.1
 · exact w ▸ mul_pos v k.2
 rw[height, l, w, ←mul_add]; exact mul_lt_of_lt_one_left (add_pos k.1 k.2) (by linarith)

include B V E in
lemma diagonal_offEdges (F : IncidentEdges B A C V E) (u : ∀x, InOpenTriangle A B C x →
      OffEdges E x) (k : x ∈ openSegment ℝ A C) :
    OffEdges E x := by
 obtain ⟨c, e⟩ := height_diagonal F.noncollinear k
 intro p q y h
 by_cases a : height A B C p < 1
 · obtain ⟨t, v, l⟩ := segment_meets_openTriangle F.noncollinear c a e
   exact u t l p q y ((convex_segment ..).segment_subset (left_mem_segment ..) h v)
 by_cases b : height A B C q < 1
 · obtain ⟨t, v, l⟩ := segment_meets_openTriangle F.noncollinear c b e
   exact u t l p q y ((convex_segment ..).segment_subset (right_mem_segment ..) h v)
 have N : x ∉ V := by
    intro t
    obtain f|f:= F.endpoint_of_height_one x t e
    · subst x; exact notMem_left_side c (right_mem_segment ..)
    · subst x; exact notMem_right_side c (right_mem_segment ..)
 exact F.not_both_height_one p q y (by
   obtain ⟨i, j, w, t, s, rfl⟩ := h
   have l : 0 < i := w.lt_of_ne fun l => N (by
     have n : i = 0 := l.symm
     rw [n, zero_smul, zero_add, show j = 1 by linarith, one_smul]
     exact (F.endpoints_mem p q y).2)
   have m : 0 < j := t.lt_of_ne fun l => N (by
     have n : j = 0 := l.symm
     rw [n,zero_smul, add_zero, show i=1 by linarith,one_smul]; exact (F.endpoints_mem p q y).1)
   have e1 : 1 ≤ height A B C p := le_of_not_gt a
   have e2 : 1 ≤ height A B C q := le_of_not_gt b
   rw [height_affine _ _ _ _ s] at e
   constructor
   · by_contra n
     nlinarith [e1.lt_of_ne (Ne.symm n), mul_le_mul_of_nonneg_left e2 t]
   by_contra n
   nlinarith [e2.lt_of_ne (Ne.symm n), mul_le_mul_of_nonneg_left e1 w])

lemma exists_clear_diagonal (F : IncidentEdges B A C V E) :
   (∀ z ∈ openSegment ℝ A C, InOpenCone A B C z ∧ OffEdges E z ∧
     ∀ y ∈ openSegment ℝ B z, InOpenTriangle A B C y ∧ OffEdges E y) ∨
   ∃ p ∈ V, InOpenTriangle A B C p ∧ ∀ z ∈ openSegment ℝ B p, InOpenTriangle A B C z ∧
     OffEdges E z := by
 classical
 let s := V ∩ {x | InOpenTriangle A B C x}
 rcases s.eq_empty_or_nonempty with n|n
 · left
   have H (p) (d : InOpenTriangle A B C p) : OffEdges E p := by
      obtain e|⟨p,x,h,k⟩ := offEdges_or_lower_vertex F d; exact e
      exact False.elim ((n ▸ (And.intro x h : p ∈ s) : p ∈ (∅:Set ℂ)))
   refine fun z t => ⟨(height_diagonal F.noncollinear t).1, diagonal_offEdges F H t, fun y v => ?_⟩
   let r := inOpenCone_ray (height_diagonal F.noncollinear t).1 v; let e : InOpenTriangle A B C y := ⟨r.1, r.2.trans_le (height_diagonal F.noncollinear t).2.le⟩
   exact ⟨e, H _ e⟩
 right
 let k := F.finite.inter_of_left {x| InOpenTriangle A B C x}
 let p := k.toFinset
 obtain ⟨z, m, l⟩ := Finset.exists_min_image p (height A B C) (by obtain ⟨v, h⟩ := n; exact ⟨v, k.mem_toFinset.mpr h⟩)
 have e : z ∈ s := k.mem_toFinset.mp m; have t : InOpenTriangle A B C z := e.2
 refine ⟨z, e.1, t, fun x hx => ?_⟩
 obtain ⟨a, c⟩ := inOpenCone_ray t.1 hx
 let h : InOpenTriangle A B C x := ⟨a, c.trans t.2⟩
 refine ⟨h, ?_⟩; by_contra d
 obtain H|⟨q,v,r,k'⟩:= offEdges_or_lower_vertex F h
 · exact d H
 exact (l _ (k.mem_toFinset.mpr ⟨v, r⟩)).not_gt (k'.trans_lt c)

end

end OAI.Topology.Schoenflies.BarycentricCoordinates

end

section

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
open scoped BigOperators
noncomputable section

abbrev VertexSequence := ℤ→ℂ

abbrev edge (F : VertexSequence) (i : ℤ) := segment ℝ (F i) (F (i+1))

abbrev openEdge (F : VertexSequence) (i : ℤ) := openSegment ℝ (F i) (F (i+1))

structure IsGenericPolygon (F : VertexSequence) (n : ℤ) : Prop where
  three_le : 3 ≤ n
  periodic : Periodic F n
  distinct_vertices (i j : ℤ)(a : i < j)(b : j < i + n) : F i ≠ F j
  noncollinear : ∀ i j k : ℤ, i < j→j < k→ k < i + n→ cross (F j-F i) (F k-F i) ≠ 0

  disjoint_openEdges : ∀ i j : ℤ, i < j→j < i + n → Disjoint (openEdge F i) (openEdge F j)

def trace (F : VertexSequence) : Set ℂ := ⋃i, edge F i

def IsSubpolygon (F G : VertexSequence) (a b : ℤ) : Prop :=
  Periodic G (b-a+1) ∧ ∀ ⦃i⦄ (_h : a ≤ i)(_e : i ≤ b), G i = F i

abbrev Parity := ZMod 2

structure IsWindingParity (shade : (n : ℤ)→VertexSequence→ℂ→Parity) : Prop where

  locally_constant : ∀ ⦃n F x⦄, IsGenericPolygon F n→ x ∉ trace F →shade n F =ᶠ[𝓝 x] fun _ => shade n F x

  edge_jump (n F) : IsGenericPolygon F n → ∃ p : Parity, ∀i : ℤ, ∀ x ∈ openEdge F i,
    ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→ shade n F y = p) ∧
      (cross (F (i+1)-F i) (y-F i) < 0→ shade n F y = p+1)

  zero_of_separated : ∀⦃n F x⦄, IsGenericPolygon F n→ (∃ l : ℂ→L[ℝ]ℝ, ∀ i : ℤ, l (F i) < l x)→ shade n F x = 0
  split : ∀⦃n F a b P Q x⦄ (_e : a+1 < b) (_l : b+1 < a + n), IsGenericPolygon F n → IsGenericPolygon P (b-a+1) → IsGenericPolygon Q (a+n-b+1) → IsSubpolygon F P a b → IsSubpolygon F Q b (a+n) → x ∉ trace F → x ∉ trace P → x ∉ trace Q → shade n F x = shade (b-a+1) P x+shade (a+n-b+1) Q x

def DiagonalIn (F : VertexSequence) (i j : ℤ) (T : Set ℂ) : Prop := openSegment ℝ (F i) (F j) ⊆ T

def IsInteriorDiagonal (φ:ℂ→ Parity)(F:VertexSequence)(i j:ℤ):Prop := DiagonalIn F i j {x| x∉trace F∧ φ x=1}

def HasWindingParity : Prop := ∃ shade, IsWindingParity shade

def HasInteriorDiagonals : Prop :=
  ∀ shade, IsWindingParity shade→ ∀ ⦃F n⦄, IsGenericPolygon F n → 4 ≤ n→ ∃ i j : ℤ, i+1 < j ∧ j+1 <
    i + n ∧ IsInteriorDiagonal (shade n F) F i j

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
noncomputable section

variable {n i j a b : ℤ} {F : VertexSequence}

lemma edge_periodic {G} (F : IsGenericPolygon G n) : Periodic (edge G) n :=
  fun x => by simp only [edge, F.periodic x, show x+n+1 = x+1+n from by omega, F.periodic (x+1)]

lemma openEdge_periodic {G} (F : IsGenericPolygon G n) : Periodic (openEdge G) n :=
  fun x => by simp only [openEdge, F.periodic x, show x+n+1 = x+1+n from by omega, F.periodic (x+1)]

lemma vertex_mem_trace (i : ℤ) : F i ∈ trace F := mem_iUnion.mpr ⟨i, left_mem_segment ..⟩

lemma edge_subset_trace (i : ℤ) : edge F i ⊆ trace F := subset_iUnion ..

lemma openEdge_subset_trace (i : ℤ) : openEdge F i ⊆ trace F :=
  (openSegment_subset_segment ..).trans (edge_subset_trace i)

namespace IsGenericPolygon

lemma length_pos (f : IsGenericPolygon F n) : 0 < n := by linarith[f.three_le]

lemma exists_shift (f : IsGenericPolygon F n) (i j : ℤ) : ∃ k : ℤ, j+k • n ∈ Ico i (i+n) :=
  (existsUnique_add_zsmul_mem_Ico f.length_pos j i).exists

lemma trace_eq_iUnion (f : IsGenericPolygon F n) (a) : trace F = ⋃ i ∈ Ico a (a+n), edge F i := by
  refine le_antisymm (iUnion_subset fun i => ?_) (iUnion₂_subset fun j _ => edge_subset_trace j)
  obtain ⟨k, u⟩ := f.exists_shift a i
  exact fun x v => mem_iUnion₂.mpr ⟨_, u, (edge_periodic f |>.zsmul k i).symm ▸ v⟩

lemma isCompact_trace (f : IsGenericPolygon F n) : IsCompact (trace F) := by
  rw [f.trace_eq_iUnion 0]; exact (finite_Ico ..).isCompact_biUnion fun i _ => (show IsCompact _ from by rw [edge, segment_eq_image_lineMap]; exact isCompact_Icc.image (by rw [show (AffineMap.lineMap (F i) (F (i+1)) : ℝ→ℂ) = (fun t => (1-t)• F i+t • F (i+1)) from funext fun t => AffineMap.lineMap_apply_module ..]; fun_prop))

lemma adjacent_ne (f : IsGenericPolygon F n) (i : ℤ) : F i ≠ F (i+1) :=
  f.distinct_vertices _ _ (by omega) (by linarith [f.three_le])

lemma disjoint_edges (f : IsGenericPolygon F n) {i j : ℤ} (h : F i ≠ F j) :
    Disjoint (openEdge F i) (openEdge F j) := by
  obtain ⟨k, u, v⟩ := f.exists_shift i j
  rw [← openEdge_periodic f |>.zsmul k j]
  refine f.disjoint_openEdges _ _ (lt_of_le_of_ne u ?_) v
  rintro e; exact h (e ▸ f.periodic.zsmul k j)

lemma cross_swap_base {x y z : ℂ} : cross (x-y) (z-y) = -cross (y-x) (z-x) := by simp [cross]; ring

lemma cross_swap_vectors {x y z : ℂ} : cross (x-y) (z-y) = -cross (z-y) (x-y) := by
  simp [cross]; ring

lemma noncollinear_of_distinct (f : IsGenericPolygon F n) {i j k : ℤ} (a : F i ≠ F j)
    (b : F i ≠ F k) (c : F j ≠ F k) :
    cross (F j-F i) (F k-F i) ≠ 0 := by
  obtain ⟨r, u, v⟩ := f.exists_shift i j
  obtain ⟨s, p, q⟩ := f.exists_shift i k
  have B : j+r • n ≠ i := fun h => a (h ▸ f.periodic.zsmul r j)
  have C : k+s • n ≠ i := fun h => b (h ▸ f.periodic.zsmul s k)
  have D : j+r • n ≠ k+s • n :=
    fun h => c ((f.periodic.zsmul r j).symm.trans (by rw [h, f.periodic.zsmul s k]))
  rw [←f.periodic.zsmul r j, ←f.periodic.zsmul s k]
  rcases lt_or_gt_of_ne D with l|l
  · exact f.noncollinear i _ _ (u.lt_of_ne B.symm) l q
  rw [cross_swap_vectors]; exact neg_ne_zero.mpr (f.noncollinear i _ _ (p.lt_of_ne C.symm) l v)

lemma vertex_notMem_openEdge (f : IsGenericPolygon F n) (i j : ℤ) : F i ∉ openEdge F j := by
  intro m; have k := f.adjacent_ne j
  have a : F i≠ F j:= by rintro e;rw [e] at m; exact k (left_mem_openSegment_iff.mp m)
  have b : F i≠ F (j+1):= by rintro e;rw [e] at m; exact k (right_mem_openSegment_iff.mp m)
  apply f.noncollinear_of_distinct k a.symm b.symm
  rw [openEdge, openSegment_eq_image_lineMap ℝ (F j) (F (j+1))] at m
  obtain ⟨t, u, e⟩ := m
  rw [← e];simp [AffineMap.lineMap_apply_module, cross]; ring

lemma notMem_other_edge {x} (f : IsGenericPolygon F n) (h : x ∈ openEdge F i) (g : F i ≠ F j) :
    x ∉ edge F j := by
  intro u; rw [edge, ← insert_endpoints_openSegment] at u
  rcases u with k|k
  · exact f.vertex_notMem_openEdge _ _ (k ▸ h)
  rcases k with l|l
  · exact f.vertex_notMem_openEdge _ _ (l ▸ h)
  exact disjoint_left.mp (f.disjoint_edges g) h l

end IsGenericPolygon

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open BarycentricCoordinates
section Bary
variable {A B C y : ℂ} (u : cross (A-B) (C-B) ≠ 0)

include u in
private lemma triangle_bounds (h : y ∈ convexHull ℝ ({B, A, C} : Set ℂ)) :
    0 ≤ left A B C y ∧ 0 ≤ right A B C y ∧ height A B C y ≤ 1 := by
 apply (convexHull_min (t:={y|0≤left A B C y ∧ 0≤right A B C y ∧ height A B C y ≤ 1}) ?_ ?_ h)
 · intro x hx
   rcases (show x=B∨x=A∨x=C from hx) with rfl|rfl|rfl
   all_goals change 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ _; simp [height, right, left_first u, left_first (cross_ne_zero_swap u)]
 intro x s y t i j p q f
 obtain ⟨s1, s2, s3⟩ := s; obtain ⟨t1, t2, t3⟩ := t
 change 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ _
 rw [left_affine _ _ i j f, right_affine _ _ i j f, height_affine _ _ i j f]
 refine ⟨add_nonneg (mul_nonneg p s1) (mul_nonneg q t1), add_nonneg (mul_nonneg p s2)
     (mul_nonneg q t2), ?_⟩
 nlinarith [mul_le_mul_of_nonneg_left s3 p, mul_le_mul_of_nonneg_left t3 q]
include u

private lemma mem_opposite_side (h : 0 ≤ left A B C y) (k : 0 ≤ right A B C y)
    (t : height A B C y = 1) :
    y ∈ segment ℝ A C := by
 let i := left A B C y; let j := right A B C y
 refine ⟨i, j, h, k, t, ?_⟩
 have Q := decompose u y
 change y-B = i • (A-B)+j • (C-B) at Q
 have R : i • B+j • B=B := by rw[←add_smul, show i+j=1 from t]; exact one_smul ..
 simp only [smul_sub] at Q; grind

private lemma inOpenTriangle (h : y ∈ convexHull ℝ ({B, A, C} : Set ℂ)) (l : y ∉ segment ℝ B A)
    (m : y ∉ segment ℝ B C) (p : y ∉ segment ℝ A C) :
    InOpenTriangle A B C y := by
 obtain ⟨i, j, k⟩ := triangle_bounds u h
 refine ⟨⟨lt_of_le_of_ne i (fun q => m (mem_right_side u q.symm j k)),
       lt_of_le_of_ne j (fun q => l (mem_right_side (cross_ne_zero_swap u) q.symm i ?_))⟩,
     lt_of_le_of_ne k (fun q => p (mem_opposite_side u i j q))⟩
 unfold height right at k ⊢; linarith

private lemma left_edge_bounds {x : ℂ} (l : x ∈ openSegment ℝ B A) :
 left A B C x > 0 ∧ right A B C x = 0 ∧ height A B C x < 1 := by
 obtain ⟨i, j, p, q, k, rfl⟩ := l
 rw [left_affine _ _ _ _ k, right_affine _ _ _ _ k, height_affine _ _ _ _ k]
 simp only [height, right, left_origin, left_third, left_first u, mul_zero, mul_one, zero_add,
     add_zero]
 exact ⟨q, trivial, by linarith⟩

end Bary
section
open Classical
variable {F : VertexSequence} (f : IsGenericPolygon F 3) (k : ℤ)
include f in
private lemma noncollinear : cross ((F (k+1))-(F k)) ((F (k+2))-(F k)) ≠ 0 :=
  f.noncollinear k _ _ (by omega) (by omega) (by omega)
include f
private lemma three_vertices (j : ℤ) : F j = (F k) ∨ F j = (F (k+1)) ∨ F j = (F (k+2)) := by
 obtain ⟨t, p, q⟩ := f.exists_shift k j
 rw [← f.periodic.zsmul t j]
 obtain v|v|v : j + t • (3:ℤ)=k ∨ j+t • (3:ℤ)=k+1 ∨ j+t • (3:ℤ)=k+2 := by omega
 · exact Or.inl (congrArg _ v)
 · exact Or.inr (Or.inl (congrArg _ v))
 exact Or.inr (Or.inr (congrArg _ v))

lemma triangle_trace : trace F = segment ℝ (F k) (F (k+1))∪segment ℝ (F (k+1)) (F (k+2))∪segment ℝ (F (k+2)) (F k) := by
 ext x; constructor
 · rw [f.trace_eq_iUnion k]; intro v; obtain ⟨i, h₁, h₂⟩ := mem_iUnion₂.mp v
   obtain w|w|w : i=k ∨ i=k+1 ∨ i=k+2 := by obtain ⟨p,q⟩:=h₁; omega
   · exact Or.inl (Or.inl (w ▸ h₂))
   · left; right; rw [w] at h₂; exact (show F (k+1+1) = (F (k+2)) from congrArg F (by omega)) ▸ h₂
   right; rw [w] at h₂; exact (show F (k+2+1) = (F k) by rw [show k+2+1 = k+3 by omega, f.periodic k]) ▸ h₂
 rintro ((p|p)|p)
 · exact edge_subset_trace _ p
 · apply edge_subset_trace (k+1); exact (show segment ℝ (F (k+1)) (F (k+2)) = edge F (k+1) by unfold edge; rw[show k+1+1 = k+2 by omega]) ▸ p
 apply edge_subset_trace (k+2); exact (show segment ℝ (F (k+2)) (F k) = edge F (k+2) by unfold edge; rw[show k+2+1 = k+3 by omega, f.periodic k]) ▸ p

private lemma openTriangle_off_trace {x : ℂ} (h : InOpenTriangle (F (k+1)) (F k) (F (k+2)) x) : x ∉ trace F := by
 rw [triangle_trace f k]; rintro ((p|p)|p)
 · exact notMem_left_side h.1 p
 · obtain ⟨i, j, a, b, e, rfl⟩ := p
   have Z : height (F (k+1)) (F k) (F (k+2)) (i • (F (k+1))+j • (F (k+2))) = 1 := by
      rw [height_affine _ _ i j e, height_first (noncollinear f k)];
      rw [show height (F (k+1)) (F k) (F (k+2)) (F (k+2)) = (1 : ℝ) by unfold height right; rw [left_third, left_first (cross_ne_zero_swap (noncollinear f k)), zero_add]]; linarith
   exact h.2.ne Z
 exact notMem_right_side h.1 ((segment_symm ℝ (F k) (F (k+2))) ▸ p)

end

variable {P : (n : ℤ)→VertexSequence→ℂ→Parity}
variable {F : VertexSequence} (f : IsGenericPolygon F 3) (T : IsWindingParity P)

local instance discreteParityTopology : TopologicalSpace Parity := ⊥
local instance : DiscreteTopology Parity := ⟨rfl⟩
include f T
private lemma exterior_parity (k : ℤ) {z : ℂ} (t : right (F (k+1)) (F k) (F (k+2)) z < 0) :
    P 3 F z = 0 := by
 let A := F (k+1)
 let B := F k
 let C := F (k+2)
 let d := (cross (C-B) (A-B))⁻¹
 let ℓ : ℂ →L[ℝ] ℝ := (-d*(A-B).im) • Complex.reCLM + (d*(A-B).re) • Complex.imCLM
 have v (w : ℂ) : ℓ w = ℓ B-right A B C w := by
   change -d*(A-B).im*w.re+d*(A-B).re*w.im = -d*(A-B).im*B.re+d*(A-B).re*B.im-right A B C w
   dsimp only [right, left, sub_re, sub_im, cross, d]
   simp only [div_eq_mul_inv]; ring
 refine T.zero_of_separated f ⟨ℓ, ?_⟩
 change right A B C z < 0 at t
 intro i ; obtain h|h|h := three_vertices f k i <;> rw [h,v z]
 · change ℓ B < _; linarith
 · change ℓ A < _; rw [v A, show right A B C A = 0 from left_third]; linarith
 change ℓ C < _; rw[v C, show right A B C C = 1 from left_first (cross_ne_zero_swap (noncollinear f k))]; linarith

omit f T in
private lemma affine_pos {a b x y : ℝ} (s : a+b = 1) (c : 0 ≤ a) (d : 0 ≤ b) (h : 0 < x)
    (k : 0 < y) :
    0 < a*x+b*y := by
 rcases lt_or_eq_of_le c with c|c
 · exact add_pos_of_pos_of_nonneg (mul_pos c h) (mul_nonneg d k.le)
 rw [← c, zero_mul, zero_add]; exact mul_pos (by linarith) k

omit f T in
private lemma affine_lt_one {a b x y : ℝ} (s : a+b = 1) (c : 0 ≤ a) (d : 0 ≤ b) (h : x < 1)
    (k : y < 1) :
    a*x+b*y < 1 := by
 have K := affine_pos s c d (sub_pos.mpr h) (sub_pos.mpr k); linarith

private lemma parity_eq_in_triangle (k : ℤ) {u v : ℂ} (hu : InOpenTriangle (F (k+1)) (F k)
      (F (k+2)) u) (hv : InOpenTriangle (F (k+1)) (F k) (F (k+2)) v) :
    P 3 F u = P 3 F v := by
 let S := segment ℝ u v
 have l (z) (h : z ∈ S) : z ∉ trace F := by
   refine openTriangle_off_trace f k ?_
   obtain ⟨a, b, c, d, w, rfl⟩ := h
   refine ⟨⟨?_, ?_⟩, ?_⟩
   · rw [left_affine u v a b w]; exact affine_pos w c d hu.1.1 hv.1.1
   · rw [right_affine u v a b w]; exact affine_pos w c d hu.1.2 hv.1.2
   rw [height_affine u v a b w]; exact affine_lt_one w c d hu.2 hv.2
 exact IsPreconnected.constant (convex_segment ..).isPreconnected
   (show ContinuousOn (P 3 F) S from fun x k => (continuousAt_const.congr_of_eventuallyEq
       (T.locally_constant f (l _ k))).continuousWithinAt) (left_mem_segment ..)
   (right_mem_segment ..)

omit f T in
private lemma cross_eq_right_mul_cross {A B C x : ℂ} (d : cross (A-B) (C-B) ≠ 0) :
 cross (A-B) (x-B) = right A B C x * cross (A-B) (C-B) := by
 rw [right, left, cross_skew (x-B), cross_skew (C-B), neg_div_neg_eq, div_mul_cancel₀ _ d]

omit f T in
private lemma parity_succ_eq_one {x y z : Parity} (b : x = z) (c : y = z+1) (p : x = 0) :
    y = 1 := by
  subst x; subst y; rw[p]; decide +revert

omit f T in
private lemma parity_pred_eq_one {x y z : Parity} (b : x = z+1) (c : y = z) (p : x = 0) :
    y = 1 := by
 subst x; subst y; apply add_right_cancel (b := (1 : Parity))
 rw[p, show (1 : Parity)+1 = 0 by decide +revert]

lemma triangle_parity {k y}
 (h : y ∈ convexHull ℝ ({F k, F (k+1), F (k+2)} : Set ℂ)) (n : y ∉ trace F) : P 3 F y = 1 := by
 let A := F (k+1)
 let B := F k
 let C := F (k+2)
 have U : y ∉ segment ℝ B A ∧ y ∉ segment ℝ B C ∧ y ∉ segment ℝ A C := by
   rw [triangle_trace f k] at n
   exact ⟨fun v => n (Or.inl (Or.inl v)), fun v => n (Or.inr ((segment_symm ℝ B C) ▸ v)),
       fun v => n (Or.inl (Or.inr v))⟩
 have d : cross (A-B) (C-B) ≠ 0 := noncollinear f k
 obtain ⟨p, r⟩ := T.edge_jump 3 F f
 let t := (2⁻¹ : ℝ) • B+(2⁻¹ : ℝ) • A
 have m : t ∈ openSegment ℝ B A := ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
 obtain ⟨l, q, s⟩ := left_edge_bounds d m
 let W (i : ℝ) : ℂ := (1-i)• t+i • C
 have eq (i : ℝ) : right A B C (W i) = i := by
    rw [show right A B C (W i) = (1-i)*_+i*_ from right_affine _ _ _ _ (show 1-i+i =
          1 from by linarith)]
    rw [q, show right A B C C = 1 from left_first (cross_ne_zero_swap d)]; ring
 let θ := cross (A-B) (C-B)
 have k₀(i:ℝ) : cross (A-B) (W i-B) = i*θ := by rw [cross_eq_right_mul_cross d,eq]
 have c : Continuous W := by unfold W; fun_prop
 have v : W 0 = t := by simp [W]
 obtain ⟨ε, e, j⟩ := Metric.mem_nhds_iff.mp (show _ from (c.continuousAt (v.symm ▸ r k t m)))
 obtain ⟨z, a, x⟩ := exists_between (lt_min e zero_lt_one)
 let X := W z
 let X' := W (-z)
 have g : InOpenTriangle A B C X := by
    refine ⟨⟨?_, (eq z).symm ▸ a⟩, ?_⟩
    · change 0 < left A B C ((1-z)•t+z • C)
      rw [left_affine _ _ _ _ (by ring), left_third]; nlinarith [(lt_min_iff.mp x).2]
    change height A B C ((1-z)•t+z • C) < 1
    rw [height_affine _ _ _ _ (by ring), show height A B C C = 1 from (show _ by unfold height; rw[left_third, right, left_first (cross_ne_zero_swap d)]; ring)]
    nlinarith [(lt_min_iff.mp x).2]
 have w : P 3 F X' = 0 := exterior_parity f T k (show right A B C X' < 0 from by change right _ _ _ (W _) < 0; rw [eq]; linarith)
 have r1 := j (mem_ball_zero_iff.mpr (show ‖z‖ < ε from by rw[Real.norm_eq_abs, abs_of_pos a]; exact (lt_min_iff.mp x).1))
 have r2 := j (mem_ball_zero_iff.mpr (show ‖-z‖ < ε from by rw[norm_neg, Real.norm_eq_abs, abs_of_pos a]; exact (lt_min_iff.mp x).1))
 rw [parity_eq_in_triangle f T k (inOpenTriangle d h U.1 U.2.1 U.2.2) g]
 rcases lt_or_gt_of_ne d with d|d
 · exact parity_succ_eq_one (r2.1 (by change 0 < cross (A-B) (X'-B); rw[k₀];exact mul_pos_of_neg_of_neg (neg_neg_of_pos a) d)) (r1.2 (by rw[k₀]; exact mul_neg_of_pos_of_neg a d)) w
 exact parity_pred_eq_one (r2.2 (by rw[k₀]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos a) d)) (r1.1 (by rw[k₀];exact mul_pos a d)) w

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open BarycentricCoordinates
section
variable {F : VertexSequence} {n : ℤ} (f : IsGenericPolygon F n)

private def vertices (F : VertexSequence) := range F

private def endpointPairs (F : VertexSequence) := range fun i : ℤ => (F i, F (i+1))

include f
private lemma finite_vertices : (vertices F).Finite := ((finite_Ico 0 n).image F).subset (by
 intro x h; obtain ⟨j, rfl⟩ := h
 obtain ⟨k,h⟩:= f.exists_shift 0 j; exact ⟨j+k • n,(by simpa using h),f.periodic.zsmul k j⟩)

omit f in
private lemma mem_vertices (_f : IsGenericPolygon F n) (i : ℤ) : F i ∈ vertices F :=
  mem_range_self _

private lemma vertex_notMem_edge {i j : ℤ} (m : F i ≠ F j) (v : F i ≠ F (j+1)) :
    F i ∉ edge F j := by
 rw [edge,←insert_endpoints_openSegment]; rintro (h|h|h)
 · exact m h
 · exact v h
 exact f.vertex_notMem_openEdge i j h

private lemma exists_exposed_vertex :
    ∃ (L : ℂ →L[ℝ] ℝ) (i : ℤ), ∀ p : ℤ, F p ≠ F i→L (F p) < L (F i) := by
 let V := vertices F
 let Sh := (fun (p : ℂ × ℂ) => (p.1.re-p.2.re)/(p.2.im-p.1.im)) '' (V ×ˢ V)
 obtain ⟨r, h⟩ :=
   (((finite_vertices f).prod (finite_vertices f)).image
       (fun (p : ℂ × ℂ) => (p.1.re-p.2.re)/(p.2.im-p.1.im))).exists_notMem
 let L := Complex.reCLM+r • Complex.imCLM
 obtain ⟨x, i, m⟩ := Finset.exists_max_image (finite_vertices f).toFinset L (by obtain ⟨x, h⟩ : V.Nonempty := ⟨F 0, mem_vertices f _⟩; exact ⟨x, (finite_vertices f).mem_toFinset.mpr h⟩)
 obtain ⟨j, e⟩ := (finite_vertices f).mem_toFinset.mp i
 refine ⟨L, j, fun p k => ?_⟩
 rw [e]
 refine (lt_of_le_of_ne (m (F p) ((finite_vertices f).mem_toFinset.mpr (mem_vertices f _))) ?_)
 intro d
 change (F p).re+r*(F p).im = x.re+r*x.im at d
 apply h
 have l : x.im-(F p).im ≠ 0 := fun l => k (by
   have m : x.im = (F p).im := sub_eq_zero.mp l; rw[m] at d
   rw [e]; exact Complex.ext (by linarith) m.symm)
 exact ⟨(F p, x), ⟨mem_vertices f _, e ▸ mem_vertices f j⟩, (div_eq_iff l).2 (by linarith)⟩

variable (k : ℤ)
include f in
private lemma incidentEdges (p : 4 ≤ n) : IncidentEdges (F k) (F (k+1)) (F (k+n-1)) (vertices F) (endpointPairs F) := by
 have nB : (F k) ≠ (F (k+n-1)) := f.distinct_vertices _ _ (by omega) (by omega)
 have nA : (F (k+1)) ≠ (F (k+n-1)) := f.distinct_vertices _ _ (by omega) (by omega)
 let d := f.noncollinear_of_distinct (f.adjacent_ne k) nB nA
 have id (z : ℤ) (h : z ≥ k) (v : z < k+n) (x : ℤ) (w : x ≥ k) (k' : x < k+n) :
     F x = F z ↔ x = z := by
    refine ⟨?_, fun t => congrArg F t⟩
    intro t; by_contra q; obtain q|q := lt_or_gt_of_ne q
    · exact f.distinct_vertices _ _ q (by omega) t
    exact f.distinct_vertices _ _ q (by omega) t.symm
 have U (p : ℂ) (d' : p ∈ vertices F) (q : height (F (k+1)) (F k) (F (k+n-1)) p = 1) : p = (F (k+1)) ∨ p = (F (k+n-1)) := by
    obtain ⟨i, rfl⟩ := d'
    by_contra! l
    have χ := collinear_of_height d q
    exact f.noncollinear_of_distinct l.1.symm nA l.2 χ
 refine ⟨d, finite_vertices f, ?_, ?_, U, ?_⟩
 · rintro x y ⟨j, e⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact ⟨mem_vertices f _, mem_vertices f _⟩
 · rintro x y ⟨j, e⟩
   obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
   obtain ⟨z, h⟩ := f.exists_shift k j
   let q := j+z • n
   rw [show segment ℝ (F j) (F (j+1)) = segment ℝ (F q) (F (q+1)) from ((edge_periodic f).zsmul z
         j).symm]
   by_cases m : q = k
   · rw [m]; exact Or.inl (subset_refl _)
   have C0 : (F (k+n-1)) = F (k+n-1) := rfl
   have h0 : k < q := lt_of_le_of_ne h.1 (Ne.symm m)
   have h1 : q < k+n := h.2
   have e : segment ℝ (F (k+n-1)) (F k) = edge F (k+n-1) := by
     unfold edge; rw [show k+n-1+1 = k+n by omega, f.periodic]
   by_cases r : q = k+n-1
   · right; left; rw [r, segment_symm ℝ (F k) (F (k+n-1)), e]
   have Q : F q ≠ (F k) := fun e => m ((id k le_rfl (by omega) q h0.le h1).mp e)
   have N : F (q+1) ≠ (F k) :=
     fun e => (show q+1 ≠ k by omega) ((id k le_rfl (by omega) (q+1) (by omega) (by omega)).mp e)
   right;right
   constructor
   · intro x h v
     rw [←insert_endpoints_openSegment] at h
     rcases h with h|h|h
     · exact False.elim (vertex_notMem_edge f (Ne.symm Q) (Ne.symm N) (h ▸ v))
     · exact h
     exact (f.notMem_other_edge h (Ne.symm Q) v).elim
   intro x h v
   have l : x ∈ edge F (k+n-1) := e ▸ (segment_symm ℝ (F k) (F (k+n-1))▸h)
   rw [edge, ← insert_endpoints_openSegment] at l
   rcases l with l|l|l
   · exact l
   · have l : x=(F k) := by have l : x=F (k+n-1+1) := l; rwa [show k+n-1+1=k+n by omega,f.periodic] at l
     exact (vertex_notMem_edge f (Ne.symm Q) (Ne.symm N) (l▸v)).elim
   refine False.elim (f.notMem_other_edge l ?_ v)
   exact fun l => r ((id (k+n-1) (by omega) (by omega) q (by omega) h1).mp l.symm)
 rintro x y ⟨j, e⟩ ⟨a, b⟩
 obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
 obtain ⟨i, s, t⟩ := f.exists_shift k j; let w := j+i • n
 have r : k ≤ w := s
 have v : w < k+n := t
 have f₁ : F w = F j := f.periodic.zsmul i j
 have f₂ : F (w+1)=F (j+1) := by rw [show w+1=j+1+i • n from by unfold w; omega]; exact f.periodic.zsmul i (j+1)
 rw [←f₁] at a
 rw [←f₂] at b
 have o (j : ℤ)(r : k ≤ j)(v : j < k+n)(a : height (F (k+1)) (F k) (F (k+n-1)) (F j) = 1) : j = k+1 ∨ j = k+n-1 :=
   (U _ (mem_vertices f j) a).imp ((id (k+1) (by omega) (by omega) j r v).mp)
     ((id (k+n-1) (by omega) (by omega) j r v).mp)
 have m := o w r v a
 by_cases h : w = k+n-1
 · have e : F (w+1) = (F k) := (congrArg F (show w+1 = k+n from by omega)).trans (f.periodic k)
   rw [e, height, right, left_origin, left_origin] at b; linarith
 have q := o (w+1) (by omega) (by omega) b; omega
private lemma cross_eq_right_mul {x : ℂ} (v : 4 ≤ n) : cross ((F (k+1))-(F k)) (x-(F k)) = right (F (k+1)) (F k) (F (k+n-1)) x * ((cross ((F (k+1))-(F k)) ((F (k+n-1))-(F k)))) := by
 have s := incidentEdges f k v
 rw[right, left, cross_skew (x-(F k)), cross_skew ((F (k+n-1))-(F k)), neg_div_neg_eq,
     div_mul_cancel₀ _ s.noncollinear]

private lemma off_incident_edges {x : ℂ} (h : right (F (k+1)) (F k) (F (k+n-1)) x < 0) :
    x ∉ segment ℝ (F k) (F (k+1)) ∧ x ∉ segment ℝ (F k) (F (k+n-1)) := by
 have d :=
   f.noncollinear_of_distinct (f.distinct_vertices k (k+n-1) (by linarith [f.three_le]) (by omega))
     (f.adjacent_ne k)
      (show (F (k+n-1)) ≠ (F (k+1)) from fun r => f.distinct_vertices (k+1) (k+n-1) (by linarith [f.three_le]) (by omega) r.symm)
 constructor <;> rintro ⟨i, j, a, b, c, rfl⟩
 · rw [right_affine _ _ _ _ c] at h; unfold right at h; rw [left_third, left_origin] at h; linarith
 · rw [right_affine _ _ _ _ c] at h; unfold right at h; rw [left_origin, left_first d] at h; linarith

private lemma exists_corner_neighborhood (_h : 4 ≤ n) :
   ∃ δ > (0 : ℝ), ∀z ∈ ball (F k) δ, z ∈ trace F → z ∈ segment ℝ (F k) (F (k+1)) ∪ segment ℝ (F k) (F (k+n-1)) := by
 let s := ⋃ i ∈ Set.Ioo k (k+n-1), edge F i
 have u : IsCompact s := (finite_Ioo ..).isCompact_biUnion fun i _ => by
    rw [edge, segment_eq_image_lineMap]; exact isCompact_Icc.image (by rw [show (AffineMap.lineMap (F i) (F (i+1)) : ℝ→ℂ) = (fun t => (1-t)• F i+t • F (i+1)) from funext fun t => AffineMap.lineMap_apply_module ..]; fun_prop)
 have p : (F k) ∉ s := by
   intro H; obtain ⟨i, ⟨i0, i1⟩, e⟩ := mem_iUnion₂.mp H
   exact vertex_notMem_edge f (f.distinct_vertices _ _ i0 (by omega))
     (f.distinct_vertices _ _ (by omega) (by omega)) e
 obtain ⟨δ, d, b⟩ := Metric.mem_nhds_iff.mp (u.isClosed.isOpen_compl.mem_nhds p)
 refine ⟨δ, d, ?_⟩
 intro z c v; rw [f.trace_eq_iUnion k] at v
 obtain ⟨i, h, e⟩ := mem_iUnion₂.mp v
 rcases h.1.eq_or_lt with k0|k0
 · exact Or.inl (k0.symm ▸ e)

 by_cases m : i = k+n-1
 · refine Or.inr ?_; rw [segment_symm]; refine (?_ : segment ℝ (F (k+n-1)) (F k) = edge F i) ▸ e
   subst i; unfold edge; rw [show k+n-1+1 = k+n by omega, f.periodic]
 exact False.elim ((b c : z ∉ s) (mem_iUnion₂.mpr ⟨i, ⟨k0, by have o := h.2; omega⟩, e⟩))

variable {P : (n : ℤ)→VertexSequence→ℂ→Parity} (p : IsWindingParity P)

omit f in
private lemma weighted_lt {x y z : ℝ} (a b : ℝ) (u : 0 < a+b) (d : 0 ≤ a) (e : 0 ≤ b) (h : x < y)
    (g : x < z) :
    (a+b)*x < a*y+b*z := by
 rcases d.eq_or_lt with d|d
 · rw [←d] at u ⊢; simp only [zero_add, zero_mul] at u ⊢; exact mul_lt_mul_of_pos_left g u
 nlinarith [mul_le_mul_of_nonneg_left g.le e, mul_lt_mul_of_pos_left h d]

local instance parityTopology : TopologicalSpace Parity := ⊥
local instance : DiscreteTopology Parity:=⟨rfl⟩
include p
private lemma parity_constant (s : Set ℂ) (h : IsPreconnected s) (w : ∀x ∈ s, x ∉ trace F) {x y : ℂ}
    (u : x ∈ s) (v : y ∈ s) :
    P n F x = P n F y :=
  h.constant (show ContinuousOn _ _ from fun _x j => ContinuousAt.continuousWithinAt
      (continuousAt_const.congr_of_eventuallyEq (p.locally_constant f (w _ j)))) u v

variable (L : ℂ→L[ℝ]ℝ) (i : ∀ j, F j ≠ F k → L (F j) < L (F k)) (v : 4 ≤ n)

private def interpolate (x y : ℂ) (t : ℝ) := (1-t) • x+t • y

omit f p in
private lemma eventually_interpolate_mem {x y : ℂ} {U : Set ℂ} (o : U ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, interpolate x y t ∈ U ∧ 0 < t ∧ t < 1 := by
 have m : interpolate x y 0=x := by simp[interpolate]
 have k : Continuous (interpolate x y) := by unfold interpolate; fun_prop
 have P : ∀ᶠ t : ℝ in 𝓝 0, interpolate x y t ∈ U := k.continuousAt (m.symm ▸ o)
 filter_upwards [P.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
     (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with y a b
   c
 exact ⟨a, b, c⟩

private theorem parity_eq_in_cone {δ : ℝ} (h : ∀x ∈ ball (F k) δ, x ∈ trace F→x ∈
      segment ℝ (F k) (F (k+1))∪segment ℝ (F k) (F (k+n-1)))
     {x y : ℂ} (hx : x ∈ ball (F k) δ) (hy : y ∈ ball (F k) δ) (k₁ : InOpenCone (F (k+1)) (F k) (F (k+n-1)) x)
       (k₂ : InOpenCone (F (k+1)) (F k) (F (k+n-1)) y) : P n F x = P n F y := by
 refine parity_constant f p (segment ℝ x y) (convex_segment ..).isPreconnected ?_
   (left_mem_segment ..) (right_mem_segment ..)
 intro z w t; have hz := h z ((convex_ball (F k) δ).segment_subset hx hy w) t
 obtain ⟨a, b, c, d, u, rfl⟩ := w
 have g : InOpenCone (F (k+1)) (F k) (F (k+n-1)) (a • x+b • y) := by
   constructor
   · rw[left_affine _ _ _ _ u]; exact (by simpa using weighted_lt a b (by linarith) c d k₁.1 k₂.1)
   · rw[right_affine _ _ _ _ u]; exact (by simpa using weighted_lt a b (by linarith) c d k₁.2 k₂.2)
 exact hz.elim (notMem_left_side g) (notMem_right_side g)

private lemma parity_eq_below {δ : ℝ} (h : ∀x ∈ ball (F k) δ, x ∈ trace F→x ∈
      segment ℝ (F k) (F (k+1))∪segment ℝ (F k) (F (k+n-1)))
     {x y : ℂ} (hx : x ∈ ball (F k) δ) (hy : y ∈ ball (F k) δ) (k₁ : right (F (k+1)) (F k) (F (k+n-1)) x < 0)
       (k₂ : right (F (k+1)) (F k) (F (k+n-1)) y < 0) : P n F x = P n F y := by
 refine parity_constant f p (segment ℝ x y) (convex_segment ..).isPreconnected ?_
   (left_mem_segment ..) (right_mem_segment ..)
 intro z w t; have hz := h z ((convex_ball ..).segment_subset hx hy w) t
 obtain ⟨a, b, c, d, u, rfl⟩ := w
 have q : right (F (k+1)) (F k) (F (k+n-1)) (a • x+b • y) < 0 := by
    rw [right_affine x y a b u]
    have Q := weighted_lt a b (show 0 < a+b by linarith) c d (neg_pos.mpr k₁) (neg_pos.mpr k₂); linarith
 exact hz.elim (off_incident_edges f k q).1 (off_incident_edges f k q).2

include i v

private lemma exists_exterior_near_vertex {δ : ℝ} (q : 0 < δ) :
    ∃ x ∈ ball (F k) δ, right (F (k+1)) (F k) (F (k+n-1)) x < 0 ∧ P n F x = 0 := by
 let U (t : ℝ) := (1+t) • (F k) - t • (F (k+n-1))
 have k' : U 0=(F k) := by simp [U]
 have b' : Continuous U := by unfold U; fun_prop
 have K : ∀ᶠ t in 𝓝 0, U t ∈ ball (F k) δ := b'.continuousAt (k'.symm ▸ Metric.ball_mem_nhds _ q)
 obtain ⟨t, m, h⟩ :=
   ((K.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 <
         t from self_mem_nhdsWithin)).exists
 have g : U t=(1+t) • (F k) + (-t) • (F (k+n-1)) := by simp [U,sub_eq_add_neg,neg_smul]
 use U t, m
 constructor
 · rw[g, right_affine _ _ _ _ (by ring), right, left_origin, right,
       left_first (cross_ne_zero_swap (incidentEdges f k v).noncollinear)]
   linarith
 refine p.zero_of_separated f ⟨L, fun j => ?_⟩
 have Q : L (F j) ≤ L (F k) := by
     by_cases h : F j = (F k)
     · rw [h]
     exact (i j h).le
 apply Q.trans_lt
 rw [g, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
 nlinarith [i (k+n-1) (Ne.symm (f.distinct_vertices k (k+n-1) (by omega) (by omega)))]

private lemma parity_one_in_cone :
    ∃ δ > (0 : ℝ), ∀ x ∈ ball (F k) δ, InOpenCone (F (k+1)) (F k) (F (k+n-1)) x → P n F x = 1 := by
 obtain ⟨r, b, t⟩ := exists_corner_neighborhood f k v
 obtain ⟨z, q, l, d⟩ := exists_exterior_near_vertex f k p L i v b
 obtain ⟨m, e, h, h'⟩ :=
   (eventually_interpolate_mem (x := (F k)) (y := (F (k+1))) (U := ball (F k) r) (Metric.ball_mem_nhds (F k) b)).exists
 let V := interpolate (F k) (F (k+1)) m
 have Vc : V ∈ ball (F k) r := e
 have l₀ : V ∈ openSegment ℝ (F k) (F (k+1)) := ⟨1-m, m, by linarith, h, by ring, rfl⟩
 have L₁ : 0 < left (F (k+1)) (F k) (F (k+n-1)) V := by
   calc 0 < m := h
        _ = _ := ?_
   rw [show V = (1-m)•(F k)+m•(F (k+1)) from rfl, left_affine _ _ _ _ (by ring), left_origin, left_first (incidentEdges f k v).noncollinear]; ring
 have L₂ : right (F (k+1)) (F k) (F (k+n-1)) V = 0 := by
    rw [show V = (1-m)•(F k)+m•(F (k+1)) from rfl, right_affine _ _ _ _ (by ring), show right (F (k+1)) (F k) (F (k+n-1)) (F k) = 0 from left_origin, show right (F (k+1)) (F k) (F (k+n-1)) (F (k+1)) = 0 from left_third]; ring
 obtain ⟨w, W⟩ := p.edge_jump n F f
 let H := interpolate V (F (k+n-1))
 have rightt (x : ℝ) : right (F (k+1)) (F k) (F (k+n-1)) (H x) = x := by
    rw [show H x = (1-x)•V+x•(F (k+n-1)) from rfl, right_affine _ _ _ _ (by ring), L₂,
      show right (F (k+1)) (F k) (F (k+n-1)) (F (k+n-1)) = 1 from left_first (cross_ne_zero_swap (incidentEdges f k v).noncollinear)]; ring
 have Hy : Continuous H := by unfold H interpolate; fun_prop
 have H0 : H 0=V:= by simp[H,interpolate]
 have rig (x:ℝ) : cross ((F (k+1))-(F k)) (H x-(F k))= x*((cross ((F (k+1))-(F k)) ((F (k+n-1))-(F k)))) := by rw [cross_eq_right_mul f k v,rightt]
 have Bump :
     ∀ᶠ x in 𝓝 (0 : ℝ), (H x ∈ ball (F k) r ∧ (0 < x*((cross ((F (k+1))-(F k)) ((F (k+n-1))-(F k)))) → P n F (H x) = w) ∧
         (x*((cross ((F (k+1))-(F k)) ((F (k+n-1))-(F k)))) < 0 →P n F (H x) = w+1)) := by
     filter_upwards [(show ∀ᶠ x in 𝓝 (0 : ℝ), H x ∈ ball (F k) r from Hy.continuousAt
           (H0.symm ▸ isOpen_ball.mem_nhds Vc)),
          Hy.continuousAt.eventually (p:=fun x=> (0<cross ((F (k+1))-(F k)) (x-(F k))→P n F x=w) ∧ (cross ((F (k+1))-(F k)) (x-(F k))<0→P n F x=w+1)) (by rw [H0]; exact W k V l₀)] with x hx v
     rwa [←rig, and_iff_right hx]
 obtain ⟨ε, c, f⟩ := Metric.mem_nhds_iff.mp Bump
 obtain ⟨u, U, u₁⟩ := exists_between (lt_min c zero_lt_one)
 let X := H u
 let Y := H (-u)
 obtain ⟨px, p1, p0⟩ := f (mem_ball_zero_iff.mpr (show ‖u‖ < ε from by rw[Real.norm_eq_abs, abs_of_pos U]; exact (lt_min_iff.mp u₁).1))
 obtain ⟨py, q1, q0⟩ := f (mem_ball_zero_iff.mpr (show ‖-u‖ < ε from by rw[norm_neg, Real.norm_eq_abs, abs_of_pos U]; exact (lt_min_iff.mp u₁).1))
 have e₂ : P n F Y = 0 := (parity_eq_below (f := (‹IsGenericPolygon F n›)) k p t py q (by rw[rightt]; linarith) l).trans d
 have X₀ : P n F X = 1 := by
    rcases lt_or_gt_of_ne (incidentEdges ‹IsGenericPolygon F n› k v).noncollinear with H|H
    · rw [show X = _ from rfl, p0 (mul_neg_of_pos_of_neg U H), ← q1 (mul_pos_of_neg_of_neg (by linarith : -u < 0) H), e₂]; decide +revert
    have D := p1 (mul_pos U H); have N := q0 (mul_neg_of_neg_of_pos (by linarith : -u < 0) H)

    have BUMP : ∀ w:Parity, w+1=0 →w=1 := by decide
    exact D.trans (BUMP _ (N.symm.trans e₂))
 have Y₀ : InOpenCone (F (k+1)) (F k) (F (k+n-1)) X := by
   refine ⟨?_, ?_⟩
   · change 0 < left (F (k+1)) (F k) (F (k+n-1)) ((1-u)•V+u • (F (k+n-1)))
     rw [left_affine _ _ _ _ (by ring), left_third]; nlinarith [(lt_min_iff.mp u₁).2]
   change 0 < right (F (k+1)) (F k) (F (k+n-1)) (H u); rwa [rightt]
 exact ⟨r, b, fun y z h => (parity_eq_in_cone ‹IsGenericPolygon F n› k p t z px h Y₀).trans X₀⟩

omit p L i v in
omit f in
private lemma off_trace_of_offEdges (_f : IsGenericPolygon F n) (z : ℂ)
    (h : OffEdges (endpointPairs F) z) :
    z ∉ trace F := by
 intro x; obtain ⟨i, w⟩ := mem_iUnion.mp x
 exact h _ _ (mem_range_self i) w

private lemma parity_one_on_ray {x : ℂ} (h : ∀ z ∈ openSegment ℝ (F k) x, InOpenTriangle (F (k+1)) (F k) (F (k+n-1)) z ∧
      OffEdges (endpointPairs F) z) :
 ∀ y ∈ openSegment ℝ (F k) x, P n F y = 1 := by
 obtain ⟨δ, d, o⟩ := parity_one_in_cone f k p L i v
 obtain ⟨q, hq, s, t⟩ :=
   (eventually_interpolate_mem (x := (F k)) (y := x) (Metric.ball_mem_nhds _ d)).exists
 have H : interpolate (F k) x q ∈ openSegment ℝ (F k) x := ⟨1-q, q, by linarith, s, by ring, rfl⟩
 intro y hx
 refine (parity_constant f p (openSegment ℝ (F k) x) (convex_openSegment ..).isPreconnected
     (fun x j => off_trace_of_offEdges f x (h _ j).2) hx H).trans ?_
 exact o _ hq (h _ H).1.1

private lemma exists_interior_diagonal :
    ∃ x y : ℤ, x+1 < y ∧ y+1 < x+n ∧ IsInteriorDiagonal (P n F) F x y := by
 rcases exists_clear_diagonal (incidentEdges f k v) with c|⟨z,h,d,H⟩
 · refine ⟨k+1,k+n-1,by omega,?_ ,?_⟩
   · omega
   intro z e
   obtain ⟨l, g, m⟩ := c z e
   let t := insert z (openSegment ℝ (F k) z)
   let y := midpoint ℝ (F k) z
   have h : y ∈ openSegment ℝ (F k) z := midpoint_mem_openSegment _ _
   refine ⟨off_trace_of_offEdges f z g, (parity_constant f p t
       ((convex_openSegment ..).isPreconnected.subset_closure (subset_insert ..)
         (insert_subset (segment_subset_closure_openSegment (right_mem_segment ..)) subset_closure))
       ?_ (mem_insert ..) (mem_insert_of_mem _ h)).trans (parity_one_on_ray f k p L i v m y h)⟩
   rintro w (e|a)
   · exact e ▸ off_trace_of_offEdges f _ g
   exact off_trace_of_offEdges f _ (m _ a).2
 obtain ⟨j, rfl⟩ := h; obtain ⟨l, s, t⟩ := f.exists_shift k j
 let q := j+l • n
 have d0 : k ≤ q := s; have d1 : q < k+n := t
 have Q : F q = F j := f.periodic.zsmul l j
 have e :
     ∀ x ∈ openSegment ℝ (F k) (F q), InOpenTriangle (F (k+1)) (F k) (F (k+n-1)) x ∧ OffEdges (endpointPairs F) x :=
       Q.symm ▸ H
 have J₁ : F q ≠ F k := fun e => notMem_left_side d.1 (Q ▸ (?_ : F q ∈ segment ℝ (F k) (F (k+1))))
 · have J₂ : F q ≠ (F (k+1)) := fun h => notMem_left_side d.1 ((Q.symm.trans h).symm ▸ right_mem_segment ..)
   have J₃ : F q ≠ (F (k+n-1)) :=
     fun h => notMem_right_side d.1 ((Q.symm.trans h).symm ▸ right_mem_segment ..)
   have l : k < q := d0.lt_of_ne (fun e => J₁ (e ▸ rfl))
   have r : q ≠ k+1 := fun h => J₂ (congrArg F h)
   have u : q ≠ k+n-1 := fun h => J₃ (congrArg F h)
   refine ⟨k,
       q, by omega, by omega, fun w h => ⟨off_trace_of_offEdges f _ (e _ h).2, parity_one_on_ray f k p L i v e _ h⟩⟩
 rw[e]; exact left_mem_segment ..
end

theorem hasInteriorDiagonals : HasInteriorDiagonals := by
 intro P p F n f v
 obtain ⟨L, k, i⟩ := exists_exposed_vertex f
 exact exists_interior_diagonal f k p L i v

end

end OAI.Topology.Schoenflies.EarDecomposition

end

section

namespace OAI.Topology.Schoenflies

noncomputable section
open Filter Function Set _root_.Topology
open scoped _root_.Topology NNReal Real ComplexConjugate

namespace WindingNumber
open Complex

def edgeProduct (a b z : ℂ) := (b-z)*conj (a-z)

lemma continuous_edgeProduct (a b : ℂ) : Continuous (edgeProduct a b) := by
  unfold edgeProduct; fun_prop

lemma reverse_edgeProduct (a b z : ℂ) : edgeProduct b a z = conj (edgeProduct a b z) := by
  simp [edgeProduct, mul_comm]

lemma im_edgeProduct (a b z : ℂ) : (edgeProduct a b z).im = cross (b-a) (z-a) := by
  simp[edgeProduct, cross, mul_im]; ring

lemma mem_slitPlane_iff (a b : ℂ) {z : ℂ} : edgeProduct a b z ∈ slitPlane ↔ z ∉ segment ℝ a b := by
 constructor
 · intro h i
   rcases i with ⟨r, s, t, u, e, rfl⟩
   rw[show edgeProduct a b _ = (-(r*s*(Complex.normSq (a-b))) : ℝ) from ?_] at h
   · rw [ofReal_mem_slitPlane] at h
     nlinarith [mul_nonneg (mul_nonneg t u) (normSq_nonneg (a-b))]
   · rw[show r = 1-s from eq_sub_of_add_eq e]

     apply Complex.ext <;> simp [edgeProduct, Complex.mul_im, Complex.mul_re, Complex.normSq_apply] <;> ring
 intro h
 by_contra k
 have m : a-z ≠ 0 := sub_ne_zero.mpr (fun e => h (e ▸ left_mem_segment ℝ a b))
 have n : b-z ≠ 0 := sub_ne_zero.mpr (fun e => h (e ▸ right_mem_segment ℝ a b))
 obtain ⟨s, t⟩ :=
   show (edgeProduct a b z).re ≤ 0 ∧ (edgeProduct a b z).im =
     0 from ⟨not_lt.mp (fun i => k (Or.inl i)), of_not_not (fun i => k (Or.inr i))⟩
 let p := normSq (a-z)
 have hp : 0 < p := normSq_pos.mpr m
 let r := -(edgeProduct a b z).re
 let c := r+p
 have hr : 0 ≤ r := neg_nonneg.mpr s
 have v : c > 0 := add_pos_of_nonneg_of_pos hr hp
 have w : (r : ℝ) • (a-z)+p • (b-z) = 0 := by
   rw [show (r : ℝ) • _ = (-edgeProduct a b z)*(a-z) from ?_, show (p : ℝ) • (b-z) =
       (b-z)*(conj (a-z)*(a-z)) from ?_]
   · unfold edgeProduct; ring
   · rw [Complex.real_smul]; unfold p; rw [mul_comm (conj _), Complex.mul_conj]; ring
   · rw [Complex.real_smul, show ((r : ℝ) : ℂ) = -edgeProduct a b z from Complex.ext rfl
         (by simp[t])]
 apply h
 refine ⟨r/c, p/c, div_nonneg hr v.le, div_nonneg hp.le v.le, ?_, ?_⟩
 · rw[←add_div, show r+p = c from rfl, div_self v.ne']
 suffices (r : ℝ) • a+p • b = c • z from by
   rw [show r/c = c⁻¹*r from by field, show p/c = c⁻¹*p from by field, mul_smul, mul_smul, ←smul_add, this, inv_smul_smul₀ v.ne' z];
 rw [show c = r+p from rfl, add_smul]
 simp only [smul_sub] at w
 linear_combination w

lemma arg_on_edge {a b z : ℂ} (m : z ∈ openSegment ℝ a b) (u : a ≠ b) :
    (edgeProduct a b z).arg = π := by
 rw [Complex.arg_eq_pi_iff]
 suffices d : (edgeProduct a b z) ≠ 0 by
   obtain ⟨s, t⟩ := show (edgeProduct a b z).re ≤ 0 ∧ (edgeProduct a b z).im = 0 from
     let k := mt (mem_slitPlane_iff a b).mp (not_not_intro (openSegment_subset_segment _ _ _ m)); ⟨not_lt.mp (fun i => k (Or.inl i)), of_not_not (fun i => k (Or.inr i))⟩
   exact ⟨lt_of_le_of_ne s (fun e => d (Complex.ext e t)), t⟩
 exact mul_ne_zero (sub_ne_zero.mpr (fun q => u (right_mem_openSegment_iff.mp (q.symm ▸ m))))
   ((map_ne_zero _).mpr (sub_ne_zero.mpr (fun v => u (left_mem_openSegment_iff.mp (v.symm ▸ m)))) )

open EarDecomposition Real
variable {F G : VertexSequence} {n : ℤ} {a b c i j : ℤ}

def angleSum (F : VertexSequence) (a b : ℤ) (z : ℂ) : ℝ :=
  ∑ i ∈ Finset.Ico a b, arg (edgeProduct (F i) (F (i+1)) z)

lemma angleSum_split (u : a ≤ b) (v : b ≤ c) (z : ℂ) :
    angleSum F a c z = angleSum F a b z + angleSum F b c z := by
 classical
 rw [angleSum, angleSum, angleSum, show Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c from ?_,
     Finset.sum_union]
 · exact Finset.disjoint_left.mpr (fun i k h => by simp only [Finset.mem_Ico] at *; omega)
 ext i; simp; omega

lemma angleSum_succ (u : a ≤ b) (z) :
    angleSum F a (b+1) z = angleSum F a b z+(edgeProduct (F b) (F (b+1)) z).arg := by
 rw [angleSum_split u (show b ≤ b+1 by omega)]
 have h : Finset.Ico b (b+1) = {b}:= Finset.ext fun _=> by simp; omega
 simp [angleSum, h]

lemma angleSum_shift_one (v : Periodic F n) (j : ℤ) (p : 0 < n) (z) :
    angleSum F (j+1) (j+1+n) z = angleSum F j (j+n) z := by
 rw[show j+1+n = j+n+1 by omega]
 have s : angleSum F j (j+n+1) z = angleSum F j (j+n) z+(edgeProduct (F j) (F (j+1)) z).arg := by
   rw [angleSum_succ (by omega), v, show j+n+1 = j+1+n by omega, v]
 have t := angleSum_split (F := F) (show j ≤ j+1 by omega) (show j+1 ≤ j+n+1 by omega) z
 rw[angleSum_succ (le_refl j)] at t
 have a : angleSum F j j z = 0:= by simp [angleSum]
 linarith

lemma angleSum_shift (u : Periodic F n) (p : 0 < n) (i : ℤ) (z : ℂ) :
    angleSum F i (i+n) z = angleSum F 0 n z := by
 induction i using Int.induction_on with
 | zero => simp
 | succ i ih => rw[angleSum_shift_one u i p,ih]
 | pred i ih =>
   rw[←ih];
   let s := angleSum_shift_one u (-(i : ℤ)-1) p z; rw[sub_add_cancel] at s; exact s.symm

lemma exists_winding (u : Periodic F n) (p : 0 ≤ n) (z : ℂ) (k : ∀i : ℤ, F i ≠ z) :
    ∃ i : ℤ, angleSum F 0 n z = i*(2*π) := by
 have h (j : ℕ) : (↑(angleSum F 0 j z) : Real.Angle) = (arg (F j-z) : ℝ)-(arg (F 0-z) : ℝ) := by
   induction j with
   | zero => simp[angleSum]
   | succ j ih =>
     push_cast; rw [angleSum_succ (by exact_mod_cast Nat.zero_le j), Angle.coe_add, ih, edgeProduct, arg_mul_coe_angle (sub_ne_zero.mpr (k _)) ((map_ne_zero _).mpr (sub_ne_zero.mpr (k _))), arg_conj_coe_angle]; abel
 rw [← Int.toNat_of_nonneg p]
 obtain ⟨i, w⟩ :=
   Angle.coe_eq_zero_iff.mp (show ((angleSum F 0 (n.toNat) z : ℝ) : Real.Angle) = 0 from by
    rw [h n.toNat,Int.toNat_of_nonneg p,show F n=F 0 from by simpa using u 0]; simp)
 exact ⟨_, by simpa [zsmul_eq_mul] using w.symm⟩

lemma turns_injective {p q : ℤ} {x : ℝ} (t : x = p*(2*π)) (m : x = q*(2*π)) : p = q := by
 exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' (t.symm.trans m)

open Classical in
def winding (n : ℤ) (F : VertexSequence) (x : ℂ) : ℤ :=
  if h : ∃i : ℤ, angleSum F 0 n x = i*(2*π) then h.choose else 0

lemma angleSum_eq (u : Periodic F n) (p : 0 ≤ n) (z : ℂ) (k : ∀i : ℤ, F i ≠ z) :
    angleSum F 0 n z = winding n F z*(2*π) := by
 classical
 unfold winding; split
 · exact Classical.choose_spec ‹_›
 exact absurd (exists_winding u p z k) ‹_›

def parity (n : ℤ) (F : VertexSequence) (x : ℂ) : Parity := winding n F x

lemma separation_turns (p q:ℤ) (h:p≠q) : π < |(p*(2*π):ℝ)-(q*(2*π):ℝ)|:= by
 rw[← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos]
 have s: (1:ℝ)≤ |(p:ℝ)-q| := by exact_mod_cast ((show (1:ℤ)≤|p-q| by grind))
 nlinarith [Real.pi_pos]

private lemma continuousAt_winding {X : Type*} [TopologicalSpace X] {G : X→VertexSequence} {k : X→ℂ}
    (c : ∀i, Continuous (fun x => G x i)) (j : Continuous k) (p : ∀x, Periodic (G x) n) (g : 0 ≤ n)
    (d : ∀ x i, k x ∉ edge (G x) i) (x : X) : ContinuousAt (fun z => winding n (G z) (k z)) x := by
 let m(z) := angleSum (G z) 0 n (k z)
 have h : Continuous m :=
   continuous_finsetSum _ (fun i _ => continuous_iff_continuousAt.mpr
       (fun z => (Complex.continuousAt_arg ((mem_slitPlane_iff _ _).mpr (d z i))).comp
         (f := fun x => edgeProduct (G x i) (G x (i+1)) (k x)) (((c _).sub j).mul
           ((conjCLE.continuous.comp ((c _).sub j)))).continuousAt))
 apply (continuousAt_const (y := winding n (G x) (k x))).congr
 filter_upwards [(h.continuousAt).eventually (Metric.ball_mem_nhds (m x) Real.pi_pos)] with y w
 by_contra b
 have a := separation_turns _ _ b
 have Q₁ (z : X) : m z = winding n (G z) (k z)*(2*π) :=
   angleSum_eq (p z) g _ (fun i t => d z i (t ▸ left_mem_segment ℝ _ _))
 have i := Metric.mem_ball.mp w
 rw [Real.dist_eq, Q₁, Q₁, abs_sub_comm] at i; linarith

private lemma vertex_mem_trace (_h : Periodic F n) (_p : 0 < n) (i : ℤ) :
    F i ∈ EarDecomposition.trace F :=
  mem_iUnion_of_mem i (left_mem_segment ℝ _ _)

lemma finite_vertices (u : Periodic F n) (p : 0 < n) : (range F).Finite := by
 apply Set.Finite.subset ((Finset.Ico 0 n).finite_toSet.image F)
 rintro _ ⟨j, rfl⟩
 let i := j%n
 refine ⟨i, Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt p), Int.emod_lt_of_pos _ p⟩, ?_⟩
 rw [show i = j-j/n*n by simp [i, Int.emod_def, _root_.mul_comm]]
 simpa [zsmul_eq_mul] using u.sub_zsmul_eq (x := j) (j/n)

lemma eventually_eq_parity (h : IsGenericPolygon F n) {x} (u : x ∉ EarDecomposition.trace F) :
    parity n F=ᶠ[𝓝 x] fun _ => parity n F x := by
 have p : 0 < n := lt_of_lt_of_le (by decide : (0 : ℤ) < 3) h.three_le
 have k : ∀ᶠ y in 𝓝 x, ∀ i : ℤ, F i ≠ y :=
   ((finite_vertices h.periodic p).isClosed.isOpen_compl.eventually_mem (show x ∉
         range F from fun ⟨i, w⟩ => u (w ▸ WindingNumber.vertex_mem_trace h.periodic p i))).mono
     (fun _ h i e => h ⟨i, e⟩)
 have j : ContinuousAt (fun y => angleSum F 0 n y) x :=
   tendsto_finsetSum _ fun i _ => (Complex.continuousAt_arg ((mem_slitPlane_iff _ _).mpr
         (fun q => u (mem_iUnion_of_mem i q)))).comp (continuous_edgeProduct _ _).continuousAt
 filter_upwards [k, j.eventually (Metric.ball_mem_nhds (angleSum F 0 n x) Real.pi_pos)] with y hy t
 apply congrArg (fun i : ℤ => (i : Parity))
 by_contra b
 have w := separation_turns _ _ b
 have h' := Metric.mem_ball.mp t
 rw[Real.dist_eq, angleSum_eq h.periodic p.le y hy, angleSum_eq h.periodic p.le x
     (fun i t => u (t ▸ WindingNumber.vertex_mem_trace h.periodic p i))] at h'
 linarith

lemma parity_eq_zero_of_separated (h : IsGenericPolygon F n) {x : ℂ} (l : ℂ→L[ℝ]ℝ)
    (u : ∀i, l (F i) < l x) :
    parity n F x = 0 := by
 let P := {t:ℂ| l t < l x}
 have c : Convex ℝ P := convex_halfSpace_lt l.toLinearMap.isLinear _
 let G (z : unitInterval)(i : ℤ) : ℂ := (1-z.val) • F 0+z.val • F i
 have g (z i) : G z i ∈ P := c (u 0) (u i) (sub_nonneg.mpr z.prop.2) z.prop.1 (sub_add_cancel ..)
 have d : Continuous (fun z=> winding n (G z) x):= continuous_iff_continuousAt.mpr <| continuousAt_winding (k:=fun _=> x)
   (fun i => (continuous_const.sub continuous_subtype_val).smul continuous_const |>.add (continuous_subtype_val.smul continuous_const))
   continuous_const (fun z i => by simp[h.periodic i, G]) h.length_pos.le (fun z i v => lt_irrefl (l x) (c.segment_subset (g z i) (g z (i+1)) v))
 have w : winding n F x = winding n ((fun _ => F 0) : VertexSequence) x := by
   simpa [G] using (isPreconnected_range d).subsingleton (mem_range_self
       (f := fun z => winding n (G z) x) 1) (mem_range_self 0)
 let W := F 0-x
 have sz : angleSum ((fun _ => F 0) : VertexSequence) 0 n x = 0 := Finset.sum_eq_zero (fun i t => by
     change arg (W*conj W) = 0; rw [mul_conj]; exact arg_ofReal_of_nonneg (normSq_nonneg W))
 have m :=
   angleSum_eq (F := fun _ => F 0) (fun _ => rfl) h.length_pos.le x
     (fun i t => (u 0).ne (congrArg (fun t => l t) t))
 have k : winding n ((fun _ => F 0) : VertexSequence) x = 0 := turns_injective m (by simpa using sz)
 unfold parity
 simp [w, k]

lemma arg_reverse {a b x : ℂ} (p : x ∉ segment ℝ a b) :
    arg (edgeProduct b a x) = -arg (edgeProduct a b x) := by
 rw[reverse_edgeProduct, arg_conj, if_neg (mem_slitPlane_iff_arg.mp
       ((mem_slitPlane_iff _ _).mpr p)).1]

private lemma angleSum_subpolygon (h : IsSubpolygon F G a b) (e : a ≤ b) (z : ℂ) :
    angleSum G a (a+(b-a+1)) z = angleSum F a b z+arg (edgeProduct (F b) (F a) z) := by
 rw [show a+(b-a+1) = b+1 by ring, angleSum_succ e]
 rw [show G b = F b from h.2 e le_rfl, show G (b+1) =
     F a from (by rw [show b+1 = a+(b-a+1) by ring, h.1, h.2 le_rfl e])]
 congr 1
 exact Finset.sum_congr rfl fun i t => by
   simp only [Finset.mem_Ico] at t
   rw [h.2 t.1 t.2.le, h.2 (by omega) (by omega)]

lemma parity_split {P Q : VertexSequence} {x : ℂ} (e : a+1 < b) (l : b+1 < a+n)
    (u : IsGenericPolygon F n) (p : IsGenericPolygon P (b-a+1)) (q : IsGenericPolygon Q (a+n-b+1))
    (v : IsSubpolygon F P a b) (w : IsSubpolygon F Q b (a+n)) (s : x ∉ EarDecomposition.trace F)
    (i : x ∉ EarDecomposition.trace P) (t : x ∉ EarDecomposition.trace Q) :
    parity n F x = parity (b-a+1) P x+parity (a+n-b+1) Q x := by
 have a' : angleSum F 0 n x = angleSum P 0 (b-a+1) x + angleSum Q 0 (a+n-b+1) x := by
   rw [←angleSum_shift p.periodic p.length_pos a x, ←angleSum_shift q.periodic q.length_pos b x,
       angleSum_subpolygon v (by omega), angleSum_subpolygon w (by omega), u.periodic]
   rw [arg_reverse (a := F a) (b := F b) ?_]
   · rw [← angleSum_shift u.periodic u.length_pos a x, angleSum_split (b := b) (by omega)
         (by omega)]
     abel
   intro r; apply i; apply edge_subset_trace (F := P) b; dsimp[edge]
   rw [v.2 (by omega) le_rfl, show b+1 = a+(b-a+1) by ring, v.1, v.2 le_rfl (by omega), segment_symm]; exact r
 unfold parity
 rw[show winding n F x = winding (b-a+1) P x+winding (a+n-b+1) Q x from ?_]
 · push_cast; rfl
 apply turns_injective (angleSum_eq u.periodic u.length_pos.le x
     (fun j k => s (k ▸ EarDecomposition.vertex_mem_trace j)))
 rw [a', angleSum_eq p.periodic p.length_pos.le x (fun j k => i (k ▸ EarDecomposition.vertex_mem_trace j)), angleSum_eq q.periodic q.length_pos.le x (fun j k => t (k ▸ EarDecomposition.vertex_mem_trace j)), Int.cast_add]; ring

end WindingNumber

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies.WindingNumber

open Filter Function Set _root_.Topology
open scoped _root_.Topology NNReal Real ComplexConjugate
noncomputable section

open Complex EarDecomposition Real
variable {F : VertexSequence} {n i j : ℤ}

private abbrev edgeTerm (F : VertexSequence) (i : ℤ) (z : ℂ) := edgeProduct (F i) (F (i+1)) z

private def localAngleSum (F : VertexSequence) (n i : ℤ) (z : ℂ) :=
  arg ( -edgeTerm F i z) + π + angleSum F (i+1) (i+n) z

lemma angleSum_cut (F : VertexSequence) {n : ℤ} (u : Periodic F n) (p : 0 < n) (z : ℂ) :
  angleSum F 0 n z = arg (edgeTerm F i z)+angleSum F (i+1) (i+n) z := by
 rw [← angleSum_shift u p i, angleSum_split (b := i+1) (show i <= i + 1 by omega)
     (show i+1 ≤ i+n by omega), angleSum_succ (le_refl i), show angleSum F i i z =
     0 by simp [angleSum], zero_add]

lemma continuousAt_angleSum {a b : ℤ} {z : ℂ} (h : ∀ i ∈ Finset.Ico a b, z ∉ edge F i) :
    ContinuousAt (fun z => angleSum F a b z) z :=
  tendsto_finsetSum _ fun i u => (Complex.continuousAt_arg ((mem_slitPlane_iff _ _).mpr
        (h i u))).comp (continuous_edgeProduct _ _).continuousAt

private lemma arg_neg_eq_zero {z : ℂ} (h : arg z = π) : -z ∈ slitPlane ∧ arg (-z) = 0 := by
 obtain ⟨t, k⟩ := Complex.arg_eq_pi_iff.mp h
 exact ⟨Or.inl (neg_pos.mpr t), arg_eq_zero_iff.mpr ⟨(neg_pos.mpr t).le, neg_eq_zero.mpr k⟩⟩

private lemma continuousAt_localAngleSum {F : VertexSequence} {n i : ℤ} (f : IsGenericPolygon F n)
    {x : ℂ} (h : x ∈ openEdge F i) :
    ContinuousAt (localAngleSum F n i) x := by
 refine ((continuousAt_arg_neg h).add continuousAt_const).add
   (continuousAt_angleSum fun j v => f.notMem_other_edge h ?_)
 rw [Finset.mem_Ico] at v; exact f.distinct_vertices i j (Int.lt_of_add_one_le v.1) v.2
where continuousAt_arg_neg (h:x∈openEdge F i) : ContinuousAt (fun z=>arg (-edgeTerm F i z)) x := (Complex.continuousAt_arg (arg_neg_eq_zero (arg_on_edge h (f.adjacent_ne i))).1).comp (f:=fun z=> -edgeTerm F i z) (continuous_edgeProduct _ _).continuousAt.neg
private lemma angleSum_eq_local {F : VertexSequence} {n i : ℤ} (f : IsGenericPolygon F n) {x : ℂ}
    (h : x ∈ openEdge F i) :
 angleSum F 0 n x=localAngleSum F n i x := by rw [angleSum_cut (i:=i) F f.periodic f.length_pos, localAngleSum, (arg_neg_eq_zero (arg_on_edge h (f.adjacent_ne i))).2, zero_add, ← arg_on_edge h (f.adjacent_ne i)]

lemma angleSum_eq_on_edge {F : VertexSequence} {n i : ℤ} (f : IsGenericPolygon F n) {x : ℂ}
    (h : x ∈ openEdge F i) :
    angleSum F 0 n x = winding n F x*(2*π) :=
  angleSum_eq f.periodic f.length_pos.le x (fun j t => (f.vertex_notMem_openEdge j i) (t.symm ▸ h))

lemma winding_eq_on_edge {x y : ℂ} (f : IsGenericPolygon F n) (h : x ∈ openEdge F i)
    (k : y ∈ openEdge F i) :
    winding n F x = winding n F y := by
 let J := openEdge F i
 have t : ContinuousOn (localAngleSum F n i) J :=
   fun _ h => (continuousAt_localAngleSum f h).continuousWithinAt
 have v : ContinuousOn (winding n F) J := by
   intro z k;
   apply (continuousWithinAt_const (b := winding n F z)).congr_of_eventuallyEq _ rfl
   filter_upwards [self_mem_nhdsWithin, (t z k).eventually (Metric.ball_mem_nhds
         (localAngleSum F n i z) Real.pi_pos)] with y t d
   have d := Metric.mem_ball.mp d
   rw [Real.dist_eq, ← angleSum_eq_local f t, ← angleSum_eq_local f k, angleSum_eq_on_edge f t,
       angleSum_eq_on_edge f k] at d
   change winding n F y = winding n F z; by_contra b; exact d.not_ge (separation_turns _ _ b).le
 exact (((convex_openSegment (F i) _).isPreconnected).image _ v).subsingleton (mem_image_of_mem _ h)
   (mem_image_of_mem _ k)

lemma winding_jump (f : IsGenericPolygon F n) {x : ℂ} (h : x ∈ openEdge F i) :
  ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→ winding n F y = winding n F x) ∧
      (cross (F (i+1)-F i) (y-F i) < 0→ winding n F y = winding n F x-1) := by
 filter_upwards [(continuousAt_localAngleSum f h).eventually (Metric.ball_mem_nhds
       (localAngleSum F n i x) Real.pi_pos),
     ((finite_vertices f.periodic f.length_pos).isClosed.isOpen_compl.eventually_mem
       (show x ∉ range F from fun ⟨j, w⟩ => f.vertex_notMem_openEdge _ _ (w.symm ▸ h)))] with y v t
 have v := Metric.mem_ball.mp v; rw [Real.dist_eq, ← angleSum_eq_local f h, angleSum_eq_on_edge f h] at v
 have i' := angleSum_eq f.periodic f.length_pos.le y fun i e => t ⟨i, e⟩
 constructor
 · intro k; rw [←im_edgeProduct] at k
   have i₁ : angleSum F 0 n y = localAngleSum F n i y := by
     rw [angleSum_cut (i := i) F f.periodic f.length_pos, localAngleSum, arg_neg_eq_arg_sub_pi_of_im_pos k]; ring
   rw [← i₁, i'] at v
   by_contra h; exact v.not_ge (separation_turns _ _ h).le
 intro k; rw [←im_edgeProduct] at k
 have J : localAngleSum F n i y = angleSum F 0 n y + (2*π):= by rw [angleSum_cut (i:=i) F f.periodic f.length_pos,localAngleSum,arg_neg_eq_arg_add_pi_of_im_neg k];ring
 rw[J, i'] at v; by_contra d
 have t := separation_turns (winding n F y+1) (winding n F x) (fun h => d (eq_sub_of_add_eq h))
 push_cast at t; ring_nf at v t; linarith

lemma winding_eq_adjacent (f : IsGenericPolygon F n) {x y : ℂ} (u : x ∈ openEdge F i)
    (v : y ∈ openEdge F (i+1)) :
    winding n F x = winding n F y := by
 let a := F i; let b := F (i+1); let c := F (i+1+1); let P := b-a; let Q := c-b
 let A (z : ℝ) := b-z • P; let B (z : ℝ) := b+z • Q
 let K := angleSum F (i+1+1) (i+n)
 let θ := (Q*conj P).arg
 have z₀ : cross P Q ≠ 0 := by
   have e := f.noncollinear i (i+1) (i+1+1) (by omega) (by omega) (by linarith [f.three_le])
   rw [show cross P Q = cross (F (i+1)-F i) (F (i+1+1)-F i) by simp [P, Q, a, b, c, cross]; ring]; exact e
 have m : Q*conj P ∈ slitPlane := Or.inr (by rw [show (Q*conj P).im = cross P Q by simp [cross, mul_im];ring]; exact z₀)
 have h : ContinuousAt K b := continuousAt_angleSum fun j p => by
   rw [Finset.mem_Ico] at p
   rw [edge,← insert_endpoints_openSegment]; rintro (l|l|l)
   exacts [f.distinct_vertices _ _ (by omega) (by omega) l, f.distinct_vertices _ _ (by omega) (by omega) l, f.vertex_notMem_openEdge _ _ l]
 have I (z) : angleSum F 0 n z = arg (edgeTerm F i z)+arg (edgeTerm F (i+1) z)+K z := by
   rw [angleSum_cut (i := i) F f.periodic f.length_pos, angleSum_split (show i + 1 <= i + 1 +
         1 by omega) (show i + 1 + 1 ≤ i+n from by linarith [f.three_le]),
       angleSum_succ (le_refl (i+1)), show angleSum F (i+1) (i+1) z = 0 by simp[angleSum]]
   dsimp [edgeTerm, K]; ring
 have AI : ∀ᶠ z in 𝓝[>] (0 : ℝ), A z ∈ openEdge F i := by
   filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z p
   exact ⟨z, 1-z, p.1, sub_pos.mpr p.2, by ring, by simp only [A, b, P, a]; module⟩
 have BI : ∀ᶠ z in 𝓝[>] (0 : ℝ), B z ∈ openEdge F (i+1) := by
   filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z p
   exact ⟨1-z, z, sub_pos.mpr p.2, p.1, sub_add_cancel .., by simp only [B, b, Q, c]; module⟩
 have AT : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 b) := by
   let h : Continuous A := continuous_const.sub (continuous_id.smul continuous_const)
   simpa[A, ContinuousWithinAt] using h.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
 have BT : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 b) := by
   let h : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
   simpa[B, ContinuousWithinAt] using h.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
 have j (s : ℝ) (t : 0 < s) : arg (edgeTerm F (i+1) (A s)) = arg ((c - A s)*conj P) := by
   change arg ((c-A s)*conj (b-A s)) = _
   rw [show b-A s = s • P from by unfold A; abel, Complex.real_smul, map_mul, conj_ofReal, mul_left_comm, arg_real_mul _ t]
 have k (s : ℝ) (t : 0 < s) : arg (edgeTerm F i (B s)) = arg (Q*conj (B s-a)) := by
   change arg ((b-B s)*conj (a-B s)) = _
   rw [show b-B s=-(s • Q) from by unfold B; abel, show a-B s = -(B s-a) from by abel, map_neg, neg_mul_neg, Complex.real_smul, mul_assoc, arg_real_mul _ t]
 have HA : Tendsto (fun z => arg (edgeTerm F (i+1) (A z))) (𝓝[>] 0) (𝓝 θ) := by
   refine Tendsto.congr' ?_ ((Complex.continuousAt_arg m).tendsto.comp
       (((tendsto_const_nhds (x := c)).sub AT).mul tendsto_const_nhds))
   filter_upwards [self_mem_nhdsWithin] with s h using (j s h).symm
 have HB : Tendsto (fun z => arg (edgeTerm F i (B z))) (𝓝[>] 0) (𝓝 θ) := by
   refine Tendsto.congr' ?_ ((Complex.continuousAt_arg m).tendsto.comp
       (tendsto_const_nhds.mul (conjCLE.continuous.continuousAt.tendsto.comp
           (BT.sub tendsto_const_nhds))))
   filter_upwards [self_mem_nhdsWithin] with s h using (k s h).symm
 have l := (tendsto_const_nhds (x := π)).add HA |>.add (h.tendsto.comp AT)
 have r := HB.add (tendsto_const_nhds (x := π)) |>.add (h.tendsto.comp BT)
 have L : Tendsto (fun _ : ℝ => (winding n F x : ℝ)*(2*π)) (𝓝[>] (0 : ℝ)) (𝓝 (π+θ+K b)) := by
   refine l.congr' ?_
   filter_upwards [AI] with t p
   rw [winding_eq_on_edge f u p, ←angleSum_eq_on_edge f p, I]
   rw [show arg (edgeTerm F i (A t)) = π from arg_on_edge p (f.adjacent_ne i)];rfl
 have R : Tendsto (fun _ : ℝ => (winding n F y : ℝ)*(2*π)) (𝓝[>] (0 : ℝ)) (𝓝 (θ+π+K b)) := by
   refine r.congr' ?_
   filter_upwards [BI] with t p
   rw [winding_eq_on_edge f v p, ←angleSum_eq_on_edge f p, I]
   rw [show arg (edgeTerm F (i+1) (B t)) = π from arg_on_edge p (f.adjacent_ne (i+1))];rfl
 rw [add_comm θ] at R
 exact turns_injective (tendsto_nhds_unique L tendsto_const_nhds)
   (tendsto_nhds_unique R tendsto_const_nhds)

variable {F : VertexSequence} {n : ℤ}

private lemma nonempty_openEdge (F : VertexSequence) (i : ℤ) : (openEdge F i).Nonempty :=
  ⟨_, (2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by positivity, by positivity, by ring, rfl⟩

lemma exists_left_parity (f : IsGenericPolygon F n) : ∃ p : Parity, ∀i : ℤ, ∀ x ∈ openEdge F i,
    ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→ parity n F y = p) ∧
      (cross (F (i+1)-F i) (y-F i) < 0→ parity n F y = p+1) := by
 choose A h using nonempty_openEdge F
 have m (i : ℤ) : winding n F (A i) = winding n F (A 0) := by
   induction i using Int.induction_on with
   | zero => rfl
   | succ j IH => rw [← IH]; exact winding_eq_adjacent f (h j) (h _) |>.symm
   | pred j IH =>
     let a := winding_eq_adjacent (i := -(j : ℤ)-1) (y := A (-(j : ℤ)-1+1)) f (h _) (h _)
     rw [sub_add_cancel] at a; exact a.trans IH
 refine ⟨winding n F (A 0), fun i x u => ?_⟩
 have L := winding_jump f u; rw [winding_eq_on_edge f u (h _), m i] at L
 filter_upwards [L] with y ⟨a, b⟩
 refine ⟨fun t => congrArg (fun i : ℤ => (i : Parity)) (a t), fun t => ?_⟩
 unfold parity; rw[b t, Int.cast_sub, Int.cast_one, sub_eq_add_neg, show (-1 : Parity) = 1 from by decide]

theorem isWindingParity : IsWindingParity parity := {
 locally_constant := by intro n F x h i; exact eventually_eq_parity h i
 edge_jump n F h := exists_left_parity h
 zero_of_separated := by rintro _ _ _ h ⟨l,g⟩; exact parity_eq_zero_of_separated h l g
 split := by intro n F a b P Q x e l u p q v w s i t; exact parity_split e l u p q v w s i t }

theorem exists_windingParity : HasWindingParity := ⟨_, isWindingParity⟩

end

end OAI.Topology.Schoenflies.WindingNumber

end

section

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
noncomputable section
section
variable {n i j k a b : ℤ} {F G P Q : VertexSequence}

def subpolygon (F : VertexSequence) (a b : ℤ) (i : ℤ) := F (a+(i-a)%(b-a+1))

lemma isSubpolygon_subpolygon (_e : a+1 < b) : IsSubpolygon F (subpolygon F a b) a b := by
  constructor
  · intro i
    unfold subpolygon
    rw [show i+(b-a+1)-a = i-a+(b-a+1) by omega, Int.add_emod_right]
  intro i h j; unfold subpolygon; rw [Int.emod_eq_of_lt (by omega) (by omega), show a+(i-a) = i by omega]

namespace IsSubpolygon
variable (v : IsSubpolygon F P a b)
include v
lemma openEdge_eq (l : a ≤ i) (r : i < b) : openEdge P i = openEdge F i := by
  rw [openEdge, v.2 l r.le, v.2 (by omega) (by omega : i+1 ≤ b)]

lemma closing_vertex (e : a ≤ b) : P (b+1) = F a := by
  rw [show b+1 = a+(b-a+1) by omega, v.1, v.2 (le_refl _) e]

lemma vertex_in_interval (e : a+1 < b) (i) : ∃ j ∈ Icc a b, P i = F j := by
  obtain ⟨m, ⟨l, r⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) i a
  exact ⟨_, ⟨l, by omega⟩, (v.1.zsmul m i |>.symm).trans (v.2 l (by omega))⟩

lemma vertices_ne (f : IsGenericPolygon F n) (l : a+1 < b) (r : b < a + n) (u : i < j)
    (w : j < i + (b-a+1)) :
    P i ≠ P j := by

  obtain ⟨p, ⟨I, H⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) i a
  let h := b-a+1
  let I' := i+p•h
  let J := j+p•h
  have u' : I' < J := add_lt_add_left u _; have w' : J < I'+h := by
    dsimp only [I', J, h]; omega
  change a ≤ I' at I; have Q : I' ≤ b:= by dsimp only [I',h]; omega
  rw [←v.1.zsmul p i, ←v.1.zsmul p j]
  change P I' ≠ P J
  rcases le_or_gt J b with g|g
  · rw [v.2 I Q, v.2 (I.trans u'.le) g]; exact f.distinct_vertices _ _ u' (by omega)
  have R : a≤J-h:=by dsimp only [h]; omega
  have R' : J-h < I':= by omega
  rw [← v.1.sub_eq J, v.2 I Q, v.2 R (R'.trans_le Q).le]
  exact (f.distinct_vertices _ _ R' (by omega)).symm
lemma isGenericPolygon (f : IsGenericPolygon F n) (g : DiagonalIn F a b (trace F)ᶜ) (l : a+1 < b)
    (r : b < a + n) :
    IsGenericPolygon P (b-a+1) where
 three_le:=by omega
 periodic := v.1
 distinct_vertices := fun _ _ => v.vertices_ne f l r
 noncollinear := fun i j k u w z => by
   obtain ⟨I, e, E⟩ := v.vertex_in_interval l i; obtain ⟨J, q, S⟩ := v.vertex_in_interval l j; obtain ⟨K, h, R⟩ := v.vertex_in_interval l k
   have h₁ := v.vertices_ne f l r u (w.trans z); have h₂ := v.vertices_ne f l r (u.trans w) z
   have h₃ := v.vertices_ne f l r w (show k < j + (b-a+1) from by omega)
   rw [E, S] at h₁; rw [E, R] at h₂; rw [S, R] at h₃; rw [S, R, E]; exact f.noncollinear_of_distinct h₁ h₂ h₃
 disjoint_openEdges := fun i j u w => by
   obtain ⟨p, ⟨I, J⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) i a
   obtain ⟨q, ⟨S, T⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) j a
   let K := i+p•(b-a+1); let L := j+q•(b-a+1)
   change a ≤ K at I; change K < a + (b-a+1) at J
   change a ≤ L at S; change L < a + (b-a+1) at T
   have c:P K ≠ P L:= by unfold K L; rw [v.1.zsmul,v.1.zsmul]; exact v.vertices_ne f l r u w
   have shift (z k:ℤ): openEdge P z= openEdge P (z+k • (b-a+1)):= by rw [openEdge,openEdge, show z+k•(b-a+1)+1=z+1+k•(b-a+1) by abel,v.1.zsmul, v.1.zsmul]
   have X : openEdge P b= openSegment ℝ (F a) (F b):= by unfold openEdge; rw [v.closing_vertex (by omega),v.2 (by omega) (le_refl _),openSegment_symm]
   have Z (i) (u : a ≤ i)(w : i < b) : Disjoint (openEdge F i) (openEdge P b) :=
     Set.disjoint_left.mpr (fun x k p => g (X ▸ p) (openEdge_subset_trace _ k))
   rw [shift i p, shift j q]; change Disjoint (openEdge P K) (openEdge P L)
   rcases lt_or_eq_of_le (show K≤ b from by omega) with h|h
   · rw [v.openEdge_eq I h]
     rcases lt_or_eq_of_le (show L≤ b from by omega) with s|s
     · rw [v.openEdge_eq S s]
       rw [v.2 I h.le, v.2 S s.le] at c
       exact f.disjoint_edges c
     rw [s]; exact Z K I h
   rcases lt_or_eq_of_le (show L≤ b from by omega) with s|s
   · rw [v.openEdge_eq S s, h]; exact (Z L S s).symm
   rw [h, s] at c; exact (c rfl).elim

end IsSubpolygon

end
open Set Function Filter _root_.Topology
section
variable {n i j a b : ℤ} {F G P Q : VertexSequence}

def openArc (F : VertexSequence) (a b : ℤ) : Set ℂ :=
  (⋃ i ∈ Ico a b, openEdge F i) ∪ (F '' (Set.Ioo a b))

lemma openArc.subset_trace : openArc F a b ⊆ trace F := by
 unfold openArc; refine union_subset (iUnion₂_subset fun i _ => openEdge_subset_trace i) ?_
 rintro x ⟨i, h, rfl⟩; exact vertex_mem_trace i

structure DiagonalSplit (F : VertexSequence) (n : ℤ) (P Q : VertexSequence) (a b : ℤ) : Prop where
  left_nontrivial : a+1 < b
  right_nontrivial : b+1 < a + n
  generic : IsGenericPolygon F n
  diagonal_off_trace : DiagonalIn F a b (trace F)ᶜ
  left_subpolygon : IsSubpolygon F P a b
  right_subpolygon : IsSubpolygon F Q b (a+n)

namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b)

abbrev generic_left : IsGenericPolygon P (b-a+1) :=
  e.left_subpolygon.isGenericPolygon e.generic e.diagonal_off_trace e.left_nontrivial
    (by linarith [e.right_nontrivial])

abbrev generic_right : IsGenericPolygon Q (a+n-b+1) :=
  e.right_subpolygon.isGenericPolygon e.generic
    (by unfold DiagonalIn; rw [e.generic.periodic, openSegment_symm]; exact e.diagonal_off_trace)
    e.right_nontrivial (by linarith [e.left_nontrivial])

end DiagonalSplit
namespace IsSubpolygon
variable (e : IsSubpolygon F P a b)
include e
lemma edge_eq (h : i ∈ Ico a b) : edge P i = edge F i := by
  unfold edge; rw [e.2 h.1 h.2.le, e.2 (show a ≤ i+1 by linarith[h.1]) (by linarith [h.2] : i+1 ≤ b)]

lemma trace_eq (y : a+1 < b) (f : IsGenericPolygon P (b-a+1)) :
    trace P = openArc F a b ∪ segment ℝ (F a) (F b) := by
 apply le_antisymm
 · calc
     trace P = _ := f.trace_eq_iUnion a
     _ ≤ _ := iUnion₂_subset fun i h => by
       obtain ⟨l,r⟩:=h; rcases lt_or_eq_of_le (show i≤b by omega) with r|r
       · rw [e.edge_eq ⟨l, r⟩, edge, ← insert_endpoints_openSegment]
         rintro x (z|k|g)
         · change x=F i at z; subst x; refine match l.eq_or_lt with
            | Or.inl j => Or.inr (by rw[←j];exact left_mem_segment ..)
            | Or.inr h => Or.inl (Or.inr ⟨_,⟨h,r⟩,rfl⟩)
         · change x=F _ at k; subst x; rcases lt_or_eq_of_le (Int.add_one_le_of_lt r) with v|v
           · exact Or.inl (Or.inr ⟨_, ⟨(show a < i + 1 from by omega), v⟩, rfl⟩)
           rw [v]; exact Or.inr (right_mem_segment ..)
         exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, ⟨l, r⟩, g⟩))
       · subst i; rw [edge, e.closing_vertex (by linarith[y]), e.2 (by linarith[y]) (le_refl _), segment_symm]; exact subset_union_right
 · apply union_subset
   · apply union_subset (iUnion₂_subset fun i h => subset_trans (openSegment_subset_segment ..) ?_)
       ?_
     · rintro _ ⟨i, ⟨l, r⟩, rfl⟩; rw [←e.2 l.le r.le]; exact vertex_mem_trace _
     change edge F _ ⊆ _; rw [← e.edge_eq h]; exact edge_subset_trace i
   rw [segment_symm, ← e.closing_vertex (by linarith[y]), ← e.2 (by linarith[y] : a ≤ b) (le_refl b)]; exact edge_subset_trace b

end IsSubpolygon
end
open Set Function Filter _root_.Topology

variable {n i j a b : ℤ} {F P Q : VertexSequence}
namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b)
include e
lemma trace_left : trace P = openArc F a b∪segment ℝ (F a) (F b) :=
  e.left_subpolygon.trace_eq e.left_nontrivial e.generic_left

lemma trace_right : trace Q = openArc F b (a+n)∪segment ℝ (F a) (F b) := by
  rw [e.right_subpolygon.trace_eq e.right_nontrivial e.generic_right, e.generic.periodic a,
      segment_symm]

lemma trace_subset_union : trace F ⊆ trace P∪trace Q := by
 rw [e.generic.trace_eq_iUnion a]; refine iUnion₂_subset fun i h => ?_
 rcases lt_or_ge i b with l|l
 · exact ((e.left_subpolygon.edge_eq ⟨h.1, l⟩).symm ▸ (edge_subset_trace (F := P) i)).trans
     subset_union_left
 exact ((e.right_subpolygon.edge_eq ⟨l, h.2⟩).symm ▸ (edge_subset_trace (F := Q) i)).trans
   subset_union_right

lemma disjoint_arcs : Disjoint (openArc F a b) (openArc F b (a+n)) := by
 have f := e.generic
 have N {x y : ℤ}(i : x ∈ Ico a b)(l : y ∈ Ico b (a+n)) : F x ≠ F y :=
   f.distinct_vertices _ _ (i.2.trans_le l.1) (by linarith[l.2, i.1])
 apply Set.disjoint_left.mpr
 rintro x (p|⟨i,h,rfl⟩) (q|⟨j,k,t⟩)
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp p; obtain ⟨j, k, n⟩ := mem_iUnion₂.mp q
   exact disjoint_left.mp (f.disjoint_edges (N h k)) m n
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp p
   exact f.vertex_notMem_openEdge j i (t ▸ m)
 · obtain ⟨j, h, m⟩ := mem_iUnion₂.mp q
   exact f.vertex_notMem_openEdge i j m
 · exact N (Ioo_subset_Ico_self h) (Ioo_subset_Ico_self k) t.symm

omit e in
private lemma arc_disjoint_diagonal (f : IsGenericPolygon F n) (g : DiagonalIn F a b (trace F)ᶜ)
    (_r : a < b) (i : b < a + n) :
    Disjoint (openArc F a b) (segment ℝ (F a) (F b)) := by
  refine disjoint_left.mpr fun x u h => ?_
  rw [← insert_endpoints_openSegment] at h
  rcases h with k|k|k
  · rcases u with m|⟨j,w,t⟩
    · obtain ⟨j, p, l⟩ := mem_iUnion₂.mp m; exact f.vertex_notMem_openEdge a j (k ▸ l)
    exact f.distinct_vertices a j w.1 (w.2.trans i) ((t.trans k).symm)
  · rcases u with m|⟨j,w,t⟩
    · obtain ⟨j, p, l⟩ := mem_iUnion₂.mp m; exact f.vertex_notMem_openEdge b j (k ▸ l)
    exact f.distinct_vertices j b w.2 (by linarith[w.1]) (t.trans k)
  · exact g k (openArc.subset_trace u)

lemma trace_disjoint_right : Disjoint (trace P) (openArc F b (a+n)) := by
 rw [e.trace_left]; apply disjoint_union_left.mpr; refine ⟨e.disjoint_arcs, ?_⟩
 have v := arc_disjoint_diagonal e.generic (show DiagonalIn F b (a+n) _ from by unfold DiagonalIn; rw[e.generic.periodic a, openSegment_symm]; exact e.diagonal_off_trace) (by linarith[e.right_nontrivial]) (by linarith[e.left_nontrivial]); rw [e.generic.periodic a, segment_symm] at v; exact v.symm

lemma trace_disjoint_left : Disjoint (trace Q) (openArc F a b) := by
 rw [e.trace_right]; exact disjoint_union_left.mpr ⟨e.disjoint_arcs.symm, (arc_disjoint_diagonal e.generic e.diagonal_off_trace (by linarith[e.left_nontrivial]) (by linarith[e.right_nontrivial])).symm⟩

end DiagonalSplit

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology Metric Module
noncomputable section
section
variable {n i j l m k a b : ℤ} {F G P Q : VertexSequence}

lemma IsGenericPolygon.dense_compl (e : IsGenericPolygon F n) : Dense (trace F)ᶜ := by
 apply dense_compl_of_dimH_lt_finrank
 rw [trace, dimH_iUnion]; simp only [edge, Real.dimH_segment (e.adjacent_ne _)]
 simp [Complex.finrank_real_complex]

lemma dense_compl_traces (p : IsGenericPolygon F n) (q : IsGenericPolygon G m)
    (r : IsGenericPolygon Q l) :
    Dense ((trace F)ᶜ ∩ (trace G)ᶜ ∩ (trace Q)ᶜ) :=
  (p.dense_compl.inter_of_isOpen_right q.dense_compl
      q.isCompact_trace.isClosed.isOpen_compl).inter_of_isOpen_right r.dense_compl
    r.isCompact_trace.isClosed.isOpen_compl

variable {x y z : ℂ}

lemma cross_eq_zero (e : z ∈ segment ℝ x y) : cross (y-x) (z-x) = 0 := by
 obtain ⟨a, b, h, k, v, j⟩ := e
 rw [←j];simp[cross]; grind

lemma frequently_on_left {U : Set ℂ} (P : Dense U) (v : x ≠ y) (i : z ∈ segment ℝ x y) :
 ∃ᶠ w in 𝓝 z, 0 < cross (y-x) (w-x) ∧ w ∈ U := by
 let V := {w | 0 < cross (y-x) (w-x) }
 have c : IsOpen V := isOpen_lt continuous_const (by unfold cross; fun_prop)
 change ∃ᶠ w in 𝓝 z, w ∈ V ∩ U
 apply mem_closure_iff_frequently.mp
 apply closure_minimal (P.open_subset_closure_inter c) isClosed_closure
 let A := y-x
 let D (t : ℝ) := z+t • (Complex.I*A)
 have k : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have m : Continuous D := continuous_const.add (continuous_id.smul continuous_const)
    simpa [ContinuousWithinAt, D] using m.continuousWithinAt (x := (0 : ℝ)) (s := Ioi (0 : ℝ))
 refine mem_closure_of_tendsto k (Eventually.mono self_mem_nhdsWithin fun t (h : 0 < t) => ?_)
 have r : A ≠ 0 := sub_ne_zero.mpr v.symm; have N := Complex.normSq_pos.mpr r
 change 0 < cross A _
 rw [show cross A (D t-x) = cross A (z-x)+ t* Complex.normSq A from ?_, (cross_eq_zero i : cross A _ = 0)]; linarith[mul_pos h N]
 simp [cross, D, Complex.normSq_apply]; ring

variable {φ ψ ψ' : ℂ→ Parity}

abbrev HasLeftParity (F : VertexSequence) (s : ℂ→Parity) (p : Parity) :=
  ∀ i : ℤ, ∀ x ∈ openEdge F i, ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→s y = p) ∧
    (cross (F (i+1)-F i) (y-F i) < 0→s y = p+1)

variable {shade : ℤ→VertexSequence→ℂ→Parity} (f : IsWindingParity shade)
include f
lemma parity_eq_of_preconnected {n F} (s : IsGenericPolygon F n) {A : Set ℂ} (i : IsPreconnected A)
    (e : A ⊆ (trace F)ᶜ) (p : x ∈ A) (q : y ∈ A) :
    shade n F x = shade n F y :=
  i.induction₂ (fun x y => shade n F x = shade n F y) (fun _x u => nhdsWithin_le_nhds
      (f.locally_constant s (e u) |>.symm)) (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => Eq.symm) p q

namespace DiagonalSplit

variable (e : DiagonalSplit F n P Q a b) {p q r : Parity}
include e
omit f in
lemma notMem_right_trace (l : x ∈ openEdge F i) (u : i ≥ a) (w : i < b) : x ∉ trace Q :=
  disjoint_right.mp e.trace_disjoint_left (Or.inl (mem_iUnion₂.mpr ⟨i, ⟨u, w⟩, l⟩))

omit f in
lemma notMem_left_trace (l : x ∈ openEdge F i) (u : i ≥ b) (w : i < a + n) : x ∉ trace P :=
  disjoint_right.mp e.trace_disjoint_right (Or.inl (mem_iUnion₂.mpr ⟨i, ⟨u, w⟩, l⟩))

theorem parity_left_edge (old : HasLeftParity F (shade n F) r)
    (left : HasLeftParity P (shade (b-a+1) P) p) (u : i ∈ Ico a b) (z : x ∈ openEdge F i) :
    r = p + shade (a+n-b+1) Q x := by
  obtain ⟨y, ⟨H, ⟨s, t⟩, w⟩, J, K, N⟩ :=
    (((frequently_on_left (dense_compl_traces e.generic e.generic_left e.generic_right)
            (e.generic.adjacent_ne i) ((openSegment_subset_segment ..) z)).and_eventually
          ((old i x z).and ((left i x (e.left_subpolygon.openEdge_eq u.1 u.2 ▸ z)).and
            (f.locally_constant e.generic_right (e.notMem_right_trace z u.1 u.2))))).exists)
  replace K := K.1 (by rwa[e.left_subpolygon.2 u.1 u.2.le, e.left_subpolygon.2 (show a ≤ i+1 from by linarith[u.1]) (show i+1 ≤ b from by linarith[u.2])])
  dsimp only at N
  rw [← N, ← K, ← J.1 H]; exact f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right e.left_subpolygon e.right_subpolygon s t w

theorem parity_right_edge (old : HasLeftParity F (shade n F) r)
    (right : HasLeftParity Q (shade (a+n-b+1) Q) q) (u : i ∈ Ico b (a+n)) (z : x ∈ openEdge F i) :
    r = shade (b-a+1) P x + q := by
  obtain ⟨y, ⟨H, ⟨s, t⟩, w⟩, J, K, N⟩ :=
    (((frequently_on_left (dense_compl_traces e.generic e.generic_left e.generic_right)
            (e.generic.adjacent_ne i) ((openSegment_subset_segment ..) z)).and_eventually
          ((old i x z).and ((right i x (e.right_subpolygon.openEdge_eq u.1 u.2 ▸ z)).and
            (f.locally_constant e.generic_left (e.notMem_left_trace z u.1 u.2))))).exists)
  replace K := K.1 (by rwa[e.right_subpolygon.2 u.1 u.2.le, e.right_subpolygon.2 (show b ≤ i+1 from by linarith[u.1]) (show i+1 ≤ a+n from by linarith[u.2])])
  dsimp only at N
  rw [← N, ← K, ← J.1 H]; exact f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right e.left_subpolygon e.right_subpolygon s t w

lemma leftParity_eq (o : IsInteriorDiagonal (shade n F) F a b)
    (left : HasLeftParity P (shade (b-a+1) P) p) (right : HasLeftParity Q (shade (a+n-b+1) Q) q) :
    p = q := by
  let j : ℂ := AffineMap.lineMap (F b) (F a) (1/2 : ℝ)
  have d : j ∈ openSegment ℝ (F b) (F a) :=
    lineMap_mem_openSegment _ _ _ (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num)
  have D : j∈ openSegment ℝ (F a) (F b):= by rw [openSegment_symm]; exact d
  have r : P b = F b := e.left_subpolygon.2 (by linarith[e.left_nontrivial]) (le_refl _)
  have E : P (b+1) = F a := e.left_subpolygon.closing_vertex (by linarith[e.left_nontrivial]); have l : Q (a+n) = F a := (e.right_subpolygon.2 (by linarith[e.right_nontrivial]) (le_refl _)).trans (e.generic.periodic a); have t : Q (a+n+1) = F b := e.right_subpolygon.closing_vertex (by linarith[e.right_nontrivial])
  obtain ⟨y, ⟨h, ⟨s, v⟩, w⟩, u, X, Y⟩ := (((frequently_on_left (dense_compl_traces e.generic e.generic_left e.generic_right) (e.generic.distinct_vertices a b (by linarith[e.left_nontrivial]) (by linarith[e.right_nontrivial]) |>.symm) (openSegment_subset_segment _ _ _ d)).and_eventually ((f.locally_constant e.generic (e.diagonal_off_trace D)).and ((left b j (by rw [openEdge, r, E]; exact d)).and (right (a+n) j (by rw[openEdge, l, t]; exact D))))).exists)
  replace X := X.1 (by rwa [r, E]); replace Y := Y.2 (show cross (Q _-Q _) _ < 0 from ?_)
  · obtain ⟨_, V⟩ := o D
    have U' :=
      f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right
        e.left_subpolygon e.right_subpolygon s v w
    rw [u, V, X, Y] at U'; revert U'; revert p q;intro p q
    grind
  rw [t, l]; specialize h; rw [IsGenericPolygon.cross_swap_base]; linarith

lemma parity_left_arc (o : HasLeftParity F (shade n F) r)
    (left : HasLeftParity P (shade (b-a+1) P) p) (u : x ∈ openArc F a b) :
    r = p+shade (a+n-b+1) Q x := by
 rcases u with h | ⟨j,h,rfl⟩
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp h
   exact (e.parity_left_edge f o left h m)
 let l :=
   f.locally_constant e.generic_right (Set.disjoint_right.mp e.trace_disjoint_left
       (show F j ∈ openArc F a b from .inr ⟨j, h, rfl⟩))
 obtain ⟨v, w, g⟩ :=
   ((mem_closure_iff_frequently.mp (segment_subset_closure_openSegment
           (left_mem_segment ℝ (F j) (F (j+1))))).and_eventually l).exists
 change v ∈ openEdge F j at w; change shade _ _ _ = shade _ _ _ at g
 rw [← g]; exact (e.parity_left_edge f o left ⟨h.1.le, h.2⟩ w)

lemma parity_right_arc (o : HasLeftParity F (shade n F) r)
    (left : HasLeftParity Q (shade (a+n-b+1) Q) p) (u : x ∈ openArc F b (a+n)) :
    r = shade (b-a+1) P x+p := by
 rcases u with h | ⟨j,h,rfl⟩
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp h
   exact (e.parity_right_edge f o left h m)
 let l :=
   f.locally_constant e.generic_left (Set.disjoint_right.mp e.trace_disjoint_right
       (show F j ∈ openArc F b (a+n) from .inr ⟨j, h, rfl⟩))
 obtain ⟨v, w, g⟩ :=
   ((mem_closure_iff_frequently.mp (segment_subset_closure_openSegment
           (left_mem_segment ℝ (F j) (F (j+1))))).and_eventually l).exists
 change v ∈ openEdge F j at w; change shade _ _ _ = shade _ _ _ at g
 rw [← g]; exact (e.parity_right_edge f o left ⟨h.1.le, h.2⟩ w)

end DiagonalSplit

lemma parity_zero_of_supporting_line (f' : IsGenericPolygon F n) (l : ℂ→L[ℝ]ℝ)
    (h : ∀ i, l (F i) ≤ l x) (g : l z < l x) (p : x ∉ trace F) :
    shade n F x = 0 := by
 let D := fun t : ℝ => x+t • (x-z)
 have d : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have m : Continuous D := continuous_const.add (continuous_id.smul continuous_const)
    simpa [ContinuousWithinAt, D] using m.continuousWithinAt (x := (0 : ℝ)) (s := Ioi (0 : ℝ))
 obtain ⟨t, w, e⟩ :=
   (d.eventually (f.locally_constant f' p) |>.and (self_mem_nhdsWithin (a := (0 : ℝ))
         (s := Ioi (0 : ℝ)))).exists
 refine (Eq.symm (show shade n F (D t) = shade n F x from w)).trans
   (f.zero_of_separated f' ⟨l, fun i => ?_⟩)
 apply lt_of_le_of_lt (h i); simp only [D, _root_.map_add, map_smul, map_sub, smul_eq_mul]; exact lt_add_of_pos_right _ (mul_pos e (sub_pos.mpr g))

namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b) {p q r : Parity}
include e
omit f in
lemma exists_separating_functional : ∃ l : ℂ→L[ℝ]ℝ, l (F a) = l (F b) ∧ l (F a) < l (F (a+1)) := by
 let A := F b-F a; let L : ℂ→L[ℝ]ℝ := A.re • Complex.imCLM-A.im • Complex.reCLM
 have h (x y:ℂ): L x-L y= cross (F b-F a) (x-y):=by rw [← map_sub]; rfl
 have k : L (F a) = L (F b) := Eq.symm (sub_eq_zero.mp (by rw[h]; unfold cross; ring))
 rcases lt_trichotomy (L (F a)) (L (F (a+1))) with j|j|j
 · exact ⟨_, k, j⟩
 · apply False.elim
   apply e.generic.noncollinear a (a+1) b (by omega) e.left_nontrivial (by linarith[e.right_nontrivial]); rw [IsGenericPolygon.cross_swap_vectors, ← h]; simp [j]
 exact ⟨-L, neg_inj.mpr k, neg_lt_neg j⟩

lemma leftParity_preserved (o : IsInteriorDiagonal (shade n F) F a b)
    (old : HasLeftParity F (shade n F) r) (left : HasLeftParity P (shade (b-a+1) P) p)
    (right : HasLeftParity Q (shade (a+n-b+1) Q) q) :
    r = p ∧ r = q := by
  have h := e.leftParity_eq f o left right; simp only [← h, and_self] at right ⊢
  obtain ⟨Z, A, B⟩ := e.exists_separating_functional; let U := Finset.Ico a (a+n)
  have t := e.left_nontrivial; have u := e.right_nontrivial
  obtain ⟨i, k, T⟩ :=
    U.exists_max_image (fun x => Z (F x)) ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have C : ∀ j : ℤ, Z (F j) ≤ Z (F i) := by
    intro j; obtain ⟨p, l⟩ := e.generic.exists_shift a j
    rw [← e.generic.periodic.zsmul p j]; exact T _ (Finset.mem_Ico.mpr l)
  have D : Z (F a) < Z (F i) := B.trans_le (C _)
  have di : a < i :=
    lt_of_le_of_ne (Finset.mem_Ico.mp k).1 (fun x => D.ne (congrArg (fun i => Z (F i)) x))
  have dj : i < a + n := (Finset.mem_Ico.mp k).2
  have v : i ≠ b := fun h => D.ne (by rwa[h] )
  rcases lt_or_gt_of_ne v with l|l
  · let Z0 : F i ∈ openArc F a b := Or.inr ⟨i, ⟨di, l⟩, rfl⟩
    have s := parity_left_arc f e old left Z0
    have s' : shade (a+n-b+1) Q (F i) = 0 := parity_zero_of_supporting_line f e.generic_right Z (fun j => by obtain ⟨v, p, h⟩ := e.right_subpolygon.vertex_in_interval u j; rw [h]; exact C v ) D (disjoint_right.mp e.trace_disjoint_left Z0)
    rwa [s', add_zero] at s
  let Z0 : F i ∈ openArc F b (a+n) := Or.inr ⟨i, ⟨l, dj⟩, rfl⟩
  have s := parity_right_arc f e old right Z0
  rw [parity_zero_of_supporting_line f e.generic_left Z _ D (disjoint_right.mp e.trace_disjoint_right Z0), zero_add] at s; exact s
  intro j; obtain ⟨v, p, h⟩ := e.left_subpolygon.vertex_in_interval t j; rw [h]; exact C v

theorem parity_right_zero (o : IsInteriorDiagonal (shade n F) F a b) (u : x ∈ openArc F a b) :
    shade (a+n-b+1) Q x = 0 := by
 obtain ⟨r, v⟩ := f.edge_jump _ _ e.generic; obtain ⟨p, w⟩ := f.edge_jump _ _ e.generic_left; obtain ⟨q, y⟩ := f.edge_jump _ _ e.generic_right
 have h := parity_left_arc f e v w u; have H := (e.leftParity_preserved f o v w y).1; exact add_eq_left.mp (h.symm.trans H)

theorem parity_left_zero (o : IsInteriorDiagonal (shade n F) F a b) (u : x ∈ openArc F b (a+n)) :
    shade (b-a+1) P x = 0 := by
 obtain ⟨r, v⟩ := f.edge_jump _ _ e.generic; obtain ⟨p, w⟩ := f.edge_jump _ _ e.generic_left; obtain ⟨q, y⟩ := f.edge_jump _ _ e.generic_right
 have h := parity_right_arc f e v y u; have H := (e.leftParity_preserved f o v w y).2; exact add_eq_right.mp (h.symm.trans H)

theorem off_other_traces (o : IsInteriorDiagonal (shade n F) F a b) (g : x ∉ trace P)
    (u : shade (b-a+1) P x = 1) :
    x ∉ trace Q ∧ x ∉ trace F := by
  have i : x ∉ trace Q := by
    rw [e.trace_right]; rintro (v|m)
    · exact zero_ne_one ((e.parity_left_zero f o v).symm.trans u)
    exact g (e.trace_left.symm ▸ (show x ∈ openArc F a b ∪ _ from Or.inr m))
  exact ⟨i, fun h => g ((e.trace_subset_union h).resolve_right i)⟩

end DiagonalSplit
end
open Set Function Filter _root_.Topology Metric
noncomputable section

variable {n i j l m k a b : ℤ} {F P Q : VertexSequence}
variable {shade : ℤ→VertexSequence→ℂ→Parity} (f : IsWindingParity shade)
namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b)
include e f
lemma lift_diagonal (o : IsInteriorDiagonal (shade n F) F a b) {i j : ℤ} (u : a ≤ i) (l : i+1 < j)
    (w : j ≤ b) (t : i ≠ a ∨ j ≠ b)
    (h : IsInteriorDiagonal (shade (b-a+1) P) P i j) : IsInteriorDiagonal (shade n F) F i j := by
 change openSegment ℝ (F i) (F j) ⊆ _
 let T := openSegment ℝ (F i) (F j)
 have S (x : ℂ)(r : x ∈ T) : x ∉ trace P ∧ shade (b-a+1) P x = 1 := by
    refine h ?_; rw [e.left_subpolygon.2 u (show i ≤ b by omega), e.left_subpolygon.2 (show a ≤ j by omega) w]; exact r
 have R (x : ℂ)(r:x∈T): x∉ trace Q ∧ x∉trace F:= by exact e.off_other_traces f o (S x r).1 (S x r).2
 have M : IsPreconnected T:= by exact (convex_openSegment _ _ (𝕜:=ℝ)).isPreconnected
 intro x k
 refine And.intro (R _ k).2 ?_
 rw [f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right
     e.left_subpolygon e.right_subpolygon (R _ k).2 (S _ k).1 (R _ k).1, (S _ k).2]
 suffices E:shade (a+n-b+1) Q x=0 by rw [E,add_zero]
 have U {v} (h : F v ∈ closure T)(u : a < v)(w : v < b) : shade (a+n-b+1) Q x = 0 := by
    have m : F v ∈ openArc F a b := Or.inr ⟨v, ⟨u, w⟩, rfl⟩
    obtain ⟨y, Y, Z⟩ :=
      ((mem_closure_iff_frequently.mp h).and_eventually (f.locally_constant e.generic_right
            (disjoint_right.mp e.trace_disjoint_left m))).exists
    exact (parity_eq_of_preconnected f e.generic_right M (fun x i => (R x i).1) k Y).trans
      (Z.trans (e.parity_right_zero f o m))
 rcases t with t|t
 · exact U (segment_subset_closure_openSegment (left_mem_segment ..)) (by omega) (by omega)
 exact U (segment_subset_closure_openSegment (right_mem_segment ..)) (by omega) (by omega)

end DiagonalSplit

end

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter
open scoped _root_.Topology
noncomputable section

variable {n i j l m k a b : ℤ} {F P Q : VertexSequence} {shade : ℤ→VertexSequence→ℂ→Parity}

private lemma normalize_diagonal {φ : ℂ→ Parity} (f : IsGenericPolygon F n)
    (p : IsInteriorDiagonal φ F i j) (r : i+1 < j) (t : j+1 < i + n) (a : ℤ) :
    ∃ k l : ℤ, a ≤ k ∧ l < a + n ∧ k+1 < l ∧ l+1 < k + n ∧ IsInteriorDiagonal φ F k l := by
  obtain ⟨z, ⟨A, I⟩, -⟩ := existsUnique_add_zsmul_mem_Ico f.length_pos i a
  let k := i + z • n; let l := j+z•n
  change a ≤ k at A; change k < a + n at I
  have u:k+1<l:= by unfold k l; omega
  have v:l+1< k + n:= by unfold k l; omega
  have g:IsInteriorDiagonal φ F k l:=by unfold k l IsInteriorDiagonal DiagonalIn; rw [f.periodic.zsmul,f.periodic.zsmul]; exact p
  rcases lt_or_ge l (a+n) with s|s
  · exact ⟨k, l, A, s, u, v, g⟩
  refine ⟨l-n, k, by omega, I, by omega, by omega, ?_⟩
  unfold IsInteriorDiagonal DiagonalIn; rw [f.periodic.sub_eq l, openSegment_symm]; exact g

namespace DiagonalSplit
variable (f : IsWindingParity shade) (e : DiagonalSplit F n P Q a b)
include e f

lemma exists_shorter_diagonal (h : IsInteriorDiagonal (shade n F) F a b) (o : HasInteriorDiagonals)
    (l : 4 ≤ b-a+1) :
    ∃ i j : ℤ, i+1 < j ∧ j+1 < i + n ∧ j-i < b-a ∧ IsInteriorDiagonal (shade n F) F i j := by
  obtain ⟨i, j, c, d, q⟩ := o shade f e.generic_left l
  obtain ⟨i, j, A, B, C, D, x⟩ := normalize_diagonal e.generic_left q c d a
  have l:j≤b:=by omega
  have U := e.right_nontrivial
  refine ⟨i, j, C, by omega, by omega, e.lift_diagonal f h A C l (by omega) x⟩

end DiagonalSplit

lemma exists_ear_diagonal (f : IsWindingParity shade) (F' : IsGenericPolygon F n) (w : 4 ≤ n)
    (e : HasInteriorDiagonals) :
    ∃ i : ℤ, IsInteriorDiagonal (shade n F) F i (i+2) := by
 classical
 let T (k : ℕ) : Prop :=
   ∃ i j : ℤ, i+1 < j ∧ j+1 < i + n ∧ j-i = k ∧ IsInteriorDiagonal (shade n F) F i j
 have H : ∃ k,T k := by obtain ⟨a,b,h,k,l⟩:=e shade f F' w; exact ⟨(b-a).toNat,a,b,h,k,by omega,l⟩
 obtain ⟨i, j, l, t, L, R⟩ := Nat.find_spec H
 by_contra! h
 have P:j-i>2:= by have k : i+2≠j:= fun p=> h i (p ▸ R); omega
 let G : DiagonalSplit F n (subpolygon F i j) (subpolygon F j (i+n)) i j := { left_nontrivial := l, right_nontrivial := t, diagonal_off_trace := fun x h => (R h).1, generic := F', left_subpolygon := isSubpolygon_subpolygon l, right_subpolygon := isSubpolygon_subpolygon t }
 obtain ⟨c, d, C, D, K, E⟩ := G.exists_shorter_diagonal f R e (by omega)
 exact Nat.find_min H (m := (d-c).toNat) (by omega) (show T (d-c).toNat from ⟨c, d, C,
       D, by omega, E⟩)

def TriangleParity : Prop :=
  ∀ shade, IsWindingParity shade→ ∀ ⦃F : VertexSequence⦄, IsGenericPolygon F 3 → ∀ (i : ℤ)(x : ℂ),
    x ∈ convexHull ℝ ({F i, F (i+1), F (i+2)} : Set ℂ) → x ∉ trace F → shade 3 F x = 1

def IsEarTriangle (F : VertexSequence) (n i : ℤ) : Prop := let T := convexHull ℝ ({F i, F (i+1), F (i+2)} : Set ℂ); Disjoint (openArc F (i+2) (i+n)) T

lemma exists_earTriangle (E : HasWindingParity) (T : HasInteriorDiagonals) (t : TriangleParity)
    (F : IsGenericPolygon P n) (u : 4 ≤ n) :
    ∃ k, IsEarTriangle P n k := by
 obtain ⟨shade, v⟩ := E
 obtain ⟨i, R⟩ := exists_ear_diagonal v F u T
 let e : DiagonalSplit P n (subpolygon P i (i+2)) (subpolygon P (i+2) (i+n)) i (i+2) := { left_nontrivial := by omega, right_nontrivial := by omega, generic := F, diagonal_off_trace := fun x h => (R h).1, left_subpolygon := isSubpolygon_subpolygon (by omega), right_subpolygon := isSubpolygon_subpolygon (by omega)}
 let Q := subpolygon P i (i+2)
 have h : i+2-i+1=3:=by omega
 refine ⟨i, Set.disjoint_left.mpr ?_⟩
 intro x a b
 have A := Set.disjoint_right.mp e.trace_disjoint_right a
 have H := e.parity_left_zero v R a
 have G : x∈ convexHull ℝ ({Q i,Q (i+1),Q (i+2)}:Set ℂ):=by change _∈ convexHull ℝ ({P i,P (i+1),P (i+2)}:Set ℂ) at b; unfold Q; rwa [e.left_subpolygon.2 (le_refl i) (by omega),e.left_subpolygon.2 (by omega) (by omega : i+1 ≤ i+2), e.left_subpolygon.2 (by omega) (le_refl (i+2))]
 rw [h] at H; exact zero_ne_one (H.symm.trans (t shade v (h ▸ e.generic_left) i x G A))

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
open scoped _root_.Topology
noncomputable section

variable {n : ℕ} {c : PeriodicPartition n} {f : PlaneCurve}

abbrev sample (c : PeriodicPartition n) (f : PlaneCurve) : VertexSequence := f ∘ c.knots

private lemma openEdge_eq_image (c : PeriodicPartition n) (h : IsPiecewiseLinear c f) (i : ℤ) :
    openEdge (sample c f) i = f '' Ioo (c.knots i) (c.knots (i+1)) := by
 ext x; constructor
 · rintro ⟨a, b, u, v, w, rfl⟩
   have V := c.knot_lt_succ i; refine ⟨a * c.knots i + b*c.knots (i+1), ?_, ?_⟩
   · rw [show a = 1-b by linarith]; constructor <;> nlinarith
   rw [← show 1 - b = a from by linarith, h.affine_on_interval i b ⟨v.le, (by linarith)⟩]
   rfl
 · rintro ⟨t, ⟨u, v⟩, rfl⟩; let r := c.fraction i t
   have R := c.point_fraction t i
   have q : r ∈ Ioo 0 1 :=
     ⟨div_pos (sub_pos.mpr u) (sub_pos.mpr (c.knot_lt_succ i)),
         (div_lt_one (sub_pos.mpr (c.knot_lt_succ i))).mpr (by linarith)⟩
   exact ⟨(1-r), r, sub_pos.mpr q.2, q.1, sub_add_cancel ..,
       (h.affine_on_interval i r (Ioo_subset_Icc_self q)).symm.trans (congrArg f R)⟩

lemma IsSimplePolygon.isGenericPolygon_sample {c : PeriodicPartition n}
    (u : Schoenflies.IsSimplePolygon c f) (w : 3 ≤ n) :
    IsGenericPolygon (sample c f) n where
 three_le:=by exact_mod_cast w
 periodic:=fun x=>by unfold sample Function.comp; rw [c.add_period,u.1.period]
 distinct_vertices i j u' v := u.1.injective_mod_period _ _ (c.strictMono u') ((c.add_period ..) ▸ c.strictMono v)
 noncollinear := u.2.2
 disjoint_openEdges i j k p := by
   rw [openEdge_eq_image c u.2.1, openEdge_eq_image c u.2.1]
   apply disjoint_left.mpr; rintro _ ⟨s, ⟨a, b⟩, rfl⟩ ⟨t, ⟨e, g⟩, h⟩
   have V := u.1.injective_mod_period s t (b.trans (lt_of_le_of_lt (c.strictMono.monotone (show i+1 ≤ j by omega)) e)) (g.trans (lt_of_le_of_lt (c.strictMono.monotone (show j+1 ≤ i + n by omega)) (by rw[c.add_period]; linarith)))
   exact V h.symm

lemma ear_of_diagonal (E : HasWindingParity) (T : HasInteriorDiagonals) (K : TriangleParity) :
    HasEarTheorem := by
 intro n c f w m
 obtain ⟨i, u⟩ :=
   exists_earTriangle E T K (IsSimplePolygon.isGenericPolygon_sample w (Nat.le_of_succ_le m))
     (by exact_mod_cast m)

 refine ⟨i+1, fun y v => ?_⟩
 have p := v.1; have q := v.2
 change c.knots _ < y at p; change y < c.knots _ at q
 rw [show i+1+1 = i+2 by omega] at p
 rw [show i+1-1+n = i+n by omega] at q
 refine fun e => (show _ from (Set.disjoint_left.mp u) (show f y ∈ openArc (sample c f) (i+2)
       (i+n) from ?_) ?_)
 ·
   obtain ⟨k, h, s⟩ := c.exists_interval y
   have A : i+2≤ k:= by have := c.strictMono.lt_iff_lt.mp (p.trans s); omega
   have B : k < i+n:= by exact c.strictMono.lt_iff_lt.mp (lt_of_le_of_lt h q)
   rcases h.eq_or_lt with h|h
   · subst y; exact Or.inr ⟨k, ⟨c.strictMono.lt_iff_lt.mp p, B⟩, rfl⟩
   exact Or.inl (mem_iUnion₂.mpr ⟨k, ⟨A, B⟩, openEdge_eq_image c w.2.1 k ▸ mem_image_of_mem f
         ⟨h, s⟩⟩)
 unfold earTriangle at e
 rw [show i+1-1 = i by omega, show i+1+1 = i+2 by omega] at e; exact e

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology
open scoped _root_.Topology
noncomputable section

lemma exists_ear : HasEarTheorem := by
 apply EarDecomposition.ear_of_diagonal WindingNumber.exists_windingParity
   EarDecomposition.hasInteriorDiagonals
 intros a b c d i x y z; exact EarDecomposition.triangle_parity d b y z

end

end OAI.Topology.Schoenflies

end

section

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

abbrev Parameters := ℝ × ℝ

abbrev Family := Parameters → ℂ

def velocity (F : Family) (s : Parameters) := fderiv ℝ F s (0, 1)

def HasPositiveVelocity (F : Family) (q : Parameters) (ℓ : ℂ →L[ℝ]ℝ) : Prop :=
 ContDiffAt ℝ 1 F q ∧ 0 < ℓ (velocity F q)

lemma hasDerivAt_slice {F : Family} {p : Parameters} (h : ContDiffAt ℝ 1 F p) :
 HasDerivAt (fun x : ℝ => F (p.1, x)) (velocity F p) p.2 := by
 exact (h.differentiableAt (n := 1) (by simp) |>.hasFDerivAt).comp_hasDerivAt p.2
   (show HasDerivAt (fun x : ℝ => (p.1, x)) (0, 1) p.2 from
         HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))

private lemma continuousAt_velocity {F : Family} (r : Parameters) (h : ContDiffAt ℝ 1 F r) :
    ContinuousAt (velocity F) r :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

private lemma eventually_positive_derivative {Φ : Family} {p : Parameters} {ℓ : ℂ →L[ℝ]ℝ} (d : ℝ)
    (h : ContDiffAt ℝ 1 Φ p) (k : d < ℓ (velocity Φ p)) :
    ∀ᶠ z in 𝓝 p, HasDerivAt (ℓ ∘ Φ ∘ fun x => (z.1, x)) (ℓ (velocity Φ z)) z.2 ∧ d ≤
      ℓ (velocity Φ z) := by
 filter_upwards [ (ℓ.continuous.continuousAt.comp (continuousAt_velocity p h)).eventually
     (lt_mem_nhds k), h.eventually (by norm_num)] with z l H
 exact ⟨ℓ.hasFDerivAt.comp_hasDerivAt z.2 (hasDerivAt_slice H), le_of_lt l⟩

variable {F : Family} {r s : ℝ} {ℓ : ℂ →L[ℝ]ℝ}

lemma positive_secants_of_one_sided {T : ℝ→PlaneCurve} (l m : Family) (t : Parameters)
    (h : HasPositiveVelocity l t ℓ) (j : HasPositiveVelocity m t ℓ)
    (a : ∀ᶠ z in 𝓝 t, z.1 ∈ unitIntervalSet → (z.2 ≤ t.2 → T z.1 z.2 = l z) ∧
        (t.2 ≤ z.2 → T z.1 z.2 = m z)) :
    HasPositiveSecants T t.1 t.2 := by
 rcases t with ⟨r, s⟩
 obtain ⟨d, D, L, R⟩ : ∃ d > (0 : ℝ), d < ℓ (velocity l (r, s)) ∧ d < ℓ (velocity m (r, s)) := by
   obtain ⟨d, D, T⟩ := exists_between (lt_min h.2 j.2); exact ⟨d, D, (lt_min_iff.mp T).1, (lt_min_iff.mp T).2⟩
 obtain ⟨U, u, V, v, G⟩ :=
   mem_nhds_prod_iff.mp (a.and ((eventually_positive_derivative d h.1 L).and
         (eventually_positive_derivative d j.1 R)))
 obtain ⟨ε, e, W⟩ := Metric.mem_nhds_iff.mp v
 let S := ball s ε
 refine ⟨U∩unitIntervalSet, S, inter_mem (nhdsWithin_le_nhds u) self_mem_nhdsWithin,
     Metric.ball_mem_nhds s e, ℓ, d, D, ?_⟩
 intro k i x p y q w
 let f := fun x : ℝ => ℓ (l (k, x)); let g := fun x : ℝ => ℓ (m (k, x))
 have j (x : ℝ) (Hx : x ∈ S) : HasDerivAt f (ℓ (velocity l (k, x))) x ∧ d ≤ ℓ (velocity l (k, x)) :=
   ((G (a := (k, x)) (And.intro i.1 (W Hx)) : _ ∧ _)).2.1
 have b : ∀ x ∈ S, HasDerivAt g (ℓ (velocity m (k, x))) x ∧ d ≤ ℓ (velocity m (k, x)) :=
   fun x H => ((G (a := (k, x)) (And.intro i.1 (W H)) : _ ∧ _)).2.2
 have F : ∀ x ∈ S, ∀ y ∈ S, x ≤ y→d*(y-x) ≤ f y-f x :=
   (convex_ball s ε).mul_sub_le_image_sub_of_le_deriv
     (fun y t => (j y t).1.continuousAt.continuousWithinAt)
     (fun y t => (j y (interior_subset t)).1.differentiableAt.differentiableWithinAt)
     (fun y t => (j y (interior_subset t)).1.deriv.symm ▸ (j y (interior_subset t)).2)
 have M : ∀ x ∈ S, ∀ y ∈ S, x ≤ y→d*(y-x) ≤ g y-g x :=
   (convex_ball s ε).mul_sub_le_image_sub_of_le_deriv
     (fun y t => (b y t).1.continuousAt.continuousWithinAt)
     (fun y t => (b y (interior_subset t)).1.differentiableAt.differentiableWithinAt)
     (fun y t => (b y (interior_subset t)).1.deriv.symm ▸ (b y (interior_subset t)).2)
 have u (x : ℝ)(p : x ∈ S) (m : x ≤ s) : f x=ℓ (T k x) :=
   congrArg ℓ ((((G (a := (k, x)) (And.intro i.1 (W p)) : _ ∧ _)).1 i.2).1 m).symm
 have o (x : ℝ)(p : x ∈ S)(m : s ≤ x) : g x=ℓ (T k x) :=
   congrArg ℓ ((((G (a := (k, x)) (And.intro i.1 (W p)) : _ ∧ _)).1 i.2).2 m).symm
 by_cases d₁ : y ≤ s
 · rw [← u x p (w.trans d₁), ← u y q d₁]; exact F x p y q w
 have d₁ := le_of_not_ge d₁
 by_cases d₂ : s ≤ x
 · rw[←o _ p d₂, ←o _ q (d₂.trans w)]; exact M x p y q w
 have d₂ := le_of_not_ge d₂
 have K : s ∈ S := Metric.mem_ball_self e
 have L := F x p s K d₂; have R := M s K y q d₁
 rw [u _ p d₂, u _ K le_rfl] at L; rw [o _ q d₁, o _ K le_rfl] at R
 linarith

end

end OAI.Topology.Schoenflies.Triangles

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

variable {c : PeriodicPartition 3} {f : PlaneCurve}
namespace Centroid

variable (c f) in
def vertex : ℤ→ℂ := fun j => f (c.knots j)

variable (c f) in
def centroid : ℂ := (1/3 : ℝ) • (vertex c f 0 + vertex c f 1 + vertex c f 2)

variable (P : IsSimplePolygon c f)
include P
lemma vertex_periodic (i : ℤ) : vertex c f (i+3) = vertex c f i := by
 have e := c.period P.1.period i 1
 norm_num at e; exact e

lemma centroid_eq (i : ℤ) :
    centroid c f = (1/3 : ℝ) • (vertex c f i + vertex c f (i+1) + vertex c f (i+2)) := by
 have rule (k : ℤ) :
     vertex c f (k+1)+vertex c f (k+1+1)+vertex c f (k+1+2) = vertex c f k+vertex c f
       (k+1)+vertex c f (k+2) := by
   rw [show k+1+2 = k+3 by omega, Centroid.vertex_periodic P, show k+1+1 = k+2 by omega]; abel
 induction i using Int.induction_on with
 | zero => rfl
 | succ i h => exact h.trans (congrArg ((1/3:ℝ) • ·) (rule i).symm)
 | pred i h => exact h.trans (by
     obtain H := rule (-(i:ℤ)-1); have x := H; rw [show ((-(i:ℤ)-1:ℤ)+1)=-(i:ℤ) by omega] at H ⊢; exact congrArg ((1/3:ℝ) • ·) H)

variable (c f)

abbrev twiceArea (i : ℤ) := cross (vertex c f (i+1)-vertex c f i) (vertex c f (i+2)-vertex c f i)

variable {c f}

lemma twiceArea_eq (i : ℤ) : twiceArea c f i = twiceArea c f 0 := by
 have rule (k : ℤ) : twiceArea c f (k+1) = twiceArea c f k := by
   unfold twiceArea; rw [show k+1+2 = k+3 by omega, Centroid.vertex_periodic P, show k+1+1 = k+2 by omega]
   simp only [cross, sub_re, sub_im]; ring
 induction i using Int.induction_on with
 | zero => rfl
 | succ i h => rw [rule i,h]
 | pred i h => rw [←rule (-(i:ℤ)-1),show ((-(i:ℤ)-1:ℤ)+1)=-(i:ℤ) by omega,h]

lemma cross_vertex_edge (i : ℤ) :
    cross (vertex c f i-centroid c f) (vertex c f (i+1)-vertex c f i) = (twiceArea c f 0)/3 := by
 rw [←twiceArea_eq P i, centroid_eq P i]
 simp only [twiceArea, cross, sub_re, sub_im, smul_re, smul_im, smul_eq_mul, add_re, add_im]
 ring

lemma twiceArea_ne_zero : twiceArea c f 0 ≠ 0 := P.2.2 0 1 2 (by decide) (by decide) (by norm_num)

variable (c f) in
def centeredEdge (i : ℤ) (x : ℝ) := c.interpolate (vertex c f) i x - centroid c f

variable (c f) in
def edgeVelocity (i : ℤ) := ((c.knots (i+1)-c.knots i)⁻¹ : ℝ) • (vertex c f (i+1)-vertex c f i)

omit P in
lemma centeredEdge_eq (i : ℤ) (x : ℝ) :
    centeredEdge c f i x = vertex c f i-centroid c f + c.fraction i x •
      (vertex c f (i+1)-vertex c f i) := by
 simp only [centeredEdge, PeriodicPartition.interpolate, sub_smul, smul_sub, one_smul]; abel

lemma cross_centeredEdge (i : ℤ) (x : ℝ) :
    cross (centeredEdge c f i x) (vertex c f (i+1)-vertex c f i) = (twiceArea c f 0)/3 := by
 rw [centeredEdge_eq, ←cross_vertex_edge P i]; simp only [cross, add_re, add_im, smul_re, smul_im, smul_eq_mul]; ring

lemma centeredEdge_ne_zero (i x) : centeredEdge c f i x ≠ 0 := by
 intro h; have u := cross_centeredEdge P i x; rw [h] at u
 exact div_ne_zero (twiceArea_ne_zero P) (by norm_num) (u.symm.trans (by simp [cross]))

omit P in
lemma smooth_centeredEdge (i : ℤ) : ContDiff ℝ ∞ (Centroid.centeredEdge c f i) := by
  unfold Centroid.centeredEdge PeriodicPartition.interpolate PeriodicPartition.fraction; fun_prop

omit P in
lemma hasDerivAt_centeredEdge (i : ℤ) (x : ℝ) :
    HasDerivAt (centeredEdge c f i) (edgeVelocity c f i) x := by
 convert! ((hasDerivAt_const x (vertex c f i-centroid c f)).add ((((hasDerivAt_id x).sub_const (c.knots i)).div_const (c.knots (i+1)-c.knots i)).smul_const (vertex c f (i+1)-vertex c f i))) using 1
 · exact funext fun y => centeredEdge_eq (c := c) (f := f) i y
 unfold edgeVelocity; rw [one_div]; simp

lemma sub_centroid_eq {i x} (h : x ∈ c.interval i) : f x - centroid c f = centeredEdge c f i x := by
 conv_lhs => lhs; rw [P.2.1.eq_polygonalCurve]
 exact congrArg (·-centroid c f) (c.polygonalCurve_eq _ h)

lemma sub_centroid_ne_zero (x) : f x - centroid c f ≠ 0 := by
  obtain ⟨i, s, t⟩ := c.exists_interval x; rw [sub_centroid_eq P (i := (i)) ⟨s, t.le⟩]; exact centeredEdge_ne_zero P i x

end Centroid

end

end OAI.Topology.Schoenflies.Triangles

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open Centroid
variable {c : PeriodicPartition 3} {f : PlaneCurve} (P : IsSimplePolygon c f)
namespace LogLift

include P
lemma angularVelocity_pos (r : 0 < twiceArea c f 0) (k : ℤ) (x : ℝ) :
   0 < (edgeVelocity c f k / Centroid.centeredEdge c f k x).im := by
 have e := cross_centeredEdge P k x; have n := normSq_pos.mpr (centeredEdge_ne_zero P k x)
 rw [Complex.div_im, ← sub_div, div_pos_iff]
 refine Or.inl ⟨?_, n⟩
 unfold edgeVelocity; rw [smul_re, smul_im, smul_eq_mul, smul_eq_mul]

 unfold cross at e; have m := mul_pos (inv_pos.mpr (sub_pos.mpr (PeriodicPartition.knot_lt_succ c k))) (show 0 < twiceArea c f 0/3 from by positivity)
 rw [← e] at m;nlinarith only [m]

lemma ratio_mem_slitPlane (k : ℤ) (x : ℝ) : Centroid.centeredEdge c f k x / Centroid.centeredEdge c f k (c.knots k) ∈ slitPlane := by
 let s := c.knots k
 by_cases t : x = s
 · change Centroid.centeredEdge c f k x / Centroid.centeredEdge c f k s ∈ _
   rw [t, div_self (centeredEdge_ne_zero P k s)]; exact one_mem_slitPlane
 have θ : Centroid.centeredEdge c f k x - Centroid.centeredEdge c f k s = ((x-s) • edgeVelocity c f k) := by
   rw [Centroid.centeredEdge_eq, Centroid.centeredEdge_eq, show s = c.knots k from rfl,
       c.fraction_left]
   rw [edgeVelocity]; unfold PeriodicPartition.fraction; rw [div_eq_mul_inv, smul_smul]; simp
 refine Or.inr ?_
 rw [Complex.div_im, ←sub_div]
 refine div_ne_zero ?_ (normSq_pos.mpr (centeredEdge_ne_zero P k s)).ne'
 have K := cross_centeredEdge P k s
 rw [show Centroid.centeredEdge c f k x = _ from eq_add_of_sub_eq' θ]
 intro H
 simp only [add_re, add_im, smul_im, smul_re, smul_eq_mul] at H
 let W := vertex c f (k+1)-vertex c f k
 have m : cross (edgeVelocity c f k) (Centroid.centeredEdge c f k s) ≠ 0 := by
   intro p'; apply twiceArea_ne_zero P
   unfold edgeVelocity cross at p'; rw [smul_im, smul_re, smul_eq_mul, smul_eq_mul] at p'
   have t : (c.knots (k+1)-c.knots k)⁻¹ > 0 := inv_pos.mpr (sub_pos.mpr (c.knot_lt_succ k))
   unfold cross at K

   rcases lt_or_gt_of_ne (twiceArea_ne_zero P) with Q|Q <;> nlinarith [K]
 apply mul_ne_zero (sub_ne_zero.mpr t) m
 unfold cross
 nlinarith

lemma exists_logLift :
    ∃ Y : PlaneCurve, Continuous Y ∧ ∀ x, Complex.exp (Y x) = f x-centroid c f := by
 let F' : C(ℝ, {z : ℂ// z ≠ 0}) :=
   ⟨fun x => ⟨f x-centroid c f, Centroid.sub_centroid_ne_zero P x⟩,
       (P.1.cont.sub continuous_const).subtype_mk _⟩
 obtain ⟨X, ⟨x, u⟩, U⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F' 0
      (Complex.log (f 0-centroid c f)) (Subtype.ext <| Complex.exp_log (Centroid.sub_centroid_ne_zero P 0))
 exact ⟨X, X.continuous, fun x => congrArg Subtype.val (congrFun u x)⟩

variable {Y : PlaneCurve} (p : Continuous Y) (y : ∀ x, Complex.exp (Y x) = f x-centroid c f)

variable (Y c f) in
def edgeLog (i : ℤ) (x : ℝ) := Y (c.knots i) + Complex.log (Centroid.centeredEdge c f i x / Centroid.centeredEdge c f i (c.knots i))
include p y
lemma eqOn_edgeLog (i) : EqOn Y (edgeLog c f Y i) (c.interval i) := by
 let H : PreconnectedSpace (c.interval i) :=
   isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
 let u := Centroid.centeredEdge c f i
 let e := @isCoveringMap_exp
 have W : Continuous (edgeLog c f Y i) := by
   refine continuous_iff_continuousAt.mpr (fun x => ?_)
   exact continuous_const.continuousAt.add <| ((Centroid.smooth_centeredEdge (c:=c) (f:=f) i).continuous.continuousAt.div_const _).clog (ratio_mem_slitPlane P i x)
 have L : (fun x : c.interval i => Y x) = (fun x : c.interval i => edgeLog c f Y i x) :=
   e.eq_of_comp_eq
   (p.comp continuous_subtype_val) (W.comp continuous_subtype_val) (by
     refine funext fun x : c.interval i => Subtype.ext ?_
     change Complex.exp _ = Complex.exp (Y _ + _)
     rw [Complex.exp_add, y, y, sub_centroid_eq P x.prop, sub_centroid_eq P (c.left_mem_interval i),
         Complex.exp_log]
     · field_simp [centeredEdge_ne_zero P i]
     exact div_ne_zero (centeredEdge_ne_zero P i _) (centeredEdge_ne_zero P i _)
   ) ⟨_,c.left_mem_interval i⟩ (by change Y (c.knots i) = edgeLog c f Y i (c.knots i); unfold edgeLog; rw [div_self (centeredEdge_ne_zero P i _),Complex.log_one,add_zero])
 exact fun x hx => congrFun L ⟨x, hx⟩

omit p y in
lemma smooth_edgeLog {Y : PlaneCurve} (i) : ContDiff ℝ ∞ (edgeLog c f Y i) := by
 apply contDiff_iff_contDiffAt.mpr; intro x
 apply contDiffAt_const.add
 exact (Complex.contDiffAt_log (n:=∞) (ratio_mem_slitPlane P i x) |>.restrict_scalars ℝ).comp x
    ((Centroid.smooth_centeredEdge _).contDiffAt.div_const _)

omit p y in
lemma hasDerivAt_edgeLog (i x) :
    HasDerivAt (edgeLog c f Y i) (edgeVelocity c f i / Centroid.centeredEdge c f i x) x := by
 let u := Centroid.centeredEdge c f i
 let q := u (c.knots i)
 have w : q ≠ 0 := centeredEdge_ne_zero P i (c.knots i)
 convert! (HasDerivAt.const_add (Y (c.knots i)) <| ((Centroid.hasDerivAt_centeredEdge _ _).div_const q).clog_real (ratio_mem_slitPlane P i x)) using 1
 apply Eq.symm
 rw [div_div_div_cancel_right₀]
 exact w

variable (h : 0 < twiceArea c f 0)
include h
omit p y in
lemma strictMono_edgeArg (i) : StrictMono (fun x => (edgeLog c f Y i x).im) := by
 apply strictMono_of_deriv_pos
 intro x
 rw [show deriv (fun x => (edgeLog c f Y i x).im) x = _ from (imCLM.hasFDerivAt.comp_hasDerivAt x
       (hasDerivAt_edgeLog (Y := Y) P i x)).deriv]
 exact angularVelocity_pos P h i x

lemma strictMono_liftArg : StrictMono (fun x => (Y x).im) := by
 have W (i : ℤ) : StrictMonoOn (fun x => (Y x).im) (c.interval i) :=
   by
    intro u q a t r; change (Y u).im < (Y a).im; rw [eqOn_edgeLog P p y i q, eqOn_edgeLog P p y i t]; exact strictMono_edgeArg (Y := Y) P h i r
 have F : StrictMono (fun i : ℤ => (Y (c.knots i)).im) :=
    strictMono_int_of_lt_succ (fun i => W i (c.left_mem_interval i) (c.right_mem_interval i) (c.knot_lt_succ i))
 intro x z e
 obtain ⟨i, hi, xi⟩ := c.exists_interval x; obtain ⟨j, hj, zj⟩ := c.exists_interval z
 rcases lt_trichotomy i j with p|p|p
 · exact (W i ⟨hi, xi.le⟩ (c.right_mem_interval i) xi).trans_le
     (le_trans (F.monotone (show i+1 ≤ j by omega)) ((W j).monotoneOn (c.left_mem_interval j)
         ⟨hj, zj.le⟩ hj))
 · subst j; exact W i ⟨hi, xi.le⟩ ⟨hj, zj.le⟩ e
 exfalso; exact not_lt.mpr (le_trans (c.strictMono.monotone (show j+1 ≤ i by omega)) hi) (e.trans zj)

lemma logLift_at_first : Y (c.knots 0 + 1) = Y (c.knots 0)+2*Real.pi*Complex.I := by
 let L (i : ℤ) := c.knots i
 have w (i : ℤ) : (Y (L (i+1))).im ≤ (Y (L i)).im + Real.pi := by
   rw [eqOn_edgeLog P p y i (c.right_mem_interval i)]
   simp only [edgeLog, add_im, log_im]; exact add_le_add le_rfl (arg_le_pi _)
 obtain ⟨N,G⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show Complex.exp _=Complex.exp _ from calc
   exp (Y (c.knots 0 + 1)) = f (c.knots 0+1)-centroid c f := y _
   _ = exp (Y (c.knots 0)) := by rw [y,P.1.period ..])
 have t : N = 1 := by
   have V := (strictMono_liftArg P p y h (show L 0 < c.knots 0 + 1 from lt_add_one _))
   let z := (Y (L 0+1)).im
   have A := w 0; have B := w (0+1); have C := w (0+1+1)
   have I : z = (Y (L 0)).im + (N : ℝ)*(2*Real.pi) := by
      dsimp only [z, L]
      simp [G]
   have K : z ≤ (Y (L 0)).im + 3*Real.pi := by
      have v : L 0+1 = L (0+1+1+1) := (show c.knots (0+3) = _ from c.add_period 0).symm
      unfold z; rw [v]; linarith
   refine le_antisymm (le_of_not_gt fun n => ?_) (le_of_not_gt fun m => ?_)
   · have n : (2:ℝ)≤N:=by exact_mod_cast (show 2 ≤ N by omega)
     nlinarith [Real.pi_pos]
   · have e : (N:ℝ)≤0 := by exact_mod_cast (show N≤0 by omega)
     have Q : (Y (L 0)).im < z := V
     nlinarith [Real.pi_pos]
 subst N; simpa using G

lemma logLift_add_one (x) : Y (x+1) = Y x+2*Real.pi*Complex.I := by
 let F := fun x : ℝ => Y (x+1)
 let H := fun x : ℝ => Y x+2*Real.pi*Complex.I
 have e := Complex.isCoveringMap_exp
 have P' : F = H :=
   e.eq_of_comp_eq (p.comp (continuous_id.add continuous_const)) (p.add continuous_const) (by
    refine funext fun x => Subtype.ext ?_
    change Complex.exp _ = Complex.exp _
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, y, y, P.1.period ..]) (c.knots 0) (logLift_at_first P p y h)
 exact congrFun P' x

end LogLift

end

end OAI.Topology.Schoenflies.Triangles

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open Centroid LogLift
namespace RadialIsotopy
variable {c : PeriodicPartition 3} {f : PlaneCurve} (P : IsSimplePolygon c f)
  (h : 0 < twiceArea c f 0)
variable {Y : PlaneCurve} (p : Continuous Y) (y : ∀ x, Complex.exp (Y x) = f x-centroid c f)

def fullTurn : ℂ := 2*Real.pi*Complex.I

lemma fullTurn_im : fullTurn.im = 2*Real.pi := by simp [fullTurn]

@[simp] lemma fullTurn_re : fullTurn.re = 0 := by simp [fullTurn]

lemma exp_fullTurn : exp fullTurn = 1 := Complex.exp_two_pi_mul_I

lemma fullTurn_ne_zero : fullTurn ≠ 0 :=
  fun h => (ne_of_gt Real.two_pi_pos) ((h ▸ fullTurn_im).symm)

variable (Y) in
def logInterpolation (x : ℝ×ℝ) : ℂ := (1-x.1) • Y x.2 + x.1 • (x.2 • fullTurn)

def radialInterpolation (w : ℂ) (F : PlaneCurve) (t : ℝ×ℝ) :=
  (1-t.1) • w + exp (logInterpolation F t)

variable {l : ℂ}

private lemma logInterpolation_im (d : ℝ) (e : ℝ) (T : PlaneCurve) :
    (logInterpolation T (d, e)).im = (1-d)*(T e).im+d*(e*(2*Real.pi)) := by
  simp [logInterpolation, fullTurn_im]
include P p y h
private lemma logInterpolation_shift (t : ℝ) (x : ℝ) :
    logInterpolation Y (t, x+1) = logInterpolation Y (t, x) + fullTurn := by
  simp only [logInterpolation, logLift_add_one P p y h x, fullTurn]
  module

lemma radialInterpolation_periodic (t : ℝ) :
    Periodic (fun x => radialInterpolation l Y (t, x)) 1 := by
 intro x; unfold radialInterpolation; simp only; rw [logInterpolation_shift P h p y t x]
 rw [Complex.exp_add, exp_fullTurn, mul_one]

lemma strictMono_argument (t) (u : t ∈ unitIntervalSet) :
    StrictMono (fun x : ℝ => (logInterpolation Y (t, x)).im) := by
 intro x z j
 change (logInterpolation Y (t, x)).im < (logInterpolation Y (t, z)).im; rw [logInterpolation_im, logInterpolation_im]
 have d := strictMono_liftArg P p y h j
 change (Y x).im < (Y z).im at d
 rcases u with ⟨s, k⟩
 rcases eq_or_lt_of_le k with k|k
 · subst t; simpa using mul_lt_mul_of_pos_right j Real.two_pi_pos
 nlinarith [Real.two_pi_pos,mul_lt_mul_of_pos_left d (show 0<1-t by linarith), mul_le_mul_of_nonneg_left (le_of_lt <| mul_lt_mul_of_pos_right j Real.two_pi_pos) s]

lemma isJordanCurve_radialInterpolation (t) (u : t ∈ unitIntervalSet) :
    IsJordanCurve (fun x : ℝ => radialInterpolation l Y (t, x)) := by
 refine ⟨radialInterpolation_periodic P h p y t, (Continuous.add (show Continuous fun x :
         ℝ => (1-t) • l from continuous_const)
           ((Continuous.add (show Continuous (fun x:ℝ=> (1-t) • Y x) from (continuous_const (y:=1-t)).smul p) (show Continuous fun x:ℝ=> t • x • fullTurn by fun_prop)).cexp)),?_⟩
 intro x z e f k
 unfold radialInterpolation at k; dsimp only at k
 obtain ⟨n, j⟩ := Complex.exp_eq_exp_iff_exists_int.mp (add_left_cancel k)
 have Q := strictMono_argument P h p y t u e; have W := strictMono_argument P h p y t u f
 dsimp only at Q W
 rw [logInterpolation_shift P h p y t x, add_im, fullTurn_im] at W
 have e := congrArg Complex.im j
 simp [mul_assoc] at e
 rcases le_or_gt 0 n with b|b
 · have N : 0≤(n:ℝ) := by exact_mod_cast b
   nlinarith [Real.two_pi_pos]
 have N : (n:ℝ)≤-1 := by exact_mod_cast (show n ≤ -1 by omega)
 nlinarith [Real.two_pi_pos]

private def angularProjection (t : ℝ × ℝ) : ℂ→L[ℝ]ℝ :=
  imCLM ∘L ((ContinuousLinearMap.lsmul ℝ ℂ) (Complex.exp (logInterpolation Y t))⁻¹)

private lemma hasPositiveVelocity (i : ℤ) (s : ℝ × ℝ) (t : s.2 ∈ c.interval i)
    (u : s.1 ∈ unitIntervalSet) :
 HasPositiveVelocity (radialInterpolation l (edgeLog c f Y i)) s
   (angularProjection (Y := Y) s) := by
 let d := Centroid.edgeVelocity c f i / Centroid.centeredEdge c f i s.2
 have j : 0 < Complex.im d := angularVelocity_pos P h i s.2
 let x := s.2; let t' := s.1
 let v := edgeLog c f Y i
 have L := smooth_edgeLog (Y := Y) P i
 have m : ContDiff ℝ ∞ (radialInterpolation l v) := by unfold radialInterpolation logInterpolation; fun_prop
 constructor
 · exact m.contDiffAt.of_le (by simp)
 let F := logInterpolation v s
 have eq : F=logInterpolation Y s := by unfold F logInterpolation; rw [eqOn_edgeLog P p y i t]
 change 0 < angularProjection (Y := Y) s _
 unfold angularProjection
 change 0 < (((exp (logInterpolation Y s))⁻¹)*(velocity _ s)).im
 have K :
     HasDerivAt (fun x => radialInterpolation l v (s.1, x)) (exp F * ((1-s.1) • d + s.1 • fullTurn))
       s.2 := by
    have t :=
      HasDerivAt.cexp (HasDerivAt.add (HasDerivAt.const_smul (1-s.1)
            (hasDerivAt_edgeLog (Y := Y) P i s.2)) (HasDerivAt.const_smul s.1
            ((hasDerivAt_id s.2).smul_const fullTurn)))
    convert! HasDerivAt.const_add ((1-s.1) • l) t using 1
    simp [v, F, logInterpolation, d]
 rw [←eq, ← show exp F * ((1-s.1) • d + s.1 • fullTurn) = velocity
     (radialInterpolation l (edgeLog c f Y i)) s from K.unique
     (hasDerivAt_slice (m.contDiffAt.of_le (by simp))), ← mul_assoc,
     inv_mul_cancel₀ (exp_ne_zero F), one_mul]
 simp only [add_im, smul_im, smul_eq_mul, fullTurn_im]
 rcases u.1.eq_or_lt with q|q
 · rw [← q]; simpa
 have c := mul_nonneg (sub_nonneg.mpr u.2) j.le
 exact add_pos_of_nonneg_of_pos c (mul_pos q Real.two_pi_pos)

lemma hasPositiveSecants (r s : ℝ) (h' : r ∈ unitIntervalSet) :
    HasPositiveSecants (curry (radialInterpolation l Y)) r s := by
  obtain ⟨i, u, v⟩ := c.exists_interval s
  rcases u.eq_or_lt with u|u
  · subst s
    let q := (r, c.knots i)
    have a0 : c.knots (i-1) < c.knots i := c.strictMono (by omega)
    have d₁ : q.2 ∈ c.interval i := c.left_mem_interval i
    have d₂ : q.2∈c.interval (i-1) := by simpa [q,PeriodicPartition.interval] using c.right_mem_interval (i-1)
    refine positive_secants_of_one_sided _ _ (r, c.knots i) (hasPositiveVelocity (l := l) P h p y
        (i-1) q d₂ h') (hasPositiveVelocity (l := l) P h p y i q d₁ h') ?_
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_ge_nhds a0),
        continuous_snd.continuousAt.eventually (eventually_le_nhds v)] with ⟨a, b⟩ x y2 k
    refine ⟨fun b' => ?_, fun a' => ?_⟩
    · change radialInterpolation l Y _ = _
      unfold radialInterpolation logInterpolation; rw [eqOn_edgeLog P p y (i-1) (show b ∈ c.interval _ from ⟨x, by simpa using b'⟩)]
    change radialInterpolation l Y _ = _
    unfold radialInterpolation logInterpolation; rw [eqOn_edgeLog P p y i (And.intro a' y2)]
  let d := (hasPositiveVelocity (l := l) P h p y i (r, s) ⟨u.le, v.le⟩ h')
  refine positive_secants_of_one_sided _ _ (r, s) d d ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_ge_nhds u),
      continuous_snd.continuousAt.eventually (eventually_le_nhds v)] with ⟨a, b⟩ x y2 k
  have m : radialInterpolation l Y (a,b)=radialInterpolation l (edgeLog c f Y i) (a,b) := by unfold radialInterpolation logInterpolation; rw [eqOn_edgeLog P p y i (And.intro x y2)]
  exact ⟨fun _ => m, fun _ => m⟩

lemma regularIsotopy : RegularIsotopy (curry (radialInterpolation l Y)) := by
 have d : Continuous (logInterpolation Y) :=
   ((continuous_const.sub continuous_fst).smul (p.comp continuous_snd)).add
   (continuous_fst.smul (continuous_snd.smul (continuous_const (y := fullTurn))))
 exact ⟨( ((continuous_const.sub continuous_fst).smul continuous_const).add
   (Complex.continuous_exp.comp d)).continuousOn, fun t u => isJordanCurve_radialInterpolation P h p y t u, fun r t s => hasPositiveSecants P h p y r s t⟩

def circleParam (x : ℝ) := exp (x • fullTurn)

omit P p y h in
@[simp] lemma circleParam_mem (x : ℝ) : circleParam x ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.mpr (by simp [circleParam, Complex.norm_exp, fullTurn_re])

omit P p y h in
lemma range_circleParam : range circleParam = sphere (0 : ℂ) 1 := by
 ext x; constructor
 · rintro ⟨y, rfl⟩; exact circleParam_mem y
 intro w; have r := mem_sphere_zero_iff_norm.mp w
 let t := arg x/(2*Real.pi)
 refine ⟨t, ?_⟩; unfold circleParam
 rw [show t • fullTurn = (arg x : ℂ) * Complex.I from ?_]
 · simpa [r] using norm_mul_exp_arg_mul_I x
 simp only [real_smul, fullTurn, t, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
 have e : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
 field_simp

omit P p y h in
lemma deriv_circleParam_ne_zero (x) : deriv circleParam x ≠ 0 := by
 have K := ((hasDerivAt_id x).smul_const fullTurn).cexp.deriv
 change deriv _ _ ≠ _
 rw [show deriv circleParam x = circleParam x*fullTurn from ?_]
 · exact mul_ne_zero (exp_ne_zero _) fullTurn_ne_zero
 unfold circleParam; simpa only [id_eq, one_smul] using K

lemma isotopicToCircle_of_positive : IsotopicToCircle f := by
 let F := curry (radialInterpolation (centroid c f) Y)
 have k : F 1=circleParam := by ext x : 1; simp [F,radialInterpolation,logInterpolation,circleParam]
 refine ⟨circleParam, k ▸ (regularIsotopy (l := centroid c f) P h p y).curve 1 (by constructor<;> linarith), ?_, deriv_circleParam_ne_zero, range_circleParam, F, regularIsotopy P h p y, ?_, k⟩
 · unfold circleParam; fun_prop
 ext x : 1; simp [F, radialInterpolation, logInterpolation, y]

omit P p y h in
lemma isJordanCurve_conj {f} (C : IsJordanCurve f) : IsJordanCurve (conjCLE ∘ f) :=
 ⟨fun x => congrArg conjCLE (C.period x), conjCLE.continuous.comp C.cont,
     fun x y a b => conjCLE.injective.ne (C.injective_mod_period x y a b)⟩

omit p y h in
lemma isSimplePolygon_conj : IsSimplePolygon c (conjCLE ∘ f) := by
 refine ⟨isJordanCurve_conj P.1, ⟨fun k u q => ?_⟩, fun x y z e t l => ?_⟩
 · simp only [Function.comp_apply, P.2.1.affine_on_interval k u q, map_add, map_smul]
 simp only [Function.comp_apply, ←map_sub]
 intro r
 apply P.2.2 x y z e t l
 simp [cross] at *
 linarith

omit P p y h in
lemma isotopicToCircle_conj {f : PlaneCurve} (H : IsotopicToCircle f) :
    IsotopicToCircle (conjCLE ∘ f) := by
 obtain ⟨g, G, p, q, s, F, H, H0, H1⟩ := H
 refine ⟨conjCLE ∘ g, isJordanCurve_conj G, conjCLE.contDiff.comp p, fun x => ?_, ?_,
     fun t => conjCLE ∘ F t, ?_, H0 ▸ rfl, H1 ▸ rfl⟩
 · rw [show deriv _ _ = conjCLE (deriv g x) from ?_]
   · exact fun h => q x (conjCLE.injective (h.trans (map_zero conjCLE).symm))
   exact (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
       (p.differentiable (by simp) x).hasDerivAt).deriv
 · rw [range_comp, s]
   ext x; constructor
   · rintro ⟨z, h, rfl⟩
     convert mem_sphere_zero_iff_norm.mpr (?_ : ‖conjCLE z‖ = 1); simpa using mem_sphere_zero_iff_norm.mp h
   intro h; exact ⟨conjCLE x, by simp_all, by simp⟩
 refine ⟨(?_ : ContinuousOn (⇑conjCLE ∘ uncurry F) _) , fun x hx => isJordanCurve_conj
     (H.curve x hx), ?_⟩
 · exact conjCLE.continuous.comp_continuousOn H.cont
 intro t h s
 obtain ⟨N, U, p, q, ℓ, ε, k, m⟩ := H.positive_secants t h s
 exact ⟨N, U, p, q, ℓ ∘L conjCLE.symm.toContinuousLinearMap, ε, k, fun a l x u y v h => by
    change _ ≤ ℓ (conjCLE.symm (conjCLE _)) - ℓ (conjCLE.symm (conjCLE _)); rw [conjCLE.symm_apply_apply, conjCLE.symm_apply_apply]; exact m a l x u y v h⟩

end RadialIsotopy

theorem triangle_isotopicToCircle : TriangleIsotopy := by
 intro f c P
 cases lt_or_gt_of_ne (twiceArea_ne_zero P) with
 | inr h =>
    obtain ⟨Y, p, y⟩ := LogLift.exists_logLift P; exact RadialIsotopy.isotopicToCircle_of_positive P h p y
 | inl h =>
    have Q := RadialIsotopy.isSimplePolygon_conj P
    obtain ⟨Y, p, y⟩ := LogLift.exists_logLift Q
    have T : conjCLE ∘ (conjCLE ∘ f) = f := by ext x : 1; simp
    conv_rhs => skip
    nth_rw 1 [←T]
    refine RadialIsotopy.isotopicToCircle_conj (RadialIsotopy.isotopicToCircle_of_positive Q ?_ p y)
    dsimp [Centroid.twiceArea, comp]
    simp [Centroid.vertex, cross] at *; linarith

end

end OAI.Topology.Schoenflies.Triangles

end

section

namespace OAI.Topology.Schoenflies

noncomputable section
open Function Filter _root_.Topology Set Metric
open scoped _root_.Topology ContDiff

open OAI.Analysis.PeriodicSmoothing

private abbrev ParameterPlane := ℝ × ℝ

private def timeCutoff (t : ℝ) : ℝ := Real.smoothTransition (4*t-2)

def IsRegularFamily (F : Schoenflies.ParameterPlane→ℂ) :=
  ∀ t : ℝ, IsJordanCurve (fun x => F (t, x)) ∧ ∀ x, deriv (fun s => F (t, s)) x ≠ 0

lemma exists_smooth_isotopy {f g : PlaneCurve} (w : RegularlyIsotopic f g) (a : ContDiff ℝ ∞ f)
    (b : ContDiff ℝ ∞ g) :
    ∃ F : Schoenflies.ParameterPlane→ℂ, ContDiff ℝ ∞ F ∧ IsRegularFamily F ∧
      (∀x t, t ≤ 0→F (t, x) = f x) ∧ (∀x t, 1 ≤ t→ F (t, x) = g x) := by
  obtain ⟨F, l, h, k⟩ := w
  have c (t : ℝ) : timeCutoff t ∈ unitIntervalSet :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have r {t : ℝ} (h : t ∈ Iio (1/3 : ℝ)) : timeCutoff t = 0 := Real.smoothTransition.zero_of_nonpos (by change t < 1/3 at h; linarith)
  have R {t : ℝ} (h : t ∈ Ioi (4/5 : ℝ)) : timeCutoff t = 1 := Real.smoothTransition.one_of_one_le (by change 4/5 < t at h; linarith)
  let φ := uncurry F ∘ (fun p : Schoenflies.ParameterPlane => (timeCutoff p.1, p.2))
  have E : Continuous timeCutoff:=by unfold timeCutoff; fun_prop
  have p : Continuous φ :=
    l.cont.comp_continuous ((E.comp continuous_fst).prodMk continuous_snd) fun p => ⟨c _, trivial⟩
  have S (x : Schoenflies.ParameterPlane) : PositiveSlopeAt φ x := by
    obtain ⟨M, N, m, n, B, ε, i, j⟩ := l.positive_secants _ (c x.1) x.2
    have e : ∀ᶠ y in 𝓝 x, timeCutoff y.1 ∈ M ∧ y.2 ∈ N :=
      (tendsto_nhdsWithin_iff.mpr ⟨(E.comp continuous_fst |>.continuousAt), Eventually.of_forall (fun y : Schoenflies.ParameterPlane => c y.1)⟩ |>.eventually m).and ((continuousAt_snd : ContinuousAt Prod.snd x).eventually n)
    obtain ⟨d, u, v⟩ := Metric.mem_nhds_iff.mp e
    refine ⟨d, u, ε⁻¹ • B, fun a k b r p t => ?_⟩; simp only [smul_apply, smul_eq_mul, φ, Function.comp_apply, Function.uncurry_apply_pair, p, ←mul_sub, le_inv_mul_iff₀ i, j _ (v r).1 _ (v k).2 _ (v r).2 t.le]
  let W := Iio (1/3 : ℝ) ∪ Ioi (4/5 : ℝ)
  let U := Iic (0 : ℝ) ∪ Ici (1 : ℝ)
  have A (x : Schoenflies.ParameterPlane) (s : x.1 ∈ W) : ContDiffAt ℝ ∞ φ x := by
    obtain s|s:= s
    · refine (a.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [ (isOpen_Iio.preimage continuous_fst).mem_nhds s] with y e
      change F (timeCutoff y.1) y.2 = f y.2; rw [r e, h]
    refine (b.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ (isOpen_Ioi.preimage continuous_fst).mem_nhds s] with y e
    change F (timeCutoff y.1) y.2 = g y.2; rw [R e, k]
  obtain ⟨d, i, j, m, u, v⟩ :=
    exists_smooth_approximation p (f := φ) (K := unitIntervalSet) (L := 1)
      (fun t => (l.curve _ (c t)).period) zero_lt_one isCompact_Icc
    (fun t _ => (l.curve _ (c t)).injective_mod_period) (fun x _ => S x) (show IsClosed U from isClosed_Iic.union isClosed_Ici) (show IsOpen W from isOpen_Iio.union isOpen_Ioi) (union_subset_union (Iic_subset_Iio.mpr (by norm_num)) (Ici_subset_Ioi.mpr (by norm_num))) A zero_lt_one
  have L {t : ℝ} (e : t ≤ 0) : (fun s : ℝ => d (t, s)) = f := funext fun s => by
    refine ((m (t, s) (Or.inl e)).self_of_nhds).symm.trans ?_
    change F (timeCutoff t) s = _; rw [r (show t < 1/3 by linarith), h]
  have H {t : ℝ} (e : 1 ≤ t) : (fun s : ℝ => d (t, s)) = g := funext fun s => by
    refine ((m (t, s) (Or.inr e)).self_of_nhds).symm.trans ?_
    change F (timeCutoff t) s = _; rw [R (show 4/5 < t by linarith), k]
  refine ⟨d, i, ?_ , fun x t v => congrFun (L v) x, fun x t v => congrFun (H v) x⟩
  have rb(t)(e : t ∈ unitIntervalSet) : IsJordanCurve (fun s => d (t, s)) ∧ ∀ x, deriv (fun s : ℝ => d (t, s)) x ≠ 0 := ⟨⟨j t, i.continuous.comp (continuous_const.prodMk continuous_id), v t e⟩, fun x => deriv_ne_zero ((u (t, x) e).1) (by apply Differentiable.differentiableAt; exact (i.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide))⟩
  intro t
  by_cases e : t ∈ unitIntervalSet; exact rb _ e
  simp only [unitIntervalSet, mem_Icc, not_and, not_le] at e
  rcases le_or_gt t 0 with h|h
  · rw [L h, ←L (t := 0) le_rfl]; exact rb _ (left_mem_Icc.mpr zero_le_one)
  rw [H (e h.le).le, ←H (t := 1) le_rfl]
  exact rb _ (right_mem_Icc.mpr zero_le_one)

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric OAI.Geometry.Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology Manifold Classical
noncomputable section

open OAI.Analysis.PeriodicSmoothing
variable {F : ℝ×ℝ→ℂ} (v : IsRegularFamily F) {d : ℝ}

abbrev curveAt (F : ℝ×ℝ→ℂ) (d : ℝ) : PlaneCurve := fun t => F (d, t)

private lemma exists_near_parameter {f : PlaneCurve} (x y : ℝ) (F : IsJordanCurve f) :
    ∃ z ∈ Ico (x-1/2) (x+1/2), ∃m : ℤ, z = y + m • (1 : ℝ) ∧ f z = f y := by
  obtain ⟨m, h, _⟩ := existsUnique_add_zsmul_mem_Ico (a := (1 : ℝ)) zero_lt_one y (x-1/2)
  exact ⟨_, by convert h using 1; ring_nf, m, rfl, F.period.zsmul m y⟩
include v
private lemma eq_of_eq_at_time_regular {x y : ℝ} (h : F (d, x) = F (d, y)) t : F (t, x) = F (t, y) := by
  obtain ⟨z, ⟨l, r⟩, m, M, E⟩ := exists_near_parameter x y (v d).1
  have e : F (d, x) = F (d, z) := h.trans E.symm
  rcases lt_trichotomy z x with j|j|j
  · exact ((v d).1.injective_mod_period _ _ j (by linarith) e.symm).elim
  · rw [←j, M]; exact (v t).1.period.zsmul m y
  exact ((v d).1.injective_mod_period _ _ j (by linarith) e).elim

open OAI.Geometry.Skein OAI.Geometry.Manifold.IsotopyExtension
  OAI.Geometry.Manifold.IsotopyExtension.JetGluing

private def extensionData (F : ℝ×ℝ→ℂ) (d : ℝ) : JetCondition ℂ ℝ ℂ where
 K := range (curveAt F d)
 values x := if h : x.2 ∈ range (curveAt F d) then F (x.1, h.choose) else x.2
 allowedDerivative _ _ := True
 affine _ _ _ _ _ _ := trivial

private lemma extensionData_apply (t y : ℝ) :
    (extensionData F d).values (t, F (d, y)) = F (t, y) := by
 dsimp [extensionData]; split_ifs with h
 exact eq_of_eq_at_time_regular v h.choose_spec t
 exfalso; apply h;exact ⟨_, rfl⟩

private lemma exists_local_left_inverse (i : ContDiff ℝ ∞ F) (x : ℝ) :
    ∃ G : ℂ→ℝ, G ∘ curveAt F d =ᶠ[𝓝 x] id ∧ ∀ᶠ y in 𝓝 (F (d, x)), ContDiffAt ℝ ∞ G y := by
  let z := deriv (curveAt F d) x
  let Λ := (1 : ℝ →ₗ[ℝ]ℝ).smulRight z
  obtain ⟨l, h⟩ :=
    LinearMap.exists_leftInverse_of_injective Λ (LinearMap.ker_eq_bot'.mpr fun _
        p => (smul_eq_zero.mp (show _ • z = 0 from p)).resolve_right ((v d).2 x))
  let L := l.toContinuousLinearMap
  have m:L z=1:=by rw[show z=Λ 1 by simp [Λ]]; change l (Λ _) = _; rw [← LinearMap.comp_apply,h]; rfl
  let f := L ∘ curveAt F d
  have K : ContDiff ℝ ∞ (curveAt F d) := i.comp (contDiff_const.prodMk contDiff_id)
  have o : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f x := by
    apply Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv
      ((Eventually.of_forall fun u => (L.contDiff.comp K).contDiffAt))
    have w :=
      (L.hasFDerivAt.comp_hasDerivAt x (K.differentiable
            (by simp)|>.differentiableAt.hasDerivAt)).hasFDerivAt
    refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
    apply ContinuousLinearMap.ext; intro t
    rw[w.fderiv]; change t = _; simp [show L (deriv (curveAt F d) x) = (1 : ℝ) from m]
  let y := o.localInverse
  exact ⟨(y : ℝ→ℝ) ∘ L, o.localInverse_eventuallyEq_left, (L.continuous.continuousAt.eventually
    (y.open_source.mem_nhds o.localInverse_mem_source)).mono fun _ h => (y.contMDiffAt h).contDiffAt.comp _ L.contDiff.contDiffAt⟩

private lemma local_parametrization (x : ℝ) {P : ℝ→Prop} (u : ∀ᶠ s in 𝓝 x, P s) :
    ∀ᶠ y in 𝓝 (F (d, x)), y ∈ range (curveAt F d) → ∃ s, P s ∧ F (d, s) = y := by
  let S := Icc (x-1/2) (x+1/2)
  let W := S ∩ (interior {s|P s})ᶜ
  have h : IsClosed (curveAt F d '' W) :=
    ((isCompact_Icc.inter_right isOpen_interior.isClosed_compl).image ((v d).1.cont)).isClosed
  have p : F (d, x) ∈ (curveAt F d '' W)ᶜ := by
    rintro ⟨s, ⟨w, k⟩, e⟩
    apply k; rcases lt_trichotomy s x with j|j|j
    · exact ((v d).1.injective_mod_period _ _ j (by linarith[w.1]) e).elim
    · exact j ▸ mem_interior_iff_mem_nhds.mpr u
    exact ((v d).1.injective_mod_period _ _ j (by linarith[w.2]) e.symm).elim
  filter_upwards [h.isOpen_compl.mem_nhds p] with y m f
  obtain ⟨t, rfl⟩ := f
  obtain ⟨z, ⟨w, k⟩, -, -, e⟩ := exists_near_parameter x t (v d).1
  refine ⟨z, by_contra fun r => m ⟨z, ⟨⟨w, k.le⟩, fun t => r (interior_subset t)⟩, e⟩, e⟩

private lemma exists_local_flow (i : ContDiff ℝ ∞ F) (x : ℝ) :
    ∃ f : JetFlow ℝ ℂ, LocalSolution (extensionData F d) d f (F (d, x)) := by
  obtain ⟨G, m, n⟩ := exists_local_left_inverse v i (d := d) x
  let D := fun a : ℝ × ℂ => (a.1, G a.2)
  let g := fun a : ℝ × ℂ => a.2+(F (D a)-F (d, G a.2))
  refine ⟨g, ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [] with z
    change z+(_-_) = _
    simp [D]
  · filter_upwards [continuousAt_snd.eventually n] with y e
    change ContMDiffAt _ _ _ _ _

    exact (contMDiff_snd.contMDiffAt).add (((i.contMDiff.contMDiffAt).comp y
          ((contMDiff_fst.contMDiffAt).prodMk_space
            (e.contMDiffAt.comp _ contMDiff_snd.contMDiffAt))).sub ((i.contMDiff.contMDiffAt).comp _
          (contMDiff_const.contMDiffAt.prodMk_space
            (e.contMDiffAt.comp _ contMDiff_snd.contMDiffAt))))
  filter_upwards [continuousAt_snd.eventually (local_parametrization v x m)] with a q P
  obtain ⟨s, H, Z⟩ := q P; obtain ⟨t, y⟩ := a
  change F (d, s) = y at Z; subst y
  refine ⟨?_, trivial⟩
  rw[extensionData_apply v]; unfold g; dsimp only [D]; change G (F (d, s)) = s at H; rw[H]; abel

abbrev PlaneDiffeomorph := ℂ ≃ₘ⟮(𝓘(ℝ,ℂ)), (𝓘(ℝ,ℂ))⟯ ℂ

def IsotopicToIdIn (A : PlaneDiffeomorph) (U : Set ℂ) : Prop :=
  ∃(T : ℝ→ PlaneDiffeomorph)(S : Set ℂ), S ⊆ U ∧ IsCompact S ∧ (∀x ∉ S, ∀ t : ℝ, T t x = x) ∧ T 0 =
    Diffeomorph.refl (𝓘(ℝ,ℂ)) ℂ ∞ ∧ T 1 = A ∧ ContMDiff (ProductModel ℝ ℂ) (𝓘(ℝ,ℂ)) ∞ (fun v : ℝ ×
      ℂ => T v.1 v.2) ∧ ContMDiff (ProductModel ℝ ℂ) (𝓘(ℝ,ℂ)) ∞ (fun v : ℝ × ℂ => (T v.1).symm v.2)
omit v
lemma IsotopicToIdIn.trans {A B : PlaneDiffeomorph} {U} (i : IsotopicToIdIn A U)
    (j : IsotopicToIdIn B U) :
    IsotopicToIdIn (A.trans B) U := by
  obtain ⟨T, S, l, m, u, r, w, k, v⟩ := i; obtain ⟨P, Q, p, q, s, t, y, x, z⟩ := j
  refine ⟨(fun n => (T n).trans (P n)), S∪Q, union_subset l p, m.union q, fun a I n => ?_, by simp only [r, t]; rfl, by simp only [w, y], x.comp (contMDiff_fst.prodMk k), v.comp (contMDiff_fst.prodMk z)⟩
  change P n (T n _) = _; rw [u a (notMem_subset subset_union_left I), s a (notMem_subset subset_union_right I)]

lemma IsotopicToIdIn.symm {A : PlaneDiffeomorph} {U} (i : IsotopicToIdIn A U) :
    IsotopicToIdIn A.symm U := by
  obtain ⟨T, S, l, m, u, r, w, k, v⟩ := i
  exact ⟨fun t => (T t).symm, S, l, m, (fun x h t => Eq.trans (congrArg (T t).symm (u x h t).symm) ((T t).symm_apply_apply _)), by simp only [r]; rfl, by simp only [w], v, k⟩

abbrev AmbientIsotopicIn (F : ℝ×ℝ→ℂ) (U : Set ℂ) (s t : ℝ) : Prop :=
  ∃ f : PlaneDiffeomorph, IsotopicToIdIn f U ∧ ∀ x : ℝ, f (F (s, x)) = F (t, x)

lemma AmbientIsotopicIn.trans {D : ℝ×ℝ→ℂ} {U} {s t r : ℝ} (e : AmbientIsotopicIn D U s t)
    (f : AmbientIsotopicIn D U t r) :
    AmbientIsotopicIn D U s r := by
  obtain ⟨u, v, y⟩ := e; obtain ⟨a, b, c⟩ := f; exact ⟨_, v.trans b, fun x => (congrArg a (y x)).trans (c x)⟩

lemma AmbientIsotopicIn.symm {D : ℝ×ℝ→ℂ} {U} {s t : ℝ} (e : AmbientIsotopicIn D U s t) :
    AmbientIsotopicIn D U t s := by
  obtain ⟨u, v, y⟩ := e; exact ⟨u.symm, v.symm, fun x => by rw [← y x, u.symm_apply_apply]⟩

include v
private lemma eventually_ambientIsotopicIn (i : ContDiff ℝ ∞ F) (d : ℝ) (U : Set ℂ)
    (l : (extensionData F d).K ⊆ interior U) :
    ∀ᶠ t in 𝓝 d, AmbientIsotopicIn F U d t := by
  have k : range (curveAt F d) = curveAt F d '' unitIntervalSet := by
    rcases v d with ⟨p, s⟩
    apply Subset.antisymm _ (image_subset_range ..); rintro _ ⟨t, rfl⟩
    obtain ⟨m, q, -⟩ := existsUnique_add_zsmul_mem_Ico (a := (1 : ℝ)) zero_lt_one t 0
    exact ⟨_, Ico_subset_Icc_self (by simpa [unitIntervalSet] using q), p.period.zsmul m t⟩
  obtain ⟨A, W⟩ :=
    exists_jetExtension U d univ univ_mem (extensionData F d)
      (show IsCompact (range (curveAt F d)) from k.symm ▸ (isCompact_Icc.image (v d).1.cont)) l
      (fun _ ⟨x, r⟩ => r ▸ exists_local_flow v i x)
  filter_upwards [W.extends_jet] with t y
  obtain ⟨K, p, q, h⟩ := W.compact_support
  let f := fun x : ℝ => A (d+x*(t-d))
  refine ⟨_, ⟨f, K, q, p, (fun x u t => h x u _), by simpa [f] using W.start, by unfold f; congr 1; ring , ?_ , ?_ ⟩, fun x => (y (F (d, x)) (mem_range_self _)).1.trans (extensionData_apply v t x)⟩
  exacts [ W.smooth.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), W.smooth_inv.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)]

theorem ambientIsotopicIn (i : ContDiff ℝ ∞ F) {J : Set ℝ} {U : Set ℂ} (l : IsPreconnected J)
    (h : ∀x : ℝ×ℝ, x.1 ∈ J→F x ∈ interior U) (s t : ℝ) (a : s ∈ J) (b : t ∈ J) :
    AmbientIsotopicIn F U s t :=
  l.induction₂ (AmbientIsotopicIn F U) (fun d e => nhdsWithin_le_nhds
      (eventually_ambientIsotopicIn v i d U (by rintro _ ⟨x, rfl⟩; exact h _ e)))
    (fun _ _ _ _ _ _ => AmbientIsotopicIn.trans) (fun _ _ _ _ => AmbientIsotopicIn.symm) a b
omit v
theorem exists_ambient_isotopy {f g : PlaneCurve} (h : RegularlyIsotopic f g) (a : ContDiff ℝ ∞ f)
    (b : ContDiff ℝ ∞ g) :
    ∃ A : PlaneDiffeomorph, IsotopicToIdIn A univ ∧ ∀ x, A (f x) = g x := by
  obtain ⟨P, Q, R, L, H⟩ := exists_smooth_isotopy h a b
  obtain ⟨A, s, v⟩ :=
    ambientIsotopicIn R Q (U := univ) (J := unitIntervalSet) isPreconnected_Icc (by simp) 0 1
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  exact ⟨_, s, fun x => by rw [← L x 0 le_rfl, ← H x 1 le_rfl, v]⟩

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

noncomputable section
open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex Manifold

variable {f g : PlaneCurve}

lemma RegularlyIsotopic.isotopicToCircle (e : RegularlyIsotopic f g) (r : IsotopicToCircle g) :
    IsotopicToCircle f := by
 obtain ⟨g, p, q, t, e, w⟩ := r; exact ⟨g, p, q, t, e, RegularlyIsotopic.trans ‹RegularlyIsotopic f _› w⟩

theorem polygon_isotopicToCircle (e : HasEarTheorem) (n : ℕ) (i : 3 ≤ n) (c : PeriodicPartition n)
    (p : IsSimplePolygon c f) :
    IsotopicToCircle f := by
 induction n generalizing f with
 | zero => omega
 | succ n ih =>
   rcases le_or_gt n 2 with r|r
   · obtain rfl:n=2:=by omega
     exact Triangles.triangle_isotopicToCircle f c p
   obtain ⟨k, Q⟩ := e c f p (by omega)
   obtain ⟨d, g, a, w⟩ := remove_ear c f p (by omega) k Q
   exact a.isotopicToCircle (ih (by omega) d w)

include f in

lemma schoenflies_of_approximation (p : IsJordanCurve f) (c : ContDiff ℝ ∞ f)
    (d : ∀t, deriv f t ≠ 0) (e : HasEarTheorem) (A : HasPolygonalApproximation) :
   ∃ m : PlaneDiffeomorph, IsotopicToIdIn m univ ∧ m '' range f = sphere (0 : ℂ) 1 := by
 obtain ⟨n, u, g, h, r, t⟩ := A f p c d
 obtain ⟨G, T, H, k, a, v⟩ := r.isotopicToCircle (polygon_isotopicToCircle e n h u t)
 obtain ⟨m, M, F⟩ := exists_ambient_isotopy v c H
 refine ⟨m, M, ?_⟩
 rw [← a, ←range_comp]; exact congrArg range (funext F)

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped _root_.Topology ContDiff
noncomputable section

theorem schoenflies (f : PlaneCurve) (u : IsJordanCurve f) (c : ContDiff ℝ ∞ f)
    (p : ∀x, deriv f x ≠ 0) :
    ∃ m : PlaneDiffeomorph, IsotopicToIdIn m univ ∧ (m '' range f = sphere (0 : ℂ) 1) :=
      schoenflies_of_approximation u c p exists_ear
      PolygonalApproximation.exists_polygonal_approximation

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex Manifold
noncomputable section

namespace SmoothCurves
variable {f g : PlaneCurve}

structure IsRegularJordanCurve (f : PlaneCurve) : Prop extends IsJordanCurve f where
 smooth : ContDiff ℝ ∞ f
 deriv_ne_zero : ∀x, deriv f x ≠ 0

abbrev PlaneChart := Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ

open OpenPartialHomeomorph (univUnitBall)
open OAI.Geometry.Manifold.PartialDiffeomorph

lemma regular_comp (k : PlaneChart) (p : IsRegularJordanCurve f) (h : ∀x, f x ∈ k.source) :
    IsRegularJordanCurve (k ∘ f) := by
  have l : ContDiff ℝ ∞ (k ∘ f) :=
    contDiff_iff_contDiffAt.mpr (fun i => (k.contMDiffAt (h i)).contDiffAt.comp i
        (p.smooth.contDiffAt))
  refine ⟨ { period x := by simp only [comp_apply, p.period x], cont := l.continuous, injective_mod_period x y u v e := p.injective_mod_period _ _ u v (k.injOn_source (h x) (h y) e)}, l, fun x w => ?_⟩
  have s := (l.differentiable (by simp)).differentiableAt (x := x)
  have D := (k.symm.contMDiffAt (k.mem_target (h x))).contDiffAt.differentiableAt (by simp)
  have hx := (D.hasFDerivAt.comp_hasDerivAt x s.hasDerivAt)
  apply p.deriv_ne_zero x
  rw [show f = k.symm ∘ ((k : ℂ→ℂ) ∘ f) from funext fun i => (k.symm_apply_apply (h i)).symm,
      hx.deriv, w, map_zero]

end SmoothCurves

end

end OAI.Topology.Schoenflies

end

section

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology _root_.Manifold
open scoped ContDiff

noncomputable section

structure SmoothStructure (X : Type) [TopologicalSpace X] (n : ℕ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ E = n
  H : Type
  [top : TopologicalSpace H]
  I : ModelWithCorners ℝ E H
  [boundaryless : I.Boundaryless]
  [charts : ChartedSpace H X]
  [smooth : IsManifold I ∞ X]
instance {X : Type} [TopologicalSpace X] {n : ℕ} (S : SmoothStructure X n) : NormedAddCommGroup S.E := S.normed
instance {X : Type} [TopologicalSpace X] {n : ℕ} (S : SmoothStructure X n) : NormedSpace ℝ S.E := S.normedSpace
instance {X : Type} [TopologicalSpace X] {n : ℕ} (S : SmoothStructure X n) : FiniteDimensional ℝ S.E := S.finite
instance {X : Type} [TopologicalSpace X] {n : ℕ} (S : SmoothStructure X n) : TopologicalSpace S.H := S.top
instance {X : Type} [TopologicalSpace X] {n : ℕ} (S : SmoothStructure X n) : S.I.Boundaryless := S.boundaryless
instance {X : Type} [TopologicalSpace X] {n : ℕ} (S : SmoothStructure X n) : ChartedSpace S.H X := S.charts
instance {X : Type} [TopologicalSpace X] {n : ℕ} (S : SmoothStructure X n) : IsManifold S.I ∞ X := S.smooth

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
variable {n m d : ℕ} (S : SmoothStructure X n)
namespace SmoothStructure

abbrev prod (T : SmoothStructure Y m) : SmoothStructure (X × Y) (n+m) where
  E := S.E × T.E
  dim := by rw [Module.finrank_prod,S.dim,T.dim]
  H := ModelProd S.H T.H
  I := S.I.prod T.I

def restrict (U : Opens X) : SmoothStructure U n where
  E := S.E
  dim := S.dim
  H := S.H
  I := S.I

abbrev self (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = d) : SmoothStructure E d where
  E := E
  dim := h
  H := E
  I := modelWithCornersSelf ℝ E

def toModel : Diffeomorph S.I (modelWithCornersSelf ℝ S.E) S.H S.E ∞ where
  toEquiv := S.I.toHomeomorph
  contMDiff_toFun := ModelWithCorners.contMDiff S.I
  contMDiff_invFun := by
    change ContMDiff (modelWithCornersSelf ℝ S.E) S.I ∞ S.I.symm
    rw [← contMDiffOn_univ]
    rw [← ModelWithCorners.Boundaryless.range_eq_univ (I := S.I)]
    exact S.I.contMDiffOn_symm

def toEuclidean : Diffeomorph S.I (modelWithCornersSelf ℝ (Euclidean n)) S.H (Euclidean n) ∞ :=
  S.toModel.trans ((ContinuousLinearEquiv.ofFinrankEq (S.dim.trans (finrank_euclideanSpace_fin
          (n := n) (𝕜 := ℝ)).symm)).toDiffeomorph)

instance : Nonempty S.H := ⟨S.I.symm 0⟩

abbrev SmoothMap (T : SmoothStructure Y d) (f : X → Y) := ContMDiff S.I T.I ∞ f

abbrev LocalDiffeo (T : SmoothStructure Y d) (f : X → Y) := IsLocalDiffeomorph S.I T.I ∞ f

abbrev LocalDiffeoAt (T : SmoothStructure Y d) (f : X → Y) (p : X) :=
  IsLocalDiffeomorphAt S.I T.I ∞ f p

abbrev PartialDiffeo (T : SmoothStructure Y d) := PartialDiffeomorph S.I T.I X Y ∞

abbrev Diffeo (T : SmoothStructure Y d) := Diffeomorph S.I T.I X Y ∞

lemma id_local : S.LocalDiffeo S id := (Diffeomorph.refl ..).isLocalDiffeomorph

end SmoothStructure

structure OpenManifold (n : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  atlas : SmoothStructure X n

instance {n : ℕ} (M : OpenManifold n) : TopologicalSpace M.X := M.top
namespace OpenManifold

abbrev prod (A : OpenManifold n) (B : OpenManifold m) : OpenManifold (n+m) :=
  ⟨A.X × B.X, A.atlas.prod B.atlas⟩

abbrev self (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = d) : OpenManifold d := ⟨E, SmoothStructure.self E h⟩

end OpenManifold

end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing.SmoothStructure

open Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff Filter

variable {X Y X' Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] [TopologicalSpace Z] {a b c d e : ℕ}
variable {A : SmoothStructure X a} {B : SmoothStructure Y b} {C : SmoothStructure Z c}
  {A' : SmoothStructure X' d} {B' : SmoothStructure Y' e}
  {f : X → Y} {x : X}
noncomputable section

def restrictPartial (w : A.PartialDiffeo B) (U : Set X) (h : IsOpen U) : A.PartialDiffeo B where
  __ := w.toOpenPartialHomeomorph.restrOpen U h
  contMDiffOn_toFun := w.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := w.symm.contMDiffOn.mono inter_subset_left

theorem LocalDiffeoAt.congr_of_eventuallyEq (p : A.LocalDiffeoAt B f x) {f' : X → Y}
    (h : f =ᶠ[𝓝 x] f') :
    A.LocalDiffeoAt B f' x := by
  obtain ⟨arc, hx, W⟩ := p
  obtain ⟨U, sg, u, Hu⟩ := mem_nhds_iff.mp h
  refine ⟨restrictPartial arc U u, ⟨hx, Hu⟩, fun z hz => ?_⟩
  exact (show f z = f' z from sg hz.2).symm.trans (W hz.1)

lemma LocalDiffeoAt.comp (L : A.LocalDiffeoAt B f x) {g : Y → Z} (h : B.LocalDiffeoAt C g (f x)) :
    A.LocalDiffeoAt C (g ∘ f) x :=
  IsLocalDiffeomorphAt.comp _ _ L h

lemma LocalDiffeo.comp (L : A.LocalDiffeo B f) {g : Y → Z} (h : B.LocalDiffeo C g) :
    A.LocalDiffeo C (g ∘ f) :=
  fun x => LocalDiffeoAt.comp (L x) (h _)

lemma localDiffeoAt_of_partial (w : A.PartialDiffeo B) {x} (h : x ∈ w.source) :
    A.LocalDiffeoAt B w x :=
  ⟨w, h, fun _ _ => rfl⟩

theorem LocalDiffeoAt.cancel_right (L : A.LocalDiffeoAt B f x) {g : Y → Z}
    (h : A.LocalDiffeoAt C (g ∘ f) x) :
    B.LocalDiffeoAt C g (f x) := by
  let q := IsLocalDiffeomorphAt.localInverse L
  have hfx : f x ∈ q.source := IsLocalDiffeomorphAt.localInverse_mem_source L
  have hx : q (f x) = x :=
    IsLocalDiffeomorphAt.localInverse_left_inv L (IsLocalDiffeomorphAt.localInverse_mem_target L)
  refine LocalDiffeoAt.congr_of_eventuallyEq (LocalDiffeoAt.comp (localDiffeoAt_of_partial q hfx)
      (show A.LocalDiffeoAt C (g ∘ f) (q (f x)) from hx.symm ▸ h)) ?_
  filter_upwards [q.open_source.mem_nhds hfx] with y hy
  exact congrArg g (IsLocalDiffeomorphAt.localInverse_right_inv L hy)

lemma localDiffeoAt_inclusion (u : Opens X) :
    (A.restrict u).LocalDiffeo A (Subtype.val : u → X) := by
  intro p
  let f := u.openPartialHomeomorphSubtypeCoe ⟨p⟩
  have k : ContMDiffOn A.I A.I ∞ f.symm f.target := by
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff u _ _ _).mp
      ((show ContMDiffWithinAt A.I A.I ∞ id f.target x from contMDiffWithinAt_id).congr
        (show EqOn _ _ _ from fun _ h => f.right_inv h) (f.right_inv hx))
  let w : (A.restrict u).PartialDiffeo A :=
    { __ := f
      contMDiffOn_toFun := (show ContMDiff A.I A.I ∞ (Subtype.val : u → X) from contMDiff_subtype_val).contMDiffOn
      contMDiffOn_invFun := k }
  exact ⟨w, mem_univ _, fun _ _ => rfl⟩

theorem contMDiffAt_cancel_left {g : Y → Z} (L : B.LocalDiffeoAt C g (f x))
    (I : Function.Injective g)
    (h : ContMDiffAt A.I C.I ∞ (g ∘ f) x) : ContMDiffAt A.I B.I ∞ f x := by
  let q := IsLocalDiffeomorphAt.localInverse L
  have hx : g (f x) ∈ q.source := IsLocalDiffeomorphAt.localInverse_mem_source L
  refine ((IsLocalDiffeomorphAt.contMDiffAt (localDiffeoAt_of_partial q hx)).comp x
      h).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt (q.open_source.mem_nhds hx)] with y hy
  exact I (IsLocalDiffeomorphAt.localInverse_right_inv L hy).symm

theorem LocalDiffeoAt.of_smooth_inverse {w : OpenPartialHomeomorph X Y} (hx : x ∈ w.source)
    (hd : ContMDiffOn A.I B.I ∞ w w.source) (hk : ContMDiffOn B.I A.I ∞ w.symm w.target) :
    A.LocalDiffeoAt B w x :=
  ⟨{ __ := w, contMDiffOn_toFun := hd, contMDiffOn_invFun := hk }, hx, fun _ _ => rfl⟩

def prodPartial (u : A.PartialDiffeo B) (v : A'.PartialDiffeo B') :
    (A.prod A').PartialDiffeo (B.prod B') where
  __ := u.toOpenPartialHomeomorph.prod v.toOpenPartialHomeomorph
  contMDiffOn_toFun := u.contMDiffOn.prodMap v.contMDiffOn
  contMDiffOn_invFun := u.symm.contMDiffOn.prodMap v.symm.contMDiffOn

lemma LocalDiffeoAt.prod {g : X' → Y'} {z} (L : A.LocalDiffeoAt B f x)
    (K : A'.LocalDiffeoAt B' g z) :
    (A.prod A').LocalDiffeoAt (B.prod B') (Prod.map f g) (x, z) := by
  obtain ⟨u, X, hu⟩ := L; obtain ⟨v, Z, hv⟩ := K
  exact ⟨prodPartial u v, ⟨X, Z⟩, fun _ h => Prod.ext (hu h.1) (hv h.2)⟩

end

end OAI.Geometry.Manifold.Gluing.SmoothStructure

namespace OAI.Geometry.Manifold.Gluing

open Function Set Filter _root_.Topology TopologicalSpace _root_.Manifold OpenPartialHomeomorph
open scoped ContDiff
variable {n m d : ℕ}
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
noncomputable section

abbrev euclidean (n : ℕ) :=
  SmoothStructure.self (Euclidean n) (finrank_euclideanSpace_fin (n := n) (𝕜 := ℝ))

lemma SmoothStructure.exists_euclidean_chart (B : SmoothStructure X n) (x : X) :
    ∃ e : B.PartialDiffeo (euclidean n), x ∈ e.source := by
  let φ : PartialDiffeomorph B.I B.I X B.H ∞ := {
    __ := chartAt B.H x
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) }
  exact ⟨φ.trans B.toEuclidean.toPartialDiffeomorph, mem_chart_source B.H x, mem_univ _⟩

end

end OAI.Geometry.Manifold.Gluing
namespace OAI.Geometry.Manifold.Gluing

open Set Metric Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped _root_.Topology ContDiff _root_.Manifold

noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ} {B : SmoothStructure X n}
  {A : SmoothStructure Y m} {x : X}

private lemma localDiffeoAt_euclidean {g : Euclidean n → Euclidean m} {x}
    (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z) (r : (fderiv ℝ g x).IsInvertible) :
      (euclidean n).LocalDiffeoAt (euclidean m) g x := by
 have W := h.self_of_nhds
 obtain ⟨e, j⟩ := r
 let H : HasFDerivAt g (e : (Euclidean n)→L[ℝ](Euclidean m)) x :=
   j ▸ ((W.differentiableAt (by simp)).hasFDerivAt)
 let f := W.toOpenPartialHomeomorph g H (by decide)
 have idM : x ∈ f.source := W.mem_toOpenPartialHomeomorph_source H (by decide)
 have k : ∀ᶠ z in 𝓝 x, (fderiv ℝ g z).IsInvertible :=
   (W.continuousAt_fderiv (by decide)).eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, j⟩)
 obtain ⟨u, Q, o, l⟩ := _root_.mem_nhds_iff.mp (inter_mem h k)
 let F := f.restrOpen u o
 have E (y : Euclidean n) : F y = g y := rfl
 apply (SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
     (SmoothStructure.LocalDiffeoAt.of_smooth_inverse (w := F) (A := euclidean n) (B := euclidean m)
       ⟨idM, l⟩ ?_ ?_) (Eventually.of_forall E))
 · intro z s; exact (show ContDiffAt ℝ ∞ g z from (Q s.2).1).contMDiffAt.contMDiffWithinAt
 intro z s
 have p := F.map_target s
 have S : F.symm z ∈ u := p.2
 obtain ⟨e, h⟩ := (Q S).2
 have L : ContDiffAt ℝ ∞ g (F.symm z) := (Q S).1
 have y : HasFDerivAt g (e : Euclidean n →L[ℝ] Euclidean m) (F.symm z) :=
   h ▸ (L.differentiableAt (by simp)).hasFDerivAt
 exact ((F.contDiffAt_symm s (show HasFDerivAt (F : Euclidean n→ Euclidean m) _ _ from y)
       (show ContDiffAt ℝ ∞ (F : Euclidean n→Euclidean m) _ from L)).contMDiffAt).contMDiffWithinAt

namespace SmoothStructure

private lemma LocalDiffeoAt.mfderiv_isInvertible {A : SmoothStructure X n} {B : SmoothStructure Y m}
    {g : X→Y} {x} (h : A.LocalDiffeoAt B g x) :
    (mfderiv A.I B.I g x).IsInvertible := by
 refine ⟨h.mfderivToContinuousLinearEquiv (by simp), rfl⟩

variable {g : X→Y}

lemma localDiffeoAt_of_mfderiv (h : ∀ᶠ y in 𝓝 x, ContMDiffAt B.I A.I ∞ g y)
    (J : (mfderiv B.I A.I g x).IsInvertible) : B.LocalDiffeoAt A g x := by
 obtain ⟨c, u⟩ := B.exists_euclidean_chart x
 obtain ⟨d, v⟩ := A.exists_euclidean_chart (g x)
 let f : Euclidean n → Euclidean m := d ∘ (g ∘ c.symm)
 have w : c x ∈ c.symm.source := c.map_source u
 have l : c.symm (c x) = x := c.left_inv u
 have C := localDiffeoAt_of_partial c.symm w
 have D := localDiffeoAt_of_partial d v
 have N : ∀ᶠ y in 𝓝 (c x), ContMDiffAt (euclidean n).I (euclidean m).I ∞ f y := by
   have L := C.contMDiffAt.continuousAt
   have K1 := h.self_of_nhds.continuousAt
   have K : ContinuousAt (g ∘ c.symm) (c x) :=
     ContinuousAt.comp (show ContinuousAt g (c.symm (c x)) from by rwa[l]) L

   filter_upwards [c.symm.open_source.mem_nhds w, L.eventually
       (p := fun y => ContMDiffAt B.I A.I ∞ g y)
     (by simpa only [l] using h), K.preimage_mem_nhds (d.open_source.mem_nhds
      (x:= (g ∘ c.symm) (c x)) (by change g (c.symm (c x)) ∈ _; rwa[l]))] with y y0 H H'
   exact ((localDiffeoAt_of_partial d H').contMDiffAt).comp y
     (H.comp y (localDiffeoAt_of_partial c.symm y0).contMDiffAt)
 have D1 : A.LocalDiffeoAt (euclidean m) d ((g ∘ c.symm) (c x)) := by change _root_.IsLocalDiffeomorphAt A.I _ _ d (g (c.symm _)); rw[l]; exact D
 have HH : ContMDiffAt B.I A.I ∞ g (c.symm (c x)) := by rw[l]; exact h.self_of_nhds
 let a1 := HH.mdifferentiableAt (by simp)
 have j1 : (mfderiv B.I A.I g (c.symm (c x))).IsInvertible := by rwa[l]
 have P : (euclidean n).LocalDiffeoAt (euclidean m) f (c x) := localDiffeoAt_euclidean (by
   filter_upwards [N] with y q using q.contDiffAt) (by
     rw (transparency := .default) [← mfderiv_eq_fderiv]
     change (mfderiv (euclidean n).I (euclidean m).I (⇑d ∘ _) _).IsInvertible
     rw (transparency:=.default) [mfderiv_comp _ (D1.mdifferentiableAt (by simp)) (a1.comp _ (C.mdifferentiableAt (by simp))),mfderiv_comp (I:= (euclidean n).I) _ a1 (C.mdifferentiableAt (by simp))]; exact ContinuousLinearMap.IsInvertible.comp (M := Euclidean n) (M₂ := A.E) (M₃ := Euclidean m) D1.mfderiv_isInvertible (ContinuousLinearMap.IsInvertible.comp (M := Euclidean n) (M₂ := B.E) (M₃ := A.E) j1 C.mfderiv_isInvertible))

 have wdc : f (c x) ∈ d.symm.source := by change d (g (c.symm _)) ∈ _; rw [l]; exact d.map_source v
 refine LocalDiffeoAt.congr_of_eventuallyEq (LocalDiffeoAt.comp (LocalDiffeoAt.comp
       (localDiffeoAt_of_partial c u) P) (localDiffeoAt_of_partial d.symm wdc)) ?_
 filter_upwards [c.open_source.mem_nhds u, h.self_of_nhds.continuousAt
     (d.open_source.mem_nhds v)] with y y1 y2
 change d.symm (d (g (c.symm (c y)))) = _; rw (transparency := .default) [c.left_inv y1, d.left_inv y2]

end SmoothStructure

end

end OAI.Geometry.Manifold.Gluing

end

section
namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Function _root_.Manifold
open scoped ContDiff
noncomputable section

abbrev realLine : SmoothStructure ℝ 1 := SmoothStructure.self ℝ (Module.finrank_self ℝ)

abbrev openInterval (s t : ℝ) : Opens ℝ := ⟨Ioo s t, isOpen_Ioo⟩

abbrev intervalAtlas (s t : ℝ) := realLine.restrict (openInterval s t)
theorem localDiffeo_val (s t) :
    (intervalAtlas s t).LocalDiffeo realLine (Subtype.val : Ioo s t → ℝ) :=
  SmoothStructure.localDiffeoAt_inclusion (openInterval s t)
end
end OAI.Geometry.Manifold.Gluing
end

section
namespace OAI.Geometry.Manifold.Gluing

open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section

def affine (a b : ℝ) (h : a ≠ 0) : realLine.Diffeo realLine where
  toFun x := a*x+b
  invFun y := (y-b)/a
  left_inv x := by dsimp; field_simp; ring
  right_inv x := by dsimp; field_simp; ring
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun x : ℝ => a*x+b) from by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun x : ℝ => (x-b)/a) from by fun_prop).contMDiff

lemma localDiffeo_affine (a b : ℝ) (h : a ≠ 0) :
    realLine.LocalDiffeo realLine (fun x : ℝ => a*x+b) :=
  (affine a b h).isLocalDiffeomorph

end
end OAI.Geometry.Manifold.Gluing
end

section
namespace OAI.Geometry.Manifold.Surface

open Set Filter Function TopologicalSpace _root_.Topology _root_.Manifold
open Gluing
open scoped ContDiff
noncomputable section

abbrev circleStructure : SmoothStructure Circle 1 := {
 E := Euclidean 1
 dim := finrank_euclideanSpace_fin
 H := Euclidean 1
 I := modelWithCornersSelf ℝ (Euclidean 1) }

abbrev smoothCircle : OpenManifold 1 := ⟨Circle, circleStructure⟩

abbrev planeStructure : SmoothStructure ℂ 2 := SmoothStructure.self ℂ Complex.finrank_real_complex

lemma smooth_circle_inclusion : circleStructure.SmoothMap planeStructure ((↑) : Circle → ℂ) := by

  have := finrank_real_complex_fact'
  exact contMDiff_coe_sphere (E := ℂ)

lemma smooth_of_circle_coe {M : Type} [TopologicalSpace M] {n : ℕ} (B : SmoothStructure M n)
    (f : M → Circle)
    (d : B.SmoothMap planeStructure (fun x => (f x : ℂ))) : B.SmoothMap circleStructure f := by
  have := finrank_real_complex_fact'
  exact ContMDiff.codRestrict_sphere (E := ℂ) (I := B.I) (show ContMDiff B.I
      (modelWithCornersSelf ℝ ℂ) ∞ (fun x => (f x : ℂ)) from d) (fun x => (f x).2)

end

end OAI.Geometry.Manifold.Surface
namespace OAI.Geometry.Manifold.Surface

open Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open Gluing Real
open scoped ContDiff
noncomputable section

def rotation (x : Circle) : circleStructure.Diffeo circleStructure where
  toFun y := x*y
  invFun y := x⁻¹ * y
  left_inv _ := inv_mul_cancel_left _ _
  right_inv _ := mul_inv_cancel_left _ _
  contMDiff_toFun := (contMDiff_const (c := x)).mul contMDiff_id
  contMDiff_invFun := (contMDiff_const (c := x⁻¹)).mul contMDiff_id

def reflection : circleStructure.Diffeo circleStructure where
  toFun y := y⁻¹
  invFun y := y⁻¹
  left_inv _ := inv_inv _
  right_inv _ := inv_inv _
  contMDiff_toFun := contMDiff_inv circleStructure.I ∞
  contMDiff_invFun := contMDiff_inv circleStructure.I ∞

def slitCircle : Opens Circle := ⟨((fun x : Circle => (x : ℂ)) ⁻¹' Complex.slitPlane),
  Complex.isOpen_slitPlane.preimage (ContMDiff.continuous smooth_circle_inclusion)⟩

abbrev argumentInterval := openInterval (-π) π

def argument (x : Circle) := Complex.arg (x : ℂ)

lemma argument_exp (x : argumentInterval) : argument (Circle.exp x) = x :=
  Circle.arg_exp x.2.1 x.2.2.le

lemma argument_mem_interval (x : slitCircle) : argument x ∈ argumentInterval :=
  ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi x.2)⟩

lemma exp_mem_slitCircle (x : argumentInterval) : Circle.exp x ∈ slitCircle :=
  Complex.mem_slitPlane_iff_arg.2 ⟨fun h => x.2.2.ne ((argument_exp x).symm.trans h),
      Circle.coe_ne_zero _⟩

lemma contDiffAt_arg {z : ℂ} (h : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  rw [show Complex.arg = Complex.im ∘ Complex.log from funext fun x => (Complex.log_im x).symm]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log h).restrict_scalars ℝ)

def argumentChart : (intervalAtlas (-π) π).Diffeo (circleStructure.restrict slitCircle) where
  toFun x := ⟨Circle.exp x, exp_mem_slitCircle x⟩
  invFun x := ⟨argument x, argument_mem_interval x⟩
  left_inv x := Subtype.ext (argument_exp x)
  right_inv x := Subtype.ext (Circle.exp_arg _)
  contMDiff_toFun := by
    intro x
    refine SmoothStructure.contMDiffAt_cancel_left (SmoothStructure.localDiffeoAt_inclusion
        (A := circleStructure) slitCircle _) (Subtype.val_injective) ?_
    exact (contMDiff_circleExp (m:=∞) x.val).comp x (IsLocalDiffeomorphAt.contMDiffAt
        (localDiffeo_val (-π) π x))
  contMDiff_invFun := by
    intro x
    refine SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val (-π) π _) Subtype.val_injective
      ?_
    have h := ContMDiffAt.comp (f := Subtype.val) x (smooth_circle_inclusion (show Circle from x.1))
      (IsLocalDiffeomorphAt.contMDiffAt (SmoothStructure.localDiffeoAt_inclusion (A := circleStructure) slitCircle x))

    exact (show ContMDiffAt (circleStructure.restrict slitCircle).I realLine.I ∞
        (fun x : slitCircle => Complex.arg (x.val : ℂ)) x from (contDiffAt_arg (show (x.val : ℂ) ∈
            Complex.slitPlane from x.2)).contMDiffAt.comp x h)

def expOnInterval (x : argumentInterval) := Circle.exp x.val

lemma isLocalDiffeomorph_expOnInterval :
    (intervalAtlas (-π) π).LocalDiffeo circleStructure expOnInterval :=
  SmoothStructure.LocalDiffeo.comp argumentChart.isLocalDiffeomorph
    (SmoothStructure.localDiffeoAt_inclusion (A := circleStructure) slitCircle)

lemma isLocalDiffeomorphAt_exp_of_mem_interval (x : ℝ) (h : x ∈ argumentInterval) :
    realLine.LocalDiffeoAt circleStructure Circle.exp x :=
  SmoothStructure.LocalDiffeoAt.cancel_right (localDiffeo_val (-π) π (Subtype.mk x h))
    (isLocalDiffeomorph_expOnInterval ⟨x, h⟩)

lemma isLocalDiffeomorph_circle_exp : realLine.LocalDiffeo circleStructure Circle.exp := by
  intro x
  let tr := affine 1 (-x) one_ne_zero
  have H (y) : Circle.exp y = rotation (Circle.exp x) (Circle.exp (tr y)) := by
    change _ = Circle.exp x * Circle.exp (1*y + -x)
    rw [← Circle.exp_add]; ring_nf
  have K : tr x = 0 := by change (_*_:ℝ) + _ = _; ring
  have Z : realLine.LocalDiffeoAt circleStructure Circle.exp (tr x) := isLocalDiffeomorphAt_exp_of_mem_interval _ (by rw [K]; exact (show _ ∈ Ioo _ _ from ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩))
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (SmoothStructure.LocalDiffeoAt.comp (tr.isLocalDiffeomorph x) (SmoothStructure.LocalDiffeoAt.comp Z ((rotation (Circle.exp x)).isLocalDiffeomorph (Circle.exp (tr x))))) (Eventually.of_forall fun t => ?_); exact (H t).symm

end

end OAI.Geometry.Manifold.Surface
end

section

namespace OAI.Geometry.Manifold.Sard

open Function Set Filter MeasureTheory Measure
open scoped _root_.Topology NNReal ENNReal ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private lemma smoothOrder_add_le (i : ℕ) : (∞ : WithTop ℕ∞) + ↑i ≤ (∞ : WithTop ℕ∞) := by
 change (↑(⊤:ℕ∞) : WithTop ℕ∞) + ↑(i : ℕ∞) ≤ _; rw[←WithTop.coe_add]; exact_mod_cast (le_top)

def flatLocus (f : E→F) (n : ℕ) := {x | ∀ i, i ≤ n → (iteratedFDeriv ℝ) (i+1) f x=0}

lemma derivative_bound_of_flat {f : E→F} {x y} {Q : Set E} (q : Convex ℝ Q)
    (h : ∀ x ∈ Q, ContDiffAt ℝ ∞ f x) (nx : x ∈ Q) {N : ℕ} (K : ℝ≥0)
    (k : ∀ v ∈ Q, ‖(iteratedFDeriv ℝ) N f v‖ ≤ K) (m : x ∈ flatLocus f N)
    (n i : ℕ) (v : i+n+1 = N) (ny : y ∈ Q) :
    ‖(iteratedFDeriv ℝ) i f y - (iteratedFDeriv ℝ) i f x‖ ≤ K * ‖y - x‖^(n+1) := by
   induction n generalizing i y with
   | zero =>
     have e := q.norm_image_sub_le_of_norm_fderiv_le
       (f := (iteratedFDeriv ℝ) i f) (C := (K : ℝ)) (fun z p => ((h z p).iteratedFDeriv_right (m:=∞) (i := i) (smoothOrder_add_le i)).differentiableAt (by simp))
       (fun z p => by rw [norm_fderiv_iteratedFDeriv]; rw[show i+1 = N by omega]; exact k z p)
       nx ny
     simpa using e
   | succ n ih =>
     let S := segment ℝ x y
     have a : S ⊆ Q := q.segment_subset nx ny
     have U (z) (p : z ∈ S) : ‖fderiv ℝ ((iteratedFDeriv ℝ) i f) z‖ ≤ (K : ℝ)*‖y-x‖^(n+1) := by
       calc
        _ = ‖(iteratedFDeriv ℝ) (i+1) f z‖ := norm_fderiv_iteratedFDeriv
        _ = ‖(iteratedFDeriv ℝ) (i+1) f z-(iteratedFDeriv ℝ) (i+1) f x‖ := by rw[m i (by omega),sub_zero]
        _ ≤ K * ‖z-x‖^(n+1) := ih (i+1) (by omega) (a p)
        _ ≤ _ := by gcongr; exact norm_sub_le_of_mem_segment p
     calc
      _ ≤ ((K : ℝ)*‖y-x‖^(n+1))* ‖y-x‖ := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z p => ((h z (a p)).iteratedFDeriv_right (m:=∞) (i := i) (smoothOrder_add_le i)).differentiableAt (by simp)) U (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      _ = _ := by ring

private lemma holderOn_flatLocus {f : E→F} {Q} {N : ℕ} (q : Convex ℝ Q)
    (h : ∀ x ∈ Q, ContDiffAt ℝ ∞ f x) (K : ℝ≥0)
    (k : ∀ v ∈ Q, ‖(iteratedFDeriv ℝ) (N+1) f v‖ ≤ K) : HolderOnWith K (N+1) f (Q ∩ flatLocus f (N+1)) := by
 intro x hx y hy
 have B := derivative_bound_of_flat q h hy.1 K k hy.2 N 0 (by omega) hx.1
 have C : dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (N+1) := by
   rw [iteratedFDeriv_zero_eq_comp] at B; simpa only [Function.comp_apply, ← map_sub, dist_eq_norm, LinearIsometryEquiv.norm_map, Nat.zero_add]  using B
 have D : nndist (f x) (f y) ≤ K * nndist x y ^ (N+1) := by exact_mod_cast C
 change edist _ _ ≤ (K : ℝ≥0∞) * edist x y ^ ((↑((_ : ℝ≥0)+1) : ℝ))
 simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
 rw[← Nat.cast_one (R := ℝ), ← Nat.cast_add, ENNReal.rpow_natCast, edist_nndist, edist_nndist]
 exact_mod_cast D

variable [FiniteDimensional ℝ E]
open Metric

lemma dimH_image_flatLocus {f : E→F} {U : Set E} (u : IsOpen U) (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (n) :
    dimH (f '' (U∩flatLocus f (n+1))) ≤ (Module.finrank ℝ E : ℝ≥0∞)/(n+1) := by
 let T := U ∩ flatLocus f (n+1)
 have p : dimH T ≤ (Module.finrank ℝ E:ℝ≥0∞) := le_trans (dimH_mono (subset_univ _)) (le_of_eq <| Real.dimH_univ_eq_finrank E)
 suffices dimH (f '' T) ≤ dimH T / ((n+1 : ℝ≥0) : ℝ≥0∞) by
   change dimH _ ≤ _; exact le_trans this (by simp only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_natCast]; gcongr)
 refine dimH_image_le_of_locally_holder_on ?_ ?_
 · positivity
 intro x m
 have K := (h _ m.1).iteratedFDeriv_right (i := n+1) (smoothOrder_add_le _)
 let k : ℝ≥0 := ‖(iteratedFDeriv ℝ) (n+1) f x‖₊+1
 have V : ∀ᶠ y in 𝓝 x, ‖(iteratedFDeriv ℝ) (n+1) f y‖ ≤ k :=
   (K.continuousAt.norm.eventually (gt_mem_nhds (show ‖(iteratedFDeriv ℝ) _ f x‖ < (k : ℝ) by simp[k]))).mono fun _
     h => h.le
 obtain ⟨δ, w, A⟩ := Metric.mem_nhds_iff.mp (V.and (u.mem_nhds m.1))
 refine ⟨k, T∩ball x δ, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ w)), ?_⟩
 refine (holderOn_flatLocus (N := n) (convex_ball x δ) (fun y i => h _ (A i).2) k
     (fun y i => (A i).1)).mono ?_
 exact fun y i => ⟨i.2, i.1.2⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open Module

lemma image_flatLocus_null {f : E→F} [Nontrivial F] {U : Set E} (u : IsOpen U)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (μ : Measure F) [IsAddHaarMeasure μ] :
    μ (f '' (U∩ flatLocus f (finrank ℝ E+1))) = 0 := by
   refine measure_zero_of_dimH_lt (d := (finrank ℝ F : ℝ≥0)) (by simp only [NNReal.coe_natCast]; exact absolutelyContinuous_isAddHaarMeasure _ _) ((dimH_image_flatLocus u h _).trans_lt ?_)
   have p : (1 : ℝ≥0∞) ≤ (finrank ℝ F : ℝ≥0∞) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=F)
   simp only [ENNReal.coe_natCast]; apply lt_of_lt_of_le _ p
   rw[ENNReal.div_lt_iff (Or.inl ?_) (Or.inr ?_), one_mul]
   · exact_mod_cast (Nat.lt_add_one (finrank ℝ E))
   · positivity
   · finiteness

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module ContinuousLinearMap
open scoped ContDiff _root_.Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma exists_smooth_inverse {g : E→F} {x} (c : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (J : Bijective (fderiv ℝ g x)) :
    ∃ f : OpenPartialHomeomorph E F, (f : E→F) = g ∧ x ∈ f.source ∧
    ∀ᶠ y in 𝓝 (g x), ContDiffAt ℝ ∞ (f.symm) y := by
  let := FiniteDimensional.complete ℝ E
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g x) (LinearMap.ker_eq_bot.mpr J.1)
    (LinearMap.range_eq_top.mpr J.2)
  let C := c.self_of_nhds
  let K : HasFDerivAt g L.toContinuousLinearMap x := (C.differentiableAt (by simp)).hasFDerivAt
  let e := C.toOpenPartialHomeomorph g K (by simp)
  have E : x ∈ e.source := C.mem_toOpenPartialHomeomorph_source K (by simp)
  have Z : e x ∈ e.target := e.map_source E
  have w : (e : _→_) = g := rfl
  have a : 𝓝 (e x)=𝓝 (g x) := by rfl
  have k : Tendsto e.symm (𝓝 (g x)) (𝓝 x) := by
    have H := e.continuousAt_symm Z; rw[← a]; simpa [ContinuousAt, e.left_inv E] using H
  refine ⟨e, w, E, ?_⟩
  have H := ContinuousLinearEquiv.nhds L
  have J : ∀ᶠ z in 𝓝 x, (fderiv ℝ g z).IsInvertible :=
    ((C.fderiv_right (m:=∞) (by simp)).continuousAt) H
  filter_upwards [k.eventually J, k.eventually c, e.open_target.mem_nhds Z] with y ⟨R, m⟩ h i
  apply e.contDiffAt_symm (f₀' := R) i
  · rw[w]; exact m.symm ▸ (h.differentiableAt (by simp)).hasFDerivAt
  exact h

abbrev Hyperplane (A : E →L[ℝ] ℝ) := ↥(LinearMap.ker A.toLinearMap)

omit [FiniteDimensional ℝ E] in
lemma surjective_of_ne_zero {A : E →L[ℝ] ℝ} (p : A ≠ 0) : Surjective A := by
  have k : ∃ x, A x≠0 := by by_contra! h; exact p (DFunLike.ext _ _ h)
  obtain ⟨x, h⟩ := k
  intro y; refine ⟨(y/A x)•x, ?_⟩; simp[h]

lemma finrank_hyperplane_add_one {A : E →L[ℝ] ℝ} (p : A ≠ 0) :
    finrank ℝ (Hyperplane A) + 1 = finrank ℝ E := by
 have T := A.toLinearMap.finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr (surjective_of_ne_zero p)] at T
 simpa [add_comm, Hyperplane] using T

lemma finrank_hyperplane_lt {A : E →L[ℝ] ℝ} (p : A ≠ 0) :
    finrank ℝ (Hyperplane A) < finrank ℝ E := by
 have T := finrank_hyperplane_add_one p; omega

lemma exists_split_coordinates (A : E →L[ℝ] ℝ) (p : A ≠ 0) :
    ∃ f : E ≃L[ℝ] ℝ × Hyperplane A, ∀ x, (f x).1 = A x := by
 let K := Hyperplane A
 obtain ⟨p0, j⟩ := LinearMap.exists_extend (LinearMap.id : K →ₗ[ℝ] K)
 let Q := A.toLinearMap.prod p0
 have a := finrank_hyperplane_add_one p
 have r : Bijective Q := by
   suffices J : Injective Q from ⟨J, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw[finrank_prod (M := ℝ)]; simp; change finrank ℝ E = _ + finrank ℝ (Hyperplane A); omega)).mp J⟩
   intro x y h
   let m : K :=
     ⟨x-y, by rw [LinearMap.mem_ker, map_sub, show A.toLinearMap x = A.toLinearMap y from congrArg Prod.fst h, sub_self]⟩
   have w : m = 0 := by
     rw[← LinearMap.id_apply (R := ℝ) m, ← j]
     change p0 (x-y) = _
     rw[map_sub, show p0 x = p0 y from congrArg Prod.snd h, sub_self]
   exact sub_eq_zero.mp (congrArg Subtype.val w)
 exact ⟨(LinearEquiv.ofBijective Q r).toContinuousLinearEquiv, fun _ => rfl⟩

structure SubmersionChart (f : E→ℝ) (x : E) where
 chart : OpenPartialHomeomorph E (ℝ× Hyperplane (fderiv ℝ f x))
 mem_source : x ∈ chart.source
 smooth_near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (chart : E→ℝ× Hyperplane _) y
 smooth_inv_near : ∀ᶠ y in 𝓝 (chart x), ContDiffAt ℝ ∞ (chart.symm : _→_) y
 fst_eq : ∀ y, (chart y).1 = f y

lemma exists_submersionChart {f : E→ℝ} {x} (j : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (p : fderiv ℝ f x ≠ 0) :
    Nonempty (SubmersionChart f x) := by
 obtain ⟨A, W⟩ := exists_split_coordinates (fderiv ℝ f x) p
 let r : E→ℝ× Hyperplane (fderiv ℝ f x) := fun y => (f y, (A y).2)
 have R : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y := j.mono fun y k => k.prodMk (A.contDiff.contDiffAt.snd)
 have e : fderiv ℝ r x = A.toContinuousLinearMap := by
   let P := (ContinuousLinearMap.snd ℝ ℝ (Hyperplane (fderiv ℝ f x))).comp A.toContinuousLinearMap
   have Q : HasFDerivAt P P x := P.hasFDerivAt
   have D := ((j.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk Q).fderiv
   change fderiv ℝ r x = _ at D
   rw [D]; exact DFunLike.ext _ _ (fun y => Prod.ext (W y).symm rfl)
 obtain ⟨g, b, r, u⟩ := exists_smooth_inverse R (show Bijective (fderiv ℝ r x) from e ▸ A.bijective)
 refine ⟨g, r, ?_, ?_, ?_⟩
 · rw [b]; exact R
 · rwa [show g x = _ from congrFun b _]
 exact fun x => congrArg Prod.fst (congrFun b x)

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module MeasureTheory Measure
open scoped ContDiff _root_.Topology
noncomputable section

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable (μ : Measure F) [IsAddHaarMeasure μ]

abbrev criticalLocus (f : E→F) (U : Set E) := U ∩ {x| ¬Surjective (fderiv ℝ f x)}

def NullCriticalValues (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
   [BorelSpace F] : Prop :=
    ∀ (f : E→F) (U : Set E), IsOpen U → (∀ x ∈ U, ContDiffAt ℝ ∞ f x) → ∀ (μ : Measure F)
      [IsAddHaarMeasure μ], μ (f '' criticalLocus f U) = 0

include μ in
omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F]
  [μ.IsAddHaarMeasure] in
lemma image_null_of_locally_null {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    (f : A → F) (S : Set A)
    (h : ∀ x ∈ S, ∃ U∈𝓝 x, μ (f '' (U ∩ S)) = 0) : μ (f '' S) = 0 := by
  choose U p m using fun x : S => h x x.2
  obtain ⟨K, c, r⟩ := countable_cover_nhds (fun x : S => show Subtype.val ⁻¹' (U x) ∈ 𝓝 x from
      continuous_subtype_val.continuousAt (p x))
  have := c.to_subtype
  refine measure_mono_null (t := ⋃ x : K, f '' (U x.1 ∩ S)) ?_ (measure_iUnion_null fun x => m x.1)
  rintro _ ⟨x, g, rfl⟩
  obtain ⟨i, h, k⟩ :=
    mem_iUnion₂.mp (show (⟨x, g⟩ : S) ∈ ⋃ x ∈ K, Subtype.val ⁻¹' U x from r ▸ trivial)
  exact mem_iUnion.mpr ⟨⟨i, h⟩, x, ⟨k, g⟩, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma exists_defining_function (f : E→F) {m x}
    (c : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (p : iteratedFDeriv ℝ (m+1) f x ≠ 0) :
    ∃ φ : E→ℝ, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) ∧ fderiv ℝ φ x ≠ 0 ∧ ∀ s, iteratedFDeriv ℝ m f s =
      0 → φ s = 0 := by
 have d := fderiv_iteratedFDeriv (n := m) (f := f) (𝕜 := ℝ)
 let g := iteratedFDeriv ℝ m f
 have u : fderiv ℝ g x ≠ 0 := by
   unfold g
   rw [d, Function.comp_apply]
   intro k; exact p ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F).map_eq_zero_iff.mp k)
 obtain ⟨q, v⟩ : ∃ v, fderiv ℝ g x v ≠ 0 := by
   by_contra! m; exact u (DFunLike.ext _ _ m)
 obtain ⟨Q, p⟩ := SeparatingDual.exists_eq_one (R := ℝ) v
 have C : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y := by
   apply c.mono
   intro y C; apply C.iteratedFDeriv_right
   change (↑(⊤:ℕ∞) : WithTop ℕ∞)+ ↑(m : ℕ∞) ≤ _; rw [← WithTop.coe_add]; exact_mod_cast (le_top)
 refine ⟨Q ∘ g, C.mono (fun x y => ?_), ?_, ?_⟩
 · exact Q.contDiff.contDiffAt.comp _ y
 · intro j
   have h := Q.hasFDerivAt.comp x ((C.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
   have h : Q (fderiv ℝ g x q) = 0 := by
     exact DFunLike.congr_fun (h.fderiv.symm.trans j) q
   exact one_ne_zero (p.symm.trans h)
 intro s q; change Q (iteratedFDeriv ℝ m f s) = _; rw [q, map_zero]

private lemma image_stratum_null [Nontrivial F] {U : Set E} (o : IsOpen U) (f : E→F)
    (c : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G],
        finrank ℝ G < finrank ℝ E → NullCriticalValues G F) (n : ℕ) :
      μ (f '' (U ∩ (flatLocus f n \ flatLocus f (n+1)))) = 0 := by
 classical
 apply image_null_of_locally_null
 rintro x ⟨p, h, nv⟩
 dsimp [flatLocus] at h nv
 have N : iteratedFDeriv ℝ (n+1+1) f x ≠ 0 := by
   intro v; apply nv; intro i w; rcases w.eq_or_lt with rfl | l
   exact v
   exact h _ (by omega)
 have R := (o.mem_nhds p)
 have S : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := mem_of_superset R fun _ h => c _ h
 obtain ⟨φ, k, j, l⟩ := exists_defining_function f S N
 obtain ⟨B⟩ := exists_submersionChart k j
 let G := Hyperplane (fderiv ℝ φ x)
 let e := B.chart
 let g := fun y : G => e.symm ((0 : ℝ), y)
 have T (v : E) (r : v ∈ flatLocus f n) : (e v).1 = 0 := (B.fst_eq v).trans (l v (r n le_rfl))
 have i : x ∈ e.source := B.mem_source
 let u := (e x).2
 let m : ((0 : ℝ), u) = e x := Prod.ext (T x (show x ∈ flatLocus f n from h)).symm rfl
 have w : g u=x := by change e.symm ((0:ℝ),u) = x; rw[m]; exact e.left_inv i
 have cont : ContinuousAt (fun y : G => ((0 : ℝ), y)) u := continuousAt_const.prodMk continuousAt_id
 have t : Tendsto g (𝓝 u) (𝓝 x) := by
   have D : ContinuousAt g u :=
     ((e.continuousAt_symm (show ((0 : ℝ), u) ∈ e.target from m.symm ▸ e.map_source i)).comp cont)
   exact ((congrArg (fun y : E => Tendsto g (𝓝 u) (𝓝 y)) w).mp D)
 have smooth : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ g y ∧ g y ∈ U := by
   filter_upwards [cont.eventually (show ∀ᶠ w in 𝓝 ((0 : ℝ), u),
         ContDiffAt ℝ ∞ e.symm w from m.symm ▸ B.smooth_inv_near),
       t.eventually (o.eventually_mem p)] with y q r using ⟨q.comp y
       (contDiffAt_const.prodMk contDiffAt_id), r⟩
 obtain ⟨V, a, V', u'⟩ := mem_nhds_iff.mp smooth
 let W := f ∘ g
 have Vh := H G (finrank_hyperplane_lt j) W V V' (fun z k => ((c _ (a k).2).comp _ (a k).1)) μ
 refine ⟨e.source ∩ (fun y : E => (e y).2) ⁻¹' V, inter_mem (e.open_source.mem_nhds i)
     ((e.continuousAt i).snd (V'.mem_nhds u')), measure_mono_null ?_ Vh⟩
 rintro _ ⟨z, ⟨⟨t, k⟩, r⟩, rfl⟩
 have S : g (e z).2 = z := by
   unfold g
   rw [show ((0 : ℝ), (e z).2) = e z from Prod.ext (T z r.2.1).symm rfl, e.left_inv t]
 refine ⟨(e z).2, ⟨k, ?_⟩, congrArg f S⟩
 intro L
 have d : fderiv ℝ f z = 0 :=
   norm_eq_zero.mp (show _ from (norm_iteratedFDeriv_one f).symm.trans
       (norm_eq_zero.mpr (r.2.1 0 (by omega))))
 have w : fderiv ℝ W (e z).2 = 0 := by
   rw [show W = f∘g from rfl, fderiv_comp _ ((c _ (a k).2).differentiableAt (by simp))
       ((a k).1.differentiableAt (by simp))]
   rw [S, d]; simp
 obtain ⟨y, h⟩ := _root_.exists_ne (0 : F)
 obtain ⟨u, v⟩ := L y; rw [w] at v; exact h v.symm

lemma image_rank_zero_null [Nontrivial F] {f : E→F} {U : Set E} (o : IsOpen U)
    (s : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G], finrank ℝ G < finrank ℝ E → NullCriticalValues G F) : μ (f '' (U ∩ {x|fderiv ℝ f x=0}))=0 := by
 suffices V : ∀ n ≤ finrank ℝ E+1, μ (f '' (U ∩ flatLocus f n)) = 0 by
    apply measure_mono_null _ (V 0 (Nat.zero_le _)); apply image_mono
    rintro x ⟨i, p⟩
    refine ⟨i, fun j k => ?_⟩
    rcases Nat.eq_zero_of_le_zero k with rfl
    apply norm_eq_zero.mp
    exact (norm_iteratedFDeriv_one _).trans (norm_eq_zero.mpr p)
 suffices M : ∀ n, μ (f '' (U ∩ flatLocus f (n+1))) = 0 → μ (f '' (U∩ flatLocus f n)) = 0 by
   intro k h
   refine Nat.decreasingInduction' (P := fun i => μ (f '' (U∩ flatLocus f i)) = 0) ?_ h ?_
   · intros; apply M; assumption
   exact image_flatLocus_null o s μ
 intro n m
 apply measure_mono_null _ (measure_union_null (image_stratum_null μ o f s H n) m)
 rintro _ ⟨x, ⟨u, c⟩, rfl⟩
 by_cases y : x ∈ flatLocus f (n+1)
 exact Or.inr ⟨x, ⟨u, y⟩, rfl⟩
 exact Or.inl ⟨x, ⟨u, c, y⟩, rfl⟩

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module MeasureTheory Measure ContinuousLinearMap
open scoped ContDiff _root_.Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
private lemma eventually_surjective_fderiv {f : E → F} {x} (p : ContDiffAt ℝ ∞ f x)
    (h : Surjective (fderiv ℝ f x)) :
   ∀ᶠ y in 𝓝 x, Surjective (fderiv ℝ f y) := by
 obtain ⟨K, j⟩ := (fderiv ℝ f x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
 have A : ContinuousAt (fun y => (fderiv ℝ f y).comp K) x :=
   (((p.fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const).continuousAt)
 have := FiniteDimensional.complete ℝ F
 have R := ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ F)
 have W : ∀ᶠ T in 𝓝 ((fderiv ℝ f x).comp K), T.IsInvertible := j ▸ R
 filter_upwards [A.eventually W] with y ⟨e, k⟩
 have m : Surjective ((fderiv ℝ f y).comp K) := by rw [← k]; exact e.surjective
 exact Surjective.of_comp m

omit [FiniteDimensional ℝ E] in
lemma isCompact_inter_criticalLocus {T U : Set E} (c : IsCompact T) (u : T ⊆ U) {f : E→ F}
    (p : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    IsCompact (T∩ criticalLocus f U) := by
 refine c.of_isClosed_subset ?_ inter_subset_left
 rw[← closure_eq_iff_isClosed]; apply subset_antisymm _ subset_closure
 intro x h
 have a : x ∈ T := closure_minimal inter_subset_left c.isClosed h
 refine ⟨a, u a, fun H => ?_⟩
 have r := (mem_closure_iff_nhds.mp h)
 obtain ⟨y, w, b⟩ := r _ (eventually_surjective_fderiv (p x (u a)) H)
 exact b.2.2 w

open Metric

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma critical_slice {S : Set (ℝ × E)} (o : IsOpen S) (f : ℝ×E→ℝ×F)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (p : ∀ x ∈ S, (f x).1 = x.1)
    (I : ℝ) (x : E) (h : (I, x) ∈ criticalLocus f S) :
    x ∈ criticalLocus (fun y => (f (I, y)).2) (Prod.mk I ⁻¹' S) := by
 let Q := fderiv ℝ f (I, x)
 let y : ℝ×E := (I, x)
 let z := inr ℝ ℝ E
 have r u : (Q u).1 = u.1 := by
   have v : Prod.fst ∘ f =ᶠ[𝓝 (I, x)] Prod.fst :=
     Filter.eventuallyEq_of_mem (o.mem_nhds h.1) (fun x m => p x m)
   exact DFunLike.congr_fun ((show (fst ℝ ℝ F).comp Q =
         fst ℝ ℝ E from (((fst ℝ ℝ F).hasFDerivAt.comp y ((k y h.1).differentiableAt
           (by simp)).hasFDerivAt).fderiv).symm.trans (v.fderiv_eq.trans ((fst ℝ ℝ E).fderiv)))) u
 have l : HasFDerivAt (fun y => (I, y)) z x := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
 have J :=
   ((((snd ℝ ℝ F).hasFDerivAt.comp y ((k y h.1).differentiableAt (by simp)).hasFDerivAt)).comp x
       l).fderiv
 refine ⟨h.1, fun m => h.2 ?_⟩
 rintro ⟨a, b⟩
 obtain ⟨w, c⟩ := m (b-(Q (a, 0)).2)
 refine ⟨(a, 0)+z w, Prod.ext ?_ ?_⟩
 · change (Q _).1 = a; simp[r, z]
 · change (Q (_+_)).2 = _
   rw [map_add, Prod.snd_add]
   change fderiv ℝ ((((snd ℝ ℝ F) : ℝ × F→F) ∘ f) ∘ Prod.mk I) x w = _ at c
   rw[J] at c; change (Q (z w)).2 = _ at c
   rw[c]; simp

variable [MeasurableSpace F] [BorelSpace F]

lemma null_of_preserves_fst
 (H : NullCriticalValues E F)
 {ν : Measure (ℝ×F)} [IsAddHaarMeasure ν] (f : ℝ×E→ℝ×F) (S : Set (ℝ×E)) (o : IsOpen S)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (p : ∀ x ∈ S, (f x).1 = x.1) : ν (f '' criticalLocus f S) =
      0 := by
 classical
 refine image_null_of_locally_null ν f _ (fun x m => ?_)
 let := FiniteDimensional.proper_real E
 obtain ⟨K, j, q, C⟩ := exists_compact_subset o m.1
 replace q := mem_interior_iff_mem_nhds.mp q
 have B := isCompact_inter_criticalLocus j C k
 refine ⟨K, q, ?_⟩
 let T := f '' (K ∩ criticalLocus f S)
 have L : MeasurableSet T :=
   (B.image_of_continuousOn (fun y ℓ => (k y
           (C ℓ.1)).continuousAt.continuousWithinAt)).measurableSet
 let μ : Measure F := addHaar
 suffices R : ((volume : Measure ℝ).prod μ) T = 0 from (absolutelyContinuous_isAddHaarMeasure _ _) R
 rw [ Measure.prod_apply L ]
 refine (lintegral_congr_ae ?_).trans lintegral_zero
 refine Filter.Eventually.of_forall fun I => ?_
 let G (x : E) := (f (I, x)).2
 let U := Prod.mk I ⁻¹' S
 have c : ∀ x ∈ U, ContDiffAt ℝ ∞ G x :=
   fun x g => ((k _ g).comp x (contDiffAt_const.prodMk contDiffAt_id)).snd
 refine measure_mono_null ?_ (H _ U (o.preimage (continuous_const.prodMk continuous_id)) c μ)
 rintro y ⟨⟨z, v⟩, r, r'⟩
 have Z : z = I := (p _ r.2.1).symm.trans (congrArg Prod.fst r')
 subst z; exact ⟨v, critical_slice o f k p I v r.2, congrArg Prod.snd r'⟩

end

end OAI.Geometry.Manifold.Sard

namespace OAI.Geometry.Manifold.Sard

open Set Function Filter Module MeasureTheory Measure ContinuousLinearMap
open scoped ContDiff _root_.Topology
noncomputable section

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable (μ : Measure F) [IsAddHaarMeasure μ]

private lemma image_positive_rank_critical_null (f : E→F) (U : Set E) (o : IsOpen U)
    (s : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (L : Type u) (G : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L]
        [FiniteDimensional ℝ L]
       [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G]
         [BorelSpace G],
      finrank ℝ L < finrank ℝ E → NullCriticalValues L G) : μ (f '' (criticalLocus f U ∩ {x| fderiv ℝ f x ≠ 0}))=0 := by
 apply image_null_of_locally_null
 rintro x ⟨⟨p, k⟩, l⟩
 obtain ⟨q,v⟩ : ∃ q,fderiv ℝ f x q ≠0 := by by_contra! m; exact l (DFunLike.ext _ _ m)
 obtain ⟨A, T⟩ := SeparatingDual.exists_eq_one (R := ℝ) v
 let φ := A ∘ f
 have j : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y :=
   mem_of_superset (o.mem_nhds p) (fun y r => A.contDiff.contDiffAt.comp y (s y r))
 have V : fderiv ℝ φ x ≠ 0 := by
    intro L
    apply (one_ne_zero : (1 : ℝ) ≠ 0)
    exact T ▸ DFunLike.congr_fun ((A.hasFDerivAt.comp x ((s _ p).differentiableAt
            (by simp)).hasFDerivAt).fderiv.symm.trans L) q
 obtain ⟨b⟩ := exists_submersionChart j V
 let K := Hyperplane (fderiv ℝ φ x)
 let G := Hyperplane (A : F →L[ℝ] ℝ)
 obtain ⟨e, r⟩ := exists_split_coordinates A (fun l => (show False from by rw [l] at T; exact zero_ne_one T))

 let : MeasurableSpace (Hyperplane (A : F→L[ℝ]ℝ)) := borel _
 let : BorelSpace (Hyperplane (A : F→L[ℝ]ℝ)) := ⟨rfl⟩
 let m := b.chart
 let g : ℝ×K→ℝ×G := e ∘ f ∘ m.symm
 have Q := m.map_source b.mem_source
 have t : Tendsto m.symm (𝓝 (m x)) (𝓝 x) := by
   simpa [ContinuousAt, m.left_inv b.mem_source] using m.continuousAt_symm Q
 have α : ∀ᶠ v in 𝓝 (m x), v ∈ m.target ∧ m.symm v ∈ U ∧ ContDiffAt ℝ ∞ m.symm v :=
      Filter.Eventually.and (m.open_target.mem_nhds Q) ((t.eventually (o.eventually_mem p)).and b.smooth_inv_near)
 obtain ⟨W, z, Z, d⟩ := mem_nhds_iff.mp α
 have B (v) (k : v ∈ W) : ContDiffAt ℝ ∞ g v :=
   e.contDiff.contDiffAt.comp v ((s _ (z k).2.1).comp v (z k).2.2)
 let ν := Measure.map e μ
 have R : ν (g '' criticalLocus g W) = 0 := by
   apply null_of_preserves_fst (H K (Hyperplane (A : F→L[ℝ]ℝ)) (finrank_hyperplane_lt V)) g W Z B
   intro x k
   change (e (f (m.symm x))).1 = x.1
   rw [r _]; change φ (m.symm x) = _
   rw [← b.fst_eq (m.symm x), show b.chart (m.symm x) = x from m.right_inv (z k).1]
 let Y := m.source ∩ m ⁻¹' W
 have j : Y ∈ 𝓝 x :=
   inter_mem (m.open_source.mem_nhds b.mem_source) ((m.continuousAt b.mem_source) (Z.mem_nhds d))
 refine ⟨Y, j, ?_⟩
 change Measure.map (e.toHomeomorph.toMeasurableEquiv) μ _ = _ at R
 rw [MeasurableEquiv.map_apply] at R
 refine measure_mono_null ?_ R
 rintro _ ⟨y, ⟨⟨t, w⟩, ⟨⟨a, k⟩, q⟩⟩, rfl⟩
 refine ⟨m y, ⟨w, ?_⟩, ?_⟩
 · intro K; apply k
   have μ' : ContDiffAt ℝ ∞ (⇑(m.symm)) (m y) := (z w).2.2
   rintro u
   obtain ⟨l, L⟩ := K (e u)
   have A := (z w).2.1
   have P : HasFDerivAt g _ (m y) :=
     e.toContinuousLinearMap.hasFDerivAt.comp (m y)
       (((s _ A).differentiableAt (by simp)).hasFDerivAt.comp (m y)
         (μ'.differentiableAt (by simp)).hasFDerivAt)
   rw [P.fderiv] at L; simp only [ContinuousLinearMap.comp_apply] at L
   rw [m.left_inv t] at L
   exact ⟨_, e.injective L⟩
 · dsimp[g]; rw[m.left_inv t]

nonrec theorem nullCriticalValues : NullCriticalValues E F := by
 let n := finrank ℝ E
 suffices H :
     ∀ n, ∀ (L : Type u) (G : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L]
       [FiniteDimensional ℝ L] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
       [MeasurableSpace G] [BorelSpace G], finrank ℝ L = n → NullCriticalValues L G from H _ E F rfl
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro L G _ _ _ _ _ _ _ _ r f U o h
   cases subsingleton_or_nontrivial G
   · intro μ m
     have : criticalLocus f U=∅ :=
       Set.eq_empty_iff_forall_notMem.mpr (fun x v => v.2 (fun y => ⟨x-x, Subsingleton.elim _ _⟩))
     simp[this]
   intro μ inst
   have A := image_rank_zero_null μ o h (fun K _ _ _ l => ih _ (l.trans_le (le_of_eq r)) K G rfl)
   have B :=
     image_positive_rank_critical_null μ f U o h (fun K T _ _ _ _ _ _ _ _ l => ih _
         (l.trans_le (le_of_eq r)) K T rfl)
   refine measure_mono_null ?_ (measure_union_null A B)
   rintro _ ⟨x, m, rfl⟩
   by_cases v : fderiv ℝ f x = 0
   exact Or.inl ⟨x, ⟨m.1, v⟩, rfl⟩
   exact Or.inr ⟨x, ⟨m, v⟩, rfl⟩

theorem measure_critical_values_zero (f : E→F) (S : Set E) (o : IsOpen S)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
      μ (f '' (S ∩ {x| ¬ Surjective (fderiv ℝ f x)}))=0 := nullCriticalValues _ S o k μ

end

end OAI.Geometry.Manifold.Sard

end

section

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

abbrev ModelSpace (A : OpenManifold k) := A.atlas.E

abbrev PartialDiffeo (A : OpenManifold k) (B : OpenManifold l) := A.atlas.PartialDiffeo B.atlas

abbrev Diffeo (A : OpenManifold k) (B : OpenManifold l) := A.atlas.Diffeo B.atlas

def LocalDiffeoAt (A : OpenManifold k) (B : OpenManifold l) := A.atlas.LocalDiffeoAt B.atlas

def SmoothAt (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (x : A.X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt A.atlas.I B.atlas.I ∞ f y

def derivAt (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (x : A.X) :
    ModelSpace A →L[ℝ] ModelSpace B := mfderiv A.atlas.I B.atlas.I f x

variable {s : Set A.X} {t : Set B.X} {x : A.X}
  {f : A.X → B.X} {g : B.X → C.X}

theorem smoothAt_of_global (h : A.atlas.SmoothMap B.atlas f) (x) : SmoothAt A B f x :=
  Eventually.of_forall h

lemma smoothAt_id : SmoothAt A A id x := smoothAt_of_global contMDiff_id _

lemma smoothAt_const (c : B.X) : SmoothAt A B (fun _ => c) x := smoothAt_of_global contMDiff_const _

lemma smoothAt_fst {z : A.X × B.X} : SmoothAt (A.prod B) A Prod.fst z :=
  smoothAt_of_global contMDiff_fst _

namespace SmoothAt

theorem atPoint (h : SmoothAt A B f x) : ContMDiffAt A.atlas.I B.atlas.I ∞ f x :=
  mem_of_mem_nhds h

theorem continuous (h : SmoothAt A B f x) : ContinuousAt f x := h.atPoint.continuousAt

theorem diff (h : SmoothAt A B f x) : MDifferentiableAt A.atlas.I B.atlas.I f x :=
  h.atPoint.mdifferentiableAt (by simp)

theorem near (h : SmoothAt A B f x) : ∀ᶠ y in 𝓝 x, SmoothAt A B f y :=
  eventually_eventually_nhds.mpr h

theorem comp (h : SmoothAt B C g (f x)) (p : SmoothAt A B f x) : SmoothAt A C (g ∘ f) x :=
  ((p.continuous.eventually h).and p).mono fun y ⟨hy, py⟩ => hy.comp y py

theorem congr (h : SmoothAt A B f x) {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') :
    SmoothAt A B f' x :=
  (e.symm.eventually_nhds.and h).mono fun _ ⟨a, b⟩ => b.congr_of_eventuallyEq a

theorem pair (h : SmoothAt A B f x) {g : A.X → C.X} (p : SmoothAt A C g x) :
    SmoothAt A (B.prod C) (fun y => (f y, g y)) x :=
  ((show ∀ᶠ _ in _, _ from h).and p).mono fun _ ⟨h, p⟩ => h.prodMk p

theorem fst {p : A.X → B.X × C.X} (h : SmoothAt A (B.prod C) p x) :
    SmoothAt A B (fun y => (p y).1) x :=
  smoothAt_fst.comp h

theorem d_comp (h : SmoothAt B C g (f x)) (p : SmoothAt A B f x) :
    derivAt A C (g ∘ f) x = (derivAt B C g (f x)).comp (derivAt A B f x) :=
  mfderiv_comp x h.diff p.diff

end SmoothAt

theorem d_congr {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') : derivAt A B f x = derivAt A B f' x :=
  e.mfderiv_eq

lemma SmoothAt.d_pair {g : A.X → C.X} (hf : SmoothAt A B f x) (hg : SmoothAt A C g x) :
    derivAt A (B.prod C) (fun y => (f y, g y)) x = (derivAt A B f x).prod (derivAt A C g x) :=
  (hf.diff.hasMFDerivAt.prodMk hg.diff.hasMFDerivAt).mfderiv

namespace SmoothGermWithin

end SmoothGermWithin

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

abbrev R : OpenManifold 1 := OpenManifold.self ℝ (by simp)

lemma smoothAt_self_iff (he : Module.finrank ℝ E = m)
    (hf : Module.finrank ℝ F = n) (f : E → F) (x : E) :
    SmoothAt (.self E he) (.self F hf) f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  eventually_congr (Eventually.of_forall fun _ => contMDiffAt_iff_contDiffAt)

lemma d_self (he : Module.finrank ℝ E = m)
    (hf : Module.finrank ℝ F = n) (f : E → F) (x : E) :
    derivAt (.self E he) (.self F hf) f x = fderiv ℝ f x :=
  mfderiv_eq_fderiv

end

end OAI.Geometry.Skein.FramedFamily
end

section

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

variable {x : A.X} {f : A.X → B.X} {g : B.X → C.X}

lemma localDiffeoAt_partialDiffeo (c : PartialDiffeo A B) (hx : x ∈ c.source) :
    LocalDiffeoAt A B c x :=
  SmoothStructure.localDiffeoAt_of_partial c hx

lemma localDiffeoAt_diffeo (e : Diffeo A B) (x) : LocalDiffeoAt A B e x := e.isLocalDiffeomorph x

lemma localDiffeoAt_id : LocalDiffeoAt A A id x := A.atlas.id_local x

namespace LocalDiffeoAt

lemma near (h : LocalDiffeoAt A B f x) : ∀ᶠ y in 𝓝 x, LocalDiffeoAt A B f y := by
  obtain ⟨c, hx, g⟩ := h
  filter_upwards [c.open_source.mem_nhds hx] with y hy using ⟨c, hy, g⟩

lemma smoothAt (h : LocalDiffeoAt A B f x) : SmoothAt A B f x :=
  h.near.mono fun _ => IsLocalDiffeomorphAt.contMDiffAt

lemma continuous (h : LocalDiffeoAt A B f x) : ContinuousAt f x := h.smoothAt.continuous

lemma comp (h : LocalDiffeoAt B C g (f x)) (p : LocalDiffeoAt A B f x) :
    LocalDiffeoAt A C (g ∘ f) x :=
  SmoothStructure.LocalDiffeoAt.comp p h

lemma prod (h : LocalDiffeoAt A B f x) {g : C.X → D.X} {y : C.X} (p : LocalDiffeoAt C D g y) :
    LocalDiffeoAt (A.prod C) (B.prod D) (Prod.map f g) (x, y) :=
      SmoothStructure.LocalDiffeoAt.prod h p

lemma bij (h : LocalDiffeoAt A B f x) : Bijective (derivAt A B f x) :=
  (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv h (by simp)).bijective

def inv (h : LocalDiffeoAt A B f x) : B.X → A.X :=
  IsLocalDiffeomorphAt.localInverse h

lemma localDiffeoAt_inv (h : LocalDiffeoAt A B f x) : LocalDiffeoAt B A h.inv (f x) :=
  IsLocalDiffeomorphAt.localInverse_isLocalDiffeomorphAt h

lemma left (h : LocalDiffeoAt A B f x) : h.inv ∘ f =ᶠ[𝓝 x] id :=
  IsLocalDiffeomorphAt.localInverse_eventuallyEq_left h

lemma right (h : LocalDiffeoAt A B f x) : f ∘ h.inv =ᶠ[𝓝 (f x)] id :=
  IsLocalDiffeomorphAt.localInverse_eventuallyEq_right h

lemma at_inv (h : LocalDiffeoAt A B f x) : h.inv (f x) = x := h.left.eq_of_nhds

lemma tendsto_inv (h : LocalDiffeoAt A B f x) : Tendsto h.inv (𝓝 (f x)) (𝓝 x) := by
  simpa only [h.at_inv] using h.localDiffeoAt_inv.continuous.tendsto

lemma lift (h : LocalDiffeoAt A B f x) {p : B.X → Prop} (hp : ∀ᶠ y in 𝓝 x, p (f y)) :
    ∀ᶠ y in 𝓝 (f x), p y := by
  filter_upwards [h.tendsto_inv.eventually hp, h.right]
  exact fun y g e => (show f (h.inv y) = y from e) ▸ g

lemma map (h : LocalDiffeoAt A B f x) : (𝓝 x).map f = 𝓝 (f x) :=
  le_antisymm h.continuous (fun _ hs => h.lift hs)

end LocalDiffeoAt

lemma SmoothAt.localDiffeoAt (h : SmoothAt A B f x) (hb : Bijective (derivAt A B f x)) :
    LocalDiffeoAt A B f x :=
  SmoothStructure.localDiffeoAt_of_mfderiv h
    ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv, rfl⟩

lemma SmoothAt.localDiffeoAt_inj (h : SmoothAt A B f x) (hi : Injective (derivAt A B f x))
    (e : k = l) :
    LocalDiffeoAt A B f x :=
  h.localDiffeoAt ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (derivAt A B f x).toLinearMap)
    (A.atlas.dim.trans (e.trans B.atlas.dim.symm))).mp hi⟩

end

end OAI.Geometry.Skein.FramedFamily
end
namespace OAI.Geometry.Skein
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev TangleCategory.Euclidean (n : ℕ) : Manifold.Gluing.OpenManifold n := .self (Skein.Euclidean n) finrank_euclideanSpace_fin
end OAI.Geometry.Skein

section
namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}
variable {x : A.X}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma realize_d (x : A.X) (dim : Module.finrank ℝ E = n) (y : E) (L : ModelSpace A →L[ℝ] E) :
    ∃ f, SmoothAt A (.self E dim) f x ∧ f x = y ∧ derivAt A (.self E dim) f x = L := by
  obtain ⟨c, hx⟩ := A.atlas.exists_euclidean_chart x
  have h : LocalDiffeoAt A (TangleCategory.Euclidean k) c x :=
    localDiffeoAt_partialDiffeo (A := A) (B := TangleCategory.Euclidean k) c hx
  let e : ModelSpace A ≃L[ℝ] Skein.Euclidean k :=
    (LinearEquiv.ofBijective _ h.bij).toContinuousLinearEquiv
  let T := L.comp e.symm.toContinuousLinearMap
  let f : Skein.Euclidean k → E := fun z => T z + (y - T (c x))
  have s : SmoothAt (TangleCategory.Euclidean k) (.self E dim) f (c x) :=
    (smoothAt_self_iff _ _ _ _).mpr (Eventually.of_forall fun _ =>
      T.contDiff.contDiffAt.add contDiffAt_const)
  have dj : derivAt (TangleCategory.Euclidean k) (.self E dim) f (c x) = T :=
    (d_self ..).trans (T.hasFDerivAt.add_const _).fderiv
  refine ⟨_, s.comp h.smoothAt, (show f (c x) = y by simp [f]), ?_⟩
  rw [s.d_comp h.smoothAt, dj]
  ext v
  change L (e.symm (e v)) = _
  rw [e.symm_apply_apply]

end

variable {f : A.X → B.X}

lemma SmoothAt.split (h : SmoothAt A B f x) (sur : Surjective (derivAt A B f x)) :
    ∃ g : A.X → Skein.Euclidean (k-l), LocalDiffeoAt A ((TangleCategory.Euclidean (k-l)).prod B)
      (fun y => (g y, f y)) x := by
  let F := (derivAt A B f x).toLinearMap
  have dim := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, A.atlas.dim, B.atlas.dim] at dim
  let e : LinearMap.ker F ≃ₗ[ℝ] Skein.Euclidean (k-l) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [show Module.finrank ℝ (Skein.Euclidean (k-l)) = k-l from (TangleCategory.Euclidean _).atlas.dim]; omega)
  obtain ⟨L, hL⟩ := e.toLinearMap.exists_extend
  obtain ⟨g, s, _, dj⟩ :=
    realize_d (E := Skein.Euclidean (k-l)) x (TangleCategory.Euclidean (k-l)).atlas.dim 0
      L.toContinuousLinearMap
  change SmoothAt A (TangleCategory.Euclidean (k-l)) g x at s
  change derivAt A (TangleCategory.Euclidean (k-l)) g x = _ at dj
  refine ⟨g, (s.pair h).localDiffeoAt_inj ?_ (by omega)⟩
  rw [s.d_pair h, dj]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let u : LinearMap.ker F := ⟨v, show F v = 0 from congrArg Prod.snd hv⟩
  have he : e u = 0 :=
    (DFunLike.congr_fun hL u).symm.trans (congrArg Prod.fst hv)
  exact congrArg Subtype.val ((map_eq_zero_iff _ e.injective).mp he)
end
end OAI.Geometry.Skein.FramedFamily
namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}

structure ImmersionAt (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (x : A.X) :
    Prop where
  smoothAt : SmoothAt A B f x
  inj : Injective (derivAt A B f x)

variable {f : A.X → B.X} {g : B.X → C.X} {x : A.X}

lemma LocalDiffeoAt.immersionAt (h : LocalDiffeoAt A B f x) : ImmersionAt A B f x :=
  ⟨h.smoothAt, h.bij.1⟩

namespace ImmersionAt

lemma continuous (h : ImmersionAt A B f x) : ContinuousAt f x := h.smoothAt.continuous

lemma congr (h : ImmersionAt A B f x) {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') : ImmersionAt A B f' x :=
  ⟨h.smoothAt.congr e, d_congr e ▸ h.inj⟩

lemma comp (h : ImmersionAt B C g (f x)) (p : ImmersionAt A B f x) : ImmersionAt A C (g ∘ f) x :=
  ⟨h.smoothAt.comp p.smoothAt, by rw [h.smoothAt.d_comp p.smoothAt]; exact h.inj.comp p.inj⟩

lemma localDiffeoAt (h : ImmersionAt A B f x) (dim : k = l) : LocalDiffeoAt A B f x :=
  h.smoothAt.localDiffeoAt_inj h.inj dim

lemma of_comp (h : ImmersionAt A C (g ∘ f) x) (hf : SmoothAt A B f x) (hg : SmoothAt B C g (f x)) :
    ImmersionAt A B f x :=
  ⟨hf, let i := h.inj; by rw [hg.d_comp hf] at i; exact fun _ _ e => i (congrArg (derivAt B C g (f x)) e)⟩

lemma ret (h : ImmersionAt A B f x) :
    ∃ r : B.X → A.X, SmoothAt B A r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨L, e⟩ :=
    LinearMap.exists_leftInverse_of_injective (derivAt A B f x).toLinearMap
      (LinearMap.ker_eq_bot.mpr h.inj)
  obtain ⟨a, s, _, da⟩ := realize_d (f x) A.atlas.dim 0 L.toContinuousLinearMap
  have H : LocalDiffeoAt A (OpenManifold.self (ModelSpace A) A.atlas.dim) (a ∘ f) x := by
    refine (s.comp h.smoothAt).localDiffeoAt ?_
    rw [s.d_comp h.smoothAt, da]
    exact congrArg (fun f : ModelSpace A →ₗ[ℝ] ModelSpace A => Bijective f) e ▸ bijective_id
  exact ⟨H.inv ∘ a, H.localDiffeoAt_inv.smoothAt.comp (f := a) s, H.left⟩

lemma local_inj (h : ImmersionAt A B f x) : ∃ s ∈ 𝓝 x, InjOn f s :=
  let ⟨r, _, e⟩ := h.ret
  ⟨_, e, LeftInvOn.injOn (f₁' := r) fun _ e => e⟩

lemma near (h : ImmersionAt A B f x) : ∀ᶠ y in 𝓝 x, ImmersionAt A B f y := by
  obtain ⟨r, s, e⟩ := h.ret
  filter_upwards [h.smoothAt.near, h.continuous.eventually s.near, e.eventually_nhds] with y hy hs
    he
  change r ∘ f =ᶠ[𝓝 y] id at he
  exact (localDiffeoAt_id.immersionAt.congr he.symm).of_comp hy hs

lemma of_localDiffeoAt_comp (h : ImmersionAt A C (g ∘ f) x) (hf : LocalDiffeoAt A B f x) :
    ImmersionAt B C g (f x) := by
  exact ((hf.at_inv.symm ▸ h).comp hf.localDiffeoAt_inv.immersionAt).congr (hf.right.fun_comp g)

end ImmersionAt

lemma SmoothAt.d_congr_on (h : SmoothAt A B f x) {f' : A.X → B.X} (h' : SmoothAt A B f' x)
    {s} (U : UniqueMDiffWithinAt A.atlas.I s x)
    (e : f =ᶠ[𝓝[s] x] f') (e0 : f x = f' x) : derivAt A B f x = derivAt A B f' x :=
  U.eq h.diff.hasMFDerivAt.hasMFDerivWithinAt
    (h'.diff.hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq e e0)

lemma ImmersionAt.congr_on (h : ImmersionAt A B f x) {f' : A.X → B.X} (h' : SmoothAt A B f' x)
    {s} (U : UniqueMDiffWithinAt A.atlas.I s x)
    (e : f =ᶠ[𝓝[s] x] f') (e0 : f x = f' x) : ImmersionAt A B f' x :=
  ⟨h', (h.smoothAt.d_congr_on h' U e e0) ▸ h.inj⟩

lemma ImmersionAt.change {f : A.X → C.X} {y : B.X} (h : ImmersionAt A C f x)
    (k : ImmersionAt B C g y)
    (e : f x = g y) {s} (U : UniqueMDiffWithinAt A.atlas.I s x)
    (le : map f (𝓝[s] x) ≤ map g (𝓝 y)) :
    ∃ r : A.X → B.X, r x = y ∧ ImmersionAt A B r x ∧ f =ᶠ[𝓝[s] x] g ∘ r := by
  obtain ⟨p, hp, a⟩ := k.ret
  let r := p ∘ f
  have r0 : r x = y := (congrArg p e).trans a.eq_of_nhds
  have rs : SmoothAt A B r x := SmoothAt.comp (e.symm ▸ hp) h.smoothAt
  have ep : id =ᶠ[map g (𝓝 y)] g ∘ p := a.symm.fun_comp g
  have hr : f =ᶠ[𝓝[s] x] g ∘ r :=
    ep.filter_mono le
  have gs : SmoothAt B C g (r x) := r0.symm ▸ k.smoothAt
  exact ⟨r, r0, (h.congr_on (gs.comp rs) U hr (by simp [r0, e])).of_comp rs gs, hr⟩

end

end OAI.Geometry.Skein.FramedFamily

end

section
namespace OAI.Geometry.Manifold.Collars

noncomputable section

open Gluing
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

structure IncreasingDiffeo where
  fn : ℝ → ℝ
  smooth : ContDiff ℝ ∞ fn
  speed : ∀ x, 0 < deriv fn x
  onto : Surjective fn

instance : CoeFun IncreasingDiffeo fun _ => ℝ → ℝ := ⟨IncreasingDiffeo.fn⟩

namespace IncreasingDiffeo

variable (p q : IncreasingDiffeo)

lemma strict : StrictMono p := strictMono_of_deriv_pos p.speed

lemma mono : Monotone p := p.strict.monotone

lemma inj : Injective p := p.strict.injective

lemma continuous : Continuous p := p.smooth.continuous

lemma diff : Differentiable ℝ p := p.smooth.differentiable (by decide)

def iso : ℝ ≃o ℝ := p.strict.orderIsoOfSurjective _ p.onto

lemma top : Tendsto p atTop atTop := p.iso.tendsto_atTop

lemma bot : Tendsto p atBot atBot := p.iso.tendsto_atBot

lemma right (x) : p (p.iso.symm x) = x := p.iso.right_inv x

def affine (a b : ℝ) (ha : 0 < a) : IncreasingDiffeo where
  fn x := a * x + b
  smooth := by fun_prop
  speed := by simp [ha]
  onto y := ⟨(y-b)/a, by dsimp; field_simp; ring⟩

def translate (b : ℝ) : IncreasingDiffeo where
  fn x := x+b
  smooth := by fun_prop
  speed := by simp
  onto y := ⟨y-b, by simp⟩

variable {a b c d : ℝ}

lemma blend_speed (t : ℝ → ℝ) (ht : Differentiable ℝ t) (x)
    (h : t x ∈ Icc (0 : ℝ) 1)
    (k : 0 ≤ deriv t x * (q x - p x)) :
    0 < deriv (fun x => (1-t x) * p x + t x * q x) x := by
  change 0 < deriv (((fun x => 1) - t) * p.fn + t * q.fn) x
  rw [((((hasDerivAt_const x 1).sub (ht x).hasDerivAt).mul
    (p.diff x).hasDerivAt).add ((ht x).hasDerivAt.mul (q.diff x).hasDerivAt)).deriv]
  dsimp only [Pi.sub_apply]
  rcases h.1.eq_or_lt with hx|hx
  · rw [← hx]; linarith [p.speed x]
  · linarith [mul_nonneg (sub_nonneg.mpr h.2) (p.speed x).le, mul_pos hx (q.speed x)]

private lemma paste (hab : a < b) (h : p b < q a) :
    ∃ r : IncreasingDiffeo, (∀ x, x ≤ a → r x = p x) ∧ (∀ x, b ≤ x → r x = q x) := by
  have hba : 0 < b - a := by linarith
  let t x := Real.smoothTransition ((x-a)/(b-a))
  have sm : ContDiff ℝ ∞ t :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have tl : ∀ x, x ≤ a → t x = 0 :=
    fun x hx => Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ hba).mpr (by linarith))
  have tr : ∀ x, b ≤ x → t x = 1 :=
    fun x hx => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hba).mpr (by linarith))
  have tm : Monotone t :=
    fun _ _ hx => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hba.le)
  let f x := (1 - t x) * p x + t x * q x
  have fs : ContDiff ℝ ∞ f :=
    ((contDiff_const.sub sm).mul p.smooth).add (sm.mul q.smooth)
  have fl : ∀ x, x ≤ a → f x = p x := by intro x hx; simp [f, tl x hx]
  have fr : ∀ x, b ≤ x → f x = q x := by intro x hx; simp [f, tr x hx]
  refine ⟨⟨f, fs, ?_, ?_⟩, fl, fr⟩
  · intro x
    rcases lt_or_ge x a with hx|hx
    · have e : f =ᶠ[𝓝 x] p.fn :=
        (eventually_lt_nhds hx).mono fun y hy => fl y hy.le
      rw [e.deriv_eq]; exact p.speed x
    rcases lt_or_ge b x with hy|hy
    · have e : f =ᶠ[𝓝 x] q.fn :=
        (eventually_gt_nhds hy).mono fun y h => fr y h.le
      rw [e.deriv_eq]; exact q.speed x
    refine blend_speed p q t (sm.differentiable (by decide)) x
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ?_
    exact mul_nonneg tm.deriv_nonneg
      (sub_nonneg.mpr (le_trans (p.mono hy) (le_trans h.le (q.mono hx))))
  · apply fs.continuous.surjective
    · exact q.top.congr' ((eventually_ge_atTop b).mono fun x hx => (fr x hx).symm)
    · exact p.bot.congr' ((eventually_le_atBot a).mono fun x hx => (fl x hx).symm)

lemma through (hab : a < b) (hcd : c < d) :
    ∃ p : IncreasingDiffeo, p a = c ∧ p b = d := by
  let k := (d-c)/(b-a)
  refine ⟨IncreasingDiffeo.affine k (c-k*a) (div_pos (by linarith) (by linarith)), ?_, ?_⟩
  · change k*a+(c-k*a) = c; ring
  · change k*b+(c-k*a) = d
    linarith [show k * (b-a) = (d-c) from div_mul_cancel₀ _ (by linarith)]

lemma splice (hab : a < b) (h : p a < q b) :
    ∃ r : IncreasingDiffeo, ∃ l u, a < l ∧ u < b ∧
      (∀ x, x ≤ l → r x = p x) ∧ (∀ x, u ≤ x → r x = q x) := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  let i := p.iso.symm c
  let j := q.iso.symm d
  have hi : a < i := p.strict.lt_iff_lt.mp (by rw [p.right]; exact hc)
  have hj : j < b := q.strict.lt_iff_lt.mp (by rw [q.right]; exact hd')
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min hi hab)
  obtain ⟨k', hk0, hk1⟩ := exists_between (max_lt (lt_of_lt_of_le hk' (min_le_right ..)) hj)
  obtain ⟨l, hl, hl'⟩ := exists_between hk
  obtain ⟨u, hu, hu'⟩ := exists_between hk1
  obtain ⟨hkk', hjk'⟩ := max_lt_iff.mp hk0
  obtain ⟨m, ml, mu⟩ := through (show l < u by linarith) hd
  have first : p k < m l := by
    rw [ml, ← p.right c]
    exact p.strict (lt_min_iff.mp hk').1
  obtain ⟨r,rl,rk⟩ := paste p m hl' first
  have next : r u < q k' := by
    rw [rk u (by linarith), mu, ← q.right d]
    exact q.strict hjk'
  obtain ⟨s, sl, su⟩ := paste r q hu next
  exact ⟨s, l, u, hl, hu', fun x hx => (sl x (by linarith)).trans (rl x hx), su⟩

end IncreasingDiffeo

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars.IncreasingDiffeo

noncomputable section

open Set Function Filter _root_.Topology Skein.FramedFamily
open scoped ContDiff

variable {f : ℝ → ℝ} {x : ℝ}

private lemma blend_germ {f g t : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (pf : 0 < deriv f x) (pg : 0 < deriv g x)
    (s : ContDiff ℝ ∞ t) (m : Monotone t) (T : t x ∈ Icc (0 : ℝ) 1)
    (k : f x ≤ g x) :
    ContDiffAt ℝ ∞ (fun y => (1-t y)*f y + t y*g y) x ∧
    0 < deriv (fun y => (1-t y)*f y + t y*g y) x := by
  refine ⟨by fun_prop, ?_⟩
  have d := (s.differentiable (by simp) x).hasDerivAt
  change 0 < deriv (((fun _ => 1)-t)*f + t*g) x
  rw [((((hasDerivAt_const x 1).sub d).mul (hf.differentiableAt (by simp)).hasDerivAt).add
      (d.mul (hg.differentiableAt (by simp)).hasDerivAt)).deriv]
  dsimp
  rcases T.1.eq_or_lt with hx|hx
  · rw [← hx]; linarith [mul_nonneg (m.deriv_nonneg (x := x)) (sub_nonneg.mpr k)]
  · linarith [mul_nonneg (m.deriv_nonneg (x := x)) (sub_nonneg.mpr k),
      mul_nonneg (sub_nonneg.mpr T.2) pf.le, mul_pos hx pg]

private lemma step {a b : ℝ} (h : a < b) :
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ Monotone t ∧ (∀ y, t y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ≤ a, t y = 0) ∧ ∀ y, b ≤ y → t y = 1 := by
  have hb := sub_pos.mpr h
  exact ⟨fun y => Real.smoothTransition ((y-a)/(b-a)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun _ _ hy => Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hb.le),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun _ hy => Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ hb).mpr (by linarith)),
    fun _ hy => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hb).mpr (by linarith))⟩

lemma extend_germ (s : SmoothAt R R f x) (d : 0 < deriv f x) :
    ∃ p : IncreasingDiffeo, f =ᶠ[𝓝 x] p := by
  let p := translate (f x - x - 1)
  let q := translate (f x - x + 1)
  have dcts : ContinuousAt (deriv f) x :=
    ((contMDiffAt_iff_contDiffAt.mp s.atPoint).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := (1 : ℝ)))
  have ctf : ContinuousAt f x := s.continuous
  have event : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ 0 < deriv f y ∧ p y < f y ∧ f y < q y :=
    ((smoothAt_self_iff ..).mp s).and ((dcts.eventually (eventually_gt_nhds d)).and
      ((p.continuous.continuousAt.eventually_lt s.continuous (by dsimp [p, translate]; linarith)).and
      (ctf.eventually_lt q.continuous.continuousAt (by dsimp [q,translate]; linarith))))
  obtain ⟨a, e, ⟨ha, he⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.mp event
  obtain ⟨b, ab, bx⟩ := exists_between ha
  obtain ⟨c, bc, cx⟩ := exists_between bx
  obtain ⟨i, xi, ie⟩ := exists_between he
  obtain ⟨j, ij, je⟩ := exists_between ie
  obtain ⟨t, st, mt, T, tl, tr⟩ := step bc
  obtain ⟨u, su, mu, U, ul, ur⟩ := step ij
  let g y := (1-t y)*p y + t y*f y
  let h y := (1-u y)*g y + u y*q y
  have hx : f =ᶠ[𝓝 x] h := by
    filter_upwards [Ioo_mem_nhds cx xi] with y hy
    simp [g, h, tr y hy.1.le, ul y hy.2.le]
  have hl y (hy : y ≤ b) : h y = p y := by simp [g,h,tl y hy,ul y (by linarith)]
  have hr y (hy : j ≤ y) : h y = q y := by simp [h,ur y hy]
  have hh y : ContDiffAt ℝ ∞ h y ∧ 0 < deriv h y := by
    rcases lt_or_ge y b with hy|hy
    · have e : h =ᶠ[𝓝 y] p := (eventually_lt_nhds hy).mono fun z hz => hl z hz.le
      exact ⟨p.smooth.contDiffAt.congr_of_eventuallyEq e, e.deriv_eq.symm ▸ p.speed _⟩
    rcases lt_or_ge j y with jy|jy
    · have e : h =ᶠ[𝓝 y] q := (eventually_gt_nhds jy).mono fun z hz => hr z hz.le
      exact ⟨q.smooth.contDiffAt.congr_of_eventuallyEq e, e.deriv_eq.symm ▸ q.speed _⟩
    obtain ⟨fy, dy, py, qy⟩ := k (show y ∈ Ioo a e from ⟨ab.trans_le hy, jy.trans_lt je⟩)
    obtain ⟨gy, dg⟩ := blend_germ p.smooth.contDiffAt fy (p.speed y) dy st mt (T y) py.le
    exact blend_germ gy q.smooth.contDiffAt dg (q.speed y) su mu (U y)
      (by linarith [mul_nonneg (sub_nonneg.mpr (T y).2) (sub_nonneg.mpr py.le)])
  have sh := contDiff_iff_contDiffAt.mpr (fun y => (hh y).1)
  exact ⟨⟨h, sh, fun y => (hh y).2, sh.continuous.surjective
    (q.top.congr' ((eventually_ge_atTop j).mono fun y hy => (hr y hy).symm))
    (p.bot.congr' ((eventually_le_atBot b).mono fun y hy => (hl y hy).symm))⟩, hx⟩

lemma localDiffeoAt (p : IncreasingDiffeo) (x) : LocalDiffeoAt R R p x := by
  refine (smoothAt_of_global (A := R) (B := R) (f := p) p.smooth.contMDiff x).localDiffeoAt_inj ?_ rfl
  rw [show derivAt R R p x = fderiv ℝ p.fn x from d_self .., (p.diff x).hasDerivAt.hasFDerivAt.fderiv]
  intro a b e
  exact mul_right_cancel₀ (p.speed x).ne' (show (a : ℝ) * deriv p.fn x = (b : ℝ) * deriv p.fn x from e)

lemma map_ray {s t : Set ℝ} (h : LocalDiffeoAt R R f x) (e : f ⁻¹' t = s) :
    map f (𝓝[s] x) = 𝓝[t] (f x) := by
  have m : map f (𝓝 x) = 𝓝 (f x) := h.map
  rw [← e, nhdsWithin, map_inf_principal_preimage, m]
  rfl

lemma map_GE (p : IncreasingDiffeo) (x) : map p (𝓝[≥] x) = 𝓝[≥] (p x) :=
  map_ray (p.localDiffeoAt x) (Set.ext fun _ => p.strict.le_iff_le)

lemma map_LE (p : IncreasingDiffeo) (x) : map p (𝓝[≤] x) = 𝓝[≤] (p x) :=
  map_ray (p.localDiffeoAt x) (Set.ext fun _ => p.strict.le_iff_le)

lemma here_neg (x : ℝ) : LocalDiffeoAt R R (fun y : ℝ => -y) x :=
  localDiffeoAt_diffeo (A := R) (B := R) ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph) x

lemma neg_GE (x : ℝ) : map Neg.neg (𝓝[≥] x) = 𝓝[≤] (-x) :=
  map_ray (here_neg x) (Set.ext fun _ => by simp)

lemma neg_LE (x : ℝ) : map Neg.neg (𝓝[≤] x) = 𝓝[≥] (-x) :=
  map_ray (here_neg x) (Set.ext fun _ => by simp)

lemma germ_cases (h : LocalDiffeoAt R R f x) :
    ∃ p : IncreasingDiffeo, (f =ᶠ[𝓝 x] p) ∨ (f =ᶠ[𝓝 x] Neg.neg ∘ p) := by
  have inj : Injective (fderiv ℝ f x) := by
    have eq : derivAt R R f x = fderiv ℝ f x := d_self ..
    rw [← eq]
    exact h.bij.1
  have d : deriv f x ≠ 0 := (map_eq_zero_iff _ inj).not.mpr one_ne_zero
  rcases lt_or_gt_of_ne d with d|d
  · obtain ⟨p, e⟩ := extend_germ ((here_neg _).smoothAt.comp h.smoothAt)
      (show 0 < deriv (-f) x by simpa using d)
    exact ⟨p, Or.inr (e.mono fun _ a => neg_eq_iff_eq_neg.mp a)⟩
  · exact (extend_germ h.smoothAt d).imp fun _ => Or.inl

lemma splice_germs {x y : ℝ} (p q : IncreasingDiffeo) (h : x < y) (le : p x < q y) :
    ∃ r : IncreasingDiffeo, (r =ᶠ[𝓝 x] p) ∧ (r =ᶠ[𝓝 y] q) :=
  let ⟨r, _, _, a, b, L, R⟩ := p.splice q h le
  ⟨r, (eventually_lt_nhds a).mono fun z hz => L z hz.le,
    (eventually_gt_nhds b).mono fun z hz => R z hz.le⟩

end

end OAI.Geometry.Manifold.Collars.IncreasingDiffeo

end

section

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ}

def InteriorPoint (M : OpenManifold n) (s : Set M.X) (x : M.X) : Prop :=
  ∃ (f : ℝ → M.X) (t : ℝ), f t = x ∧ ImmersionAt R M f t ∧ map f (𝓝 t) = 𝓝[s] x

def Endpoint (M : OpenManifold n) (s : Set M.X) (x : M.X) : Prop :=
  ∃ (f : ℝ → M.X) (t : ℝ), f t = x ∧ ImmersionAt R M f t ∧ map f (𝓝[≥] t) = 𝓝[s] x

def LocallyEmbedded (M : OpenManifold n) (s : Set M.X) (x : M.X) : Prop :=
  InteriorPoint M s x ∨ Endpoint M s x

structure CompactCurve (M : OpenManifold n) (s : Set M.X) : Prop where
  compact : IsCompact s
  curve : ∀ x ∈ s, LocallyEmbedded M s x

def endpoints (M : OpenManifold n) (s : Set M.X) : Set M.X := {x | Endpoint M s x}

variable {M : OpenManifold n} {s u : Set M.X} {x : M.X}
variable {f g : ℝ → M.X} {a b : ℝ}

lemma InteriorPoint.mem (h : InteriorPoint M s x) : x ∈ s := by
  obtain ⟨f, a, rfl, _, e⟩ := h
  change a ∈ f ⁻¹' s
  exact mem_of_mem_nhds (show f ⁻¹' s ∈ 𝓝 a from show s ∈ map f (𝓝 a) by
    rw [e]; exact self_mem_nhdsWithin)

lemma Endpoint.mem (h : Endpoint M s x) : x ∈ s := by
  obtain ⟨f, a, rfl, _, e⟩ := h
  change a ∈ f ⁻¹' s
  exact mem_of_mem_nhdsWithin (show a ∈ Ici a from self_mem_Ici)
    (show f ⁻¹' s ∈ 𝓝[≥] a from show s ∈ map f (𝓝[≥] a) by
      rw [e]; exact self_mem_nhdsWithin)

lemma InteriorPoint.congr (h : InteriorPoint M s x) (e : s =ᶠ[𝓝 x] u) : InteriorPoint M u x :=
  by unfold InteriorPoint at *; rwa [← nhdsWithin_eq_iff_eventuallyEq.mpr e]

lemma Endpoint.congr (h : Endpoint M s x) (e : s =ᶠ[𝓝 x] u) : Endpoint M u x :=
  by unfold Endpoint at *; rwa [← nhdsWithin_eq_iff_eventuallyEq.mpr e]

lemma LocallyEmbedded.congr (h : LocallyEmbedded M s x) (e : s =ᶠ[𝓝 x] u) : LocallyEmbedded M u x :=
  h.imp (InteriorPoint.congr · e) (Endpoint.congr · e)

lemma no_rhs (h : ImmersionAt R M f a) : ¬map f (𝓝[≤] a) ≤ map f (𝓝[≥] a) := by
  obtain ⟨r, _, e⟩ := h.ret
  intro p
  have q := map_mono (m := r) p
  rw [map_map, map_map, map_congr (e.filter_mono nhdsWithin_le_nhds), map_id,
    map_congr (e.filter_mono nhdsWithin_le_nhds), map_id] at q
  change 𝓝[≤] a ≤ 𝓝[≥] a at q
  have nn : ∀ᶠ y in 𝓝[≥] a, a ≤ y := self_mem_nhdsWithin
  have ny : ∀ᶠ y in 𝓝[<] a, y < a := self_mem_nhdsWithin
  obtain ⟨y, y1, y2⟩ :=
    (ny.and (nn.filter_mono ((nhdsWithin_mono _ Iio_subset_Iic_self).trans q))).exists
  exact y1.not_ge y2

lemma no_lhs (h : ImmersionAt R M f a) : ¬map f (𝓝[≥] a) ≤ map f (𝓝[≤] a) := by
  have k : ¬map (f ∘ Neg.neg) (𝓝[≤] (-a)) ≤ map (f ∘ Neg.neg) (𝓝[≥] (-a)) :=
    no_rhs ((show ImmersionAt R M f (- -a) by simpa).comp (Manifold.Collars.IncreasingDiffeo.here_neg _).immersionAt)
  simpa only [← map_map, Manifold.Collars.IncreasingDiffeo.neg_LE,
      Manifold.Collars.IncreasingDiffeo.neg_GE, neg_neg] using k

private lemma ray_lemma (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≥] a) ≤ map g (𝓝 b)) :
    ((map f (𝓝[≥] a) = map g (𝓝[≥] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≥] a] g ∘ p) ∨
    (map f (𝓝[≥] a) = map g (𝓝[≤] b)) := by
  obtain ⟨r, hr, ir, E⟩ := h.change k e
    (uniqueDiffWithinAt_Ici a).uniqueMDiffWithinAt le
  obtain ⟨p,u|u⟩ := Manifold.Collars.IncreasingDiffeo.germ_cases (ir.localDiffeoAt rfl)
  · have pu : p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≥] a] g ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    exact Or.inl ⟨by rw [map_congr v, ← map_map, p.map_GE, pu], p, pu, v⟩
  · have pu : -p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≥] a] g ∘ Neg.neg ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    right
    rw [map_congr v, ← map_map, ← map_map, p.map_GE, Manifold.Collars.IncreasingDiffeo.neg_GE, pu]

lemma split_GE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≥] a) ≤ map g (𝓝 b)) :
    (map f (𝓝[≥] a) = map g (𝓝[≥] b)) ∨
    (map f (𝓝[≥] a) = map g (𝓝[≤] b)) :=
  (ray_lemma h k e le).imp_left And.left

lemma reparam_GE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≥] a) ≤ map g (𝓝[≥] b)) :
    (map f (𝓝[≥] a) = map g (𝓝[≥] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≥] a] g ∘ p :=
  (ray_lemma h k e (le.trans (map_mono nhdsWithin_le_nhds))).resolve_right
    (fun m => no_rhs k (m ▸ le))

private lemma ray_lemma' (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≤] a) ≤ map g (𝓝 b)) :
    ((map f (𝓝[≤] a) = map g (𝓝[≤] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≤] a] g ∘ p) ∨
    (map f (𝓝[≤] a) = map g (𝓝[≥] b)) := by
  obtain ⟨r, hr, ir, E⟩ := h.change k e
    (uniqueDiffWithinAt_Iic a).uniqueMDiffWithinAt le
  obtain ⟨p,u|u⟩ := Manifold.Collars.IncreasingDiffeo.germ_cases (ir.localDiffeoAt rfl)
  · have pu : p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≤] a] g ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    exact Or.inl ⟨by rw [map_congr v, ← map_map, p.map_LE, pu], p, pu, v⟩
  · have pu : -p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≤] a] g ∘ Neg.neg ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    right
    rw [map_congr v, ← map_map, ← map_map, p.map_LE, Manifold.Collars.IncreasingDiffeo.neg_LE, pu]

lemma split_LE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≤] a) ≤ map g (𝓝 b)) :
    (map f (𝓝[≤] a) = map g (𝓝[≤] b)) ∨
    (map f (𝓝[≤] a) = map g (𝓝[≥] b)) :=
  (ray_lemma' h k e le).imp_left And.left

lemma reparam_LE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≤] a) ≤ map g (𝓝[≤] b)) :
    (map f (𝓝[≤] a) = map g (𝓝[≤] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≤] a] g ∘ p :=
  (ray_lemma' h k e (le.trans (map_mono nhdsWithin_le_nhds))).resolve_right
    (fun m => no_lhs k (m ▸ le))

lemma full_eq (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝 a) ≤ map g (𝓝 b)) :
    map f (𝓝 a) = map g (𝓝 b) := by
  obtain ⟨r, hr, ir, E⟩ := h.change k e (uniqueMDiffWithinAt_univ _) (by simpa using le)
  have E' : f =ᶠ[𝓝 a] g ∘ r := by simpa using E
  have m : map r (𝓝 a) = 𝓝 b := (ir.localDiffeoAt rfl).map.trans (congrArg _ hr)
  rw [map_congr E', ← map_map, m]

lemma LocallyEmbedded.full (c : LocallyEmbedded M s (f a)) (h : ImmersionAt R M f a)
    (le : map f (𝓝 a) ≤ 𝓝[s] (f a)) : map f (𝓝 a) = 𝓝[s] (f a) := by
  have model :
      ∃ (g : ℝ → M.X) (b : ℝ), g b = f a ∧ ImmersionAt R M g b ∧ 𝓝[s] (f a) ≤ map g (𝓝 b) := by
    rcases c with ⟨g,b,e,k,m⟩ | ⟨g,b,e,k,m⟩
    · exact ⟨g, b, e, k, m.ge⟩
    · exact ⟨g, b, e, k, m.ge.trans (map_mono nhdsWithin_le_nhds)⟩
  obtain ⟨g, b, e, k, m⟩ := model
  exact le.antisymm (m.trans (full_eq h k e.symm (le.trans m)).ge)

lemma Endpoint.not_interiorPoint (t : Endpoint M s x) (m : InteriorPoint M s x) : False := by
  obtain ⟨g, b, rfl, k, K⟩ := t
  obtain ⟨f, a, e, h, H⟩ := m
  rw [← K] at H
  have E := full_eq h k e (H.le.trans (map_mono nhdsWithin_le_nhds))
  exact no_rhs k ((map_mono nhdsWithin_le_nhds).trans (E.ge.trans H.le))

lemma Endpoint.ray (t : Endpoint M s (f a)) (h : ImmersionAt R M f a)
    (le : map f (𝓝[≥] a) ≤ 𝓝[s] (f a)) :
    map f (𝓝[≥] a) = 𝓝[s] (f a) :=
  let ⟨_, _, e, k, K⟩ := t
  ((reparam_GE h k e.symm (le.trans K.ge)).1.trans K)

lemma Endpoint.ray' (t : Endpoint M s (f a)) (h : ImmersionAt R M f a)
    (le : map f (𝓝[≤] a) ≤ 𝓝[s] (f a)) :
    map f (𝓝[≤] a) = 𝓝[s] (f a) := by
  obtain ⟨g, b, e, k, K⟩ := t
  have l := le.trans K.ge
  rcases split_LE h k e.symm (l.trans (map_mono nhdsWithin_le_nhds)) with p | p
  · exact (no_rhs k (p.ge.trans l)).elim
  · exact p.trans K

lemma endpoint' (h : ImmersionAt R M f a) (K : map f (𝓝[≤] a) = 𝓝[s] (f a)) :
    Endpoint M s (f a) :=
  ⟨f ∘ Neg.neg, -a, by simp, ImmersionAt.comp (by simpa) (Manifold.Collars.IncreasingDiffeo.here_neg _).immersionAt,
    by rw [← map_map,Manifold.Collars.IncreasingDiffeo.neg_GE,neg_neg,K]⟩

end

end OAI.Geometry.Skein.FramedCurve
end

section

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.Surface

inductive CurveShape where
| edge
| loop
deriving DecidableEq

abbrev seg := Set.Icc (0 : ℝ) 1

lemma seg_zero : (0 : ℝ) ∈ seg := left_mem_Icc.mpr zero_le_one

lemma seg_one : (1 : ℝ) ∈ seg := right_mem_Icc.mpr zero_le_one

lemma seg_nhds_zero : 𝓝[seg] (0 : ℝ) = 𝓝[≥] 0 := nhdsWithin_Icc_eq_nhdsGE zero_lt_one

lemma seg_nhds_one : 𝓝[seg] (1 : ℝ) = 𝓝[≤] 1 := nhdsWithin_Icc_eq_nhdsLE zero_lt_one

namespace CurveShape

abbrev dom : CurveShape → OpenManifold 1
| .edge => { X := ℝ, atlas := R.atlas }
| .loop => { X := Circle, atlas := smoothCircle.atlas }

abbrev span : (j : CurveShape) → Set j.dom.X
| .edge => seg
| .loop => univ

variable (j : CurveShape)

lemma compact : IsCompact j.span :=
  match j with
  | .edge => isCompact_Icc (α := ℝ)
  | .loop => (isCompact_univ (X := Circle))

lemma connected : IsConnected j.span :=
  match j with
  | .edge => isConnected_Icc (α := ℝ) zero_le_one
  | .loop => (isConnected_univ (α := Circle))

end CurveShape

lemma compact_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {s : Set A} {f : A → B} {x : A} (cs : IsCompact s) (hf : ContinuousOn f s)
    (inj : InjOn f s) (hx : x ∈ s) :
    map f (𝓝[s] x) = 𝓝[f '' s] (f x) := by
  refine le_antisymm ((hf x hx).tendsto_nhdsWithin (mapsTo_image _ _)) ?_
  intro v hv
  obtain ⟨u, o, xu, uv⟩ := mem_nhdsWithin.mp (show f ⁻¹' v ∈ 𝓝[s] x from hv)
  have c := ((cs.diff o).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  refine mem_nhdsWithin.mpr ⟨_, c.isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, ⟨ys, yu⟩, e⟩
    exact yu ((inj ys hx e).symm ▸ xu)
  · rintro _ ⟨w, y, ys, rfl⟩
    exact uv ⟨by_contradiction fun yu => w ⟨_, ⟨ys, yu⟩, rfl⟩, ys⟩

variable {n : ℕ}

def ImmersedArc (M : OpenManifold n) (f : ℝ → M.X) : Prop :=
  ∀ x ∈ seg, ImmersionAt R M f x

structure EmbeddedArc (M : OpenManifold n) (j : CurveShape) (f : j.dom.X → M.X) : Prop where
  reg : ∀ x ∈ j.span, ImmersionAt j.dom M f x
  inj : InjOn f j.span

variable {M : OpenManifold n} {s : Set M.X} {j : CurveShape}

lemma ImmersedArc.ct {f} (h : ImmersedArc M f) : ContinuousOn f seg :=
  fun x hx => (h x hx).continuous.continuousWithinAt

lemma ImmersedArc.le {f} (h : ImmersedArc M f) {x} (hx : x ∈ seg) (m : f '' seg ⊆ s) :
    map f (𝓝[seg] x) ≤ 𝓝[s] (f x) :=
  (h.ct _ hx).tendsto_nhdsWithin (mapsTo_iff_image_subset.mpr m)

def CurveShape.ends : (j : CurveShape) → Set j.dom.X
| .edge => {0,1}
| .loop => ∅

lemma CurveShape.ends_sub (j : CurveShape) : j.ends ⊆ j.span := by
  cases j
  · rintro _ (rfl | eq); exact seg_zero
    rw [mem_singleton_iff] at eq; subst eq; exact seg_one
  · exact empty_subset _

lemma CurveShape.nhds {x} (hx : x ∈ j.span) (e : x ∉ j.ends) : j.span ∈ 𝓝 x := by
  cases j
  · simp only [CurveShape.ends, mem_insert_iff, mem_singleton_iff, not_or] at e
    exact Icc_mem_nhds (α := ℝ) (lt_of_le_of_ne hx.1 (Ne.symm e.1)) (lt_of_le_of_ne hx.2 e.2)
  · exact univ_mem

lemma CurveShape.local_line (j : CurveShape) (x : j.dom.X) :
    ∃ (f : ℝ → j.dom.X) (a : ℝ), f a = x ∧ LocalDiffeoAt R j.dom f a := by
  cases j
  · exact ⟨_, x, rfl, localDiffeoAt_id⟩
  · obtain ⟨a, e⟩ := Circle.exp_surjective x
    exact ⟨Circle.exp, a, e, isLocalDiffeomorph_circle_exp _⟩

namespace EmbeddedArc

variable {f : j.dom.X → M.X}

lemma immersedArc {f} (h : EmbeddedArc M .edge f) : ImmersedArc M f := h.reg

lemma ct (h : EmbeddedArc M j f) : ContinuousOn f j.span :=
  fun x hx => (h.reg x hx).continuous.continuousWithinAt

lemma compact (h : EmbeddedArc M j f) : IsCompact (f '' j.span) :=
  j.compact.image_of_continuousOn h.ct

lemma connected (h : EmbeddedArc M j f) : IsConnected (f '' j.span) :=
  j.connected.image _ h.ct

variable [T2Space M.X]

lemma map_span (h : EmbeddedArc M j f) {x} (hx : x ∈ j.span) :
    map f (𝓝[j.span] x) = 𝓝[f '' j.span] (f x) :=
  compact_map j.compact h.ct h.inj hx

lemma interiorPoint (h : EmbeddedArc M j f) {x} (hx : x ∈ j.span) (e : x ∉ j.ends) :
    InteriorPoint M (f '' j.span) (f x) := by
  obtain ⟨g, a, rfl, u⟩ := j.local_line x
  refine ⟨f ∘ g, a, rfl, (h.reg _ hx).comp u.immersionAt, ?_⟩
  erw [← map_map, u.map, ← h.map_span hx, nhdsWithin_eq_nhds.mpr (CurveShape.nhds hx e)]

lemma endpoint (h : EmbeddedArc M j f) {x} (hx : x ∈ j.ends) :
    Endpoint M (f '' j.span) (f x) := by
  cases j
  · change x = 0 ∨ x ∈ ({1} : Set ℝ) at hx
    rw [mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨f, 0, rfl, h.reg _ seg_zero, (by rw [← seg_nhds_zero]; exact h.map_span seg_zero)⟩
    · exact endpoint' (h.reg _ seg_one) (by rw [← seg_nhds_one]; exact h.map_span seg_one)
  · exact hx.elim

lemma curveSet (h : EmbeddedArc M j f) : CompactCurve M (f '' j.span) := by
  refine ⟨h.compact, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases e : x ∈ j.ends
  · exact .inr (h.endpoint e)
  exact .inl (h.interiorPoint hx e)

lemma endpoints_eq (h : EmbeddedArc M j f) : endpoints M (f '' j.span) = f '' j.ends := by
  ext y
  constructor
  · intro t
    obtain ⟨x, hx, rfl⟩ := Endpoint.mem t
    exact ⟨x, by_contradiction fun e => Endpoint.not_interiorPoint t (h.interiorPoint hx e), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact h.endpoint hx

end EmbeddedArc

lemma curve_germ_eq {u : Set M.X} {x : M.X}
    (hu : LocallyEmbedded M u x) (hs : LocallyEmbedded M s x) (le : 𝓝[u] x ≤ 𝓝[s] x)
    (e : x ∈ endpoints M u → x ∈ endpoints M s) : u =ᶠ[𝓝 x] s := by
  apply nhdsWithin_eq_iff_eventuallyEq.mp
  rcases hu with ⟨f,a,rfl,h,k⟩ | t
  · rw [← k]
    exact hs.full h (k.le.trans le)
  · have tu := e t
    obtain ⟨f, a, rfl, h, k⟩ := t
    rw [← k]
    exact Endpoint.ray tu h (k.le.trans le)

lemma CompactCurve.eq_of_sub [T2Space M.X] {u : Set M.X} (hu : CompactCurve M u)
    (hs : CompactCurve M s)
    (ne : u.Nonempty) (conn : IsPreconnected s)
    (le : u ⊆ s) (e : endpoints M u ⊆ endpoints M s) : u = s := by
  have right : IsClosed (s \ u) := isClosed_iff_frequently.mpr fun x freq =>
    ⟨isClosed_iff_frequently.mp hs.compact.isClosed _ (freq.mono fun _ => And.left), fun hx =>
      freq ((curve_germ_eq (hu.curve x hx) (hs.curve x (le hx)) (nhdsWithin_mono x le) (fun h => e h)).mono
        fun _ eq h => h.2 ((iff_of_eq eq).mpr h.1))⟩
  apply Subset.antisymm le
  intro x hx
  by_contra h
  obtain ⟨y, _, a, _, b⟩ := isPreconnected_closed_iff.mp conn _ _ hu.compact.isClosed right
    (by grind) (ne.mono (subset_inter le Subset.rfl)) ⟨x, hx, hx, h⟩
  exact b a

lemma EmbeddedArc.eq_of_sub [T2Space M.X] {f} (h : EmbeddedArc M j f) (hs : CompactCurve M s)
    (conn : IsPreconnected s) (sub : f '' j.span ⊆ s) (e : MapsTo f j.ends (endpoints M s)) :
    f '' j.span = s :=
  h.curveSet.eq_of_sub hs h.connected.nonempty conn sub (h.endpoints_eq.symm ▸ e.image_subset)

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {f : ℝ → M.X} {s : Set M.X}

lemma profile_seg {p : Manifold.Collars.IncreasingDiffeo} (h : p 0 = 0) (k : p 1 = 1) :
    BijOn p seg seg :=
  have e : p '' seg = seg := (p.iso.image_Icc 0 1).trans (congrArg₂ Icc h k)
  ⟨mapsTo_iff_image_subset.mpr e.subset, p.inj.injOn, e.symm.subset⟩

lemma immersedArc_of {a b : ℝ} (p : Manifold.Collars.IncreasingDiffeo) (h : p 0 = a) (k : p 1 = b)
    (r : ∀ x ∈ Icc a b, ImmersionAt R M f x) :
    ImmersedArc M (f ∘ p) :=
  fun x hx => (r _ ⟨h ▸ p.mono hx.1, k ▸ p.mono hx.2⟩).comp (p.localDiffeoAt x).immersionAt

lemma immersedArc_image {a b : ℝ} (p : Manifold.Collars.IncreasingDiffeo) (h : p 0 = a)
    (k : p 1 = b) :
    (f ∘ p) '' seg = f '' Icc a b := by
  rw [image_comp, (show p '' seg = Icc a b from (p.iso.image_Icc ..).trans (congrArg₂ Icc h k))]

lemma ImmersedArc.left (r : ImmersedArc M f) (sub : f '' seg ⊆ s) :
    map f (𝓝[≥] 0) ≤ 𝓝[s] (f 0) :=
  seg_nhds_zero ▸ r.le seg_zero sub

lemma ImmersedArc.right (r : ImmersedArc M f) (sub : f '' seg ⊆ s) :
    map f (𝓝[≤] 1) ≤ 𝓝[s] (f 1) :=
  seg_nhds_one ▸ r.le seg_one sub

lemma ImmersedArc.ends (r : ImmersedArc M f)
    {g h : ℝ → M.X} (rg : ImmersionAt R M g 0) (rh : ImmersionAt R M h (1 : ℝ))
    (g0 : g 0 = f 0) (h1 : h 1 = f 1)
    (lg : map g (𝓝[≥] 0) ≤ map f (𝓝[≥] 0))
    (lh : map h (𝓝[≤] 1) ≤ map f (𝓝[≤] 1)) :
    ∃ (f' : ℝ → M.X) (p : Manifold.Collars.IncreasingDiffeo), p 0 = 0 ∧ p 1 = 1 ∧
      EqOn f' (f ∘ p) seg ∧ ImmersedArc M f' ∧
      f' =ᶠ[𝓝 0] g ∧ f' =ᶠ[𝓝 1] h := by
  obtain ⟨-, u, u0, eu⟩ := reparam_GE rg (r _ seg_zero) g0 lg
  obtain ⟨-, v, v1, ev⟩ := reparam_LE rh (r _ seg_one) h1 lh
  obtain ⟨p, pu, pv⟩ := u.splice_germs v zero_lt_one (by simp [u0, v1])
  have p0 := pu.eq_of_nhds.trans u0
  have p1 := pv.eq_of_nhds.trans v1
  let f' x := if x < 0 then g x else if 1 < x then h x else f (p x)
  have eq : EqOn f' (f ∘ p) seg :=
    fun x hx => by simp [f',not_lt.mpr hx.1,not_lt.mpr hx.2]
  have L : f' =ᶠ[𝓝 0] g := by
    filter_upwards [pu, eventually_nhdsWithin_iff.mp eu, eventually_lt_nhds zero_lt_one] with x e w
      hx
    rcases lt_or_ge x 0 with lt|le
    · simp [f', lt]
    rw [eq ⟨le, hx.le⟩, w le, comp_apply, comp_apply, e]
  have R : f' =ᶠ[𝓝 1] h := by
    filter_upwards [pv, eventually_nhdsWithin_iff.mp ev, eventually_gt_nhds zero_lt_one] with x e w
      hx
    rcases lt_or_ge 1 x with lt|le
    · simp [f', lt, not_lt.mpr hx.le]
    rw [eq ⟨hx.le, le⟩, w le, comp_apply, comp_apply, e]
  refine ⟨f', p, p0, p1, eq, fun x hx => ?_, L, R⟩
  rcases hx.1.eq_or_lt with rfl|lt
  · exact rg.congr L.symm
  rcases hx.2.eq_or_lt with rfl|gt
  · exact rh.congr R.symm
  exact (immersedArc_of p p0 p1 r x hx).congr
    ((show ∀ᶠ y in 𝓝 x, y ∈ seg from Icc_mem_nhds lt gt).mono fun _ h => (eq h).symm)

namespace CurveShape

def flip : (j : CurveShape) → j.dom.X → j.dom.X
| .edge => fun x => 1-x
| .loop => Inv.inv

lemma invol (j : CurveShape) : Involutive j.flip := by
  cases j
  · exact fun x : ℝ => sub_sub_cancel 1 x
  · exact fun x : Circle => inv_inv x

lemma flip_bij (j : CurveShape) : BijOn j.flip j.span j.span := by
  have m : MapsTo j.flip j.span j.span := by
    cases j
    · exact fun x hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    · exact fun _ _ => trivial
  exact ⟨m, j.invol.injective.injOn, fun _ hx => ⟨_, m hx, j.invol _⟩⟩

lemma flip_here (j : CurveShape) (x) : LocalDiffeoAt j.dom j.dom j.flip x := by
  cases j
  · have h := Manifold.Gluing.localDiffeo_affine (-1) 1 (by norm_num)
    change LocalDiffeoAt R R (fun y : ℝ => 1 - y) x
    rw [show (fun y : ℝ => 1 - y) = (fun y : ℝ => -1*y+1) from by ext; ring]
    exact h x
  · exact Manifold.Surface.reflection.isLocalDiffeomorph x

lemma flip_zero : edge.flip 0 = 1 := sub_zero (1 : ℝ)

lemma flip_one : edge.flip 1 = 0 := sub_self (1 : ℝ)

end CurveShape

lemma flip_image {j : CurveShape} (f : j.dom.X → M.X) :
    (f ∘ j.flip) '' j.span = f '' j.span := by
  rw [image_comp, j.flip_bij.image_eq]

lemma flip_image' (f : ℝ → M.X) : (f ∘ CurveShape.edge.flip) '' seg = f '' seg :=
  flip_image (j := .edge) f

lemma ImmersedArc.flip (r : ImmersedArc M f) : ImmersedArc M (f ∘ CurveShape.edge.flip) :=
  fun x hx => (r _ (CurveShape.edge.flip_bij.1 hx)).comp (CurveShape.edge.flip_here x).immersionAt

lemma EmbeddedArc.flip {j : CurveShape} {f} (c : EmbeddedArc M j f) :
    EmbeddedArc M j (f ∘ j.flip) :=
  ⟨fun x hx => (c.reg _ (j.flip_bij.1 hx)).comp (j.flip_here x).immersionAt,
    c.inj.comp j.flip_bij.injOn j.flip_bij.1⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Real

def spin (x : ℝ) := Circle.exp (2*π*x)

lemma spin_here (x) : LocalDiffeoAt R CurveShape.loop.dom spin x := by
  have h := Manifold.Gluing.localDiffeo_affine (2*π) 0 two_pi_pos.ne'
  have ht : Manifold.Gluing.realLine.LocalDiffeo Manifold.Gluing.realLine (fun x => 2*π*x) := by simpa using h
  exact (Manifold.Gluing.SmoothStructure.LocalDiffeo.comp ht Manifold.Surface.isLocalDiffeomorph_circle_exp) x

lemma spin_eq {x y} : spin x = spin y ↔ ∃ m : ℤ, x = y + m := by
  rw [spin, spin, Circle.exp_eq_exp]
  refine exists_congr fun m => ?_
  rw [mul_comm (m : ℝ), ← mul_add, mul_right_inj' two_pi_pos.ne']

lemma spin_period : Periodic spin 1 :=
  fun x => spin_eq.mpr ⟨1, by simp⟩

lemma spin_bij : BijOn spin (Ioc 0 1) univ := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨m, M⟩ := spin_eq.mp e
    have l : -1 < m := by
      exact_mod_cast (show (-1 : ℝ) < m by linarith [hx.1, hy.2])
    have u : m < 1 := by
      exact_mod_cast (show (m : ℝ) < 1 by linarith [hy.1, hx.2])
    obtain rfl : m = 0 := by omega
    simpa using M
  · rw [SurjOn, show spin '' Ioc 0 1 = range spin from
      zero_add (1 : ℝ) ▸ spin_period.image_Ioc zero_lt_one 0]
    intro x _
    obtain ⟨y, rfl⟩ := Circle.exp_surjective x
    exact ⟨y/(2*π), by rw [spin, mul_div_cancel₀ _ two_pi_pos.ne']⟩

lemma spin_loop {X : Type} (f : ℝ → X) (k : f =ᶠ[𝓝 0] fun x => f (x+1)) :
    ∃ g : Circle → X, ∀ x ∈ seg, f =ᶠ[𝓝 x] g ∘ spin := by
  let g := f ∘ invFunOn spin (Ioc 0 1)
  have e : EqOn f (g ∘ spin) (Ioc 0 1) :=
    fun _ hx => congrArg f (spin_bij.injOn.leftInvOn_invFunOn hx).symm
  have e0 : f =ᶠ[𝓝 0] g ∘ spin := by
    filter_upwards [k, Ioo_mem_nhds (show (-1 : ℝ) < 0 by simp) zero_lt_one] with x hx hy
    rcases lt_or_ge 0 x with h|h
    · exact e ⟨h, hy.2.le⟩
    rw [hx, e (show x+1 ∈ Ioc 0 1 from ⟨by linarith [hy.1], by linarith⟩), comp_apply, spin_period]
    rfl
  refine ⟨g, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl|h
  · exact e0
  rcases hx.2.eq_or_lt with rfl|h'
  · have t : Tendsto (fun x : ℝ => x-1) (𝓝 1) (𝓝 0) := by
      have ct : Continuous (fun x : ℝ => x-1) := by fun_prop
      simpa [ContinuousAt] using ct.continuousAt (x := 1)
    filter_upwards [t.eventually k, t.eventually e0] with x a b
    have z : spin x = spin (x-1) := spin_eq.mpr ⟨1, by simp⟩
    simp only [sub_add_cancel] at a
    rw [comp_apply, z, ← a, b]
    rfl
  · filter_upwards [Ioc_mem_nhds h h'] with y hy using e hy

variable {n : ℕ} {M : OpenManifold n} {f : ℝ → M.X} {s : Set M.X}

lemma ImmersedArc.periodic (r : ImmersedArc M f) (k : f =ᶠ[𝓝 0] fun x => f (x+1))
    (i : InjOn f (Ioc 0 1)) :
    ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span = f '' seg := by
  obtain ⟨g, e⟩ := spin_loop f k
  have cover : ∀ x : Circle, ∃ y ∈ seg, spin y = x :=
    fun _ => (image_mono Ioc_subset_Icc_self) (spin_bij.surjOn (mem_univ _))
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x _
    obtain ⟨y, hy, rfl⟩ := cover x
    exact ((r y hy).congr (e y hy)).of_localDiffeoAt_comp (spin_here y)
  · intro x _ y _
    obtain ⟨u, hu, rfl⟩ := spin_bij.surjOn (mem_univ x)
    obtain ⟨v, hv, rfl⟩ := spin_bij.surjOn (mem_univ y)
    intro he
    apply congrArg spin (i hu hv _)
    rw [(e _ (Ioc_subset_Icc_self hu)).eq_of_nhds, (e _ (Ioc_subset_Icc_self hv)).eq_of_nhds]
    exact he
  · have se : spin '' seg = CurveShape.loop.span :=
      Set.ext fun x => ⟨fun _ => trivial, fun _ => cover x⟩
    rw [← se, ← image_comp]
    exact (EqOn.image_eq fun x hx => (e x hx).eq_of_nhds).symm

private lemma unequal (i : InjOn f (Ioc 0 1)) :
    map f (𝓝[≥] 0) ≠ map f (𝓝[≤] 1) := by
  obtain ⟨d, hd, d1⟩ := exists_between (show (0 : ℝ) < 1 by simp)
  intro e
  have t : f '' Ioc d 1 ∈ map f (𝓝[≥] 0) := by
    rw [e]
    exact image_mem_map (Ioc_mem_nhdsLE d1)
  have T : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ∈ f '' Ioc d 1 :=
    nhdsWithin_mono _ Ioi_subset_Ici_self t
  have P : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 d := Ioc_mem_nhdsGT hd
  obtain ⟨x, hx, y, hy, e⟩ := (P.and T).exists
  have eq := i ⟨hd.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans d1.le⟩ e
  exact hy.1.not_ge (eq.symm ▸ hx.2)

lemma InteriorPoint.faces {a : ℝ}
    (m : InteriorPoint M s (f a)) (h : ImmersionAt R M f a)
    (l : Filter.map f (𝓝[≥] a) ≤ 𝓝[s] (f a)) :
    ∃ g : ℝ → M.X, g a = f a ∧ ImmersionAt R M g a ∧ Filter.map g (𝓝 a) = 𝓝[s] (f a) ∧
      Filter.map f (𝓝[≥] a) = Filter.map g (𝓝[≥] a) := by
  obtain ⟨c, b, e, k, C⟩ := m
  rcases split_GE h k e.symm (l.trans C.ge) with p|p
  · let t := Manifold.Collars.IncreasingDiffeo.translate (b-a)
    have ta : t a = b := by dsimp [t,Manifold.Collars.IncreasingDiffeo.translate]; linarith
    have ma : Filter.map t (𝓝 a) = 𝓝 b := ta ▸ (t.localDiffeoAt a).map
    exact ⟨c ∘ t,by simpa [ta],ImmersionAt.comp (ta.symm ▸ k) (t.localDiffeoAt a).immersionAt,
      by rw [← map_map,ma,C],
      by rw [← map_map,t.map_GE,ta,p]⟩
  · let t := Manifold.Collars.IncreasingDiffeo.translate (-b-a)
    let u := Neg.neg ∘ t
    have ta : -(t a) = b := by dsimp [t,Manifold.Collars.IncreasingDiffeo.translate]; linarith
    have ua : u a = b := ta
    have U : LocalDiffeoAt R R u a :=
      (Manifold.Collars.IncreasingDiffeo.here_neg _).comp (t.localDiffeoAt a)
    have ma : Filter.map u (𝓝 a) = 𝓝 b := ua ▸ U.map
    exact ⟨c ∘ u,by simpa [ua],ImmersionAt.comp (ua.symm ▸ k) U.immersionAt,
      by rw [← map_map,ma,C],
      by rw [← map_map]; unfold u; rw [← map_map,t.map_GE,Manifold.Collars.IncreasingDiffeo.neg_GE,ta,p]⟩

lemma ImmersedArc.close (r : ImmersedArc M f) (e : f 0 = f 1) (i : InjOn f (Ioc 0 1))
    (sub : f '' seg ⊆ s) (c : LocallyEmbedded M s (f 0)) :
    ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span = f '' seg := by
  have L := r.left sub
  have R := r.right sub
  have m : InteriorPoint M s (f 0) := c.resolve_right fun t =>
    have L' := t.ray (r _ seg_zero) L
    have R' := (show Endpoint M s (f 1) by rwa [← e]).ray' (r _ seg_one) R
    unequal i (by rw [L', R', e])
  obtain ⟨g, e0, q, C, P⟩ := m.faces (r _ seg_zero) L
  have K : map f (𝓝[≤] 1) = map g (𝓝[≤] 0) :=
    (split_LE (r _ seg_one) q (e0.trans e).symm (by rwa [C, e])).resolve_right
      (fun k => unequal i (P.trans k.symm))
  let t := Manifold.Collars.IncreasingDiffeo.translate (-1)
  have t1 : t 1 = 0 := by simp [t,Manifold.Collars.IncreasingDiffeo.translate]
  obtain ⟨f', p, p0, p1, eq, r', l, u⟩ := r.ends q
    (h := g ∘ t)
    (ImmersionAt.comp (t1.symm ▸ q) (t.localDiffeoAt _).immersionAt)
    e0 (by simp [t1, e0, e]) P.ge
    (by rw [← map_map, t.map_LE, t1, K])
  have k : f' =ᶠ[𝓝 0] fun x => f' (x+1) := by
    have ct : Tendsto (fun x : ℝ => x+1) (𝓝 0) (𝓝 1) := by
      simpa [ContinuousAt] using (show Continuous (fun x : ℝ => x+1) by fun_prop).continuousAt
        (x := 0)

    filter_upwards [l, ct.eventually u] with x a b
    rw [a, b, comp_apply, show t (x+1) = x by simp [t, Manifold.Collars.IncreasingDiffeo.translate]]
  have ip : InjOn f' (Ioc 0 1) := by
    have m : MapsTo p (Ioc 0 1) (Ioc 0 1) := fun x hx =>
      ⟨p0 ▸ p.strict hx.1, p1 ▸ p.mono hx.2⟩
    exact (i.comp p.inj.injOn m).congr (eq.mono Ioc_subset_Icc_self).symm
  have E : f' '' seg = f '' seg :=
    eq.image_eq.trans (immersedArc_image p p0 p1)
  rw [← E]
  exact r'.periodic k ip

end

end OAI.Geometry.Skein.FramedCurve
end

section

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {s : Set M.X} {x : M.X}

private lemma small_embeddedArc {g : ℝ → M.X} {a b : ℝ} (lt : a < b)
    (i : InjOn g (Icc a b)) (r : ∀ y ∈ Icc a b, ImmersionAt R M g y)
    (m : MapsTo g (Icc a b) s) (mem : g '' Icc a b ∈ 𝓝[s] x) :
    ∃ f : ℝ → M.X, EmbeddedArc M .edge f ∧ f '' seg ⊆ s ∧ f '' seg ∈ 𝓝[s] x := by
  obtain ⟨p, p0, p1⟩ := Manifold.Collars.IncreasingDiffeo.through zero_lt_one lt
  have t : MapsTo p seg (Icc a b) := fun _ h => ⟨p0 ▸ p.mono h.1, p1 ▸ p.mono h.2⟩
  exact ⟨g ∘ p, ⟨immersedArc_of p p0 p1 r, i.comp p.inj.injOn t⟩,
    (m.comp t).image_subset,by rwa [immersedArc_image p p0 p1]⟩

lemma LocallyEmbedded.embeddedArc (h : LocallyEmbedded M s x) :
    ∃ f : ℝ → M.X, EmbeddedArc M .edge f ∧ f '' seg ⊆ s ∧ f '' seg ∈ 𝓝[s] x := by
  rcases h with ⟨g,t,rfl,r,e⟩ | ⟨g,t,rfl,r,e⟩
  · obtain ⟨u, hu, i⟩ := r.local_inj
    have p : ∀ᶠ (y : ℝ) in 𝓝 t, y ∈ u ∧ ImmersionAt R M g y ∧ g y ∈ s :=
      Eventually.and hu (Eventually.and r.near
        (show s ∈ Filter.map g (𝓝 t) by rw [e]; exact self_mem_nhdsWithin))
    obtain ⟨l, v, ⟨lt, tv⟩, w⟩ := mem_nhds_iff_exists_Ioo_subset.mp p
    obtain ⟨a, la, at'⟩ := exists_between lt
    obtain ⟨b, tb, bv⟩ := exists_between tv
    have ww := (fun {x} (hx : x ∈ Icc a b) =>
      w (show x ∈ Ioo l v from ⟨la.trans_le hx.1, hx.2.trans_lt bv⟩))
    refine small_embeddedArc (at'.trans tb) (i.mono fun _ h => (ww h).1)
      (fun _ h => (ww h).2.1) (fun _ h => (ww h).2.2) ?_
    rw [← e]
    exact image_mem_map (Icc_mem_nhds at' tb)

  · obtain ⟨u, hu, i⟩ := r.local_inj
    have p : ∀ᶠ (y : ℝ) in 𝓝[≥] t, y ∈ u ∧ ImmersionAt R M g y ∧ g y ∈ s :=
      Eventually.and (nhdsWithin_le_nhds hu)
        (Eventually.and (nhdsWithin_le_nhds r.near)
          (show s ∈ Filter.map g (𝓝[≥] t) by rw [e]; exact self_mem_nhdsWithin))
    obtain ⟨b, tb, w⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp p
    refine small_embeddedArc tb (i.mono fun _ h => (w h).1)
      (fun _ h => (w h).2.1) (fun _ h => (w h).2.2) ?_
    rw [← e]
    exact image_mem_map (Icc_mem_nhdsGE tb)

lemma CompactCurve.cover (c : CompactCurve M s) :
    ∃ A : Set (ℝ → M.X), A.Finite ∧
      (∀ f ∈ A, EmbeddedArc M .edge f ∧ f '' seg ⊆ s) ∧
      ∀ x ∈ s, ∃ f ∈ A, f '' seg ∈ 𝓝[s] x := by
  refine c.compact.induction_on
    (p := fun t => ∃ A : Set (ℝ → M.X), A.Finite ∧
      (∀ f ∈ A, EmbeddedArc M .edge f ∧ f '' seg ⊆ s) ∧
      ∀ x ∈ t, ∃ f ∈ A, f '' seg ∈ 𝓝[s] x)
    ⟨∅, by simp⟩ ?_ ?_ ?_
  · rintro a b h ⟨A, fa, u, v⟩
    exact ⟨A, fa, u, fun x hx => v x (h hx)⟩

  · rintro a b ⟨A, fa, u, v⟩ ⟨B, fb, w, z⟩
    refine ⟨A ∪ B, fa.union fb, fun f h => Or.elim h (u f) (w f), ?_⟩
    rintro x (h|h)
    · exact (v x h).imp fun _ => And.imp_left Or.inl
    · exact (z x h).imp fun _ => And.imp_left Or.inr
  · intro x hx
    obtain ⟨f, h, m, u⟩ := (c.curve x hx).embeddedArc
    exact ⟨{y | f '' seg ∈ 𝓝[s] y},eventually_eventually_nhdsWithin.mpr u,
      {f},finite_singleton _,by simpa using And.intro h m,fun _ hy => ⟨_,rfl,hy⟩⟩

lemma CompactCurve.marked [T2Space M.X] (c : CompactCurve M s) :
    ∃ A : Set M.X, A.Finite ∧ ∀ x, InteriorPoint M s x →
      ∃ (f : ℝ → M.X) (a : ℝ), ImmersedArc M f ∧ f '' seg ⊆ s ∧
        f a = x ∧ a ∈ Ioo (0 : ℝ) 1 ∧ f 0 ∈ A ∧ f 1 ∈ A := by
  obtain ⟨F, ff, H, V⟩ := c.cover
  refine ⟨((· 0) '' F) ∪ ((· 1) '' F), (ff.image _).union (ff.image _), ?_⟩
  intro x m
  obtain ⟨f, h, K⟩ := V x m.mem
  obtain ⟨ch, sub⟩ := H f h
  have e : s =ᶠ[𝓝 x] (f '' seg) :=
    nhdsWithin_eq_iff_eventuallyEq.mp ((nhdsWithin_le_of_mem K).antisymm (nhdsWithin_mono _ sub))
  obtain ⟨a, ha, rfl⟩ := (m.congr e).mem
  refine ⟨f, a, ch.immersedArc, sub, rfl, ?_, Or.inl ⟨f, h, rfl⟩, Or.inr ⟨f, h, rfl⟩⟩
  have n : a ∉ CurveShape.edge.ends := fun H => (ch.endpoint H).not_interiorPoint (m.congr e)
  simp [CurveShape.ends] at n
  exact ⟨lt_of_le_of_ne ha.1 (Ne.symm n.1), lt_of_le_of_ne ha.2 n.2⟩

private lemma orient_last {A : Set M.X} {f : ℝ → M.X} (r : ImmersedArc M f) (sub : f '' seg ⊆ s)
    (cv : LocallyEmbedded M s (f 1))
    (h : ∃ (g : ℝ → M.X) (a : ℝ), ImmersedArc M g ∧ g '' seg ⊆ s ∧
      g a = f 1 ∧ a ∈ Ioo (0 : ℝ) 1 ∧ g 0 ∈ A ∧ g 1 ∈ A) :
    ∃ (g : ℝ → M.X) (a : ℝ) (p : Manifold.Collars.IncreasingDiffeo), ImmersedArc M g ∧ g '' seg ⊆
      s ∧
      a ∈ Ioo (0 : ℝ) 1 ∧ g 1 ∈ A ∧ p 1 = a ∧ f =ᶠ[𝓝[≤] 1] g ∘ p := by
  obtain ⟨g, a, q, gs, e, ha, g0, g1⟩ := h
  have ha' := Ioo_subset_Icc_self ha
  have l := q.le ha' gs
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ha.1 ha.2)] at l
  have le : map f (𝓝[≤] 1) ≤ map g (𝓝 a) := by
    rw [(show LocallyEmbedded M s (g a) by rwa [e]).full (q _ ha') l, e]
    exact r.right sub
  rcases split_LE (r _ seg_one) (q _ ha') e.symm le with u|u
  · obtain ⟨p, p1, P⟩ := (reparam_LE (r _ seg_one) (q _ ha') e.symm u.le).2
    exact ⟨g, a, p, q, gs, ha, g1, p1, P⟩
  · let b := CurveShape.edge.flip a
    have bi : CurveShape.edge.flip b = a := CurveShape.edge.invol _

    have hb : b ∈ Ioo (0 : ℝ) 1 := by
      change 1-a ∈ _
      exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have F : map CurveShape.edge.flip (𝓝[≤] b) = 𝓝[≥] a := by
      rw [← bi, Manifold.Collars.IncreasingDiffeo.map_ray
          (show LocalDiffeoAt R R CurveShape.edge.flip b from CurveShape.edge.flip_here b)
        (show CurveShape.edge.flip ⁻¹' Ici (CurveShape.edge.flip b) = Iic b by
          ext z; change (1 : ℝ)-b ≤ 1-z ↔ z ≤ b; exact sub_le_sub_iff_left _)]
    obtain ⟨p, p1, P⟩ := (reparam_LE (r _ seg_one) (q.flip _ (Ioo_subset_Icc_self hb))
      (by simp [bi,e]) (by rw [← map_map,F,u])).2
    exact ⟨_, b, p, q.flip, by rwa [flip_image'], hb, by simpa [CurveShape.flip_one], p1, P⟩

lemma ImmersedArc.grow {A : Set M.X} {f : ℝ → M.X} (r : ImmersedArc M f) (sub : f '' seg ⊆ s)
    (cv : LocallyEmbedded M s (f 1))
    (h : ∃ (g : ℝ → M.X) (a : ℝ), ImmersedArc M g ∧ g '' seg ⊆ s ∧
      g a = f 1 ∧ a ∈ Ioo (0 : ℝ) 1 ∧ g 0 ∈ A ∧ g 1 ∈ A) :
    ∃ g : ℝ → M.X, ImmersedArc M g ∧ g '' seg ⊆ s ∧
      (InjOn g seg → f '' seg ∩ A ⊂ g '' seg ∩ A) := by
  obtain ⟨g, a, p, q, gs, ha, g1, p1, e⟩ := orient_last r sub cv h
  obtain ⟨b, pb⟩ := p.onto 1
  have hb : 1 < b := p.strict.lt_iff_lt.mp (p1.symm ▸ pb.symm ▸ ha.2)
  let u (x : ℝ) := if x ≤ 1 then f x else g (p x)
  have mem x (hx : x ∈ Icc (1 : ℝ) b) : p x ∈ seg :=
    ⟨(p1.symm ▸ ha.1.le).trans (p.mono hx.1), pb ▸ p.mono hx.2⟩
  have plain x (hx : x ∈ Icc (0 : ℝ) b) : ImmersionAt R M u x ∧ u x ∈ s := by
    rcases lt_or_ge x 1 with lt|le
    · have E : f =ᶠ[𝓝 x] u :=
        (eventually_lt_nhds lt).mono fun _ hy => (if_pos hy.le).symm
      have X : x ∈ seg := ⟨hx.1, lt.le⟩
      exact ⟨(r _ X).congr E, sub ⟨x, X, E.eq_of_nhds⟩⟩
    · have E : g ∘ p =ᶠ[𝓝 x] u := by
        rcases le.eq_or_lt with rfl|lt
        · filter_upwards [eventually_nhdsWithin_iff.mp e] with y ey
          by_cases hy : y ≤ 1
          · exact (ey hy).symm.trans (if_pos hy).symm
          · exact (if_neg hy).symm
        · exact (eventually_gt_nhds lt).mono fun _ hy => (if_neg hy.not_ge).symm
      have X := mem x ⟨le, hx.2⟩
      exact ⟨((q _ X).comp (p.localDiffeoAt x).immersionAt).congr E, gs ⟨_, X, E.eq_of_nhds⟩⟩
  obtain ⟨t, t0, t1⟩ := Manifold.Collars.IncreasingDiffeo.through zero_lt_one (zero_lt_one.trans hb)
  refine ⟨u ∘ t, immersedArc_of t t0 t1 (fun x hx => (plain _ hx).1), ?_, ?_⟩
  · rw [immersedArc_image t t0 t1]; exact mapsTo_iff_image_subset.mp fun x hx => (plain _ hx).2
  intro i
  have tail : f '' seg ⊆ (u ∘ t) '' Ico 0 1 := by
    rw [image_comp, show t '' Ico 0 1 = Ico 0 b from
      (t.iso.image_Ico 0 1).trans (congrArg₂ Ico t0 t1)]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1, hx.2.trans_lt hb⟩, if_pos hx.2⟩
  refine ⟨inter_subset_inter_left _
    (tail.trans (image_mono Ico_subset_Icc_self)), fun h => ?_⟩

  have z : (u ∘ t) 1 ∈ A := by
    simpa [t1, u, hb.not_ge, pb]
  obtain ⟨x, hx, k⟩ := tail (h ⟨mem_image_of_mem _ seg_one, z⟩).1
  exact hx.2.ne (i (Ico_subset_Icc_self hx) seg_one k)

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {s : Set M.X} {x : M.X}

lemma compact_collision {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {u : Set A} {f : A → B} (c : IsCompact u) (t : ContinuousOn f u)
    (inj : ∀ x ∈ u, ∃ v ∈ 𝓝 x, InjOn f v) :
    IsCompact {z ∈ u ×ˢ u | z.1 ≠ z.2 ∧ f z.1 = f z.2} := by
  let V := {z ∈ u ×ˢ u | z.1 ≠ z.2 ∧ f z.1 = f z.2}
  have eq : V = (u ×ˢ u) ∩ closure V := by
    refine Subset.antisymm (fun _ h => ⟨h.1, subset_closure h⟩) ?_
    rintro z ⟨h, k⟩
    have p := mem_closure_iff_frequently.mp k
    refine ⟨h, fun e => ?_, ?_⟩
    · obtain ⟨v, hv, i⟩ := inj _ h.1
      obtain ⟨_, ⟨_, ne, eq⟩, hx, hy⟩ :=
        (p.and_eventually (show ∀ᶠ x in 𝓝 z, x ∈ v ×ˢ v from
          prod_mem_nhds hv (e ▸ hv))).exists
      exact ne (i hx hy eq)
    · exact tendsto_nhds_unique_of_frequently_eq
        ((t.comp continuous_fst.continuousOn (fun _ hz => hz.1)) z h)
        ((t.comp continuous_snd.continuousOn (fun _ hz => hz.2)) z h)
        (frequently_nhdsWithin_iff.mpr (p.mono fun _ hz => ⟨hz.2.2, hz.1⟩))
  change IsCompact V
  rw [eq]
  exact (c.prod c).inter_right isClosed_closure

lemma ImmersedArc.collision [T2Space M.X] {f} (r : ImmersedArc M f) (sub : f '' seg ⊆ s)
    (c : CompactCurve M s) (col : ¬InjOn f seg) :
    ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span ⊆ s := by
  let V := {z ∈ seg ×ˢ seg | z.1 ≠ z.2 ∧ f z.1 = f z.2}
  have cp : IsCompact V := compact_collision isCompact_Icc r.ct (fun x hx => (r x hx).local_inj)
  let W := V ∩ {z | z.1 ≤ z.2}
  have ne : W.Nonempty := by
    by_contra h
    apply col
    intro x hx y hy e
    by_contra n
    apply h
    exact (le_total x y).elim (fun p => ⟨(x, y), ⟨⟨hx, hy⟩, n, e⟩, p⟩)
      (fun p => ⟨(y, x), ⟨⟨hy, hx⟩, Ne.symm n, e.symm⟩, p⟩)
  obtain ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, n, e⟩, le⟩, min⟩ :=
    (cp.inter_right (isClosed_le continuous_fst continuous_snd)).exists_isMinOn ne
      (continuous_snd.sub continuous_fst).continuousOn
  obtain ⟨p, p0, p1⟩ :=
    Manifold.Collars.IncreasingDiffeo.through zero_lt_one (show a < b from lt_of_le_of_ne le n)
  have incl : Icc a b ⊆ seg := Icc_subset_Icc ha.1 hb.2
  have s' : (f ∘ p) '' seg ⊆ s := by
    rw [immersedArc_image p p0 p1]
    exact (image_mono incl).trans sub
  have i : InjOn f (Ioc a b) := by
    have no (x y) (hx : x ∈ Ioc a b) (hy : y ∈ Ioc a b)
        (e : f x = f y) (lt : x < y) : False :=
      have m : b - a ≤ y - x := min (show (x, y) ∈ W from
        ⟨⟨⟨incl (Ioc_subset_Icc_self hx), incl (Ioc_subset_Icc_self hy)⟩, lt.ne, e⟩, lt.le⟩)
      by linarith [hx.1,hy.2]
    intro x hx y hy e
    exact le_antisymm (le_of_not_gt (no y x hy hx e.symm)) (le_of_not_gt (no x y hx hy e))
  obtain ⟨g, h, eq⟩ :=
    (immersedArc_of p p0 p1 (fun x hx => r x (incl hx))).close
      (by rw [comp_apply, comp_apply, p0, p1]; exact e)
      (i.comp p.inj.injOn (fun x hx => ⟨p0 ▸ p.strict hx.1, p1 ▸ p.mono hx.2⟩)) s'
      (c.curve _ (s' (mem_image_of_mem _ seg_zero)))
  exact ⟨g, h, eq.subset.trans s'⟩

variable [T2Space M.X]

lemma CompactCurve.embeddedArc (c : CompactCurve M s) (conn : IsConnected s) :
    ∃ (j : CurveShape) (f : j.dom.X → M.X), EmbeddedArc M j f ∧ f '' j.span = s := by
  classical
  by_cases h : ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span ⊆ s
  · obtain ⟨g, ch, sub⟩ := h
    exact ⟨_, g, ch, ch.eq_of_sub c conn.2 sub (fun _ h => h.elim)⟩
  have inj {f} (r : ImmersedArc M f) (sub : f '' seg ⊆ s) : InjOn f seg :=
    by_contradiction (fun n => h (r.collision sub c n))
  obtain ⟨A, fa, cov⟩ := c.marked
  let U := {D : Set M.X | ∃ f : ℝ → M.X, ImmersedArc M f ∧ f '' seg ⊆ s ∧ f '' seg ∩ A = D}
  have fu : U.Finite := fa.powerset.subset (by
    rintro _ ⟨f, _, _, rfl⟩; exact inter_subset_right)
  obtain ⟨D, max⟩ := fu.exists_maximal (by
    obtain ⟨x, hx⟩ := conn.1
    obtain ⟨f, ch, sub, _⟩ := (c.curve x hx).embeddedArc
    exact ⟨_, f, ch.immersedArc, sub, rfl⟩)
  have last {f} (r : ImmersedArc M f) (sub : f '' seg ⊆ s) (eq : f '' seg ∩ A = D) :
      f 1 ∈ endpoints M s := by
    have cv := c.curve _ (sub (mem_image_of_mem _ seg_one))
    rcases cv with m|t
    · obtain ⟨g, rg, sg, G⟩ := r.grow sub (.inl m) (cov _ m)
      have lt := eq ▸ G (inj rg sg)
      exact False.elim (lt.2 (max.2 ⟨g, rg, sg, rfl⟩ lt.1))
    exact t
  obtain ⟨f, r, sub, eq⟩ := max.1
  have ch : EmbeddedArc M .edge f := ⟨r, inj r sub⟩
  refine ⟨.edge, f, ch, ch.eq_of_sub c conn.2 sub ?_⟩
  rintro _ (rfl|one)
  · simpa only [comp_apply, CurveShape.flip_one] using
      last r.flip (by rwa [flip_image']) (by rwa [flip_image'])
  · rw [mem_singleton_iff] at one
    subst one
    exact last r sub eq

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {s : Set M.X} {x : M.X}

structure Strands (M : OpenManifold n) {ι : Type} (j : ι → CurveShape)
    (f : ∀ i, (j i).dom.X → M.X) :
    Prop where
  embeddedArc : ∀ i, EmbeddedArc M (j i) (f i)
  sep : Pairwise (fun i k => Disjoint (f i '' (j i).span) (f k '' (j k).span))

def route {X : Type} {ι : Type} (j : ι → CurveShape) (f : ∀ i, (j i).dom.X → X) : Set X :=
  ⋃ i, f i '' (j i).span

lemma CompactCurve.component_germ (c : CompactCurve M s) (hx : x ∈ s) :
    s =ᶠ[𝓝 x] connectedComponentIn s x := by
  obtain ⟨f, ch, sub, mem⟩ := (c.curve x hx).embeddedArc
  have sub' : f '' seg ⊆ connectedComponentIn s x :=
    ch.connected.2.subset_connectedComponentIn (mem_of_mem_nhdsWithin hx mem) sub
  exact nhdsWithin_eq_iff_eventuallyEq.mp
    ((nhdsWithin_le_of_mem (mem_of_superset mem sub')).antisymm
      (nhdsWithin_mono _ (connectedComponentIn_subset ..)))

lemma CompactCurve.component (c : CompactCurve M s) (hx : x ∈ s) :
    CompactCurve M (connectedComponentIn s x) := by
  constructor
  · rw [connectedComponentIn_eq_image hx]
    let := isCompact_iff_compactSpace.mp c.compact
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · intro y hy
    have m := connectedComponentIn_subset s x hy
    rw [connectedComponentIn_eq hy]
    exact (c.curve y m).congr (c.component_germ m)

lemma CompactCurve.finite (c : CompactCurve M s) : (connectedComponentIn s '' s).Finite := by
  obtain ⟨F, fin, H, V⟩ := c.cover
  refine (fin.image (fun f => connectedComponentIn s (f 0))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, h, mem⟩ := V x hx
  have e := (H f h).1.connected.2.subset_connectedComponentIn
    (mem_of_mem_nhdsWithin hx mem) (H f h).2
  exact ⟨f, h, (connectedComponentIn_eq (e (mem_image_of_mem _ seg_zero))).symm⟩

lemma CompactCurve.strands [T2Space M.X] (c : CompactCurve M s) :
    ∃ (ι : Type) (_ : Finite ι) (j : ι → CurveShape) (f : ∀ i, (j i).dom.X → M.X),
      Strands M j f ∧ route j f = s := by
  let ι := ↥(connectedComponentIn s '' s)
  have has (i : ι) :
      ∃ (j : CurveShape) (f : j.dom.X → M.X), EmbeddedArc M j f ∧ f '' j.span = i.val := by
    obtain ⟨x, hx, e⟩ := i.prop
    rw [← e]
    exact (c.component hx).embeddedArc (isConnected_connectedComponentIn_iff.mpr hx)
  choose j f ch eq using has
  refine ⟨ι, c.finite, j, f, ⟨ch, ?_⟩, ?_⟩
  · intro i k n
    rw [eq, eq]
    refine Set.disjoint_left.mpr fun x xi xk => n (Subtype.ext ?_)
    obtain ⟨a, _, e⟩ := i.prop
    obtain ⟨b, _, u⟩ := k.prop
    rw [← e] at xi ⊢
    rw [← u] at xk ⊢
    rw [connectedComponentIn_eq xi, connectedComponentIn_eq xk]
  · simp only [route, eq]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (fun x hx => ?_)
    · obtain ⟨x, h, e⟩ := i.prop
      rw [← e]
      exact connectedComponentIn_subset _ _
    · exact mem_iUnion.mpr ⟨⟨_, x, hx, rfl⟩, mem_connectedComponentIn hx⟩

lemma union_germ {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι] {u : ι → Set X}
    (c : ∀ i, IsClosed (u i)) (d : Pairwise (fun i k => Disjoint (u i) (u k)))
    {x i} (hx : x ∈ u i) :
    (⋃ k, u k) =ᶠ[𝓝 x] u i := by
  have z : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ u k → i = k := by
    refine eventually_all.mpr fun k => ?_
    by_cases e : i = k
    · exact Eventually.of_forall fun _ _ => e
    · exact ((c k).isOpen_compl.eventually_mem
        (disjoint_left.mp (d e) hx)).mono fun _ h a => (h a).elim
  filter_upwards [z] with y hy
  apply propext
  change y ∈ ⋃ k, u k ↔ y ∈ u i
  rw [mem_iUnion]
  exact ⟨fun ⟨k, h⟩ => hy k h ▸ h, fun h => ⟨i, h⟩⟩

variable {ι : Type} {j : ι → CurveShape} {f : ∀ i, (j i).dom.X → M.X}

namespace Strands

variable [Finite ι] [T2Space M.X]

lemma germ (c : Strands M j f) {i} (hx : x ∈ f i '' (j i).span) :
    route j f =ᶠ[𝓝 x] f i '' (j i).span :=
  union_germ (fun i => (c.embeddedArc i).compact.isClosed) c.sep hx

lemma endpoint (c : Strands M j f) {i y} (h : y ∈ (j i).ends) :
    Endpoint M (route j f) (f i y) :=
  ((c.embeddedArc i).endpoint h).congr
    (c.germ (mem_image_of_mem _ ((j i).ends_sub h))).symm

end Strands

lemma loops [T2Space M.X] (cp : IsCompact s) (m : ∀ x ∈ s, InteriorPoint M s x) :
    ∃ (ι : Type) (_ : Finite ι) (f : ι → Circle → M.X),
      Strands M (fun _ => .loop) f ∧ route (fun _ => .loop) f = s := by
  obtain ⟨ι, fin, j, f, h, rfl⟩ :=
    (show CompactCurve M s from ⟨cp, fun x hx => .inl (m x hx)⟩).strands
  obtain rfl : j = fun _ => .loop := by
    funext i
    cases e : j i with
    | loop => rfl
    | edge =>
      have ne : (j i).ends.Nonempty := by rw [e]; simp [CurveShape.ends]
      obtain ⟨x, hx⟩ := ne
      have t := h.endpoint hx
      exact (t.not_interiorPoint (m _ t.mem)).elim
  exact ⟨ι, fin, f, h, rfl⟩

end

end OAI.Geometry.Skein.FramedCurve

end

section

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Topology _root_.Manifold
open Set Real Filter
noncomputable section

theorem exists_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] {s t : Set M}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = 0) ∧ (∀ x ∈ t, ∀ᶠ y in 𝓝 x, f y = 1) := by
  obtain ⟨f, h, _, u, v⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed I (n := ⊤) hs ht hd
  refine ⟨(smoothTransition ∘ fun z => (3 : ℝ)*z-1) ∘ f,
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).comp_contMDiff h,
    fun x => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro x e
    have r : f x < 1/3 := by rw [(u x).mp e]; norm_num
    filter_upwards [h.continuous.continuousAt.eventually (gt_mem_nhds r)] with y j
    exact smoothTransition.zero_of_nonpos
      (show 3*f y-1 ≤ 0 by linarith [show f y < 1/3 from j])
  · intro x e
    have r : 2/3 < f x := by rw [(v x).mp e]; norm_num
    filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds r)] with y j
    exact smoothTransition.one_of_one_le
      (show 1 ≤ 3*f y-1 by linarith [show 2/3 < f y from j])

end

end OAI.Geometry.Manifold

end

section
namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Real

def towards (t z : ℝ) (s : ℝ) : ℝ := t + s * (z-t)

lemma towards.mem {a b t z : ℝ} (ht : t ∈ Ioo a b)
    (hz : z ∈ Ioo a b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    towards t z s ∈ Ioo a b := by
  change _ ∧ _ at hs ht hz
  rw [mem_Ioo]
  unfold towards
  by_cases j : z ≤ t
  · constructor
    · nlinarith
    nlinarith
  push Not at j
  constructor <;> nlinarith

lemma eventually_between {t : ℝ} {p : ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 t, p z) :
    ∀ᶠ z in 𝓝 t, ∀ s ∈ Icc (0 : ℝ) 1, p (towards t z s) := by
  obtain ⟨a,b,ht,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {z|p z} ∈ 𝓝 t from h)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz s hs
  exact e (towards.mem ht hz hs)

lemma transition_mem (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩

def smoothInterpolate (t z : ℝ) (s : ℝ) : ℝ := towards t z (smoothTransition s)

@[simp] lemma smoothInterpolate_zero (t z) : smoothInterpolate t z 0 = t := by
  simp [smoothInterpolate, towards, smoothTransition.zero]

@[simp] lemma smoothInterpolate_one (t z) : smoothInterpolate t z 1 = z := by
  simp [smoothInterpolate, towards, smoothTransition.one]

lemma smoothInterpolate_smooth (t z) : ContDiff ℝ ∞ (smoothInterpolate t z) :=
  contDiff_const.add ((smoothTransition.contDiff (n := ⊤)).mul contDiff_const)

namespace FamilyInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {f g : ℝ × M → M}

def diffeo {t} (h : FamilyInverse E f g t) : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M where
  toFun x := f (t, x)
  invFun x := g (t, x)
  left_inv := h.gf
  right_inv := h.fg
  contMDiff_toFun x := (h.smooth x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt
  contMDiff_invFun x := (h.inverse_smooth x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt

def changeTime (k : ℝ → ℝ) (f : ℝ × M → M) (p : ℝ × M) : M := f (k p.1, p.2)

lemma reparam {k : ℝ → ℝ} {t} (hk : ContDiffAt ℝ ∞ k t) (h : FamilyInverse E f g (k t)) :
    FamilyInverse E (changeTime k f) (changeTime k g) t where
  gf := h.gf
  fg := h.fg
  smooth x := (h.smooth x).comp₂ (x := (t, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := f) (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt)
    contMDiff_snd.contMDiffAt
  inverse_smooth x := (h.inverse_smooth x).comp₂ (x := (t, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := g) (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt)
    contMDiff_snd.contMDiffAt

end FamilyInverse
end
end OAI.Geometry.Skein.SeparatingCut
end

section

namespace OAI.Geometry.Manifold.AmbientIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut (TimeProductModel FamilyInverse eventually_between towards smoothInterpolate)
open Skein.SeparatingCut (transition_mem smoothInterpolate_smooth)
universe u v w
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type u} [TopologicalSpace X] [ChartedSpace F X]
structure SmoothFamily (f : ((X ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ X))) where
  step : ℝ → ((X ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ X))
  starts : step 0 = ((Diffeomorph.refl (𝓘(ℝ,F)) X ∞))
  ends : step 1 = f
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F))) 𝓘(ℝ, F) ∞ (fun x : ℝ × X => step x.1 x.2)
  smooth_inv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F))) 𝓘(ℝ, F) ∞ (fun x : ℝ × X => (step x.1).symm x.2)

namespace Operations
variable {f g : X ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ X}

def mul (γ : AmbientIsotopy.SmoothFamily f) (η : AmbientIsotopy.SmoothFamily g) :
    AmbientIsotopy.SmoothFamily (f.trans g) where
  step u := (γ.step u).trans (η.step u)
  starts := by rw [γ.starts,η.starts]; simp
  ends := by rw [γ.ends,η.ends]
  smooth := η.smooth.comp (contMDiff_fst.prodMk γ.smooth)
  smooth_inv := γ.smooth_inv.comp (contMDiff_fst.prodMk η.smooth_inv)

def inv (γ : AmbientIsotopy.SmoothFamily f) : AmbientIsotopy.SmoothFamily f.symm where
  step u := (γ.step u).symm
  starts := by rw [γ.starts]; rfl
  ends := by rw [γ.ends]
  smooth := γ.smooth_inv
  smooth_inv := γ.smooth

def FixesOn (γ : AmbientIsotopy.SmoothFamily f) (S : Set X) :=
  ∀ (u : ℝ) (x : X), x ∈ S → γ.step u x = x

lemma fixesOn_mul {γ : AmbientIsotopy.SmoothFamily f} {η : AmbientIsotopy.SmoothFamily g}
    {S : Set X} (h : FixesOn γ S) (h' : FixesOn η S) :
    FixesOn (mul γ η) S := by
  intro t x hx
  change η.step t (γ.step t x) = x; rw [h t x hx, h' t x hx]

lemma fixesOn_inv {γ : AmbientIsotopy.SmoothFamily f} {S : Set X} (h : FixesOn γ S) :
    FixesOn (inv γ) S :=
  fun u x hx =>
  (γ.step u).injective ((Diffeomorph.apply_symm_apply ..).trans (h u x hx).symm)

end Operations

def CompactlyIsotopic (f : ((X ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ X))) (U : Set X) :=
  ∃ (K : Set X) (γ : AmbientIsotopy.SmoothFamily f), IsCompact K ∧ K ⊆ U ∧ Operations.FixesOn γ Kᶜ

variable {K J U V : Set X} {f g : X ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ X}
namespace CompactlyIsotopic

protected lemma inv (h : CompactlyIsotopic f U) : CompactlyIsotopic f.symm U := by
  obtain ⟨k, γ, u, m, r⟩ := h
  exact ⟨k, Operations.inv γ, u, m, Operations.fixesOn_inv r⟩

protected lemma comp (h : CompactlyIsotopic f U) (e : CompactlyIsotopic g U) :
    CompactlyIsotopic (f.trans g) U := by
  obtain ⟨k, γ, u, m, r⟩ := h
  obtain ⟨j, η, v, w, q⟩ := e
  exact ⟨k ∪ j, Operations.mul γ η, u.union v, union_subset m w,
    Operations.fixesOn_mul
      (fun s x i => r s x (show _ from (compl_subset_compl.mpr (subset_union_left : k ⊆ k∪j)) i))
      (fun s x i => q s x (show _ from (compl_subset_compl.mpr (subset_union_right : j ⊆ k∪j)) i))⟩

end CompactlyIsotopic
open Skein.SeparatingCut (smoothInterpolate_zero smoothInterpolate_one smoothInterpolate_smooth)

namespace SmallDeformation

variable {a b : ℝ × X → X}
    (h : ∀ s, FamilyInverse F a b s)
    (d : ∀ x, a (0, x) = x)

def path : AmbientIsotopy.SmoothFamily (h 1).diffeo where
  step s := (h s).diffeo
  starts := Diffeomorph.ext d
  ends := rfl
  smooth := fun x => (h x.1).smooth x.2
  smooth_inv := fun x => (h x.1).inverse_smooth x.2

variable [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X]

lemma realize [FiniteDimensional ℝ F] {t : ℝ} {K : Set X} {a : ℝ × X → X} (e : IsCompact K)
    (p : ∀ x : X, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel F) 𝓘(ℝ, F) ∞ a y)
    (i : ∀ x, a (t, x) = x) (r : ∀ u x, x ∉ K → a (u, x) = x) :
    ∀ᶠ z in 𝓝 t, ∃ (f : ((X ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ X))) (γ : AmbientIsotopy.SmoothFamily f), Operations.FixesOn γ Kᶜ ∧
      ∀ s x, γ.step s x = a (smoothInterpolate t z s, x) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace F X
  obtain ⟨b, -, c⟩ := FamilyInverse.exists_compact_family e (fun x hx u => r u x hx) p i
  filter_upwards [eventually_between c] with z l
  let g := FamilyInverse.changeTime (smoothInterpolate t z) a; let w := FamilyInverse.changeTime (smoothInterpolate t z) b
  have h (s) : FamilyInverse F g w s := (l _ (transition_mem _)).reparam
      (smoothInterpolate_smooth t z).contDiffAt
  exact ⟨_, path h (by intro x; simp [g, FamilyInverse.changeTime, i]), fun s x k => r _ x k, fun s x => rfl⟩

end SmallDeformation

variable [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X]

structure ChartFamily {E : Type w} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (c : ℝ → SmoothPartialEquiv E F M X) (V : Set M) :
      Prop where
  isOpen : IsOpen V
  subset_source t : V ⊆ (c t).source
  smooth (t : ℝ) (x) (_ : x ∈ V) :
    ContMDiffAt (TimeProductModel E) 𝓘(ℝ, F) ∞ (fun p => c p.1 p.2) (t, x)

namespace ChartFamily
variable {E : Type w} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {c : ℝ → SmoothPartialEquiv E F M X} {V K : Set M}

variable (v : ChartFamily c V)

def interpolate (c : ℝ → SmoothPartialEquiv E F M X) (V : Set M) (t : ℝ) (ρ : X → ℝ) :
    ℝ × X → X := by
  classical exact fun p =>
    (if p.2 ∈ c t '' V then c (towards t p.1 (ρ p.2)) ((c t).symm p.2) else p.2)

include v
omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma isOpen_image (t) : IsOpen (c t '' V) :=
  (c t).isOpen_image v.isOpen (v.subset_source t)

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma interpolate_eq_id (t : ℝ) (ρ : X → ℝ) {s x} (u : s = t ∨ ρ x = 0) :
    interpolate c V t ρ (s, x) = x := by
  classical
  unfold interpolate
  split
  · rename_i h
    rw [show towards t s (ρ x) = t from u.elim (by simp +contextual [towards])
        (by simp +contextual [towards]),
      (c t).apply_symm_apply]
    obtain ⟨y, h, rfl⟩ := h
    exact (c t).mem_target (v.subset_source _ h)
  · rfl

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma interpolate_smooth {t : ℝ} {ρ : X → ℝ}
    (r : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ)
    (w : ∀ x ∉ (c t '' V), ∀ᶠ y in 𝓝 x, ρ y = 0) :
    ContMDiff (TimeProductModel F) 𝓘(ℝ, F) ∞ (interpolate c V t ρ) := by
  intro p
  by_cases h : p.2 ∈ c t '' V
  · have g : (c t).symm p.2 ∈ V ∧ p.2 ∈ (c t).target := by
      obtain ⟨x, a, eq⟩ := h
      rw [← eq, (c t).symm_apply_apply (v.subset_source _ a)]
      exact ⟨a, (c t).mem_target (v.subset_source _ a)⟩
    let f : ℝ × X → ℝ := fun j => towards t j.1 (ρ j.2)
    have y : ContMDiff (TimeProductModel F) 𝓘(ℝ, ℝ) ∞ f :=
      contMDiff_const.add ((r.comp contMDiff_snd).mul (contMDiff_fst.sub contMDiff_const))
    have j := ((c t).symm.contMDiffAt g.2).comp p
      (contMDiff_snd (I := 𝓘(ℝ, ℝ))).contMDiffAt
    refine ((v.smooth _ _ g.1).comp₂ (x := p) (f := f) (g := _ ∘ Prod.snd)
        (y p) j).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((v.isOpen_image t).mem_nhds h)] with q a
    simp [interpolate, a, f]
  refine (contMDiff_snd.contMDiffAt (x := p)).congr_of_eventuallyEq ?_
  exact (continuousAt_snd.eventually (w _ h)).mono fun _ a =>
    v.interpolate_eq_id t _ (Or.inr a)

omit v

def IsotopicNear (c : ℝ → SmoothPartialEquiv E F M X) (K : Set M) (W : Set X) (t s : ℝ) :=
  ∃ f : ((X ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ X)), CompactlyIsotopic f W ∧ ∀ x ∈ K, f ∘ c t =ᶠ[𝓝 x] c s

variable {t s d : ℝ} {W : Set X}

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma IsotopicNear.symm (h : IsotopicNear c K W t s) : IsotopicNear c K W s t :=
  let ⟨m, h, f⟩ := h
  ⟨m.symm, h.inv, fun _ i => (f _ i).symm.mono fun _ a =>
    (congrArg m.symm a).trans (m.symm_apply_apply _)⟩

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma IsotopicNear.trans (h : IsotopicNear c K W t s) (e : IsotopicNear c K W s d) :
    IsotopicNear c K W t d :=
  let ⟨m, h, f⟩ := h
  let ⟨n, j, z⟩ := e
  ⟨m.trans n, h.comp j, fun _ i => ((f _ i).fun_comp n).trans (z _ i)⟩

variable [SigmaCompactSpace X] [FiniteDimensional ℝ F] (k : IsCompact K) (e : K ⊆ V)
  (u : ∀ t, c t '' K ⊆ W) (ho : IsOpen W)
include v k e ho

lemma eventually_isotopicNear (t : ℝ) (u : c t '' K ⊆ W) :
    ∀ᶠ s in 𝓝 t, IsotopicNear c K W t s := by
  let P := c t '' K
  have p : IsCompact P :=
    k.image_of_continuousOn ((c t).continuousOn.mono (e.trans (v.subset_source _)))
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace F X
  obtain ⟨J, hJ, a, b⟩ := exists_compact_between p (ho.inter (v.isOpen_image t))
    (subset_inter u (show P ⊆ _ from image_mono e))
  obtain ⟨ρ, r, _, w, f⟩ := exists_smooth_cutoff 𝓘(ℝ, F) isOpen_interior.isClosed_compl p.isClosed
    (Set.disjoint_right.mpr fun _ j g => g (a j))
  have hb (x : X) (g : x ∉ c t '' V) : ∀ᶠ y in 𝓝 x, ρ y = 0 :=
    w x (fun j => g ((b (interior_subset j)).2))
  filter_upwards [SmallDeformation.realize (t := t) (a := interpolate c V t ρ) hJ
    (fun _ => Eventually.of_forall (v.interpolate_smooth r hb))
    (fun _ => v.interpolate_eq_id t _ (Or.inl rfl)) (fun _ x m => v.interpolate_eq_id t _ (Or.inr <|
      (w x (fun u => m (interior_subset u))).self_of_nhds))] with s l
  obtain ⟨L, γ, g, h⟩ := l
  refine ⟨L, ⟨J, γ, hJ, b.trans inter_subset_left, g⟩, fun x hx => ?_⟩
  filter_upwards [(c t).continuousAt (v.subset_source t (e hx)) |>.eventually
    (f _ (Set.mem_image_of_mem _ hx)), v.isOpen.mem_nhds (e hx)] with y l q
  rw [← γ.ends]
  simp only [comp_apply, h, smoothInterpolate_one, interpolate,
     if_pos (mem_image_of_mem _ q), l, towards, (c t).symm_apply_apply (v.subset_source t q), one_mul, add_sub_cancel]

include u in
lemma isotopicNear (t s) : IsotopicNear c K W t s := by
  let H := {x | IsotopicNear c K W t x}
  have z (t) := v.eventually_isotopicNear k e ho t (u t)
  have l : IsOpen H := isOpen_iff_mem_nhds.mpr fun x h =>
    (z x).mono fun _ r => IsotopicNear.trans h r
  have j : IsOpen Hᶜ := isOpen_iff_mem_nhds.mpr fun x h =>
    (z x).mono fun _ r g => h (IsotopicNear.trans g r.symm)
  have a : IsClopen H := ⟨isOpen_compl_iff.mp j, l⟩
  exact (Set.mem_of_subset_of_mem (a.eq_univ ⟨t, (z t).self_of_nhds⟩).ge trivial : s ∈ H)

end ChartFamily

end

end OAI.Geometry.Manifold.AmbientIsotopy

end

section

namespace OAI.Topology.Schoenflies.CircleExtension

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Real Function Complex ComplexConjugate Manifold
noncomputable section

open OAI.Geometry.Manifold.Surface Real
abbrev unitParam : ℝ→ℂ := circleMap 0 1
lemma unitParam_eq_exp : unitParam=(fun x => ((Circle.exp x):ℂ)) := funext fun x=> by change circleMap _ _ _=_; simp [circleMap]
private lemma exists_smooth_angle {f : ℝ→ℂ} (P : MapsTo f univ (sphere (0:ℂ) 1)) (h : ContDiff ℝ ∞ f) : ∃ a:ℝ→ℝ, ContDiff ℝ ∞ a ∧ unitParam ∘ a=f := by
 let g : C(ℝ,Circle) := ⟨fun x=> ⟨f x,P (mem_univ _)⟩, h.continuous.subtype_mk _⟩
 obtain ⟨b,⟨b0,U⟩,-⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 (g 0).val.arg (Circle.exp_arg (g 0))
 have hs : ∀ x, Circle.exp (b x) = g x := congrFun U
 refine ⟨b,contDiff_iff_contDiffAt.mpr (fun x=> contMDiffAt_iff_contDiffAt.mp ?_),?_⟩
 · let H := isLocalDiffeomorph_circle_exp (b x)
   let a := H.localInverse
   have K : Geometry.Manifold.Gluing.realLine.SmoothMap circleStructure g := smooth_of_circle_coe _ _ h.contMDiff
   have V : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (a ∘ g) x := ((show ContMDiffAt circleStructure.I 𝓘(ℝ,ℝ) ∞ a (g x) from (hs x) ▸ H.localInverse_contMDiffAt).comp x (K x))
   refine V.congr_of_eventuallyEq ?_
   filter_upwards [b.continuous.continuousAt (a.open_target.mem_nhds H.localInverse_mem_target)] with t j
   change _ = a (g t); rw [←hs t]; exact (H.localInverse_left_inv j).symm
 funext x
 exact (congrFun unitParam_eq_exp (b x)).trans (congrArg ((↑):Circle→ℂ) (hs x))

lemma smooth_unitParam : ContDiff ℝ ∞ unitParam := by
 rw [unitParam_eq_exp]; exact (contMDiff_iff_contDiff).1 <| smooth_circle_inclusion.comp contMDiff_circleExp
lemma deriv_unitParam_ne_zero (t:ℝ) : deriv unitParam t≠0 := by
 dsimp [unitParam]
 rw [deriv_circleMap]; exact mul_ne_zero (circleMap_ne_center (by norm_num)) Complex.I_ne_zero

structure IsPositiveAngle (f : ℝ→ℝ) : Prop where
 smooth : ContDiff ℝ ∞ f
 add_period (x:ℝ) : f (x+1)=f x+2*π
 deriv_pos (x:ℝ) : 0<deriv f x

private lemma isPositiveAngle {a:ℝ→ℝ} (h : ContDiff ℝ ∞ a) (p : Periodic (unitParam∘a) 1)
 (c : ∀ t s:ℝ,t<s→s<t+1→unitParam (a t)≠unitParam (a s))
 (v : ∀ x, 0<deriv a x) : IsPositiveAngle a := by
 let W := strictMono_of_deriv_pos v
 refine ⟨h,fun x=>?_,v⟩
 apply le_antisymm
 · by_contra! k
   obtain ⟨y,g,r⟩ := intermediate_value_Ioo (a:=x) (b:=x+1) (by linarith) h.continuous.continuousOn (show a x+2*π ∈ Ioo (a x) (a (x+1)) from ⟨by linarith [pi_pos],k⟩)
   exact c x y g.1 g.2 (by rw [r]; exact ((periodic_circleMap 0 1) (a x)).symm)
 obtain ⟨n,r⟩ := Circle.exp_eq_exp.mp (show Circle.exp (a (x+1))=Circle.exp (a x) from Subtype.ext (Eq.trans (congrFun unitParam_eq_exp _).symm ((p x).trans (congrFun unitParam_eq_exp _))))
 · have I : (0:ℤ)< n := by
     have E : (0:ℝ)< (n:ℝ)*(2*π) := by linarith [W (show x<x+1 by linarith)]
     exact_mod_cast (pos_of_mul_pos_left E (by positivity) : (0:ℝ)< n)
   rw [r]
   have I : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ) ≤ n from I)
   nlinarith [pi_pos]

def reverseParam (f : PlaneCurve) (t:ℝ) := f (-t)

private lemma isJordanCurve_reverseParam {f} (p : IsJordanCurve f) : IsJordanCurve (reverseParam f) where
 period t := by
   have H := p.period (-(t+1)); rw [show -(t+1)+1=-t by ring] at H; exact H.symm
 cont := p.cont.comp continuous_neg
 injective_mod_period t s a b := fun h=> p.injective_mod_period _ _ (by linarith : -s < -t) (by linarith) h.symm

theorem exists_positive_angle_or_reverse {f : PlaneCurve} (h : ContDiff ℝ ∞ f) (w : ∀ t, deriv f t ≠ 0)
 (p : MapsTo f univ (sphere 0 1)) (q : IsJordanCurve f) :
 ∃ a, IsPositiveAngle a ∧ (unitParam∘a=f ∨ unitParam∘a=reverseParam f) := by
 obtain ⟨a,U,eq⟩:= exists_smooth_angle p h
 have e (x) : deriv a x ≠0 := by
   intro E
   apply w x
   rw [←eq, deriv.scomp, E]
   · simp
   · exact smooth_unitParam.differentiable (by simp) _
   · exact U.differentiable (by simp) _
 rcases lt_or_gt_of_ne (Ne.symm (e 0)) with j|j
 · have V : ∀ x, 0<deriv a x := fun x=> isPreconnected_univ.lt_of_ne (U.continuous_deriv (by simp)).continuousOn (fun x _=>e x) ⟨0,mem_univ _,j⟩ (mem_univ x)
   exact ⟨a,isPositiveAngle U (eq.symm ▸ q.period) (fun x y h j k=> (eq.symm ▸ q : IsJordanCurve (unitParam∘a)).injective_mod_period x y h j k) V,Or.inl eq⟩
 let b x := a (-x)
 have U' : ContDiff ℝ ∞ b := U.comp contDiff_neg
 have E : unitParam ∘ b=reverseParam f := congrArg (fun h : PlaneCurve=> fun x:ℝ=> h (-x)) eq
 have W : ∀ x, deriv b x = -(deriv a (-x)) := fun x=>by
   change deriv (a∘ _) x=_; rw [deriv_comp]
   · simp
   · apply U.differentiable (by simp)
   · fun_prop
 have V : ∀ x, deriv a x < 0 := fun x=> isPreconnected_univ.gt_of_ne (U.continuous_deriv (by simp)).continuousOn (fun x _=>e x) ⟨0,mem_univ _,j⟩ (mem_univ x)
 exact ⟨b,isPositiveAngle U' (E.symm ▸ (isJordanCurve_reverseParam q).period) (fun x y h j k=> (E.symm ▸ isJordanCurve_reverseParam q : IsJordanCurve (unitParam∘b)).injective_mod_period x y h j k)
   (fun x=> by rw [W]; linarith [V (-x)]), Or.inr E⟩
namespace IsPositiveAngle
variable {a b : ℝ→ℝ} (h : IsPositiveAngle a) (g : IsPositiveAngle b)

include h in
lemma regular_unitParam_comp : IsJordanCurve (unitParam∘a) ∧ ∀ x, deriv (unitParam∘a) x ≠0 := by
 have j := strictMono_of_deriv_pos h.deriv_pos
 constructor
 · refine ⟨fun t=>?_,smooth_unitParam.continuous.comp h.smooth.continuous,?_⟩
   · unfold comp; rw [h.add_period]; exact periodic_circleMap _ _ _
   intro x y e r f
   have u : |a x-a y|<2*π := by rw [abs_of_neg (sub_neg.mpr (j e))]; linarith [j r,h.add_period x]
   exact (j e).ne (eq_of_circleMap_eq (by norm_num : (1:ℝ)≠0) u f)
 intro x
 rw [deriv.scomp]
 · exact smul_ne_zero (h.deriv_pos x).ne' (deriv_unitParam_ne_zero _)
 · exact smooth_unitParam.differentiable (by simp) _
 exact h.smooth.differentiable (by simp) _

private def interpolateAngle (t : ℝ) (a b : ℝ→ℝ) := fun x=> Real.smoothTransition t * b x + (1-Real.smoothTransition t) * a x

include h g
private lemma interpolate (t:ℝ) : IsPositiveAngle (interpolateAngle t a b) where
 smooth := (contDiff_const.mul g.smooth).add (contDiff_const.mul h.smooth)
 add_period x := by unfold interpolateAngle; rw [h.add_period,g.add_period]; ring
 deriv_pos x := by
   let v := Real.smoothTransition t
   have R : v≤1 := Real.smoothTransition.le_one t
   have L : 0 ≤ v := Real.smoothTransition.nonneg t
   change 0< deriv (fun x=> v * b x + (1-v)*a x) x
   have e := h.deriv_pos x; have q := g.deriv_pos x
   rw [deriv_fun_add,deriv_const_mul _ (g.smooth.differentiable (by simp) _),deriv_const_mul _ (h.smooth.differentiable (by simp) _)]
   · rcases L.eq_or_lt with m|m
     · rw [←m]; simpa using e
     exact add_pos_of_pos_of_nonneg (mul_pos m q) (mul_nonneg (sub_nonneg.mpr R) e.le)
   exacts [((g.smooth.differentiable (by simp) _).const_mul _), ((h.smooth.differentiable (by simp) _).const_mul _)]

theorem exists_diffeomorph (U : Set ℂ) (v : sphere (0:ℂ) 1 ⊆ interior U) :
 ∃ A:PlaneDiffeomorph, IsotopicToIdIn A U ∧ ∀ x, A (unitParam (a x))=unitParam (b x) := by
 let Γ (x:ℝ×ℝ) := unitParam (interpolateAngle x.1 a b x.2)
 have D : IsRegularFamily Γ := fun t=> (interpolate h g t).regular_unitParam_comp
 have V : ContDiff ℝ ∞ Γ := smooth_unitParam.comp
   (((Real.smoothTransition.contDiff.comp contDiff_fst).mul (g.smooth.comp contDiff_snd)).add
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul (h.smooth.comp contDiff_snd)))
 obtain ⟨m,M,F⟩:= ambientIsotopicIn D V (U:=U) (J:=unitIntervalSet) isPreconnected_Icc
   (fun x _=> v (circleMap_mem_sphere _ zero_le_one _)) 0 1 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
 exact ⟨m,M,fun x=> by simpa [Γ,interpolateAngle] using F x⟩
end IsPositiveAngle

def standardAngle : ℝ → ℝ := fun t=>2*π*t
def standardCircle := unitParam ∘ standardAngle
theorem isPositiveAngle_standard : IsPositiveAngle standardAngle := ⟨contDiff_const.mul contDiff_id,fun _=>by unfold standardAngle; ring, fun y=> by unfold standardAngle; rw [deriv_const_mul _ differentiableAt_id, deriv_id'']; positivity⟩
lemma deriv_standardCircle_ne_zero : ∀ x, deriv standardCircle x≠0 := isPositiveAngle_standard.regular_unitParam_comp.2
lemma isJordanCurve_standardCircle : IsJordanCurve standardCircle := isPositiveAngle_standard.regular_unitParam_comp.1
lemma smooth_standardCircle : ContDiff ℝ ∞ standardCircle := smooth_unitParam.comp isPositiveAngle_standard.smooth
lemma range_standardCircle : range standardCircle=sphere (0:ℂ) 1 := by
 unfold standardCircle; rw [range_comp]
 have H : range standardAngle=univ := eq_univ_iff_forall.mpr (fun x=> ⟨x/(2*π), by unfold standardAngle; field_simp⟩)
 simp [H,unitParam,image_univ,range_circleMap]

theorem exists_circle_reparametrization {g : PlaneCurve} (S : ContDiff ℝ ∞ g) (p : MapsTo g univ (sphere (0:ℂ) 1))
 (d : ∀ t, deriv g t≠0) (v : IsJordanCurve g) (U : Set ℂ) (W : sphere (0:ℂ) 1 ⊆ interior U) :
    ∃ A: PlaneDiffeomorph, IsotopicToIdIn A U ∧ (A∘ standardCircle=g ∨ A ∘ standardCircle = reverseParam g) := by
 obtain ⟨a,q,r⟩ := exists_positive_angle_or_reverse S d p v
 obtain ⟨A,m,h⟩ := isPositiveAngle_standard.exists_diffeomorph q _ W
 exact ⟨A,m,(funext h : ⇑A ∘ standardCircle = unitParam ∘ a).symm ▸ r⟩

end

end OAI.Topology.Schoenflies.CircleExtension

namespace OAI.Topology.Schoenflies.CircleExtension

open Function Set Filter _root_.Topology TopologicalSpace Manifold Metric
open scoped ContDiff _root_.Topology NNReal Manifold
noncomputable section

open OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isOpen_image {f : E→E} {S : Set E} (h : IsOpen S)
 (p : ∀ x∈S, IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) : IsOpen (f '' S) := by
 refine isOpen_iff_mem_nhds.mpr ?_
 rintro y ⟨x,a,rfl⟩
 have U : IsLocalHomeomorphOn f S := IsLocalDiffeomorphOn.isLocalHomeomorphOn (show IsLocalDiffeomorphOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f S from fun u => p u.val u.prop)
 rw [← U.map_nhds_eq a]; exact image_mem_map (h.mem_nhds a)

omit [FiniteDimensional ℝ E] in
lemma exists_chart {f : E→E} {S : Set E} (h : IsOpen S)
 (p : ∀ x∈S, IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) (u : InjOn f S) :
    ∃ g : Geometry.Manifold.SmoothPartialEquiv E E E E, g.source=S ∧ (g : E→E)=f := by
 classical
 let e := u.toPartialEquiv f S
 have t : e.target=f '' S := rfl
 have Z := isOpen_image h p
 have R : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := fun y r=> by
   let x := e.symm y
   have B : x ∈ S := e.map_target r
   let L := p x B
   have K : f x=y := e.right_inv r
   apply ContMDiffAt.contMDiffWithinAt
   refine (show ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L.localInverse y from K ▸ L.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
   have O : (L.localInverse : E→E) y=x := K ▸ L.localInverse_left_inv L.localInverse_mem_target
   filter_upwards [Z.mem_nhds r, L.localInverse_open_source.mem_nhds (K ▸ L.localInverse_mem_source),
      (show L.localInverse ⁻¹' S ∈ 𝓝 y from K ▸ L.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (h.mem_nhds (show L.localInverse (f x) ∈ S from by rw [K,O]; exact B)))] with z ez vz uz
   exact u (e.map_target ez) uz ((show f (e.symm z)=z from e.right_inv ez).trans (L.localInverse_right_inv vz).symm)
 let g : Geometry.Manifold.SmoothPartialEquiv E E E E := ⟨e,h,Z,fun x hx=> (p x hx).contMDiffAt.contMDiffWithinAt, R⟩
 exact ⟨g,rfl,rfl⟩

variable {f : ℝ × E → E} {J : Set ℝ} {K : Set E}
private abbrev graphFamily (f : ℝ × E→ E) (p : ℝ × E) := (p.1, f p)

def IsRegularOn (f : ℝ × E→ E) (U : Set (ℝ × E)) := ∀ p ∈ U,
  (∀ᶠ s in 𝓝 p, ContDiffAt ℝ ∞ f s) ∧
  Injective (fderiv ℝ (fun x => f (p.1,x)) p.2)

omit [FiniteDimensional ℝ E] in
private lemma injective_fderiv_graphFamily {r : ℝ × E} (p : ContDiffAt ℝ ∞ f r) (h : Injective (fderiv ℝ (fun x => f (r.1,x)) r.2)) :
 Injective (fderiv ℝ (graphFamily f) r) := by
 let D := fderiv ℝ f r
 let L := fderiv ℝ (graphFamily f) r
 let R := fderiv ℝ (fun x => f (r.1,x)) r.2
 have j := (p.differentiableAt (by simp))
 have κ : L=(ContinuousLinearMap.fst ..).prod D := by rw [show L=fderiv ℝ (graphFamily f) r from rfl]; erw [DifferentiableAt.fderiv_prodMk differentiableAt_fst j,fderiv_fst]
 have RJ (v : E) : R v=D (0,v) := by
   have E : R=D.comp (ContinuousLinearMap.inr ..) := by
     have y := (HasFDerivAt.comp r.2 j.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜:=ℝ) r.1 r.2))
     exact y.fderiv
   rw [E]; rfl

 have z (x) (p : L x=0) : x=0 := by
   have G : x.1=0 := congrArg Prod.fst (κ ▸ p)
   have d : R x.2=0 := (RJ x.2).trans (by
     have H : ((0:ℝ),x.2)=x := Prod.ext G.symm rfl
     rw [H]; exact congrArg Prod.snd (κ ▸ p))
   exact Prod.ext G (h (d.trans (map_zero R).symm))
 exact fun a b e=> sub_eq_zero.mp (z (a-b) ((map_sub L ..).trans (sub_eq_zero.mpr e)))

omit [FiniteDimensional ℝ E] in
private lemma injective_fderiv_slice {r : ℝ × E} (p : ContDiffAt ℝ ∞ f r) (h : Injective (fderiv ℝ (graphFamily f) r)) :
 Injective (fderiv ℝ (fun x => f (r.1,x)) r.2) := by
 let D := fderiv ℝ f r
 let L := fderiv ℝ (graphFamily f) r
 let R := fderiv ℝ (fun x => f (r.1,x)) r.2
 have j := (p.differentiableAt (by simp))
 have κ : L=(ContinuousLinearMap.fst ..).prod D := by rw [show L=fderiv ℝ (graphFamily f) r from rfl]; erw [DifferentiableAt.fderiv_prodMk differentiableAt_fst j,fderiv_fst]
 have RJ (v : E) : R v=D (0,v) := DFunLike.congr_fun (show R=D.comp (ContinuousLinearMap.inr ..) from
   (HasFDerivAt.comp r.2 j.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜:=ℝ) r.1 r.2)).fderiv) v
 intro u v e
 suffices I : D (0,u)=D (0,v) from congrArg Prod.snd (h (show L (0,u)=L (0,v) from κ.symm ▸ Prod.ext rfl I))
 exact (RJ u).symm.trans (e.trans (RJ v))
private lemma isInvertible_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : E →L[ℝ] E) (h : Function.Injective L) : L.IsInvertible := by
 exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨h,LinearMap.surjective_of_injective h⟩).toContinuousLinearEquiv, rfl⟩
private lemma eventually_injective_fderiv {r : ℝ × E} (η : ∀ᶠ s in 𝓝 r, ContDiffAt ℝ ∞ f s) (v : Injective (fderiv ℝ (graphFamily f) r)) :
   ∀ᶠ s in 𝓝 r, Injective (fderiv ℝ (graphFamily f) s) := by
 obtain ⟨d,e⟩ := isInvertible_of_injective _ v
 have H : ∀ᶠ s in 𝓝 r, (fderiv ℝ (graphFamily f) s).IsInvertible := by
   apply ((contDiffAt_fst.prodMk (mem_of_mem_nhds η) : ContDiffAt ℝ ∞ (graphFamily f) r).continuousAt_fderiv (by simp)).eventually
   rw [←e]; exact d.nhds
 filter_upwards [H] with s h; obtain ⟨l,q⟩:=h; rw [←q]; exact l.injective

lemma exists_regular_neighborhood (JH : IsCompact J) (KX : IsCompact K) (h : IsRegularOn f (J ×ˢ K))
 (inj : ∀ t∈J, InjOn (fun x=> f (t,x)) K) :
   ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ IsRegularOn f (J ×ˢ V) ∧ (∀ t∈J, InjOn (fun x=> f (t,x)) V) := by
 have U (x : ℝ × E) (k : x ∈ J ×ˢ K) : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ×E) 𝓘(ℝ,ℝ×E) ∞ (graphFamily f) x := by
   have W := h x k; obtain ⟨w,v⟩:=W
   exact Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv (w.mono (fun x t=> contDiffAt_fst.prodMk t)) (isInvertible_of_injective _ (injective_fderiv_graphFamily (mem_of_mem_nhds w) v))
 have V : InjOn (graphFamily f) (J ×ˢ K) := by
   rintro ⟨t,x⟩ p ⟨s,y⟩ q e
   obtain rfl : t=s := congrArg Prod.fst e
   exact Prod.ext rfl (inj t p.1 p.2 q.2 (congrArg Prod.snd e))
 obtain ⟨W,S,w⟩ := V.exists_mem_nhdsSet (JH.prod KX)
    (fun x k=> (U x k).contMDiffAt.continuousAt) (fun x k=> by
       obtain ⟨R,C,i⟩ := U x k
       exact ⟨ R.source,R.open_source.mem_nhds C, Geometry.Manifold.PartialDiffeomorph.injOn_source R |>.congr i.symm⟩)
 obtain ⟨y,b,j,m⟩:=mem_nhdsSet_iff_exists.mp S
 let C : Set (ℝ × E) := {x | ContDiffAt ℝ ∞ f x}
 let D : Set (ℝ × E) := {x | Injective (fderiv ℝ (graphFamily f) x)}
 have M : J ×ˢ K ⊆ interior (y ∩ (C ∩ D)) := fun x q=> by
    have Q := h x q
    exact mem_interior_iff_mem_nhds.2 (Filter.inter_mem (b.mem_nhds (j q)) (inter_mem Q.1 (eventually_injective_fderiv Q.1 (injective_fderiv_graphFamily (mem_of_mem_nhds Q.1) Q.2))))
 obtain ⟨T,V,t,v,S,p,z⟩:= generalized_tube_lemma JH KX isOpen_interior M
 refine ⟨V,v,p,fun x I=> ⟨mem_of_superset (isOpen_interior.mem_nhds (z (Set.prod_mono S (show V ⊆ V from Set.Subset.refl _) I))) (fun x q=> (interior_subset q).2.1),?_⟩,?_⟩
 · have C := interior_subset (z (Set.prod_mono S (show V ⊆ V from Set.Subset.refl _) I))
   exact injective_fderiv_slice C.2.1 C.2.2
 rintro t h x k y K E; exact congrArg Prod.snd (w (m (interior_subset (z (Set.mk_mem_prod (S h) k))).1) (m (interior_subset (z (Set.mk_mem_prod (S h) K))).1) (Prod.ext rfl E))
open OAI.Geometry.Skein.SeparatingCut

theorem extend_family (H : IsRegularOn f ((Set.Icc (0:ℝ) 1) ×ˢ K)) (w : ∀ t∈Icc (0:ℝ) 1, InjOn (fun x=> f (t,x)) K)
  (u : IsCompact K) {W : Set E} (v : IsOpen W) (m : MapsTo f ((Icc (0:ℝ) 1) ×ˢ K) W) :
    ∃ g : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E, CompactlyIsotopic g W ∧ ∀ x∈K, g ∘ (fun x=> f (0,x)) =ᶠ[𝓝 x] fun x=> f (1,x) := by
 obtain ⟨V,z,q,U,p⟩ := exists_regular_neighborhood isCompact_Icc u H w
 let c : ℝ→ℝ := Real.smoothTransition
 have C (t) : c t ∈ Icc (0:ℝ) 1 := transition_mem t
 have C0 : c 0=0 := by simp [c]
 have C1 : c 1=1 := by simp [c]
 have xx (t : ℝ) : ∃ g : Geometry.Manifold.SmoothPartialEquiv E E E E, g.source=V ∧ (g:E→E)= fun x=> f (c t,x) := by
   refine exists_chart z (fun x k=>?_) (p _ (C t))
   let s : ℝ×E := (c t,x)
   obtain ⟨w,u⟩:= U s ⟨C t,k⟩
   exact Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv ((show ContinuousAt (fun x=> (c t,x)) x from by fun_prop).eventually w |>.mono (fun y g=>g.comp y (contDiffAt_const.prodMk contDiffAt_id))) (isInvertible_of_injective _ u)
 choose g i e using xx
 have R : ChartFamily g V := {
   isOpen := z
   subset_source := fun t=> le_of_eq (i t).symm
   smooth := fun t x hx=> by
     rw [show (fun p:ℝ×E => g p.1 p.2)=fun p : ℝ×E=> f (c p.1,p.2) from funext (fun u=> congrFun (e u.1) u.2)]
     exact (show ContDiffAt ℝ ∞ f (c t,x) from mem_of_mem_nhds (U (c t,x) ⟨C _,hx⟩).1).contMDiffAt.comp (t,x) ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd).contMDiffAt
 }
 obtain ⟨a,k,V⟩:= R.isotopicNear (K:=K) u q (W:=W) (fun t=> by rintro _ ⟨x,w,rfl⟩; rw [e t]; exact m ⟨C _,w⟩) v 0 1
 exact ⟨a,k,fun x m=>by simpa [e,C0,C1] using (V x m)⟩

end

end OAI.Topology.Schoenflies.CircleExtension

namespace OAI.Topology.Schoenflies.CircleExtension

open Function Set Filter _root_.Topology TopologicalSpace Manifold Metric Real
open scoped ContDiff _root_.Topology NNReal Manifold
open scoped RealInnerProductSpace
noncomputable section

open OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E→E}

omit [FiniteDimensional ℝ E] in
lemma fderiv_tangent (u : EqOn f id (sphere (0:E) 1)) {x : E} (a : x∈(sphere (0:E) 1)) (p : DifferentiableAt ℝ f x) (y:E) (h : ⟪x,y⟫=0) :
 fderiv ℝ f x y=y := by
 have H := mem_sphere_zero_iff_norm.mp a
 let c (t:ℝ) := x+t • y
 have c0 : c 0=x := by simp [c]
 have J : HasDerivAt c y 0  := by
   exact (zero_add y) ▸ (show HasDerivAt c (0+y) 0 from ((hasDerivAt_const (𝕜:=ℝ) 0 x).add (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y) : HasDerivAt (fun t:ℝ=>t • y) y 0)))
 have K : HasDerivAt (fun t=> ‖c t‖) 0 0 := by
   have A0 : ‖c 0‖^2 ≠ 0 := by simp [c0,H]
   simpa [norm_nonneg,c0,h] using J.norm_sq.sqrt A0
 let k (t:ℝ) := ‖c t‖⁻¹ • c t
 have e : k 0=x := by simp [k,c0,H]
 have t : HasDerivAt k y 0 := by
   have q : HasDerivAt _ _ _ := (K.inv (by simp [c0,H])).smul J
   change HasDerivAt k _ _ at q
   simpa [c0,H] using q
 have g : f ∘ k =ᶠ[𝓝 0] k := by
   have q : ∀ᶠ v in 𝓝 0, 0 < ‖c v‖ := (J.continuousAt.norm (isOpen_Ioi.mem_nhds (show 0 < ‖c 0‖ from by rw [c0,H]; norm_num)))
   · filter_upwards [q] with z hz
     exact u (mem_sphere_zero_iff_norm.mpr (by unfold k; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']))
 calc
 _ = deriv (f∘k) 0 := ((show HasDerivAt (f ∘ k) (fderiv ℝ f x y) 0 from (show HasFDerivAt f (fderiv ℝ f x) (k 0) from (by rw [e]; exact p.hasFDerivAt)).comp_hasDerivAt _ t).deriv).symm
 _ = deriv k 0 := EventuallyEq.deriv_eq g
 _ = _ := t.deriv

omit [FiniteDimensional ℝ E] in
lemma radial_derivative_pos (u : EqOn f id (sphere (0:E) 1)) {x : E} (a : x∈(sphere (0:E) 1)) (p : DifferentiableAt ℝ f x)
 (i : Injective (fderiv ℝ f x))
 (q : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f ((1-t) • x)‖ ≤ 1) : 0 < ⟪x,fderiv ℝ f x x⟫ := by
 have f0 : f x=x:= u a
 let c (t:ℝ) := (1-t) • x
 have e : c 0=x := by simp [c]
 have h : HasDerivAt c (-x) 0 := by simpa [c] using (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).smul_const x)
 let F := fderiv ℝ f x
 have k : HasDerivAt (f∘c) (-F x) 0 := by
   rw [←map_neg]; exact (show HasFDerivAt f F (c 0) from e.symm ▸ p.hasFDerivAt).comp_hasDerivAt _ h
 have R (t:ℝ) : True := trivial
 let w (t:ℝ) := ‖f (c t)‖^2
 have K : HasDerivAt w (-(2*⟪x,F x⟫)) 0 := by
   simpa [comp_def,e,f0,w] using k.norm_sq
 have J := mem_sphere_zero_iff_norm.mp a
 have b : w 0=1 := by simp [w,e,f0,J]
 have ℓ : -(2*⟪x,F x⟫) ≤ 0 := by
   apply le_of_tendsto_of_tendsto (K.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)) tendsto_const_nhds
   filter_upwards [q, self_mem_nhdsWithin] with t ht i
   change slope w (0:ℝ) t ≤ 0
   rw [slope_def_field,b]
   refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (sub_nonneg.mpr (le_of_lt (show 0<t from i)))
   dsimp only [w]; nlinarith [norm_nonneg (f (c t)), (show ‖f (c t)‖ ≤ 1 from ht)]
 have L : 0 ≤ ⟪x,F x⟫ := by linarith
 refine lt_of_le_of_ne L fun hh=> ?_
 have E := fderiv_tangent u a p (F x) hh.symm
 have t : F x=x := i E
 rw [t,real_inner_self_eq_norm_sq,J] at hh
 linarith

omit [FiniteDimensional ℝ E] in
private lemma kernel_trivial {t : ℝ} (x v:E) (f : E→L[ℝ] E)
 (a : ‖x‖=1) (u : 0< ⟪x,f x⟫) (y : ∀ z:E,⟪x,z⟫=0→f z=z) (w : t∈Icc 0 1)
 (e : t • f v + (1-t)• v=0) : v=0 := by
 have J : ⟪x,v⟫=0 := by
   have K : ⟪x,v-⟪x,v⟫•x⟫=0 := by rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,a]; simp
   have T := congrArg (fun z:E => ⟪x,z⟫) (y _ K); rw [K,map_sub,map_smul,inner_sub_right,inner_smul_right] at T
   have V : ⟪x,t • f v+(1-t)•v⟫=0:= by rw [e]; simp
   rw [inner_add_right,inner_smul_right,inner_smul_right] at V
   change _ * _ + _ * _=0 at V
   have g : t*⟪x,f x⟫+(1-t)>0:= by
     by_cases h : t=0
     · rw [h]; norm_num
     exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne w.1 (Ne.symm h)) u) (sub_nonneg.mpr w.2)
   apply (mul_eq_zero.mp (show (t*⟪x,f x⟫+(1-t))*⟪x,v⟫=0 from ?_)).resolve_left g.ne'
   rw [sub_eq_zero] at T
   rw [T] at V; rw [add_mul,mul_assoc,mul_comm ⟪x,f x⟫ _]; exact V
 rw [y _ J, ←add_smul, show t+(1-t)=1 by ring,one_smul] at e
 exact e

private def interpolateId (f : E→E) (p : ℝ× E) := p.1 • f p.2 + (1-p.1) • p.2

variable {U : Set E}
include E

theorem exists_extension_fixing_sphere (a : ∀ x∈(sphere (0:E) 1), ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (u : EqOn f id (sphere (0:E) 1))
 (b : ∀ x∈(sphere (0:E) 1), 0<⟪x,fderiv ℝ f x x⟫) (k : IsOpen U) (m : (sphere (0:E) 1) ⊆ U) :
    ∃ g : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E, CompactlyIsotopic g U ∧ ∀ x∈(sphere (0:E) 1), ↑g =ᶠ[𝓝 x] f := by
 have W (x:E) (t:ℝ) (h : x∈(sphere (0:E) 1)) : interpolateId f (t,x)=x := by
   unfold interpolateId; dsimp only
   rw [show f x=x from u h,←add_smul]; rw [show t+(1-t)=1 by ring,one_smul]
 have p : IsRegularOn (interpolateId f) (Icc (0:ℝ) 1 ×ˢ (sphere (0:E) 1)) := fun ⟨t,x⟩ ⟨T,X⟩ => by
   have R:= a x X; have v := b x X; have A := mem_sphere_zero_iff_norm.mp X
   constructor
   · filter_upwards [continuousAt_snd.eventually R] with y h
     exact (contDiffAt_fst.smul ((show ContDiffAt ℝ ∞ f y.2 from h).comp y contDiffAt_snd)).add ((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd)
   let L := t • fderiv ℝ f x + (1-t) • ContinuousLinearMap.id ℝ E
   have d : DifferentiableAt ℝ f x := (show ContDiffAt ℝ ∞ f x from mem_of_mem_nhds R).differentiableAt (by simp)
   rw [show fderiv ℝ (fun z => interpolateId f (t,z)) x=L from ((d.hasFDerivAt.const_smul t).add ((hasFDerivAt_id x).const_smul (1-t))).fderiv]
   have g (y) (k : L y=0) : y=0 := kernel_trivial x y _ A v (fderiv_tangent u X d) T k
   exact fun r s p=> sub_eq_zero.mp (g (r-s) ((map_sub L r s).trans (sub_eq_zero.mpr p)))
 obtain ⟨g,z,t⟩ := extend_family p (fun t w x h y m k=> Eq.trans (W x t h).symm (k.trans (W y t m))) (isCompact_sphere ..) k (by rintro ⟨t,x⟩ ⟨w,h⟩; exact (W x t h).symm ▸ m h)
 exact ⟨g,z,fun x i=> by simpa [comp_def,interpolateId] using t x i⟩

end

end OAI.Topology.Schoenflies.CircleExtension

namespace OAI.Topology.Schoenflies.CircleExtension

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Real Function Complex ComplexConjugate Manifold
noncomputable section

open OAI.Geometry.Manifold.Surface Real OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy OAI.Geometry.Manifold.PartialDiffeomorph

abbrev unitCircle := sphere (0:ℂ) 1
abbrev unitDisk := Metric.closedBall (0:ℂ) 1
variable {A : Set ℂ} {f : ℂ→ℂ}

lemma mapsTo_unitDisk {e : ℂ ≃ₜ ℂ} (p : MapsTo e unitCircle unitCircle) : MapsTo e unitDisk unitDisk := by
 obtain ⟨x,hx,j⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn (nonempty_closedBall.mpr zero_le_one) (continuous_norm.comp e.continuous).continuousOn
 intro y h
 apply mem_closedBall_zero_iff.mpr
 have M : x∈ unitCircle := by
   by_contra v
   let r := ‖e x‖
   have u := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) (mt mem_sphere_zero_iff_norm.mpr v)
   let Q := e '' Metric.ball (0:ℂ) 1
   have g : e x ∈ Q := mem_image_of_mem _ (mem_ball_zero_iff.mpr u)
   have vu : e x ∈ interior (Metric.closedBall (0:ℂ) r) := by
      refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((e.isOpenMap _ isOpen_ball).mem_nhds g) ?_)
      rintro _ ⟨y,T,rfl⟩; exact mem_closedBall_zero_iff.mpr (j (Metric.ball_subset_closedBall T))
   rw [interior_closedBall'] at vu; exact lt_irrefl _ (mem_ball_zero_iff.mp vu)
 exact (show ‖e y‖≤ ‖e x‖ from j h).trans (mem_sphere_zero_iff_norm.mp (p M)).le

private lemma exists_diffeomorph_on_circle (g : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ) (a : unitCircle ⊆ g.source)
 (h : g '' unitCircle = unitCircle) : ∃ d: PlaneDiffeomorph, EqOn d g unitCircle := by
 let z : PlaneCurve := ⇑g ∘ standardCircle
 have P (x) : standardCircle x∈unitCircle := (show Set.range standardCircle ⊆ unitCircle from range_standardCircle.le) (mem_range_self _)
 have U : MapsTo z univ unitCircle := fun x _=> h ▸ mem_image_of_mem _ (P x)
 have k (x : ℂ) (u : x∈unitCircle) : ContDiffAt ℝ ∞ g x := (g.contMDiffAt (a u)).contDiffAt
 have j : ContDiff ℝ ∞ z := contDiff_iff_contDiffAt.mpr fun x=> (k _ (P x)).comp x smooth_standardCircle.contDiffAt
 have E : ∀ x, deriv z x≠0 := fun x q => deriv_standardCircle_ne_zero x ?_
 · obtain ⟨D,s,e|e⟩:= exists_circle_reparametrization j U E (⟨fun t=> congrArg g (isJordanCurve_standardCircle.period t), j.continuous, fun x y p q U=> isJordanCurve_standardCircle.injective_mod_period x y p q (g.injOn_source (a (P x)) (a (P y)) U) ⟩) univ (by simp)
   case inl =>
    refine ⟨D,fun x hx=>?_⟩
    obtain ⟨t,rfl⟩ := (show unitCircle⊆ range standardCircle from range_standardCircle.ge) hx
    exact congrFun e t
   case inr =>
    refine ⟨Complex.conjCLE.toDiffeomorph.trans D,fun x hx=>?_⟩
    obtain ⟨t,rfl⟩ := (show unitCircle⊆ range standardCircle from range_standardCircle.ge) hx
    have K : (conj (standardCircle t))=standardCircle (-t) := by
      unfold standardCircle; dsimp only [Function.comp_apply]; rw [show conj _= _ from conj_circleMap_zero _ _, show -(standardAngle t) = standardAngle (-t) from by unfold standardAngle; ring]
    have L : D (standardCircle (-t))=z t := by change (D ∘ standardCircle) (-t)=_; rw [e]; simp [reverseParam]
    exact (congrArg D K).trans L
 let e := g.symm
 let r := standardCircle x
 have hp := a (P x)
 have H : standardCircle=ᶠ[𝓝 x] e ∘ z := (smooth_standardCircle.continuous.continuousAt.eventually (g.symm_comp_eventuallyEq_id hp)).mono (fun y h=>Eq.symm (show _ from h))
 · have d : deriv standardCircle x = deriv (e ∘ z) x := EventuallyEq.deriv_eq H
   rw [d, ((e.contMDiffAt (g.mem_target hp)).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt x (show HasDerivAt z (deriv z x) x from (j.differentiable (by simp) x).hasDerivAt)).deriv,q, map_zero]

private theorem exists_diffeomorph_near_points {g : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ} (a : unitCircle ⊆ g.source) (h : g '' unitCircle=unitCircle)
 (G : ∀ x∈unitCircle,∀ᶠ t in 𝓝[>] (0:ℝ), ‖g ((1-t) • x)‖≤1) :
 ∃ f : PlaneDiffeomorph, ∀ x∈unitCircle, (f:ℂ→ℂ)=ᶠ[𝓝 x] g := by
 obtain ⟨A,k⟩ := exists_diffeomorph_on_circle g a h
 have E : A '' unitCircle=unitCircle := (k.image_eq).trans h
 have F : MapsTo A.symm unitDisk unitDisk := by
   apply mapsTo_unitDisk (e:=A.symm.toHomeomorph)
   intro x hx; obtain ⟨z,H,w⟩:= E ▸ hx
   change A.symm x∈unitCircle; rw [← w, A.symm_apply_apply]; exact H
 let m := g.trans A.symm.toPartialDiffeomorph
 have S : unitCircle ⊆ m.source := fun x u=> ⟨a u,trivial⟩
 have C : EqOn m id unitCircle := fun x u=> (show A.symm (g x)=x from (congrArg A.symm (k u).symm).trans (A.symm_apply_apply _))
 have V (x : ℂ) (r : x∈unitCircle) : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ m z := Eventually.mono (m.open_source.mem_nhds (S r) : ∀ᶠ y in 𝓝 x,y ∈ m.source) (fun y h => (m.contMDiffAt h).contDiffAt)
 obtain ⟨f,T,u⟩ := exists_extension_fixing_sphere V C (fun x r=> by
   apply radial_derivative_pos C r ((m.mdifferentiableAt (by simp) (S r)).differentiableAt)
   · rw [← mfderiv_eq_fderiv]; exact (m.tangentIso (S r)).injective
   exact (G _ r).mono (fun y h=> mem_closedBall_zero_iff.mp (F (mem_closedBall_zero_iff.mpr h)))) isOpen_univ (subset_univ _)
 exact ⟨f.trans A, fun x H=> by
     filter_upwards [u x H] with y hy
     exact (congrArg A hy).trans (A.apply_symm_apply _)
   ⟩

theorem exists_diffeomorph_near_circle {g : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ} (a : unitCircle ⊆ g.source) (h : g '' unitCircle=unitCircle)
 (G : ∀ᶠ x in 𝓝ˢ unitCircle, ‖x‖<1 → ‖g x‖≤1) :
 ∃ f : PlaneDiffeomorph, (f:ℂ→ℂ)=ᶠ[𝓝ˢ unitCircle] g := by
 obtain ⟨f,v⟩:= exists_diffeomorph_near_points a h (fun x u=> by
   have C : Tendsto (fun t:ℝ=> (1-t) • x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
     have V := (show Continuous (fun t:ℝ => (1-t) • x) by fun_prop).continuousAt (x:= (0:ℝ))
     exact (show Tendsto (fun t:ℝ => (1-t) • x) (𝓝 0) (𝓝 x) by simpa [ContinuousAt] using V).mono_left nhdsWithin_le_nhds
   filter_upwards [C.eventually ((mem_nhdsSet_iff_forall.mp G) x u), nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)), self_mem_nhdsWithin] with t k W Q
   apply k; rw [norm_smul,mem_sphere_zero_iff_norm.mp u,Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt W)),mul_one]
   linarith [show 0<(t:ℝ) from Q])
 exact ⟨f,mem_nhdsSet_iff_forall.mpr v⟩

end

end OAI.Topology.Schoenflies.CircleExtension

namespace OAI.Topology.Schoenflies.CircleExtension

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Real Function Complex ComplexConjugate Manifold
noncomputable section

open OAI.Geometry.Manifold.Surface Real OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy OAI.Geometry.Manifold.PartialDiffeomorph
variable {f : Set ℂ}

def IsSmoothJordanLoop (A : Set ℂ) := ∃ (g : ℝ→ℂ), IsJordanCurve g ∧ ContDiff ℝ ∞ g ∧ (∀ t, deriv g t≠0) ∧ range g=A

def Straightens (A : Set ℂ) (g : PlaneDiffeomorph) := g '' A=unitCircle
lemma IsSmoothJordanLoop.exists_straightening {X} (d : IsSmoothJordanLoop X) : ∃ A, Straightens X A := by
 obtain ⟨g,v,j,u,rfl⟩:=d; obtain ⟨m,-,H⟩:= schoenflies _ v j u; exact ⟨m,H⟩

def enclosedDisk (A : Set ℂ) := {x | ∀ p : PlaneDiffeomorph, Straightens A p → ‖p x‖≤1}

private lemma mem_enclosedDisk {X} (p : PlaneDiffeomorph) (e : Straightens X p) {x} (h : ‖p x‖ ≤ 1) : x∈ enclosedDisk X := fun u k=> by
 have H : MapsTo (p.symm.trans u) unitCircle unitCircle := by
   intro y b
   obtain ⟨z,v,w⟩ := e ▸ b
   change u (p.symm y)∈ unitCircle; rw [← w,p.symm_apply_apply]
   exact k ▸ (mem_image_of_mem u v)
 exact mem_closedBall_zero_iff.mp ((p.symm_apply_apply x) ▸
   (mapsTo_unitDisk (e:=(p.symm.trans u).toHomeomorph) H (mem_closedBall_zero_iff.mpr h)))

lemma mem_enclosedDisk_iff {X} (p : PlaneDiffeomorph) (e : Straightens X p) (x) : x∈ enclosedDisk X ↔ ‖p x‖ ≤1 := ⟨fun h=> h p e, mem_enclosedDisk p e⟩

theorem exists_diffeomorph_near_loop {X Y : Set ℂ} (d : IsSmoothJordanLoop X) (j : IsSmoothJordanLoop Y)
 (P : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ) (p : X ⊆ P.source) (q : P '' X = Y)
 (v : ∀ᶠ x in 𝓝ˢ X, x∈ enclosedDisk X → P x∈enclosedDisk Y) :
 ∃ Q : PlaneDiffeomorph, (Q:ℂ→ℂ) =ᶠ[𝓝ˢ X] P := by
 obtain ⟨a,h⟩:= d.exists_straightening; obtain ⟨b,k⟩:=j.exists_straightening
 let t : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ := (a.symm.toPartialDiffeomorph.trans P).trans b.toPartialDiffeomorph
 have H (x) : t x=b (P (a.symm x)) := rfl
 have I : unitCircle ⊆ t.source := by
   intro z H
   obtain ⟨x,m,rfl⟩:= h ▸ H
   exact ⟨⟨mem_univ _,by change a.symm (a x) ∈ P.source; rw [a.symm_apply_apply]; exact p m⟩,mem_univ _⟩
 have L : t '' unitCircle=unitCircle := by
   ext x; constructor
   · rintro ⟨y,V,rfl⟩; obtain ⟨z,L,rfl⟩:= h ▸ V
     rw [H,a.symm_apply_apply]
     exact k ▸ mem_image_of_mem _ (q ▸ mem_image_of_mem _ L)
   intro B
   obtain ⟨u,g,rfl⟩:= k ▸ B
   obtain ⟨x,u,rfl⟩:= q ▸ g
   exact ⟨a x, h ▸ mem_image_of_mem _ u, by rw [H,a.symm_apply_apply]⟩
 have G : ∀ᶠ x in 𝓝ˢ unitCircle, ‖x‖<1 → ‖t x‖≤1 := by
   apply mem_nhdsSet_iff_forall.mpr; intro y x
   obtain ⟨u,C,rfl⟩:=h ▸ x
   filter_upwards [a.symm.continuous.continuousAt.eventually (p:= fun y => y∈ enclosedDisk X → P y∈enclosedDisk Y) (show (∀ᶠ y in 𝓝 (a.symm (a u)), y∈ enclosedDisk X → P y∈enclosedDisk Y) from a.symm_apply_apply u |>.symm ▸ (mem_nhdsSet_iff_forall.mp v u C))] with z Z
   rw [H]; exact fun y=> (mem_enclosedDisk_iff b k _).mp (Z ((mem_enclosedDisk_iff a h _).mpr (by rw [a.apply_symm_apply]; exact y.le)))
 obtain ⟨z,V⟩ := exists_diffeomorph_near_circle I L G
 refine ⟨a.trans (z.trans b.symm), mem_nhdsSet_iff_forall.mpr fun x d=>?_⟩
 filter_upwards [a.continuous.continuousAt.eventually (show (z:ℂ→ℂ)=ᶠ[𝓝 (a x)] t from mem_nhdsSet_iff_forall.mp V _ (h ▸ mem_image_of_mem _ d))] with y k
 change b.symm (z (a y))=_; rw [k,H,a.symm_apply_apply,b.symm_apply_apply]

end

end OAI.Topology.Schoenflies.CircleExtension

end

section

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

def SmoothJordanCurve : Set ℂ → Prop := CircleExtension.IsSmoothJordanLoop

def closedRegion : Set ℂ → Set ℂ := CircleExtension.enclosedDisk

def innerRegion (s : Set ℂ) := closedRegion s \ s

def outerRegion (s : Set ℂ) := (closedRegion s)ᶜ

variable {s t : Set ℂ}

def StraightensCurve (a : PlaneDiffeomorph) (s : Set ℂ) := a '' s = CircleExtension.unitCircle

variable {a : PlaneDiffeomorph}

lemma SmoothJordanCurve.straightensCurve (h : SmoothJordanCurve s) : ∃ a, StraightensCurve a s :=
  CircleExtension.IsSmoothJordanLoop.exists_straightening h

lemma StraightensCurve.curve (h : StraightensCurve a s) : s = a ⁻¹' sphere 0 1 := by
 change a '' s = sphere 0 1 at h
 rw [← h]
 exact (preimage_image_eq _ a.injective).symm

lemma StraightensCurve.closedRegion_eq (h : StraightensCurve a s) :
    closedRegion s = a ⁻¹' closedBall 0 1 := by
 ext
 rw [mem_preimage, mem_closedBall_zero_iff]
 exact CircleExtension.mem_enclosedDisk_iff _ h _

lemma StraightensCurve.innerRegion_eq (h : StraightensCurve a s) :
    innerRegion s = a ⁻¹' ball 0 1 := by
 ext
 rw [innerRegion, h.closedRegion_eq, h.curve, Set.mem_sdiff, mem_preimage, mem_closedBall_zero_iff,
  mem_preimage, mem_sphere_zero_iff_norm, mem_preimage, mem_ball_zero_iff, lt_iff_le_and_ne]

lemma StraightensCurve.outerRegion_eq (h : StraightensCurve a s) :
    outerRegion s = a ⁻¹' (norm ⁻¹' Ioi 1) := by
 ext
 rw [outerRegion, h.closedRegion_eq, mem_compl_iff, mem_preimage, mem_closedBall_zero_iff,
  mem_preimage, mem_preimage, mem_Ioi, not_le]

private lemma rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num

lemma connected_norm {u : Set ℝ} (h : IsConnected u) (pos : u ⊆ Ioi 0) :
    IsConnected ((norm : ℂ → ℝ) ⁻¹' u) := by
 have eq : (fun p : ℝ × ℂ => p.1 • p.2) '' (u ×ˢ sphere 0 1) = norm ⁻¹' u := by
   apply Subset.antisymm
   · rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
     change ‖r • x‖ ∈ u
     rw [norm_smul, Real.norm_of_nonneg (show 0 < r from pos hr).le,
       mem_sphere_zero_iff_norm.mp hx, mul_one]; exact hr
   · intro x hx
     have p : 0 < ‖x‖ := pos hx
     refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, smul_inv_smul₀ p.ne' x⟩
     rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le,
         inv_mul_cancel₀ p.ne']
 rw [← eq]
 exact (h.prod (isConnected_sphere rank _ zero_le_one)).image _ (by fun_prop)

private lemma liftConnected (a : PlaneDiffeomorph) {s} (h : IsConnected s) :
    IsConnected (a ⁻¹' s) :=
  h.preimage_of_isOpenMap a.injective a.toHomeomorph.isOpenMap
    (a.surjective.range_eq ▸ subset_univ _)

namespace SmoothJordanCurve

variable (h : SmoothJordanCurve s)
include h

lemma compact : IsCompact s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.curve]
 exact a.toHomeomorph.isCompact_preimage.mpr (isCompact_sphere _ _)

lemma compact_closedRegion : IsCompact (closedRegion s) := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.closedRegion_eq]
 exact a.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

lemma open_outerRegion : IsOpen (outerRegion s) := h.compact_closedRegion.isClosed.isOpen_compl

lemma connected : IsConnected s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.curve]
 exact liftConnected a (isConnected_sphere rank _ zero_le_one)

lemma connected_innerRegion : IsConnected (innerRegion s) := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.innerRegion_eq]
 exact liftConnected a (isConnected_ball zero_lt_one)

lemma connected_outerRegion : IsConnected (outerRegion s) := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.outerRegion_eq]
 exact liftConnected a (connected_norm isConnected_Ioi (Ioi_subset_Ioi zero_le_one))

lemma closure_innerRegion : closure (innerRegion s) = closedRegion s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.innerRegion_eq, u.closedRegion_eq, ← closure_ball (0 : ℂ) one_ne_zero]
 exact (a.toHomeomorph.preimage_closure _).symm

lemma connected_closedRegion : IsConnected (closedRegion s) :=
 h.closure_innerRegion ▸ h.connected_innerRegion.closure

lemma interior_closedRegion : interior (closedRegion s) = innerRegion s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.innerRegion_eq, u.closedRegion_eq, ← interior_closedBall (0 : ℂ) one_ne_zero]
 exact (a.toHomeomorph.preimage_interior _).symm

lemma open_innerRegion : IsOpen (innerRegion s) := h.interior_closedRegion ▸ isOpen_interior

lemma closure_outerRegion : closure (outerRegion s) = (innerRegion s)ᶜ := by
 rw [outerRegion, closure_compl, h.interior_closedRegion]

lemma subset_closedRegion : s ⊆ closedRegion s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.closedRegion_eq, u.curve]
 exact preimage_mono sphere_subset_closedBall

lemma subset_closure_outerRegion : s ⊆ closure (outerRegion s) := by
 rw [h.closure_outerRegion]
 exact fun _ hx u => u.2 hx

lemma avoids : outerRegion s ⊆ sᶜ := compl_subset_compl.mpr h.subset_closedRegion

lemma innerRegion_or_outerRegion (ct : IsPreconnected t) (sep : t ⊆ sᶜ) :
    t ⊆ innerRegion s ∨ t ⊆ outerRegion s :=
 ct.subset_or_subset h.open_innerRegion h.open_outerRegion
   (disjoint_left.mpr fun _ hx d => d hx.1)
   (fun _ hx => by
      rcases em (_ ∈ closedRegion s) with v|v
      · exact Or.inl ⟨v, sep hx⟩
      · exact Or.inr v)

lemma in_outerRegion (ct : IsPreconnected t) (sep : t ⊆ sᶜ)
    (meet : (t ∩ outerRegion s).Nonempty) : t ⊆ outerRegion s :=
 (h.innerRegion_or_outerRegion ct sep).resolve_left fun k =>
   let ⟨_, x, d⟩ := meet
   d (k x).1

lemma large_in_outerRegion (ct : IsPreconnected t) (sep : t ⊆ sᶜ)
    (large : t ∈ Filter.cocompact ℂ) : t ⊆ outerRegion s :=
 h.in_outerRegion ct sep (nonempty_of_mem
     (inter_mem large h.compact_closedRegion.compl_mem_cocompact))

lemma closedRegion_le_outerRegion (g : SmoothJordanCurve t) (l : s ⊆ outerRegion t)
    (r : t ⊆ outerRegion s) :
    closedRegion s ⊆ outerRegion t := by
 obtain ⟨_, x⟩ := h.connected.nonempty
 exact g.in_outerRegion h.connected_closedRegion.isPreconnected (fun _ a b => r b a)
    ⟨_, h.subset_closedRegion x, l x⟩

lemma band {u} (m : u ∈ 𝓝ˢ s) :
    ∃ v, IsOpen v ∧ s ⊆ v ∧ v ⊆ u ∧ IsConnected (v ∩ innerRegion s) ∧
      IsConnected (v ∩ outerRegion s) := by
 obtain ⟨a, g⟩ := h.straightensCurve
 let f := (norm : ℂ → ℝ) ∘ a
 have p : IsProperMap f :=
   (isProperMap_iff_tendsto_cocompact.mpr ⟨continuous_norm,
     tendsto_norm_cocompact_atTop.mono_right atTop_le_cocompact⟩).comp
      a.toHomeomorph.isProperMap
 have fiber : s = f ⁻¹' {1} := by
   rw [g.curve]
   ext; exact mem_sphere_zero_iff_norm
 rw [fiber] at m
 obtain ⟨w, n, l⟩ := p.isClosedMap.comap_nhdsSet_le m
 rw [nhdsSet_singleton] at n
 obtain ⟨⟨c, d⟩, ⟨c1, d1⟩, k⟩ :=
   (nhds_basis_Ioo (1 : ℝ)).mem_iff.mp (inter_mem n (Ioi_mem_nhds zero_lt_one))
 change Ioo c d ⊆ w ∩ Ioi 0 at k
 refine ⟨f ⁻¹' Ioo c d, isOpen_Ioo.preimage p.continuous, ?_, ?_, ?_, ?_⟩
 · rw [fiber]; exact preimage_mono (singleton_subset_iff.mpr ⟨c1, d1⟩)
 · exact fun _ hx => l (k hx).1
 · rw [show innerRegion s = f ⁻¹' Iio 1 by rw [g.innerRegion_eq]; ext; exact mem_ball_zero_iff,
       ← preimage_inter, Ioo_inter_Iio, min_eq_right d1.le]
   exact liftConnected a (connected_norm (isConnected_Ioo c1)
     (fun _ hx => (k ⟨hx.1, hx.2.trans d1⟩).2))
 · rw [show outerRegion s = f ⁻¹' Ioi 1 from g.outerRegion_eq,
       ← preimage_inter, Ioo_inter_Ioi, max_eq_right c1.le]
   exact liftConnected a (connected_norm (isConnected_Ioo d1)
     (fun _ hx => zero_lt_one.trans hx.1))

lemma chart (f : SmoothCurves.PlaneChart) (sub : s ⊆ f.source) : SmoothJordanCurve (f '' s) := by
 obtain ⟨x, c, d, p, rfl⟩ := h
 have k := SmoothCurves.regular_comp f (show SmoothCurves.IsRegularJordanCurve x from ⟨c, d, p⟩)
              (fun i => sub (mem_range_self i))
 exact ⟨_, k.toIsJordanCurve, k.smooth, k.deriv_ne_zero, range_comp _ _⟩

lemma diffeo (a : PlaneDiffeomorph) : SmoothJordanCurve (a '' s) :=
 h.chart a.toPartialDiffeomorph (subset_univ _)

lemma extend (f : SmoothCurves.PlaneChart) (sub : s ⊆ f.source)
    (side : ∀ᶠ x in 𝓝ˢ s, x ∈ closedRegion s → f x ∈ closedRegion (f '' s)) :
    ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ s] f :=
 CircleExtension.exists_diffeomorph_near_loop h (h.chart f sub) f sub rfl side

lemma extend_of_exterior (f : SmoothCurves.PlaneChart) (sub : s ⊆ f.source)
    (witness : ∃ᶠ x in 𝓝ˢ s, x ∈ outerRegion s ∧ f x ∈ outerRegion (f '' s)) :
    ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ s] f := by
 have k := h.chart f sub
 have hs : f.source ∈ 𝓝ˢ s := f.open_source.mem_nhdsSet.mpr sub
 have ht : f.target ∈ 𝓝ˢ (f '' s) :=
   f.open_target.mem_nhdsSet.mpr (image_subset_iff.mpr fun _ x => f.mem_target (sub x))
 obtain ⟨v, o, l, t, -, con⟩ := k.band ht
 have m : f ⁻¹' v ∈ 𝓝ˢ s :=
    mem_nhdsSet_iff_forall.mpr fun x hx =>
      f.toOpenPartialHomeomorph.continuousAt (sub hx)
        (o.mem_nhds (l (mem_image_of_mem f hx)))
 have b : f.symm '' (v ∩ outerRegion (f '' s)) ⊆ outerRegion s := by
   apply h.in_outerRegion
   · exact con.isPreconnected.image _
       (f.symm.toOpenPartialHomeomorph.continuousOn.mono (inter_subset_left.trans t))
   · rintro _ ⟨x, ⟨hx, d⟩, rfl⟩ a
     exact k.avoids d ⟨_, a, f.apply_symm_apply (t hx)⟩
   · obtain ⟨x, ⟨d, g⟩, y, z⟩ := (witness.and_eventually
       (eventually_of_mem (inter_mem m hs) (fun _ p => p))).exists
     exact ⟨x, ⟨_, ⟨y, g⟩, f.symm_apply_apply z⟩, d⟩
 apply h.extend f sub
 filter_upwards [hs, m] with x hx fv i
 by_contra d
 exact b ⟨_, ⟨fv, d⟩, f.symm_apply_apply hx⟩ i

end SmoothJordanCurve

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

theorem smoothJordanCurve_of_ring (f : Circle → ℂ)
    (sm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f)
    (imm : ∀ x, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f x))
    (inj : Injective f) : SmoothJordanCurve (range f) := by
 let g (x : ℝ) := Circle.exp (x * (2 * Real.pi))
 have pos : 0 < (2 * Real.pi) := by positivity
 let a : ℝ ≃ₘ[ℝ] ℝ :=
    { toFun := fun x => x * (2 * Real.pi)
      invFun := fun x => x / (2 * Real.pi)
      left_inv := fun _ => mul_div_cancel_right₀ _ pos.ne'
      right_inv := fun _ => div_mul_cancel₀ _ pos.ne'
      contMDiff_toFun := (contDiff_id.mul contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.div_const _).contMDiff }
 have loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ g :=
   fun x => (a.isLocalDiffeomorph x).comp _ _ ((show IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp from
     Surface.isLocalDiffeomorph_circle_exp) _)
 have onto : Surjective g := Circle.exp_surjective.comp a.surjective
 have s := (sm.comp loc.contMDiff).contDiff
 refine ⟨f ∘ g, ⟨?_, s.continuous, ?_⟩, s, ?_, by rw [range_comp, onto.range_eq, image_univ]⟩
 · intro x; simp only [g, comp_apply, add_mul, one_mul, Circle.exp_add_two_pi]
 · intro x y h k e
   have h' := mul_lt_mul_of_pos_right h pos
   have k' := mul_lt_mul_of_pos_right k pos
   exact h'.ne (Circle.exp_injOn_Ico (by linarith) ⟨le_rfl, h'.trans k'⟩
     ⟨h'.le, k'⟩ (inj e))
 · intro x e
   have m : Injective (fderiv ℝ (f ∘ g) x) := by
     rw [← mfderiv_eq_fderiv,
      mfderiv_comp x (sm.mdifferentiable (by simp) _)
        (loc.contMDiff.mdifferentiable (by simp) x)]
     exact (imm _).comp ((loc x).mfderivToContinuousLinearEquiv (by simp)).injective
   exact one_ne_zero (m (e.trans (map_zero _).symm))

private local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

lemma unit_smoothJordanCurve : SmoothJordanCurve (sphere 0 1) := by
 rw [← (show range (Subtype.val : Circle → ℂ) = sphere 0 1 from Subtype.range_val)]
 exact smoothJordanCurve_of_ring _ contMDiff_coe_sphere injective_mvfderiv_subtypeVal_sphere
    Subtype.val_injective

def normalizeCircle (c : ℂ) {r : ℝ} (p : 0 < r) : PlaneDiffeomorph where
  toFun x := r⁻¹ • (x-c)
  invFun y := r • y + c
  left_inv x := by dsimp only; rw [smul_inv_smul₀ p.ne', sub_add_cancel]
  right_inv y := by dsimp only; rw [add_sub_cancel_right, inv_smul_smul₀ p.ne']
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun x => r⁻¹ • (x-c)) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun y => r • y + c) by fun_prop).contMDiff

variable (c : ℂ) {r : ℝ}

lemma normalizeCircle_norm (p : 0 < r) (x) : ‖normalizeCircle c p x‖ = r⁻¹ * dist x c := by
 change ‖r⁻¹ • (x-c)‖ = _
 rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le, dist_eq_norm]

lemma normalizeCircle_straightensCurve (p : 0 < r) :
    StraightensCurve (normalizeCircle c p) (sphere c r) := by
 have eq : sphere c r = normalizeCircle c p ⁻¹' sphere 0 1 := by
   ext
   rw [mem_preimage, mem_sphere_zero_iff_norm, normalizeCircle_norm, inv_mul_eq_one₀ p.ne',
       mem_sphere]
   exact eq_comm
 unfold StraightensCurve
 rw [eq]
 exact image_preimage_eq _ (normalizeCircle c p).surjective

lemma sphere_smoothJordanCurve (p : 0 < r) : SmoothJordanCurve (sphere c r) := by
 let a := normalizeCircle c p
 rw [(normalizeCircle_straightensCurve c p).curve]
 rw [show normalizeCircle c p ⁻¹' sphere 0 1 = a.symm '' sphere 0 1 from
    (a.toEquiv.image_symm_eq_preimage _).symm]
 exact unit_smoothJordanCurve.diffeo a.symm

lemma sphere_closedRegion (p : 0 < r) : closedRegion (sphere c r) = closedBall c r := by
 ext
 rw [(normalizeCircle_straightensCurve c p).closedRegion_eq, mem_preimage, mem_closedBall_zero_iff,
     normalizeCircle_norm, inv_mul_le_one₀ p, mem_closedBall]

lemma sphere_innerRegion (p : 0 < r) : innerRegion (sphere c r) = ball c r := by
 rw [← (sphere_smoothJordanCurve c p).interior_closedRegion, sphere_closedRegion c p,
     interior_closedBall _ p.ne']

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

private lemma globalize {f : ℂ → ℂ} (loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (fixed : f =ᶠ[Filter.cocompact ℂ] id) : ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) = f := by
 have l := loc.isLocalHomeomorph
 have op := l.isOpenMap
 have p : IsProperMap f := isProperMap_iff_tendsto_cocompact.mpr
    ⟨l.continuous, tendsto_id.congr' fixed.symm⟩
 have cl := p.isClosedMap
 have onto : Surjective f := range_eq_univ.mp (IsClopen.eq_univ
   ⟨cl.isClosed_range, op.isOpen_range⟩ (range_nonempty _))
 let bad := {y | ∃ x z, x ≠ z ∧ f x = y ∧ f z = y}
 have ob : IsOpen bad := by
   apply isOpen_iff_mem_nhds.mpr
   rintro y ⟨x, z, n, e, g⟩
   obtain ⟨u, v, ou, ov, xu, zv, d⟩ := t2_separation n
   filter_upwards [(op u ou).mem_nhds ⟨_, xu, e⟩, (op v ov).mem_nhds ⟨_, zv, g⟩]
   rintro _ ⟨_, a, rfl⟩ ⟨_, b, h⟩
   exact ⟨_, _, fun eq => disjoint_left.mp d (eq ▸ a) b, rfl, h⟩
 have oc : IsOpen badᶜ := by
   apply isOpen_iff_mem_nhds.mpr
   intro y hy
   obtain ⟨x, rfl⟩ := onto y
   obtain ⟨u, o, m, inj⟩ := l.isLocallyInjective x
   have n : f x ∈ (f '' uᶜ)ᶜ := by
     rintro ⟨z, hz, e⟩
     exact hy ⟨x, z, fun h => hz (h ▸ m), rfl, e⟩
   filter_upwards [(cl _ o.isClosed_compl).isOpen_compl.mem_nhds n]
   rintro _ h ⟨_, _, k, rfl, g⟩
   exact k (inj (by by_contra a; exact h ⟨_, a, rfl⟩) (by by_contra a; exact h ⟨_, a, g⟩) g.symm)
 obtain ⟨K, c, t⟩ := mem_cocompact.mp fixed
 obtain ⟨y, h⟩ := Filter.nonempty_of_mem (c.image l.continuous).compl_mem_cocompact
 have unique {x} (e : f x = y) : y = x := e.symm.trans (t (show x ∈ Kᶜ from fun m => h ⟨_, m, e⟩))
 have ygood : y ∈ badᶜ := by
    rintro ⟨_, _, n, g, j⟩; exact n ((unique g).symm.trans (unique j))
 have all : badᶜ = univ := IsClopen.eq_univ ⟨ob.isClosed_compl, oc⟩ ⟨y, ygood⟩
 exact ⟨loc.diffeomorphOfBijective ⟨fun x z e => Classical.byContradiction fun n =>
     (show f x ∈ badᶜ from all ▸ mem_univ _) ⟨x, z, n, rfl, e.symm⟩, onto⟩, rfl⟩

structure CocompactRegion where
  region : Set ℂ
  isOpen : IsOpen region
  cocompact : region ∈ Filter.cocompact ℂ
  connected : IsPreconnected region
  rings : Set (Set ℂ)
  finite : rings.Finite
  smoothJordanCurve : ∀ {s}, s ∈ rings → SmoothJordanCurve s
  disjoint : rings.PairwiseDisjoint id
  unitCircle : frontier region = ⋃₀ rings

namespace CocompactRegion
variable (A : CocompactRegion) {s t : Set ℂ}

lemma closure_of_ring (hs : s ∈ A.rings) : s ⊆ closure A.region := by
 intro x hx
 exact (show x ∈ frontier A.region from A.unitCircle ▸ mem_sUnion_of_mem hx hs).1

lemma avoids (hs : s ∈ A.rings) : A.region ⊆ sᶜ := by
 intro x hx b
 have : x ∈ frontier A.region := A.unitCircle ▸ mem_sUnion_of_mem b hs
 exact this.2 (by rwa [A.isOpen.interior_eq])

lemma in_outerRegion (hs : s ∈ A.rings) : A.region ⊆ outerRegion s :=
 (A.smoothJordanCurve hs).large_in_outerRegion A.connected (A.avoids hs) A.cocompact

lemma remote (hs : s ∈ A.rings) (ht : t ∈ A.rings) (n : s ≠ t) : s ⊆ outerRegion t := by
 intro x hx i
 have j := closure_mono (A.in_outerRegion ht) (A.closure_of_ring hs hx)
 rw [(A.smoothJordanCurve ht).closure_outerRegion] at j
 exact j ⟨i, disjoint_left.mp (A.disjoint hs ht n) hx⟩

lemma closedRegions (hs : s ∈ A.rings) (ht : t ∈ A.rings) (n : s ≠ t) :
    Disjoint (closedRegion s) (closedRegion t) :=
 disjoint_left.mpr ((A.smoothJordanCurve hs).closedRegion_le_outerRegion (A.smoothJordanCurve ht)
    (A.remote hs ht n) (A.remote ht hs n.symm))

lemma near (hs : s ∈ A.rings) : A.region ∪ closedRegion s ∈ 𝓝ˢ s := by
 have g := A.smoothJordanCurve hs
 let oth := ⋃ t ∈ A.rings \ {s}, t
 have c : IsClosed oth := A.finite.sdiff.isClosed_biUnion
   (fun _ h => (A.smoothJordanCurve h.1).compact.isClosed)
 have l : s ⊆ othᶜ := fun _ x m =>
   let ⟨_, h, y⟩ := mem_iUnion₂.mp m
   disjoint_left.mp (A.disjoint h.1 hs h.2) y x
 obtain ⟨v, o, b, r, -, con⟩ := g.band (c.isOpen_compl.mem_nhdsSet.mpr l)
 have sub : v ∩ outerRegion s ⊆ A.region ∪ (closure A.region)ᶜ := by
   rintro x ⟨xv, d⟩
   by_cases p : x ∈ A.region
   · exact Or.inl p
   right; intro q
   have : x ∈ frontier A.region := ⟨q, fun j => p (interior_subset j)⟩
   rw [A.unitCircle] at this
   obtain ⟨t, ht, y⟩ := this
   exact r xv (mem_iUnion₂.mpr ⟨_, ⟨ht, fun (e : t = s) => g.avoids d (e ▸ y)⟩, y⟩)
 rcases con.isPreconnected.subset_or_subset A.isOpen isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ x n => n (subset_closure x)) sub with yes|no
 · exact mem_nhdsSet_iff_exists.mpr ⟨v, o, b, fun _ hx =>
     (em (_ ∈ closedRegion s)).elim Or.inr (fun d => Or.inl (yes ⟨hx, d⟩))⟩
 obtain ⟨x, hx⟩ := g.connected.nonempty
 obtain ⟨_, y, z⟩ := mem_closure_iff.mp (A.closure_of_ring hs hx) v o (b hx)
 exact (no ⟨y, A.in_outerRegion hs z⟩ (subset_closure z)).elim

lemma full (x : ℂ) : x ∈ A.region ∨ ∃ s ∈ A.rings, x ∈ closedRegion s := by
 let b := ⋃ s ∈ A.rings, closedRegion s
 have o : IsOpen (A.region ∪ b) := by
   apply isOpen_iff_mem_nhds.mpr
   rintro y (p|p)
   · exact mem_of_superset (A.isOpen.mem_nhds p) subset_union_left
   obtain ⟨s, hs, i⟩ := mem_iUnion₂.mp p
   have m : closedRegion s ⊆ b := subset_biUnion_of_mem hs
   by_cases h : y ∈ s
   · exact mem_of_superset (mem_nhdsSet_iff_forall.mp (A.near hs) _ h)
        (union_subset_union_right _ m)
   exact mem_of_superset ((A.smoothJordanCurve hs).open_innerRegion.mem_nhds ⟨i, h⟩)
      (fun _ k => Or.inr (m k.1))

 have cb : IsClosed b := A.finite.isClosed_biUnion
    (fun _ h => (A.smoothJordanCurve h).compact_closedRegion.isClosed)
 have c : IsClosed (A.region ∪ b) := by
   apply isClosed_of_closure_subset
   rw [closure_union, cb.closure_eq, closure_eq_self_union_frontier, A.unitCircle]
   rintro _ ((p|⟨s,h,q⟩)|p)
   · exact Or.inl p
   · exact Or.inr (mem_iUnion₂.mpr ⟨_, h, (A.smoothJordanCurve h).subset_closedRegion q⟩)
   · exact Or.inr p
 have all := IsClopen.eq_univ ⟨c, o⟩ ((Filter.nonempty_of_mem A.cocompact).mono subset_union_left)
 exact (show x ∈ A.region ∪ b from all ▸ mem_univ _).imp_right (fun h => let ⟨s, l, p⟩ := mem_iUnion₂.mp h; ⟨s, l, p⟩)

private theorem hole (f : SmoothCurves.PlaneChart) (src : closure A.region ⊆ f.source)
    (fixed : (f : ℂ → ℂ) =ᶠ[Filter.cocompact ℂ] id)
    (hs : s ∈ A.rings) :
    ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ s] f := by
 have sub := (A.closure_of_ring hs).trans src
 have wet := subset_closure.trans src
 have d : f '' A.region ⊆ outerRegion (f '' s) := by
   apply ((A.smoothJordanCurve hs).chart f sub).large_in_outerRegion
   · exact A.connected.image _ (f.toOpenPartialHomeomorph.continuousOn.mono wet)
   · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
     exact A.avoids hs hx ((f.toPartialEquiv.injOn (sub hy) (wet hx) e) ▸ hy)
   · filter_upwards [A.cocompact, fixed] with _ hx eq using ⟨_, hx, eq⟩
 obtain ⟨x, hx⟩ := (A.smoothJordanCurve hs).connected.nonempty
 apply (A.smoothJordanCurve hs).extend_of_exterior f sub
 exact ((mem_closure_iff_frequently.mp (A.closure_of_ring hs hx)).filter_mono
     (nhds_le_nhdsSet hx)).mono
    (fun _ hy => ⟨A.in_outerRegion hs hy, d (mem_image_of_mem f hy)⟩)

theorem fill (f : SmoothCurves.PlaneChart) (src : closure A.region ⊆ f.source)
    (fixed : (f : ℂ → ℂ) =ᶠ[Filter.cocompact ℂ] id) :
    ∃ a : PlaneDiffeomorph, EqOn (a : ℂ → ℂ) f A.region := by
 classical
 choose diff agrees using fun s : A.rings => A.hole f src fixed s.property
 let land (x : ℂ) := ∃ s : A.rings, x ∈ closedRegion s
 let g (x : ℂ) := if h : land x then diff (Classical.choose h) x else f x
 have wet : EqOn g f A.region := by
   intro x hx
   unfold g
   rw [dif_neg (show ¬ land x from fun ⟨s, i⟩ => A.in_outerRegion s.property hx i)]
 have dry (s : A.rings) : EqOn g (diff s) (closedRegion s) := by
   intro x hx
   have h : land x := ⟨s, hx⟩
   unfold g
   rw [dif_pos h]
   have : s = Classical.choose h := Subtype.ext
     (Classical.byContradiction fun n => disjoint_left.mp
      (A.closedRegions s.property (Classical.choose h).property n) hx (Classical.choose_spec h))
   rw [this]
 have loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := by
   intro x
   rcases A.full x with w|⟨s,hs,i⟩
   · exact IsLocalDiffeomorphAt.congr (f.isLocalDiffeomorphAt _ _ _ (src (subset_closure w)))
       (eventually_of_mem (A.isOpen.mem_nhds w) (fun _ y => wet y))
   apply IsLocalDiffeomorphAt.congr ((diff ⟨s, hs⟩).isLocalDiffeomorph x)
   by_cases h : x ∈ s
   · filter_upwards [mem_nhdsSet_iff_forall.mp (A.near hs) x h,
        mem_nhdsSet_iff_forall.mp (agrees ⟨s, hs⟩) x h] with y hy e
     rcases hy with w|j
     · exact (wet w).trans e.symm
     · exact dry _ j
   filter_upwards [(A.smoothJordanCurve hs).open_innerRegion.mem_nhds ⟨i, h⟩] with _ y using dry _
     y.1
 have e : g =ᶠ[Filter.cocompact ℂ] id := by
   filter_upwards [A.cocompact, fixed] with _ h y using (wet h).trans y
 obtain ⟨a, E⟩ := globalize loc e
 exact ⟨a, by rw [E]; exact wet⟩

end CocompactRegion

lemma cocompactRegion_of_smoothJordanCurves {R : Set (Set ℂ)} (fin : R.Finite)
    (hoop : ∀ {s}, s ∈ R → SmoothJordanCurve s) (disj : R.PairwiseDisjoint id)
    {K : Set ℂ} (large : K ∈ Filter.cocompact ℂ) (con : IsPreconnected K)
    (avoid : K ⊆ (⋃₀ R)ᶜ) :
    ∃ A : CocompactRegion, K ⊆ A.region ∧ A.region ⊆ (⋃₀ R)ᶜ := by
 let u := (⋃₀ R)ᶜ
 have o : IsOpen u := by
    unfold u
    rw [sUnion_eq_biUnion]
    exact (fin.isClosed_biUnion (fun _ h => (hoop h).compact.isClosed)).isOpen_compl
 obtain ⟨x, hx⟩ := Filter.nonempty_of_mem large
 let e := connectedComponentIn u x
 have sub : K ⊆ e := con.subset_connectedComponentIn hx avoid
 have L := mem_of_superset large sub
 have c : IsPreconnected e := isPreconnected_connectedComponentIn
 have eu : e ⊆ u := connectedComponentIn_subset _ _
 have op : IsOpen e := o.connectedComponentIn
 let b := {s ∈ R | (s ∩ closure e).Nonempty}
 have mono : b ⊆ R := fun _ h => h.1
 have rim : frontier e = ⋃₀ b := by
   rw [op.frontier_eq]
   apply Subset.antisymm
   · rintro y ⟨cl, n⟩
     have : y ∈ ⋃₀ R := by
       by_contra p
       exact n ((c.subset_closure (subset_inter subset_closure eu)
          inter_subset_left).subset_connectedComponentIn
          ⟨subset_closure (sub hx), avoid hx⟩ inter_subset_right ⟨cl, p⟩)
     obtain ⟨s, h, q⟩ := this
     exact ⟨s, ⟨h, ⟨_, q, cl⟩⟩, q⟩
   rintro y ⟨s, ⟨hs, ⟨z, zs, zc⟩⟩, ys⟩
   have g := hoop hs
   have n : e ⊆ sᶜ := fun _ a b => eu a ⟨_, hs, b⟩
   refine ⟨?_, fun w => n w ys⟩
   let oth := ⋃ t ∈ R \ {s}, t
   have cl : IsClosed oth := fin.sdiff.isClosed_biUnion
      (fun _ h => (hoop h.1).compact.isClosed)
   have l : s ⊆ othᶜ := fun _ x m =>
     let ⟨_, h, y⟩ := mem_iUnion₂.mp m
     disjoint_left.mp (disj h.1 hs h.2) y x
   obtain ⟨v, ov, sv, r, -, cv⟩ := g.band (cl.isOpen_compl.mem_nhdsSet.mpr l)
   obtain ⟨w, wv, we⟩ := mem_closure_iff.mp zc v ov (sv zs)
   have sub : v ∩ outerRegion s ⊆ u := by
     rintro _ ⟨a, d⟩ ⟨t, h, p⟩
     exact r a (mem_iUnion₂.mpr ⟨_, ⟨h, fun (e : t = s) => g.avoids d (e ▸ p)⟩, p⟩)
   have inSea : v ∩ outerRegion s ⊆ e := by
     unfold e
     rw [connectedComponentIn_eq we]
     exact cv.isPreconnected.subset_connectedComponentIn
       ⟨wv, g.large_in_outerRegion c n L we⟩ sub
   exact closure_mono inSea
     (ov.inter_closure ⟨sv ys, g.subset_closure_outerRegion ys⟩)
 exact ⟨⟨e, op, L, c, b, fin.subset mono, (fun h => hoop h.1),
   fun _ h _ j => disj h.1 j.1, rim⟩, sub, eu⟩

end

end OAI.Geometry.Manifold.PlanarIsotopy

end

section

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein Skein.TangleCategory
variable {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l} {x : A.X}

lemma split_one {f : A.X → B.X} (h : SmoothAt A B f x)
    (sur : Surjective (derivAt A B f x)) (dim : k = l + 1) :
    ∃ g : A.X → ℝ, LocalDiffeoAt A (R.prod B) (fun y => (g y, f y)) x := by
 obtain ⟨g, m⟩ := h.split sur
 let e : Diffeo (TangleCategory.Euclidean (k-l)) R :=
   (LinearEquiv.ofFinrankEq _ _
      (show Module.finrank ℝ (Skein.Euclidean (k-l)) = Module.finrank ℝ ℝ from
         (TangleCategory.Euclidean _).atlas.dim.trans (by simp [dim]))).toContinuousLinearEquiv.toDiffeomorph
 exact ⟨e ∘ g, ((localDiffeoAt_diffeo (A := TangleCategory.Euclidean _) (B := R) e (g x)).prod
       (localDiffeoAt_id (A := B))).comp
    (A := A) (B := (TangleCategory.Euclidean (k-l)).prod B) (x := x) (f := fun y => (g y, f y)) m⟩

lemma mid_of_localDiffeoAt {f : A.X → B.X} {g : A.X → ℝ}
    (h : LocalDiffeoAt A (R.prod B) (fun y => (g y, f y)) x) :
    InteriorPoint A (f ⁻¹' {f x}) x := by
 let p (t : ℝ) := (t, f x)
 have i : ImmersionAt R (R.prod B) p (g x) :=
    ImmersionAt.of_comp (g := Prod.fst) localDiffeoAt_id.immersionAt (smoothAt_id.pair (smoothAt_const _)) smoothAt_fst
 refine ⟨h.inv ∘ p, g x, h.at_inv,
   h.localDiffeoAt_inv.immersionAt.comp (A := R) (B := R.prod B) (x := g x) (f := p) i, le_antisymm ?_ ?_⟩
 · rw [nhdsWithin]
   apply le_inf
   · exact h.tendsto_inv.comp i.continuous
   rw [le_principal_iff, mem_map]
   filter_upwards [i.continuous.eventually h.right] with t e
   exact congrArg Prod.snd e
 · intro s ms
   rw [mem_map] at ms
   have m : (h.inv ∘ p) ⁻¹' s ∈ 𝓝 (g x) := ms
   have near := h.smoothAt.fst.continuous m
   filter_upwards [mem_nhdsWithin_of_mem_nhds near,
      self_mem_nhdsWithin, h.left.filter_mono nhdsWithin_le_nhds] with y hy fy ey
   change h.inv (g y, f x) ∈ s at hy
   rw [← show f y = f x from fy] at hy
   exact (show h.inv (g y, f y) = y from ey) ▸ hy

lemma mid_level {f : A.X → B.X} (h : SmoothAt A B f x)
    (sur : Surjective (derivAt A B f x)) (dim : k = l + 1) :
    InteriorPoint A (f ⁻¹' {f x}) x :=
 let ⟨_, m⟩ := split_one h sur dim; mid_of_localDiffeoAt m

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

abbrev LocalDiffeoAt := IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (M := ℂ) (N := ℂ)

lemma chart_near {K} (closed : IsClosed K) (large : K ∈ cocompact ℂ)
    {f : ℂ → ℂ} (loc : ∀ x ∈ K, LocalDiffeoAt f x) (inj : InjOn f K)
    (fixed : f =ᶠ[cocompact ℂ] id) :
    ∃ g : SmoothCurves.PlaneChart, (g : ℂ → ℂ) = f ∧ K ⊆ g.source := by
 obtain ⟨b, cb, e⟩ := mem_cocompact.mp (inter_mem large fixed)
 obtain ⟨r, rb⟩ := cb.isBounded.subset_ball 0
 obtain ⟨a, sub, rfl⟩ := LocalDiffeomorphism.exists_partialDiffeomorph_of_isCompact
     ((isCompact_closedBall 0 r).inter_right closed) f (fun x => loc _ x.property.2)
     (inj.mono inter_subset_right)
 let u := a.source ∩ a ⁻¹' ball 0 r
 have o : IsOpen (u ∪ bᶜ) :=
    (a.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
       a.open_source isOpen_ball).union cb.isClosed.isOpen_compl
 have h : K ⊆ u ∪ bᶜ := by
   intro x hx
   by_cases p : x ∈ b
   · have y : a x ∈ b := by
       by_contra n
       have eq := inj (e n).1 hx (e n).2
       exact n (eq.symm ▸ p)
     exact Or.inl ⟨sub ⟨ball_subset_closedBall (rb p), hx⟩, rb y⟩
   exact Or.inr p
 have inj' : InjOn a (u ∪ bᶜ) := by
    have mix {x y} (h : x ∈ u) (k : y ∈ bᶜ) (eq : a x = a y) : x = y := by
      have v : y ∈ ball 0 r := (eq.trans (e k).2 : a x = y) ▸ (show a x ∈ ball 0 r from h.2)
      exact a.injOn_source h.1 (sub ⟨ball_subset_closedBall v, (e k).1⟩) eq
    rintro x (p|p) y (q|q) eq
    · exact a.injOn_source p.1 q.1 eq
    · exact mix p q eq
    · exact (mix q p eq.symm).symm
    · exact inj (e p).1 (e q).1 eq
 have t : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a : ℂ → ℂ) (u ∪ bᶜ) := by
    intro x
    rcases x.property with m|m
    · exact a.isLocalDiffeomorphAt _ _ _ m.1
    · exact loc _ (e m).1
 obtain ⟨g, s, j⟩ := LocalDiffeomorphism.exists_partialDiffeomorph_of_isOpen o _ t inj'
 exact ⟨g, j, by rwa [s]⟩

def RegularLevelDecomposition : Prop :=
 ∀ (f : ℂ → ℝ), ContDiff ℝ ∞ f → ∀ r, IsCompact (f ⁻¹' {r}) →
 (∀ x, f x = r → Surjective (fderiv ℝ f x)) →
 ∃ R : Set (Set ℂ), R.Finite ∧ (∀ ⦃s⦄, s ∈ R → SmoothJordanCurve s) ∧
    R.PairwiseDisjoint id ∧ ⋃₀ R = f ⁻¹' {r}

open MeasureTheory

lemma RegularLevelDecomposition.build (T : RegularLevelDecomposition) {K u} (closed : IsClosed K)
    (large : K ∈ cocompact ℂ)
    (con : IsPreconnected K) (o : IsOpen u) (sub : K ⊆ u) :
    ∃ A : CocompactRegion, K ⊆ A.region ∧ closure A.region ⊆ u := by
 obtain ⟨f, z, l, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    closed o.isClosed_compl (disjoint_left.mpr fun _ x y => y (sub x))
 have d := f.contMDiff.contDiff
 have bad := Sard.measure_critical_values_zero volume f univ isOpen_univ (fun _ _ => d.contDiffAt)
 have p : 0 < volume (Ioo (0 : ℝ) 1) := by simp
 obtain ⟨r, ⟨pos, lt⟩, good⟩ := not_subset.mp (fun h => p.ne' (measure_mono_null h bad))
 have sep : K ⊆ (f ⁻¹' {r})ᶜ := fun _ x e => pos.ne ((z x).symm.trans e)
 have c : IsCompact (f ⁻¹' {r}) := by
   obtain ⟨b, c, h⟩ := mem_cocompact.mp large
   exact c.of_isClosed_subset (isClosed_singleton.preimage d.continuous)
      (compl_subset_compl.mp (h.trans sep))
 obtain ⟨R, fin, hoop, disj, rim⟩ := T f d r c
     (fun x e => Classical.byContradiction fun n => good ⟨x, ⟨mem_univ _, n⟩, e⟩)
 obtain ⟨A, m, w⟩ := cocompactRegion_of_smoothJordanCurves fin @hoop disj large con (by rwa [rim])
 rw [rim] at w
 obtain ⟨x, hx⟩ := Filter.nonempty_of_mem large
 have le : A.region ⊆ f ⁻¹' Iic r := by
   intro y hy
   change f y ≤ r
   by_contra! gt
   obtain ⟨v, t, e⟩ := A.connected.intermediate_value (m hx) hy
     d.continuous.continuousOn ⟨(z hx).trans_le pos.le, gt.le⟩
   exact w t e
 refine ⟨A, m, fun y hy => ?_⟩
 have t : f y ≤ r := closure_minimal le (isClosed_Iic.preimage d.continuous) hy
 by_contra n
 exact lt.not_ge ((l n).symm.trans_le t)

def DiffeoExtension : Prop :=
 ∀ ⦃K : Set ℂ⦄, IsClosed K → K ∈ cocompact ℂ → IsPreconnected K →
   ∀ ⦃f : ℂ → ℂ⦄, (∀ x ∈ K, LocalDiffeoAt f x) → InjOn f K → f =ᶠ[cocompact ℂ] id →
     ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ K] f

theorem RegularLevelDecomposition.diffeoExtension (T : RegularLevelDecomposition) :
    DiffeoExtension := by
 intro K cl large con f loc inj fixed
 obtain ⟨g, rfl, m⟩ := chart_near cl large loc inj fixed
 obtain ⟨A, sub, src⟩ := T.build cl large con g.open_source m
 obtain ⟨a, e⟩ := A.fill g src fixed
 exact ⟨a, eventually_of_mem (A.isOpen.mem_nhdsSet.mpr sub) (fun _ h => e h)⟩

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

abbrev ComplexPlane := OpenManifold.self ℂ Complex.finrank_real_complex

lemma smoothJordanCurve_of_chunk {f} (h : EmbeddedArc ComplexPlane .loop f) :
    SmoothJordanCurve (range f) :=
 smoothJordanCurve_of_ring f (fun x => (h.reg x (mem_univ _)).smoothAt.atPoint)
   (fun x => (h.reg x (mem_univ _)).inj) (injOn_univ.mp h.inj)

lemma smoothJordanCurves_of_curve {s} (cp : IsCompact s) (m : ∀ x ∈ s,
      InteriorPoint ComplexPlane s x) :
    ∃ R : Set (Set ℂ), R.Finite ∧ (∀ ⦃s⦄, s ∈ R → SmoothJordanCurve s) ∧
      R.PairwiseDisjoint id ∧ ⋃₀ R = s := by
 let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
 obtain ⟨ι, _, f, c, rfl⟩ := loops cp m
 let r (i : ι) := f i '' CurveShape.loop.span
 refine ⟨range r, finite_range _, ?_, ?_, sUnion_range _⟩
 · rintro _ ⟨i, rfl⟩
   rw [show r i = range (f i) from image_univ]
   exact smoothJordanCurve_of_chunk (c.embeddedArc i)
 · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ n
   exact c.sep (fun e => n (congrArg r e))

lemma regularLevelDecomposition : RegularLevelDecomposition := by
 intro f sm r cp reg
 apply smoothJordanCurves_of_curve cp
 intro x hx
 have h : SmoothAt ComplexPlane R f x := smoothAt_of_global sm.contMDiff _
 have p : Surjective (derivAt ComplexPlane R f x) := by
   rw [show derivAt ComplexPlane R f x = fderiv ℝ f x from mfderiv_eq_fderiv]
   exact reg x hx
 rw [← show f x = r from hx]
 exact mid_level h p rfl

theorem diffeoExtension {K} (closed : IsClosed K) (large : K ∈ cocompact ℂ)
    (con : IsPreconnected K)
    {f : ℂ → ℂ} (loc : ∀ x ∈ K, PlanarIsotopy.LocalDiffeoAt f x) (inj : InjOn f K)
    (fixed : f =ᶠ[cocompact ℂ] id) :
    ∃ a : Topology.Schoenflies.PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ K] f :=
 regularLevelDecomposition.diffeoExtension closed large con loc inj fixed

end

end OAI.Geometry.Manifold.PlanarIsotopy
end

section
namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Metric

structure BoundedDomain (u : Set ℂ) : Prop where
 isOpen : IsOpen u
 bounded : Bornology.IsBounded u
 connected : IsConnected u
 preconnected_compl : IsPreconnected uᶜ

variable {u s t : Set ℂ}

lemma BoundedDomain.complement_mem_cocompact (w : BoundedDomain u) : uᶜ ∈ cocompact ℂ :=
  mem_of_superset w.bounded.isCompact_closure.compl_mem_cocompact
     (compl_subset_compl.mpr subset_closure)

lemma SmoothJordanCurve.boundedDomain (h : SmoothJordanCurve s) : BoundedDomain (innerRegion s) :=
 ⟨h.open_innerRegion, h.compact_closedRegion.isBounded.subset (fun _ x => x.1),
   h.connected_innerRegion, h.closure_outerRegion ▸ h.connected_outerRegion.isPreconnected.closure⟩
lemma BoundedDomain.extend_isotopy (w : BoundedDomain u)
    (cl : IsClosed s) (con : IsPreconnected (s ∪ uᶜ))
    {f : ℂ → ℂ} (loc : ∀ x ∈ s, PlanarIsotopy.LocalDiffeoAt f x)
    (fixed : f =ᶠ[𝓝ˢ uᶜ] id) (inj : InjOn f s)
    (maps : MapsTo f (s ∩ u) u) :
    ∃ p : OAI.Topology.Schoenflies.PlaneDiffeomorph, (p : ℂ → ℂ) =ᶠ[𝓝ˢ uᶜ] id ∧ (p : ℂ → ℂ) =ᶠ[𝓝ˢ s] f := by
 have L (x : ℂ) (hx : x ∈ uᶜ) : f =ᶠ[𝓝 x] id := mem_nhdsSet_iff_forall.mp fixed x hx
 have mix : ∀ ⦃x y⦄, x ∈ s → y ∈ uᶜ → f x = f y → x = y := by
   intro x y hx hy e
   have eq : f x = y := e.trans (L y hy).eq_of_nhds
   by_cases i : x ∈ u
   · exact (hy (eq ▸ maps ⟨hx, i⟩)).elim
   exact (L _ i).eq_of_nhds.symm.trans eq
 have j : InjOn f (s ∪ uᶜ) := by
   rintro x (a|a) y (b|b) e
   · exact inj a b e
   · exact mix a b e
   · exact (mix b a e.symm).symm
   exact (L _ a).eq_of_nhds.symm.trans (e.trans (L _ b).eq_of_nhds)
 have d : ∀ x ∈ s ∪ uᶜ, PlanarIsotopy.LocalDiffeoAt f x := by
   rintro x (a|a); exact loc x a
   exact IsLocalDiffeomorphAt.congr (show PlanarIsotopy.LocalDiffeoAt id x from localDiffeoAt_id
       (A := ComplexPlane)) (L _ a)
 obtain ⟨a, e⟩ := diffeoExtension (cl.union w.isOpen.isClosed_compl)
   (mem_of_superset w.complement_mem_cocompact subset_union_right) con d j
   (eventually_of_mem w.complement_mem_cocompact (fun x hx => (L x hx).eq_of_nhds))
 have near : (a : ℂ → ℂ) =ᶠ[𝓝ˢ uᶜ] id :=
   (e.filter_mono (nhdsSet_mono subset_union_right)).trans fixed
 exact ⟨a, near, e.filter_mono (nhdsSet_mono subset_union_left)⟩
end

end OAI.Geometry.Manifold.PlanarIsotopy
end

section

namespace OAI.Topology.GermGluing

noncomputable section

open Set Filter _root_.Topology

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] {Y : Type*}

lemma pair {s t : Set X} (cs : IsClosed s) (ct : IsClosed t) {f g : X → Y}
    (compat : f =ᶠ[𝓝ˢ (s ∩ t)] g) :
    ∃ h, h =ᶠ[𝓝ˢ s] f ∧ h =ᶠ[𝓝ˢ t] g := by
 classical
 obtain ⟨w, o, l, e⟩ := mem_nhdsSet_iff_exists.mp compat
 have d : Disjoint (s \ w) (t \ w) := disjoint_left.mpr fun _ a b => a.2 (l ⟨a.1, b.1⟩)
 obtain ⟨u, v, ou, ov, m, n, r⟩ := normal_separation (cs.sdiff o) (ct.sdiff o) d
 let h x := if x ∈ u then f x else g x
 have mu : s ⊆ u ∪ w := by rw [union_comm]; exact sdiff_subset_iff.mp m
 have nv : t ⊆ v ∪ w := by rw [union_comm]; exact sdiff_subset_iff.mp n
 refine ⟨h, ?_, ?_⟩
 · filter_upwards [(ou.union o).mem_nhdsSet.mpr mu] with x hx
   exact if p : x ∈ u then if_pos p else
      (if_neg p).trans (e (hx.resolve_left p)).symm
 · filter_upwards [(ov.union o).mem_nhdsSet.mpr nv] with x hx
   exact if p : x ∈ u then (if_pos p).trans (e (hx.resolve_left (disjoint_left.mp r p)))
      else if_neg p

variable {ι : Type*}

lemma finite {a : Set ι} (fin : a.Finite) {s : ι → Set X}
    (c : ∀ i ∈ a, IsClosed (s i)) (f : ι → X → Y)
    (compat : ∀ i ∈ a, ∀ j ∈ a, f i =ᶠ[𝓝ˢ (s i ∩ s j)] f j)
    (defaultF : X → Y) :
    ∃ h, ∀ i ∈ a, h =ᶠ[𝓝ˢ (s i)] f i := by
 induction a, fin using Set.Finite.induction_on with
 | empty => exact ⟨defaultF,fun _ m => m.elim⟩
 | @insert i a _ fin ih =>
    have c' : ∀ j ∈ a, IsClosed (s j) := fun _ m => c _ (Or.inr m)
    obtain ⟨g, e⟩ := ih c' (fun _ p _ q => compat _ (Or.inr p) _ (Or.inr q))
    have mi : i ∈ insert i a := Or.inl rfl
    have k : f i =ᶠ[𝓝ˢ (s i ∩ (⋃ j ∈ a, s j))] g := by
      apply mem_nhdsSet_iff_forall.mpr
      rintro x ⟨m, l⟩
      obtain ⟨j, p, q⟩ := mem_iUnion₂.mp l
      exact ((compat i mi j (Or.inr p)).filter_mono
         (nhds_le_nhdsSet (show x ∈ s i ∩ s j from ⟨m, q⟩))).trans
           ((e j p).filter_mono (nhds_le_nhdsSet q)).symm
    obtain ⟨h, l, m⟩ := pair (c _ mi) (fin.isClosed_biUnion c') k
    refine ⟨h, ?_⟩
    rintro j (rfl|p)
    · exact l
    · exact (m.filter_mono (nhdsSet_mono (subset_biUnion_of_mem p))).trans (e j p)

end

end OAI.Topology.GermGluing

end

section

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

def MeetsBoundary {X : Type*} [TopologicalSpace X] (u s : Set X) :=
  ∀ x ∈ s, (connectedComponentIn s x \ u).Nonempty

def PairedEnds {X : Type*} [TopologicalSpace X] (u s : Set X) (x y : X) :=
  x ∈ s \ u ∧ y ∈ connectedComponentIn s x \ u ∧ x ≠ y

variable {n : ℕ}

structure ProperCurve (M : OpenManifold n) (u s : Set M.X) : Prop extends CompactCurve M s where
  ends : endpoints M s = s \ u

structure ProperArc (M : OpenManifold n) (u : Set M.X) (f : ℝ → M.X) : Prop where
  embeddedArc : EmbeddedArc M .edge f
  left : f 0 ∉ u
  right : f 1 ∉ u
  maps : MapsTo f (Ioo 0 1) u

variable {M : OpenManifold n} {u s t : Set M.X} {f : ℝ → M.X}

namespace ProperArc
variable (h : ProperArc M u f)
include h

lemma distinct : f 0 ≠ f 1 := fun e => zero_ne_one (h.embeddedArc.inj seg_zero seg_one e)

lemma flip : ProperArc M u (f ∘ CurveShape.edge.flip) where
 embeddedArc := h.embeddedArc.flip
 left := by simpa only [comp_apply, CurveShape.flip_zero] using h.right
 right := by simpa only [comp_apply, CurveShape.flip_one] using h.left
 maps := by
   rintro x ⟨l, r⟩
   exact h.maps (show 1-x ∈ _ from ⟨by linarith, by linarith⟩)

lemma ends_eq : f '' seg \ u = {f 0, f 1} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, n⟩
    rcases hx.1.eq_or_lt with rfl|l
    · exact Or.inl rfl
    rcases hx.2.eq_or_lt with rfl|r
    · exact Or.inr rfl
    exact (n (h.maps ⟨l, r⟩)).elim
  exact insert_subset ⟨⟨_, seg_zero, rfl⟩, h.left⟩
    (singleton_subset_iff.mpr ⟨⟨_, seg_one, rfl⟩, h.right⟩)

lemma pairedEnds (sub : f '' seg ⊆ s) : PairedEnds u s (f 0) (f 1) :=
 ⟨⟨sub ⟨_, seg_zero, rfl⟩, h.left⟩,
     ⟨h.embeddedArc.connected.isPreconnected.subset_connectedComponentIn
    ⟨_, seg_zero, rfl⟩ sub ⟨_, seg_one, rfl⟩, h.right⟩, h.distinct⟩

lemma properCurve [T2Space M.X] : ProperCurve M u (f '' seg) where
 toCompactCurve := h.embeddedArc.curveSet
 ends := h.embeddedArc.endpoints_eq.trans
   (show f '' ({0, 1} : Set ℝ) = _ from by rw [image_pair, h.ends_eq])

end ProperArc

variable {x y z : M.X}

namespace ProperCurve
variable (a : ProperCurve M u s)
include a

lemma tip (hx : x ∈ s \ u) : Endpoint M s x :=
 show x ∈ endpoints M s from a.ends ▸ hx

lemma not_tip (hx : x ∈ u) : ¬ Endpoint M s x :=
 fun t => (show x ∈ s \ u from a.ends ▸ (show x ∈ endpoints M s from t)).2 hx

lemma mid (hx : x ∈ s ∩ u) : InteriorPoint M s x :=
 (a.curve x hx.1).resolve_right (a.not_tip hx.2)

lemma component (hx : x ∈ s) : ProperCurve M u (connectedComponentIn s x) := by
 refine ⟨a.toCompactCurve.component hx, ?_⟩
 ext y
 change Endpoint _ _ _ ↔ _
 constructor
 · intro h
   refine ⟨h.mem, fun yu => a.not_tip yu ?_⟩
   refine h.congr ?_
   rw [connectedComponentIn_eq h.mem]
   exact (a.toCompactCurve.component_germ (connectedComponentIn_subset s x h.mem)).symm
 · rintro ⟨m, n⟩
   have ys := connectedComponentIn_subset s x m
   rw [connectedComponentIn_eq m]
   exact (a.tip ⟨ys, n⟩).congr (a.toCompactCurve.component_germ ys)

variable [T2Space M.X]

lemma eq_of_sub (b : ProperCurve M u t) (ne : t.Nonempty) (sub : t ⊆ s)
    (conn : IsPreconnected s) : t = s :=
 b.toCompactCurve.eq_of_sub a.toCompactCurve ne conn sub (by
    rw [b.ends, a.ends]; exact fun _ hx => ⟨sub hx.1, hx.2⟩)

lemma eq_component (b : ProperCurve M u t) (con : IsPreconnected t) (hx : x ∈ t) (sub : t ⊆ s) :
    t = connectedComponentIn s x :=
 (a.component (sub hx)).eq_of_sub b ⟨_, hx⟩
   (con.subset_connectedComponentIn hx sub) isPreconnected_connectedComponentIn

lemma properArc_eq (h : ProperArc M u f) (sub : f '' seg ⊆ s) :
    f '' seg = connectedComponentIn s (f 0) :=
 a.eq_component h.properCurve h.embeddedArc.connected.isPreconnected ⟨_, seg_zero, rfl⟩ sub

lemma properArc_of_edge (c : EmbeddedArc M .edge f) (eq : f '' seg = s) :
    ProperArc M u f := by
 subst s
 have dry := a.ends.symm.trans c.endpoints_eq
 rw [show CurveShape.edge.ends = ({0, 1} : Set ℝ) from rfl, image_pair] at dry
 refine ⟨c, (show f 0 ∈ f '' seg \ u from dry.symm ▸ (show f 0 ∈
         ({f 0, f 1} : Set M.X) from Or.inl rfl)).2,
    (show f 1 ∈ f '' seg \ u from dry.symm ▸ (show f 1 ∈ ({f 0, f 1} : Set M.X) from Or.inr rfl)).2, ?_⟩
 intro x hx
 by_contra n
 have m := Ioo_subset_Icc_self hx
 have k : f x ∈ ({f 0, f 1} : Set M.X) :=
   dry ▸ (show f x ∈ f '' seg \ u from ⟨⟨_, m, rfl⟩, n⟩)
 rcases k with l|r
 · exact hx.1.ne (c.inj seg_zero m l.symm)
 · exact hx.2.ne (c.inj m seg_one r)

lemma properArc_of_conn (con : IsConnected s) (hx : x ∈ s \ u) :
    ∃ f, ProperArc M u f ∧ f 0 = x ∧ f '' seg = s := by
 obtain ⟨j, f, c, e⟩ := a.toCompactCurve.embeddedArc con
 cases j with
 | loop =>
   subst s
   have t : x ∈ endpoints M _ := a.tip hx
   rw [c.endpoints_eq] at t
   obtain ⟨_, p, _⟩ := t
   exact False.elim p
 | edge =>
   have h := a.properArc_of_edge c e
   subst s
   change x ∈ f '' seg \ u at hx
   rw [h.ends_eq] at hx
   rcases hx with l|r
   · exact ⟨_, h, l.symm, rfl⟩
   · exact ⟨_,h.flip,by rw [comp_apply,CurveShape.flip_zero]; exact (show x = f 1 from r).symm,
        flip_image' _⟩

lemma properArc (hx : x ∈ s \ u) :
    ∃ f, ProperArc M u f ∧ f 0 = x ∧ f '' seg = connectedComponentIn s x :=
 (a.component hx.1).properArc_of_conn (isConnected_connectedComponentIn_iff.mpr hx.1)
    ⟨mem_connectedComponentIn hx.1, hx.2⟩

lemma pairedEnds_det (h : ProperArc M u f) (sub : f '' seg ⊆ s)
    (k : PairedEnds u s (f 0) y) : f 1 = y := by
 have m := k.2.1
 rw [← a.properArc_eq h sub, h.ends_eq] at m
 exact (show y = f 1 from m.resolve_left k.2.2.symm).symm

lemma pairedEnds_properArc (k : PairedEnds u s x y) :
    ∃ f, ProperArc M u f ∧ f 0 = x ∧ f 1 = y ∧ f '' seg = connectedComponentIn s x := by
 obtain ⟨f, h, rfl, e⟩ := a.properArc k.1
 exact ⟨_, h, rfl, a.pairedEnds_det h (by rw [e]; exact connectedComponentIn_subset _ _) k, e⟩

lemma meetsBoundary_piece (g : MeetsBoundary u s) (ht : t ∈ connectedComponentIn s '' s) :
    ∃ f, ProperArc M u f ∧ f '' seg = t := by
 obtain ⟨x, hx, rfl⟩ := ht
 obtain ⟨y, m, n⟩ := g x hx
 obtain ⟨f, h, -, e⟩ := a.properArc ⟨connectedComponentIn_subset s x m, n⟩
 exact ⟨_, h, e.trans (connectedComponentIn_eq m).symm⟩

end ProperCurve

section
variable {X : Type*} [TopologicalSpace X] {u s t : Set X} {x y : X}

lemma PairedEnds.symm (k : PairedEnds u s x y) : PairedEnds u s y x :=
 ⟨⟨connectedComponentIn_subset s x k.2.1.1, k.2.1.2⟩, ⟨by
    rw [← connectedComponentIn_eq k.2.1.1]; exact mem_connectedComponentIn k.1.1,
   k.1.2⟩, k.2.2.symm⟩

variable {Y : Type*} [TopologicalSpace Y] {f : X → Y} {v : Set Y}

lemma MeetsBoundary.connected (g : MeetsBoundary u s) (c : IsPreconnected uᶜ) :
    IsPreconnected (s ∪ uᶜ) := by
 rcases s.eq_empty_or_nonempty with rfl|⟨q,hq⟩
 · rwa [empty_union]
 obtain ⟨p, -, off⟩ := g q hq
 apply isPreconnected_of_forall p
 rintro x (hx|hx)
 · exact ⟨_, union_subset_union (connectedComponentIn_subset s x) Subset.rfl,
    Or.inr off, Or.inl (mem_connectedComponentIn hx),
    isPreconnected_connectedComponentIn.union' (g x hx) c⟩
 · exact ⟨_, subset_union_right, off, hx, c⟩

end

variable {k : ℕ} {N : OpenManifold k} {v : Set N.X} {i : M.X → N.X}

lemma mid_push (h : InteriorPoint M s x) (loc : ImmersionAt M N i x)
    (eq : map i (𝓝[s] x) = 𝓝[i '' s] (i x)) : InteriorPoint N (i '' s) (i x) := by
 obtain ⟨f, t, rfl, r, e⟩ := h
 exact ⟨_, _, rfl, loc.comp r, by rw [← map_map, e, eq]⟩

lemma tip_push (h : Endpoint M s x) (loc : ImmersionAt M N i x)
    (eq : map i (𝓝[s] x) = 𝓝[i '' s] (i x)) : Endpoint N (i '' s) (i x) := by
 obtain ⟨f, t, rfl, r, e⟩ := h
 exact ⟨_, _, rfl, loc.comp r, by rw [← map_map, e, eq]⟩

lemma properCurve_of (cp : IsCompact s) (mid : ∀ x ∈ s ∩ u, InteriorPoint M s x)
    (tip : ∀ x ∈ s \ u, Endpoint M s x) : ProperCurve M u s := by
 refine ⟨⟨cp, fun x hx => (em (x ∈ u)).elim (fun y => Or.inl (mid _ ⟨hx, y⟩))
   (fun y => Or.inr (tip _ ⟨hx, y⟩))⟩, ?_⟩
 exact Subset.antisymm
   (fun _ t => ⟨Endpoint.mem t, fun y => Endpoint.not_interiorPoint t (mid _ ⟨Endpoint.mem t, y⟩)⟩)
   (fun _ h => tip _ h)

lemma ProperCurve.image [T2Space N.X] (a : ProperCurve M u s) (loc : ∀ x ∈ s, ImmersionAt M N i x)
    (inj : InjOn i s) (mem : ∀ x ∈ s, i x ∈ v ↔ x ∈ u) :
    ProperCurve N v (i '' s) := by
 have c : ContinuousOn i s := fun _ x => (loc _ x).continuous.continuousWithinAt
 apply properCurve_of (a.compact.image_of_continuousOn c)
 · rintro _ ⟨⟨x, h, rfl⟩, m⟩
   exact mid_push (a.mid ⟨h, (mem _ h).mp m⟩) (loc _ h)
      (compact_map a.compact c inj h)
 · rintro _ ⟨⟨x, h, rfl⟩, m⟩
   exact tip_push (a.tip ⟨h, mt (mem _ h).mpr m⟩) (loc _ h)
      (compact_map a.compact c inj h)

end

end OAI.Geometry.Manifold.PlanarIsotopy

end

section

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

def normalChart (f : ℝ → ℂ) (z : ℂ) :=
 f z.re + z.im • (Complex.I * deriv f z.re)

lemma normalChart_center (f : ℝ → ℂ) (t : ℝ) : normalChart f t = f t := by simp [normalChart]

variable {f g : ℝ → ℂ} {t : ℝ}

lemma normalChart_germ (e : f =ᶠ[𝓝 t] g) : normalChart f =ᶠ[𝓝 (t : ℂ)] normalChart g := by
 have h : Tendsto Complex.re (𝓝 (t : ℂ)) (𝓝 t) := Complex.continuous_re.continuousAt
 filter_upwards [h.eventually e, h.eventually e.deriv] with z hz hd
 rw [normalChart, normalChart, hz, hd]

lemma normalChart_localDiffeoAt (r : ImmersionAt R ComplexPlane f t) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) := by
 have near : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ f x := r.smoothAt.mono fun _ h => h.contDiffAt
 have deriv_sm {x} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
    (h.fderiv_right (by simp)).clm_apply contDiffAt_const
 have s : SmoothAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) := by
   have h : Tendsto Complex.re (𝓝 (t : ℂ)) (𝓝 t) := Complex.continuous_re.continuousAt
   change ∀ᶠ z : ℂ in 𝓝 (t : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (normalChart f) z
   filter_upwards [h.eventually near] with z hz
   change ContDiffAt ℝ ∞ f z.re at hz
   exact ((hz.comp z Complex.reCLM.contDiff.contDiffAt).add
      (Complex.imCLM.contDiff.contDiffAt.smul
        (contDiffAt_const.mul ((deriv_sm hz).comp z Complex.reCLM.contDiff.contDiffAt)))).contMDiffAt
 apply s.localDiffeoAt_inj _ rfl
 have m : DifferentiableAt ℝ (fun z : ℂ => Complex.I * deriv f z.re) (t : ℂ) :=
   (contDiffAt_const.mul ((deriv_sm near.self_of_nhds).comp
       (t:ℂ) Complex.reCLM.contDiff.contDiffAt)).differentiableAt (by simp)
 have has := (((near.self_of_nhds.differentiableAt (by simp)).hasDerivAt.hasFDerivAt).comp
    (t : ℂ) Complex.reCLM.hasFDerivAt).add (Complex.imCLM.hasFDerivAt.smul m.hasFDerivAt)
 have nz : deriv f t ≠ 0 := by
   have j : Injective (fderiv ℝ f t) := by
     rw [← mfderiv_eq_fderiv]
     exact r.inj
   exact fun z => one_ne_zero (j (z.trans (map_zero _).symm))
 have eval (v : ℂ) :
     derivAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) v = v * deriv f t := by
   rw [show derivAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) =
       _ from mfderiv_eq_fderiv.trans has.fderiv]
   simp
   change (v.re : ℂ) * _ + (v.im : ℂ) * (Complex.I * deriv f t) = _
   rw [← mul_assoc, ← add_mul, Complex.re_add_im]
 change Injective (fun v : ℂ => (derivAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) v : ℂ))
 exact fun x y k => mul_right_cancel₀ nz ((eval x).symm.trans (k.trans (eval y)))

lemma normalChart_chart (r : EmbeddedArc ComplexPlane .edge f) :
    ∃ a : Topology.Schoenflies.SmoothCurves.PlaneChart, (a : ℂ → ℂ) = normalChart f ∧
      ∀ t ∈ seg, (t : ℂ) ∈ a.source := by
 have cp : IsCompact ((↑) '' seg : Set ℂ) :=
   isCompact_Icc.image Complex.continuous_ofReal
 have loc : ∀ z ∈ ((↑) '' seg : Set ℂ), PlanarIsotopy.LocalDiffeoAt (normalChart f) z := by
   rintro _ ⟨t, m, rfl⟩
   exact normalChart_localDiffeoAt (r.reg t m)
 have inj : InjOn (normalChart f) ((↑) '' seg : Set ℂ) := by
   rintro _ ⟨v, m, rfl⟩ _ ⟨w, n, rfl⟩ e
   rw [normalChart_center, normalChart_center] at e
   rw [r.inj m n e]
 obtain ⟨a, l, e⟩ := LocalDiffeomorphism.exists_partialDiffeomorph_of_isCompact cp _
      (fun z => loc _ z.property) inj
 exact ⟨a, e, fun _ m => l ⟨_, m, rfl⟩⟩

lemma arc_transport (r : EmbeddedArc ComplexPlane .edge f) (p : EmbeddedArc ComplexPlane .edge g) :
    ∃ F : ℂ → ℂ, (∀ x ∈ f '' seg, PlanarIsotopy.LocalDiffeoAt F x) ∧
      (∀ t ∈ seg, F (f t) = g t) ∧
      ∀ t ∈ seg, f =ᶠ[𝓝 t] g → F =ᶠ[𝓝 (f t)] id := by
 obtain ⟨a, e, l⟩ := normalChart_chart r
 have center (t : ℝ) : a (t : ℂ) = f t := (congrFun e _).trans (normalChart_center _ t)
 have tar {t} (m : t ∈ seg) : f t ∈ a.target :=
    center t ▸ a.mem_target (l t m)
 have back {t} (m : t ∈ seg) : a.symm (f t) = (t : ℂ) := by
    rw [← center]; exact a.symm_apply_apply (l t m)
 refine ⟨normalChart g ∘ a.symm, ?_, fun t m => by rw [comp_apply, back m, normalChart_center], ?_⟩
 · rintro _ ⟨t, m, rfl⟩
   have h : PlanarIsotopy.LocalDiffeoAt (normalChart g) (a.symm (f t)) := by
     rw [back m]
     exact normalChart_localDiffeoAt (p.reg t m)
   exact (a.symm.isLocalDiffeomorphAt _ _ _ (tar m)).comp _ _ h
 · intro t m germ
   have h : Tendsto a.symm (𝓝 (f t)) (𝓝 (t : ℂ)) :=
      (back m) ▸ a.symm.toOpenPartialHomeomorph.continuousAt (tar m)
   filter_upwards [h.eventually (normalChart_germ germ.symm),
     a.open_target.mem_nhds (tar m)] with x hx k
   exact hx.trans ((congrFun e _).symm.trans (a.apply_symm_apply k))

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)

variable {u s t : Set ℂ}

private lemma aligned {f g : ℝ → ℂ} (p : ProperArc ComplexPlane u f)
    (q : ProperArc ComplexPlane u g)
    (l : f 0 = g 0) (r : f 1 = g 1)
    (same : (f '' seg) =ᶠ[𝓝 (f 0)] (g '' seg) ∧
            (f '' seg) =ᶠ[𝓝 (f 1)] (g '' seg)) :
    ∃ j : ℝ → ℂ, ProperArc ComplexPlane u j ∧ j '' seg = g '' seg ∧
      f =ᶠ[𝓝 0] j ∧ f =ᶠ[𝓝 1] j := by
 have e0 (a : ℝ) (m : a ∈ seg) (eq : f a = g a)
     (e : (f '' seg) =ᶠ[𝓝 (f a)] (g '' seg)) :
     map f (𝓝[seg] a) ≤ map g (𝓝[seg] a) :=
   ((p.embeddedArc.map_span m).trans ((nhdsWithin_eq_iff_eventuallyEq.mpr e).trans
       ((congrArg (fun x => 𝓝[g '' seg] x) eq).trans (q.embeddedArc.map_span m).symm))).le
 obtain ⟨j, c, x, y, k, h, e, d⟩ := q.embeddedArc.immersedArc.ends
    (p.embeddedArc.reg 0 seg_zero) (p.embeddedArc.reg 1 seg_one) l r
    (seg_nhds_zero ▸ e0 0 seg_zero l same.1)
    (seg_nhds_one ▸ e0 1 seg_one r same.2)
 have bij := profile_seg x y
 have eq : j '' seg = g '' seg := by rw [k.image_eq,image_comp,bij.image_eq]
 have rj : EmbeddedArc ComplexPlane .edge j :=
    ⟨h, (q.embeddedArc.inj.comp bij.injOn bij.mapsTo).congr k.symm⟩
 exact ⟨j, q.properCurve.properArc_of_edge rj eq, eq, e.symm, d.symm⟩

private structure LocalCurveMatching (u t c : Set ℂ) (F : ℂ → ℂ) : Prop where
 loc : ∀ x ∈ c, PlanarIsotopy.LocalDiffeoAt F x
 inj : InjOn F c
 preservesInterior : ∀ x ∈ c, F x ∈ u ↔ x ∈ u
 range : MapsTo F c t
 near : F =ᶠ[𝓝ˢ (c ∩ uᶜ)] id
 fills : ∀ z ∈ F '' c, F '' c = connectedComponentIn t z

private lemma LocalCurveMatching.congr {c} {F G} (h : LocalCurveMatching u t c F)
    (e : G =ᶠ[𝓝ˢ c] F) :
    LocalCurveMatching u t c G := by
 have k : EqOn G F c := fun _ x => (e.filter_mono (nhds_le_nhdsSet x)).eq_of_nhds
 exact ⟨fun _ x => IsLocalDiffeomorphAt.congr (h.loc _ x) (e.filter_mono (nhds_le_nhdsSet x)),
    h.inj.congr k.symm, fun x m => by rw [k m]; exact h.preservesInterior x m,
    fun _ m => by rw [k m]; exact h.range m,
    (e.filter_mono (nhdsSet_mono inter_subset_left)).trans h.near,
    by rw [k.image_eq]; exact h.fills⟩

private lemma fit_part
    (a : ProperCurve ComplexPlane u s) (b : ProperCurve ComplexPlane u t) (ga : MeetsBoundary u s)
    (same : s =ᶠ[𝓝ˢ uᶜ] t)
    (pairs : ∀ x y, PairedEnds u s x y → PairedEnds u t x y)
    {c} (hc : c ∈ connectedComponentIn s '' s) : ∃ F, LocalCurveMatching u t c F := by
 obtain ⟨f, p, rfl⟩ := a.meetsBoundary_piece ga hc
 have sub : f '' seg ⊆ s := by
    obtain ⟨_, _, e⟩ := hc
    rw [← e]; exact connectedComponentIn_subset _ _
 obtain ⟨g, q, l, r, eq⟩ := b.pairedEnds_properArc (pairs _ _ (p.pairedEnds sub))
 have sub' : g '' seg ⊆ t := by rw [eq]; exact connectedComponentIn_subset _ _
 have germ {z} (m : z ∈ f '' seg) (n : z ∈ g '' seg) (d : z ∉ u) :
     (f '' seg) =ᶠ[𝓝 z] (g '' seg) := by
   rw [a.eq_component p.properCurve p.embeddedArc.connected.isPreconnected m sub,
       b.eq_component q.properCurve q.embeddedArc.connected.isPreconnected n sub']
   exact (a.toCompactCurve.component_germ (sub m)).symm.trans
     ((same.filter_mono (nhds_le_nhdsSet (show z ∈ uᶜ from d))).trans
       (b.toCompactCurve.component_germ (sub' n)))
 obtain ⟨j, h, e, k, w⟩ := aligned p q l.symm r.symm
   ⟨germ ⟨_, seg_zero, rfl⟩ ⟨_, seg_zero, l⟩ p.left,
    germ ⟨_, seg_one, rfl⟩ ⟨_, seg_one, r⟩ p.right⟩
 obtain ⟨F, loc, act, id⟩ := arc_transport p.embeddedArc h.embeddedArc
 have img : F '' (f '' seg) = g '' seg := by
    rw [← image_comp, ← e]
    exact image_congr (fun x m => act x m)
 refine ⟨_, loc, ?_, ?_, mapsTo_iff_image_subset.mpr (by rw [img]; exact sub'), ?_, ?_⟩
 · rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ d
   rw [act x m, act y n] at d
   rw [h.embeddedArc.inj m n d]
 · rintro _ ⟨x, m, rfl⟩
   rw [act x m]
   rcases m.1.eq_or_lt with rfl|lo
   · exact iff_of_false h.left p.left
   rcases m.2.eq_or_lt with rfl|hi
   · exact iff_of_false h.right p.right
   exact iff_of_true (h.maps ⟨lo, hi⟩) (p.maps ⟨lo, hi⟩)
 · change F =ᶠ[𝓝ˢ (f '' seg \ u)] _
   rw [p.ends_eq]
   apply mem_nhdsSet_iff_forall.mpr
   rintro x (rfl|rfl : x = _ ∨ x = _)
   · exact id _ seg_zero k
   · exact id _ seg_one w
 · rw [img, eq]
   exact fun _ m => connectedComponentIn_eq m

private lemma fit_all
    (o : IsOpen u) (a : ProperCurve ComplexPlane u s)
    (parts : ∀ c ∈ connectedComponentIn s '' s, ∃ F, LocalCurveMatching u t c F) :
    ∃ F, F =ᶠ[𝓝ˢ uᶜ] id ∧ ∀ x ∈ s, LocalCurveMatching u t (connectedComponentIn s x) F := by
 let : NormalSpace ComplexPlane.X := inferInstanceAs (NormalSpace ℂ)
 choose! G h using parts
 have pair : ∀ c ∈ connectedComponentIn s '' s,
              ∀ d ∈ connectedComponentIn s '' s, G c =ᶠ[𝓝ˢ (c ∩ d)] G d := by
   rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
   apply mem_nhdsSet_iff_forall.mpr
   rintro z ⟨m, n⟩
   rw [connectedComponentIn_eq m, connectedComponentIn_eq n]
   exact EventuallyEq.rfl
 have cl : ∀ c ∈ connectedComponentIn s '' s, IsClosed c := by
   rintro _ ⟨x, m, rfl⟩; exact (a.component m).compact.isClosed
 obtain ⟨J, e⟩ := Topology.GermGluing.finite (s := fun c => c) a.toCompactCurve.finite cl G pair id
 have fits (x) (m : x ∈ s) : LocalCurveMatching u t (connectedComponentIn s x) J :=
    (h _ ⟨_, m, rfl⟩).congr (e _ ⟨_, m, rfl⟩)
 have near : J =ᶠ[𝓝ˢ (s ∩ uᶜ)] id := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro x ⟨m, n⟩
    exact (fits x m).near.filter_mono
      (nhds_le_nhdsSet (show x ∈ connectedComponentIn s x ∩ uᶜ from
        ⟨mem_connectedComponentIn m, n⟩))
 obtain ⟨F, l, r⟩ := Topology.GermGluing.pair a.compact.isClosed o.isClosed_compl near
 exact ⟨_, r, fun _ m => (fits _ m).congr
    (l.filter_mono (nhdsSet_mono (connectedComponentIn_subset _ _)))⟩

private lemma match_core (w : BoundedDomain u)
    (a : ProperCurve ComplexPlane u s) (ga : MeetsBoundary u s) (gb : MeetsBoundary u t)
    (same : s =ᶠ[𝓝ˢ uᶜ] t)
    {F} (fixed : F =ᶠ[𝓝ˢ uᶜ] id)
    (h : ∀ x ∈ s, LocalCurveMatching u t (connectedComponentIn s x) F) :
    ∃ p : OAI.Topology.Schoenflies.PlaneDiffeomorph, (p : ℂ → ℂ) =ᶠ[𝓝ˢ uᶜ] id ∧ p '' s = t := by
 have dry {x} (n : x ∉ u) : F x = x :=
    (fixed.filter_mono (nhds_le_nhdsSet (show x ∈ uᶜ from n))).eq_of_nhds
 have eq {x} (m : x ∈ s) :
     F '' connectedComponentIn s x = connectedComponentIn t (F x) :=
   (h _ m).fills _ ⟨_, mem_connectedComponentIn m, rfl⟩
 have inj : InjOn F s := by
   intro x m y n e
   obtain ⟨z, k, p⟩ := ga x m
   have hz : z ∈ F '' connectedComponentIn s x := ⟨_, k, dry p⟩
   rw [eq m, e, ← eq n] at hz
   obtain ⟨v, k', rfl⟩ := hz
   rw [dry (mt ((h _ n).preservesInterior _ k').mpr p)] at k
   exact (h _ m).inj (mem_connectedComponentIn m)
     (by rw [connectedComponentIn_eq k, ← connectedComponentIn_eq k']
         exact mem_connectedComponentIn n) e
 have img : F '' s = t := by
   apply Subset.antisymm
   · rintro _ ⟨x, m, rfl⟩
     exact (h _ m).range (mem_connectedComponentIn m)
   · intro y n
     obtain ⟨z, k, p⟩ := gb y n
     have m : z ∈ s :=
        (iff_of_eq (same.filter_mono (nhds_le_nhdsSet (show z ∈ uᶜ from p))).eq_of_nhds).mpr
          (connectedComponentIn_subset t y k)
     exact image_mono (connectedComponentIn_subset s z)
       (by rw [eq m,dry p,← connectedComponentIn_eq k]
           exact mem_connectedComponentIn n)
 obtain ⟨q, l, e⟩ := w.extend_isotopy a.compact.isClosed (ga.connected w.preconnected_compl)
    (fun x m => (h _ m).loc x (mem_connectedComponentIn m)) fixed inj
    (fun x m => ((h _ m.1).preservesInterior x (mem_connectedComponentIn m.1)).mpr m.2)
 exact ⟨q, l, (image_congr (fun _ x =>
     (e.filter_mono (nhds_le_nhdsSet x)).eq_of_nhds)).trans img⟩

theorem match_properCurve (w : BoundedDomain u)
    (a : ProperCurve ComplexPlane u s) (b : ProperCurve ComplexPlane u t)
    (ga : MeetsBoundary u s) (gb : MeetsBoundary u t)
    (same : s =ᶠ[𝓝ˢ uᶜ] t)
    (pairs : ∀ x y, PairedEnds u s x y → PairedEnds u t x y) :
    ∃ p : OAI.Topology.Schoenflies.PlaneDiffeomorph, (p : ℂ → ℂ) =ᶠ[𝓝ˢ uᶜ] id ∧ p '' s = t :=
 let ⟨_, fixed, h⟩ := fit_all w.isOpen a (fun _ => fit_part a b ga same pairs)
 match_core w a ga gb same fixed h
end
end OAI.Geometry.Manifold.PlanarIsotopy
end

-- 在嵌套闭圆盘外逐层固定映射，同时控制原像和像的直径，得到仅在中心可能不光滑的同胚。
namespace ShrinkArc

open Set Function Filter Metric Topology
open scoped ContDiff Manifold

variable {X : Type} [MetricSpace X]

structure Nest (A : ℕ → Set X) (p : X) : Prop where
  cl : ∀ n, IsClosed (A n)
  dec : Antitone A
  near : ∀ n, A n ∈ 𝓝 p
  small : ∀ U ∈ 𝓝 p, ∃ n, A n ⊆ U

variable {A B : ℕ → Set X} {p q : X}

lemma Nest.exit (a : Nest A p) {x} (hx : x ≠ p) : ∃ n, x ∉ A n := by
  obtain ⟨n, hn⟩ := a.small {x}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hx))
  exact ⟨n, fun h => hn h rfl⟩

lemma Nest.limit (a : Nest A p) (b : Nest B q) (f : ℕ → X ≃ₜ X)
    (fg : ∀ n, f n '' A n = B n)
    (st : ∀ n, EqOn (f (n+1)) (f n) (A n)ᶜ) :
    ∃ g : X → X, Continuous g ∧ g p = q ∧ ∀ n, EqOn g (f n) (A n)ᶜ := by
  classical
  have stable {x n} (hx : x ∉ A n) {m} (hm : n ≤ m) : f m x = f n x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (st m (fun h => hx (a.dec hm h))).trans ih
  let g (x : X) := if h : x = p then q else f (a.exit h).choose x
  have gp : g p = q := dif_pos rfl
  have eq (n) : EqOn g (f n) (A n)ᶜ := by
    intro x h
    have ne : x ≠ p := fun e => h (e.symm ▸ mem_of_mem_nhds (a.near n))
    rw [show g x = f (a.exit ne).choose x from dif_neg ne]
    exact (le_total n (a.exit ne).choose).elim (stable h)
      (fun l => (stable (a.exit ne).choose_spec l).symm)
  refine ⟨g, continuous_iff_continuousAt.mpr fun x => ?_, gp, eq⟩
  by_cases e : x = p
  · subst x
    rw [ContinuousAt, gp]
    intro U hU
    obtain ⟨n, hn⟩ := b.small U hU
    change g ⁻¹' U ∈ 𝓝 p
    refine mem_of_superset (a.near n) (fun y hy => hn ?_)
    by_cases he : y = p
    · rw [he, gp]
      exact mem_of_mem_nhds (b.near n)
    obtain ⟨m, hm⟩ := a.exit he
    have l : n ≤ m := le_of_not_ge fun w => hm (a.dec w hy)
    have h : ∀ k, n ≤ k → f k y ∈ B n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rw [← fg]; exact mem_image_of_mem _ hy
      | succ k hk ih =>
        by_cases j : y ∈ A k
        · by_contra t
          obtain ⟨z, ez⟩ := (f k).surjective (f (k+1) y)
          have hz : z ∉ A k := fun i => t (b.dec hk (by rw [← fg]; exact ⟨z,i,ez⟩))
          have e : z = y := (f (k+1)).injective ((st k hz).trans ez)
          exact hz (e.symm ▸ j)
        · rw [st k j]
          exact ih
    rw [show g y = f m y from eq m hm]
    exact h m l
  obtain ⟨n, hn⟩ := a.exit e
  exact (f n).continuous.continuousAt.congr (eventuallyEq_of_mem
    ((a.cl n).isOpen_compl.mem_nhds hn) (eq n).symm)

lemma glue (a : Nest A p) (b : Nest B q) (f : ℕ → X ≃ₜ X)
    (fg : ∀ n, f n '' A n = B n)
    (st : ∀ n, EqOn (f (n+1)) (f n) (A n)ᶜ) :
    ∃ g : X ≃ₜ X, g p = q ∧ (∀ n, EqOn g (f n) (A n)ᶜ) ∧
      (∀ n, EqOn g.symm (f n).symm (B n)ᶜ) := by
  have off {n x} (h : x ∉ A n) : f n x ∉ B n := by
    rw [← fg]
    exact (image_compl_subset (f n).injective) (mem_image_of_mem _ h)
  have back {n y} (h : y ∉ B n) : (f n).symm y ∉ A n := fun k =>
    h (by rw [← fg]; exact ⟨_, k, (f n).apply_symm_apply _⟩)
  obtain ⟨g,c,u,m⟩ := a.limit b f fg st
  obtain ⟨i,d,v,l⟩ := b.limit a (fun n => (f n).symm)
    (fun n => by rw [← fg, image_image]; simp) (by
      intro n y hy
      apply (f (n+1)).injective
      rw [Homeomorph.apply_symm_apply, st n (back hy), Homeomorph.apply_symm_apply])
  have left : LeftInverse i g := by
    intro x
    by_cases e : x = p
    · rw [e,u,v]
    obtain ⟨n,h⟩ := a.exit e
    rw [m n h, l n (off h), Homeomorph.symm_apply_apply]
  have right : RightInverse i g := by
    intro y
    by_cases e : y = q
    · rw [e,v,u]
    obtain ⟨n,h⟩ := b.exit e
    rw [l n h, m n (back h), Homeomorph.apply_symm_apply]
  exact ⟨⟨⟨g,i,left,right⟩,c,d⟩,u,m,l⟩

end ShrinkArc

namespace ShrinkArc

open Set Function Filter Metric Topology
open scoped ContDiff Manifold

variable {X : Type} [MetricSpace X]

lemma nest_of_shrink {A : ℕ → Set X} (h : ∀ n, IsCompact (A n))
    (hn : ∀ n, (A n).Nonempty) (d : ∀ n, A (n+1) ⊆ interior (A n))
    (sm : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ x ∈ A n, ∀ y ∈ A n, dist x y < ε) :
    ∃ p, Nest A p := by
  have dc (n) : A (n+1) ⊆ A n := (d n).trans interior_subset
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A dc hn (h 0) (fun n => (h n).isClosed)
  have m := mem_iInter.mp hp
  refine ⟨p, fun n => (h n).isClosed, antitone_nat_of_succ_le dc,
    fun n => mem_interior_iff_mem_nhds.mp (d n (m _)), ?_⟩
  intro U hU
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,he⟩ := sm r hr
  exact ⟨n, fun _ hx => sub (he _ hx p (m n))⟩

abbrev PD := ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ
def LD (f : ℂ → ℂ) (x : ℂ) := ∃ a : PD, f =ᶠ[𝓝 x] a

lemma plane_limit {A B : ℕ → Set ℂ} {p q : ℂ} {s t : Set ℂ}
    (a : Nest A p) (b : Nest B q) (f : ℕ → PD)
    (fg : ∀ n, f n '' A n = B n)
    (st : ∀ n, EqOn (f (n+1)) (f n) (A n)ᶜ)
    (hp : p ∈ s) (ht : IsClosed t)
    (same : ∀ n, ∀ x ∉ A n, x ∈ s ↔ f n x ∈ t)
    (hit : ∀ n, (B n ∩ t).Nonempty) :
    ∃ g : ℂ ≃ₜ ℂ, g '' s = t ∧ (∀ x ≠ p, LD g x) ∧
      EqOn g (f 0) (A 0)ᶜ := by
  obtain ⟨g,e,eq,_⟩ := glue a b (fun n => (f n).toHomeomorph) fg st
  have qt : q ∈ t := by
    by_contra h
    obtain ⟨n,w⟩ := b.small tᶜ (ht.isOpen_compl.mem_nhds h)
    obtain ⟨x,i,j⟩ := hit n
    exact w i j
  have eq' : ∀ n, EqOn g (f n) (A n)ᶜ := eq
  have mem (x) : x ∈ s ↔ g x ∈ t := by
    by_cases h : x = p
    · rw [h,e]
      exact iff_of_true hp qt
    obtain ⟨n,y⟩ := a.exit h
    rw [eq' n y]
    exact same n x y
  refine ⟨g, Subset.antisymm (image_subset_iff.mpr fun x h => (mem x).mp h) ?_, ?_, eq' 0⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := g.surjective y
    exact ⟨x,(mem x).mpr hy,rfl⟩
  · intro x hx
    obtain ⟨n,i⟩ := a.exit hx
    exact ⟨f n,eventuallyEq_of_mem ((a.cl n).isOpen_compl.mem_nhds i) (eq' n)⟩

end ShrinkArc

namespace ShrinkArc

noncomputable section
open Function Set Metric Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

lemma radial {c : ℝ → ℝ} (s : ContDiff ℝ ∞ c) (m : Monotone c)
    (pos : ∀ r, 0 < c r) :
    ∃ d : PD, ∀ x, d x = c (‖x‖^2) • x := by
  let a (x : ℂ) := c (‖x‖^2)
  let f (x : ℂ) := a x • x
  have sa : ContDiff ℝ ∞ a := s.comp (contDiff_id.norm_sq ℝ)
  have sf : ContDiff ℝ ∞ f := sa.smul contDiff_id
  have loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := by
    intro x
    let L := fderiv ℝ a x
    have nn : 0 ≤ L x := by
      have h := ((s.differentiable (by simp)) (‖x‖^2)).hasDerivAt.hasFDerivAt.comp x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have he : L = _ := h.fderiv
      rw [he]
      have u : 0 ≤ deriv c (‖x‖^2) := m.deriv_nonneg
      simp [real_inner_self_eq_norm_sq]
      all_goals positivity
    have inj : Injective (fderiv ℝ f x) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      have h := ((sa.differentiable (by simp)) x).hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) x)
      rw [show fderiv ℝ f x = _ from h.fderiv] at hy
      have e : a x • y + L y • x = 0 := hy
      have z := congrArg L e
      rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul,
          mul_comm (L y),← add_mul] at z
      have t := (mul_eq_zero.mp z).resolve_left (add_pos_of_pos_of_nonneg (pos _) nn).ne'
      rw [t,zero_smul,add_zero] at e
      exact (smul_eq_zero.mp e).resolve_left (pos _).ne'
    let E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap inj).toContinuousLinearEquiv
    exact OAI.Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv
      (Eventually.of_forall fun _ => sf.contDiffAt) ⟨E,rfl⟩
  have bij : Bijective f := by
    have ma {x y : ℂ} (h : ‖x‖ ≤ ‖y‖) : a x ≤ a y := m (pow_le_pow_left₀ (norm_nonneg _) h 2)
    have inc {x y : ℂ} (h : ‖x‖ < ‖y‖) : ‖f x‖ < ‖f y‖ := by
      simp only [f,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < a x from pos _),
        abs_of_pos (show 0 < a y from pos _)]
      exact (mul_lt_mul_of_pos_left h (show 0 < a x from pos _)).trans_le
        (mul_le_mul_of_nonneg_right (ma h.le) (norm_nonneg _))
    constructor
    · intro x y e
      have w : ‖x‖ = ‖y‖ := le_antisymm
        (le_of_not_gt fun h => (inc h).ne (congrArg norm e.symm))
        (le_of_not_gt fun h => (inc h).ne (congrArg norm e))
      have r : a x = a y := by simp only [a,w]
      unfold f at e
      rw [r] at e
      exact smul_right_injective _ (show a y ≠ 0 from (pos _).ne') e
    · intro y
      let b (r : ℝ) := a (r • y)*r
      have hb : Continuous b := (sa.continuous.comp (continuous_id.smul continuous_const)).mul continuous_id
      have l : 1 ≤ b (c 0)⁻¹ :=
        by unfold b; rw [← div_eq_mul_inv]; exact (one_le_div₀ (pos 0)).mpr (m (sq_nonneg _))
      obtain ⟨r,_,hr⟩ := intermediate_value_Icc (inv_pos.mpr (pos 0)).le hb.continuousOn
        (show (1:ℝ) ∈ Icc (b 0) (b (c 0)⁻¹) from ⟨by simp [b],l⟩)
      exact ⟨r • y, by unfold f; rw [smul_smul,show a (r • y)*r=1 from hr,one_smul]⟩
  exact ⟨loc.diffeomorphOfBijective bij,fun _ => rfl⟩

end
end ShrinkArc

namespace ShrinkArc

open Function Set Metric Filter Topology
open scoped ContDiff Manifold

def disk := ball (0 : ℂ) 1
def axis := {z : ℂ | z.im = 0}

theorem compress {K : Set ℂ} (cp : IsCompact K) (sub : K ⊆ disk)
    {U : Set ℂ} (hu : U ∈ 𝓝 0) :
    ∃ d : PD, EqOn d id diskᶜ ∧ (∀ z, d z ∈ axis ↔ z ∈ axis) ∧ MapsTo d K U := by
  obtain ⟨δ,dpos,w⟩ := Metric.mem_nhds_iff.mp hu
  by_cases k : K.Nonempty
  · obtain ⟨x,hx,b⟩ := cp.exists_isMaxOn k (continuous_norm.continuousOn)
    have xlt : ‖x‖ < 1 := mem_ball_zero_iff.mp (sub hx)
    let a := min (δ/2) (1/2 : ℝ)
    have ap : 0 < a := by unfold a; positivity
    have ad : a < δ := (min_le_left _ _).trans_lt (half_lt_self dpos)
    have al : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let R := ‖x‖^2
    have hR : 0 < 1 - R := sub_pos.mpr (by unfold R; nlinarith [norm_nonneg x])
    let c (r : ℝ) := a + (1-a)*Real.smoothTransition ((r-R)/(1-R))
    have cs : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
    have cm : Monotone c := fun i j h => add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hR.le))
      (sub_nonneg.mpr al.le))
    have nz (r) : 0 < c r := add_pos_of_pos_of_nonneg ap
      (mul_nonneg (sub_nonneg.mpr al.le) (Real.smoothTransition.nonneg _))
    obtain ⟨d, hd⟩ := radial cs cm nz
    refine ⟨d,?_,?_,?_⟩
    · intro z hz
      have le : 1 ≤ ‖z‖ := le_of_not_gt fun l => hz (mem_ball_zero_iff.mpr l)
      rw [hd, show c (‖z‖^2) = 1 from by
        unfold c
        rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hR).mpr (by nlinarith))]
        ring,one_smul]
      rfl
    · intro z
      rw [hd]
      change (c _ • z).im = 0 ↔ z.im = 0
      simp [Complex.smul_im, (nz _).ne']
    · intro z hz
      have zl : ‖z‖ ≤ ‖x‖ := b hz
      have e : c (‖z‖^2) = a := by
        unfold c
        have h : ‖z‖^2 ≤ R := pow_le_pow_left₀ (norm_nonneg _) zl 2
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hR.le),mul_zero,add_zero]
      apply w
      rw [mem_ball_zero_iff,hd,e,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
      exact (mul_lt_of_lt_one_right ap (zl.trans_lt xlt)).trans ad
  exact ⟨Diffeomorph.refl _ _ _,fun _ _ => rfl,fun _ => Iff.rfl,
    fun _ h => (k ⟨_,h⟩).elim⟩

end ShrinkArc


namespace ShrinkArc

noncomputable section
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

def win (a : PD) := a ⁻¹' disk
def tile (a : PD) := a ⁻¹' closedBall (0:ℂ) 1
def cut (s : Set ℂ) (a : PD) := (s \ win a) ∪ (tile a ∩ a ⁻¹' axis)
lemma winOpen (a : PD) : IsOpen (win a) := isOpen_ball.preimage a.continuous
lemma winSub (a : PD) : win a ⊆ tile a := preimage_mono ball_subset_closedBall
lemma tileCp (a : PD) : IsCompact (tile a) := by
  have e : tile a = a.symm '' closedBall 0 1 :=
    (a.symm.toHomeomorph.image_eq_preimage_symm _).symm
  rw [e]
  exact (isCompact_closedBall _ _).image a.symm.continuous
lemma cutCl {s : Set ℂ} (h : IsClosed s) (a : PD) : IsClosed (cut s a) :=
  (h.sdiff (winOpen a)).union ((tileCp a).isClosed.inter
    ((isClosed_eq Complex.continuous_im continuous_const).preimage a.continuous))
lemma cut_out (s : Set ℂ) (a : PD) {x} (hx : x ∉ tile a) : x ∈ cut s a ↔ x ∈ s :=
  ⟨fun h => h.elim And.left (fun e => (hx e.1).elim),
    fun h => Or.inl ⟨h,fun i => hx (winSub _ i)⟩⟩
lemma cut_in (s : Set ℂ) (a : PD) {x} (hx : x ∈ win a) :
    x ∈ cut s a ↔ a x ∈ axis :=
  ⟨fun h => h.elim (fun e => (e.2 hx).elim) And.right,fun h => Or.inr ⟨winSub _ hx,h⟩⟩
lemma fixed_maps {f : PD} {u : Set ℂ} (h : EqOn f id uᶜ) : MapsTo f u u := by
  intro x hx
  by_contra o
  have e : f x = x := f.injective (h o)
  exact o (e.symm ▸ hx)

structure State (s t : Set ℂ) (p : ℂ) (P : PD → Prop) where
  a : PD
  f : PD
  ok : P a
  maps : f '' cut s a = t

variable {s t : Set ℂ} {p : ℂ} {P : PD → Prop}
lemma State.step (b : State s t p P) (a : PD) (ha : P a)
    (sub : tile a ⊆ win b.a) (ε : ℝ) (pos : 0 < ε)
    (g : PD) (hg : EqOn g id (win b.a)ᶜ) (h : g '' cut s a = cut s b.a) :
    ∃ c : State s t p P, c.a = a ∧ EqOn c.f b.f (win b.a)ᶜ ∧
      ∀ x ∈ tile a, ∀ y ∈ tile a, dist (c.f x) (c.f y) < ε := by
  let l := b.a.symm.trans b.f
  let K := b.a '' (g '' tile a)
  have cp : IsCompact K := ((tileCp _).image g.continuous).image b.a.continuous
  have sk : K ⊆ disk := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact fixed_maps hg (sub hx)
  obtain ⟨d,hd,ax,small⟩ := compress cp sk
    (l.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (l 0) (half_pos pos)))
  let j := b.a.trans (d.trans b.a.symm)
  have off : EqOn j id (win b.a)ᶜ := by
    intro x hx
    change b.a.symm (d (b.a x)) = x
    rw [hd (show b.a x ∈ diskᶜ from hx), id_eq, b.a.symm_apply_apply]
  have keep : j '' cut s b.a = cut s b.a := by
    have eq (x) : j x ∈ cut s b.a ↔ x ∈ cut s b.a := by
      by_cases m : x ∈ win b.a
      · rw [cut_in _ _ (fixed_maps off m), cut_in _ _ m]
        change b.a (b.a.symm (d (b.a x))) ∈ axis ↔ _
        rw [b.a.apply_symm_apply,ax]
      rw [off m,id_eq]
    exact Subset.antisymm (image_subset_iff.mpr fun x hx => (eq x).mpr hx)
      (by intro y hy; obtain ⟨x,rfl⟩ := j.surjective y; exact ⟨x,(eq x).mp hy,rfl⟩)
  let f := g.trans (j.trans b.f)
  have img : f '' cut s a = t := by
    change (b.f ∘ j ∘ g) '' cut s a = t
    rw [image_comp,image_comp,h,keep,b.maps]
  refine ⟨⟨a,f,ha,img⟩,rfl,?_,?_⟩
  · intro x hx
    change b.f (j (g x)) = b.f x
    rw [hg hx, id_eq, off hx,id_eq]
  · have close (x) (hx : x ∈ tile a) : dist (f x) (l 0) < ε / 2 :=
      small (mem_image_of_mem b.a (mem_image_of_mem g hx))
    intro x hx y hy
    exact lt_of_le_of_lt (dist_triangle_right (f x) (f y) (l 0))
      (by linarith [close x hx, close y hy])

theorem smooth_one (cl : IsClosed s) (hp : p ∈ s)
    (center : ∀ a, P a → p ∈ win a)
    (tiny : ∀ U ∈ 𝓝 p, ∃ a, P a ∧ tile a ⊆ U)
    (move : ∀ b, P b → ∀ a, P a → tile a ⊆ win b →
      ∃ g : PD, EqOn g id (win b)ᶜ ∧ g '' cut s a = cut s b)
    {a : PD} (ha : P a) :
    ∃ g : ℂ ≃ₜ ℂ, g '' s = cut s a ∧ (∀ x ≠ p, LD g x) ∧ EqOn g id (tile a)ᶜ := by
  let t := cut s a
  let B := State s t p P
  let b₀ : B := ⟨a,Diffeomorph.refl _ _ _,ha,image_id _⟩
  let r (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have pos (n) : 0 < r n := by unfold r; positivity
  have stage (n) (b : B) : ∃ c : B, tile c.a ⊆ win b.a ∧ tile c.a ⊆ ball p (r n) ∧
      EqOn c.f b.f (win b.a)ᶜ ∧ ∀ x ∈ tile c.a, ∀ y ∈ tile c.a, dist (c.f x) (c.f y) < r n := by
    obtain ⟨u,hu,w⟩ := tiny _ (inter_mem ((winOpen b.a).mem_nhds (center _ b.ok))
      (ball_mem_nhds p (pos n)))
    have sub := w.trans inter_subset_left
    obtain ⟨g,hg,h⟩ := move b.a b.ok u hu sub
    obtain ⟨c,e,d,l⟩ := b.step u hu sub _ (pos n) g hg h
    exact ⟨c,by rw [e]; exact sub,by rw [e]; exact w.trans inter_subset_right,d,by rw [e]; exact l⟩
  choose nextB stepB using stage
  let b (n : ℕ) : B := Nat.rec b₀ nextB n
  let A (n) := tile (b n).a
  let f (n) := (b n).f
  let W (n) := f n '' A n
  have sc (n) : A (n+1) ⊆ win (b n).a := (stepB n (b n)).1
  have ec (n) : EqOn (f (n+1)) (f n) (win (b n).a)ᶜ := (stepB n (b n)).2.2.1
  have short {ε : ℝ} (e : 0 < ε) : ∃ n, r n < ε := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt e
    exact ⟨n,hn⟩
  have aN : Nest A p := by
    refine ⟨fun n => (tileCp _).isClosed,antitone_nat_of_succ_le (fun n => (sc n).trans (winSub _)),
      fun n => mem_of_superset ((winOpen _).mem_nhds (center _ (b n).ok)) (winSub _),?_⟩
    intro U hU
    obtain ⟨ε,he,w⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n,hn⟩ := short he
    exact ⟨n+1,(stepB n (b n)).2.1.trans ((ball_subset_ball hn.le).trans w)⟩
  have hit (n) : (W n ∩ t).Nonempty := by
    let z := (b n).a.symm 0
    have hz : (b n).a z = 0 := (b n).a.apply_symm_apply _
    have i : z ∈ win (b n).a := show (b n).a z ∈ disk from hz.symm ▸ mem_ball_self zero_lt_one
    refine ⟨f n z,mem_image_of_mem _ (winSub _ i),?_⟩
    rw [← (b n).maps]
    exact ⟨z,(cut_in _ _ i).mpr (by rw [hz]; rfl),rfl⟩
  have wdec (n) : W (n+1) ⊆ interior (W n) := by
    let u := win (b n).a
    have o : IsOpen (f n '' u) := (f n).toHomeomorph.isOpenMap _ (winOpen _)
    apply Subset.trans _ (interior_maximal (image_mono (winSub (b n).a)) o)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z,e⟩ := (f n).surjective (f (n+1) x)
    refine ⟨z,?_,e⟩
    by_contra h
    have l : z = x := (f (n+1)).injective ((ec n h).trans e)
    exact h (l.symm ▸ sc n hx)
  obtain ⟨q,bN⟩ := nest_of_shrink (A := W) (fun n => (tileCp _).image (f n).continuous)
    (fun n => (hit n).mono inter_subset_left) wdec (by
      intro ε he
      obtain ⟨n,h⟩ := short he
      refine ⟨n+1,?_⟩
      rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩
      exact ((stepB n (b n)).2.2.2 x i y j).trans h)
  exact plane_limit aN bN f (fun _ => rfl) (fun n => (ec n).mono (compl_subset_compl.mpr (winSub _)))
    hp (cutCl cl a) (by
      intro n x hx
      change x ∈ s ↔ f n x ∈ t
      rw [← (b n).maps]
      exact (cut_out s (b n).a hx).symm.trans
        (show x ∈ cut s (b n).a ↔ f n x ∈ f n '' cut s (b n).a from
          ⟨fun i => mem_image_of_mem _ i,by rintro ⟨z,hz,e⟩; exact (f n).injective e ▸ hz⟩)) hit

end
end ShrinkArc


namespace ShrinkArc
open Set
variable {X : Type*} [TopologicalSpace X]

lemma patch_conn {s L D U : Set X} (hs : IsPreconnected s)
    (l : IsPreconnected L) (lt : L ⊆ D) (hit : (s ∩ D).Nonempty)
    (op : IsOpen U) (cl : IsClosed D) (sub : U ⊆ D) (edge : s ∩ (D \ U) ⊆ L) :
    IsPreconnected ((s \ U) ∪ L) := by
  apply isPreconnected_closed_iff.mpr
  have aux (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
      (cover : (s \ U) ∪ L ⊆ A ∪ B) (none : ¬(L ∩ B).Nonempty)
      (meet : (((s \ U) ∪ L) ∩ B).Nonempty) :
      (((s \ U) ∪ L) ∩ (A ∩ B)).Nonempty := by
    have cv : s ⊆ (A ∪ D) ∪ (B \ U) := by
      intro x hx
      by_cases hu : x ∈ U
      · exact Or.inl (Or.inr (sub hu))
      exact (cover (Or.inl ⟨hx,hu⟩)).imp Or.inl (fun e => ⟨e,hu⟩)
    obtain ⟨y,h,k⟩ := meet
    obtain ⟨z,m,n,o,j⟩ := isPreconnected_closed_iff.mp hs _ _ (hA.union cl) (hB.sdiff op)
      cv (hit.mono (inter_subset_inter_right _ subset_union_right))
      (show (s ∩ (B \ U)).Nonempty from
        (h.elim (fun i => ⟨y,i.1,k,i.2⟩) (fun i => (none ⟨y,i,k⟩).elim)))
    exact ⟨z,Or.inl ⟨m,j⟩,n.resolve_right (fun d => none ⟨z,edge ⟨m,d,j⟩,o⟩),o⟩
  intro A B hA hB cv ca cb
  by_cases na : (L ∩ A).Nonempty
  · by_cases nb : (L ∩ B).Nonempty
    · exact (isPreconnected_closed_iff.mp l _ _ hA hB (subset_union_right.trans cv) na nb).mono
        (inter_subset_inter_left _ subset_union_right)
    exact aux A B hA hB cv nb cb
  rw [inter_comm A B]
  exact aux B A hB hA (by rwa [union_comm B]) na ca

end ShrinkArc

namespace ShrinkArc
open Set Metric Filter Topology
open scoped ContDiff Manifold

def lineSeg (a : PD) := tile a ∩ a ⁻¹' axis
def ready (s : Set ℂ) (p : ℂ) (a : PD) :=
  p ∈ win a ∧ IsPreconnected (s ∩ tile a) ∧
    ∀ x ∈ tile a \ win a, s =ᶠ[𝓝 x] (a ⁻¹' axis)


lemma line_nonempty (a : PD) : (lineSeg a \ win a).Nonempty := by
  refine ⟨a.symm 1,?_⟩
  change (a (a.symm 1) ∈ closedBall (0 : ℂ) 1 ∧ a (a.symm 1) ∈ axis) ∧
    a (a.symm 1) ∉ ball 0 1
  simp [axis]

lemma line_conn (a : PD) : IsPreconnected (lineSeg a) := by
  have cv : Convex ℝ axis := by
    intro x i y j v w _ _ _
    change (v • x + w • y).im = 0
    change x.im = 0 at i
    change y.im = 0 at j
    simp [i,j]
  have h := ((convex_closedBall (0 : ℂ) (1 : ℝ)).inter cv).isPreconnected
  have e : lineSeg a = a.symm '' (closedBall 0 1 ∩ axis) :=
    (a.symm.toHomeomorph.image_eq_preimage_symm (closedBall 0 1 ∩ axis)).symm
  rw [e]
  exact h.image _ a.symm.continuous.continuousOn

variable {s : Set ℂ} {p : ℂ} {a b : PD}

lemma ready.front (r : ready s p a) {x} (h : x ∈ tile a \ win a) :
    x ∈ s ↔ a x ∈ axis := Iff.of_eq (r.2.2 x h).eq_of_nhds

lemma ready.eqLine (r : ready s p a) : cut s a ∩ tile a = lineSeg a := by
  ext x
  exact ⟨fun h => h.1.elim (fun v => ⟨h.2,(r.front ⟨h.2,v.2⟩).mp v.1⟩) id,
    fun h => ⟨Or.inr h,h.1⟩⟩


lemma ready.conn_inside (r : ready s p a) (w : ready s p b) (hs : p ∈ s)
    (inb : tile b ⊆ win a) : IsPreconnected (cut s b ∩ tile a) := by
  have le := inb.trans (winSub a)
  have e : cut s b ∩ tile a = ((s ∩ tile a) \ win b) ∪ lineSeg b := by
    ext x
    have t : x ∈ lineSeg b → x ∈ tile a := fun k => le k.1
    change ((x ∈ s ∧ x ∉ win b) ∨ x ∈ lineSeg b) ∧ x ∈ tile a ↔
      ((x ∈ s ∧ x ∈ tile a) ∧ x ∉ win b) ∨ x ∈ lineSeg b
    tauto
  rw [e]
  exact patch_conn r.2.1 (line_conn b) inter_subset_left
    ⟨p,⟨hs,winSub _ r.1⟩,winSub _ w.1⟩ (winOpen b) (tileCp b).isClosed (winSub b)
    fun _ h => ⟨h.2.1,(w.front h.2).mp h.1.1⟩

lemma ready.same (r : ready s p a) (inb : tile b ⊆ win a) :
    (cut s b ∩ tile a : Set ℂ) =ᶠ[𝓝ˢ (win a)ᶜ] lineSeg a := by
  apply mem_nhdsSet_iff_forall.mpr
  intro x hx
  by_cases m : x ∈ tile a
  · have n : x ∉ tile b := fun h => hx (inb h)
    filter_upwards [(tileCp b).isClosed.isOpen_compl.mem_nhds n, r.2.2 x ⟨m,hx⟩] with y hy j
    exact propext (show y ∈ cut s b ∩ tile a ↔ y ∈ lineSeg a from by
      rw [mem_inter_iff,cut_out s b hy,show y ∈ s ↔ y ∈ a ⁻¹' axis from iff_of_eq j]
      exact and_comm)
  filter_upwards [(tileCp a).isClosed.isOpen_compl.mem_nhds m] with y hy
  exact propext ⟨fun h => (hy h.2).elim,fun h => (hy h.1).elim⟩
end ShrinkArc

-- 用依赖于半径的旋转和分式线性变换把两条横截弧拉直到实轴。
namespace ShrinkArc
noncomputable section
open Function Set Metric Filter Topology
open scoped ContDiff Manifold
abbrev RP := ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ

def mob (a z : ℂ) : ℂ := (‖z‖ : ℂ) * ((z + a*(z-‖z‖))/(‖z‖ + a*(z-‖z‖)))

lemma radSq (z : ℂ) : z.re*z.re + z.im*z.im = ‖z‖*‖z‖ := by
  simpa only [Complex.normSq_apply,pow_two] using Complex.normSq_eq_norm_sq z

lemma mob_eq {a : ℂ} (ha : a.re = 0) (z : ℂ) :
    ‖z + a*(z-‖z‖)‖ = ‖(‖z‖:ℂ) + a*(z-‖z‖)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,ha]
  linear_combination radSq z

lemma mob_den {a z : ℂ} (ha : a.re = 0) (hz : z ≠ 0) :
    (‖z‖:ℂ) + a*(z-‖z‖) ≠ 0 := by
  intro e
  have u := mob_eq ha z
  rw [e,norm_zero,norm_eq_zero] at u
  have t : z = (‖z‖ : ℂ) := add_right_cancel (u.trans e.symm)
  rw [t,show (‖(‖z‖:ℂ)‖ : ℂ) = (‖z‖:ℂ) by simp, sub_self,mul_zero,add_zero] at e
  exact hz (t.trans e)

lemma mob_norm {a : ℂ} (ha : a.re = 0) (z : ℂ) : ‖mob a z‖ = ‖z‖ := by
  by_cases h : z = 0
  · simp [mob,h]
  rw [mob,norm_mul,norm_div,mob_eq ha,div_self (norm_ne_zero_iff.mpr (mob_den ha h)),mul_one]
  simp

lemma mob_inv {a : ℂ} (ha : a.re = 0) (z : ℂ) : mob (-a) (mob a z) = z := by
  by_cases h : z = 0
  · simp [mob,h]
  have n : (‖z‖:ℂ) ≠ 0 := by simpa using h
  have u := mob_den (a := -a) (by simp [ha]) (z := mob a z)
    (norm_ne_zero_iff.mp (by rw [mob_norm ha];exact norm_ne_zero_iff.mpr h))
  rw [mob_norm ha] at u
  have t := mob_den ha h
  unfold mob at u ⊢
  rw [show ‖(‖z‖:ℂ)*((z+a*(z-‖z‖))/(‖z‖+a*(z-‖z‖)))‖ = ‖z‖ from mob_norm ha z]
  rw [← mul_div_assoc,div_eq_iff u]
  field_simp
  <;> ring

lemma mob_zero (z : ℂ) : mob 0 z = z := by
  by_cases h : z = 0
  · simp [mob,h]
  have n : (‖z‖:ℂ) ≠ 0 := by simpa using h
  simp only [mob,zero_mul,add_zero,mul_div_cancel₀ _ n]

def parCoeff (z : ℂ) : ℂ := -(z + ‖z‖) / (2*(z-‖z‖))

lemma par_re (z : ℂ) : (parCoeff z).re = 0 := by
  simp only [parCoeff,Complex.div_re,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  rw [← add_div]
  apply div_eq_zero_iff.mpr
  left
  linear_combination -2 * radSq z

lemma par_spec {z : ℂ} (h : z ≠ (‖z‖:ℂ)) : mob (parCoeff z) z = -(‖z‖:ℂ) := by
  have e : z ≠ 0 := by intro e; apply h; simp [e]
  have t := mob_den (par_re z) e
  rw [mob,← mul_div_assoc,div_eq_iff t]
  unfold parCoeff
  have n := sub_ne_zero.mpr h
  field_simp
  <;> ring

lemma mob_smooth (a : ℝ → ℂ) (s : ContDiff ℝ ∞ a) (re : ∀ t, (a t).re = 0)
    (o : a =ᶠ[𝓝 0] fun _ => 0) :
    ContDiff ℝ ∞ (fun z : ℂ => mob (a ‖z‖) z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(show Tendsto (norm : ℂ → ℝ) (𝓝 0) (𝓝 0) by simpa using (continuous_norm.continuousAt (x := (0:ℂ))).tendsto).eventually o] with y hy
    rw [hy,mob_zero];rfl
  have d := contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z) |>.norm ℝ h
  have e := Complex.ofRealCLM.contDiff.contDiffAt.comp z d
  have b := (s.contDiffAt.comp z d).mul (contDiffAt_id.sub e)
  simp only [mob,div_eq_mul_inv]
  exact e.mul ((contDiffAt_id.add b).mul ((e.add b).inv (mob_den (re _) h)))

lemma mob_diffeo (a : ℝ → ℂ) (s : ContDiff ℝ ∞ a) (re : ∀ t, (a t).re = 0)
    (o : a =ᶠ[𝓝 0] fun _ => 0) :
    ∃ g : RP, ∀ z, g z = mob (a ‖z‖) z := by
  refine ⟨{toFun := fun z => mob (a ‖z‖) z
           invFun := fun z => mob (-a ‖z‖) z
           left_inv := ?_
           right_inv := ?_
           contMDiff_toFun := (mob_smooth a s re o).contMDiff
           contMDiff_invFun := (mob_smooth (fun t => -a t) s.neg (by simp [re])
             (by filter_upwards [o] with y hy; simp [hy])).contMDiff},fun _ => rfl⟩
  · intro z
    dsimp only
    rw [mob_norm (re _),mob_inv (re _)]
  intro z
  dsimp only
  have h : (-a ‖z‖).re = 0 := by simp [re]
  rw [mob_norm h]
  simpa only [neg_neg] using mob_inv h z

end
end ShrinkArc

namespace ShrinkArc
noncomputable section
open Function Set Metric Filter Topology
open scoped ContDiff Manifold

lemma rot_diffeo (a : ℝ → ℂ) (s : ContDiff ℝ ∞ a) (u : ∀ t, ‖a t‖ = 1)
    (o : a =ᶠ[𝓝 0] fun _ => a 0) :
    ∃ g : RP, ∀ z, g z = a ‖z‖ * z := by
  have d : ContDiff ℝ ∞ (fun z : ℂ => a ‖z‖) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases e : x = 0
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq
        ((show Tendsto (norm : ℂ → ℝ) (𝓝 0) (𝓝 0) by
          simpa using (continuous_norm.continuousAt (x := (0:ℂ))).tendsto).eventually o)
    exact s.contDiffAt.comp _ (contDiffAt_norm ℝ e)
  have ne (t) : a t ≠ 0 := norm_ne_zero_iff.mp (by rw [u];norm_num)
  refine ⟨{toFun := fun z => a ‖z‖ * z
           invFun := fun z => (a ‖z‖)⁻¹ * z
           left_inv := ?_
           right_inv := ?_
           contMDiff_toFun := (d.mul contDiff_id).contMDiff
           contMDiff_invFun := ((d.inv fun _ => ne _).mul contDiff_id).contMDiff},fun _ => rfl⟩
  · intro z
    simp [norm_mul,u,inv_mul_cancel_left₀ (ne _)]
  intro z
  simp [norm_mul,u,mul_inv_cancel_left₀ (ne _)]

lemma on_diameter {f g : ℝ → ℂ}
    (h : ∀ᶠ t in 𝓝 (1:ℝ), ContDiffAt ℝ ∞ f t ∧ ContDiffAt ℝ ∞ g t ∧
        ‖f t‖ = t ∧ ‖g t‖ = t ∧ g t ≠ f t) :
    ∃ d : RP, (∀ z, ‖d z‖ = ‖z‖) ∧
      ∀ᶠ t in 𝓝 (1:ℝ), d (f t) = (t:ℂ) ∧ d (g t) = -(t:ℂ) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (show {t | ContDiffAt ℝ ∞ f t ∧ ContDiffAt ℝ ∞ g t ∧
        ‖f t‖ = t ∧ ‖g t‖ = t ∧ g t ≠ f t} ∩ Ioi (1/2) ∈ 𝓝 (1:ℝ) from
        inter_mem h (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  let b : ContDiffBump (1:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let T (x : ℝ) := 1 + b x * (x-1)
  have sT : ContDiff ℝ ∞ T := contDiff_const.add
    (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have near (t) : T t ∈ ball (1:ℝ) r := by
    unfold T
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg b.nonneg]
    by_cases e : dist t 1 < r
    · exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt (by rwa [← Real.dist_eq])
    rw [b.zero_of_le_dist (le_of_not_gt e),zero_mul]
    exact hr
  have bv : b =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with y hy
    apply b.zero_of_le_dist
    exact le_of_not_gt fun q => (not_lt_of_ge (le_of_lt (show y < (1:ℝ)/2 from hy))) (sub (mem_ball.mpr q)).2
  have eT : T =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [bv] with x hx
    simp [T,hx]
  let F := f ∘ T
  let G := g ∘ T
  have sf : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun t =>
    (sub (near t)).1.1.comp t sT.contDiffAt
  have sg : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun t =>
    (sub (near t)).1.2.1.comp t sT.contDiffAt
  have fn (t) : ‖F t‖ = T t := (sub (near t)).1.2.2.1
  have gn (t) : ‖G t‖ = T t := (sub (near t)).1.2.2.2.1
  have tp (t) : 0 < T t := lt_trans (by norm_num : (0:ℝ) < 1/2) (sub (near t)).2
  have nz (t) : F t ≠ 0 := norm_pos_iff.mp (by rw [fn];exact tp t)
  let A (t) := (T t:ℂ) * (F t)⁻¹
  have sa : ContDiff ℝ ∞ A := (Complex.ofRealCLM.contDiff.comp sT).mul (sf.inv nz)
  have ua (t) : ‖A t‖ = 1 := by
    simp only [A,norm_mul,norm_inv,fn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (tp _)]
    exact mul_inv_cancel₀ (tp t).ne'
  have af (t) : A t * F t = (T t:ℂ) := by
    unfold A
    rw [mul_assoc,inv_mul_cancel₀ (nz t),mul_one]
  let B (t) := A t * G t
  have sb : ContDiff ℝ ∞ B := sa.mul sg
  have nb (t) : ‖B t‖ = T t := by unfold B; rw [norm_mul,ua,one_mul,gn]
  have ne (t) : B t ≠ (‖B t‖:ℂ) := by
    rw [nb,← af]
    exact fun j => (sub (near t)).1.2.2.2.2
      (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [ua t];norm_num)) j)
  let c (t) := b t • parCoeff (B t)
  have sc : ContDiff ℝ ∞ c := by
    have st := (Complex.ofRealCLM.contDiff (n := ∞)).comp sT
    simp only [c,parCoeff,nb,div_eq_mul_inv]
    exact b.contDiff.smul ((sb.add st).neg.mul ((contDiff_const.mul
      (sb.sub st)).inv (fun t => mul_ne_zero (by norm_num)
        (sub_ne_zero.mpr (by change B t ≠ (T t : ℂ); simpa only [nb] using ne t)))))
  have cr (t) : (c t).re = 0 := by simp [c,par_re]
  obtain ⟨k,hk⟩ := rot_diffeo A sa ua (by
    filter_upwards [eT] with t ht
    simp [A,F,ht,eT.eq_of_nhds])
  obtain ⟨m,hm⟩ := mob_diffeo c sc cr (by filter_upwards [bv] with t ht; simp [c,ht])
  refine ⟨k.trans m,fun z => ?_,?_⟩
  · change ‖m (k z)‖ = _
    rw [hm,mob_norm (cr _),hk,norm_mul,ua,one_mul]
  filter_upwards [b.eventuallyEq_one] with t ht
  have bt : b t = 1 := ht
  have et : T t = t := by simp [T,bt]
  have ex : f t = F t := by simp [F,et]
  have ey : g t = G t := by simp [G,et]
  change m (k (f t)) = _ ∧ m (k (g t)) = _
  rw [ex,ey,hk,hk,fn,gn,et,af,hm,hm]
  have np : ‖(T t:ℂ)‖ = T t := by simp [(tp t).le]
  constructor
  · rw [mob,np,sub_self,mul_zero,add_zero,div_self (by exact_mod_cast (tp t).ne'),
      mul_one,et]
  change mob (c ‖B t‖) (B t) = _
  rw [nb,et,show c t = parCoeff (B t) by simp [c,bt],par_spec (ne t),nb,et]

end
end ShrinkArc

-- 在奇点两侧的正则弧上选局部坐标，再用单位分解构造光滑分离函数。
namespace ShrinkArc
open Function Set Metric Filter Topology
open scoped ContDiff Manifold

lemma no_cut {s : Set ℂ} (j : Circle ≃ₜ s) (x : ℂ) : IsPreconnected (s \ {x}) := by
  by_cases m : x ∈ s
  · let g (z : Circle) : ℂ := j z
    have c : Continuous g := continuous_subtype_val.comp j.continuous
    let u := j.symm ⟨x,m⟩
    have e : g '' {u}ᶜ = s \ {x} := by
      ext y
      constructor
      · rintro ⟨z,h,rfl⟩
        exact ⟨(j z).property,fun k => h (j.injective
          ((show j z = ⟨x,m⟩ from Subtype.ext k).trans (j.apply_symm_apply _).symm))⟩
      rintro ⟨h,k⟩
      refine ⟨j.symm ⟨y,h⟩,fun e => k (congrArg Subtype.val (j.symm.injective e)),?_⟩
      simp [g]
    rw [← e]
    exact (Circle.isPathConnected_compl_singleton u).isConnected.isPreconnected.image _ c.continuousOn
  rw [sdiff_singleton_eq_self m]
  letI : ConnectedSpace s := j.connectedSpace_iff.mp inferInstance
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

lemma two_exit {s D U : Set ℂ} {p q x y : ℂ} (j : Circle ≃ₜ s)
    (op : IsOpen U) (cl : IsClosed D) (sub : U ⊆ D)
    (hp : p ∈ s ∩ U) (hq : q ∈ s \ D) (sp : x ≠ p) (sq : x ≠ q)
    (tp : y ≠ p) (tq : y ≠ q) (bd : s ∩ (D \ U) ⊆ ({x,y} : Set ℂ)) :
    x ∈ s ∩ (D \ U) ∧ y ∈ s ∩ (D \ U) ∧ IsPreconnected (s ∩ D) := by
  have aux {u v : ℂ} (up : u ≠ p) (uq : u ≠ q)
      (e : s ∩ (D \ U) ⊆ ({u,v} : Set ℂ))
      {A B : Set ℂ} (oa : IsClosed A) (ob : IsClosed B)
      (cv : s ∩ D ⊆ A ∪ B) (pa : p ∈ A)
      (dis : ¬ (s ∩ D ∩ (A ∩ B)).Nonempty) : v ∈ s ∩ (D \ U) ∩ A := by
    obtain ⟨z,⟨zs,zu⟩,⟨zd,za⟩,h⟩ := isPreconnected_closed_iff.mp (no_cut j u)
      (D ∩ A) (Uᶜ ∪ B) (cl.inter oa) (op.isClosed_compl.union ob)
      (by
        intro z hz
        by_cases m : z ∈ U
        · exact (cv ⟨hz.1,sub m⟩).imp (fun a => ⟨sub m,a⟩) Or.inr
        exact Or.inr (Or.inl m))
      ⟨p,⟨hp.1,Ne.symm up⟩,sub hp.2,pa⟩
      ⟨q,⟨hq.1,Ne.symm uq⟩,Or.inl (fun k => hq.2 (sub k))⟩
    have zz : z ∈ s ∩ (D \ U) :=
      ⟨zs,zd,h.resolve_right (fun b => dis ⟨z,⟨zs,zd⟩,za,b⟩)⟩
    have eq : z = v := (e zz).resolve_left zu
    exact eq ▸ (show z ∈ s ∩ (D \ U) ∩ A from ⟨zz,za⟩)
  have bd' : s ∩ (D \ U) ⊆ ({y,x} : Set ℂ) := by rwa [pair_comm]
  have whole {A B : Set ℂ} (oa : IsClosed A) (ob : IsClosed B)
      (cv : s ∩ D ⊆ A ∪ B) (pa : p ∈ A)
      (dis : ¬ (s ∩ D ∩ (A ∩ B)).Nonempty) :=
    And.intro (aux tp tq bd' oa ob cv pa dis) (aux sp sq bd oa ob cv pa dis)
  have e := whole isClosed_univ isClosed_empty (fun _ _ => Or.inl trivial) trivial
    (by simp)
  refine ⟨e.1.1,e.2.1,isPreconnected_closed_iff.mpr ?_⟩
  have h {A B : Set ℂ} (oa : IsClosed A) (ob : IsClosed B)
      (cv : s ∩ D ⊆ A ∪ B) (pa : p ∈ A)
      (hit : (s ∩ D ∩ B).Nonempty) : (s ∩ D ∩ (A ∩ B)).Nonempty := by
    by_contra dis
    obtain ⟨⟨_,i⟩,⟨_,k⟩⟩ := whole oa ob cv pa dis
    have hc : IsPreconnected s := by
      letI : ConnectedSpace s := j.connectedSpace_iff.mp inferInstance
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    obtain ⟨z,zs,m,zd,zb⟩ := isPreconnected_closed_iff.mp hc (Uᶜ ∪ A) (D ∩ B)
      (op.isClosed_compl.union oa) (cl.inter ob)
      (by
        intro z hz
        by_cases o : z ∈ U
        · exact (cv ⟨hz,sub o⟩).imp Or.inr (fun b => ⟨sub o,b⟩)
        exact Or.inl (Or.inl o))
      ⟨p,hp.1,Or.inr pa⟩ (by obtain ⟨z,⟨u,v⟩,w⟩ := hit;exact ⟨z,u,v,w⟩)
    refine dis ⟨z,⟨zs,zd⟩,m.elim (fun out => ?_) id,zb⟩
    rcases bd ⟨zs,zd,out⟩ with e | e
    · exact (show z = x from e).symm ▸ i
    exact (show z = y from e).symm ▸ k
  intro A B oa ob cv ca cb
  rcases cv ⟨hp.1,sub hp.2⟩ with a|b
  · exact h oa ob cv a cb
  rw [inter_comm A B]
  exact h ob oa (by rwa [union_comm B]) b ca

lemma level_pair {s : Set ℂ} {F : ℂ → ℝ} {G H : ℝ → ℂ}
    (cp : IsCompact s) (c : Continuous F)
    (zero : ∀ x ∈ s, F x = 0 → ∀ᶠ y in 𝓝 x, y ∈ s → y = G (F y) ∨ y = H (F y)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ s, F x = t → x = G t ∨ x = H t := by
  let D := {y ∈ s | y ≠ G (F y) ∧ y ≠ H (F y)}
  have cl := cp.closure_of_subset (show D ⊆ s from fun _ h => h.1)
  have n : (0:ℝ) ∉ F '' closure D := by
    rintro ⟨x,h,e⟩
    have xs := closure_minimal (show D ⊆ s from fun _ h => h.1) cp.isClosed h
    obtain ⟨y,j,k⟩ := ((mem_closure_iff_frequently.mp h).and_eventually (zero x xs e)).exists
    exact (k j.1).elim j.2.1 j.2.2
  filter_upwards [(cl.image c).isClosed.isOpen_compl.mem_nhds n] with t ht
  intro x hx e
  by_contra! h
  exact ht ⟨x,subset_closure (show x ∈ D from ⟨hx,by rwa [e]⟩),e⟩

end ShrinkArc

namespace ShrinkArc
open Set Metric Filter Topology
open scoped ContDiff Manifold

def demand (A B K : Set ℂ) (z : ℂ) : Set ℝ :=
  {v | (z ∈ A \ B → v < 0) ∧ (z ∈ B \ A → 0 < v) ∧ (z ∈ K → v = 1)}

lemma barrier {A B K : Set ℂ} {x y : ℂ} {f g : ℂ → ℝ}
    (ca : IsClosed A) (cb : IsClosed B) (ck : IsClosed K) (ak : Disjoint A K)
    (ends : A ∩ B ⊆ {x,y}) (ne : x ≠ y)
    (u : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z ∧ f z ∈ demand A B K z)
    (v : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ g z ∧ g z ∈ demand A B K z) :
    ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧ (∀ z, F z ∈ demand A B K z) ∧
      F =ᶠ[𝓝 x] f ∧ F =ᶠ[𝓝 y] g := by
  obtain ⟨U,nu,cu,lu⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (eventually_eventually_nhds.mpr u)
      (isClosed_singleton.isOpen_compl.mem_nhds (show x ∉ ({y} : Set ℂ) from ne)))
  have ny : y ∈ Uᶜ := fun h => (lu h).2 rfl
  obtain ⟨V,nv,cv,lv⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (eventually_eventually_nhds.mpr v) (cu.isOpen_compl.mem_nhds ny))
  let t (z : ℂ) := {r | r ∈ demand A B K z ∧ (z ∈ U → r = f z) ∧ (z ∈ V → r = g z)}
  have convex (z) : Convex ℝ (t z) := by
    rintro a ⟨⟨a1,a2,a3⟩,a4,a5⟩ b ⟨⟨b1,b2,b3⟩,b4,b5⟩ i j hi hj e
    have eq {w : ℝ} (p : a = w) (q : b = w) : i • a + j • b = w := by
      rw [p,q,← add_smul,e,one_smul]
    exact ⟨⟨fun h => convex_Iio (0:ℝ) (a1 h) (b1 h) hi hj e,
      fun h => convex_Ioi (0:ℝ) (a2 h) (b2 h) hi hj e,fun h => eq (a3 h) (b3 h)⟩,
      fun h => eq (a4 h) (b4 h),fun h => eq (a5 h) (b5 h)⟩
  have loc (z : ℂ) : ∃ k : ℂ → ℝ, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ k w ∧ k w ∈ t w := by
    by_cases hz : z ∈ U
    · refine ⟨f,?_⟩
      have h : z ∈ Vᶜ := fun k => (lv k).2 hz
      filter_upwards [(show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ f w ∈ demand A B K w from
        (lu hz).1),cv.isOpen_compl.mem_nhds h] with w hw nw
      exact ⟨hw.1,hw.2,fun _ => rfl,fun i => (nw i).elim⟩
    have a := cu.isOpen_compl.mem_nhds hz
    by_cases hv : z ∈ V
    · refine ⟨g,?_⟩
      filter_upwards [(show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ g w ∧ g w ∈ demand A B K w from
        (lv hv).1),a] with w hw nw
      exact ⟨hw.1,hw.2,fun i => (nw i).elim,fun _ => rfl⟩
    have b := cv.isOpen_compl.mem_nhds hv
    by_cases ha : z ∈ A
    · have hb : z ∉ B := by
        intro i
        rcases ends ⟨ha,i⟩ with e|e
        · exact hz ((show z = x from e).symm ▸ mem_of_mem_nhds nu)
        exact hv ((show z = y from e).symm ▸ mem_of_mem_nhds nv)
      refine ⟨fun _ => -1,?_⟩
      filter_upwards [a,b,cb.isOpen_compl.mem_nhds hb,
        ck.isOpen_compl.mem_nhds (disjoint_left.mp ak ha)] with w m n o k
      exact ⟨contDiffAt_const,⟨fun _ => by norm_num,fun l => (o l.1).elim,fun l => (k l).elim⟩,
        fun i => (m i).elim,fun i => (n i).elim⟩
    refine ⟨fun _ => 1,?_⟩
    filter_upwards [a,b,ca.isOpen_compl.mem_nhds ha] with w m n o
    exact ⟨contDiffAt_const,⟨fun l => (o l.1).elim,fun _ => zero_lt_one,fun _ => rfl⟩,
      fun i => (m i).elim,fun i => (n i).elim⟩
  obtain ⟨F,hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ)
    (n := ⊤) convex (by
      intro z
      obtain ⟨k,d⟩ := loc z
      exact ⟨_,d,k,fun _ h => (contMDiffAt_iff_contDiffAt.mpr h.1).contMDiffWithinAt,
        fun _ h => h.2⟩)
  exact ⟨F,F.contMDiff.contDiff,fun z => (hF z).1,
    eventually_of_mem nu (fun z h => (hF z).2.1 h),
    eventually_of_mem nv (fun z h => (hF z).2.2 h)⟩

end ShrinkArc
namespace ShrinkArc

open Set Function Metric Filter Topology
open scoped ContDiff Manifold
open OAI.Geometry.Manifold.PlanarIsotopy OAI.Geometry.Skein.FramedCurve
open OAI.Geometry.Skein.FramedFamily

structure Portal (s : Set ℂ) (k : ℂ → ℝ) (G : ℝ → ℂ) (x : ℂ) : Prop where
  init : G 0 = x
  sec : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ G t ∧ G t ∈ s ∧ k (G t) = t
  ret : ∀ᶠ z in 𝓝 x, z ∈ s → G (k z) = z

lemma Portal.congr {s k G x} (h : Portal s k G x) {f} (e : f =ᶠ[𝓝 x] k) :
    Portal s f G x := by
  have c := h.sec.self_of_nhds.1.continuousAt
  rw [← h.init] at e
  refine ⟨h.init,?_,?_⟩
  · filter_upwards [h.sec,c.eventually e] with t ht et
    exact ⟨ht.1,ht.2.1,et.trans ht.2.2⟩
  rw [h.init] at e
  filter_upwards [h.ret,e] with z hz ez
  rw [ez];exact hz

lemma Portal.flip {s k G x} (h : Portal s k G x) :
    Portal s (fun y => -k y) (fun t => G (-t)) x := by
  refine ⟨by simpa using h.init,?_,?_⟩
  · have e : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using! (continuousAt_id (x := (0:ℝ))).neg.tendsto
    filter_upwards [e.eventually h.sec] with t ht
    exact ⟨ht.1.comp t contDiffAt_id.neg,ht.2.1,by simp [ht.2.2]⟩
  simpa using h.ret

lemma portal_of_reg {s : Set ℂ} {x : ℂ} (h : InteriorPoint ComplexPlane s x) :
    ∃ k G, Portal s k G x ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ k z) := by
  obtain ⟨f,t,rfl,i,e⟩ := h
  obtain ⟨r,d,w⟩ := i.ret
  refine ⟨fun z => r z - t,fun b => f (b+t),⟨by simp,?_,?_⟩,?_⟩
  · have near : Tendsto (fun b : ℝ => b + t) (𝓝 0) (𝓝 t) := by
      simpa using ((continuousAt_id (x := (0:ℝ))).add_const t).tendsto
    have m : ∀ᶠ t in 𝓝 t, f t ∈ s := by
      change s ∈ map f (𝓝 t)
      rw [e];exact self_mem_nhdsWithin
    have u : ∀ᶠ b in 𝓝 t, ContDiffAt ℝ ∞ f b := (smoothAt_self_iff _ _ _ _).mp i.smoothAt
    filter_upwards [near.eventually u,near.eventually m,near.eventually w] with b hb mb wb
    exact ⟨hb.comp b (contDiffAt_id.add contDiffAt_const),mb,
      sub_eq_iff_eq_add.mpr wb⟩
  · rw [← eventually_nhdsWithin_iff,e.symm,eventually_map]
    filter_upwards [w] with b hb
    rw [sub_add_cancel,show r (f b) = b from hb]
  exact ((smoothAt_self_iff _ _ _ _).mp d).mono fun _ j => j.sub contDiffAt_const

lemma orient {s : Set ℂ} {γ : ℝ → ℂ} {a : ℝ} (c : Continuous γ)
    (m : map γ (𝓝 a) = 𝓝[s] (γ a)) (inj : ∃ I ∈ 𝓝 a, InjOn γ I)
    (h : InteriorPoint ComplexPlane s (γ a)) :
    ∃ k G, Portal s k G (γ a) ∧ (∀ᶠ z in 𝓝 (γ a), ContDiffAt ℝ ∞ k z) ∧
      ∀ᶠ t in 𝓝 a, (t < a → k (γ t) < 0) ∧ (a < t → 0 < k (γ t)) := by
  obtain ⟨k,G,P,d⟩ := portal_of_reg h
  obtain ⟨I,hI,j⟩ := inj
  have r : ∀ᶠ t in 𝓝 a, G (k (γ t)) = γ t := by
    change ∀ᶠ y in map γ (𝓝 a), G (k y) = y
    rw [m,eventually_nhdsWithin_iff]
    exact P.ret
  have ct : ∀ᶠ t in 𝓝 a, ContinuousAt (k ∘ γ) t :=
    (c.continuousAt.eventually d).mono fun t ht => ht.continuousAt.comp c.continuousAt
  obtain ⟨l,u,⟨al,au⟩,z⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hI (r.and ct))
  obtain ⟨b,lb,ba⟩ := exists_between al
  obtain ⟨e,ae,eu⟩ := exists_between au
  have q := (Icc_subset_Ioo lb eu).trans z
  have iq : InjOn (k ∘ γ) (Icc b e) := by
    intro y hy w hw t
    apply j (q hy).1 (q hw).1
    exact (q hy).2.1.symm.trans ((congrArg G t).trans (q hw).2.1)
  have ca : ContinuousOn (k ∘ γ) (Icc b e) := fun _ l => (q l).2.2.continuousWithinAt
  have ka : (k ∘ γ) a = 0 := by
    rw [comp_apply,← P.init];exact P.sec.self_of_nhds.2.2
  have aa : a ∈ Icc b e := ⟨ba.le,ae.le⟩
  rcases ca.strictMonoOn_of_injOn_Icc' (ba.trans ae).le iq with i|i
  · refine ⟨k,G,P,d,?_⟩
    filter_upwards [Icc_mem_nhds ba ae] with t ht
    exact ⟨fun l => (i ht aa l).trans_eq ka,fun l => ka.symm.trans_lt (i aa ht l)⟩
  refine ⟨_,_,P.flip,d.mono (fun _ t => t.neg),?_⟩
  filter_upwards [Icc_mem_nhds ba ae] with t ht
  exact ⟨fun l => neg_neg_of_pos (ka.symm.trans_lt (i ht aa l)),
    fun l => neg_pos.mpr ((i aa ht l).trans_eq ka)⟩

end ShrinkArc

namespace ShrinkArc
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
open OAI.Geometry.Manifold.PlanarIsotopy OAI.Geometry.Skein.FramedCurve

lemma portal_demand {s A B K : Set ℂ} {γ : ℝ → ℂ} {u : ℝ}
    (cl : IsClosed K) (m : γ u ∉ K) (sub : A ⊆ s) (sub' : B ⊆ s)
    (p : map γ (𝓝 u) = 𝓝[s] (γ u)) {k : ℂ → ℝ}
    (h : ∀ᶠ z in 𝓝 (γ u), ContDiffAt ℝ ∞ k z)
    (e : ∀ᶠ t in 𝓝 u, (γ t ∈ A \ B → k (γ t) < 0) ∧ (γ t ∈ B \ A → 0 < k (γ t))) :
    ∀ᶠ z in 𝓝 (γ u), ContDiffAt ℝ ∞ k z ∧ k z ∈ demand A B K z := by
  have n : ∀ᶠ z in 𝓝[s] (γ u), (z ∈ A \ B → k z < 0) ∧ (z ∈ B \ A → 0 < k z) := by
    rw [← p,eventually_map];exact e
  filter_upwards [h,eventually_nhdsWithin_iff.mp n,cl.isOpen_compl.mem_nhds m] with z hz j o
  exact ⟨hz,fun a => (j (sub a.1)).1 a,fun a => (j (sub' a.1)).2 a,fun t => (o t).elim⟩

lemma make_portals {s : Set ℂ} (j : Circle ≃ₜ s) {p : ℂ} (hp : p ∈ s)
    {r : ℝ} (hr : 0 < r)
    (reg : ∀ z ∈ s, z ∈ ball p r → z ≠ p → InteriorPoint ComplexPlane s z) :
    ∃ (F : ℂ → ℝ) (G H : ℝ → ℂ), ContDiff ℝ ∞ F ∧ F p < 0 ∧
      EqOn F (fun _ => 1) (ball p r)ᶜ ∧
      (∀ᶠ t in 𝓝 (0:ℝ), G t ≠ H t ∧ (∀ z ∈ s, F z = t → z = G t ∨ z = H t) ∧
        ContDiffAt ℝ ∞ G t ∧ G t ∈ s ∧ F (G t) = t ∧
        ContDiffAt ℝ ∞ H t ∧ H t ∈ s ∧ F (H t) = t) := by
  letI : CompactSpace s := j.surjective.compactSpace j.continuous
  have cp : IsCompact s := isCompact_iff_compactSpace.mpr inferInstance
  let m := (Homeomorph.mulRight (j.symm ⟨p,hp⟩)).trans j
  let g := m ∘ Circle.exp
  let γ (t : ℝ) : ℂ := g t
  have og : IsOpenMap g := m.isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap
  have cg : Continuous g := m.continuous.comp Circle.exp.continuous
  have c : Continuous γ := continuous_subtype_val.comp cg
  have gp : γ 0 = p := by simp [γ,g,m]
  have gs (t) : γ t ∈ s := (g t).property
  have mapg (t) : map γ (𝓝 t) = 𝓝[s] (γ t) := by
    change map (Subtype.val ∘ g) (𝓝 t) = _
    rw [← map_map,og.map_nhds_eq cg.continuousAt,map_nhds_subtype_val]
  have h : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ ball p r ∧ t ∈ Ioo (-Real.pi) Real.pi :=
    (c.continuousAt.eventually (isOpen_ball.mem_nhds
      (show γ 0 ∈ ball p r from gp.symm ▸ mem_ball_self hr))).and
        (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  obtain ⟨d,hd,l⟩ := Metric.mem_nhds_iff.mp h
  let a := d/2
  have ap : 0 < a := half_pos hd
  have na : -a < a := by linarith
  have h0 : (0:ℝ) ∈ Ioo (-a) a := ⟨by linarith,ap⟩
  have j0 : Icc (-a) a ⊆ ball (0:ℝ) d := by
    intro t ht
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
    exact ⟨lt_of_lt_of_le (neg_lt_neg (half_lt_self hd)) ht.1,lt_of_le_of_lt ht.2 (half_lt_self hd)⟩
  have inj : InjOn γ (ball (0:ℝ) d) := by
    intro t ht w hw he
    exact (Circle.invOn_arg_exp.1 (show t ∈ Ioc (-Real.pi) Real.pi from
      Ioo_subset_Ioc_self (l ht).2)).symm.trans
        ((congrArg (Complex.arg ∘ (Subtype.val : Circle → ℂ))
          (m.injective (Subtype.ext he))).trans (Circle.invOn_arg_exp.1 (Ioo_subset_Ioc_self (l hw).2)))
  let A := γ '' Icc (-a) a
  let B := s \ γ '' Ioo (-a) a
  let K := (ball p r)ᶜ
  have ca : IsClosed A := (isCompact_Icc.image c).isClosed
  have cb : IsClosed B := by
    have e : B = Subtype.val '' (g '' Ioo (-a) a)ᶜ := by
      ext z
      constructor
      · rintro ⟨zs,k⟩
        exact ⟨⟨z,zs⟩,fun ⟨t,ht,et⟩ => k ⟨t,ht,congrArg Subtype.val et⟩,rfl⟩
      rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,fun ⟨t,ht,et⟩ => hz ⟨t,ht,Subtype.ext et⟩⟩
    rw [e]
    exact ((og _ isOpen_Ioo).isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have sa : A ⊆ s := image_subset_iff.mpr fun t _ => gs t
  have sb : B ⊆ s := sdiff_subset
  have ak : Disjoint A K := disjoint_left.mpr (by rintro _ ⟨t,ht,rfl⟩ k;exact k (l (j0 ht)).1)
  have en : A ∩ B ⊆ {γ (-a),γ a} := by
    rintro _ ⟨⟨t,ht,rfl⟩,_,k⟩
    rcases ht.1.eq_or_lt with e|e
    · exact Or.inl (congrArg γ e.symm)
    rcases ht.2.eq_or_lt with f|f
    · exact Or.inr (congrArg γ f)
    exact (k ⟨t,⟨e,f⟩,rfl⟩).elim
  have ep (u) (hu : u ∈ Icc (-a) a) (ne : u ≠ 0) :=
    orient c (mapg u) ⟨_,isOpen_ball.mem_nhds (j0 hu),inj⟩
      (reg _ (gs _) (l (j0 hu)).1 fun e => ne (inj (j0 hu) (mem_ball_self hd) (e.trans gp.symm)))
  have ml : -a ∈ Icc (-a) a := left_mem_Icc.mpr na.le
  have mr : a ∈ Icc (-a) a := right_mem_Icc.mpr na.le
  obtain ⟨f,G,P,sf,ef⟩ := ep _ ml (neg_ne_zero.mpr ap.ne')
  obtain ⟨g',H,Q,sg,eg⟩ := ep _ mr ap.ne'
  have ne : γ (-a) ≠ γ a := fun e => na.ne (inj (j0 ml) (j0 mr) e)
  have inner {t} (ht : t ∈ ball (0:ℝ) d) (u : γ t ∈ A \ B) : t ∈ Ioo (-a) a := by
    obtain ⟨w,hw,e⟩ := Classical.byContradiction
      (fun k : γ t ∉ γ '' Ioo (-a) a => u.2 ⟨gs _,k⟩)
    exact inj (j0 (Ioo_subset_Icc_self hw)) ht e ▸ hw
  have outer {t} (u : γ t ∈ B \ A) : t ∉ Icc (-a) a := fun k => u.2 ⟨t,k,rfl⟩
  obtain ⟨F,dF,o,L,R⟩ := barrier ca cb (show IsClosed K from isOpen_ball.isClosed_compl) ak en ne
    (f := fun z => -f z) (g := g')
    (portal_demand isOpen_ball.isClosed_compl (notMem_compl_iff.mpr (l (j0 ml)).1) sa sb
      (mapg _) (sf.mono (fun _ t => t.neg)) (by
        filter_upwards [ef,isOpen_ball.mem_nhds (j0 ml),Iio_mem_nhds na] with t et ht lt
        exact ⟨fun u => neg_neg_of_pos (et.2 (inner ht u).1),
          fun u => neg_pos.mpr (et.1 (lt_of_not_ge (fun k => outer u ⟨k,le_of_lt lt⟩)))⟩))
    (portal_demand isOpen_ball.isClosed_compl (notMem_compl_iff.mpr (l (j0 mr)).1) sa sb
      (mapg _) sg (by
        filter_upwards [eg,isOpen_ball.mem_nhds (j0 mr),Ioi_mem_nhds na] with t et ht lt
        exact ⟨fun u => et.1 (inner ht u).2,fun u => et.2
          (lt_of_not_ge (fun k => outer u ⟨le_of_lt lt,k⟩))⟩))
  have E := P.flip.congr L
  have J := Q.congr R
  have neq : G (-0) ≠ H 0 := fun e => ne (E.init.symm.trans (e.trans J.init))
  have level := level_pair (G := fun t => G (-t)) (H := H) cp dF.continuous (by
    intro z hz eq
    have ma : z ∈ A := by
      by_contra n
      exact ((o z).2.1 ⟨⟨hz,fun ⟨t,ht,e⟩ => n ⟨t,Ioo_subset_Icc_self ht,e⟩⟩,n⟩).ne eq.symm
    have mb : z ∈ B := by by_contra n;exact ((o z).1 ⟨ma,n⟩).ne eq
    rcases en ⟨ma,mb⟩ with h|h
    · rw [show z = γ (-a) from h]
      exact E.ret.mono fun _ u i => Or.inl (u i).symm
    rw [show z = γ a from h]
    exact J.ret.mono fun _ u i => Or.inr (u i).symm)
  refine ⟨F,fun t => G (-t),H,dF,(o p).1 ⟨⟨0,Ioo_subset_Icc_self h0,gp⟩,
    fun i => i.2 ⟨0,h0,gp⟩⟩,fun z hz => (o z).2.2 hz,?_⟩
  have ev := (E.sec.self_of_nhds.1.continuousAt.ne_iff_eventually_ne
    J.sec.self_of_nhds.1.continuousAt).mp neq
  filter_upwards [level,E.sec,J.sec,ev] with t l u v n
  exact ⟨n,l,u.1,u.2.1,u.2.2,v⟩

end ShrinkArc

-- 取接近零的正则值，选出包围奇点的光滑 Jordan 曲线。
namespace ShrinkArc
noncomputable section
open OAI.Geometry.Manifold.PlanarIsotopy
open Set Function Metric Filter Topology MeasureTheory
open scoped ContDiff Manifold

lemma region_subset {R : Set (Set ℂ)} (fin : R.Finite)
    (hoop : ∀ {s}, s ∈ R → SmoothJordanCurve s) (disj : R.PairwiseDisjoint id)
    {K : Set ℂ} (large : K ∈ Filter.cocompact ℂ) (con : IsPreconnected K)
    (avoid : K ⊆ (⋃₀ R)ᶜ) :
    ∃ A : CocompactRegion, K ⊆ A.region ∧ A.region ⊆ (⋃₀ R)ᶜ ∧ A.rings ⊆ R := by
 let u := (⋃₀ R)ᶜ
 have o : IsOpen u := by
    unfold u
    rw [sUnion_eq_biUnion]
    exact (fin.isClosed_biUnion (fun _ h => (hoop h).compact.isClosed)).isOpen_compl
 obtain ⟨x, hx⟩ := Filter.nonempty_of_mem large
 let e := connectedComponentIn u x
 have sub : K ⊆ e := con.subset_connectedComponentIn hx avoid
 have L := mem_of_superset large sub
 have c : IsPreconnected e := isPreconnected_connectedComponentIn
 have eu : e ⊆ u := connectedComponentIn_subset _ _
 have op : IsOpen e := o.connectedComponentIn
 let b := {s ∈ R | (s ∩ closure e).Nonempty}
 have mono : b ⊆ R := fun _ h => h.1
 have rim : frontier e = ⋃₀ b := by
   rw [op.frontier_eq]
   apply Subset.antisymm
   · rintro y ⟨cl, n⟩
     have : y ∈ ⋃₀ R := by
       by_contra p
       exact n ((c.subset_closure (subset_inter subset_closure eu)
          inter_subset_left).subset_connectedComponentIn
          ⟨subset_closure (sub hx), avoid hx⟩ inter_subset_right ⟨cl, p⟩)
     obtain ⟨s, h, q⟩ := this
     exact ⟨s, ⟨h, ⟨_, q, cl⟩⟩, q⟩
   rintro y ⟨s, ⟨hs, ⟨z, zs, zc⟩⟩, ys⟩
   have g := hoop hs
   have n : e ⊆ sᶜ := fun _ a b => eu a ⟨_, hs, b⟩
   refine ⟨?_, fun w => n w ys⟩
   let oth := ⋃ t ∈ R \ {s}, t
   have cl : IsClosed oth := fin.sdiff.isClosed_biUnion
      (fun _ h => (hoop h.1).compact.isClosed)
   have l : s ⊆ othᶜ := fun _ x m =>
     let ⟨_, h, y⟩ := mem_iUnion₂.mp m
     disjoint_left.mp (disj h.1 hs h.2) y x
   obtain ⟨v, ov, sv, r, -, cv⟩ := g.band (cl.isOpen_compl.mem_nhdsSet.mpr l)
   obtain ⟨w, wv, we⟩ := mem_closure_iff.mp zc v ov (sv zs)
   have sub : v ∩ outerRegion s ⊆ u := by
     rintro _ ⟨a, d⟩ ⟨t, h, p⟩
     exact r a (mem_iUnion₂.mpr ⟨_, ⟨h, fun (e : t = s) => g.avoids d (e ▸ p)⟩, p⟩)
   have inSea : v ∩ outerRegion s ⊆ e := by
     unfold e
     rw [connectedComponentIn_eq we]
     exact cv.isPreconnected.subset_connectedComponentIn
       ⟨wv, g.large_in_outerRegion c n L we⟩ sub
   exact closure_mono inSea
     (ov.inter_closure ⟨sv ys, g.subset_closure_outerRegion ys⟩)
 exact ⟨⟨e, op, L, c, b, fin.subset mono, (fun h => hoop h.1),
   fun _ h _ j => disj h.1 j.1, rim⟩, sub, eu, mono⟩

lemma chamber {p : ℂ} {r : ℝ} (hr : 0 < r)
    {F : ℂ → ℝ} (sm : ContDiff ℝ ∞ F) (neg : F p < 0)
    (one : EqOn F (fun _ => 1) (ball p r)ᶜ)
    {w : ℝ → Prop} (near : ∀ᶠ t in 𝓝 (0:ℝ), w t) :
    ∃ (a : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ) (t : ℝ), w t ∧ ‖a p‖ < 1 ∧
      (∀ z, ‖a z‖ ≤ 1 → z ∈ ball p r) ∧ (∀ z, ‖a z‖ = 1 → F z = t) := by
  let K := (ball p r)ᶜ
  have large : K ∈ cocompact ℂ := mem_of_superset
    (isCompact_closedBall p r).compl_mem_cocompact (compl_subset_compl.mpr ball_subset_closedBall)
  have con : IsPreconnected K := by
    have u := sphere_smoothJordanCurve p hr
    rw [show K = closure (outerRegion (sphere p r)) from by
      rw [u.closure_outerRegion,sphere_innerRegion p hr]]
    exact u.connected_outerRegion.isPreconnected.closure
  obtain ⟨ε,pos,le⟩ := Metric.mem_nhds_iff.mp (inter_mem near (Iio_mem_nhds zero_lt_one))
  have bad := OAI.Geometry.Manifold.Sard.measure_critical_values_zero volume F univ isOpen_univ
    (fun _ _ => sm.contDiffAt)
  have v : 0 < volume (Ioo (0:ℝ) ε) := by simp [pos]
  obtain ⟨t,⟨tp,lt⟩,good⟩ := not_subset.mp (fun h => v.ne' (measure_mono_null h bad))
  have b : t ∈ ball (0:ℝ) ε := mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs,abs_of_pos tp])
  have tl : t < 1 := (le b).2
  have sep : K ⊆ (F ⁻¹' {t})ᶜ := fun _ x e => tl.ne ((show F _ = t from e).symm.trans (one x))
  have cp : IsCompact (F ⁻¹' {t}) := by
    obtain ⟨L,c,h⟩ := mem_cocompact.mp large
    exact c.of_isClosed_subset (isClosed_singleton.preimage sm.continuous)
      (compl_subset_compl.mp (h.trans sep))
  obtain ⟨R,fin,j,d,rim⟩ := regularLevelDecomposition F sm t cp
    (fun x e => Classical.byContradiction fun n => good ⟨x,⟨mem_univ _,n⟩,e⟩)
  obtain ⟨A,m,h,a⟩ := region_subset fin @j d large con (by rwa [rim])
  rw [rim] at h
  have no : p ∉ A.region := by
    intro k
    obtain ⟨q,hq⟩ := Filter.nonempty_of_mem large
    obtain ⟨y,hy,e⟩ := A.connected.intermediate_value k (m hq) sm.continuous.continuousOn
      ⟨(neg.trans tp).le,tl.le.trans_eq (one hq).symm⟩
    exact h hy e
  obtain ⟨S,i,l⟩ := (A.full p).resolve_left no
  obtain ⟨f,g⟩ := (j (a i)).straightensCurve
  have rim' (z) (e : ‖f z‖ = 1) : F z = t := by
    have n : z ∈ S := by rw [g.curve,mem_preimage,mem_sphere_zero_iff_norm]; exact e
    exact show z ∈ F ⁻¹' {t} from rim ▸ mem_sUnion_of_mem n (a i)
  rw [g.closedRegion_eq] at l
  refine ⟨f,t,(le b).1,lt_of_le_of_ne (mem_closedBall_zero_iff.mp l)
    (fun e => (neg.trans tp).ne (rim' _ e)),?_,rim'⟩
  intro z hz
  by_contra out
  exact A.in_outerRegion i (m out) (by rw [g.closedRegion_eq,mem_preimage,mem_closedBall_zero_iff];exact hz)
end
end ShrinkArc

-- 利用横截性，把两条弧分别写成半径的光滑函数。
namespace ShrinkArc
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
open OAI.Geometry.Skein.FramedFamily

lemma crosses {f : ℝ → ℂ} {t : ℝ} {k : ℂ → ℝ}
    (sf : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ f y) (sk : ContDiff ℝ ∞ k)
    (onS : ∀ z, ‖z‖ = 1 → k z = t) (unit : ‖f t‖ = 1)
    (e : k ∘ f =ᶠ[𝓝 t] id) :
    LocalDiffeoAt R R (fun y => ‖f y‖) t := by
  let r (y : ℝ) := ‖f y‖
  have ne : f t ≠ 0 := norm_ne_zero_iff.mp (by rw [unit];norm_num)
  have sm : SmoothAt R R r t := (smoothAt_self_iff _ _ _ _).mpr (by
    filter_upwards [sf,sf.self_of_nhds.continuousAt.eventually_ne ne] with y hy ny
    exact hy.norm ℝ ny)
  have dr : DifferentiableAt ℝ r t :=
    (sf.self_of_nhds.norm ℝ ne).differentiableAt (by simp)
  have nz : deriv r t ≠ 0 := by
    intro z
    let g (u : ℝ) := (r u)⁻¹ • f u
    have v : g t = f t := by simp [g,r,unit]
    have df := (sf.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have h : HasDerivAt g (deriv f t) t := by
      have w := (dr.hasDerivAt.inv (by change ‖f t‖ ≠ 0;rw [unit];norm_num)).smul df
      simpa only [Pi.inv_apply,z,show r t = 1 from unit,neg_zero,zero_div,inv_one,one_smul,
        zero_smul,add_zero,zero_add] using! w
    have a : k ∘ g =ᶠ[𝓝 t] fun _ => t := by
      filter_upwards [sf.self_of_nhds.continuousAt.eventually_ne ne] with u hu
      apply onS
      change ‖(‖f u‖)⁻¹ • f u‖ = 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have dk := (sk.differentiable (by simp) (f t)).hasFDerivAt
    have q := dk.comp_hasDerivAt t df
    have b : HasFDerivAt k (fderiv ℝ k (f t)) (g t) := by rw [v];exact dk
    have eq := q.deriv.trans (b.comp_hasDerivAt t h).deriv.symm
    rw [e.deriv_eq,a.deriv_eq,deriv_id,deriv_const] at eq
    exact one_ne_zero eq
  apply sm.localDiffeoAt_inj _ rfl
  rw [show derivAt R R r t = fderiv ℝ r t from d_self ..,dr.hasDerivAt.hasFDerivAt.fderiv]
  exact fun x y h => smul_left_injective ℝ nz h

abbrev DPlane := ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ

lemma branch {F : ℂ → ℝ} {G : ℝ → ℂ} {s : Set ℂ} {t : ℝ} {a : DPlane}
    (sm : ContDiff ℝ ∞ F) (rim : ∀ z, ‖a z‖ = 1 → F z = t)
    (un : ‖a (G t)‖ = 1)
    (v : ∀ᶠ c in 𝓝 t, ContDiffAt ℝ ∞ G c ∧ G c ∈ s ∧ F (G c) = c) :
    ∃ f : ℝ → ℂ, f 1 = a (G t) ∧
      (∀ᶠ r in 𝓝 (1:ℝ), ContDiffAt ℝ ∞ f r ∧ ‖f r‖ = r ∧ a.symm (f r) ∈ s) ∧
      ∀ᶠ c in 𝓝 t, f ‖a (G c)‖ = a (G c) := by
  let k := F ∘ a.symm
  let l := a ∘ G
  let r (c) := ‖l c‖
  have b : ContDiff ℝ ∞ k := sm.comp (contMDiff_iff_contDiff.mp a.symm.contMDiff)
  have m : ∀ᶠ c in 𝓝 t, ContDiffAt ℝ ∞ l c := v.mono fun c q =>
    (contMDiff_iff_contDiff.mp a.contMDiff).contDiffAt.comp c q.1
  have w : LocalDiffeoAt R R r t := crosses m b (fun z h => rim _ (by simpa)) un (by
    filter_upwards [v] with c hc
    simp [k,l,hc.2.2])
  refine ⟨l ∘ w.inv,?_,?_,?_⟩
  · rw [← show r t = (1:ℝ) from un,comp_apply,w.at_inv];rfl
  · rw [← show r t = (1:ℝ) from un]
    have d : ∀ᶠ u in 𝓝 (r t), ContDiffAt ℝ ∞ w.inv u :=
      (smoothAt_self_iff _ _ _ _).mp w.localDiffeoAt_inv.smoothAt
    filter_upwards [d,w.tendsto_inv.eventually m,w.tendsto_inv.eventually v,w.right]
      with u du mu vu ru
    exact ⟨mu.comp u du,ru,by simpa [l] using vu.2.1⟩
  filter_upwards [w.left] with c hc
  exact congrArg l hc
end
end ShrinkArc

-- 把嵌套两层之间的修改归结为圆盘内端点配对相同的光滑弧的延拓问题。
namespace ShrinkArc

open Set Function Metric Filter Topology
open scoped ContDiff Manifold
open OAI.Geometry.Manifold.PlanarIsotopy OAI.Geometry.Skein.FramedCurve
open OAI.Geometry.Skein.FramedFamily

abbrev Reg := InteriorPoint ComplexPlane

lemma line_proper (a : PD) : ProperCurve ComplexPlane (win a) (lineSeg a) := by
  let f (t : ℝ) : ℂ := ((2*t-1:ℝ) : ℂ)
  have emb : EmbeddedArc ComplexPlane .edge f := by
    refine ⟨fun t _ => ⟨?_,?_⟩,?_⟩
    · exact (smoothAt_self_iff _ _ _ _).mpr (Eventually.of_forall fun _ =>
        (Complex.ofRealCLM.contDiff.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt)
    · have ff : HasDerivAt f (2:ℂ) t := by
        simpa only [Complex.ofRealCLM_apply,mul_one,Complex.ofReal_ofNat] using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id' t).const_mul 2).sub_const 1)
      rw [show derivAt CurveShape.edge.dom ComplexPlane f t = fderiv ℝ f t from d_self ..,
        ff.hasFDerivAt.fderiv]
      intro x y h
      have e : (x:ℝ) • (2:ℂ) = (y:ℝ) • (2:ℂ) := h
      exact smul_left_injective ℝ (by norm_num : (2:ℂ) ≠ 0) e
    · intro x _ y _ h
      have e : 2*(x:ℝ)-1=2*(y:ℝ)-1 := Complex.ofReal_injective h
      linarith
  have ar : ProperArc ComplexPlane disk f := by
    refine ⟨emb,by norm_num [disk,f],by norm_num [disk,f],?_⟩
    intro t h
    apply mem_ball_zero_iff.mpr
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [h.1,h.2]
  have im : a.symm '' (f '' seg) = lineSeg a := by
    ext z
    rw [show a.symm '' (f '' seg) = a ⁻¹' (f '' seg) from
      a.symm.toHomeomorph.image_eq_preimage_symm _,mem_preimage]
    constructor
    · rintro ⟨t,ht,e⟩
      change a z ∈ closedBall (0:ℂ) 1 ∧ (a z).im = 0
      rw [← e]
      have h : |2*t-1| ≤ (1:ℝ) := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
      exact ⟨mem_closedBall_zero_iff.mpr (by unfold f;rw [Complex.norm_real,Real.norm_eq_abs];exact h),rfl⟩
    · rintro ⟨h,k⟩
      have i : (a z).im = 0 := k
      have l : |(a z).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp h)
      refine ⟨((a z).re + 1) / 2,?_,?_⟩
      · exact ⟨by linarith [(abs_le.mp l).1],by linarith [(abs_le.mp l).2]⟩
      · apply Complex.ext <;> simp [f,i] <;> ring
  rw [← im]
  have l : ∀ z : ℂ, ImmersionAt ComplexPlane ComplexPlane a.symm z :=
    fun z => (localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a.symm z).immersionAt
  exact ar.properCurve.image (N := ComplexPlane) (v := win a) (i := a.symm) (fun z _ => l z)
    a.symm.injective.injOn (fun z _ => by change a (a.symm z) ∈ disk ↔ _; rw [a.apply_symm_apply])

variable {a b : PD} {p : ℂ} {s : Set ℂ}

lemma ready.reg (ha : ready s p a) {x} (m : x ∈ cut s a) (o : x ∈ win a) :
    Reg (cut s a) x := by
  refine ((line_proper a).mid ⟨ha.eqLine ▸ (show x ∈ cut s a ∩ tile a from
    ⟨m,winSub a o⟩),o⟩).congr ?_
  rw [← ha.eqLine]
  filter_upwards [(winOpen a).mem_nhds o] with y hy
  exact propext (and_iff_left (winSub _ hy))

lemma ready.reg_edge (ha : ready s p a) {x} (m : x ∈ cut s a) (o : x ∉ win a)
    (h : x ∈ s → Reg s x) : Reg (cut s a) x := by
  have e : s =ᶠ[𝓝 x] cut s a := by
    by_cases i : x ∈ tile a
    · filter_upwards [ha.2.2 x ⟨i,o⟩] with y hy
      apply propext
      by_cases w : y ∈ win a
      · exact (iff_of_eq hy).trans (cut_in s a w).symm
      exact ⟨fun t => Or.inl ⟨t,w⟩,fun t => t.elim And.left (fun l => (iff_of_eq hy).mpr l.2)⟩
    filter_upwards [(tileCp a).isClosed.isOpen_compl.mem_nhds i] with y hy
    exact propext (cut_out s a hy).symm
  exact (h ((iff_of_eq e.eq_of_nhds).mpr m)).congr e

lemma ready.move (ha : ready s p a) (hb : ready s p b) (hp : p ∈ s)
    (cl : IsClosed s) (reg : ∀ x ∈ s, x ∈ win a → x ≠ p → Reg s x)
    (h : tile b ⊆ win a) :
    ∃ g : PD, EqOn g id (win a)ᶜ ∧ g '' cut s b = cut s a := by
  let S := cut s b ∩ tile a
  have same : S =ᶠ[𝓝ˢ (win a)ᶜ] lineSeg a := ha.same h
  have bd : BoundedDomain (win a) := by
    have j : OAI.Geometry.Manifold.PlanarIsotopy.SmoothJordanCurve (a ⁻¹' sphere (0:ℂ) 1) := by
      rw [← show a.symm '' sphere 0 1 = a ⁻¹' sphere (0:ℂ) 1 from
        a.symm.toHomeomorph.image_eq_preimage_symm _]
      exact unit_smoothJordanCurve.diffeo a.symm
    have r : StraightensCurve a (a ⁻¹' sphere (0:ℂ) 1) := image_preimage_eq _ a.surjective
    have e := j.boundedDomain
    rw [r.innerRegion_eq] at e
    exact e
  have e {x} (u : x ∉ win a) : S =ᶠ[𝓝 x] lineSeg a :=
    same.filter_mono (nhds_le_nhdsSet u)
  have pr : ProperCurve ComplexPlane (win a) S := by
    apply properCurve_of ((tileCp a).inter_left (cutCl cl b))
    · rintro x ⟨⟨m,n⟩,i⟩
      have z : Reg (cut s b) x := by
        by_cases o : x ∈ win b
        · exact hb.reg m o
        have mx : x ∈ s := m.elim And.left fun k => (hb.front ⟨k.1,o⟩).mpr k.2
        have eq : cut s b =ᶠ[𝓝 x] s := by
          by_cases c : x ∈ tile b
          · filter_upwards [hb.2.2 x ⟨c,o⟩] with y hy
            apply propext
            by_cases w : y ∈ win b
            · exact (cut_in s b w).trans (iff_of_eq hy).symm
            exact ⟨fun t => t.elim And.left (fun k => (iff_of_eq hy).mpr k.2),
              fun t => Or.inl ⟨t,w⟩⟩
          filter_upwards [(tileCp b).isClosed.isOpen_compl.mem_nhds c] with y hy
          exact propext (cut_out s b hy)
        exact (reg x mx i (fun l => o (l.symm ▸ hb.1))).congr eq.symm
      refine z.congr ?_
      filter_upwards [(winOpen a).mem_nhds i] with y hy
      exact propext (and_iff_left (winSub _ hy)).symm
    · rintro x ⟨i,j⟩
      exact ((line_proper a).tip ⟨(iff_of_eq (e j).eq_of_nhds).mp i,j⟩).congr (e j).symm
  have con : IsPreconnected S := ha.conn_inside hb hp h
  have lc := line_conn a
  obtain ⟨z,zl,zu⟩ := line_nonempty a
  have hit : MeetsBoundary (win a) S := by
    intro x hx
    rw [con.connectedComponentIn hx]
    exact ⟨z,(iff_of_eq (e zu).eq_of_nhds).mpr zl,zu⟩
  have hit' : MeetsBoundary (win a) (lineSeg a) := by
    intro x hx
    rw [lc.connectedComponentIn hx]
    exact ⟨z,zl,zu⟩
  have pair : ∀ x y, PairedEnds (win a) S x y → PairedEnds (win a) (lineSeg a) x y := by
    intro x y k
    have i := (iff_of_eq (e k.1.2).eq_of_nhds).mp k.1.1
    refine ⟨⟨i,k.1.2⟩,⟨?_,k.2.1.2⟩,k.2.2⟩
    rw [lc.connectedComponentIn i]
    exact (iff_of_eq (e k.2.1.2).eq_of_nhds).mp k.symm.1.1
  obtain ⟨g,fix,im⟩ := match_properCurve bd pr (line_proper a) hit hit' same pair
  have off : EqOn g id (win a)ᶜ :=
    fun x hx => (fix.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  refine ⟨g,off,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    by_cases i : x ∈ tile a
    · right
      change g x ∈ lineSeg a
      rw [← im]
      exact mem_image_of_mem g (show x ∈ S from ⟨hx,i⟩)
    rw [off (fun k => i (winSub _ k)),id_eq,cut_out _ _ i]
    exact (cut_out s b (fun k => i (winSub _ (h k)))).mp hx
  intro y hy
  by_cases i : y ∈ tile a
  · have l : y ∈ lineSeg a := ha.eqLine ▸ (show y ∈ cut s a ∩ tile a from ⟨hy,i⟩)
    exact image_mono (show S ⊆ cut s b from inter_subset_left) (im.symm ▸ l)
  exact ⟨y,(cut_out s b (fun k => i (winSub _ (h k)))).mpr ((cut_out s a i).mp hy),
    off (fun k => i (winSub _ k))⟩

end ShrinkArc

-- 把局部坐标、正则等值线和径向参数合并，得到任意小的可替换圆盘。
namespace ShrinkArc
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
open OAI.Geometry.Manifold.PlanarIsotopy OAI.Geometry.Skein.FramedCurve

lemma axis_iff (z : ℂ) : z ∈ axis ↔ z = (‖z‖:ℂ) ∨ z = -(‖z‖:ℂ) := by
  change z.im = 0 ↔ _
  constructor
  · intro h
    have e : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
    have u : ‖z‖ = |z.re| := by conv => lhs;rw [e,Complex.norm_real,Real.norm_eq_abs]
    rcases le_total 0 z.re with l|l
    · exact Or.inl (by rwa [u,abs_of_nonneg l])
    exact Or.inr (by rwa [u,abs_of_nonpos l,Complex.ofReal_neg,neg_neg])
  rintro (e|e)
  · exact congrArg Complex.im e
  exact (congrArg Complex.im e).trans (by simp)

lemma win_iff {a : PD} {x} : x ∈ win a ↔ ‖a x‖ < 1 := mem_ball_zero_iff
lemma tile_iff {a : PD} {x} : x ∈ tile a ↔ ‖a x‖ ≤ 1 := mem_closedBall_zero_iff
lemma rim_iff {a : PD} {x} : x ∈ tile a \ win a ↔ ‖a x‖ = 1 := by
  rw [Set.mem_sdiff,tile_iff,win_iff,not_lt,le_antisymm_iff]

lemma ready_tiny {s : Set ℂ} (j : Circle ≃ₜ s) {p : ℂ} (hp : p ∈ s)
    {q : ℂ} (hq : q ∈ s) {r : ℝ} (hr : 0 < r) (nq : q ∉ ball p r)
    (reg : ∀ z ∈ s, z ∈ ball p r → z ≠ p → InteriorPoint ComplexPlane s z) :
    ∃ a, ready s p a ∧ tile a ⊆ ball p r := by
  obtain ⟨F,G,H,sm,fp,one,h⟩ := make_portals j hp hr reg
  have near := (eventually_eventually_nhds.mpr h).and
    ((show ∀ᶠ u in 𝓝 (0:ℝ), F p < u from Ioi_mem_nhds fp).and
      (show ∀ᶠ u in 𝓝 (0:ℝ), u < 1 from Iio_mem_nhds zero_lt_one))
  obtain ⟨a,t,⟨w,pt,tq⟩,ap,b,rim⟩ := chamber hr sm fp one near
  obtain ⟨ne,lv,_,gs,gf,_,hs,hf⟩ := w.self_of_nhds
  have bd : s ∩ (tile a \ win a) ⊆ {G t,H t} := fun z hz =>
    lv z hz.1 (rim _ (rim_iff.mp hz.2))
  have aux {x} (eq : F x = t) : x ≠ p ∧ x ≠ q :=
    ⟨fun k => (show F p < t from pt).ne ((congrArg F k.symm).trans eq),
      fun k => (show t < 1 from tq).ne (eq.symm.trans ((congrArg F k).trans (one nq)))⟩
  obtain ⟨mg,mh,con⟩ := two_exit j (winOpen a) (tileCp a).isClosed (winSub a)
    ⟨hp,win_iff.mpr ap⟩ ⟨hq,fun i => nq (b q (tile_iff.mp i))⟩
    (aux gf).1 (aux gf).2 (aux hf).1 (aux hf).2 bd
  obtain ⟨f,ef,vf,lf⟩ := branch (G := G) (s := s) sm rim (rim_iff.mp mg.2)
    (w.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  obtain ⟨g,eg,vg,lg⟩ := branch (G := H) (s := s) sm rim (rim_iff.mp mh.2)
    (w.mono fun _ h => h.2.2.2.2.2)
  have gn : g 1 ≠ f 1 := by rw [ef,eg];exact fun e => ne (a.injective e.symm)
  have sep := (vg.self_of_nhds.1.continuousAt.ne_iff_eventually_ne
    vf.self_of_nhds.1.continuousAt).mp gn
  obtain ⟨d,normD,im⟩ := on_diameter (f := f) (g := g) (by
    filter_upwards [vf,vg,sep] with u i k n
    exact ⟨i.1,k.1,i.2.1,k.2.1,n⟩)
  let l := a.trans d
  have E (z) : ‖l z‖ = ‖a z‖ := normD _
  have T : tile l = tile a := Set.ext fun x => by rw [tile_iff,tile_iff,E]
  have U : win l = win a := Set.ext fun x => by rw [win_iff,win_iff,E]
  refine ⟨l,⟨by rw [U];exact win_iff.mpr ap,by rwa [T],?_⟩,?_⟩
  · intro x hx
    rw [T,U,rim_iff] at hx
    have cn : Tendsto (fun y => ‖a y‖) (𝓝 x) (𝓝 (1:ℝ)) :=
      hx ▸ (a.continuous.continuousAt (x := x)).norm.tendsto
    have cf : Tendsto F (𝓝 x) (𝓝 t) := (rim x hx) ▸ sm.continuous.continuousAt.tendsto
    filter_upwards [cn.eventually im,cn.eventually vf,cn.eventually vg,cf.eventually lf,
      cf.eventually lg,cf.eventually w] with y iy fy gy ly ry wy
    apply propext
    change y ∈ s ↔ l y ∈ axis
    rw [axis_iff,E,← iy.2,← iy.1]
    change y ∈ s ↔ d (a y) = _ ∨ d (a y) = _
    have dinj : Injective (fun z => d z) := d.injective
    rw [show ∀ u v, d u = d v ↔ u = v from fun u v => dinj.eq_iff,
        show ∀ u v, d u = d v ↔ u = v from fun u v => dinj.eq_iff]
    constructor
    · intro sy
      rcases wy.2.1 y sy rfl with k|k
      · exact Or.inl (by rw [k];exact ly.symm)
      exact Or.inr (by rw [k];exact ry.symm)
    rintro (k|k)
    · simpa only [← k,a.symm_apply_apply] using fy.2.2
    simpa only [← k,a.symm_apply_apply] using gy.2.2
  rw [T]
  exact fun z h => b z (tile_iff.mp h)
end
end ShrinkArc
namespace ShrinkArc
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
open OAI.Geometry.Manifold.PlanarIsotopy OAI.Geometry.Skein.FramedCurve

lemma circle_regular {s : Set ℂ} (j : Circle ≃ₜ s) (sm : ∀ x ∈ s, Reg s x) :
    SmoothJordanCurve s := by
  letI : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
  have cp : IsCompact s := isCompact_iff_compactSpace.mpr (j.surjective.compactSpace j.continuous)
  have conn := isConnected_iff_connectedSpace.mpr (j.connectedSpace_iff.mp inferInstance)
  obtain ⟨ι,_,f,b,e⟩ := loops (M := ComplexPlane) cp sm
  have c : CompactCurve ComplexPlane s := ⟨cp,fun x hx => .inl (sm x hx)⟩
  obtain ⟨p,hp⟩ := conn.nonempty
  obtain ⟨i,_⟩ := mem_iUnion.mp (show p ∈ route (fun _ => .loop) f from e.symm ▸ hp)
  have sub : f i '' CurveShape.loop.span ⊆ s := by rw [← e];exact fun x h => mem_iUnion.mpr ⟨i,h⟩
  have h := b.embeddedArc i
  have l : range (f i) = s := (image_univ (f := f i)).symm.trans
    (h.eq_of_sub c conn.2 sub (fun _ h => h.elim))
  rw [← l]
  exact smoothJordanCurve_of_chunk h

lemma LD.comp {f g : ℂ ≃ₜ ℂ} {x} (hg : LD g (f x)) (hf : LD f x) : LD (f.trans g) x := by
  obtain ⟨a,u⟩ := hf
  obtain ⟨b,v⟩ := hg
  refine ⟨a.trans b,?_⟩
  filter_upwards [u,(f.continuous.continuousAt (x := x)).eventually v] with y ey dy
  exact dy.trans (congrArg b ey)

lemma LD.inv {f : ℂ ≃ₜ ℂ} {x} (hf : LD f x) : LD f.symm (f x) := by
  obtain ⟨a,u⟩ := hf
  refine ⟨a.symm,?_⟩
  have t : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
    simpa using (f.symm.continuous.continuousAt (x := f x)).tendsto
  filter_upwards [t.eventually u] with y hy
  exact a.injective (hy.symm.trans ((f.apply_symm_apply y).trans (a.apply_symm_apply y).symm))

lemma planar {T : Set ℂ} (fin : T.Finite) {s : Set ℂ} (j : Circle ≃ₜ s)
    (sub : T ⊆ s) (reg : ∀ x ∈ s, x ∉ T → Reg s x) :
    ∃ f : ℂ ≃ₜ ℂ, f '' s = sphere 0 1 ∧ (∀ x ∉ T, LD f x) ∧
      ∃ K : Set ℂ, IsCompact K ∧ EqOn f id Kᶜ := by
  classical
  induction T, fin using Set.Finite.induction_on generalizing s with
  | empty =>
    obtain ⟨f,d,h,i,e⟩ := circle_regular j (fun x hx => reg x hx (notMem_empty x))
    obtain ⟨a,⟨b,K,_,cp,w,_,r,_⟩,z⟩ := OAI.Topology.Schoenflies.schoenflies f d h i
    exact ⟨a.toHomeomorph,by rw [← e]; exact z,fun _ _ => ⟨a,.rfl⟩,K,cp,fun x hx => by
      change a x = x
      rw [← r]
      exact w x hx 1⟩
  | @insert p T pn ft ih =>
    have hp := sub (mem_insert p T)
    have le : T ⊆ s := (subset_insert _ _).trans sub
    have cp : IsCompact s := isCompact_iff_compactSpace.mpr (j.surjective.compactSpace j.continuous)
    letI : Nontrivial Circle := ⟨1,-1,by intro h;have e := congrArg (Subtype.val : Circle → ℂ) h;norm_num at e⟩
    obtain ⟨z,nz⟩ := exists_ne (j.symm ⟨p,hp⟩)
    let q : ℂ := j z
    have qs : q ∈ s := (j z).property
    have nq : q ≠ p := fun e => nz (j.injective
      ((show j z = ⟨p,hp⟩ from Subtype.ext e).trans (j.apply_symm_apply _).symm))
    let P (a : PD) := ready s p a ∧ tile a ⊆ Tᶜ
    have tiny (U) (m : U ∈ 𝓝 p) : ∃ a, P a ∧ tile a ⊆ U := by
      obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp
        (inter_mem m (inter_mem (ft.isClosed.isOpen_compl.mem_nhds pn)
          (isClosed_singleton.isOpen_compl.mem_nhds (show p ∉ ({q} : Set ℂ) from Ne.symm nq))))
      obtain ⟨a,ha,l⟩ := ready_tiny j hp qs hr (fun h => (ball h).2.2 rfl)
        (fun x hx inb n => reg x hx (fun e => e.elim n (ball inb).2.1))
      exact ⟨a,⟨ha,fun _ h => (ball (l h)).2.1⟩,fun _ h => (ball (l h)).1⟩
    obtain ⟨a,ha,_⟩ := tiny univ univ_mem
    obtain ⟨f,e,loc,fix⟩ := smooth_one (P := P) cp.isClosed hp (fun _ h => h.1.1) tiny
      (fun b hb c hc => hb.1.move hc.1 hp cp.isClosed
        (fun x hx i n => reg x hx (fun h => h.elim n (hb.2 (winSub _ i))))) ha
    have je := (j.trans (f.image s)).trans (Homeomorph.setCongr e)
    have sub' : T ⊆ cut s a := fun x hx =>
      (cut_out s a (fun h => ha.2 h hx)).mpr (le hx)
    obtain ⟨g,eg,hg,K,k,o⟩ := ih je sub' (by
      intro x hx n
      by_cases w : x ∈ win a
      · exact ha.1.reg hx w
      exact ha.1.reg_edge hx w fun m => reg _ m
        (fun e => e.elim (fun h => w (h.symm ▸ ha.1.1)) n))
    refine ⟨f.trans g,?_,?_,tile a ∪ K,(tileCp a).union k,?_⟩
    · change (g ∘ f) '' s = _
      rw [image_comp,e,eg]
    · intro x hx
      have n : f x ∉ T := by
        intro i
        have v : f (f x) = f x := fix (fun h => ha.2 h i)
        exact hx (Or.inr (f.injective v ▸ i))
      exact (hg _ n).comp (loc x (fun l => hx (Or.inl l)))
    intro x hx
    change g (f x) = x
    rw [fix (show x ∉ tile a from fun h => hx (Or.inl h)),id_eq]
    exact o (fun h => hx (Or.inr h))
end
end ShrinkArc

-- 用球极投影搬运正则弧和紧支撑同胚，再用正交反射将大圆送到赤道。
namespace ShrinkArc
noncomputable section

open OMA.S_mo_196071
open IsManifold Metric Set Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

abbrev V3 := EuclideanSpace ℝ (Fin 3)
abbrev V2 := EuclideanSpace ℝ (Fin 2)
private local instance : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨by simp [V3]⟩
abbrev flat : ℂ ≃ₗᵢ[ℝ] V2 := Complex.orthonormalBasisOneI.repr
abbrev projB (v : Sphere₂) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere v)).repr

def down (v x : Sphere₂) : ℂ := (2:ℝ)⁻¹ • flat.symm (stereographic' 2 v x)
def up (v : Sphere₂) (z : ℂ) : Sphere₂ := (stereographic' 2 v).symm (flat ((2:ℝ) • z))

variable {v x : Sphere₂}

lemma up_ne (v : Sphere₂) (z) : up v z ≠ v := by
  have h := (stereographic' 2 v).map_target (show flat ((2:ℝ) • z) ∈ _ from by simp)
  rw [stereographic'_source] at h
  exact h

lemma up_down (h : x ≠ v) : up v (down v x) = x := by
  unfold up down
  rw [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),flat.apply_symm_apply]
  exact (stereographic' 2 v).left_inv (by simpa)

lemma down_up (v : Sphere₂) (z) : down v (up v z) = z := by
  unfold down up
  rw [(stereographic' 2 v).right_inv (by simp),flat.symm_apply_apply,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma at_stereo (v : Sphere₂) :
    stereographic' 2 v ∈ maximalAtlas (𝓡 2) ∞ Sphere₂ :=
  subset_maximalAtlas ⟨v,rfl⟩

lemma down_smooth (h : x ≠ v) : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞ (down v) x := by
  have c := contMDiffAt_of_mem_maximalAtlas (at_stereo v)
    (show x ∈ (stereographic' 2 v).source from by simpa)
  have d : ContDiff ℝ ∞ (fun u : V2 => (2:ℝ)⁻¹ • flat.symm u) :=
    (contDiff_const (c := (2:ℝ)⁻¹)).smul flat.symm.contDiff
  exact d.contMDiff.contMDiffAt.comp x c

set_option maxHeartbeats 650000 in
lemma up_smooth (v : Sphere₂) : ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ (up v) := by
  intro z
  have c := contMDiffAt_symm_of_mem_maximalAtlas (at_stereo v)
    (show flat ((2:ℝ) • z) ∈ (stereographic' 2 v).target from by simp)
  have d : ContDiff ℝ ∞ (fun u : ℂ => flat ((2:ℝ) • u)) :=
    by
      have q : ContDiff ℝ ∞ (fun u : ℂ => (2:ℝ) • u) :=
        (contDiff_const (c := (2:ℝ))).smul contDiff_id
      exact flat.contDiff.comp q
  exact c.comp z d.contMDiff.contMDiffAt

lemma normal (v : Sphere₂) (z : ℂ) :
    ⟪v.val,(up v z).val⟫ = 0 ↔ ‖z‖ = 1 := by
  let w := (projB v).symm (flat ((2:ℝ) • z))
  have h : ⟪v.val,(w:V3)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have e : ‖w‖ = 2 * ‖z‖ := by simp [w,norm_smul]
  have v1 : ⟪v.val,v.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere];norm_num
  change ⟪v.val, (stereoInvFun (norm_eq_of_mem_sphere v) w).val⟫ = 0 ↔ _
  rw [stereoInvFun_apply,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,h,v1,mul_zero,zero_add,mul_one,mul_eq_zero,
    or_iff_right (inv_ne_zero (by positivity)),e]
  constructor
  · intro u
    nlinarith [norm_nonneg z]
  intro u
  rw [u];norm_num

lemma globe_missing {C : Set Sphere₂} (j : Circle ≃ₜ C) : ∃ v : Sphere₂, v ∉ C := by
  by_contra! h
  let b := j.trans ((Homeomorph.setCongr (eq_univ_of_forall h)).trans (Homeomorph.Set.univ _))
  let v := b 1
  let u := b (-1)
  have n : u ≠ v := b.injective.ne (by intro e; have g := congrArg (Subtype.val : Circle → ℂ) e; norm_num at g)
  let f := b.symm ∘ up v
  have e : f '' {down v u}ᶜ = ({(1:Circle),-1} : Set Circle)ᶜ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩ m
      rcases m with m|m
      · exact up_ne v z (b.symm_apply_eq.mp m)
      exact hz (show z = down v u from (down_up v z).symm.trans
        (congrArg (down v) (b.symm_apply_eq.mp m)))
    intro hy
    have a : b y ≠ v := fun l => hy (Or.inl (b.injective l))
    have c : b y ≠ u := fun l => hy (Or.inr (b.injective l))
    exact ⟨down v (b y),fun l => c ((up_down a).symm.trans
      ((congrArg (up v) l).trans (up_down n))),by simp [f,up_down a]⟩
  have rank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  have m := (isPathConnected_compl_singleton_of_one_lt_rank rank (down v u)).isConnected.isPreconnected
  have l := m.image f (b.symm.continuous.comp (up_smooth v).continuous).continuousOn
  rw [e] at l
  exact Circle.not_isPreconnected_compl_pair (by intro e; have g := congrArg (Subtype.val : Circle → ℂ) e; norm_num at g) l

end
end ShrinkArc
namespace ShrinkArc
noncomputable section
open OMA.S_mo_196071
open Metric Set Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

private local instance dimLift : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨by simp [V3]⟩

def extendTo (v : Sphere₂) (f : ℂ → ℂ) (x : Sphere₂) : Sphere₂ :=
  if x = v then v else up v (f (down v x))

lemma extend_off {x v : Sphere₂} (h : x ≠ v) (f : ℂ → ℂ) :
    extendTo v f =ᶠ[𝓝 x] up v ∘ f ∘ down v := by
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show x ∉ ({v}:Set Sphere₂) from h)]
    with y hy using if_neg hy

lemma extend_near (v : Sphere₂) {f : ℂ → ℂ} {K : Set ℂ} (cp : IsCompact K)
    (o : EqOn f id Kᶜ) : extendTo v f =ᶠ[𝓝 v] id := by
  have h : v ∉ up v '' K := by rintro ⟨z,_,e⟩;exact up_ne v z e
  filter_upwards [(cp.image (up_smooth v).continuous).isClosed.isOpen_compl.mem_nhds h] with y hy
  by_cases e : y = v
  · simp [e,extendTo]
  have z : down v y ∉ K := fun k => hy ⟨_,k,up_down e⟩
  rw [(extend_off e f).eq_of_nhds,comp_apply,comp_apply,o z,id_eq,up_down e];rfl

lemma extend_ct (v : Sphere₂) (f : ℂ ≃ₜ ℂ) {K : Set ℂ} (cp : IsCompact K)
    (o : EqOn f id Kᶜ) : Continuous (extendTo v f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = v
  · subst x;exact continuousAt_id.congr (extend_near v cp o).symm
  exact ((up_smooth v).continuous.continuousAt.comp
    (f.continuous.continuousAt.comp (down_smooth h).continuousAt)).congr (extend_off h f).symm

lemma extend_smooth (v : Sphere₂) {f : ℂ → ℂ} {K : Set ℂ} (cp : IsCompact K)
    (o : EqOn f id Kᶜ) (x : Sphere₂) (h : x ≠ v → LD f (down v x)) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (extendTo v f) x := by
  by_cases i : x = v
  · subst x;exact contMDiffAt_id.congr_of_eventuallyEq (extend_near v cp o)
  obtain ⟨a,ha⟩ := h i
  have e : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f (down v x) :=
    a.contMDiff.contMDiffAt.congr_of_eventuallyEq ha
  exact ((up_smooth v).contMDiffAt.comp x (e.comp x (down_smooth i))).congr_of_eventuallyEq
    (extend_off i f)

lemma extend_inv (v : Sphere₂) (f : ℂ ≃ₜ ℂ) :
    LeftInverse (extendTo v f.symm) (extendTo v f) := by
  intro x
  by_cases h : x = v
  · simp [h,extendTo]
  simp only [extendTo,if_neg h,if_neg (up_ne v _),down_up,f.symm_apply_apply,up_down h]

lemma unproject {v : Sphere₂} {C T : Set Sphere₂} (miss : v ∉ C) (sub : T ⊆ C)
    (f : ℂ ≃ₜ ℂ) (im : f '' (down v '' C) = sphere 0 1)
    (loc : ∀ z ∉ down v '' T, LD f z) (inv : ∀ z ∉ down v '' T, LD f.symm (f z))
    {K : Set ℂ} (cp : IsCompact K) (fix : EqOn f id Kᶜ) :
    ∃ h : Sphere₂ ≃ₜ Sphere₂, h '' C = {x | ⟪v.val,x.val⟫ = 0} ∧
      (∀ x ∉ T, ContMDiffAt (𝓡 2) (𝓡 2) ∞ h x) ∧
      (∀ x ∉ T, ContMDiffAt (𝓡 2) (𝓡 2) ∞ h.symm (h x)) := by
  have fi : EqOn f.symm id Kᶜ := fun z hz => f.injective
    ((f.apply_symm_apply z).trans (fix hz).symm)
  let h : Sphere₂ ≃ₜ Sphere₂ :=
    {toFun := extendTo v f
     invFun := extendTo v f.symm
     left_inv := extend_inv v f
     right_inv := extend_inv v f.symm
     continuous_toFun := extend_ct v f cp fix
     continuous_invFun := extend_ct v f.symm cp fi}
  have e {x} (m : x ∈ C) : h x = up v (f (down v x)) :=
    if_neg (show x ≠ v from fun l => miss (l ▸ m))
  have nd {x} (n : x ∉ T) (i : x ≠ v) : down v x ∉ down v '' T := by
    rintro ⟨y,hy,k⟩
    have yv : y ≠ v := fun l => miss (l ▸ sub hy)
    have yx : y = x := (up_down yv).symm.trans ((congrArg (up v) k).trans (up_down i))
    exact n (yx ▸ hy)
  refine ⟨h,?_,fun x n => extend_smooth v cp fix x (fun i => loc _ (nd n i)),?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change ⟪v.val,(h x).val⟫ = 0
      rw [e hx,normal]
      exact mem_sphere_zero_iff_norm.mp (im ▸ mem_image_of_mem f (mem_image_of_mem _ hx))
    intro hy
    have n : y ≠ v := by
      rintro rfl
      change ⟪_,_⟫ = (0:ℝ) at hy
      rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at hy
      norm_num at hy
    have r : down v y ∈ sphere 0 1 :=
      mem_sphere_zero_iff_norm.mpr ((normal v _).mp (by rw [up_down n];exact hy))
    rw [← im] at r
    obtain ⟨_,⟨x,hx,rfl⟩,w⟩ := r
    exact ⟨x,hx,by rw [e hx,w,up_down n]⟩
  intro x n
  apply extend_smooth v cp fi
  intro i
  have u : x ≠ v := by rintro rfl; exact i (if_pos rfl)
  have l : h x = up v (f (down v x)) := if_neg u
  rw [l,down_up]
  exact inv _ (nd n u)

def rotMap (L : V3 ≃ₗᵢ[ℝ] V3) (x : Sphere₂) : Sphere₂ :=
  ⟨L x,mem_sphere_zero_iff_norm.mpr ((L.norm_map _).trans (norm_eq_of_mem_sphere x))⟩

lemma rotSmooth (L : V3 ≃ₗᵢ[ℝ] V3) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (rotMap L) :=
  (L.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
    (fun x => (rotMap L x).property)

lemma turn (v : Sphere₂) :
    ∃ r : Sphere₂ ≃ₜ Sphere₂, ContMDiff (𝓡 2) (𝓡 2) ∞ r ∧
      ContMDiff (𝓡 2) (𝓡 2) ∞ r.symm ∧ r '' {x | ⟪v.val,x.val⟫ = 0} = equator := by
  let z : V3 := EuclideanSpace.single 2 1
  have e : ‖v.val‖ = ‖z‖ := by simp [z,norm_eq_of_mem_sphere]
  let L := (ℝ ∙ (v.val-z))ᗮ.reflection
  have lv : L v.val = z := Submodule.reflection_sub e
  let r : Sphere₂ ≃ₜ Sphere₂ :=
    {toFun := rotMap L
     invFun := rotMap L.symm
     left_inv := fun x => Subtype.ext (L.symm_apply_apply x.val)
     right_inv := fun x => Subtype.ext (L.apply_symm_apply x.val)
     continuous_toFun := (rotSmooth L).continuous
     continuous_invFun := (rotSmooth L.symm).continuous}
  refine ⟨r,rotSmooth L,rotSmooth L.symm,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := r.surjective y
  rw [r.injective.mem_set_image]
  change ⟪v.val,x.val⟫ = 0 ↔ L x.val 2 = 0
  rw [← L.inner_map_map,lv]
  simp [z,EuclideanSpace.inner_single_left]
end
end ShrinkArc
namespace ShrinkArc
noncomputable section
open OMA.S_mo_196071
open Metric Set Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace
open OAI.Geometry.Manifold.PlanarIsotopy OAI.Geometry.Skein.FramedCurve
open OAI.Geometry.Skein.FramedFamily

private local instance : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨by simp [V3]⟩

lemma project_arc {C : Set Sphere₂} {v x : Sphere₂} (o : v ∉ C)
    (h : SmoothPoint C x) : InteriorPoint ComplexPlane (down v '' C) (down v x) := by
  obtain ⟨U,γ,u,ux,rfl,im,b,c,d⟩ := h
  let I := Ioo (-1:ℝ) 1
  have m : (0:ℝ) ∈ I := ⟨by norm_num,zero_lt_one⟩
  have n (t) (ht : t ∈ I) : γ t ≠ v := by
    intro e
    exact o (e ▸ (show γ t ∈ C ∩ U from im ▸ mem_image_of_mem γ ht).1)
  have i : LeftInvOn (up v) (down v) C := fun x hx => up_down (fun e => o (e ▸ hx))
  have j : map γ (𝓝 0) = 𝓝[C] (γ 0) := by
    let a : I := ⟨0,m⟩
    have e : range (γ ∘ (Subtype.val : I → ℝ)) = C ∩ U := by
      rw [range_comp,Subtype.range_val];exact im
    have z : map (γ ∘ (Subtype.val : I → ℝ)) (𝓝 a) =
        𝓝[range (γ ∘ (Subtype.val : I → ℝ))] (γ 0) := b.map_nhds_eq a
    rw [← map_map,map_nhds_subtype_val,e,nhdsWithin_inter_of_mem'
      (mem_nhdsWithin_of_mem_nhds (u.mem_nhds ux)),nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds m)] at z
    exact z
  let f := down v ∘ γ
  have s (t) (ht : t ∈ I) : ContDiffAt ℝ ∞ f t := by
    have d0 : ContDiffAt ℝ ∞ (fun z => (γ z).val) t :=
      c.contDiffAt (isOpen_Ioo.mem_nhds ht)
    have e : innerSL ℝ v.val (γ t).val ≠ 1 :=
      fun k => n t ht ((sphere_ext_iff v (γ t)).mpr k).symm
    have sd : ContDiffAt ℝ ∞ (stereoToFun v.val) (γ t).val :=
      contDiffOn_stereoToFun.contDiffAt
        ((isOpen_ne_fun (innerSL ℝ v.val).continuous continuous_const).mem_nhds e)
    have w := sd.comp t d0
    have y := ((projB v).contDiff (n := ∞)).contDiffAt.comp t w
    have b := (flat.symm.contDiff (n := ∞)).contDiffAt.comp t y
    exact (contDiffAt_const (c := (2:ℝ)⁻¹)).smul b
  refine ⟨f,0,rfl,⟨(smoothAt_self_iff _ _ _ _).mpr
    (eventually_of_mem (isOpen_Ioo.mem_nhds m) s),?_⟩,?_⟩
  · have df := ((s 0 m).differentiableAt (by simp)).hasDerivAt
    have ne : deriv f 0 ≠ 0 := by
      intro eq
      let g (z : ℂ) := (up v z).val
      have sg : ContDiff ℝ ∞ g :=
        (contMDiff_coe_sphere.comp (up_smooth v)).contDiff
      have e : g ∘ f =ᶠ[𝓝 0] (fun t => (γ t).val) := by
        filter_upwards [isOpen_Ioo.mem_nhds m] with t ht
        exact congrArg Subtype.val (up_down (n t ht))
      have w := ((sg.differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt 0 df).deriv
      rw [e.deriv_eq,eq,map_zero] at w
      exact d _ m w
    rw [show derivAt R ComplexPlane f 0 = fderiv ℝ f 0 from d_self ..,
      df.hasFDerivAt.fderiv]
    exact fun x y h => smul_left_injective ℝ ne h
  unfold f
  rw [← map_map,j]
  exact i.map_nhdsWithin_eq (up_down (n 0 m)) (up_smooth v).continuous.continuousWithinAt
    (down_smooth (n 0 m)).continuousAt.continuousWithinAt

lemma projection {C : Set Sphere₂} {v : Sphere₂} (o : v ∉ C) :
    Nonempty (C ≃ₜ (down v '' C)) := by
  let f (x : C) : down v '' C := ⟨down v x,mem_image_of_mem _ x.property⟩
  have m (y : down v '' C) : up v y ∈ C := by
    obtain ⟨x,h,e⟩ := y.property
    rw [← e,up_down (show x ≠ v from fun k => o (k ▸ h))]
    exact h
  let g (y : down v '' C) : C := ⟨up v y,m y⟩
  refine ⟨{toFun := f
           invFun := g
           left_inv := fun x => Subtype.ext (up_down
             (show x.val ≠ v from fun h => o (h ▸ x.property)))
           right_inv := fun y => Subtype.ext (down_up v y)
           continuous_toFun := ?_
           continuous_invFun := ((up_smooth v).continuous.comp continuous_subtype_val).subtype_mk m}⟩
  have l : ContinuousOn (down v) C :=
    fun x hx => (down_smooth (show x ≠ v from fun e => o (e ▸ hx))).continuousAt.continuousWithinAt
  exact l.domRestrict.subtype_mk (fun x => mem_image_of_mem (down v) x.property)
end
end ShrinkArc

open OMA.S_mo_196071 ShrinkArc
open Set Function
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_196071.main := by
  intro C hj fin
  letI : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨by simp [V3]⟩
  obtain ⟨j⟩ := hj
  obtain ⟨v,n⟩ := globe_missing j
  obtain ⟨b⟩ := projection n
  have sub : singularPoints C ⊆ C := fun _ h => h.1
  obtain ⟨f,im,loc,K,cp,o⟩ := planar (fin.image (down v)) (j.trans b)
    (image_mono sub) (by
      rintro _ ⟨x,hx,rfl⟩ u
      exact project_arc n (Classical.byContradiction
        (fun k => u ⟨x,⟨hx,k⟩,rfl⟩)))
  obtain ⟨l,el,dl,il⟩ := unproject n sub f im loc (fun z h => (loc z h).inv) cp o
  obtain ⟨r,dr,ir,er⟩ := turn v
  refine ⟨l.trans r,?_,?_,?_⟩
  · change (r ∘ l) '' C = _
    rw [image_comp,el,er]
  · exact fun x hx => (dr.contMDiffAt.comp x (dl x hx)).contMDiffWithinAt
  intro y hy
  obtain ⟨x,rfl⟩ := (l.trans r).surjective y
  have n : x ∉ singularPoints C := fun h => hy ⟨x,h,rfl⟩
  have e : ContMDiffAt (𝓡 2) (𝓡 2) ∞ l.symm (r.symm (r (l x))) := by
    rw [r.symm_apply_apply]
    exact il x n
  exact (e.comp _ ir.contMDiffAt).contMDiffWithinAt
