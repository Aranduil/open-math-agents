/-
基于 humanfia/math 的 watanabe_four_dim_smale_disproof（aabc74053a8e7adbb6ae3d38fc26b7765b0aac87）。
已为本题改写证明、调整依赖并移植至本题的 Lean 与 Mathlib 版本。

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

open OMA.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere
open scoped ContDiff
noncomputable section
namespace DiskLoops

abbrev G := RelativeDiffeomorphism

/-- 取闭圆盘上各阶空间导数，赋予每个函数空间紧开拓扑。 -/
def jets (g : G) (k : ℕ) : C(Disk, Space [×k]→L[ℝ] Space) :=
  ⟨fun x => iteratedFDeriv ℝ k g.equiv (x : Space),
    (g.smooth.continuous_iteratedFDeriv (m := k)
      (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))).comp continuous_subtype_val⟩

local instance : TopologicalSpace G := TopologicalSpace.induced jets inferInstance

theorem continuous_iff_family {X : Type} [TopologicalSpace X] (f : X → G) :
    Continuous f ↔ IsContinuousFamily f := by
  refine continuous_induced_rng.trans (continuous_pi_iff.trans ?_)
  constructor
  · intro h k
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, h k⟩
  · intro h k
    exact ContinuousMap.continuous_of_continuous_uncurry _ (h k)

def e : G where
  equiv := Equiv.refl Space
  smooth := contDiff_id
  smoothInverse := contDiff_id
  fixesCollar := ⟨1/2, by norm_num, by norm_num, fun _ _ => rfl⟩

theorem extG {f g : G} (h : f.equiv = g.equiv) : f = g := by
  cases f
  cases g
  congr

def compose (f g : G) : G where
  equiv := g.equiv.trans f.equiv
  smooth := f.smooth.comp g.smooth
  smoothInverse := g.smoothInverse.comp f.smoothInverse
  fixesCollar := by
    obtain ⟨r,hr,hr',hf⟩ := f.fixesCollar
    obtain ⟨s,hs,hs',hg⟩ := g.fixesCollar
    refine ⟨max r s, hr.trans_le (le_max_left _ _), max_lt hr' hs', fun x hx => ?_⟩
    change f.equiv (g.equiv x) = x
    rw [hg x ((le_max_right _ _).trans hx), hf x ((le_max_left _ _).trans hx)]

def onDisk (g : G) (x : Disk) : Disk := by
  refine ⟨g.equiv x, ?_⟩
  obtain ⟨r, _, hr, h⟩ := g.fixesCollar
  by_contra hx
  have h' : 1 < ‖g.equiv x‖ := by simpa [Metric.mem_closedBall] using hx
  have he := g.equiv.injective (h _ (hr.trans h').le)
  exact hx (he.symm ▸ x.property)

theorem continuous_compose : Continuous (Function.uncurry compose) := by
  have h₁ := (continuous_iff_family (Prod.fst : G × G → G)).mp continuous_fst
  have h₂ := (continuous_iff_family (Prod.snd : G × G → G)).mp continuous_snd
  let ev (p : (G × G) × Disk) := onDisk p.1.2 p.2
  have hev : Continuous ev := by
    apply Continuous.subtype_mk
    exact (continuousMultilinearCurryFin0 ℝ Space Space).continuous.comp (h₂ 0)
  apply (continuous_iff_family _).mpr
  intro k
  let q (p : (G × G) × Disk) := ftaylorSeries ℝ p.1.1.equiv (ev p : Space)
  let r (p : (G × G) × Disk) := ftaylorSeries ℝ p.1.2.equiv (p.2 : Space)
  have heq : (fun p : (G × G) × Disk =>
      iteratedFDeriv ℝ k (compose p.1.1 p.1.2).equiv (p.2 : Space)) =
      fun p => (q p).taylorComp (r p) k := by
    funext p
    exact iteratedFDeriv_comp (f := ⇑p.1.2.equiv) (x := (p.2 : Space))
      p.1.1.smooth.contDiffAt p.1.2.smooth.contDiffAt (i := k)
      (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))
  refine heq.symm ▸ ?_
  unfold FormalMultilinearSeries.taylorComp
  apply continuous_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ Space Space Space
  change Continuous ((fun z => B z.1 z.2) ∘
    (fun p => (q p c.length, fun i => r p (c.partSize i))))
  apply B.continuous_uncurry_of_multilinear.comp
  exact ((h₁ c.length).comp (continuous_fst.prodMk hev)).prodMk
    (continuous_pi fun i => h₂ (c.partSize i))

def cl (p : Path e e) : FundamentalGroup G e :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

/-- 逐点复合两条以恒等映射为基点的回路。 -/
def pointMul (p q : Path e e) : Path e e :=
  (p.prod q).map continuous_compose

/-- 在两条回路的不同端点插入常值路径，得到先走 q 再走 p 的拼接。 -/
theorem cl_pointMul (p q : Path e e) : cl (pointMul p q) = cl p * cl q := by
  let m : C(G × G, G) := ⟨_, continuous_compose⟩
  have h := (Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans p)
    (Path.Homotopy.transRefl q)).map m
  rw [← Path.trans_prod_eq_prod_trans, Path.map_trans] at h
  change Path.Homotopic.Quotient.mk (pointMul p q) = Path.Homotopic.Quotient.mk (q.trans p)
  exact Path.Homotopic.Quotient.eq.mpr ⟨h.symm⟩

def pointPower (p : Path e e) : ℕ → Path e e
  | 0 => Path.refl e
  | k+1 => pointMul (pointPower p k) p

theorem power_apply (p : Path e e) (n : ℕ) (t : Interval) (x : Space) :
    (pointPower p n t).equiv x = ((p t).equiv : Space → Space)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih ((p t).equiv x)

theorem cl_power (p : Path e e) (n : ℕ) : cl (pointPower p n) = cl p ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pointPower, cl_pointMul, ih, pow_succ]

theorem contracts_iff (p : Path e e) (n : ℕ) : ContractsPower p n ↔ cl p ^ n = 1 := by
  rw [← cl_power]
  change _ ↔ Path.Homotopic.Quotient.mk (pointPower p n) =
    Path.Homotopic.Quotient.mk (Path.refl e)
  rw [Path.Homotopic.Quotient.eq]
  constructor
  · rintro ⟨H, hc, h₀, h₁, h⟩
    refine ⟨{ toFun := H
              continuous_toFun := (continuous_iff_family _).mpr hc
              map_zero_left := fun t => extG (Equiv.ext fun x =>
                (h₀ t x).trans (power_apply p n t x).symm)
              map_one_left := fun t => extG (h₁ t)
              prop' := ?_ }⟩
    intro s t ht
    change H (s, t) = pointPower p n t
    rcases ht with rfl | ht
    · rw [Path.source]; exact extG (h s).1
    · change t = 1 at ht
      subst t
      rw [Path.target]; exact extG (h s).2
  · rintro ⟨H⟩
    refine ⟨H, (continuous_iff_family _).mp H.continuous, ?_, ?_, ?_⟩
    · intro t x
      rw [H.apply_zero]
      exact power_apply p n t x
    · intro t
      rw [H.apply_one]
      rfl
    · intro s
      rw [Path.Homotopy.source H, Path.Homotopy.target H]
      exact ⟨rfl, rfl⟩

open Submission.Lib
open scoped Manifold Topology Distributions
abbrev Coll := FramedDisk.Collared 4
abbrev zeroPoint := FramedDisk.forget 4 (FramedDisk.basepoint 4)

def fromColl (p : Coll) : G where
  equiv := p.1.2.choose.toEquiv
  smooth := p.1.2.choose.contMDiff.contDiff
  smoothInverse := p.1.2.choose.symm.contMDiff.contDiff
  fixesCollar := by
    obtain ⟨r, hr, he⟩ := p.2
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hr)
    refine ⟨s, (le_max_left _ _).trans_lt hs, hs', fun x hx => ?_⟩
    change p.1.2.choose x = x
    rw [p.1.2.choose_spec x, he x (((le_max_right _ _).trans_lt hs).trans_le hx), add_zero]

lemma fromColl_apply (p : Coll) (x : Space) : (fromColl p).equiv x = x + p.1.1 x :=
  p.1.2.choose_spec x

def toColl (g : G) : Coll := by
  let r := g.fixesCollar.choose
  have hr : r < 1 := g.fixesCollar.choose_spec.2.1
  have h := g.fixesCollar.choose_spec.2.2
  let u : ContDiffMapSupportedIn Space Space ⊤ (FixedDisk.ball 4) :=
    ⟨fun x ↦ g.equiv x - x, g.smooth.sub contDiff_id, fun x hx ↦ by
      have hout : x ∉ Metric.closedBall (0 : Space) 1 := hx
      have h1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hout
      exact sub_eq_zero.mpr (h x (hr.trans h1).le)⟩
  let d : Space ≃ₘ[ℝ] Space :=
    { toEquiv := g.equiv
      contMDiff_toFun := g.smooth.contMDiff
      contMDiff_invFun := g.smoothInverse.contMDiff }
  exact ⟨⟨u, d, fun x ↦ by change g.equiv x = x + (g.equiv x - x); abel⟩,
    r,hr,fun x hx ↦ sub_eq_zero.mpr (h x hx.le)⟩

lemma toColl_fromColl (p : Coll) : toColl (fromColl p) = p := by
  refine Subtype.ext (Subtype.ext (ContDiffMapSupportedIn.ext fun x ↦ ?_))
  change (fromColl p).equiv x - x = _
  rw [fromColl_apply, add_sub_cancel_left]

lemma jet_id (k : ℕ) : Continuous (fun x : Disk => iteratedFDeriv ℝ k (id : Space → Space) x.val) :=
  ((contDiff_id : ContDiff ℝ ∞ (id : Space → Space)).continuous_iteratedFDeriv (m := k)
    (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))).comp continuous_subtype_val

lemma cont_fromColl : Continuous fromColl := by
  apply (continuous_iff_family _).mpr
  intro k
  let W := ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k
    (K := FixedDisk.ball 4) (E := Space) (F := Space)
  have hc : Continuous (fun z : Coll × Disk => W z.1.val.val z.2.val) :=
    continuous_eval.comp ((W.continuous.comp continuous_fst.subtype_val.subtype_val).prodMk
      continuous_snd.subtype_val)
  apply ((jet_id k |>.comp continuous_snd).add hc).congr
  intro z
  have h : ⇑(fromColl z.1).equiv = id + ⇑z.1.val.val := funext (fromColl_apply _)
  rw [h, iteratedFDeriv_add contDiff_id (z.1.val.val.contDiff.of_le
    (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)))]
  simp only [Function.comp_apply, Pi.add_apply, W, ContDiffMapSupportedIn.structureMapCLM_top_apply]

lemma cont_toColl : Continuous toColl := by
  refine Continuous.subtype_mk (f := fun g : G ↦ (toColl g).val) ?_ (fun g ↦ (toColl g).property)
  refine Continuous.subtype_mk (f := fun g : G ↦ (toColl g).val.val) ?_ (fun g ↦ (toColl g).val.property)
  apply (ContDiffMapSupportedIn.continuous_iff_comp _).mpr
  intro k
  let T (g : G) : C(Disk, Space [×k]→L[ℝ] Space) := jets g k - ⟨_, jet_id k⟩
  have ht : Continuous T := ((continuous_apply k).comp
    (show Continuous jets from continuous_induced_dom)).sub continuous_const
  apply continuous_iff_continuousAt.mpr
  intro g
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(Metric.tendsto_nhds (u := T) (a := T g) (f := 𝓝 g)).mp (ht.tendsto g) ε hε] with p hp
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le dist_nonneg).mpr ?_) hp
  intro x
  simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
  by_cases hx : x ∈ FixedDisk.ball 4
  · have h (q : G) : iteratedFDeriv ℝ k (toColl q).1.1 x = T q ⟨x,hx⟩ := by
      change iteratedFDeriv ℝ k (⇑q.equiv - id) x = _
      rw [iteratedFDeriv_sub (q.smooth.of_le
        (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))) contDiff_id]
      rfl
    rw [h, h]
    exact ContinuousMap.dist_apply_le_dist _
  · rw [((toColl p).1.1).iteratedFDeriv_zero_on_compl (i := k) hx,
        ((toColl g).1.1).iteratedFDeriv_zero_on_compl (i := k) hx, dist_self]
    exact dist_nonneg

lemma bridge (a : FundamentalGroup Coll zeroPoint) :
    ∃ f : Interval → G, IsContinuousFamily f ∧
      (f 0).equiv = Equiv.refl Space ∧ (f 1).equiv = Equiv.refl Space ∧
      ∀ n : ℕ, ContractsPower f n → a ^ n = 1 := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (.mk p) = a at hp
  subst a
  have hz : fromColl zeroPoint = e :=
    extG (Equiv.ext fun x => (fromColl_apply zeroPoint x).trans (add_zero x))
  have ht : toColl e = zeroPoint := hz ▸ toColl_fromColl zeroPoint
  let q := (p.map cont_fromColl).cast hz.symm hz.symm
  refine ⟨q, (continuous_iff_family _).mp q.continuous,
    congrArg RelativeDiffeomorphism.equiv q.source,
    congrArg RelativeDiffeomorphism.equiv q.target, ?_⟩
  intro n hn
  let u := FundamentalGroup.mapOfEq (x := e) (y := zeroPoint) (⟨toColl,cont_toColl⟩ : C(G,Coll)) ht
  have hu : u (cl q) = FundamentalGroup.fromPath (.mk p) := by
    unfold u
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk ((q.map cont_toColl).cast ht.symm ht.symm) = Path.Homotopic.Quotient.mk p
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext fun t => toColl_fromColl (p t))
  rw [← hu, ← map_pow, (contracts_iff q n).mp hn, map_one]
end DiskLoops

end
theorem OMA.solution : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2.H4 := DiskLoops.bridge
