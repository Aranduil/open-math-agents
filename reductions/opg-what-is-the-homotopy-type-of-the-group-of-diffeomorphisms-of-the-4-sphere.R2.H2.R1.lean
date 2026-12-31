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

namespace OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2_H2_R1
open OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2
open Set Filter Metric MeasureTheory
open scoped ContDiff unitInterval ComplexConjugate Topology
set_option maxRecDepth 1700 in
set_option maxHeartbeats 2600000 in
theorem movingRadii : ∃ S : Set ℝ, S = {r : ℝ |
    let V := WithLp 2 (ℂ × ℝ)
    let Page := ℝ × V
    let bump : ContDiffBump (0 : ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
    let wide : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
    let denom (z : ℂ) := ‖z‖^2 + (bump z)^2
    let scale (z : ℂ) := 2 * bump z / denom z
    let horiz (z : ℂ) := scale z • z
    let height (z : ℂ) := (‖z‖^2 - (bump z)^2) / denom z
    let left (w : ℂ) := w+3
    let right (w : ℂ) := -conj (w-3)
    let offset (w : ℂ) := (2*Real.pi)*wide (w-3)
    let cover (w : ℂ) : ℂ × ℝ :=
      ((offset w : ℂ) + horiz (left w) + horiz (right w), height (left w) + height (right w)-1)
    let project (q : ℂ × ℝ) : V := WithLp.toLp 2 (Complex.exp (q.1*Complex.I),q.2)
    let surface (w : ℂ) : V := project (cover w)
    let mark : V := WithLp.toLp 2 (1,1)
    let peg : V := WithLp.toLp 2 (1,0)
    let unshifted (w : ℂ) : V :=
      project (horiz (left w)+horiz (right w), height (left w)+height (right w)-1)
    let eraseWhisker (z : ℝ × ℂ) : V := (1-z.1) • surface z.2 + z.1 • unshifted z.2
    let foldReal (x : ℝ) := (2*Real.smoothTransition ((x+1)/2)-1)*x
    let fold (w : ℂ) : ℂ := ⟨foldReal w.re,w.im⟩
    let erasePair (p : ℝ × ℂ) : V := unshifted (fold p.2 + ((8*p.1 : ℝ):ℂ))
    let erasePeg (p : ℝ × ℂ) : V := project ((1-p.1) • cover p.2 + p.1 • ((0,1) : ℂ × ℝ))
    let eraseTunnel (p : ℝ × ℂ) : V :=
      eraseWhisker (Real.smoothTransition (3*p.1),p.2) +
        (erasePair (Real.smoothTransition (3*p.1-2),p.2) - unshifted p.2)
    let coordinate (p : ℝ × ℝ) : ℂ :=
      ((16*p.1-8 : ℝ) : ℂ) + ((16*p.2-8 : ℝ) : ℂ)*Complex.I
    let Q := (ℝ × ℝ) × ℝ
    let fillingTrack (b : Bool) (q : Q) : V := (if b then eraseTunnel else erasePeg)
      (q.1.1,coordinate (q.1.2,q.2))
    let Params := ℝ × Q
    let centers (z : Params) : V :=
      (1 - z.1) • fillingTrack false z.2 + z.1 • fillingTrack true z.2
    let slab (R : ℝ) : Set Page := Icc 0 1 ×ˢ closedBall 0 R
    let Local (n : ℕ) := Fin n → ℝ
    let Plane := EuclideanSpace ℝ (Fin 2)
    let Space := EuclideanSpace ℝ (Fin 3)
    let pagePoint (x : Local 4) : Page :=
      (x 3, WithLp.toLp 2 ((⟨x 0,x 1⟩ : ℂ),x 2))
    let circle (z : ℂ) : Plane := NormedSpace.normalize (WithLp.toLp 2 ![z.re,z.im])
    let sphere (v : V) : Space := NormedSpace.normalize (WithLp.toLp 2 ![v.fst.re,v.fst.im,v.snd])
    let circleRow (u : Plane) : Plane →L[ℝ] ℝ :=
      (2*Real.pi)⁻¹ • (u 0 • EuclideanSpace.proj 1 - u 1 • EuclideanSpace.proj 0)
    let sphereRows (v : Space) : Fin 2 → Space →L[ℝ] ℝ :=
      let e := fun i : Fin 3 ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
      if v 0 ≠ 0 then ![e 1 - (v 1/v 0) • e 0, (4*Real.pi)⁻¹ • (v 0 • e 2 - v 2 • e 0)]
      else if v 1 ≠ 0 then ![e 2 - (v 2/v 1) • e 1, (4*Real.pi)⁻¹ • (v 1 • e 0)]
      else ![e 0, (4*Real.pi)⁻¹ • (v 2 • e 1)]
    let pullCircle {n : ℕ} (c : Local n → Plane) (x : Local n) : Local n →L[ℝ] ℝ :=
      (circleRow (c x)).comp (fderiv ℝ c x)
    let pullSphere {n : ℕ} (s : Local n → Space) (x : Local n) (i : Fin 2) : Local n →L[ℝ] ℝ :=
      (sphereRows (s x) i).comp (fderiv ℝ s x)
    let rowDet {n : ℕ} (rows : Fin n → Local n →L[ℝ] ℝ) : ℝ :=
      (Matrix.of (fun i j ↦ rows i (Pi.basisFun ℝ (Fin n) j))).det
    ∃ (R : ℝ) (move : Params → Equiv.Perm V),
    (0 < r) ∧
    (r ≤ 1/8) ∧
    (2+r < R) ∧
    (ContDiff ℝ ∞ (fun z : Params × V ↦ move z.1 z.2)) ∧
    (ContDiff ℝ ∞ (fun z : Params × V ↦ (move z.1).symm z.2)) ∧
    (∀ b s t, move (b,(0,s),t) = move (0,(0,s),t)) ∧
    (∀ b s t, move (b,(1,s),t) = Equiv.refl V) ∧
    (∀ b u s, move (b,(u,s),0) = Equiv.refl V) ∧
    (∀ b u s t, s ≤ 1/8 ∨ 7/8 ≤ s → move (b,(u,s),t) = Equiv.refl V) ∧
    (∀ (b u s t : I) v, ‖v‖ ≤ r →
        move (b,(u,s),t) (mark+v) = centers (b,(u,s),t) + v) ∧
    (∀ (b u s t : I) x, R-r ≤ ‖x‖ → move (b,(u,s),t) x = x) ∧
    (∀ (u s t : I) x, ‖x.fst‖ ≤ 2*r → move (0,(u,s),t) x = x) ∧
    (∀ (u s t : I) x, ‖x-peg‖ ≤ 2*r → move (1,(u,s),t) x = x) ∧
    ∀ (m p : Page → ℝ), ContDiff ℝ ∞ m → ContDiff ℝ ∞ p → HasCompactSupport m → HasCompactSupport p →
      (∀ z, m z = 0 ∨ p z = 0) →
      (∀ z ∈ slab R, ‖z.2-mark‖ ≤ r/2 → (fun y ↦ (m y,p y)) =ᶠ[𝓝 z] fun _ ↦ ((1,0) : ℝ × ℝ)) →
      (∀ z ∈ slab R, ‖z.2-peg‖ ≤ r → (fun y ↦ (m y,p y)) =ᶠ[𝓝 z] fun _ ↦ ((0,1) : ℝ × ℝ)) →
      (∀ z ∈ slab R, ‖z.2.fst‖ ≤ r → (fun y ↦ (m y,p y)) =ᶠ[𝓝 z] fun _ ↦ ((0,0) : ℝ × ℝ)) →
      let body := {z : Page | z ∈ slab R ∧ r/2 ≤ ‖z.2-mark‖ ∧ r ≤ ‖z.2-peg‖ ∧ r ≤ ‖z.2.fst‖}
      let pos (t : ℝ) (x : Page) (c : ℝ × ℝ) : V :=
        let w := (1 - (1-m x)*(1-c.1), 1 - (1-p x)*(1-c.2))
        let u := (1-Real.smoothTransition t) * Real.smoothTransition (2*w.1)
        let v := Real.smoothTransition t + (1-Real.smoothTransition t) * Real.smoothTransition (2*w.1-1)
        move (Real.smoothTransition w.2,(u,x.1),v) x.2
      let density (x : Local 5) : ℝ :=
        let point := fun c (y : Local 5) ↦ pos (y 0) (pagePoint (Fin.tail y)) c
        let a := pullCircle (fun y ↦ circle (point (0,0) y).fst) x
        let b := pullSphere (fun y ↦ sphere (point (0,1) y - peg)) x
        let v := pullSphere (fun y ↦ sphere (point (1,0) y - mark)) x
        rowDet ![a,b 0,b 1,v 0,v 1]
      (∫ x in {y : Local 5 | y 0 ∈ Icc 0 1 ∧ pagePoint (Fin.tail y) ∈ body}, density x) ≠ 0} := ⟨_,rfl⟩
set_option maxRecDepth 1700 in
def H1 : Prop := (Classical.choose movingRadii).Nonempty

set_option maxRecDepth 1700 in
def H2 : Prop :=
  (Classical.choose movingRadii).Nonempty → ∃ r ∈ Classical.choose torusPeriods, r ≠ 0

set_option maxRecDepth 1700 in
theorem main : H1 → H2 → OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2.H2 := fun a b ↦ b a
end OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2_H2_R1
