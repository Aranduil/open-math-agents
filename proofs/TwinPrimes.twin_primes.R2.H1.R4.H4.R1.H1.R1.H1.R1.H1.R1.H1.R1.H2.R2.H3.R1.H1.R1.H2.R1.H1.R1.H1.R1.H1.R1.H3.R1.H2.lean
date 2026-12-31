import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace PriceExceptional191
theorem common_harmonic_sum_le (S : ℕ) :
    (∑ h ∈ Icc 1 S, 1/(h:ℝ)) ≤ 1+Real.log S := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
theorem fullLevelHarmonic_le {x a c : ℝ} (hx : 1 < x) (hc : 1 ≤ c)
    (ha : a ≤ 1) (n : ℕ) (hn : (n : ℝ) ≤ c*x^a) :
    (∑ d ∈ Icc 1 n, 1/(d : ℝ)) ≤ (1+Real.log c)*(1+Real.log x) := by
  by_cases hn₀ : n = 0
  · simp [hn₀]
    exact mul_nonneg (by linarith [Real.log_nonneg hc]) (by linarith [Real.log_nonneg hx.le])
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hn₁ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hlog := Real.log_le_log hn₁ hn
  rw [Real.log_mul hc₀.ne' (Real.rpow_pos_of_pos hx₀ _).ne',Real.log_rpow hx₀] at hlog
  have hra : Real.log x*a ≤ Real.log x := mul_le_of_le_one_right (Real.log_nonneg hx.le) ha
  have hxy := mul_nonneg (Real.log_nonneg hc) (Real.log_nonneg hx.le)
  apply (common_harmonic_sum_le n).trans
  nlinarith only [hlog,hra,hxy]
theorem price191 :
  ∀ κ A B:ℝ,0<κ→0<A→0<B→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ v r s:ℝ,1<x→v≤1 → r≤1→∀ W:ℝ,∀ m:ℕ,(m:ℝ)≤B*x^(κ/100)→
  let M:=x^(1-v);
  (∑ g∈Icc 1 ⌊x^r⌋₊,∑ L∈Icc 1 ⌊2*x^v⌋₊,
  4*((24*M*(x^v)^2/(x^s*((g:ℝ)*sqrt g)*L))*W^2*sqrt ((m:ℝ)*A*x^(-κ/2))))≤
  C*W^2*x^(1+v-s-κ/100) := by
  intro κ A B hκ hA hB
  let e := κ/100
  have he : 0 < e := by dsimp only [e]; positivity
  let K : ℝ := 4
  have hK : 0<K := by norm_num [K]
  have heLog := (isLittleO_log_rpow_rpow_atTop (2:ℝ) he).bound (show (0:ℝ)<1 by norm_num)
  refine ⟨96*(1+Real.log 2)*K*Real.sqrt (A*B),by positivity,?_⟩
  filter_upwards [heLog,tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with x hLog hl
  intro v r s hx hv hr W m hm M
  let P := 96*M*(x^v)^2/(x^s)*W^2*Real.sqrt (A*B)*x^(-2*e)
  have hx₀ := zero_lt_one.trans hx
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hxlog₁ : 0 ≤ 1+Real.log x := by linarith
  have hlog₂₁ : 0 ≤ 1+Real.log 2 := by linarith
  have hSqrt : Real.sqrt ((m : ℝ)*A*x^(-κ/2)) ≤ Real.sqrt (A*B)*x^(-2*e) := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt (by positivity),pow_two (x^(-2*e)),← Real.rpow_add hx₀]
    calc
      _ ≤ (B*x^e)*A*x^(-κ/2) := by gcongr
      _ = A*B*x^(e+(-κ/2)) := by rw [Real.rpow_add hx₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le
        (by dsimp only [e]; linarith)) (by positivity)
  have hg (g L : ℕ) (hg : g ∈ Icc 1 ⌊x^r⌋₊) (hL : L ∈ Icc 1 ⌊2*x^v⌋₊) :
      4*((24*M*(x^v)^2/(x^s*((g : ℝ)*Real.sqrt g)*L))*W^2*
          Real.sqrt ((m : ℝ)*A*x^(-κ/2))) ≤
        P*(1/(g : ℝ))*(1/(L : ℝ)) := by
    have hgp : 0 < (g : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hg).1
    have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hL).1
    have hg₁ : (1 : ℝ) ≤ g := by exact_mod_cast (mem_Icc.mp hg).1
    have hsg : 1 ≤ Real.sqrt (g : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg₁
    calc
      _ ≤ 4*((24*M*(x^v)^2/(x^s*(g : ℝ)*L))*W^2*
        (Real.sqrt (A*B)*x^(-2*e))) := by gcongr; exact le_mul_of_one_le_right hgp.le hsg
      _ = _ := by dsimp only [P]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hGr : (∑ g ∈ Icc 1 ⌊x^r⌋₊, 1/(g : ℝ)) ≤ 1+Real.log x := by
    simpa only [one_mul,Real.log_one,add_zero] using fullLevelHarmonic_le hx (c := 1)
      le_rfl hr ⌊x^r⌋₊ (by simpa only [one_mul] using Nat.floor_le (show 0 ≤ x^r by positivity))
  have hLv : (∑ L ∈ Icc 1 ⌊2*x^v⌋₊, 1/(L : ℝ)) ≤ (1+Real.log 2)*(1+Real.log x) :=
    fullLevelHarmonic_le hx (c := 2) (by norm_num) hv ⌊2*x^v⌋₊ (Nat.floor_le (by positivity))
  have hl2 : (Real.log x)^2 ≤ x^e := by
    simpa only [one_mul,Real.norm_eq_abs,Real.rpow_two,
      abs_of_nonneg (sq_nonneg (Real.log x)),abs_of_nonneg (Real.rpow_nonneg hx₀.le _)] using hLog
  have hlog : (1+Real.log x)^2 ≤ K*x^e := calc
    _ ≤ (2*Real.log x)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = K*(Real.log x)^2 := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl2 hK.le
  calc
    _ ≤ ∑ g ∈ Icc 1 ⌊x^r⌋₊, ∑ L ∈ Icc 1 ⌊2*x^v⌋₊, P*(1/(g : ℝ))*(1/(L : ℝ)) := by
      exact sum_le_sum fun g hg₀ => sum_le_sum fun L hL => hg g L hg₀ hL
    _ = P*((∑ g ∈ Icc 1 ⌊x^r⌋₊, 1/(g : ℝ))*(∑ L ∈ Icc 1 ⌊2*x^v⌋₊, 1/(L : ℝ))) := by
      simp only [← sum_mul,← mul_sum,mul_assoc]
    _ ≤ P*((1+Real.log x)*((1+Real.log 2)*(1+Real.log x))) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul hGr hLv (sum_nonneg fun _ _ => by positivity)
        hxlog₁) (by dsimp only [P]; positivity)
    _ = P*(1+Real.log 2)*(1+Real.log x)^2 := by ring
    _ ≤ P*(1+Real.log 2)*(K*x^e) := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (by dsimp only [P]; positivity) hlog₂₁)
    _ = _ := by
      dsimp only [P,M,e]
      have heq : 1+v-s-κ/100 = (1-v)+v+v-s+(-2*(κ/100))+κ/100 := by ring
      rw [heq]
      simp only [Real.rpow_add hx₀,Real.rpow_sub hx₀,pow_two]
      ring

end PriceExceptional191
end

/-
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

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := PriceExceptional191.price191
