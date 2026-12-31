import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Power bounds for the auxiliary divisor costs.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

/- Derived from the exact old #233 divisor and growth proof, with no ancestor aliases. -/
namespace TailBalancedFineUnits
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Filter Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators

private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega

private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]

private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]

private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

/-- The ordinary divisor count has an arbitrarily small positive-power
envelope. Only primes below the fixed cutoff contribute a constant. -/
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]

theorem eventually_log_pow_le (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (log x)^A ≤ x^η := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) hη).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hm hx
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul] using hm

theorem small_divisors {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^2 →
      (m.divisors.card:ℝ) ≤ x^a := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower (show 0 < a/4 by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < a/2 by positivity)).eventually_ge_atTop C] with x hx hc
  intro m hm hm'
  have hx₀ := zero_lt_one.trans hx
  have hh := hτ m hm
  rw [fouvryTau_two] at hh
  refine hh.trans ((mul_le_mul hc (rpow_le_rpow (Nat.cast_nonneg _) hm'
    (show 0 ≤ a/4 by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_two x,← rpow_mul hx₀.le,← rpow_add hx₀,show a/2+2*(a/4) = a by ring]

theorem checkedA3 :
  ∀ᶠ x:ℝ in atTop,18≤x∧4096≤x^(1/32000000000:ℝ)∧
  1+log (x^8)≤x^(1/32000000000:ℝ)∧
  ∀ n:ℕ,0<n→(n:ℝ)≤x^2→(n.divisors.card:ℝ)≤x^(1/32000000000:ℝ) := by
  have hp : (0:ℝ) < 1/32000000000 := by norm_num
  filter_upwards [eventually_ge_atTop (18:ℝ),
    (tendsto_rpow_atTop hp).eventually_ge_atTop 4096,
    tendsto_log_atTop.eventually_ge_atTop 9,eventually_log_pow_le 2 hp,small_divisors hp]
    with x hx he hl hg hd
  refine ⟨hx,he,?_,hd⟩
  rw [log_pow]
  push_cast
  exact le_trans (by nlinarith only [hl] : 1+8*log x ≤ (log x)^2) hg

end
end TailBalancedFineUnits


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

/-!
Bound the mixed Fourier sum on one fine block.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1MixedFourierLeaf

namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q:ℕ) [NeZero q] (d:ℤ) (u:ZMod q):ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d:ZMod q) * u⁻¹) else 0
def reciprocalInterval (q:ℕ) [NeZero q] (d:ℤ) (X Y:ℝ):ℂ :=
  ∑ c ∈ Ioc ⌊X⌋ ⌊Y⌋,reciprocalPhase q d (c:ZMod q)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

/-- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

/-- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n

/-- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]

/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]

/-- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp

private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)


/-- Reciprocal divisor means at a real endpoint. -/
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

/-- A global totient-weighted divisor mean, with no order-dependent
implicit constant. -/
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx


private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring

/-- The global mean has logarithm exponent exactly one less than the order. -/
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)

/-- Real-endpoint form, uniform in `x`, with the order kept explicit. -/
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))

/-- Every fixed integral moment has a global logarithmic bound. -/
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx

/-- Unrestricted second moment with logarithm exponent `k² - 1`. -/
theorem sum_fouvryTau_sq_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2) ≤
      x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ 2) n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast fouvryTau_sq_le k n
    _ ≤ _ := sum_fouvryTau_le_real (by nlinarith) hx

/-- The coefficient square sum required by dispersion, for arbitrary finite
support and signed coefficients dominated by the actual divisor function. -/
theorem sum_alpha_sq_le_fouvryTau {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊x⌋₊) (α : ℕ → ℝ)
    (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ S, (fouvryTau k n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (α n)) (hα n hn) 2
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_fouvryTau_sq_le_real hk hx

/-- Direct dyadic alpha payment; the constant is independent of the scale,
the finite support, and the coefficients. -/
theorem sum_alpha_sq_dyadic_le {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * M)
    (α : ℕ → ℝ) (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ 2 * M * (1 + Real.log (2 * M)) ^ (k ^ 2 - 1) := by
  apply sum_alpha_sq_le_fouvryTau hk (by linarith : 1 ≤ 2 * M) S _ α hα
  intro n hn
  have h := hS n hn
  apply mem_Ioc.mpr
  constructor
  · have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  · exact Nat.le_floor h.2

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump:ContDiffBump (3 / 2:ℝ) where
  rIn:=1 / 2
  rOut:=1
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
def dyadicCutoff (x:ℝ):ℝ:=dyadicBump x
theorem dyadicCutoff_contDiff:ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_hasCompactSupport:HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def dyadicCutoffSchwartz:𝓢(ℝ,ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g:=Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
theorem dyadicCutoffSchwartz_apply (x:ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x:ℂ):=rfl
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffPoissonRemainder (t x:ℝ) (h:ℤ):ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x:UnitAddCircle)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
def WCompatible (q r n₁ n₂:ℕ):Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
instance wCompatibleDecidable (q r n₁ n₂:ℕ):Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
def productCRTResidue (q r n₁ n₂:ℕ) (a:ℤ):ℤ :=
  if h:WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂:ℕ} (a:ℤ)
    (hc:WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m:ℤ,(Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a):=by
  simpa only [productCRTResidue,dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
def wPoissonFrequency (M:ℝ) (a:ℤ) (q r n₁ n₂:ℕ) (h:ℤ):ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a:ℝ) / (q.lcm r)) h
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def wPhaseInverse (n m:ℕ):ℤ:=n.gcdA m
theorem wPhaseInverse_spec {n m:ℕ} (h:n.Coprime m) :
    Int.ModEq m ((n:ℤ) * wPhaseInverse n m) 1:=by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb:=Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one,Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith
theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1BTypeIIIDivisorSubpower -/
section
/-! Uniform positive-power envelopes for the actual ordered divisor
function and for the original marked coefficient labels. -/

open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

namespace H1Tail.TypeIII

private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega

private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]

private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]

private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

/-- The ordinary divisor count has an arbitrarily small positive-power
envelope. Only primes below the fixed cutoff contribute a constant. -/
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]

private theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k := by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d : ℕ) (hd : d ∈ n.divisors) : fouvryTau 2 d ≤ fouvryTau 2 n := by
      rw [fouvryTau_two, fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd), hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors, (fouvryTau 2 n)^k := by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k := by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two, pow_succ, mul_comm]

/-- The fixed-order ordered divisor function has a uniform subpower bound. -/
theorem fouvryTau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hτ : fouvryTau 0 n ≤ 1 := by
      rw [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n : ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ : ℝ := δ/((k : ℝ)+1)
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hρk : ρ*(k : ℝ) ≤ δ := by
      change (δ/((k : ℝ)+1))*(k : ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n : ℝ)^k := by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n : ℝ)^ρ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n : ℝ)^(ρ*(k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hn₀, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)

/-- Any real positive power of a fixed ordered divisor function
is bounded by any prescribed positive power of its integer argument. -/
theorem fouvryTau_rpow_subpower (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A, Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n : ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hA.ne']

theorem divisors_card_rpow_subpower {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ)^A ≤ C*(n : ℝ)^ε := by
  simpa only [fouvryTau_two] using fouvryTau_rpow_subpower 2 hA hε
end H1Tail.TypeIII
end
end

/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def κ:ℝ:=1/2000000
theorem κ_pos:0 < κ:=by norm_num [κ]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuEdgeBV -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Tail.Uniform
def edge:ℝ:=2/5-1/100000000
end H1Tail.Uniform
end
end
/- H1WuTwoProfile -/
section
noncomputable section
open Filter Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def slack:ℝ:=κ/10
def gap:ℝ:=2*(slack/100)
structure Profile (t v L:ℝ):Prop where
  lo:1/3 ≤ t
  hi:t ≤ Uniform.edge
  short:t+19*κ/1000 ≤ v
  half:v ≤ 1/2
  pos:0 ≤ L
  inner:L ≤ (2-t)/3-κ-v+gap
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCutoff -/
section
noncomputable section
open Finset Real Filter BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail
def chenCut (M P:ℝ) (D:ℕ):ℕ:=⌊P*(D:ℝ)/M⌋₊
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchRowMass -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
def chenOuter (Q:ℝ):=(Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime 2 q)
end H1Tail
end
end
/- H1WuEqualSpacing -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem spaced_card {V:Finset ℕ} {A L D:ℕ} (hD:0 < D)
    (hV : ∀ k ∈ V,A ≤ k ∧ k ≤ A+L)
    (hp : ∀ k ∈ V, ∀ j ∈ V,k ≤ j → D ∣ j-k) :
    (V.card:ℝ) ≤ (L:ℝ)/D+1:=by
  let f (k:ℕ):=(k-A)/D
  have he (k:ℕ) (hk:k ∈ V) (j:ℕ) (hj:j ∈ V) (hkj:k ≤ j)
      (hf:f k = f j):k = j:=by
    have h₁:=(hV _ hk).1
    have h₂:=(hV _ hj).1
    have h:k-A ≡ j-A [MOD D]:=by
      apply (Nat.modEq_iff_dvd' (Nat.sub_le_sub_right hkj A)).mpr
      rw [show j-A-(k-A) = j-k by omega]
      exact hp k hk j hj hkj
    have hm:(k-A)%D+D*((k-A)/D) = (j-A)%D+D*((j-A)/D):=by
      rw [show (k-A)%D = (j-A)%D from h,show (k-A)/D = (j-A)/D from hf]
    rw [Nat.mod_add_div,Nat.mod_add_div] at hm
    omega
  have hi:Set.InjOn f V:=by
    intro k hk j hj hf
    rcases le_total k j with h|h
    · exact he _ hk _ hj h hf
    · exact (he _ hj _ hk h hf.symm).symm
  have hsub:V.image f ⊆ range (L/D+1):=by
    intro i hi
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
    have hk':=hV k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega:k-A ≤ L)))
  have hcard:V.card ≤ L/D+1:=(card_image_iff.mpr hi).symm.trans_le
    ((card_le_card hsub).trans_eq (card_range _))
  have hdiv:((L/D:ℕ):ℝ) ≤ (L:ℝ)/D:=by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hD)).mpr
    exact_mod_cast Nat.div_mul_le_self L D
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; gcongr)
theorem block_interval {L:ℕ} (hL:0 < L) (n k:ℕ) (h:n/L = k/L) :
    L*(n/L) ≤ k ∧ k ≤ L*(n/L)+L:=by
  rw [h]
  have:=Nat.mod_lt k hL
  have:=Nat.mod_add_div k L
  omega
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideFold -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1Head.Pascadi H1AWu
def pad:ℝ:=gap/2
theorem pad_range:0 < pad ∧ pad < 1/8:=by norm_num [pad,gap,slack,κ]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCost -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem card_scale {S:Finset ℕ} {Z:ℝ} (hZ:0 ≤ Z)
    (hS : ∀ m ∈ S,0 < m ∧ (m:ℝ) ≤ Z):(S.card:ℝ) ≤ Z:=by
  have hsub:S ⊆ Icc 1 ⌊Z⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs:S.card ≤ ⌊Z⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)
theorem harmonic_inner {x : ℝ} (hx : 1 < x) (hl : 1 ≤ log x)
    {U : Finset ℕ} {g : ℕ → ℝ} (hU : ∀ r ∈ U, 0 < r ∧ (r:ℝ) ≤ x)
    (hg : ∀ r ∈ U, |g r| ≤ 1) :
    |∑ r ∈ U, g r/(r:ℝ)| ≤ 2*log x := by
  have hX : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
  have hX' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hX
  have hs : U ⊆ Icc 1 ⌊x⌋₊ := fun r hr => mem_Icc.mpr ⟨(hU r hr).1,Nat.le_floor (hU r hr).2⟩
  calc
    _ ≤ ∑ r ∈ U, 1/(r:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      exact div_le_div_of_nonneg_right (hg _ hr) (Nat.cast_nonneg _)
    _ ≤ ∑ r ∈ Icc 1 ⌊x⌋₊, 1/(r:ℝ) := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ 1+log ⌊x⌋₊ := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log _
    _ ≤ _ := by linarith only [hl,log_le_log (zero_lt_one.trans_le hX') (Nat.floor_le (zero_lt_one.trans hx).le)]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchShift -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
def chenShiftWindow (M P:ℝ) (a:ℤ) (d e n k:ℕ):ℝ :=
  let H:=chenCut M P (d.lcm e)
  if WCompatible d e n k then
    (∑ h ∈ Icc (-(H:ℤ)) H,wPoissonFrequency M a d e n k h).re else 0
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchFree -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
def chenFreeGate (L r s n k:ℕ):Prop :=
  n/L = k/L ∧ n.Coprime k ∧ r.Coprime s ∧
    n.Coprime r ∧ k.Coprime s
def chenFreeSum (B S:Finset ℕ) (v g:ℕ → ℝ) (Q:ℝ) (L:ℕ)
    (F:ℕ → ℕ → ℕ → ℕ → ℕ → ℝ):ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S,
    ∑ k ∈ B, ∑ s ∈ S,
      if chenFreeGate L r s n k then (q:ℝ)*(v n*v k)*(g r*g s)*F q r s n k else 0
end H1Tail
end
end
/- H1WuEqualContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem eventually_log_pow_le (A:ℕ) {η:ℝ} (hη:0 < η) :
    ∀ᶠ x:ℝ in atTop,(log x)^A ≤ x^η:=by
  have h:=(isLittleO_log_rpow_rpow_atTop (A:ℝ) hη).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hm hx
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul] using hm
theorem Profile.inner_le_one {t ν L:ℝ} (p:Profile t ν L):L ≤ 1:=by
  have h:=p.inner
  unfold gap slack at h
  linarith only [h,p.lo,p.short,κ_pos]
theorem Profile.scales {t ν L x:ℝ} (p:Profile t ν L) (hx:1 < x) :
    1 ≤ x^(ν-pad) ∧ x^(ν-pad) ≤ x^ν ∧ x^ν ≤ x ∧ 1 ≤ x^(1-ν) ∧ x^L ≤ x ∧
    x^(1-ν)*x^ν = x:=by
  refine ⟨one_le_rpow hx.le (by linarith only [p.lo,p.short,κ_pos,pad_range.2]),
    rpow_le_rpow_of_exponent_le hx.le (sub_le_self _ pad_range.1.le),?_,
    one_le_rpow hx.le (by linarith only [p.half]),?_,?_⟩
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
      (show ν ≤ 1 by linarith only [p.half])
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le p.inner_le_one
  · rw [← rpow_add (zero_lt_one.trans hx),sub_add_cancel,rpow_one]
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {M P Q : ℝ} {d e q r s n k : ℕ}
theorem shift_window_incompatible (hd:q ∣ d) (he:q ∣ e)
    (h : ¬WCompatible q q n k) (M P:ℝ) (a:ℤ) :
    chenShiftWindow M P a d e n k = 0:=by
  have hh : ¬WCompatible d e n k:=by
    intro hw
    apply h
    refine ⟨hw.1.of_dvd_right hd,hw.2.1.of_dvd_right he,?_⟩
    rw [Nat.gcd_self]
    exact hw.2.2.of_dvd (Nat.dvd_gcd hd he)
  simp only [chenShiftWindow,if_neg hh]
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open MeasureTheory
open scoped FourierTransform
variable {M P x ν t L : ℝ} {q r s n k l : ℕ}
theorem pair_compatible (hw:WCompatible q q n k) (hrs:r.Coprime s)
    (hnr:n.Coprime r) (hks:k.Coprime s) :
    WCompatible (q*r) (q*s) n k:=by
  refine ⟨hw.1.mul_right hnr,hw.2.1.mul_right hks,?_⟩
  simpa only [Nat.gcd_mul_left,hrs.gcd_eq_one,mul_one,Nat.gcd_self] using
    (show Nat.ModEq (q.gcd q) n k from hw.2.2)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {q r s d e n k l : ℕ} {M P Q : ℝ}
def progressionWindow (M P:ℝ) (d n:ℕ):ℝ :=
  let H:=chenCut M P d
  (∑ h ∈ Icc (-(H:ℤ)) H,dyadicCutoffPoissonRemainder (M/d)
    (((-2*wPhaseInverse n d:ℤ):ℝ)/d) h).re
theorem mixed_window (hq:0 < q) (hr:0 < r) (hn:n.Coprime r)
    (M P:ℝ) (k:ℕ) :
    chenShiftWindow M P (-2) (q*r) q n k =
      if WCompatible q q n k then progressionWindow M P (q*r) n else 0:=by
  by_cases hw:WCompatible q q n k
  swap
  · rw [if_neg hw,shift_window_incompatible (dvd_mul_right q r) (dvd_refl q) hw]
  have hc:=pair_compatible hw (Nat.coprime_one_right r) hn (Nat.coprime_one_right k)
  rw [mul_one] at hc
  have hqr:=Nat.mul_pos hq hr
  let u := -2*wPhaseInverse n (q*r)
  have h₁:Int.ModEq (q*r:ℕ) (u*n) (-2):=by
    have h:=(wPhaseInverse_spec hc.1).mul_left (-2)
    unfold u
    rw [mul_assoc,mul_comm (wPhaseInverse _ _)]
    simpa only [mul_one] using h
  have he:=hw.2.2
  rw [Nat.gcd_self] at he
  have h₂:Int.ModEq q (u*k) (-2):=by
    have hm:=(Int.natCast_modEq_iff.mpr he.symm).mul_left u
    exact hm.trans (h₁.of_dvd (by exact_mod_cast dvd_mul_right q r))
  have hm:=((productCRTResidue_spec (-2) hc).2.2 u).mp ⟨h₁,h₂⟩
  have hl:(q*r).lcm q = q*r:=Nat.lcm_eq_left (dvd_mul_right _ _)
  rw [hl] at hm
  have hp:=wPhase_circle_eq_of_modEq hqr hm.symm
  simp only [chenShiftWindow,if_pos hc,if_pos hw,wPoissonFrequency,
    dyadicCutoffPoissonRemainder,hl,hp,progressionWindow,u]
def mixedMass (S:Finset ℕ) (g:ℕ → ℝ) (r k:ℕ) :=
  ∑ s ∈ S,if (r*k).Coprime s then g s/(s:ℝ) else 0
def mixedAxis (B S:Finset ℕ) (v g:ℕ → ℝ) (M Q P:ℝ) (l:ℕ) :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S,
    if n.Coprime r then
      (q:ℝ)*v n*g r*progressionWindow M P (q*r) n *
        ∑ k ∈ B,if n/l = k/l ∧ n.Coprime k ∧ WCompatible q q n k then
          v k*mixedMass S g r k else 0
    else 0
theorem mixed_factor (B S:Finset ℕ) (v g:ℕ → ℝ) (M Q P:ℝ) (l:ℕ)
    (hS : ∀ r ∈ S,0 < r) :
    chenFreeSum B S v g Q l (fun q r s n k =>
      1/(s:ℝ)*chenShiftWindow M P (-2) (q*r) q n k) =
    mixedAxis B S v g M Q P l:=by
  unfold chenFreeSum mixedAxis
  refine sum_congr rfl fun q hq => sum_congr rfl fun n _ => sum_congr rfl fun r hr => ?_
  by_cases hn:n.Coprime r
  swap
  · simp only [chenFreeGate,hn,false_and,and_false,if_false,sum_const_zero]
  rw [if_pos hn,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mixed_window (mem_Icc.mp (mem_filter.mp hq).1).1 (hS _ hr) hn]
  by_cases h:n/l = k/l ∧ n.Coprime k ∧ WCompatible q q n k
  · rw [if_pos h,if_pos h.2.2,mixedMass,mul_sum,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have hg:chenFreeGate l r s n k ↔ (r*k).Coprime s:=by
      rw [chenFreeGate,Nat.coprime_mul_iff_left]
      exact ⟨fun he => ⟨he.2.2.1,he.2.2.2.2⟩,fun he => ⟨h.1,h.2.1,he.1,hn,he.2⟩⟩
    rw [if_congr hg rfl rfl]
    split_ifs <;> ring
  rw [if_neg h,mul_zero]
  refine sum_eq_zero fun s _ => ?_
  split_ifs <;> first | ring1 | unfold chenFreeGate at *; tauto
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1MixedContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {q r s d D n : ℕ} {h k : ℤ} {N : ℝ}
def atom (d:ℕ) (h:ℤ) (n:ℕ):ℂ :=
  if n.Coprime d then fourier h ((((-2*wPhaseInverse n d:ℤ):ℝ)/d:ℝ):UnitAddCircle)
  else 0
def span (N:ℝ):=Ioc ⌊N⌋₊ ⌊2*N⌋₊
theorem inverse_down (hc:n.Coprime D) (hd:d ∣ D) :
    Int.ModEq d (wPhaseInverse n d) (wPhaseInverse n D):=by
  have h₁:=wPhaseInverse_spec (hc.of_dvd_right hd)
  have h₂:Int.ModEq d ((n:ℤ)*wPhaseInverse n D) 1 :=
    (wPhaseInverse_spec hc).of_dvd (by exact_mod_cast hd)
  have h:=(h₂.mul_left (wPhaseInverse n d)).symm.trans
    (show Int.ModEq d (wPhaseInverse n d*((n:ℤ)*wPhaseInverse n D)) (wPhaseInverse n D*1) by
      rw [show wPhaseInverse n d*((n:ℤ)*wPhaseInverse n D) =
        wPhaseInverse n D*((n:ℤ)*wPhaseInverse n d) by ring]
      exact h₁.mul_left _)
  simpa only [mul_one] using h
theorem atom_lift [NeZero D] (hc:n.Coprime D) (hd:0 < d) (hs:0 < s)
    (he:d*s = D) (h:ℤ) :
    atom d h n = ZMod.stdAddChar (((-2*h*(s:ℤ):ℤ):ZMod D)*(n:ZMod D)⁻¹):=by
  have hd':d ∣ D:=⟨s,he.symm⟩
  have hu:(n:ZMod D)⁻¹ = (wPhaseInverse n D:ZMod D):=by
    apply ZMod.inv_eq_of_mul_eq_one
    have hh:=(ZMod.intCast_eq_intCast_iff ((n:ℤ)*wPhaseInverse n D) 1 D).mpr (wPhaseInverse_spec hc)
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using hh
  have hm:=wPhase_circle_eq_of_modEq hd ((inverse_down hc hd').mul_left (-2))
  rw [atom,if_pos (hc.of_dvd_right hd'),hm,hu,← Int.cast_mul,ZMod.stdAddChar_coe,fourier_coe_apply]
  congr 1
  rw [← he]
  push_cast
  have hsC:(s:ℂ) ≠ 0:=by exact_mod_cast hs.ne'
  have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  field_simp [hsC,hdC]
def det (r s:ℕ) (h k:ℤ) := -2*(h*s-k*r)
theorem atom_pair [NeZero (q*r*s)] (hq:0 < q) (hr:0 < r) (hs:0 < s)
    (h k:ℤ) (n:ℕ) :
    atom (q*r) h n * conj (atom (q*s) k n) =
      reciprocalPhase (q*r*s) (det r s h k) (n:ZMod (q*r*s)):=by
  simp only [reciprocalPhase,ZMod.isUnit_iff_coprime]
  by_cases hn:n.Coprime (q*r*s)
  · rw [if_pos hn,atom_lift hn (Nat.mul_pos hq hr) hs rfl,
      atom_lift hn (Nat.mul_pos hq hs) hr (by ring)]
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    congr 1
    unfold det
    push_cast
    ring
  · rw [if_neg hn]
    have hh : ¬ (n.Coprime (q*r) ∧ n.Coprime (q*s)):=by
      intro hu
      exact hn (hu.1.mul_right (Nat.coprime_mul_iff_right.mp hu.2).2)
    rcases not_and_or.mp hh with h₁|h₂
    · simp [atom,h₁]
    simp [atom,h₂]
theorem gram_eq [NeZero (q*r*s)] (hq:0 < q) (hr:0 < r) (hs:0 < s)
    (h k:ℤ) (hN:0 ≤ N) :
    (∑ n ∈ span N,atom (q*r) h n * conj (atom (q*s) k n)) =
      reciprocalInterval (q*r*s) (det r s h k) N (2*N):=by
  unfold span reciprocalInterval
  rw [← Int.natCast_floor_eq_floor hN,← Int.natCast_floor_eq_floor (by positivity:0 ≤ 2*N)]
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_Ioc.mpr (by exact_mod_cast mem_Ioc.mp hn)
  · intro a _ b _ he
    exact_mod_cast he
  · intro m hm
    have hh:=mem_Ioc.mp hm
    exact ⟨m.toNat,mem_Ioc.mpr (by omega),by omega⟩
  · intro n _
    rw [Int.cast_natCast,atom_pair hq hr hs]
theorem gram_bound {ε C:ℝ}
    (hW : ∀ (m:ℕ) (_ : NeZero m) (d:ℤ) (X Y:ℝ),X ≤ Y → Y-X ≤ m →
      ‖reciprocalInterval m d X Y‖ ≤ C*sqrt (m.gcd d.natAbs)*(m:ℝ)^(1/2+ε:ℝ))
    (hC:0 < C) (hq:0 < q) (hr:0 < r) (hs:0 < s)
    (hN:0 ≤ N) (hsize:N ≤ (q*r*s:ℕ)) (hne:det r s h k ≠ 0) :
    ‖∑ n ∈ span N,atom (q*r) h n * conj (atom (q*s) k n)‖ ≤
      C*sqrt (det r s h k).natAbs*((q*r*s:ℕ):ℝ)^(1/2+ε:ℝ):=by
  let _ : NeZero (q*r*s):=⟨by positivity⟩
  rw [gram_eq hq hr hs h k hN]
  refine (hW _ inferInstance _ _ _ (by linarith only [hN]) (by linarith only [hsize])).trans ?_
  have hh:0 < (det r s h k).natAbs:=Int.natAbs_pos.mpr hne
  gcongr
  exact Nat.gcd_le_right _ hh
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {H R T x : ℝ} {S : Finset ℕ} {h : ℤ} {s : ℕ}
def freq (H:ℝ):=(Icc (-(⌊H⌋₊:ℤ)) (⌊H⌋₊:ℤ)).erase 0
theorem mem_freq (hH:0 ≤ H):h ∈ freq H ↔ h ≠ 0 ∧ (h.natAbs:ℝ) ≤ H:=by
  rw [freq,mem_erase,mem_Icc,← Nat.le_floor_iff hH]
  omega
theorem freq_card (hH:0 ≤ H):((freq H).card:ℝ) ≤ 2*H:=by
  have hz:(0:ℤ) ∈ Icc (-(⌊H⌋₊:ℤ)) (⌊H⌋₊:ℤ):=mem_Icc.mpr ⟨by omega,by omega⟩
  have he:(freq H).card = 2*⌊H⌋₊ := by rw [freq,card_erase_of_mem hz,Int.card_Icc]; omega
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hH) (by norm_num)
theorem det_zero {r s:ℕ} {h k:ℤ} :
    det r s h k = 0 ↔ h*s = k*r:=by
  rw [det,mul_eq_zero,sub_eq_zero]
  norm_num
theorem fibre_count (hS : ∀ r ∈ S,0 < r) (hs:0 < s) (hh:h ≠ 0) (F:Finset ℤ) :
    (∑ r ∈ S, ∑ k ∈ F,if det r s h k = 0 then (1:ℝ) else 0) ≤
      ((h.natAbs*s).divisors.card:ℝ):=by
  let U:=(S ×ˢ F).filter fun p => det p.1 s h p.2 = 0
  have hd (p:ℕ × ℤ) (hp:p ∈ U):h*s = p.2*p.1 :=
    det_zero.mp (mem_filter.mp hp).2
  have hi:Set.InjOn (fun p:ℕ × ℤ => p.1) (↑U:Set (ℕ × ℤ)):=by
    rintro ⟨r,k⟩ hk ⟨r',k'⟩ hk' he
    change r = r' at he
    subst r'
    have hr:0 < r:=hS r (mem_product.mp (mem_filter.mp hk).1).1
    have hmul:k*(r:ℤ) = k'*r:=(hd _ hk).symm.trans (hd _ hk')
    have heq:=mul_right_cancel₀ (by positivity:(r:ℤ) ≠ 0) hmul
    rw [heq]
  have hsub:U.image Prod.fst ⊆ (h.natAbs*s).divisors:=by
    intro r hr
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hr
    have he:=congrArg Int.natAbs (hd _ hp)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
    exact Nat.mem_divisors.mpr ⟨by rw [he]; exact dvd_mul_left _ _,
      (Nat.mul_pos (Int.natAbs_pos.mpr hh) hs).ne'⟩
  rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr ((card_image_iff.mpr hi).symm.trans_le (card_le_card hsub))
theorem det_count (hH:0 ≤ H) (hR:0 ≤ R) (hT:0 ≤ T)
    (hS : ∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ R)
    (hτ : ∀ m:ℕ,0 < m → (m:ℝ) ≤ H*R → (m.divisors.card:ℝ) ≤ T) :
    (∑ u ∈ S ×ˢ freq H, ∑ v ∈ S ×ˢ freq H,
      if det u.1 v.1 u.2 v.2 = 0 then (1:ℝ) else 0) ≤ 2*H*R*T:=by
  have hc:=card_scale hR hS
  simp only [sum_product]
  rw [sum_comm]
  calc
    _ ≤ ∑ _h ∈ freq H, ∑ _s ∈ S,T:=by
      refine sum_le_sum fun h hh => ?_
      rw [sum_comm]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hne,hb⟩:=(mem_freq hH).mp hh
      obtain ⟨hs₀,hsR⟩:=hS s hs
      refine (fibre_count (fun r hr => (hS r hr).1) hs₀ hne _).trans
        (hτ _ (Nat.mul_pos (Int.natAbs_pos.mpr hne) hs₀) ?_)
      rw [Nat.cast_mul]
      exact mul_le_mul hb hsR (Nat.cast_nonneg _) hH
    _ ≤ _ := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_assoc (2*H)]
      gcongr
      exact freq_card hH
theorem small_divisors {a:ℝ} (ha:0 < a) :
    ∀ᶠ x:ℝ in atTop, ∀ m:ℕ,0 < m → (m:ℝ) ≤ x^2 →
      (m.divisors.card:ℝ) ≤ x^a:=by
  obtain ⟨C,hC,hτ⟩:=divisors_card_rpow_subpower (show (0:ℝ) < 1 by norm_num)
    (show 0 < a/4 by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < a/2 by positivity)).eventually_ge_atTop C] with x hx hc
  intro m hm hm'
  have hx₀:=zero_lt_one.trans hx
  have hh:=hτ m hm
  rw [rpow_one] at hh
  refine hh.trans ((mul_le_mul hc (rpow_le_rpow (Nat.cast_nonneg _) hm'
    (show 0 ≤ a/4 by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_two x,← rpow_mul hx₀.le,← rpow_add hx₀,show a/2+2*(a/4) = a by ring]
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {A B N R H T : ℝ} {S : Finset ℕ} {q : ℕ}
def ray (q:ℕ) (u:(ℕ × ℤ)) (n:ℕ):=atom (q*u.1) u.2 n
def gram (q:ℕ) (N:ℝ) (u v:(ℕ × ℤ)):ℂ :=
  ∑ n ∈ span N,ray q u n * conj (ray q v n)
def row (q:ℕ) (U:Finset (ℕ × ℤ)) (a:(ℕ × ℤ) → ℂ) (n:ℕ):ℂ :=
  ∑ u ∈ U,a u * ray q u n
theorem gram_expansion (N:ℝ) (q:ℕ) (U:Finset (ℕ × ℤ)) (a:(ℕ × ℤ) → ℂ) :
    ((∑ n ∈ span N, ‖row q U a n‖^2:ℝ):ℂ) =
      ∑ u ∈ U, ∑ v ∈ U,(a u*conj (a v))*gram q N u v:=by
  rw [Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,row,map_sum,map_mul,gram,mul_sum,sum_mul]
  rw [sum_comm (s:=span N)]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s:=span N)]
  exact sum_congr rfl fun v _ => sum_congr rfl fun n _ => by ring
theorem span_card (hN:0 ≤ N):((span N).card:ℝ) ≤ 2*N:=by
  rw [span,Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
theorem gram_trivial (q:ℕ) (hN:0 ≤ N) (u v:(ℕ × ℤ)) : ‖gram q N u v‖ ≤ 2*N:=by
  have hr (p:(ℕ × ℤ)) (n:ℕ) : ‖ray q p n‖ ≤ 1:=by
    unfold ray atom
    split_ifs
    · rw [fourier_apply,Circle.norm_coe]
    · simp
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ span N,(1:ℝ):=by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_one₀ (hr u n) (norm_nonneg _) (hr v n)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact span_card hN
theorem gram_square (hN:0 ≤ N) (hR:0 ≤ R) (hH:0 ≤ H) (hT:0 ≤ T)
    (hS : ∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ R)
    (hτ : ∀ m:ℕ,0 < m → (m:ℝ) ≤ H*R → (m.divisors.card:ℝ) ≤ T)
    (a:(ℕ × ℤ) → ℂ) (hA:0 ≤ A) (ha : ∀ u ∈ S ×ˢ freq H, ‖a u‖ ≤ A)
    (hB:0 ≤ B) (hb : ∀ u ∈ S ×ˢ freq H, ∀ v ∈ S ×ˢ freq H,
      det u.1 v.1 u.2 v.2 ≠ 0 → ‖gram q N u v‖ ≤ B) :
    ∑ n ∈ span N, ‖row q (S ×ˢ freq H) a n‖^2 ≤
      A^2*(2*N*(2*H*R*T)+(2*H*R)^2*B):=by
  let U:=S ×ˢ freq H
  let I (u v:(ℕ × ℤ)):ℝ:=if det u.1 v.1 u.2 v.2 = 0 then 1 else 0
  have hu:(U.card:ℝ) ≤ 2*H*R:=by
    rw [show U = S ×ˢ freq H from rfl,card_product,Nat.cast_mul,mul_comm]
    exact mul_le_mul (freq_card hH) (card_scale hR hS) (Nat.cast_nonneg _) (by positivity)
  have hdiag : ∑ u ∈ U, ∑ v ∈ U,I u v ≤ 2*H*R*T:=det_count hH hR hT hS hτ
  have ht (u:(ℕ × ℤ)) (hu:u ∈ U) (v:(ℕ × ℤ)) (hv:v ∈ U) :
      ‖a u*conj (a v)*gram q N u v‖ ≤ A^2*(2*N*I u v+B):=by
    rw [norm_mul,norm_mul,Complex.norm_conj,sq]
    apply mul_le_mul (mul_le_mul (ha u hu) (ha v hv) (norm_nonneg _) hA) _ (norm_nonneg _)
      (by positivity)
    unfold I
    split_ifs with he
    · rw [mul_one]
      exact (gram_trivial q hN _ _).trans (le_add_of_nonneg_right hB)
    · rw [mul_zero,zero_add]
      exact hb u hu v hv he
  have hpos:0 ≤ ∑ n ∈ span N, ‖row q U a n‖^2:=sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hpos,← Complex.norm_real,gram_expansion]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ U, ∑ v ∈ U,A^2*(2*N*I u v+B) :=
      sum_le_sum fun u hu => (norm_sum_le _ _).trans (sum_le_sum (ht u hu))
    _ = A^2*(2*N*(∑ u ∈ U, ∑ v ∈ U,I u v)+(U.card:ℝ)^2*B):=by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr
theorem det_size {u v:(ℕ × ℤ)} (hH:0 ≤ H) (hS : ∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ R)
    (hu:u ∈ S ×ˢ freq H) (hv:v ∈ S ×ˢ freq H) :
    ((det u.1 v.1 u.2 v.2).natAbs:ℝ) ≤ 4*(H*R):=by
  obtain ⟨hu₁,hu₂⟩:=mem_product.mp hu
  obtain ⟨hv₁,hv₂⟩:=mem_product.mp hv
  have h₁:=mul_le_mul ((mem_freq hH).mp hu₂).2 (hS _ hv₁).2 (Nat.cast_nonneg _) hH
  have h₂:=mul_le_mul ((mem_freq hH).mp hv₂).2 (hS _ hu₁).2 (Nat.cast_nonneg _) hH
  unfold det
  rw [Int.natAbs_mul,Nat.cast_mul,show ((-2:ℤ).natAbs:ℝ) = 2 by norm_num]
  have hh:=Nat.cast_le (α:=ℝ) |>.mpr (Int.natAbs_sub_le (u.2*v.1) (v.2*u.1))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_add,Nat.cast_mul] at hh
  linarith only [hh,h₁,h₂]
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {x t ν L R H C : ℝ} {q : ℕ} {S : Finset ℕ}
def height (ν L:ℝ):=2*ν+L-1
def power (ν L:ℝ):=(height ν L+L)*(1/2)+(ν+L+L)*(1/2+1/1000)
theorem saving (p:Profile t ν L):2*height ν L + power ν L ≤ ν-pad/2:=by
  have hi:=p.inner
  unfold power height pad gap slack
  unfold gap slack at hi
  linarith only [hi,p.lo,p.half,κ_pos]
theorem upper_height (hx:1 < x) (p:Profile t ν L)
    (hq:(q:ℝ) ≤ x^(ν-pad)) (hR:0 ≤ R) (hRL:R ≤ x^L)
    (he:H = x^(pad/4)*q*R/x^(1-ν)) :
    H ≤ x^(height ν L) ∧ H*x^(3*pad/4) ≤ R ∧ H*R ≤ x^2:=by
  have hx₀:=zero_lt_one.trans hx
  have hb:H*x^(3*pad/4) ≤ R:=by
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ x^(pad/4)*x^(ν-pad)*R*x^(3*pad/4):=by gcongr
      _ = R*x^ν:=by
        rw [mul_right_comm _ R,mul_comm _ R,← rpow_add hx₀,← rpow_add hx₀]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hx.le (by linarith only [p.half])) hR
  have hh:H ≤ x^(height ν L):=by
    rw [he,div_le_iff₀ (by positivity)]
    calc
      _ ≤ x^(pad/4)*x^(ν-pad)*x^L:=by gcongr
      _ ≤ _ := by
        simp only [← rpow_add hx₀]
        exact rpow_le_rpow_of_exponent_le hx.le (by unfold height; linarith only [pad_range.1])
  refine ⟨hh,hb,?_⟩
  refine (mul_le_mul hh hRL hR (by positivity)).trans ?_
  rw [← rpow_add hx₀,← rpow_two x]
  exact rpow_le_rpow_of_exponent_le hx.le (by unfold height; linarith only [p.half,p.inner_le_one])
theorem modulus_long (hx:1 < x) (hlarge:4 ≤ x^(pad/2)) (p:Profile t ν L)
    (he:H = x^(pad/4)*q*R/x^(1-ν)) (hb:H*x^(3*pad/4) ≤ R) (hH:1 ≤ H)
    {r s:ℕ} (hr:R ≤ 2*(r:ℝ)) (hs:R ≤ 2*(s:ℝ)) :
    x^ν ≤ ((q*r*s:ℕ):ℝ):=by
  have hx₀:=zero_lt_one.trans hx
  have hPR:4*x^(pad/4) ≤ R:=by
    calc
      _ ≤ x^(pad/2)*x^(pad/4):=by gcongr
      _ = x^(3*pad/4):=by rw [← rpow_add hx₀]; ring_nf
      _ ≤ R:=(le_mul_of_one_le_left (by positivity) hH).trans hb
  have hR₀:0 ≤ R:=(by positivity:0 ≤ 4*x^(pad/4)).trans hPR
  have hM:x^(1-ν) ≤ x^(pad/4)*q*R:=(one_le_div (by positivity)).mp (he ▸ hH)
  have hmul:x^(pad/4)*R ≤ (r:ℝ)*s:=by
    nlinarith only [mul_le_mul_of_nonneg_right hPR hR₀,mul_le_mul hr hs hR₀ (by positivity)]
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  refine (rpow_le_rpow_of_exponent_le hx.le (show ν ≤ 1-ν by linarith only [p.half])).trans
    (hM.trans ?_)
  rw [mul_comm _ (q:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
def Weil (C:ℝ):Prop :=
  ∀ (m:ℕ) (_ : NeZero m) (d:ℤ) (X Y:ℝ),X ≤ Y → Y-X ≤ m →
    ‖reciprocalInterval m d X Y‖ ≤ C*sqrt (m.gcd d.natAbs)*(m:ℝ)^(1/2+1/1000:ℝ)
theorem offdiag (hx:1 < x) (hlarge:4 ≤ x^(pad/2)) (p:Profile t ν L)
    (hC:0 < C) (hW:Weil C) (hq:0 < q) (hq':(q:ℝ) ≤ x^(ν-pad))
    (hR:0 < R) (hRL:R ≤ x^L) (hS : ∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ R ∧ R ≤ 2*(r:ℝ))
    (he:H = x^(pad/4)*q*R/x^(1-ν))
    (u:(ℕ × ℤ)) (hu:u ∈ S ×ˢ freq H) (v:(ℕ × ℤ)) (hv:v ∈ S ×ˢ freq H)
    (hne:det u.1 v.1 u.2 v.2 ≠ 0) : ‖gram q (x^ν) u v‖ ≤ 2*C*x^(power ν L):=by
  have hx₀:=zero_lt_one.trans hx
  have hH:0 ≤ H:=by rw [he]; positivity
  obtain ⟨ha,hb,_⟩:=upper_height hx p hq' hR.le hRL he
  obtain ⟨hr,hrR,hr'⟩:=hS _ (mem_product.mp hu).1
  obtain ⟨hs,hsR,hs'⟩:=hS _ (mem_product.mp hv).1
  obtain ⟨hune,hub⟩:=(mem_freq hH).mp (mem_product.mp hu).2
  have hh:1 ≤ H:=(show (1:ℝ) ≤ u.2.natAbs by
    exact_mod_cast (show 1 ≤ u.2.natAbs by omega)).trans hub
  have hm:=modulus_long hx hlarge p he hb hh hr' hs'
  have hd:((det u.1 v.1 u.2 v.2).natAbs:ℝ) ≤ 4*(x^(height ν L)*x^L) :=
    (det_size hH (fun r hr => ⟨(hS r hr).1,(hS r hr).2.1⟩) hu hv).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul ha hRL hR.le (by positivity)) (by norm_num))
  have hqν:=hq'.trans (p.scales hx).2.1
  have hD:((q*u.1*v.1:ℕ):ℝ) ≤ x^ν*x^L*x^L:=by
    push_cast
    exact mul_le_mul (mul_le_mul hqν (hrR.trans hRL) (by positivity) (by positivity))
      (hsR.trans hRL) (by positivity) (by positivity)
  refine (gram_bound (ε:=1/1000) hW hC hq hr hs (by positivity) hm hne).trans ?_
  calc
    _ ≤ C*sqrt (4*(x^(height ν L)*x^L))*(x^ν*x^L*x^L)^(1/2+1/1000:ℝ):=by gcongr
    _ = _ := by
      rw [sqrt_mul (by norm_num),show sqrt 4 = 2 by norm_num,sqrt_eq_rpow,
        ← rpow_add hx₀,← rpow_add hx₀,← rpow_add hx₀,← rpow_mul hx₀.le,← rpow_mul hx₀.le,
        power,rpow_add hx₀ ((height ν L+L)*(1/2)) ((ν+L+L)*(1/2+1/1000))]
      ring
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {x t ν L R H C W : ℝ} {q : ℕ} {S : Finset ℕ}
def gain (x:ℝ):=x^(-(pad/4))
def squareCost (W C:ℝ):=16*W^2*(1+2*C)
def rowCost (W C:ℝ):=sqrt (2*squareCost W C)
theorem rowCost_pos (hW:0 < W) (hC:0 < C):0 < rowCost W C:=by
  unfold rowCost squareCost
  positivity
theorem diagonal_price (hx:1 < x) (hb:H*x^(3*pad/4) ≤ R) :
    H*x^(pad/4) ≤ R*(gain x)^2:=by
  have hx₀:=zero_lt_one.trans hx
  have hh:=mul_le_mul_of_nonneg_right hb (sq_nonneg (gain x))
  refine le_trans (le_of_eq ?_) hh
  unfold gain
  rw [mul_assoc,← rpow_two (x^(-(pad/4))),← rpow_mul hx₀.le,← rpow_add hx₀]
  ring_nf
theorem offdiag_price (hx:1 < x) (p:Profile t ν L) (hC:0 < C)
    (hH:0 ≤ H) (ha:H ≤ x^(height ν L)) :
    H^2*(2*C*x^(power ν L)) ≤ 2*C*(x^ν*(gain x)^2):=by
  have hx₀:=zero_lt_one.trans hx
  rw [← mul_assoc,mul_comm _ (2*C),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH ha 2)
    (rpow_nonneg hx₀.le (power ν L))).trans ?_
  unfold gain
  rw [← rpow_two (x^(height ν L)),← rpow_two (x^(-(pad/4))),← rpow_mul hx₀.le,
    ← rpow_mul hx₀.le,← rpow_add hx₀,← rpow_add hx₀]
  exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [saving p])
theorem second_price {M N B T D:ℝ} (hM:0 < M) (hN:0 < N) (hq:0 < q) (hR:0 < R)
    (h₁:H*T ≤ R*D^2) (h₂:H^2*B ≤ 2*C*(N*D^2)) (W:ℝ) :
    (2*W*(M/q)/R)^2*(2*N*(2*H*R*T)+(2*H*R)^2*B) ≤
      squareCost W C*(M/q)^2*N*D^2:=by
  let A:=2*W*(M/q)/R
  calc
    _ = A^2*((4*N*R)*(H*T)+(4*R^2)*(H^2*B)):=by unfold A; ring
    _ ≤ A^2*((4*N*R)*(R*D^2)+(4*R^2)*(2*C*(N*D^2))):=by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))) (sq_nonneg _)
    _ = _ := by
      unfold A squareCost
      field_simp
      <;> ring
theorem row_first (hx:1 < x) (hlarge:4 ≤ x^(pad/2)) (p:Profile t ν L)
    (hC:0 < C) (hW:Weil C) (hq:0 < q) (hq':(q:ℝ) ≤ x^(ν-pad))
    (hR:0 < R) (hRL:R ≤ x^L) (hS : ∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ R ∧ R ≤ 2*(r:ℝ))
    (he:H = x^(pad/4)*q*R/x^(1-ν))
    (hτ : ∀ m:ℕ,0 < m → (m:ℝ) ≤ x^2 → (m.divisors.card:ℝ) ≤ x^(pad/4))
    (hw:0 < W) (a:(ℕ × ℤ) → ℂ)
    (ha : ∀ u ∈ S ×ˢ freq H, ‖a u‖ ≤ 2*W*(x^(1-ν)/q)/R)
    {B:Finset ℕ} (hB:B ⊆ span (x^ν)) :
    ∑ n ∈ B, ‖row q (S ×ˢ freq H) a n‖ ≤ rowCost W C*x*gain x/q:=by
  have hx₀:=zero_lt_one.trans hx
  have hH:0 ≤ H:=by rw [he]; positivity
  obtain ⟨hu,hb,hm⟩:=upper_height hx p hq' hR.le hRL he
  have hG:=gram_square (q:=q) (by positivity:0 ≤ x^ν) hR.le hH
    (by positivity:0 ≤ x^(pad/4)) (S:=S) (fun r hr => ⟨(hS r hr).1,(hS r hr).2.1⟩)
    (fun m h₁ h₂ => hτ m h₁ (h₂.trans hm)) a (by positivity:0 ≤ 2*W*(x^(1-ν)/q)/R) ha
    (by positivity:0 ≤ 2*C*x^(power ν L)) (offdiag hx hlarge p hC hW hq hq' hR hRL hS he)
  have hs:=hG.trans (second_price (by positivity:0 < x^(1-ν))
    (by positivity:0 < x^ν) hq hR (diagonal_price hx hb) (offdiag_price hx p hC hH hu) W)
  let F:=row q (S ×ˢ freq H) a
  refine (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => norm_nonneg _)).trans ?_
  have hcs:=sum_mul_sq_le_sq_mul_sq (span (x^ν)) (fun _ => (1:ℝ)) (fun n => ‖F n‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hD:0 < gain x:=by unfold gain; positivity
  have hK:=rowCost_pos hw hC
  have hsq:(rowCost W C)^2 = 2*squareCost W C:=by
    unfold rowCost
    exact sq_sqrt (by unfold squareCost; positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine hcs.trans ((mul_le_mul (span_card (by positivity:0 ≤ x^ν)) hs
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  have hid:=(p.scales hx).2.2.2.2.2
  calc
    _ = 2*squareCost W C*(x^(1-ν)*x^ν)^2*(gain x)^2/(q:ℝ)^2:=by ring
    _ = _ := by rw [hid,← hsq]; ring
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {M P H R W x t ν L C : ℝ} {q s r : ℕ} {S B : Finset ℕ} {g : ℕ → ℝ}
def coeff (q s:ℕ) (M P:ℝ) (g:ℕ → ℝ) (u:(ℕ × ℤ)):ℂ :=
  let d:=q*u.1
  if u.1.Coprime s ∧ u.2 ∈ freq (P*d/M) then
    (g u.1:ℂ)*((M/(d:ℝ)) • (𝓕 dyadicCutoffSchwartz) ((M/(d:ℝ))*u.2))
  else 0
def column (S:Finset ℕ) (g:ℕ → ℝ) (M P:ℝ) (q s n:ℕ):ℝ :=
  ∑ r ∈ S,if n.Coprime (q*r) ∧ r.Coprime s then
    g r * progressionWindow M P (q*r) n else 0
def FourierBound (W:ℝ):Prop := ∀ y:ℝ, ‖(𝓕 dyadicCutoffSchwartz) y‖ ≤ W
theorem fourier_exists : ∃ W > (0:ℝ),FourierBound W:=by
  obtain ⟨W,hW,hw⟩:=schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 0
  exact ⟨W,hW,fun y => by simpa only [pow_zero,div_one] using hw y⟩
theorem coeff_bound (hM:0 < M) (hq:0 < q) (hR:0 < R) (hw:0 < W)
    (hW:FourierBound W) (hS : ∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ R ∧ R ≤ 2*(r:ℝ))
    (hg : ∀ r ∈ S, |g r| ≤ 1) (s:ℕ) (P H:ℝ) :
    ∀ u ∈ S ×ˢ freq H, ‖coeff q s M P g u‖ ≤ 2*W*(M/q)/R:=by
  rintro ⟨r,h⟩ hu
  have hr:=(mem_product.mp hu).1
  obtain ⟨hr₀,_,hrR⟩:=hS r hr
  simp only [coeff]
  split_ifs
  · rw [norm_mul,Complex.norm_real,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity:0 < M/((q*r:ℕ):ℝ))]
    refine (mul_le_of_le_one_left (by positivity) (hg r hr)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hW _) (by positivity)).trans ?_
    rw [Nat.cast_mul]
    field_simp
    <;> nlinarith only [mul_le_mul_of_nonneg_left hrR (show 0 ≤ W*M by positivity),hrR]
  rw [norm_zero]
  positivity
theorem single_column (hM:0 < M) (hP:0 < P) (hR:0 < R)
    (hr:(r:ℝ) ≤ R) (q s n:ℕ) (g:ℕ → ℝ) :
    (∑ h ∈ freq (P*q*R/M),coeff q s M P g (r,h)*atom (q*r) h n).re =
      if n.Coprime (q*r) ∧ r.Coprime s then g r*progressionWindow M P (q*r) n else 0:=by
  by_cases hn:n.Coprime (q*r)
  swap
  · simp [atom,hn]
  by_cases hs:r.Coprime s
  swap
  · simp [coeff,hs]
  let d:=q*r
  let V:=freq (P*(d:ℝ)/M)
  have hv:V ⊆ freq (P*q*R/M):=by
    intro h hh
    obtain ⟨hz,hb⟩:=(mem_freq (by positivity:0 ≤ P*(d:ℝ)/M)).mp hh
    refine (mem_freq (by positivity:0 ≤ P*q*R/M)).mpr ⟨hz,hb.trans ?_⟩
    rw [show (d:ℝ) = q*(r:ℝ) by simp [d],← mul_assoc]
    gcongr
  have ht:=sum_subset hv (f:=fun h => coeff q s M P g (r,h)*atom d h n) (by
    intro h _ hnot
    simp only [coeff,show h ∉ freq (P*((q*r:ℕ):ℝ)/M) from hnot,and_false,if_false,zero_mul])
  let F:=dyadicCutoffPoissonRemainder (M/d) (((-2*wPhaseInverse n d:ℤ):ℝ)/d)
  have he:(∑ h ∈ V,coeff q s M P g (r,h)*atom d h n) = (g r:ℂ)*(∑ h ∈ V,F h):=by
    rw [mul_sum]
    refine sum_congr rfl fun h hh => ?_
    have hh₀:=(mem_erase.mp hh).1
    simp only [coeff,show h ∈ freq (P*((q*r:ℕ):ℝ)/M) from hh,and_true,atom,
      d,F,dyadicCutoffPoissonRemainder,if_neg hh₀]
    rw [if_pos hs,if_pos hn,mul_assoc]
  have hsum:(∑ h ∈ V,F h) = ∑ h ∈ Icc (-(chenCut M P d:ℤ)) (chenCut M P d:ℤ),F h:=by
    refine sum_subset (erase_subset _ _) fun h hh hz => ?_
    have:h = 0:=by by_contra he; exact hz (mem_erase.mpr ⟨he,hh⟩)
    simp [this,F,dyadicCutoffPoissonRemainder]
  rw [if_pos ⟨hn,hs⟩,← ht,he,hsum,Complex.re_ofReal_mul]
  rfl
theorem row_as_column (hM:0 < M) (hP:0 < P) (hR:0 < R)
    (hS : ∀ r ∈ S,(r:ℝ) ≤ R) (q s n:ℕ) (g:ℕ → ℝ) :
    (row q (S ×ˢ freq (P*q*R/M)) (coeff q s M P g) n).re = column S g M P q s n:=by
  rw [row,sum_product,Complex.re_sum]
  exact sum_congr rfl fun r hr => single_column hM hP hR (hS r hr) q s n g
theorem column_first (hx:1 < x) (hlarge:4 ≤ x^(pad/2)) (p:Profile t ν L)
    (hC:0 < C) (hW:Weil C) (hq:0 < q) (hq':(q:ℝ) ≤ x^(ν-pad))
    (hR:0 < R) (hRL:R ≤ x^L) (hS : ∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ R ∧ R ≤ 2*(r:ℝ))
    (hτ : ∀ m:ℕ,0 < m → (m:ℝ) ≤ x^2 → (m.divisors.card:ℝ) ≤ x^(pad/4))
    (hw:0 < W) (hf:FourierBound W) (hg : ∀ r ∈ S, |g r| ≤ 1)
    (hB:B ⊆ span (x^ν)) (s:ℕ) :
    ∑ n ∈ B, |column S g (x^(1-ν)) (x^(pad/4)) q s n| ≤ rowCost W C*x*gain x/q:=by
  have hx₀:=zero_lt_one.trans hx
  have hM:0 < x^(1-ν):=by positivity
  have hP:0 < x^(pad/4):=by positivity
  refine le_trans ?_ (row_first hx hlarge p hC hW hq hq' hR hRL hS rfl hτ hw
    (coeff q s _ _ g) (coeff_bound hM hq hR hw hf hS hg s (x^(pad/4)) _) hB)
  refine sum_le_sum fun n _ => ?_
  rw [← row_as_column hM hP hR (fun r hr => (hS r hr).2.1)]
  exact Complex.abs_re_le_norm _
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {M P N Q K x : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ} {q s l : ℕ}
def neighbours (B:Finset ℕ) (v:ℕ → ℝ) (l q s n:ℕ) :=
  ∑ k ∈ B,if n/l = k/l ∧ n.Coprime k ∧ WCompatible q q n k ∧ k.Coprime s then v k else 0
def paired (B S:Finset ℕ) (v g:ℕ → ℝ) (M P:ℝ) (l q s:ℕ) :=
  ∑ n ∈ B,column S g M P q s n * (v n*((q:ℝ)*neighbours B v l q s n))
theorem paired_eq (B S:Finset ℕ) (v g:ℕ → ℝ) (M Q P:ℝ) (l:ℕ)
    (hS : ∀ r ∈ S,0 < r) :
    mixedAxis B S v g M Q P l = ∑ q ∈ chenOuter Q, ∑ s ∈ S,g s/(s:ℝ)*paired B S v g M P l q s:=by
  rw [← mixed_factor B S v g M Q P l hS]
  unfold chenFreeSum paired
  refine sum_congr rfl fun q hq => ?_
  conv_rhs => simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_lhs =>
    arg 2
    ext r
    rw [sum_comm]
  rw [sum_comm (s:=S) (t:=S)]
  refine sum_congr rfl fun s _ => ?_
  rw [column,sum_mul,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  simp only [neighbours,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hn:n.Coprime r
  swap
  · have hnr : ¬ n.Coprime (q*r):=fun h => hn (Nat.coprime_mul_iff_right.mp h).2
    simp [chenFreeGate,hn,hnr]
  rw [mixed_window (mem_Icc.mp (mem_filter.mp hq).1).1 (hS _ hr) hn]
  by_cases hw:WCompatible q q n k
  swap
  · simp [hw]
  have hc:=Nat.coprime_mul_iff_right.mpr ⟨hw.1,hn⟩
  by_cases hr':r.Coprime s
  swap
  · simp [chenFreeGate,hr']
  rw [if_pos (show n.Coprime (q*r) ∧ r.Coprime s from ⟨hc,hr'⟩)]
  have he:chenFreeGate l r s n k ↔ n/l = k/l ∧ n.Coprime k ∧ k.Coprime s :=
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩,fun h => ⟨h.1,h.2.1,hr',hn,h.2.2⟩⟩
  simp only [he,hw,true_and,if_true]
  split_ifs <;> ring
theorem harmonic (hx:1 < x) (hl:1 ≤ log x)
    (hs : ∀ s ∈ S,0 < s ∧ (s:ℝ) ≤ x) : ∑ s ∈ S,1/(s:ℝ) ≤ 2*log x :=
  (le_abs_self _).trans (harmonic_inner (g:=fun _ => 1) hx hl hs (fun _ _ => by simp))
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
theorem dyad_range {S : Finset ℕ} (hne : S.Nonempty) {i : ℕ} {Y : ℝ}
    (hS : ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ Y) (hi : ∀ r ∈ S, Nat.log 2 r = i) :
    ∃ R > (0:ℝ), R ≤ Y ∧ ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ R ∧ R ≤ 2*(r:ℝ) := by
  let m := S.max' hne
  have hm := max'_mem S hne
  refine ⟨m,Nat.cast_pos.mpr (hS _ hm).1,(hS _ hm).2,?_⟩
  intro r hr
  have hr₀ := (hS r hr).1
  refine ⟨hr₀,Nat.cast_le.mpr (le_max' _ _ hr),?_⟩
  have hh : m ≤ 2*r := calc
    _ ≤ 2^(Nat.log 2 m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    _ = 2*2^(Nat.log 2 r) := by rw [hi _ hm,hi _ hr,pow_succ']
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hr₀.ne')
  exact_mod_cast hh
theorem gain_price {x K ν:ℝ} (hx:1 < x) (hK:0 < K) {A:ℕ}
    (hh:(log x)^(A+2) ≤ x^(pad/4)) :
    12*(K*x*gain x)*x^ν*(log x)^2 ≤ 12*K*(x*x^ν)/(log x)^A:=by
  have hx₀:=zero_lt_one.trans hx
  have hl:=log_pos hx
  rw [gain,rpow_neg hx₀.le]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 12*K*(x*x^ν)*((log x)^(A+2)/x^(pad/4)):=by rw [pow_add]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hh)
end Mixed
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu
end
end
/- H1LocalMixed -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {M P N Q K x : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ} {q s l : ℕ}
theorem local_neighbours_bound (_hN:0 ≤ N) (hl₀:0 < l) (hlN:(l:ℝ) ≤ 2*N)
    (hv : ∀ k ∈ B, |v k| ≤ 1) (hq:0 < q) (hqN:(q:ℝ) ≤ N) (s n:ℕ) :
    n ∈ B → |v n*((q:ℝ)*neighbours B v l q s n)| ≤ 3*N:=by
  intro hn
  let I:=B.filter fun k => n/l = k/l ∧ n.Coprime k ∧ WCompatible q q n k ∧ k.Coprime s
  have hb (k) (hk:k ∈ I):=block_interval hl₀ n k (mem_filter.mp hk).2.1
  have hd (k) (hk:k ∈ I):Nat.ModEq q n k:=by
    simpa only [Nat.gcd_self] using (mem_filter.mp hk).2.2.2.1.2.2
  have hi:=spaced_card hq hb (fun k hk j hj hkj =>
    (Nat.modEq_iff_dvd' hkj).mp ((hd k hk).symm.trans (hd j hj)))
  have hh : |neighbours B v l q s n| ≤ (I.card:ℝ):=by
    unfold neighbours
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k hk => hv k (mem_filter.mp hk).1)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg q:(0:ℝ) ≤ q)]
  refine (mul_le_of_le_one_left (by positivity) (hv n hn)).trans ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (hh.trans hi) (Nat.cast_nonneg _)).trans ?_
  rw [add_mul,div_mul_cancel₀ _ (by positivity:(q:ℝ) ≠ 0),one_mul]
  linarith only [hlN,hqN]
theorem local_paired_bound (hN:0 ≤ N) (hl₀:0 < l) (hlN:(l:ℝ) ≤ 2*N)
    (hv : ∀ k ∈ B, |v k| ≤ 1) (hq:0 < q) (hqN:(q:ℝ) ≤ N)
    (hh : ∑ n ∈ B, |column S g M P q s n| ≤ K) :
    |paired B S v g M P l q s| ≤ K*(3*N):=by
  unfold paired
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ 3*N by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (local_neighbours_bound hN hl₀ hlN hv hq hqN s n hn) (abs_nonneg _)
theorem local_mixed_sum (hx:1 < x) (hl:1 ≤ log x) (hK:0 < K) (hN:0 ≤ N)
    (hQ:0 ≤ Q) (hQN:Q ≤ N) (hNx:N ≤ x)
    (hS : ∀ s ∈ S,0 < s ∧ (s:ℝ) ≤ x) (hl₀:0 < l) (hlN:(l:ℝ) ≤ 2*N)
    (hv : ∀ k ∈ B, |v k| ≤ 1) (hg : ∀ r ∈ S, |g r| ≤ 1)
    (hc : ∀ q ∈ chenOuter Q, ∀ s:ℕ, ∑ n ∈ B, |column S g M P q s n| ≤ K/q) :
    |mixedAxis B S v g M Q P l| ≤ 12*K*N*(log x)^2:=by
  have hq (q:ℕ) (hq:q ∈ chenOuter Q):0 < q ∧ (q:ℝ) ≤ N:=by
    obtain ⟨h₁,h₂⟩:=mem_Icc.mp (mem_filter.mp hq).1
    exact ⟨h₁,(Nat.cast_le.mpr h₂).trans ((Nat.floor_le hQ).trans hQN)⟩
  have hO:=harmonic hx hl (S:=chenOuter Q)
    (fun q h => ⟨(hq q h).1,(hq q h).2.trans hNx⟩)
  have hI:=harmonic hx hl hS
  rw [paired_eq B S v g M Q P l (fun s hs => (hS s hs).1)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ chenOuter Q, ∑ s ∈ S,1/(s:ℝ)*(K/q*(3*N)):=by
      refine sum_le_sum fun q h => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
      rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg s:(0:ℝ) ≤ s)]
      exact mul_le_mul (div_le_div_of_nonneg_right (hg s hs) (Nat.cast_nonneg _))
        (local_paired_bound hN hl₀ hlN hv (hq q h).1 (hq q h).2 (hc q h s)) (abs_nonneg _) (by positivity)
    _ = (∑ q ∈ chenOuter Q,1/(q:ℝ))*(∑ s ∈ S,1/(s:ℝ))*(K*(3*N)):=by
      simp only [sum_mul,mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun s _ => by ring
    _ ≤ (2*log x)*(2*log x)*(K*(3*N)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hO hI (by positivity) (by linarith)) (by positivity)
    _ = _ := by ring
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1DoubleNarrow -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two
namespace Mixed
theorem eventually_fine (hInterval : ∃ C > (0:ℝ), Weil C) (A:ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ {t ν L:ℝ} {i:ℕ} {B S:Finset ℕ} {v g:ℕ → ℝ},
    Profile t ν L → B ⊆ span (x^ν) →
    (∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ x^L) → (∀ r ∈ S,Nat.log 2 r = i) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) → ∀ l:ℕ,0 < l → (l:ℝ) ≤ 2*x^(ν-7*pad/8) →
    |mixedAxis B S v g (x^(1-ν)) (x^(ν-pad)) (x^(pad/4)) l| ≤ K*(x*x^(ν-7*pad/8))/(log x)^A:=by
  obtain ⟨C,hC,hW⟩:=hInterval
  obtain ⟨W,hw,hf⟩:=fourier_exists
  have hK:=rowCost_pos hw hC
  have hpad:0 < pad/4:=by linarith only [pad_range.1]
  refine ⟨12*rowCost W C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (half_pos pad_range.1)).eventually_ge_atTop 4,
    small_divisors hpad,eventually_log_pow_le (A+2) hpad] with x hx hl hxl hτ hh
  intro t ν L i B S v g p hB hS hi hv hg l hl₀ hlN
  have hx₀:=zero_lt_one.trans hx
  have hD:0 < gain x:=by unfold gain; positivity
  obtain ⟨hQ,_,hNx,_,hL,_⟩:=p.scales hx
  have hqn':=rpow_le_rpow_of_exponent_le hx.le (show ν-pad ≤ ν-7*pad/8 by linarith only [pad_range.1])
  have hn':=rpow_le_rpow_of_exponent_le hx.le (show ν-7*pad/8 ≤ ν by linarith only [pad_range.1])
  refine le_trans ?_ (gain_price hx hK (ν:=ν-7*pad/8) hh)
  apply local_mixed_sum hx hl (by positivity) (by positivity) (zero_le_one.trans hQ) hqn' (hn'.trans hNx)
    (fun s hs => ⟨(hS s hs).1,(hS s hs).2.trans hL⟩) hl₀ hlN hv hg
  intro q hq s
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    simp only [column,sum_empty,abs_zero,sum_const_zero]
    positivity
  obtain ⟨R,hR,hRL,hs⟩:=dyad_range h hS hi
  obtain ⟨hq₀,hq'⟩:=mem_Icc.mp (mem_filter.mp hq).1
  exact column_first hx hxl p hC hW hq₀
    ((Nat.cast_le.mpr hq').trans (Nat.floor_le (zero_le_one.trans hQ))) hR hRL hs hτ hw hf hg hB s
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
end
open Filter Finset Real H1Tail H1Tail.TypeIII H1LowTail H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform

namespace TailMixedProof
namespace TailBalancedMixed

private theorem explicit_window (M Z:ℝ) (c:ℕ→ℕ→ℕ→ℕ→ℤ)
    (hc : ∀ d e n k:ℕ,WCompatible d e n k →
      Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))
    (d e n k:ℕ) (hd:0<d) (he:0<e) :
    chenShiftWindow M Z (-2) d e n k =
      let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
      let R (d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
      if R d e n k then
   let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
   (∑ a∈Icc (-H) H,if a=0 then 0 else
     (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
       fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
   else 0:=by
  have hb:(⇑dyadicCutoffSchwartz:ℝ→ℂ) =
      fun y => ((⟨1/2,1,by norm_num,by norm_num⟩:ContDiffBump (3/2:ℝ)) y:ℂ):=by
    funext y
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  dsimp only
  by_cases h:WCompatible d e n k
  · have hPhase:=wPhase_circle_eq_of_modEq (Nat.lcm_pos hd he)
      (((productCRTResidue_spec (-2) h).2.2 _).mp (hc d e n k h))
    have hPrint:n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k:=h
    simp only [chenShiftWindow,chenCut,wPoissonFrequency,if_pos h,if_pos hPrint,
      dyadicCutoffPoissonRemainder,SchwartzMap.fourier_coe,hb,hPhase]
  · have hPrint : ¬(n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k):=h
    simp only [chenShiftWindow,if_neg h,if_neg hPrint]



theorem checkedA3 (hInterval : ∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
  ‖∑ i∈Finset.Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
    if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*Real.sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ)) :
  ∀ A:ℕ,∃ K>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ)(i:ℕ),
  (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,Nat.log 2 r=i)→(∀ r∈U,|g r|≤1)→
  let M:=x^(1-v);let Q:=x^(v-1/2000000000);let Z:=x^(1/8000000000:ℝ);
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→
  Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let F(d e n k:ℕ):ℝ:=if R d e n k then
  let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
  (∑ a∈Icc (-H) H,if a=0 then 0 else
  (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
  fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
  else 0;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ)(l:ℕ),B⊆Ioc ⌊x^v⌋₊ ⌊2*x^v⌋₊→(∀ n∈B,|h n|≤1)→0<l→(l:ℝ)≤2*x^(v-7/16000000000)→
  |∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),∑ n∈B,∑ r∈U,∑ k∈B,∑ s∈U,
  if n/l=k/l∧n.Coprime k∧r.Coprime s∧n.Coprime r∧k.Coprime s then
  (q:ℝ)*(h n*h k)*(g r*g s)*1/(s:ℝ)*F (q*r) q n k else 0|≤K*x*x^(v-7/16000000000)/(log x)^A := by
  intro A
  obtain ⟨K,hK,h⟩:=Mixed.eventually_fine hInterval A
  refine ⟨K,hK,h.mono ?_⟩
  intro x hx
  dsimp only
  intro t v L ht ht' htv hL hLex hv U g i hU hi hg c hc B h l hLocus hh hl hlN
  have hGap:gap = (1:ℝ)/2000000/500:=by norm_num [gap,slack,κ]
  have hPad:pad = (1:ℝ)/2000000000:=by norm_num [pad,gap,slack,κ]
  have hCut:pad/4 = (1:ℝ)/8000000000:=by rw [hPad]; ring
  have hFine:7*pad/8 = (7:ℝ)/16000000000:=by rw [hPad]; ring
  have hProfile:Profile t v L:=⟨ht,ht',htv,hv,hL,by simpa only [hGap,κ] using hLex⟩
  have hLocus':B⊆Mixed.span (x^v):=hLocus
  have hBound:=hx hProfile hLocus' hU hi hh hg l hl (by simpa only [hFine] using hlN)
  rw [← mixed_factor B U h g _ _ _ _ (fun r hr => (hU r hr).1)] at hBound
  let M:=x^(1-v)
  let Q:=x^(v-1/2000000000)
  let Z:=x^(1/8000000000:ℝ)
  have hOuterScale:x^(v-pad) = Q:=by
    simp only [hPad,Q]
  have hFrequencyScale:x^(pad/4) = Z:=by
    simp only [hCut,Z]
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let R (d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
  let F (d e n k:ℕ):ℝ:=if R d e n k then
   let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
   (∑ a∈Icc (-H) H,if a=0 then 0 else
     (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
       fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
   else 0
  change |∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),∑ n∈B,∑ r∈U,∑ k∈B,∑ s∈U,
   if n/l=k/l∧n.Coprime k∧r.Coprime s∧n.Coprime r∧k.Coprime s then
     (q:ℝ)*(h n*h k)*(g r*g s)*1/(s:ℝ)*F (q*r) q n k else 0|≤_
  have hOuter:chenOuter Q = (Icc 1 ⌊Q⌋₊).filter (fun q:ℕ => q.Coprime 2):=by
    unfold chenOuter
    exact filter_congr fun q _ => Nat.coprime_comm
  have he:chenFreeSum B U h g Q l (fun q r s n k => 
      1/(s:ℝ)*chenShiftWindow M Z (-2) (q*r) q n k) = ∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),∑ n∈B,∑ r∈U,∑ k∈B,∑ s∈U,
   if n/l=k/l∧n.Coprime k∧r.Coprime s∧n.Coprime r∧k.Coprime s then
     (q:ℝ)*(h n*h k)*(g r*g s)*1/(s:ℝ)*F (q*r) q n k else 0:=by
    rw [chenFreeSum,hOuter]
    refine sum_congr rfl fun q hq => sum_congr rfl fun n _ => sum_congr rfl fun r hr =>
      sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
    have hq₀:=(mem_Icc.mp (mem_filter.mp hq).1).1
    have hW:=explicit_window M Z c hc (q*r) q n k (Nat.mul_pos hq₀ (hU r hr).1) hq₀
    simp only [chenFreeGate,hW,F,b,R,div_eq_mul_inv,mul_assoc,one_mul,mul_one]
  rw [← he]
  simpa only [hOuterScale,hFrequencyScale,hFine,M,mul_assoc] using hBound

end TailBalancedMixed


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

end TailMixedProof

end H1MixedFourierLeaf

section
/-!
Return the fine-block bound from translated reciprocal rows.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

namespace TailBalancedFineLibrary
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace TailBalancedFine
private structure Inputs : Prop where
  estimate : let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
    ∀ e>(0:ℝ),∀ k:ℕ,∃ V≥(0:ℝ),∃ W>(0:ℝ),∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)),
    let Q:=T.image Prod.fst
    let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
    4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→
    (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→
    (∀ q:Q,let u:=q.val.1;let s:=q.val.2
     1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
     ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→
    (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→∀ g:(ℕ×ℕ)×ℤ→ℂ,
    ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2
      ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)*
      if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤
      V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*(W*D*E)
  large : ∀ᶠ x:ℝ in atTop,18≤x∧4096≤x^(1/32000000000:ℝ)∧
   1+log (x^8)≤x^(1/32000000000:ℝ)∧
   ∀ n:ℕ,0<n→(n:ℝ)≤x^2→(n.divisors.card:ℝ)≤x^(1/32000000000:ℝ)
end TailBalancedFine
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Spectrum
end H1Spectrum
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
private def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
private def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
private def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
private def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
end AnalyticNumberTheory.Mertens
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
private def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
private def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
private def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m
theorem wPhaseInverse_spec {n m : ℕ} (h : n.Coprime m) :
    Int.ModEq m ((n : ℤ) * wPhaseInverse n m) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith
theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1BTypeIIIDivisorSubpower -/
section
/-! Uniform positive-power envelopes for the actual ordered divisor
function and for the original marked coefficient labels. -/

open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

namespace H1Tail.TypeIII

private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega

private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]

private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]

private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

/-- The ordinary divisor count has an arbitrarily small positive-power
envelope. Only primes below the fixed cutoff contribute a constant. -/
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]

private theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k := by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d : ℕ) (hd : d ∈ n.divisors) : fouvryTau 2 d ≤ fouvryTau 2 n := by
      rw [fouvryTau_two, fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd), hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors, (fouvryTau 2 n)^k := by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k := by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two, pow_succ, mul_comm]

/-- The fixed-order ordered divisor function has a uniform subpower bound. -/
theorem fouvryTau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hτ : fouvryTau 0 n ≤ 1 := by
      rw [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n : ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ : ℝ := δ/((k : ℝ)+1)
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hρk : ρ*(k : ℝ) ≤ δ := by
      change (δ/((k : ℝ)+1))*(k : ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n : ℝ)^k := by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n : ℝ)^ρ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n : ℝ)^(ρ*(k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hn₀, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)

/-- Any real positive power of a fixed ordered divisor function
is bounded by any prescribed positive power of its integer argument. -/
theorem fouvryTau_rpow_subpower (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A, Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n : ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hA.ne']

theorem divisors_card_rpow_subpower {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ)^A ≤ C*(n : ℝ)^ε := by
  simpa only [fouvryTau_two] using fouvryTau_rpow_subpower 2 hA hε
end H1Tail.TypeIII
end
end

/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
private def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
end H1LowTail
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuEdgeBV -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Tail.Uniform
private def edge : ℝ := 2/5-1/100000000
end H1Tail.Uniform
end
end
/- H1WuTwoProfile -/
section
noncomputable section
open Filter Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def slack : ℝ := κ/10
private def gap : ℝ := 2*(slack/100)
private def width (t v : ℝ) : Prop := v ≤ 1-(2-t)/3-gap
private structure Profile (t v L : ℝ) : Prop where
  lo : 1/3 ≤ t
  hi : t ≤ Uniform.edge
  short : t+19*κ/1000 ≤ v
  half : v ≤ 1/2
  pos : 0 ≤ L
  inner : L ≤ (2-t)/3-κ-v+gap
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuRowIntervals -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Transfer
private def rowSign (b : Bool) : ℝ := if b then 1 else -1
private theorem rowSign_abs (b : Bool) : |rowSign b| = 1 := by
  cases b <;> simp [rowSign]
private theorem rowSign_mul_self (b : Bool) : rowSign b * rowSign b = 1 := by
  cases b <;> simp [rowSign]
private theorem rowSign_not (b : Bool) : rowSign (!b) = -rowSign b := by
  cases b <;> simp [rowSign]
private theorem sum_rowSign_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ σ : ι → Bool, rowSign (σ i) * rowSign (σ j)) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [rowSign_mul_self]
  · let flip (σ : ι → Bool) := Function.update σ i (!σ i)
    have hFlip : Function.Involutive flip := by
      intro σ
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip]
      · simp [flip, Function.update_of_ne hk]
    let F (σ : ι → Bool) := rowSign (σ i) * rowSign (σ j)
    have hVal (σ : ι → Bool) : F (flip σ) = -F σ := by
      simp only [F, flip, Function.update_self, Function.update_of_ne (Ne.symm h), rowSign_not, neg_mul]
    let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip, flip, hFlip, hFlip⟩
    have hSum : (∑ σ, F σ) = ∑ σ, -F σ :=
      Fintype.sum_equiv e F (fun σ => -F σ) (by
        intro σ
        change F σ = -F (flip σ)
        rw [hVal, neg_neg])
    rw [sum_neg_distrib] at hSum
    rw [if_neg h]
    change (∑ σ, F σ) = 0
    linarith only [hSum]
theorem signedRowSum_matching_le {α β ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset α) (B : Finset β) (F : α → β → ℝ) (f : α → ι) (g : β → ι)
    {K : ℝ}
    (hSigned : ∀ (u : α → ℝ) (v : β → ℝ), (∀ a ∈ A, |u a| ≤ 1) →
      (∀ b ∈ B, |v b| ≤ 1) → |∑ a ∈ A, ∑ b ∈ B, u a * v b * F a b| ≤ K)
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ a ∈ A, |u a| ≤ 1) (hv : ∀ b ∈ B, |v b| ≤ 1) :
    |∑ a ∈ A, ∑ b ∈ B, if f a = g b then u a * v b * F a b else 0| ≤ K := by
  let C : ℝ := Fintype.card (ι → Bool)
  have hC : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  let J (σ : ι → Bool) :=
    ∑ a ∈ A, ∑ b ∈ B, (u a * rowSign (σ (f a))) * (v b * rowSign (σ (g b))) * F a b
  let D := ∑ a ∈ A, ∑ b ∈ B, if f a = g b then u a * v b * F a b else 0
  have hJ (σ : ι → Bool) : |J σ| ≤ K := by
    apply hSigned
    · intro a ha
      rw [abs_mul, rowSign_abs, mul_one]
      exact hu a ha
    · intro b hb
      rw [abs_mul, rowSign_abs, mul_one]
      exact hv b hb
  have hD : (∑ σ, J σ) = C * D := by
    unfold J D
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro b _
    have hSplit (σ : ι → Bool) :
        (u a * rowSign (σ (f a))) * (v b * rowSign (σ (g b))) * F a b =
          (rowSign (σ (f a)) * rowSign (σ (g b))) * (u a * v b * F a b) := by ring
    simp_rw [hSplit]
    rw [← sum_mul, sum_rowSign_mul]
    split_ifs <;> simp [C]
  change |D| ≤ K
  apply (mul_le_mul_iff_of_pos_left hC).mp
  calc
    C * |D| = |∑ σ, J σ| := by rw [hD, abs_mul, abs_of_pos hC]
    _ ≤ ∑ σ, |J σ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : ι → Bool, K := sum_le_sum fun σ _ => hJ σ
    _ = C * K := by simp only [sum_const, nsmul_eq_mul, card_univ, C]
theorem signedRowSum_lt_le {α β : Type*}
    (A : Finset α) (B : Finset β) (F : α → β → ℝ) {K : ℝ}
    (hSigned : ∀ (u : α → ℝ) (v : β → ℝ), (∀ a ∈ A, |u a| ≤ 1) →
      (∀ b ∈ B, |v b| ≤ 1) → |∑ a ∈ A, ∑ b ∈ B, u a * v b * F a b| ≤ K)
    (d : ℕ) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < 2 ^ d) (hg : ∀ b ∈ B, g b < 2 ^ d)
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ a ∈ A, |u a| ≤ 1) (hv : ∀ b ∈ B, |v b| ≤ 1) :
    |∑ a ∈ A, ∑ b ∈ B, if f a < g b then u a * v b * F a b else 0| ≤ (d : ℝ) * K := by
  induction d generalizing f g with
  | zero =>
    have hZero (a : α) (ha : a ∈ A) (b : β) (hb : b ∈ B) : ¬f a < g b := by
      have h₁ := hf a ha
      have h₂ := hg b hb
      simp only [pow_zero] at h₁ h₂
      omega
    have h : (∑ a ∈ A, ∑ b ∈ B, if f a < g b then u a * v b * F a b else 0) = 0 := by
      apply sum_eq_zero
      intro a ha
      exact sum_eq_zero fun b hb => if_neg (hZero a ha b hb)
    simp [h]
  | succ d ih =>
    let f' (a : α) := f a / 2
    let g' (b : β) := g b / 2
    have hf' (a : α) (ha : a ∈ A) : f' a < 2 ^ d := by
      have h := hf a ha
      rw [pow_succ] at h
      change f a / 2 < _
      omega
    have hg' (b : β) (hb : b ∈ B) : g' b < 2 ^ d := by
      have h := hg b hb
      rw [pow_succ] at h
      change g b / 2 < _
      omega
    let idx (k : ℕ) : Fin (2 ^ d + 1) := ⟨min k (2 ^ d), Nat.lt_succ_of_le (min_le_right ..)⟩
    let u' (a : α) := if f a % 2 = 0 then u a else 0
    let v' (b : β) := if g b % 2 = 1 then v b else 0
    have hu' (a : α) (ha : a ∈ A) : |u' a| ≤ 1 := by
      dsimp only [u']
      split_ifs <;> simp [hu a ha]
    have hv' (b : β) (hb : b ∈ B) : |v' b| ≤ 1 := by
      dsimp only [v']
      split_ifs <;> simp [hv b hb]
    have hCell (a : α) (ha : a ∈ A) (b : β) (hb : b ∈ B) :
        (if f a < g b then u a * v b * F a b else 0) =
          (if f' a < g' b then u a * v b * F a b else 0) +
            (if idx (f' a) = idx (g' b) then u' a * v' b * F a b else 0) := by
      have hEq : idx (f' a) = idx (g' b) ↔ f' a = g' b := by
        rw [Fin.ext_iff]
        change min (f' a) (2 ^ d) = min (g' b) (2 ^ d) ↔ _
        rw [min_eq_left (hf' a ha).le, min_eq_left (hg' b hb).le]
      rw [if_congr hEq rfl rfl]
      dsimp only [f', g', u', v']
      split_ifs <;> first | omega | simp
    have hSum :
        (∑ a ∈ A, ∑ b ∈ B, if f a < g b then u a * v b * F a b else 0) =
          (∑ a ∈ A, ∑ b ∈ B, if f' a < g' b then u a * v b * F a b else 0) +
            (∑ a ∈ A, ∑ b ∈ B,
              if idx (f' a) = idx (g' b) then u' a * v' b * F a b else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b hb => hCell a ha b hb
    rw [hSum]
    exact (abs_add_le _ _).trans <| (add_le_add (ih f' g' hf' hg')
      (signedRowSum_matching_le A B F (idx ∘ f') (idx ∘ g') hSigned u' v' hu' hv')).trans_eq
        (by rw [Nat.cast_succ]; ring)
end H1Transfer
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCuts -/
section
noncomputable section
open Finset H1Transfer
open scoped Classical
namespace H1Tail
variable {α β : Type*} {A : Finset α} {B : Finset β}
private def ChenNested (A : Finset α) (B : Finset β) (P : α → β → Prop) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, (∀ b ∈ B, P a b → P a' b) ∨ (∀ b ∈ B, P a' b → P a b)
private def ChenSignedBound (A : Finset α) (B : Finset β) (F : α → β → ℝ) (K : ℝ) : Prop :=
  ∀ (u : α → ℝ) (v : β → ℝ), (∀ a ∈ A, |u a| ≤ 1) → (∀ b ∈ B, |v b| ≤ 1) →
    |∑ a ∈ A, ∑ b ∈ B, u a*v b*F a b| ≤ K
private def chenRankBits (A : Finset α) : ℕ := Nat.log 2 A.card+1
theorem ChenNested.rank {P : α → β → Prop} (h : ChenNested A B P) :
    ∃ (f : α → ℕ) (g : β → ℕ), (∀ a ∈ A, f a < 2^chenRankBits A) ∧
      (∀ b ∈ B, g b < 2^chenRankBits A) ∧ ∀ a ∈ A, ∀ b ∈ B, P a b ↔ f a < g b := by
  let U (a : α) := A.filter fun a' => ∃ b ∈ B, P a' b ∧ ¬ P a b
  let V (b : β) := A.filter fun a => P a b
  have hA : A.card < 2^chenRankBits A := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨fun a => (U a).card,fun b => (V b).card,
    fun a _ => (card_filter_le _ _).trans_lt hA,fun b _ => (card_filter_le _ _).trans_lt hA,?_⟩
  intro a ha b hb
  constructor
  · intro hp
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro a' ha'
      obtain ⟨ha',b',hb',hp',hn⟩ := mem_filter.mp ha'
      refine mem_filter.mpr ⟨ha',?_⟩
      rcases h a ha a' ha' with h₁ | h₂
      · exact h₁ b hb hp
      · exact (hn (h₂ b' hb' hp')).elim
    · intro hsub
      obtain ⟨_,b',_,hp',hn⟩ := mem_filter.mp (hsub (mem_filter.mpr ⟨ha,hp⟩))
      exact hn hp'
  · intro hlt
    by_contra hn
    apply hlt.not_ge
    apply card_le_card
    intro a' ha'
    obtain ⟨ha',hp⟩ := mem_filter.mp ha'
    exact mem_filter.mpr ⟨ha',b,hb,hp,hn⟩
theorem ChenSignedBound.cut {F : α → β → ℝ} {K : ℝ} (h : ChenSignedBound A B F K)
    {P : α → β → Prop} (hp : ChenNested A B P) :
    ChenSignedBound A B (fun a b => if P a b then F a b else 0) ((chenRankBits A:ℝ)*K) := by
  obtain ⟨f,g,hf,hg,hiff⟩ := hp.rank
  intro u v hu hv
  refine le_trans (le_of_eq ?_) (signedRowSum_lt_le A B F h (chenRankBits A) f g hf hg u v hu hv)
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases hh : P a b
  · simp [hh,(hiff a ha b hb).mp hh]
  · simp [hh,mt (hiff a ha b hb).mpr hh]
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchDyads -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open scoped Classical
namespace H1Tail
variable {α β : Type*}
private def chenSwitchBits (x : ℝ) := Nat.log 2 (⌊2*x⌋₊+2)+1
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchPayment -/
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer H1Head.Pascadi TwinH2.PrimeConditions
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem chenSwitchBits_le {x : ℝ} (hx : 4 ≤ x) (hl : 1 ≤ log x) :
    (chenSwitchBits x:ℝ) ≤ (1+2/log 2)*log x := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hf := Nat.floor_le (by linarith only [hx] : (0:ℝ) ≤ 2*x)
  have hp : (2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ x^2 := by
    have h : (2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ ((⌊2*x⌋₊+2:ℕ):ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show ⌊2*x⌋₊+2 ≠ 0 by omega)
    push_cast at h
    nlinarith only [hf,h,hx]
  have hlo := log_le_log (by positivity) hp
  rw [log_pow,log_pow] at hlo
  push_cast at hlo
  have hh : (Nat.log 2 (⌊2*x⌋₊+2):ℝ) ≤ 2/log 2 * log x := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h₂).mpr hlo
  unfold chenSwitchBits
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith only [hh,hl]
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCutoff -/
section
noncomputable section
open Finset Real Filter BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail
private def chenCut (M P : ℝ) (D : ℕ) : ℕ := ⌊P*(D:ℝ)/M⌋₊
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquare -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ComplexConjugate FourierTransform
namespace H1LowTail
private def fouvrySmallFactorProductPhase (b r : ℕ) (key : (ℕ × ℕ) × ℤ) : ℂ :=
  if (b*key.1.1).Coprime (r*key.1.2) then
    fourier 1 (((key.2 : ℝ)*(wPhaseInverse (b*key.1.1) (r*key.1.2) : ℝ)/
      ((r : ℝ)*key.1.2) : ℝ) : UnitAddCircle)
  else 0
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSignedReturn -/
section
section
noncomputable section
open Finset Real H1.ShortC2
open scoped ContDiff
namespace H1LowTail
private def fouvrySmallFactorNonzero (M : ℕ) := (Icc (-(M:ℤ)) (M:ℤ)).erase 0
end H1LowTail
end
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSparse -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
private def fouvrySmallFactorActive (d : ℕ) (Z : Finset ((ℕ × ℕ) × ℤ)) :=
  Z.filter (fun p => p.2 ≠ 0 ∧ (d*p.1.1).Coprime p.1.2)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSmoothing -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
private def fouvrySmallFactorLeft (C : ℝ) := ⌈C/2⌉₊
private def fouvrySmallFactorRight (C : ℝ) := ⌊3*C⌋₊
theorem fouvrySmallFactor_dyadic_support (u : ℝ) (hu : u ∉ Set.Icc (1/2:ℝ) 3) :
    dyadicCutoff u = 0 := by
  by_contra h
  exact hu (dyadicCutoff_tsupport_subset (subset_closure
    (show u ∈ Function.support dyadicCutoff from h)))
theorem fouvrySmallFactor_endpoints {C : ℝ} (hC : 1 ≤ C) :
    let l := fouvrySmallFactorLeft C
    let b := fouvrySmallFactorRight C
    0 < l ∧ l ≤ b ∧ C/2 ≤ (l:ℝ) ∧ (b:ℝ) ≤ 3*C ∧ (b:ℝ)/l ≤ 6 := by
  intro l b
  have hC₀ := zero_lt_one.trans_le hC
  have hleft : C/2 ≤ (l:ℝ) := Nat.le_ceil _
  have hright : (b:ℝ) ≤ 3*C := Nat.floor_le (by positivity)
  have hl₀ : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) hleft
  refine ⟨Nat.cast_pos.mp hl₀,Nat.le_floor ?_,hleft,hright,(div_le_iff₀ hl₀).mpr ?_⟩
  · have hlt : (l:ℝ) < C/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt,hC]
  · linarith only [hleft,hright]
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchRowMass -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
private def chenOuter (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime 2 q)
end H1Tail
end
end
/- H1WuTwoCovered -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def Upper (t v : ℝ) : Prop := 4/9-κ/2 ≤ v ∧ ¬width t v
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSpacing -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem spaced_card {V : Finset ℕ} {A L D : ℕ} (hD : 0 < D)
    (hV : ∀ k ∈ V, A ≤ k ∧ k ≤ A+L)
    (hp : ∀ k ∈ V, ∀ j ∈ V, k ≤ j → D ∣ j-k) :
    (V.card:ℝ) ≤ (L:ℝ)/D+1 := by
  let f (k : ℕ) := (k-A)/D
  have he (k : ℕ) (hk : k ∈ V) (j : ℕ) (hj : j ∈ V) (hkj : k ≤ j)
      (hf : f k = f j) : k = j := by
    have h₁ := (hV _ hk).1
    have h₂ := (hV _ hj).1
    have h : k-A ≡ j-A [MOD D] := by
      apply (Nat.modEq_iff_dvd' (Nat.sub_le_sub_right hkj A)).mpr
      rw [show j-A-(k-A) = j-k by omega]
      exact hp k hk j hj hkj
    have hm : (k-A)%D+D*((k-A)/D) = (j-A)%D+D*((j-A)/D) := by
      rw [show (k-A)%D = (j-A)%D from h,show (k-A)/D = (j-A)/D from hf]
    rw [Nat.mod_add_div,Nat.mod_add_div] at hm
    omega
  have hi : Set.InjOn f V := by
    intro k hk j hj hf
    rcases le_total k j with h|h
    · exact he _ hk _ hj h hf
    · exact (he _ hj _ hk h hf.symm).symm
  have hsub : V.image f ⊆ range (L/D+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have hk' := hV k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k-A ≤ L)))
  have hcard : V.card ≤ L/D+1 := (card_image_iff.mpr hi).symm.trans_le
    ((card_le_card hsub).trans_eq (card_range _))
  have hdiv : ((L/D:ℕ):ℝ) ≤ (L:ℝ)/D := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hD)).mpr
    exact_mod_cast Nat.div_mul_le_self L D
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; gcongr)
theorem block_interval {L : ℕ} (hL : 0 < L) (n k : ℕ) (h : n/L = k/L) :
    L*(n/L) ≤ k ∧ k ≤ L*(n/L)+L := by
  rw [h]
  have := Nat.mod_lt k hL
  have := Nat.mod_add_div k L
  omega
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideFold -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1Head.Pascadi H1AWu
private def pad : ℝ := gap/2
theorem pad_range : 0 < pad ∧ pad < 1/8 := by norm_num [pad,gap,slack,κ]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCost -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem card_scale {S : Finset ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    (hS : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ Z) : (S.card:ℝ) ≤ Z := by
  have hsub : S ⊆ Icc 1 ⌊Z⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs : S.card ≤ ⌊Z⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)
theorem harmonic_inner {x : ℝ} (hx : 1 < x) (hl : 1 ≤ log x)
    {U : Finset ℕ} {g : ℕ → ℝ} (hU : ∀ r ∈ U, 0 < r ∧ (r:ℝ) ≤ x)
    (hg : ∀ r ∈ U, |g r| ≤ 1) :
    |∑ r ∈ U, g r/(r:ℝ)| ≤ 2*log x := by
  have hX : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
  have hX' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hX
  have hs : U ⊆ Icc 1 ⌊x⌋₊ := fun r hr => mem_Icc.mpr ⟨(hU r hr).1,Nat.le_floor (hU r hr).2⟩
  calc
    _ ≤ ∑ r ∈ U, 1/(r:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      exact div_le_div_of_nonneg_right (hg _ hr) (Nat.cast_nonneg _)
    _ ≤ ∑ r ∈ Icc 1 ⌊x⌋₊, 1/(r:ℝ) := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ 1+log ⌊x⌋₊ := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log _
    _ ≤ _ := by linarith only [hl,log_le_log (zero_lt_one.trans_le hX') (Nat.floor_le (zero_lt_one.trans hx).le)]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchReciprocal -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
theorem chenCommonInverse {q r s n k : ℕ} (hc : WCompatible (q*r) (q*s) n k)
    (hrs : r.Coprime s) (hnk : n.Coprime k) : (k*r).Coprime (n*s) := by
  have hnr := (Nat.coprime_mul_iff_right.mp hc.1).2
  have hks := (Nat.coprime_mul_iff_right.mp hc.2.1).2
  exact (hnk.symm.mul_right hks).mul_left (hnr.symm.mul_right hrs)
theorem chenPhase_integer {q r s n k : ℕ} (hq : 0 < q)
    (hinv : (k*r).Coprime (n*s)) {a b f u v : ℤ}
    (hu : b*n-a = (q:ℤ)*r*u) (hv : b*k-a = (q:ℤ)*s*v) (hf : (n:ℤ)-k = q*f) :
    Int.ModEq (n*s:ℕ) u (a*f*wPhaseInverse (k*r) (n*s)) := by
  have hz : u*(k*r:ℕ)-a*f = (n*s:ℕ)*v := by
    apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
    push_cast
    linear_combination -(k:ℤ)*hu + (n:ℤ)*hv + a*hf
  have hm : Int.ModEq (n*s:ℕ) (a*f) (u*(k*r:ℕ)) := Int.modEq_iff_dvd.mpr ⟨v,hz⟩
  have h₁ := hm.mul_right (wPhaseInverse (k*r) (n*s))
  have h₂ := (wPhaseInverse_spec hinv).mul_left u
  rw [← mul_assoc,mul_one] at h₂
  exact (h₁.trans h₂).symm
theorem chenCommonPhase {q r s n k : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hn : 0 < n) (hc : WCompatible (q*r) (q*s) n k) (hrs : r.Coprime s)
    (hnk : n.Coprime k) {f : ℤ} (hf : (n:ℤ)-k = q*f) (a : ℤ) :
    let b := productCRTResidue (q*r) (q*s) n k a
    (((b:ℝ)/((q*r).lcm (q*s):ℝ) : ℝ) : UnitAddCircle) =
      (((a:ℝ)*f*wPhaseInverse (k*r) (n*s)/((n:ℝ)*s):ℝ) : UnitAddCircle)+
        (((a:ℝ)/((n:ℝ)*q*r*s):ℝ) : UnitAddCircle) := by
  intro b
  obtain ⟨hb,hb',_⟩ := productCRTResidue_spec a hc
  obtain ⟨u,hu⟩ := hb.symm.dvd
  obtain ⟨v,hv⟩ := hb'.symm.dvd
  change b*n-a = ((q*r:ℕ):ℤ)*u at hu
  change b*k-a = ((q*s:ℕ):ℤ)*v at hv
  rw [Nat.cast_mul] at hu hv
  have he := wPhase_circle_eq_of_modEq (Nat.mul_pos hn hs)
    (chenPhase_integer hq (chenCommonInverse hc hrs hnk) hu hv hf)
  push_cast at he
  have hu' : (b:ℝ)*n-a = (q:ℝ)*r*u := by exact_mod_cast hu
  have hreal : (b:ℝ)/((q*r).lcm (q*s):ℝ) =
      (u:ℝ)/((n:ℝ)*s)+(a:ℝ)/((n:ℝ)*q*r*s) := by
    rw [Nat.lcm_mul_left,hrs.lcm_eq_mul]
    push_cast
    field_simp
    linarith only [hu']
  rw [hreal,AddCircle.coe_add,he]
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchShift -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
private def chenShiftWindow (M P : ℝ) (a : ℤ) (d e n k : ℕ) : ℝ :=
  let H := chenCut M P (d.lcm e)
  if WCompatible d e n k then
    (∑ h ∈ Icc (-(H:ℤ)) H, wPoissonFrequency M a d e n k h).re else 0
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchFree -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
private def chenFreeGate (L r s n k : ℕ) : Prop :=
  n/L = k/L ∧ n.Coprime k ∧ r.Coprime s ∧
    n.Coprime r ∧ k.Coprime s
private def chenFreeSum (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (L : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S,
    ∑ k ∈ B, ∑ s ∈ S,
      if chenFreeGate L r s n k then (q:ℝ)*(v n*v k)*(g r*g s)*F q r s n k else 0
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchAffine -/
section
noncomputable section
open Finset Real MeasureTheory
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1Tail
theorem chenAffineIntegral {q : ℝ} (hq : 0 < q) (δ : ℝ) (f : ℝ → ℂ) :
    (∫ y : ℝ, f y) = q • ∫ τ : ℝ, f (q*τ+δ) := by
  have he := Measure.integral_comp_mul_left (fun y : ℝ => f (y+δ)) q
  rw [he,integral_add_right_eq_self,abs_of_pos (inv_pos.mpr hq),smul_smul,mul_inv_cancel₀ hq.ne',one_smul]
theorem chenFourier_char (h : ℤ) (z : UnitAddCircle) (t w δ : ℝ) :
    Complex.exp (((-2*π*t*(w*h):ℝ):ℂ)*Complex.I) *
        fourier h (z+((δ*w:ℝ):UnitAddCircle)) =
      fourier h ((-(t-δ)*w:ℝ):UnitAddCircle)*fourier h z := by
  have ha (x y : UnitAddCircle) : fourier h (x+y) = fourier h x*fourier h y := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [ha,mul_comm (fourier h z),← mul_assoc]
  congr 1
  rw [fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem chenFourier_affine {q : ℝ} (hq : 0 < q) (m δ : ℝ) (z : UnitAddCircle) (h : ℤ) :
    (m/q) • (𝓕 dyadicCutoffSchwartz) (m/q*h) * fourier h (z+((δ*(m/q):ℝ):UnitAddCircle)) =
      m • ∫ τ : ℝ, (dyadicCutoff (q*τ+δ):ℂ)*
        (fourier h ((-m*τ:ℝ):UnitAddCircle)*fourier h z) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    chenAffineIntegral hq δ,smul_smul,div_mul_cancel₀ _ hq.ne',smul_mul_assoc,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with τ
  rw [smul_eq_mul,dyadicCutoffSchwartz_apply,mul_right_comm,mul_comm _ (dyadicCutoff _:ℂ)]
  have ht : -(q*τ+δ-δ)*(m/q) = -m*τ := by field_simp; ring
  rw [chenFourier_char,ht]
end H1Tail
end
end
/- H1WuEqualContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem eventually_log_pow_le (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (log x)^A ≤ x^η := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) hη).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hm hx
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul] using hm
theorem Profile.inner_le_one {t ν L : ℝ} (p : Profile t ν L) : L ≤ 1 := by
  have h := p.inner
  unfold gap slack at h
  linarith only [h,p.lo,p.short,κ_pos]
theorem short_size {x ν : ℝ} {B : Finset ℕ}
    (hB : B ⊆ (fullLevelShortSupport x ν).filter Squarefree) :
    ∀ n ∈ B, 0 < n ∧ (n:ℝ) ≤ 2*x^ν := by
  intro n hn
  obtain ⟨hi,_,hu,_⟩ := mem_filter.mp (mem_filter.mp (hB hn)).1
  exact ⟨(mem_Icc.mp hi).1,hu⟩
theorem Profile.scales {t ν L x : ℝ} (p : Profile t ν L) (hx : 1 < x) :
    1 ≤ x^(ν-pad) ∧ x^(ν-pad) ≤ x^ν ∧ x^ν ≤ x ∧ 1 ≤ x^(1-ν) ∧ x^L ≤ x ∧
    x^(1-ν)*x^ν = x := by
  refine ⟨one_le_rpow hx.le (by linarith only [p.lo,p.short,κ_pos,pad_range.2]),
    rpow_le_rpow_of_exponent_le hx.le (sub_le_self _ pad_range.1.le),?_,
    one_le_rpow hx.le (by linarith only [p.half]),?_,?_⟩
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
      (show ν ≤ 1 by linarith only [p.half])
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le p.inner_le_one
  · rw [← rpow_add (zero_lt_one.trans hx),sub_add_cancel,rpow_one]
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {M P Q : ℝ} {d e q r s n k : ℕ}
theorem shift_window_incompatible (hd : q ∣ d) (he : q ∣ e)
    (h : ¬WCompatible q q n k) (M P : ℝ) (a : ℤ) :
    chenShiftWindow M P a d e n k = 0 := by
  have hh : ¬WCompatible d e n k := by
    intro hw
    apply h
    refine ⟨hw.1.of_dvd_right hd,hw.2.1.of_dvd_right he,?_⟩
    rw [Nat.gcd_self]
    exact hw.2.2.of_dvd (Nat.dvd_gcd hd he)
  simp only [chenShiftWindow,if_neg hh]
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def splitExponent (ν : ℝ) := (1-2*ν)/2+pad/4
theorem split_pos {t ν L : ℝ} (p : Profile t ν L) :
    0 < splitExponent ν := by unfold splitExponent; linarith only [p.half,pad_range.1]
private def aboveSplit (x ν : ℝ) (r : ℕ) := x^(splitExponent ν) < (r:ℝ)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open MeasureTheory
open scoped FourierTransform
private def offset (q n k : ℕ) : ℤ := ((n:ℤ)-k)/q
private def signedBand (M P : ℝ) (q r s : ℕ) :=
  let H := chenCut M P (q*(r*s))
  (Icc (-(H:ℤ)) H).filter (fun h => h ≠ 0)
variable {M P x ν t L : ℝ} {q r s n k l : ℕ}
theorem pair_compatible (hw : WCompatible q q n k) (hrs : r.Coprime s)
    (hnr : n.Coprime r) (hks : k.Coprime s) :
    WCompatible (q*r) (q*s) n k := by
  refine ⟨hw.1.mul_right hnr,hw.2.1.mul_right hks,?_⟩
  simpa only [Nat.gcd_mul_left,hrs.gcd_eq_one,mul_one,Nat.gcd_self] using
    (show Nat.ModEq (q.gcd q) n k from hw.2.2)
theorem offset_eq (_hq : 0 < q) (hw : WCompatible q q n k) :
    (n:ℤ)-k = q*offset q n k := by
  have hc := hw.2.2
  rw [Nat.gcd_self] at hc
  have hd := (Int.natCast_modEq_iff.mpr hc.symm).dvd
  exact (Int.mul_ediv_cancel' hd).symm
theorem short_gap {B : Finset ℕ} (hB : B ⊆ (fullLevelShortSupport x ν).filter Squarefree)
    (hn : n ∈ B) (hk : k ∈ B) : (((n:ℤ)-k).natAbs:ℝ) < x^ν := by
  have hn' := (mem_filter.mp (mem_filter.mp (hB hn)).1).2
  have hk' := (mem_filter.mp (mem_filter.mp (hB hk)).1).2
  rcases le_total k n with h|h
  · rw [show ((n:ℤ)-k).natAbs = n-k by omega,Nat.cast_sub h]
    linarith only [hn'.2.1,hk'.1]
  · rw [show ((n:ℤ)-k).natAbs = k-n by omega,Nat.cast_sub h]
    linarith only [hn'.1,hk'.2.1]
theorem short_offset {B : Finset ℕ} (hx : 1 < x) (p : Profile t ν L)
    (hB : B ⊆ (fullLevelShortSupport x ν).filter Squarefree)
    (hn : n ∈ B) (hk : k ∈ B) (hq : 0 < q)
    (hw : WCompatible q q n k) (hc : n.Coprime k) :
    offset q n k ≠ 0 ∧ (q:ℝ)*(offset q n k).natAbs < x^ν := by
  have h := offset_eq hq hw
  have hg := short_gap hB hn hk
  rw [h,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul] at hg
  refine ⟨?_,hg⟩
  intro hz
  rw [hz,mul_zero] at h
  have he : n = k := by omega
  have h1 := hc.gcd_eq_one
  rw [← he,Nat.gcd_self] at h1
  have hlow := (mem_filter.mp (mem_filter.mp (hB hn)).1).2.1
  obtain ⟨hQ,hQN,_⟩ := p.scales hx
  rw [h1,Nat.cast_one] at hlow
  exact (not_lt_of_ge (hQ.trans hQN)) hlow
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {x ν L t M P : ℝ} {q r s n k : ℕ} {f h : ℤ}
theorem band_member (hM : 0 < M) (hP : 0 < P) :
    h ∈ signedBand M P q r s ↔ h ≠ 0 ∧ (h.natAbs:ℝ)*M ≤ P*(q:ℝ)*r*s := by
  let D := q*(r*s)
  have ht : 0 ≤ P*(D:ℝ)/M := by positivity
  have he : P*(q:ℝ)*r*s = P*(D:ℝ) := by unfold D; push_cast; ring
  rw [he,← le_div_iff₀ hM,← Nat.le_floor_iff ht]
  simp only [signedBand,mem_filter,mem_Icc,chenCut,D]
  omega
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def doubleAxis (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q P : ℝ) (l : ℕ) :=
  chenFreeSum B S v g Q l (fun q r s n k =>
    chenShiftWindow M P (-2) (q*r) (q*s) n k)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1MixedContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {q r s d D n : ℕ} {h k : ℤ} {N : ℝ}
private def span (N : ℝ) := Ioc ⌊N⌋₊ ⌊2*N⌋₊
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {H R T x : ℝ} {S : Finset ℕ} {h : ℤ} {s : ℕ}
private def freq (H : ℝ) := (Icc (-(⌊H⌋₊:ℤ)) (⌊H⌋₊:ℤ)).erase 0
theorem mem_freq (hH : 0 ≤ H) : h ∈ freq H ↔ h ≠ 0 ∧ (h.natAbs:ℝ) ≤ H := by
  rw [freq,mem_erase,mem_Icc,← Nat.le_floor_iff hH]
  omega
theorem freq_card (hH : 0 ≤ H) : ((freq H).card:ℝ) ≤ 2*H := by
  have hz : (0:ℤ) ∈ Icc (-(⌊H⌋₊:ℤ)) (⌊H⌋₊:ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have he : (freq H).card = 2*⌊H⌋₊ := by rw [freq,card_erase_of_mem hz,Int.card_Icc]; omega
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hH) (by norm_num)
theorem small_divisors {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^2 →
      (m.divisors.card:ℝ) ≤ x^a := by
  obtain ⟨C,hC,hτ⟩ := divisors_card_rpow_subpower (show (0:ℝ) < 1 by norm_num)
    (show 0 < a/4 by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < a/2 by positivity)).eventually_ge_atTop C] with x hx hc
  intro m hm hm'
  have hx₀ := zero_lt_one.trans hx
  have hh := hτ m hm
  rw [rpow_one] at hh
  refine hh.trans ((mul_le_mul hc (rpow_le_rpow (Nat.cast_nonneg _) hm'
    (show 0 ≤ a/4 by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_two x,← rpow_mul hx₀.le,← rpow_add hx₀,show a/2+2*(a/4) = a by ring]
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {A B N R H T : ℝ} {S : Finset ℕ} {q : ℕ}
theorem span_card (hN : 0 ≤ N) : ((span N).card:ℝ) ≤ 2*N := by
  rw [span,Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {M P N Q K x : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ} {q s l : ℕ}
theorem harmonic (hx : 1 < x) (hl : 1 ≤ log x)
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ x) : ∑ s ∈ S, 1/(s:ℝ) ≤ 2*log x :=
  (le_abs_self _).trans (harmonic_inner (g := fun _ => 1) hx hl hs (fun _ _ => by simp))
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
theorem dyad_range {S : Finset ℕ} (hne : S.Nonempty) {i : ℕ} {Y : ℝ}
    (hS : ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ Y) (hi : ∀ r ∈ S, Nat.log 2 r = i) :
    ∃ R > (0:ℝ), R ≤ Y ∧ ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ R ∧ R ≤ 2*(r:ℝ) := by
  let m := S.max' hne
  have hm := max'_mem S hne
  refine ⟨m,Nat.cast_pos.mpr (hS _ hm).1,(hS _ hm).2,?_⟩
  intro r hr
  have hr₀ := (hS r hr).1
  refine ⟨hr₀,Nat.cast_le.mpr (le_max' _ _ hr),?_⟩
  have hh : m ≤ 2*r := calc
    _ ≤ 2^(Nat.log 2 m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    _ = 2*2^(Nat.log 2 r) := by rw [hi _ hm,hi _ hr,pow_succ']
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hr₀.ne')
  exact_mod_cast hh
end Mixed
theorem short_in_span {x ν : ℝ} (hx : 0 ≤ x) {B : Finset ℕ}
    (hB : B ⊆ (fullLevelShortSupport x ν).filter Squarefree) : B ⊆ Mixed.span (x^ν) := by
  intro n hn
  obtain ⟨hn',hlo,_,_⟩ := mem_filter.mp (mem_filter.mp (hB hn)).1
  exact mem_Ioc.mpr ⟨(Nat.floor_lt (rpow_nonneg hx _)).mpr hlo,(mem_Icc.mp hn').2⟩
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslate -/
section
noncomputable section
open Finset Real H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Tail
private def chenTranslateSupport (M W : ℝ) := Finset.Icc 0 ⌈W+3*M⌉₊
theorem chenTranslate_mem {M W : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M ((m:ℝ)-W) ≠ 0) : m ∈ chenTranslateSupport M W := by
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.cast_le.mp (le_trans (by linarith only [h] : (m:ℝ) ≤ W+3*M) (Nat.le_ceil _))⟩
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslatedReturn -/
section
noncomputable section
open Finset H1Spectrum H1Head.Pascadi H1Head.BFI H1.ShortC2 H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1LowTail
private def chenTranslatedInverseRow (u s a b : ℕ) (w : ℝ → ℂ) (C D α : ℝ) (ℓ : ℤ) : ℂ :=
  ∑ r ∈ Icc a b, w ((r:ℝ)/C) * ∑ k ∈ H1Tail.chenTranslateSupport D (α*r),
    (scaledDyadicCutoff D ((k:ℝ)-α*r):ℂ) * fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)
end H1LowTail
end
end
/- H1DoubleLibrary -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Double
private def vol (a : (ℕ × ℕ)) := a.1*a.2
private def level (p : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) := (p.1.1*p.2.1,p.1.2*p.2.2)
private def delta (p : (ℕ × ℕ) × (ℕ × ℕ)) (u : ℤ × ℤ) : ℤ := u.1*(vol p.2:ℤ)-u.2*(vol p.1:ℤ)
private def key (c : ℤ) (z : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ))) : (ℕ × ℕ) × ℤ := (level z.1,c*delta z.1 z.2)
variable {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {T : ℝ} {z : ℤ}
theorem product_count (hA : ∀ a ∈ A, 0 < vol a) (hz : z ≠ 0) (F : Finset ℤ) (h : ℤ) :
    (∑ b ∈ A, ∑ k ∈ F, if (h-k)*(vol b:ℤ) = z then (1:ℝ) else 0) ≤
      (z.natAbs.divisors.card:ℝ)^2 := by
  let I := (A ×ˢ F).filter (fun y => (h-y.2)*(vol y.1:ℤ) = z)
  have hr (y : (ℕ × ℕ) × ℤ) (hy : y ∈ I) : (h-y.2)*(vol y.1:ℤ) = z :=
    (mem_filter.mp hy).2
  have hi : Set.InjOn (Prod.fst : (ℕ × ℕ) × ℤ → (ℕ × ℕ)) (↑I : Set ((ℕ × ℕ) × ℤ)) := by
    rintro ⟨b,k⟩ hk ⟨b',k'⟩ hk' he
    change b = b' at he
    subst b'
    have hb := hA b (mem_product.mp (mem_filter.mp hk).1).1
    have heq := mul_right_cancel₀ (show (vol b:ℤ) ≠ 0 by positivity)
      ((hr _ hk).trans (hr _ hk').symm)
    have : k = k' := sub_right_inj.mp heq
    rw [this]
  have hm : Set.MapsTo (Prod.fst : (ℕ × ℕ) × ℤ → (ℕ × ℕ)) (↑I : Set ((ℕ × ℕ) × ℤ))
      (↑(z.natAbs.divisors ×ˢ z.natAbs.divisors) : Set (ℕ × ℕ)) := by
    intro y hy
    have hd : vol y.1 ∣ z.natAbs := by
      rw [← hr y hy,Int.natAbs_mul,Int.natAbs_natCast]
      exact dvd_mul_left _ _
    have hn := (Int.natAbs_pos.mpr hz).ne'
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hn⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hn⟩⟩
  have hc := card_le_card_of_injOn _ hm hi
  rw [card_product,← sq] at hc
  rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_pow]
  exact Nat.cast_le.mpr hc
private def DivisorBound (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (T : ℝ) : Prop :=
  ∀ a ∈ A, ∀ j ∈ F, ∀ k ∈ insert (0:ℤ) F, j ≠ k →
    (((j-k)*(vol a:ℤ)).natAbs.divisors.card:ℝ) ≤ T
theorem diagonal_count (hA : ∀ a ∈ A, 0 < vol a) (hF : 0 ∉ F) (hT : DivisorBound A F T) :
    (∑ p ∈ A ×ˢ A, ∑ u ∈ F ×ˢ F, if delta p u = 0 then (1:ℝ) else 0) ≤
      (A.card:ℝ)*F.card*T^2 := by
  simp only [sum_product,delta,sub_eq_zero]
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  have ha₀ := hA a ha
  rw [← nsmul_eq_mul,← sum_const]
  conv_lhs =>
    arg 2; ext b
    rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have hj₀ : j ≠ 0 := fun h => hF (h ▸ hj)
  have hz : (0-j)*(vol a:ℤ) ≠ 0 := by rw [zero_sub]; exact mul_ne_zero (neg_ne_zero.mpr hj₀) (by positivity)
  have hp := product_count hA hz F 0
  have hh := hT a ha j hj 0 (mem_insert_self ..) hj₀
  simp only [zero_sub,neg_mul,neg_inj,Int.natAbs_neg] at hp
  rw [sub_zero] at hh
  exact hp.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
private def same (p : (ℕ × ℕ) × (ℕ × ℕ)) (u v : ℤ × ℤ) : ℝ :=
  if delta p u = delta p v then 1 else 0
theorem same_row (hA : ∀ a ∈ A, 0 < vol a) (hT : DivisorBound A F T)
    {a : (ℕ × ℕ)} (ha : a ∈ A) {j k : ℤ} (hj : j ∈ F) (hk : k ∈ F) (h : ℤ) :
    (∑ b ∈ A, ∑ l ∈ F, same (a,b) (h,j) (l,k)) ≤
      (if j = k then (A.card:ℝ) else 0) + T^2 := by
  by_cases he : j = k
  · subst k
    rw [if_pos rfl]
    refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg T))
    rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun b hb => ?_
    have hb₀ := hA b hb
    simp only [same,delta,sub_left_inj,mul_left_inj' (show (vol b:ℤ) ≠ 0 by positivity)]
    simp only [sum_ite_eq]
    split_ifs <;> norm_num
  rw [if_neg he,zero_add]
  have ha₀ := hA a ha
  have hz := mul_ne_zero (sub_ne_zero.mpr he) (show (vol a:ℤ) ≠ 0 by positivity)
  refine le_trans ?_ ((product_count hA hz F h).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hT a ha j hj k (mem_insert_of_mem hk) he) 2))
  exact le_of_eq (sum_congr rfl fun b _ => sum_congr rfl fun l _ => by
    have hi : h*(vol b:ℤ)-j*vol a = l*vol b-k*vol a ↔
        (h-l)*(vol b:ℤ) = (j-k)*vol a := by constructor <;> intro q <;> linarith only [q]
    simp only [same,delta,hi])
theorem collision_count (hA : ∀ a ∈ A, 0 < vol a) (hT : DivisorBound A F T) :
    (∑ p ∈ A ×ˢ A, ∑ u ∈ F ×ˢ F, ∑ v ∈ F ×ˢ F, same p u v) ≤
      (A.card:ℝ)^2*(F.card:ℝ)^2 + (A.card:ℝ)*(F.card:ℝ)^3*T^2 := by
  simp only [sum_product]
  calc
    _ ≤ ∑ _a ∈ A, ∑ _h ∈ F, ∑ _j ∈ F, ((A.card:ℝ) + F.card*T^2) := by
      refine sum_le_sum fun a ha => ?_
      rw [sum_comm]
      refine sum_le_sum fun h _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have he (b : (ℕ × ℕ)) :
          (∑ l ∈ F, ∑ k ∈ F, same (a,b) (h,j) (l,k)) =
            ∑ k ∈ F, ∑ l ∈ F, same (a,b) (h,j) (l,k) := sum_comm
      simp_rw [he]
      rw [sum_comm]
      exact (sum_le_sum (fun k hk => same_row hA hT ha hj hk h)).trans_eq (by
        rw [sum_add_distrib,sum_ite_eq,if_pos hj,sum_const,nsmul_eq_mul])
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
end Double
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Double
variable {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {T W : ℝ} {c : ℤ}
private def LevelBound (A : Finset (ℕ × ℕ)) (T : ℝ) : Prop :=
  ∀ p ∈ A ×ˢ A, (((level p).1.divisors.card:ℝ) * (level p).2.divisors.card) ≤ T^2
theorem level_card (hA : ∀ a ∈ A, 0 < vol a) (hT : LevelBound A T) (l : (ℕ × ℕ)) :
    (((A ×ˢ A).filter (fun p => level p = l)).card:ℝ) ≤ T^2 := by
  let U := (A ×ˢ A).filter fun p => level p = l
  rcases U.eq_empty_or_nonempty with he|⟨p,hp⟩
  · change (U.card:ℝ) ≤ T^2
    rw [he,card_empty,Nat.cast_zero]
    exact sq_nonneg _
  have hv (a) (ha : a ∈ A) : 0 < a.1 ∧ 0 < a.2 := by
    have h : 0 < a.1*a.2 := hA a ha
    exact ⟨Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩
  have hpr (y : (ℕ × ℕ) × (ℕ × ℕ)) (hy : y ∈ U) : 0 < y.1.1 ∧ 0 < y.1.2 :=
    hv _ (mem_product.mp (mem_filter.mp hy).1).1
  have hr (y : (ℕ × ℕ) × (ℕ × ℕ)) (hy : y ∈ U) : level y = l := (mem_filter.mp hy).2
  have hi : Set.InjOn (Prod.fst : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ)) (↑U : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h' ha
    change a = a' at ha
    subst a'
    have he := (hr _ h).trans (hr _ h').symm
    have h₁ := mul_left_cancel₀ (hpr _ h).1.ne' (congrArg Prod.fst he)
    have h₂ := mul_left_cancel₀ (hpr _ h).2.ne' (congrArg Prod.snd he)
    exact Prod.ext rfl (Prod.ext h₁ h₂)
  have hm : Set.MapsTo (Prod.fst : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ)) (↑U : Set ((ℕ × ℕ) × (ℕ × ℕ)))
      (↑(l.1.divisors ×ˢ l.2.divisors) : Set (ℕ × ℕ)) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hy).1
    rw [← hr y hy]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
      (Nat.mul_pos (hv _ ha).1 (hv _ hb).1).ne'⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
      (Nat.mul_pos (hv _ ha).2 (hv _ hb).2).ne'⟩⟩
  have ht := hT p (mem_filter.mp hp).1
  rw [hr p hp] at ht
  have hh := card_le_card_of_injOn _ hm hi
  rw [card_product] at hh
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; exact ht)
private def piece (F : Finset ℤ) (c : ℤ) (w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ)) → ℂ) (p : (ℕ × ℕ) × (ℕ × ℕ)) (z : ℤ) :=
  ∑ u ∈ F ×ˢ F with c*delta p u = z, w (p,u)
private def coeff (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (c : ℤ) (w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ)) → ℂ) (y : (ℕ × ℕ) × ℤ) :=
  ∑ p ∈ A ×ˢ A with level p = y.1, piece F c w p y.2
private def keys (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (c : ℤ) :=
  ((A ×ˢ A) ×ˢ (F ×ˢ F)).image (key c)
theorem coeff_apply (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (c : ℤ) (w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ)) → ℂ) (y : (ℕ × ℕ) × ℤ) :
    coeff A F c w y = ∑ z ∈ (A ×ˢ A) ×ˢ (F ×ˢ F) with key c z = y, w z := by
  rw [coeff,sum_filter,sum_filter]
  conv_rhs => rw [sum_product]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : level p = y.1
  · simp only [piece,sum_filter,key,Prod.ext_iff,h,true_and,if_true]
  · simp only [key,Prod.ext_iff,h,false_and,if_false,sum_const_zero]
theorem piece_square (hc : c ≠ 0) (w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ)) → ℂ) (p : (ℕ × ℕ) × (ℕ × ℕ))
    (hw : ∀ u ∈ F ×ˢ F, ‖w (p,u)‖ ≤ W) (Z : Finset ℤ) :
    ∑ z ∈ Z, ‖piece F c w p z‖^2 ≤ W^2 * ∑ u ∈ F ×ˢ F, ∑ v ∈ F ×ˢ F, same p u v := by
  let I := F ×ˢ F
  let d (u : ℤ × ℤ) := c*delta p u
  let G (u : ℤ × ℤ) := ∑ v ∈ I, same p u v
  have hg (u : ℤ × ℤ) : 0 ≤ G u := by
    exact sum_nonneg fun v _ => by unfold same; split_ifs <;> norm_num
  have hb (z : ℤ) : ‖piece F c w p z‖^2 ≤ W^2 * ∑ u ∈ I with d u = z, G u := by
    let B := I.filter (fun u => d u = z)
    have hB (u) (hu : u ∈ B) : G u = (B.card:ℝ) := by
      have hh := (mem_filter.mp hu).2
      change d u = z at hh
      unfold G B
      rw [← hh,← mul_one ((I.filter _).card:ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
      simp only [same,d,mul_right_inj' hc,eq_comm]
    have hh : ‖piece F c w p z‖ ≤ B.card*W := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun u hu => hw u (mem_filter.mp hu).1)).trans_eq ?_)
      rw [sum_const,nsmul_eq_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq ?_
    rw [sum_congr rfl hB,sum_const,nsmul_eq_mul]
    ring
  refine (sum_le_sum (fun z _ => hb z)).trans ?_
  rw [← mul_sum,sum_fiberwise_eq_sum_filter]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun u _ _ => hg u)) (sq_nonneg _)
theorem coeff_energy (hA : ∀ a ∈ A, 0 < vol a) (hT : DivisorBound A F T)
    (hL : LevelBound A T) (hc : c ≠ 0) (w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ)) → ℂ)
    (hw : ∀ p ∈ A ×ˢ A, ∀ u ∈ F ×ˢ F, ‖w (p,u)‖ ≤ W) :
    ∑ y ∈ keys A F c, ‖coeff A F c w y‖^2 ≤
      T^2 * (W^2 * ((A.card:ℝ)^2*(F.card:ℝ)^2 + (A.card:ℝ)*(F.card:ℝ)^3*T^2)) := by
  let P := A ×ˢ A
  let L := P.image level
  let Z := (keys A F c).image Prod.snd
  let I (l : (ℕ × ℕ)) := P.filter fun p => level p = l
  have hs : keys A F c ⊆ L ×ˢ Z := by
    intro y hy
    refine mem_product.mpr ⟨?_,mem_image_of_mem _ hy⟩
    obtain ⟨⟨p,u⟩,hu,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem level (mem_product.mp hu).1
  have hb (l : (ℕ × ℕ)) (z : ℤ) : ‖coeff A F c w (l,z)‖^2 ≤
      T^2 * ∑ p ∈ I l, ‖piece F c w p z‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have hh := sum_mul_sq_le_sq_mul_sq (I l) (fun _ => (1:ℝ)) (fun p => ‖piece F c w p z‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (level_card hA hL l)
      (sum_nonneg (fun _ _ => sq_nonneg _)))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  calc
    _ ≤ ∑ l ∈ L, ∑ z ∈ Z, T^2 * ∑ p ∈ I l, ‖piece F c w p z‖^2 :=
      sum_le_sum fun l _ => sum_le_sum fun z _ => hb l z
    _ = T^2 * ∑ p ∈ P, ∑ z ∈ Z, ‖piece F c w p z‖^2 := by
      simp only [← mul_sum]
      apply congrArg (T^2 * ·)
      conv_lhs =>
        arg 2; ext l
        rw [sum_comm]
      exact sum_fiberwise_of_maps_to (g := level) (fun _ hp => mem_image_of_mem _ hp) _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (sum_le_sum (fun p hp => piece_square hc w p (hw p hp) Z)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (collision_count hA hT) (sq_nonneg _)
end Double
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Double
variable {k n r s u t a b d D : ℕ}
theorem extend_inverse (hc : (a*b).Coprime D) (hd : d ∣ D) :
    Int.ModEq d (wPhaseInverse a d) ((b:ℤ)*wPhaseInverse (a*b) D) := by
  have ha := (Nat.coprime_mul_iff_left.mp hc).1.of_dvd_right hd
  have h₁ := wPhaseInverse_spec ha
  have h₂ : Int.ModEq d ((a:ℤ)*(b*wPhaseInverse (a*b) D)) 1 := by
    rw [← mul_assoc,← Nat.cast_mul]
    exact (wPhaseInverse_spec hc).of_dvd (by exact_mod_cast hd)
  let V := (b:ℤ)*wPhaseInverse (a*b) D
  have h := (h₂.mul_left (wPhaseInverse a d)).symm.trans
    (show Int.ModEq d (wPhaseInverse a d*((a:ℤ)*V)) (V*1) by
      rw [show wPhaseInverse a d*((a:ℤ)*V) = V*((a:ℤ)*wPhaseInverse a d) by ring]
      exact h₁.mul_left _)
  simpa only [mul_one,V] using h
theorem phase_lift (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (hc : (k*(r*u)).Coprime (n*(s*t))) (h : ℤ) :
    fouvrySmallFactorProductPhase k n ((r,s),h) =
    fourier 1 (((((h*(u*t:ℕ):ℤ):ℝ)*wPhaseInverse (k*(r*u)) (n*(s*t)) /
      ((n:ℝ)*(s*t:ℕ)):ℝ):UnitAddCircle)) := by
  have hd : n*s ∣ n*(s*t) := ⟨t,by ring⟩
  have hh : (k*r*u).Coprime (n*(s*t)) := by simpa only [mul_assoc] using hc
  have h₀ := (Nat.coprime_mul_iff_left.mp hh).1.of_dvd_right hd
  have h₁ := (extend_inverse hh hd).mul_left h
  rw [mul_assoc k] at h₁
  have h₂ := wPhase_circle_eq_of_modEq (Nat.mul_pos hn hs) h₁
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul] at h₂
  simp only [fouvrySmallFactorProductPhase,if_pos h₀,h₂]
  congr 2
  push_cast
  have htn : (t:ℝ) ≠ 0 := by positivity
  field_simp
theorem phase_pair (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (hrt : r.Coprime t) (hus : u.Coprime s) (c h j : ℤ) (k : ℕ) :
    fouvrySmallFactorProductPhase k n ((r,s),c*h) *
      conj (fouvrySmallFactorProductPhase k n ((u,t),c*j)) =
    fouvrySmallFactorProductPhase k n (key c (((r,s),(u,t)),(h,j))) := by
  have hi : (k*(r*u)).Coprime (n*(s*t)) ↔
      (k*r).Coprime (n*s) ∧ (k*u).Coprime (n*t) := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  rw [show key c (((r,s),(u,t)),(h,j)) =
    ((r*u,s*t),c*(h*(u*t:ℕ)-j*(r*s:ℕ))) from rfl]
  by_cases hc : (k*(r*u)).Coprime (n*(s*t))
  · have hc' : (k*(u*r)).Coprime (n*(t*s)) := by rwa [mul_comm u,mul_comm t]
    rw [phase_lift hn hs ht hc,phase_lift hn ht hs hc',mul_comm u r,mul_comm t s]
    rw [fouvrySmallFactorProductPhase,if_pos hc]
    rw [← fourier_neg,fourier_coe_apply,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hi] at hc
  have hn' := mt hi.mp hc
  simp only [fouvrySmallFactorProductPhase,if_neg hn']
  rcases not_and_or.mp hc with he|he
  · rw [if_neg he,zero_mul]
  · rw [if_neg he,map_zero,mul_zero]
end Double
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Double
variable {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {W T : ℝ} {c : ℤ} {n k : ℕ}
private def separated (A : Finset (ℕ × ℕ)) := ∀ a ∈ A, ∀ b ∈ A, a.1.Coprime b.2
private def ray (k n : ℕ) (c : ℤ) (a : (ℕ × ℕ)) (h : ℤ) :=
  fouvrySmallFactorProductPhase k n (a,c*h)
private def row (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (w : (ℕ × ℕ) → ℤ → ℂ) (c : ℤ) (n k : ℕ) :=
  ∑ a ∈ A, ∑ h ∈ F, w a h * ray k n c a h
private def paired (w : (ℕ × ℕ) → ℤ → ℂ) (z : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ))) := w z.1.1 z.2.1 * conj (w z.1.2 z.2.2)
theorem paired_norm (hW : 0 ≤ W) {w : (ℕ × ℕ) → ℤ → ℂ} (hw : ∀ a ∈ A, ∀ h ∈ F, ‖w a h‖ ≤ W) :
    ∀ p ∈ A ×ˢ A, ∀ u ∈ F ×ˢ F, ‖paired w (p,u)‖ ≤ W^2 := by
  intro p hp u hu
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hh,hj⟩ := mem_product.mp hu
  rw [paired,norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (hw _ ha _ hh) (hw _ hb _ hj) (norm_nonneg _) hW
theorem repack (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (c : ℤ) (w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℤ × ℤ)) → ℂ)
    (G : (ℕ × ℕ) × ℤ → ℂ) :
    (∑ y ∈ keys A F c, coeff A F c w y * G y) =
      ∑ p ∈ A ×ˢ A, ∑ u ∈ F ×ˢ F, w (p,u)*G (key c (p,u)) := by
  let I := (A ×ˢ A) ×ˢ (F ×ˢ F)
  have hm : ∀ z ∈ I, key c z ∈ keys A F c := fun _ hz => mem_image_of_mem _ hz
  rw [← sum_product']
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hm (fun z => w z*G (key c z)))
  refine sum_congr rfl fun y _ => ?_
  rw [coeff_apply,sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
theorem square_eq (hn : 0 < n) (hA : ∀ a ∈ A, 0 < vol a) (hsep : separated A)
    (F : Finset ℤ) (w : (ℕ × ℕ) → ℤ → ℂ) (c : ℤ) (k : ℕ) :
    ((‖row A F w c n k‖^2:ℝ):ℂ) =
      ∑ y ∈ keys A F c, coeff A F c (paired w) y * fouvrySmallFactorProductPhase k n y := by
  rw [repack,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm (row A F w c n k)]
  simp only [row,map_sum,map_mul,sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
  have hp := phase_pair hn (Nat.pos_of_mul_pos_left (show 0 < a.1*a.2 from hA a ha))
    (Nat.pos_of_mul_pos_left (show 0 < b.1*b.2 from hA b hb))
    (hsep a ha b hb) (hsep b hb a ha) c h j k
  change ray k n c a h * conj (ray k n c b j) =
    fouvrySmallFactorProductPhase k n (key c ((a,b),(h,j))) at hp
  rw [← hp]
  unfold paired
  ring
end Double
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Double
variable {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {W T B : ℝ} {c : ℤ} {w : (ℕ × ℕ) → ℤ → ℂ}
private def active (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (c : ℤ) :=
  fouvrySmallFactorActive 1 (keys A F c)
theorem active_subset (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (c : ℤ) :
    active A F c ⊆ keys A F c := filter_subset _ _
theorem active_data {y : (ℕ × ℕ) × ℤ} (hy : y ∈ active A F c) :
    y.2 ≠ 0 ∧ y.1.1.Coprime y.1.2 ∧ ∃ p ∈ A ×ˢ A, ∃ u ∈ F ×ˢ F,
      y.1 = level p ∧ y.2 = c * delta p u := by
  obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hy
  rw [one_mul] at h₂
  refine ⟨h₁,h₂,?_⟩
  obtain ⟨⟨p,u⟩,hu,rfl⟩ := mem_image.mp hm
  exact ⟨p,(mem_product.mp hu).1,u,(mem_product.mp hu).2,rfl,rfl⟩
theorem active_mass (hW : 0 ≤ W) (hw : ∀ a ∈ A, ∀ h ∈ F, ‖w a h‖ ≤ W) (c : ℤ) :
    ∑ y ∈ active A F c, ‖coeff A F c (paired w) y‖ ≤
      (A.card:ℝ)^2 * (F.card:ℝ)^2 * W^2 := by
  let I := (A ×ˢ A) ×ˢ (F ×ˢ F)
  refine (sum_le_sum_of_subset_of_nonneg (active_subset A F c) (fun _ _ _ => norm_nonneg _)).trans ?_
  simp_rw [coeff_apply]
  refine (sum_le_sum (fun y _ => norm_sum_le _ _)).trans ?_
  rw [sum_fiberwise_of_maps_to (show ∀ z ∈ I, key c z ∈ keys A F c from
    fun _ hz => mem_image_of_mem _ hz)]
  refine (sum_le_sum (fun z hz => paired_norm hW hw _ (mem_product.mp hz).1 _
    (mem_product.mp hz).2)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,sq]
theorem active_energy (hA : ∀ a ∈ A, 0 < vol a) (hT : DivisorBound A F T)
    (hL : LevelBound A T) (hc : c ≠ 0) (hW : 0 ≤ W)
    (hw : ∀ a ∈ A, ∀ h ∈ F, ‖w a h‖ ≤ W) :
    ∑ y ∈ active A F c, ‖coeff A F c (paired w) y‖^2 ≤
      T^2 * ((W^2)^2 * ((A.card:ℝ)^2*(F.card:ℝ)^2 + (A.card:ℝ)*(F.card:ℝ)^3*T^2)) :=
  (sum_le_sum_of_subset_of_nonneg (active_subset A F c) (fun _ _ _ => sq_nonneg _)).trans
    (coeff_energy hA hT hL hc _ (paired_norm hW hw))
theorem diagonal_bound (hA : ∀ a ∈ A, 0 < vol a) (hF : 0 ∉ F) (hT : DivisorBound A F T)
    (hc : c ≠ 0) (hW : 0 ≤ W) (hw : ∀ a ∈ A, ∀ h ∈ F, ‖w a h‖ ≤ W)
    (G : (ℕ × ℕ) × ℤ → ℂ) (hB : 0 ≤ B) (hg : ∀ y, ‖G y‖ ≤ B) :
    ‖∑ y ∈ (keys A F c).filter (fun y => y.2 = 0), coeff A F c (paired w) y*G y‖ ≤
      W^2*B*((A.card:ℝ)*F.card*T^2) := by
  let G₀ (y : (ℕ × ℕ) × ℤ) : ℂ := if y.2 = 0 then G y else 0
  have he :
      (∑ y ∈ (keys A F c).filter (fun y => y.2 = 0), coeff A F c (paired w) y*G y) =
      ∑ y ∈ keys A F c, coeff A F c (paired w) y*G₀ y := by
    simp only [sum_filter,G₀,mul_ite,mul_zero]
  rw [he,repack]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (diagonal_count hA hF hT) (by positivity : 0 ≤ W^2*B))
  rw [mul_sum]
  refine sum_le_sum fun p hp => (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hh : (key c (p,u)).2 = 0 ↔ delta p u = 0 :=
    mul_eq_zero.trans (or_iff_right hc)
  simp only [G₀,hh]
  split_ifs
  · rw [norm_mul,mul_one]
    exact mul_le_mul (paired_norm hW hw p hp u hu) (hg _) (norm_nonneg _) (sq_nonneg _)
  · simp
end Double
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1DoubleColumn -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
variable {M P R W G : ℝ} {q r s n k : ℕ} {h : ℤ} {A : Finset (ℕ × ℕ)} {β : (ℕ × ℕ) → ℝ}
private def height (M P R : ℝ) (q : ℕ) := P*q*R^2/M
private def amplitude (M P : ℝ) (q n : ℕ) (β : (ℕ × ℕ) → ℝ) (a : (ℕ × ℕ)) (h : ℤ) : ℂ :=
  let t := M/((q:ℝ)*a.1*a.2)
  if h ∈ signedBand M P q a.1 a.2 then
    ((β a*(q:ℝ):ℝ):ℂ) * (t • (𝓕 dyadicCutoffSchwartz) (t*h)) *
      fourier h ((((-2:ℤ):ℝ)/((n:ℝ)*q*a.1*a.2):ℝ):UnitAddCircle)
  else 0
private def wave (M P R : ℝ) (A : Finset (ℕ × ℕ)) (β : (ℕ × ℕ) → ℝ) (q n k : ℕ) :=
  row A (Mixed.freq (height M P R q)) (amplitude M P q n β) (-2*offset q n k) n k
theorem band_subset (hM : 0 < M) (hP : 0 < P) (hR : 0 < R)
    (hr : (r:ℝ) ≤ R) (hs : (s:ℝ) ≤ R) (q : ℕ) :
    signedBand M P q r s ⊆ Mixed.freq (height M P R q) := by
  intro h hh
  obtain ⟨hz,hb⟩ := (band_member hM hP).mp hh
  refine (Mixed.mem_freq (by unfold height; positivity)).mpr ⟨hz,?_⟩
  rw [height,le_div_iff₀ hM,sq,← mul_assoc]
  exact hb.trans (by gcongr)
theorem ray_eq (hc : (k*r).Coprime (n*s)) (f h : ℤ) :
    ray k n (-2*f) (r,s) h =
      fourier h ((((-2:ℤ):ℝ)*f*wPhaseInverse (k*r) (n*s)/((n:ℝ)*s):ℝ):UnitAddCircle) := by
  simp only [ray,fouvrySmallFactorProductPhase,if_pos hc]
  rw [fourier_coe_apply,fourier_coe_apply]
  congr 1
  push_cast
  ring
theorem point_eq (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (hw : WCompatible q q n k) (hnk : n.Coprime k) (hc : (k*r).Coprime (n*s))
    (hh : h ∈ signedBand M P q r s) (β : (ℕ × ℕ) → ℝ) :
    amplitude M P q n β (r,s) h * ray k n (-2*offset q n k) (r,s) h =
      ((β (r,s)*(q:ℝ):ℝ):ℂ)*wPoissonFrequency M (-2) (q*r) (q*s) n k h := by
  obtain ⟨hk,hr'⟩ := Nat.coprime_mul_iff_left.mp hc
  obtain ⟨hrn,hrs⟩ := Nat.coprime_mul_iff_right.mp hr'
  have hks := (Nat.coprime_mul_iff_right.mp hk).2
  have hp := chenCommonPhase hq hr hs hn (pair_compatible hw hrs hrn.symm hks) hrs hnk
    (offset_eq hq hw) (-2)
  dsimp only at hp
  have hadd (x y : UnitAddCircle) : fourier h (x+y) = fourier h x*fourier h y := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  have hl : (((q*r).lcm (q*s):ℕ):ℝ) = (q:ℝ)*r*s := by
    rw [Nat.lcm_mul_left,hrs.lcm_eq_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  rw [wPoissonFrequency,dyadicCutoffPoissonRemainder,if_neg (mem_filter.mp hh).2,hp,hadd,
    hl,ray_eq hc]
  simp only [amplitude,if_pos hh]
  ring
theorem entry_eq (hM : 0 < M) (hP : 0 < P) (hR : 0 < R)
    (hrR : (r:ℝ) ≤ R) (hsR : (s:ℝ) ≤ R) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hn : 0 < n) (hw : WCompatible q q n k) (hnk : n.Coprime k) (hrs : r.Coprime s)
    (β : (ℕ × ℕ) → ℝ) :
    (∑ h ∈ Mixed.freq (height M P R q), amplitude M P q n β (r,s) h *
        ray k n (-2*offset q n k) (r,s) h).re =
    if n.Coprime r ∧ k.Coprime s then
      β (r,s)*q*chenShiftWindow M P (-2) (q*r) (q*s) n k else 0 := by
  split_ifs with h
  swap
  · have hz : ¬(k*r).Coprime (n*s) := by
      intro hc
      obtain ⟨hk,hr⟩ := Nat.coprime_mul_iff_left.mp hc
      exact h ⟨(Nat.coprime_mul_iff_right.mp hr).1.symm,(Nat.coprime_mul_iff_right.mp hk).2⟩
    simp [ray,fouvrySmallFactorProductPhase,hz]
  have hc := pair_compatible hw hrs h.1 h.2
  let I := Icc (-(chenCut M P (q*(r*s)):ℤ)) (chenCut M P (q*(r*s)):ℤ)
  let u := wPoissonFrequency M (-2) (q*r) (q*s) n k
  have he : ∑ j ∈ signedBand M P q r s, u j = ∑ j ∈ I, u j := by
    refine sum_subset (filter_subset _ _) fun j hj hno => ?_
    have hz : j = 0 := by by_contra hj'; exact hno (mem_filter.mpr ⟨hj,hj'⟩)
    simp [u,hz,wPoissonFrequency,dyadicCutoffPoissonRemainder]
  rw [show chenShiftWindow M P (-2) (q*r) (q*s) n k = (∑ j ∈ I,u j).re by
    simp only [chenShiftWindow,if_pos hc,Nat.lcm_mul_left,hrs.lcm_eq_mul,I,u]]
  rw [← he,← Complex.re_ofReal_mul,mul_sum]
  apply congrArg Complex.re
  symm
  refine Eq.trans (sum_congr rfl fun j hj => (point_eq hq hr hs hn hw hnk
    (chenCommonInverse hc hrs hnk) hj β).symm) ?_
  exact sum_subset (band_subset hM hP hR hrR hsR q) fun j _ hj => by
    simp only [amplitude,if_neg hj,zero_mul]
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleTrialsCheck -/
section
noncomputable section
open Finset Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
variable {S U V D : Finset ℕ} {T : ℝ}
private def accepts (U V L : Finset ℕ) := U ⊆ L ∧ Disjoint V L
theorem count_colors (hu : U ⊆ D) (hv : V ⊆ D) (hd : Disjoint U V) :
    (D.powerset.filter (accepts U V)).card * 2^(U.card+V.card) = D.powerset.card := by
  have hc : (D.powerset.filter (accepts U V)).card = (D \ (U ∪ V)).powerset.card := by
    refine card_bij' (fun L _ => L \ U) (fun J _ => U ∪ J) ?_ ?_ ?_ ?_
    · intro L hL
      obtain ⟨hLD,_,hVL⟩ := mem_filter.mp hL
      refine mem_powerset.mpr fun a ha => ?_
      obtain ⟨hal,hau⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨mem_powerset.mp hLD hal,fun h =>
        (mem_union.mp h).elim hau (fun hav => disjoint_left.mp hVL hav hal)⟩
    · intro J hJ
      have hj := mem_powerset.mp hJ
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hu
        (fun a ha => (mem_sdiff.mp (hj ha)).1)),subset_union_left,disjoint_left.mpr ?_⟩
      intro a hav ha
      exact (mem_union.mp ha).elim (fun hau => disjoint_left.mp hd hau hav)
        (fun haj => (mem_sdiff.mp (hj haj)).2 (mem_union_right _ hav))
    · intro L hL
      have h := (mem_filter.mp hL).2.1
      ext a
      simp only [mem_union,Finset.mem_sdiff]
      exact ⟨fun ha => ha.elim (fun hau => h hau) And.left,
        fun ha => or_iff_not_imp_left.mpr (fun hn => ⟨ha,hn⟩)⟩
    · intro J hJ
      have hj := mem_powerset.mp hJ
      ext a
      simp only [Finset.mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun h => ⟨Or.inr h,fun hau => (mem_sdiff.mp (hj h)).2 (mem_union_left _ hau)⟩⟩
  have hsub := union_subset hu hv
  rw [hc,card_powerset,card_sdiff_of_subset hsub,← card_union_of_disjoint hd,
    ← pow_add,Nat.sub_add_cancel (card_le_card hsub),card_powerset]
private def pairs (S : Finset ℕ) := (S ×ˢ S).filter fun a => a.1.Coprime a.2
private def primes (S : Finset ℕ) := S.biUnion Nat.primeFactors
private def colored (S L : Finset ℕ) :=
  (pairs S).filter fun a => accepts a.1.primeFactors a.2.primeFactors L
private def factor (g : ℕ → ℝ) (a : (ℕ × ℕ)) :=
  (2:ℝ)^(a.1.primeFactors.card+a.2.primeFactors.card)*(g a.1*g a.2)
theorem colored_subset (S L : Finset ℕ) : colored S L ⊆ S ×ˢ S :=
  (filter_subset _ _).trans (filter_subset _ _)
theorem colored_separated (hS : ∀ r ∈ S, 0 < r) (L : Finset ℕ) : separated (colored S L) := by
  intro a ha b hb
  have ha₀ := hS _ (mem_product.mp (colored_subset S L ha)).1
  have hb₀ := hS _ (mem_product.mp (colored_subset S L hb)).2
  apply (Nat.disjoint_primeFactors ha₀.ne' hb₀.ne').mp
  exact disjoint_left.mpr fun p hp hp' =>
    disjoint_left.mp (mem_filter.mp hb).2.2 hp' ((mem_filter.mp ha).2.1 hp)
theorem prime_power_bound {r : ℕ} (hr : 0 < r) :
    (2:ℝ)^r.primeFactors.card ≤ (r.divisors.card:ℝ) := by
  suffices (2:ℕ)^r.primeFactors.card ≤ r.divisors.card by exact_mod_cast this
  rw [Nat.card_divisors hr.ne',← prod_const]
  apply prod_le_prod'
  intro p hp
  have hpos : 0 < r.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp))
  omega
theorem factor_bound (hT : 0 ≤ T)
    (hS : ∀ r ∈ S, 0 < r ∧ (r.divisors.card:ℝ) ≤ T)
    {g : ℕ → ℝ} (hg : ∀ r ∈ S, |g r| ≤ 1) (L : Finset ℕ) :
    ∀ a ∈ colored S L, |factor g a| ≤ T^2 := by
  intro a ha
  obtain ⟨hr,hs⟩ := mem_product.mp (colored_subset S L ha)
  have hp (r) (hr : r ∈ S) := (prime_power_bound (hS r hr).1).trans (hS r hr).2
  rw [factor,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^_),pow_add,abs_mul]
  calc
    _ ≤ T*T*(1*1) := mul_le_mul (mul_le_mul (hp _ hr) (hp _ hs) (by positivity) hT)
      (mul_le_mul (hg _ hr) (hg _ hs) (abs_nonneg _) zero_le_one) (by positivity) (by positivity)
    _ = _ := by ring
theorem color_identity (hS : ∀ r ∈ S, 0 < r) (g : ℕ → ℝ) (Z : (ℕ × ℕ) → ℝ) :
    (∑ L ∈ (primes S).powerset, ∑ a ∈ colored S L, factor g a * Z a) =
      ((primes S).powerset.card:ℝ) * ∑ a ∈ pairs S, g a.1*g a.2*Z a := by
  have hmem {r : ℕ} (hr : r ∈ S) : r.primeFactors ⊆ primes S :=
    fun _ hp => mem_biUnion.mpr ⟨r,hr,hp⟩
  simp only [colored,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp ha).1
  have hc := count_colors (hmem hr) (hmem hs)
    ((Nat.disjoint_primeFactors (hS _ hr).ne' (hS _ hs).ne').mpr (mem_filter.mp ha).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul,← hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold factor
  ring
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
private def trials (B : Finset ℕ) (Q : ℝ) (l : ℕ) :=
  (chenOuter Q ×ˢ B ×ˢ B).filter fun z =>
    z.2.1/l = z.2.2/l ∧ z.2.1.Coprime z.2.2 ∧ WCompatible z.1 z.1 z.2.1 z.2.2
variable {M P Q N R J x : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ} {l q n k : ℕ}
theorem mem_trials {z : (ℕ × ℕ × ℕ)} :
    z ∈ trials B Q l ↔ z.1 ∈ chenOuter Q ∧ z.2.1 ∈ B ∧ z.2.2 ∈ B ∧
      z.2.1/l = z.2.2/l ∧ z.2.1.Coprime z.2.2 ∧ WCompatible z.1 z.1 z.2.1 z.2.2 := by
  simp only [trials,mem_filter,mem_product,and_assoc]
theorem outer_data (hQ : 0 ≤ Q) (hq : q ∈ chenOuter Q) : 0 < q ∧ (q:ℝ) ≤ Q :=
  ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,(Nat.cast_le.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).2).trans (Nat.floor_le hQ)⟩
theorem trials_card (hx : 1 < x) (hlog : 1 ≤ log x) (hQ : 0 ≤ Q) (hQx : Q ≤ x)
    (hl : 0 < l) (hlJ : (l:ℝ) ≤ 2*J) (hQJ : Q ≤ J)
    (hN : 0 ≤ N) (hB : B ⊆ Mixed.span N) :
    ((trials B Q l).card:ℝ) ≤ 12*N*J*log x := by
  have hJ := hQ.trans hQJ
  have hO := Mixed.harmonic hx hlog (S := chenOuter Q)
    (fun q hq => ⟨(outer_data hQ hq).1,(outer_data hQ hq).2.trans hQx⟩)
  have hbc := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hB)).trans (Mixed.span_card hN)
  let I (q n : ℕ) := B.filter fun k => n/l = k/l ∧ n.Coprime k ∧ WCompatible q q n k
  have hb (q : ℕ) (hq : q ∈ chenOuter Q) (n : ℕ) :
      ((I q n).card:ℝ) ≤ 3*J*(1/(q:ℝ)) := by
    obtain ⟨hq₀,hq'⟩ := outer_data hQ hq
    have hd (k) (hk : k ∈ I q n) : Nat.ModEq q n k := by
      simpa only [Nat.gcd_self] using (mem_filter.mp hk).2.2.2.2.2
    have hi := spaced_card hq₀ (fun k hk => block_interval hl n k (mem_filter.mp (show k ∈ I q n from hk)).2.1)
      (fun k hk j hj hkj => (Nat.modEq_iff_dvd' hkj).mp ((hd k hk).symm.trans (hd j hj)))
    refine hi.trans ?_
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ) < q),add_mul,
      div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),one_mul]
    linarith only [hlJ,hq',hQJ]
  have he : ((trials B Q l).card:ℝ) =
      ∑ q ∈ chenOuter Q, ∑ n ∈ B, ((I q n).card:ℝ) := by
    unfold trials I
    rw [← mul_one ((filter _ _).card:ℝ),← nsmul_eq_mul,← sum_const,sum_filter,sum_product]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_one ((filter _ _).card:ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
  rw [he]
  calc
    _ ≤ ∑ q ∈ chenOuter Q, ∑ _n ∈ B, 3*J*(1/(q:ℝ)) :=
      sum_le_sum fun q hq => sum_le_sum fun n _ => hb q hq n
    _ = (B.card:ℝ)*(3*J)*(∑ q ∈ chenOuter Q, 1/(q:ℝ)) := by
      simp only [sum_const,nsmul_eq_mul,← mul_sum,mul_assoc]
    _ ≤ 2*N*(3*J)*(2*log x) := by gcongr
    _ = _ := by ring
private def layer (B : Finset ℕ) (v : ℕ → ℝ) (M Q P R : ℝ) (l : ℕ) (A : Finset (ℕ × ℕ)) (β : (ℕ × ℕ) → ℝ) :=
  ∑ z ∈ trials B Q l, v z.2.1*v z.2.2*(wave M P R A β z.1 z.2.1 z.2.2).re
private def test (M P : ℝ) (q n k : ℕ) (a : (ℕ × ℕ)) :=
  if n.Coprime a.1 ∧ k.Coprime a.2 then
    (q:ℝ)*chenShiftWindow M P (-2) (q*a.1) (q*a.2) n k else 0
theorem wave_re (hM : 0 < M) (hP : 0 < P) (hR : 0 < R)
    (hS : ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ R)
    (hq : 0 < q) (hn : 0 < n) (hw : WCompatible q q n k) (hnk : n.Coprime k)
    {A : Finset (ℕ × ℕ)} (hA : A ⊆ pairs S) (β : (ℕ × ℕ) → ℝ) :
    (wave M P R A β q n k).re = ∑ a ∈ A, β a * test M P q n k a := by
  rw [wave,row,Complex.re_sum]
  refine sum_congr rfl ?_
  rintro ⟨r,s⟩ ha
  obtain ⟨hm,hrs⟩ := mem_filter.mp (hA ha)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  rw [entry_eq hM hP hR (hS _ hr).2 (hS _ hs).2 hq (hS _ hr).1 (hS _ hs).1 hn hw hnk hrs]
  simp only [test,mul_ite,mul_zero,mul_assoc]
theorem original_eq (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q P : ℝ) (l : ℕ) :
    doubleAxis B S v g M Q P l =
      ∑ z ∈ trials B Q l, v z.2.1*v z.2.2*
        (∑ a ∈ pairs S, g a.1*g a.2*test M P z.1 z.2.1 z.2.2 a) := by
  simp only [doubleAxis,chenFreeSum,trials,pairs,sum_filter,sum_product]
  refine sum_congr rfl fun q _ => sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hw : WCompatible q q n k
  swap
  · simp only [hw,and_false,if_false,shift_window_incompatible (dvd_mul_right _ _)
      (dvd_mul_right _ _) hw,mul_zero,ite_self,sum_const_zero]
  simp only [hw,and_true]
  by_cases hu : n/l = k/l ∧ n.Coprime k
  · rw [if_pos hu,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have he : chenFreeGate l r s n k ↔ r.Coprime s ∧ (n.Coprime r ∧ k.Coprime s) :=
      ⟨fun h => h.2.2, fun h => ⟨hu.1,hu.2,h⟩⟩
    simp only [he,test]
    split_ifs <;> first | (exfalso; tauto) | ring
  rw [if_neg hu]
  exact sum_eq_zero fun r _ => sum_eq_zero fun s _ =>
    if_neg (fun h => hu ⟨h.1,h.2.1⟩)
theorem exists_layer (hM : 0 < M) (hP : 0 < P) (hQ : 0 ≤ Q) (hR : 0 < R)
    (hS : ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ R) (hB : ∀ n ∈ B, 0 < n)
    (v g : ℕ → ℝ) (l : ℕ) :
    ∃ L : Finset ℕ, doubleAxis B S v g M Q P l ≤ layer B v M Q P R l (colored S L) (factor g) := by
  let C := (primes S).powerset
  have hC : C.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hsum : (∑ L ∈ C, layer B v M Q P R l (colored S L) (factor g)) =
      ∑ _L ∈ C, doubleAxis B S v g M Q P l := by
    rw [sum_const,nsmul_eq_mul,original_eq,mul_sum]
    unfold layer
    rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hqo,hn,_,_,hnk,hw⟩ := mem_trials.mp hz
    have he (L : Finset ℕ) := wave_re hM hP hR hS (outer_data hQ hqo).1
      (hB _ hn) hw hnk (show colored S L ⊆ pairs S from filter_subset _ _) (factor g)
    simp_rw [he]
    rw [← mul_sum,color_identity (fun r hr => (hS r hr).1)]
    ring
  by_contra! h
  exact (sum_lt_sum_of_nonempty hC (fun L _ => h L)).ne hsum
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleLive -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
variable {M P Q R W G T : ℝ} {q n k : ℕ} {A : Finset (ℕ × ℕ)} {F : Finset ℤ}
  {β : (ℕ × ℕ) → ℝ} {w : (ℕ × ℕ) → ℤ → ℂ} {c : ℤ}
theorem active_eq (hsep : separated A) (F : Finset ℤ) (c : ℤ) :
    active A F c = (keys A F c).filter (fun y => ¬ y.2 = 0) := by
  ext y
  simp only [active,fouvrySmallFactorActive,mem_filter,one_mul]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  obtain ⟨⟨⟨a,b⟩,u⟩,hz,rfl⟩ := mem_image.mp h.1
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hz).1
  exact ((hsep a ha a ha).mul_right (hsep a ha b hb)).mul_left
    ((hsep b hb a ha).mul_right (hsep b hb b hb))
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleScale -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
variable {x t ν L M P Q R W T : ℝ} {A : Finset (ℕ × ℕ)} {q n k : ℕ} {β : (ℕ × ℕ) → ℝ}
theorem height_small (hx : 1 < x) (hx₂ : 2 ≤ x) (p : Profile t ν L) (hR : 0 < R) (hu : R ≤ x^L)
    (hq : (q:ℝ) ≤ x^(ν-pad)) :
    2*height (x^(1-ν)) (x^(pad/4)) R q*R^2 ≤ x^2 := by
  have hx₀ := zero_lt_one.trans hx
  have hL : L ≤ 1/4 := by
    have hi := p.inner
    unfold gap slack at hi
    linarith only [hi,p.lo,p.short,κ_pos]
  have hH : height (x^(1-ν)) (x^(pad/4)) R q ≤ R^2/x^(pad/2) := by
    rw [height,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ x^(pad/4)*x^(ν-pad)*R^2*x^(pad/2) := by gcongr
      _ = R^2*(x^(pad/4)*x^(ν-pad)*x^(pad/2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← rpow_add hx₀,← rpow_add hx₀]
        exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [p.half,pad_range.1])
  have he : R^2*R^2 ≤ x := by
    calc
      _ ≤ (x^L)^2*(x^L)^2 := by gcongr
      _ = x^(4*L) := by rw [← pow_add,← rpow_mul_natCast hx₀.le]; norm_num; ring_nf
      _ ≤ x^(1:ℝ) := rpow_le_rpow_of_exponent_le hx.le (by linarith only [hL])
      _ = x := rpow_one _
  have hH' := hH.trans (div_le_self (sq_nonneg _) (one_le_rpow hx.le (half_pos pad_range.1).le))
  calc
    _ ≤ 2*R^2*R^2 := by gcongr
    _ = 2*(R^2*R^2) := by ring
    _ ≤ 2*x := by gcongr
    _ ≤ x^2 := by nlinarith only [hx₂]
theorem divisor_input (hM : 0 < M) (hP : 0 < P) (hR : 0 < R)
    (hA : ∀ a ∈ A, 0 < vol a ∧ (vol a:ℝ) ≤ R^2)
    (hu : 2*height M P R q*R^2 ≤ x^2)
    (hτ : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^2 → (m.divisors.card:ℝ) ≤ T) :
    DivisorBound A (Mixed.freq (height M P R q)) T := by
  intro a ha j hj k hk hne
  have hH : 0 ≤ height M P R q := by unfold height; positivity
  have hj' := ((Mixed.mem_freq hH).mp hj).2
  have hk' : (k.natAbs:ℝ) ≤ height M P R q := by
    rcases mem_insert.mp hk with rfl|hk
    · simpa only [Int.natAbs_zero,Nat.cast_zero] using hH
    exact ((Mixed.mem_freq hH).mp hk).2
  have hb : ((j-k).natAbs:ℝ) ≤ 2*height M P R q := by
    have hi := Int.natAbs_add_le j (-k)
    rw [Int.natAbs_neg,← sub_eq_add_neg] at hi
    exact (Nat.cast_le.mpr hi).trans (by rw [Nat.cast_add]; linarith only [hj',hk'])
  have hpos := (hA a ha).1
  refine hτ _ (Int.natAbs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr hne) (by positivity))) ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  exact (mul_le_mul hb (hA a ha).2 (Nat.cast_nonneg _) (by positivity)).trans hu
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
variable {M P Q N R J x t ν L W K : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ}
  {l : ℕ} {A : Finset (ℕ × ℕ)} {β : (ℕ × ℕ) → ℝ}
theorem colored_data (hR : 0 < R)
    (hS : ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ R ∧ R ≤ 2*(r:ℝ)) (D : Finset ℕ) :
    (∀ a ∈ colored S D, 0 < vol a ∧ R^2 ≤ 4*(vol a:ℝ) ∧ (vol a:ℝ) ≤ R^2) ∧
      ((colored S D).card:ℝ) ≤ R^2 := by
  constructor
  · intro a ha
    obtain ⟨hr,hs⟩ := mem_product.mp (colored_subset S D ha)
    obtain ⟨hr₀,hr₁,hr₂⟩ := hS _ hr
    obtain ⟨hs₀,hs₁,hs₂⟩ := hS _ hs
    refine ⟨Nat.mul_pos hr₀ hs₀,?_⟩
    rw [vol,Nat.cast_mul,sq]
    exact ⟨(mul_le_mul hr₂ hs₂ hR.le (by positivity)).trans_eq (by ring),
      mul_le_mul hr₁ hs₁ (Nat.cast_nonneg _) hR.le⟩
  · refine (Nat.cast_le.mpr (card_le_card (colored_subset S D))).trans ?_
    rw [card_product,← sq,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_scale hR.le
      (fun r hr => ⟨(hS _ hr).1,(hS _ hr).2.1⟩)) 2
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleCut -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Cut
variable {α δ : Type*} {I : Finset α} {J : Finset δ} {W Y : ℝ}
private def UniformSquare (I : Finset α) (J : Finset δ) (e : α → δ → ℂ) (W Y : ℝ) :=
  ∀ w : δ → ℂ, (∀ b ∈ J, ‖w b‖ ≤ W) →
    ∑ a ∈ I, ‖∑ b ∈ J, w b * e a b‖^2 ≤ Y
theorem signed {e : α → δ → ℂ} (h : UniformSquare I J e W Y)
    (u : α → ℝ) {w : δ → ℂ} (hw : ∀ b ∈ J, ‖w b‖ ≤ W) :
    ChenSignedBound I J (fun a b => u a*(w b*e a b).re)
      (sqrt (∑ a ∈ I, (u a)^2)*sqrt Y) := by
  intro f g hf hg
  let v (b : δ) := (g b:ℂ)*w b
  have hW (b : δ) (hb : b ∈ J) : ‖v b‖ ≤ W := by
    unfold v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg b hb)).trans (hw b hb)
  let z (a : α) := ∑ b ∈ J, v b * e a b
  have ha : 0 ≤ ∑ a ∈ I, (u a)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := (sum_nonneg fun _ _ => sq_nonneg _).trans (h v hW)
  have he : (∑ a ∈ I, ∑ b ∈ J, f a*g b*(u a*(w b*e a b).re)) =
      ∑ a ∈ I, (u a*f a)*(z a).re := by
    refine sum_congr rfl fun a _ => ?_
    simp only [z,v,Complex.re_sum,mul_sum,mul_assoc,Complex.re_ofReal_mul]
    exact sum_congr rfl fun b _ => by ring
  have hu : ∑ a ∈ I, (u a*f a)^2 ≤ ∑ a ∈ I,(u a)^2 := by
    refine sum_le_sum fun a ha => ?_
    rw [mul_pow,← sq_abs (f a)]
    exact mul_le_of_le_one_right (sq_nonneg _) ((pow_le_pow_left₀ (abs_nonneg _) (hf a ha) 2).trans_eq
      (one_pow 2))
  have hz : ∑ a ∈ I, (z a).re^2 ≤ Y := by
    refine le_trans ?_ (h v hW)
    refine sum_le_sum fun a _ => ?_
    rw [← sq_abs (z a).re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ha,sq_sqrt hY]
  exact (sum_mul_sq_le_sq_mul_sq I (fun a => u a*f a) (fun a => (z a).re)).trans
    (mul_le_mul hu hz (sum_nonneg fun _ _ => sq_nonneg _) ha)
theorem sharp {e : α → δ → ℂ} (h : UniformSquare I J e W Y)
    (u : α → ℝ) {w : δ → ℂ} (hw : ∀ b ∈ J, ‖w b‖ ≤ W)
    {P : α → δ → Prop} (hp : ChenNested I J P)
    {f : α → ℝ} (hf : ∀ a ∈ I, |f a| ≤ 1) :
    |∑ a ∈ I, ∑ b ∈ J, if P a b then u a*f a*(w b*e a b).re else 0| ≤
      (chenRankBits I:ℝ)*(sqrt (∑ a ∈ I, (u a)^2)*sqrt Y) := by
  have hc := ((signed h u hw).cut hp) f (fun _ => 1) hf (by simp)
  refine le_trans (le_of_eq ?_) hc
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [mul_one]
  split_ifs <;> ring
private def permitted (M P : ℝ) (z : (ℕ × ℕ × ℕ)) (b : ((ℕ × ℕ) × ℤ)) :=
  b.2 ∈ signedBand M P z.1 b.1.1 b.1.2
theorem nested {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (I : Finset (ℕ × ℕ × ℕ)) (J : Finset ((ℕ × ℕ) × ℤ)) :
    ChenNested I J (permitted M P) := by
  have hm {z z' : (ℕ × ℕ × ℕ)} (hz : z.1 ≤ z'.1) (b : ((ℕ × ℕ) × ℤ)) (_ : b ∈ J)
      (hb : permitted M P z b) : permitted M P z' b := by
    obtain ⟨hh,hu⟩ := (band_member hM hP).mp hb
    exact (band_member hM hP).mpr ⟨hh,hu.trans (by gcongr)⟩
  intro z _ z' _
  exact (le_total z.1 z'.1).imp (fun h => hm (z := z) (z' := z') h)
    (fun h => hm (z := z') (z' := z) h)
end Cut
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleSeparation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Cut
open MeasureTheory
variable {α δ : Type*} {I : Finset α} {J : Finset δ} {U W Y : ℝ}
theorem dual_square {y : α → ℝ} {C : ℝ}
    (h : |∑ a ∈ I, y a*y a| ≤ C*sqrt (∑ a ∈ I, (y a)^2)) :
    ∑ a ∈ I, (y a)^2 ≤ C^2 := by
  let Z := ∑ a ∈ I, (y a)^2
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  simp only [← sq] at h
  rw [abs_of_nonneg hz] at h
  rcases hz.eq_or_lt with h0|hp
  · exact (le_of_eq h0.symm).trans (sq_nonneg _)
  have ht : sqrt Z ≤ C := (mul_le_mul_iff_left₀ (sqrt_pos.2 hp)).mp
    ((show sqrt Z*sqrt Z = Z from mul_self_sqrt hz).trans_le h)
  exact (sq_sqrt hz).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) ht 2)
theorem integrated (hU : 0 < U) {e : α → δ → ℂ} (h : UniformSquare I J e W Y)
    {P : α → δ → Prop} (hp : ChenNested I J P) {f : ℝ → α → ℝ} {w : ℝ → δ → ℂ}
    (hf : ∀ τ a, a ∈ I → |f τ a| ≤ 1) (hw : ∀ τ b, b ∈ J → ‖w τ b‖ ≤ W)
    (cf : ∀ a, Continuous fun τ => f τ a) (cw : ∀ b, Continuous fun τ => w τ b)
    {y : α → ℝ}
    (he : ∀ a ∈ I, y a = ∑ b ∈ J, U * ∫ τ in Set.Icc 0 (10/U),
      if P a b then f τ a * (w τ b * e a b).re else 0) (hY : 0 ≤ Y) :
    ∑ a ∈ I, (y a)^2 ≤ (10*(chenRankBits I:ℝ))^2 * Y := by
  let S := Set.Icc 0 (10/U)
  let T (a : α) (b : δ) (τ : ℝ) := if P a b then y a*f τ a*(w τ b*e a b).re else 0
  let Z := ∑ a ∈ I, (y a)^2
  let K := (chenRankBits I:ℝ)*(sqrt Z*sqrt Y)
  have hi (a : α) (b : δ) : IntegrableOn (T a b) S := by
    apply Continuous.integrableOn_Icc
    by_cases ha : P a b
    · simp only [T,if_pos ha]
      exact (continuous_const.mul (cf a)).mul (Complex.continuous_re.comp
        ((cw b).mul (continuous_const (y := e a b))))
    simp only [T,if_neg ha]
    exact continuous_const
  have ht : (∑ a ∈ I, y a*y a) =
      U * ∫ τ in S, ∑ a ∈ I, ∑ b ∈ J, T a b τ := by
    rw [integral_finsetSum I (fun a _ => integrable_finsetSum J fun b _ => hi a b),mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum J (fun b _ => hi a b),mul_sum]
    conv_lhs => rhs; rw [he a ha]
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_left_comm,← integral_const_mul]
    unfold S
    congr 1
    apply integral_congr_ae
    filter_upwards with τ
    unfold T
    split_ifs <;> ring
  have hb : |∫ τ in S, ∑ a ∈ I, ∑ b ∈ J, T a b τ| ≤ K * (10/U) := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := K) isCompact_Icc.measure_lt_top
      (fun τ _ => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact sharp h y (hw τ) hp (hf τ)
    · rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity)]
  have hh : |∑ a ∈ I, y a*y a| ≤ (10*(chenRankBits I:ℝ)*sqrt Y)*sqrt Z := by
    rw [ht,abs_mul,abs_of_pos hU]
    refine (mul_le_mul_of_nonneg_left hb hU.le).trans_eq ?_
    unfold K
    field_simp
  exact (dual_square hh).trans_eq (by rw [mul_pow,sq_sqrt hY])
end Cut
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Cut
open MeasureTheory
variable {M P R U G : ℝ} {A : Finset (ℕ × ℕ)} {β : (ℕ × ℕ) → ℝ} {z : (ℕ × ℕ × ℕ)} {a : (ℕ × ℕ)}
private def shift (M : ℝ) (z : (ℕ × ℕ × ℕ)) : ℝ := -2/((z.2.1:ℝ)*M)
private def outside (M U τ : ℝ) (z : (ℕ × ℕ × ℕ)) := (z.1:ℝ)/U * dyadicCutoff (z.1*τ+shift M z)
private def inside (M : ℝ) (β : (ℕ × ℕ) → ℝ) (τ : ℝ) (b : ((ℕ × ℕ) × ℤ)) : ℂ :=
  let m := M/(vol b.1:ℝ)
  ((β b.1*m:ℝ):ℂ) * fourier b.2 ((-m*τ:ℝ):UnitAddCircle)
private def kernel (z : (ℕ × ℕ × ℕ)) (b : ((ℕ × ℕ) × ℤ)) :=
  ray z.2.2 z.2.1 (-2*offset z.1 z.2.1 z.2.2) b.1 b.2
theorem outside_continuous (M U : ℝ) (z : (ℕ × ℕ × ℕ)) :
    Continuous fun τ => outside M U τ z :=
  continuous_const.mul (dyadicCutoff_contDiff.continuous.comp
    ((continuous_const.mul continuous_id').add continuous_const))
theorem inside_continuous (M : ℝ) (β : (ℕ × ℕ) → ℝ) (b : ((ℕ × ℕ) × ℤ)) :
    Continuous fun τ => inside M β τ b := by
  simp only [inside,fourier_coe_apply]
  fun_prop
theorem outside_bound (hU : 0 < U) (hq : (z.1:ℝ) ≤ U) (M τ : ℝ) :
    |outside M U τ z| ≤ 1 := by
  rw [outside,abs_of_nonneg (mul_nonneg (by positivity) (dyadicCutoff_nonneg _))]
  exact (mul_le_of_le_one_right (by positivity) (dyadicCutoff_le_one _)).trans
    ((div_le_one hU).mpr hq)
theorem inside_bound (hM : 0 < M) (hR : 0 < R) (hG : 0 ≤ G)
    (hβ : ∀ a ∈ A, |β a| ≤ G)
    (hA : ∀ a ∈ A, 0 < vol a ∧ R^2 ≤ 4*(vol a:ℝ))
    (τ : ℝ) (b : ((ℕ × ℕ) × ℤ)) (hb : b.1 ∈ A) :
    ‖inside M β τ b‖ ≤ 4*G*M/R^2 := by
  obtain ⟨hv,hl⟩ := hA _ hb
  have hv' : 0 < (vol b.1:ℝ) := by positivity
  simp only [inside,norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < M/(vol b.1:ℝ))]
  calc
    _ ≤ G*(M/(vol b.1:ℝ)) := by gcongr; exact hβ _ hb
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ hv' (by positivity)]
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ G*M)).trans_eq (by ring)
theorem cutoff_zero (hM : 1 ≤ M) (hU : 0 < U) (hq : U ≤ 2*(z.1:ℝ))
    (hn : 0 < z.2.1) (τ : ℝ) (hτ : τ ∉ Set.Icc 0 (10/U)) :
    dyadicCutoff (z.1*τ+shift M z) = 0 := by
  have hn' : (1:ℝ) ≤ z.2.1 := by exact_mod_cast hn
  have hd : 1 ≤ (z.2.1:ℝ)*M := one_le_mul_of_one_le_of_one_le hn' hM
  have hs : shift M z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (zero_le_one.trans hd)
  have hs' : -2 ≤ shift M z := by
    rw [shift,neg_div,neg_le_neg_iff]
    exact div_le_self (by norm_num) hd
  apply fouvrySmallFactor_dyadic_support
  rintro ⟨ha,hb⟩
  have hp : 0 < (z.1:ℝ) := by linarith only [hU,hq]
  have ht : 0 ≤ τ := nonneg_of_mul_nonneg_right (by linarith only [ha,hs] :
    0 ≤ (z.1:ℝ)*τ) hp
  exact hτ ⟨ht,(le_div_iff₀ hU).mpr (by nlinarith only [hb,hs',mul_le_mul_of_nonneg_left hq ht])⟩
theorem affine (hM : 1 ≤ M) (hU : 0 < U) (hq : U ≤ 2*(z.1:ℝ)) (hn : 0 < z.2.1)
    (hv : 0 < vol a) (P : ℝ) (β : (ℕ × ℕ) → ℝ) (h : ℤ) :
    (amplitude M P z.1 z.2.1 β a h * kernel z (a,h)).re =
      U * ∫ τ in Set.Icc 0 (10/U), if permitted M P z (a,h) then
        outside M U τ z * (inside M β τ (a,h) * kernel z (a,h)).re else 0 := by
  by_cases hh : h ∈ signedBand M P z.1 a.1 a.2
  swap
  · simp [amplitude,permitted,hh]
  have hM' := zero_lt_one.trans_le hM
  have hq' : (0:ℝ) < z.1 := by linarith only [hU,hq]
  have hr := Nat.pos_of_mul_pos_right (show 0 < a.1*a.2 from hv)
  have hs := Nat.pos_of_mul_pos_left (show 0 < a.1*a.2 from hv)
  let m := M/(vol a:ℝ)
  let φ (τ : ℝ) := (dyadicCutoff (z.1*τ+shift M z):ℂ) *
    (fourier h ((-m*τ:ℝ):UnitAddCircle)*fourier h (0:UnitAddCircle))
  have ht : M/((z.1:ℝ)*a.1*a.2) = m/z.1 := by
    unfold m vol
    rw [Nat.cast_mul]
    field_simp
  have hd : (((-2:ℤ):ℝ)/((z.2.1:ℝ)*z.1*a.1*a.2)) = shift M z*(m/z.1) := by
    unfold shift m vol
    push_cast
    field_simp
  have hp := chenFourier_affine hq' m (shift M z) 0 h
  rw [zero_add] at hp
  have hφ : (∫ τ : ℝ, φ τ) = ∫ τ in Set.Icc 0 (10/U), φ τ := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => by
      simp only [φ,cutoff_zero hM hU hq hn τ hτ,Complex.ofReal_zero,zero_mul]
  have hep : permitted M P z (a,h) := hh
  simp only [amplitude,if_pos hh,if_pos hep,ht,hd]
  rw [mul_assoc _ (_ • _) (fourier h _),hp]
  change ((((β a*(z.1:ℝ):ℝ):ℂ) * (m • ∫ τ : ℝ, φ τ)) * kernel z (a,h)).re = _
  rw [hφ,Complex.real_smul,← integral_const_mul,← integral_const_mul,← integral_mul_const,
    ← integral_const_mul]
  let ψ (τ : ℝ) := ((β a*(z.1:ℝ):ℝ):ℂ) * ((m:ℂ)*φ τ) * kernel z (a,h)
  have hi : IntegrableOn ψ (Set.Icc 0 (10/U)) := by
    have hc := dyadicCutoff_contDiff.continuous
    apply Continuous.integrableOn_Icc
    simp only [ψ,φ,fourier_coe_apply]
    fun_prop
  change Complex.reCLM (∫ τ in Set.Icc 0 (10/U), ψ τ) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with τ
  change (ψ τ).re = _
  have h0 : fourier h (0:UnitAddCircle) = 1 := by simp [fourier_apply]
  simp only [ψ,φ,h0,mul_one,inside,outside,Complex.ofReal_mul,← mul_assoc]
  simp only [mul_assoc,Complex.re_ofReal_mul]
  unfold m
  field_simp
end Cut
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Cut
open MeasureTheory
variable {M P R G Y : ℝ} {A : Finset (ℕ × ℕ)} {β : (ℕ × ℕ) → ℝ} {I : Finset (ℕ × ℕ × ℕ)}
  {u : ℕ} {z : (ℕ × ℕ × ℕ)}
theorem freq_mono (hM : 0 < M) (hP : 0 < P) (hR : 0 < R) {q : ℕ} (hq : q ≤ u) :
    Mixed.freq (height M P R q) ⊆ Mixed.freq (height M P R u) := by
  intro h hh
  obtain ⟨h0,hh⟩ := (Mixed.mem_freq (by unfold height; positivity)).mp hh
  exact (Mixed.mem_freq (by unfold height; positivity)).mpr
    ⟨h0,hh.trans (by unfold height; gcongr)⟩
theorem full_integral (hM : 1 ≤ M) (hP : 0 < P) (hR : 0 < R) (hu : 0 < u)
    (hq : z.1 ≤ u) (hqu : (u:ℝ) ≤ 2*(z.1:ℝ)) (hn : 0 < z.2.1)
    (hA : ∀ a ∈ A, 0 < vol a ∧ (a.1:ℝ) ≤ R ∧ (a.2:ℝ) ≤ R) (β : (ℕ × ℕ) → ℝ) :
    (wave M P R A β z.1 z.2.1 z.2.2).re =
      ∑ b ∈ A ×ˢ Mixed.freq (height M P R u), (u:ℝ) * ∫ τ in Set.Icc 0 (10/(u:ℝ)),
        if permitted M P z b then outside M u τ z * (inside M β τ b * kernel z b).re else 0 := by
  have hM' := zero_lt_one.trans_le hM
  rw [wave,row,Complex.re_sum,sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [Complex.re_sum]
  obtain ⟨hv,hr,hs⟩ := hA _ ha
  refine Eq.trans (sum_subset (freq_mono hM' hP hR hq) ?_) ?_
  · intro h _ hh
    have hh' : h ∉ signedBand M P z.1 a.1 a.2 :=
      fun h' => hh (band_subset hM' hP hR hr hs z.1 h')
    simp only [amplitude,if_neg hh',zero_mul,Complex.zero_re]
  · exact sum_congr rfl fun h _ => affine hM (Nat.cast_pos.mpr hu) hqu hn hv P β h
theorem actual (hM : 1 ≤ M) (hP : 0 < P) (hR : 0 < R) (hu : 0 < u)
    (hz : ∀ z ∈ I, z.1 ≤ u ∧ (u:ℝ) ≤ 2*(z.1:ℝ) ∧ 0 < z.2.1)
    (hG : 0 ≤ G) (hβ : ∀ a ∈ A, |β a| ≤ G)
    (hA : ∀ a ∈ A, 0 < vol a ∧ R^2 ≤ 4*(vol a:ℝ) ∧ (a.1:ℝ) ≤ R ∧ (a.2:ℝ) ≤ R)
    (h : UniformSquare I (A ×ˢ Mixed.freq (height M P R u)) kernel (4*G*M/R^2) Y) :
    ∑ z ∈ I, (wave M P R A β z.1 z.2.1 z.2.2).re^2 ≤
      (10*(chenRankBits I:ℝ))^2 * Y := by
  have hu' := Nat.cast_pos (α := ℝ) |>.mpr hu
  have hM' := zero_lt_one.trans_le hM
  have hY : 0 ≤ Y := (sum_nonneg fun _ _ => sq_nonneg _).trans
    (h (fun _ => 0) (fun _ _ => by rw [norm_zero]; positivity))
  refine integrated hu' h (nested hM' hP _ _) (f := outside M u) (w := inside M β)
    (fun τ z ha => outside_bound hu' (Nat.cast_le.mpr (hz z ha).1) M τ)
    (fun τ b hb => inside_bound hM' hR hG hβ (fun a ha => ⟨(hA a ha).1,(hA a ha).2.1⟩)
      τ b (mem_product.mp hb).1) (outside_continuous M u) (inside_continuous M β) ?_ hY
  intro z ha
  obtain ⟨hq,hqu,hn⟩ := hz z ha
  exact full_integral hM hP hR hu hq hqu hn (fun a ha => ⟨(hA a ha).1,(hA a ha).2.2⟩) β
end Cut
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleTranslated -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
variable {N D J α : ℝ} {I : Finset (ℕ × ℕ × ℕ)} {f : ℤ} {X : ℕ → ℕ → ℝ}
private def blur (N D α : ℝ) (X : ℕ → ℕ → ℝ) :=
  ∑ n ∈ Icc (fouvrySmallFactorLeft N) (fouvrySmallFactorRight N),
    scaledDyadicCutoff N n * ∑ k ∈ chenTranslateSupport D (α*n),
      scaledDyadicCutoff D ((k:ℝ)-α*n) * X n k
private def Equation (f : ℤ) (z : (ℕ × ℕ × ℕ)) := (z.2.1:ℤ)-z.2.2 = z.1*f
theorem inject (hf : f ≠ 0) (he : ∀ z ∈ I, Equation f z) :
    Set.InjOn (fun z : (ℕ × ℕ × ℕ) => z.2) I := by
  rintro ⟨q,n,k⟩ ha ⟨u,n',k'⟩ hb h
  change (n,k) = (n',k') at h
  cases h
  have hq : (q:ℤ)*f = (u:ℤ)*f := (he _ ha).symm.trans (he _ hb)
  have : q = u := Int.ofNat_inj.mp (mul_right_cancel₀ hf hq)
  rw [this]
theorem included (hN : 0 < N) {n : ℕ} (hn : (n:ℝ) ∈ Set.Icc N (2*N)) :
    n ∈ Icc (fouvrySmallFactorLeft N) (fouvrySmallFactorRight N) :=
  mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [hn.1,hN]),
    Nat.le_floor (by linarith only [hn.2,hN])⟩
theorem single (hN : 0 < N) (hD : 0 < D) (hf : f ≠ 0) (he : ∀ z ∈ I, Equation f z)
    (hn : ∀ z ∈ I, (z.2.1:ℝ) ∈ Set.Icc N (2*N))
    (hk : ∀ z ∈ I, (z.2.2:ℝ)-α*z.2.1 ∈ Set.Icc D (2*D))
    (hx : ∀ n k, 0 ≤ X n k) :
    ∑ z ∈ I, X z.2.1 z.2.2 ≤ blur N D α X := by
  let L := Icc (fouvrySmallFactorLeft N) (fouvrySmallFactorRight N)
  have hL (z : (ℕ × ℕ × ℕ)) (hz : z ∈ I) : z.2.1 ∈ L := included hN (hn z hz)
  rw [← sum_fiberwise_of_maps_to (g := fun z : (ℕ × ℕ × ℕ) => z.2.1) hL]
  refine sum_le_sum fun n _ => ?_
  let B := I.filter fun z => z.2.1 = n
  let Y (k : ℕ) := scaledDyadicCutoff N n * (scaledDyadicCutoff D ((k:ℝ)-α*n)*X n k)
  have hY (z : (ℕ × ℕ × ℕ)) (hz : z ∈ B) : Y z.2.2 = X z.2.1 z.2.2 := by
    obtain ⟨h,heq⟩ := mem_filter.mp hz
    unfold Y
    rw [← heq,scaledDyadicCutoff_eq_one hN (hn _ h),scaledDyadicCutoff_eq_one hD (hk _ h),
      one_mul,one_mul]
  have hi : Set.InjOn (fun z : (ℕ × ℕ × ℕ) => z.2.2) B := by
    intro z hz w hw h
    obtain ⟨hz,hnz⟩ := mem_filter.mp hz
    obtain ⟨hw,hnw⟩ := mem_filter.mp hw
    exact inject hf he hz hw (Prod.ext (hnz.trans hnw.symm) h)
  have hs : B.image (fun z => z.2.2) ⊆ chenTranslateSupport D (α*n) := by
    intro k h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,heq⟩ := mem_filter.mp hz
    rw [← heq]
    exact chenTranslate_mem hD _ ((scaledDyadicCutoff_eq_one hD (hk _ hz)).trans_ne one_ne_zero)
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f := Y) hs
    (fun k _ _ => mul_nonneg (scaledDyadicCutoff_nonneg _ _)
      (mul_nonneg (scaledDyadicCutoff_nonneg _ _) (hx n k))))
  rw [sum_image hi]
  exact sum_congr rfl fun z hz => (hY z hz).symm
private def slope (c J N : ℝ) := 1-c*J/N
theorem low (hN : 0 < N) (hJ : 0 < J) {n k : ℝ} (hn : N ≤ n) (h : 2*n ≤ 3*N)
    (hk : |k-n| ≤ 2*J) : k-slope 14 J N*n ∈ Set.Icc (12*J) (2*(12*J)) := by
  have hu : 14*J/N*n ∈ Set.Icc (14*J) (21*J) := by
    rw [div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ hN).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hn hJ.le]),
      (div_le_iff₀ hN).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hJ.le])⟩
  rw [slope,sub_mul,one_mul]
  constructor <;> linarith only [hu.1,hu.2,(abs_le.mp hk).1,(abs_le.mp hk).2,hJ]
theorem high (hN : 0 < N) (hJ : 0 < J) {n k : ℝ} (hn : n ≤ 2*N) (h : 3*N ≤ 2*n)
    (hk : |k-n| ≤ 2*J) : k-slope 10 J N*n ∈ Set.Icc (12*J) (2*(12*J)) := by
  have hu : 10*J/N*n ∈ Set.Icc (15*J) (20*J) := by
    rw [div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ hN).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hJ.le]),
      (div_le_iff₀ hN).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hn hJ.le])⟩
  rw [slope,sub_mul,one_mul]
  constructor <;> linarith only [hu.1,hu.2,(abs_le.mp hk).1,(abs_le.mp hk).2,hJ]
theorem cover (hN : 0 < N) (hJ : 0 < J) (hf : f ≠ 0) (he : ∀ z ∈ I, Equation f z)
    (hn : ∀ z ∈ I, (z.2.1:ℝ) ∈ Set.Icc N (2*N))
    (hk : ∀ z ∈ I, |(z.2.2:ℝ)-z.2.1| ≤ 2*J) (hx : ∀ n k, 0 ≤ X n k) :
    ∑ z ∈ I, X z.2.1 z.2.2 ≤
      blur N (12*J) (slope 14 J N) X + blur N (12*J) (slope 10 J N) X := by
  rw [← sum_filter_add_sum_filter_not I (fun z => 2*(z.2.1:ℝ) ≤ 3*N)]
  refine add_le_add (single hN (by positivity) hf (fun z hz => he z (mem_filter.mp hz).1)
    (fun z hz => hn z (mem_filter.mp hz).1) ?_ hx)
    (single hN (by positivity) hf (fun z hz => he z (mem_filter.mp hz).1)
    (fun z hz => hn z (mem_filter.mp hz).1) ?_ hx)
  · intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact low hN hJ (hn _ hz).1 h (hk _ hz)
  · intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact high hN hJ (hn _ hz).2 (le_of_not_ge h) (hk _ hz)
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
variable {N D α W T : ℝ} {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {c : ℤ}
  {w : (ℕ × ℕ) → ℤ → ℂ}
private def outer (N D α : ℝ) (y : (ℕ × ℕ) × ℤ) :=
  chenTranslatedInverseRow y.1.1 y.1.2 (fouvrySmallFactorLeft N) (fouvrySmallFactorRight N)
    (fun v => (dyadicCutoff v:ℂ)) N D α y.2
private def cross (N D α : ℝ) (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (w : (ℕ × ℕ) → ℤ → ℂ) (c : ℤ) :=
  ∑ y ∈ active A F c, coeff A F c (paired w) y * outer N D α y
theorem outer_eq (N D α : ℝ) (y : (ℕ × ℕ) × ℤ) :
    outer N D α y =
      ∑ n ∈ Icc (fouvrySmallFactorLeft N) (fouvrySmallFactorRight N),
        (scaledDyadicCutoff N n:ℂ) * ∑ k ∈ chenTranslateSupport D (α*n),
          (scaledDyadicCutoff D ((k:ℝ)-α*n):ℂ)*fouvrySmallFactorProductPhase k n y := by
  have h (k n : ℕ) : fouvrySmallFactorProductPhase (y.1.1*k) n ((1,y.1.2),y.2) =
      fouvrySmallFactorProductPhase k n y := by
    simp only [fouvrySmallFactorProductPhase,mul_one,mul_comm y.1.1 k]
  simp only [outer,chenTranslatedInverseRow,h,scaledDyadicCutoff]
theorem shifted_mass (hD : 1 ≤ D) (a : ℝ) :
    ∑ k ∈ chenTranslateSupport D a, scaledDyadicCutoff D ((k:ℝ)-a) ≤ 4*D := by
  let B := (chenTranslateSupport D a).filter (fun k : ℕ => scaledDyadicCutoff D ((k:ℝ)-a) ≠ 0)
  have hD' := zero_lt_one.trans_le hD
  have hc : (B.card:ℝ) ≤ 4*D := by
    rcases B.eq_empty_or_nonempty with he|⟨k,hk⟩
    · rw [he,card_empty,Nat.cast_zero]; positivity
    have hs : B ⊆ Icc ⌈a⌉₊ ⌊a+3*D⌋₊ := by
      intro r hr
      obtain ⟨hl,hu⟩ := scaledDyadicCutoff_mem_Icc_of_ne_zero hD' (mem_filter.mp hr).2
      exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [hl,hD]),
        Nat.le_floor (by linarith only [hu])⟩
    have ha := mem_Icc.mp (hs hk)
    have hb : 0 ≤ a+3*D := by
      have hu := (scaledDyadicCutoff_mem_Icc_of_ne_zero hD' (mem_filter.mp hk).2).2
      linarith only [hu,Nat.cast_nonneg (α := ℝ) k]
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [Nat.le_ceil a,Nat.floor_le hb,hD]
  have he : ∑ k ∈ B, scaledDyadicCutoff D ((k:ℝ)-a) =
      ∑ k ∈ chenTranslateSupport D a, scaledDyadicCutoff D ((k:ℝ)-a) := by
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hh
    by_contra h
    exact hh (mem_filter.mpr ⟨hk,h⟩)
  rw [← he]
  refine (sum_le_sum (fun k (_ : k ∈ B) => scaledDyadicCutoff_le_one D ((k:ℝ)-a))).trans ?_
  simpa using hc
theorem outer_bound (hN : 1 ≤ N) (hD : 1 ≤ D) (α : ℝ) (y : (ℕ × ℕ) × ℤ) :
    ‖outer N D α y‖ ≤ 12*N*D := by
  have hD' := zero_lt_one.trans_le hD
  let I := Icc (fouvrySmallFactorLeft N) (fouvrySmallFactorRight N)
  have hc : (I.card:ℝ) ≤ 3*N := by
    have hl := (fouvrySmallFactor_endpoints hN).1
    have hi : I.card ≤ fouvrySmallFactorRight N := by unfold I; rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr hi).trans (fouvrySmallFactor_endpoints hN).2.2.2.1
  have hp (n k : ℕ) : ‖fouvrySmallFactorProductPhase k n y‖ ≤ 1 := by
    unfold fouvrySmallFactorProductPhase
    split_ifs
    · simp only [fourier_apply,Circle.norm_coe,le_refl]
    simp
  rw [outer_eq]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _n ∈ I, 4*D) ?_ ?_)
  · refine sum_le_sum fun n hn => ?_
    rw [norm_mul,Complex.norm_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (scaledDyadicCutoff_le_one _ _)).trans
      ((norm_sum_le _ _).trans (le_trans ?_ (shifted_mass hD (α*n))))
    refine sum_le_sum fun k hk => ?_
    rw [norm_mul,Complex.norm_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
    exact mul_le_of_le_one_right (scaledDyadicCutoff_nonneg _ _) (hp n k)
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*D)).trans_eq (by ring)
theorem expand (hN : 1 ≤ N) (hA : ∀ a ∈ A, 0 < vol a) (hsep : separated A)
    (F : Finset ℤ) (w : (ℕ × ℕ) → ℤ → ℂ) (c : ℤ) (D α : ℝ) :
    blur N D α (fun n k => ‖row A F w c n k‖^2) =
      (∑ y ∈ keys A F c, coeff A F c (paired w) y * outer N D α y).re := by
  have he : ((blur N D α (fun n k => ‖row A F w c n k‖^2):ℝ):ℂ) =
      ∑ y ∈ keys A F c, coeff A F c (paired w) y * outer N D α y := by
    simp only [blur,Complex.ofReal_sum,Complex.ofReal_mul,outer_eq,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hn' := (fouvrySmallFactor_endpoints hN).1.trans_le (mem_Icc.mp hn).1
    rw [square_eq hn' hA hsep,mul_sum,mul_sum]
    exact sum_congr rfl fun y _ => by ring
  exact congrArg Complex.re he
theorem price (hN : 1 ≤ N) (hD : 1 ≤ D) (hA : ∀ a ∈ A, 0 < vol a)
    (hsep : separated A) (hF : 0 ∉ F) (hT : DivisorBound A F T) (hc : c ≠ 0)
    (hW : 0 ≤ W) (hw : ∀ a ∈ A, ∀ h ∈ F, ‖w a h‖ ≤ W) (α : ℝ) :
    blur N D α (fun n k => ‖row A F w c n k‖^2) ≤
      W^2*(12*N*D)*((A.card:ℝ)*F.card*T^2) + ‖cross N D α A F w c‖ := by
  have hn := zero_lt_one.trans_le hN
  have hd := zero_lt_one.trans_le hD
  rw [expand hN hA hsep,← sum_filter_add_sum_filter_not (keys A F c) (fun y => y.2 = 0),
    ← active_eq hsep]
  exact (Complex.re_le_norm _).trans ((norm_add_le _ _).trans
    (add_le_add (diagonal_bound hA hF hT hc hW hw _ (by positivity) (outer_bound hN hD α)) le_rfl))
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
variable {x J N M P R G Q Y : ℝ} {I : Finset (ℕ × ℕ × ℕ)} {u l : ℕ}
  {B : Finset ℕ} {A : Finset (ℕ × ℕ)} {β : (ℕ × ℕ) → ℝ} {f : ℤ}
private def index (z : (ℕ × ℕ × ℕ)) := Nat.log 2 z.1
private def step (z : (ℕ × ℕ × ℕ)) := offset z.1 z.2.1 z.2.2
private def ranges (N J : ℝ) (z : (ℕ × ℕ × ℕ)) :=
  (z.2.1:ℝ) ∈ Set.Icc N (2*N) ∧ (z.2.2:ℝ) ∈ Set.Icc N (2*N) ∧
  |(z.2.2:ℝ)-z.2.1| ≤ 2*J
theorem offset_size {z : (ℕ × ℕ × ℕ)} (hz : ranges N J z) (he : Equation f z) :
    (z.1:ℝ) * f.natAbs ≤ 2*J := by
  have h : (z.2.1:ℝ)-z.2.2 = (z.1:ℝ)*f := by unfold Equation at he; exact_mod_cast he
  have hf : (f.natAbs:ℝ) = |(f:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs f)
  rw [hf,← abs_of_nonneg (Nat.cast_nonneg z.1 : (0:ℝ) ≤ z.1),← abs_mul,← h,abs_sub_comm]
  exact hz.2.2
theorem signed_sizes (hJ : 0 < J) (hu : 0 < u)
    (hq : ∀ z ∈ I, (u:ℝ) ≤ 2*(z.1:ℝ))
    (hz : ∀ z ∈ I, ranges N J z)
    (he : ∀ z ∈ I, Equation (step z) z) (hf : ∀ z ∈ I, step z ≠ 0) :
    ∀ z ∈ I, step z ∈ Mixed.freq (4*J/u) := by
  intro z ha
  refine (Mixed.mem_freq (by positivity)).mpr ⟨hf _ ha,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have hh := mul_le_mul_of_nonneg_right (hq z ha) (Nat.cast_nonneg (α := ℝ) (step z).natAbs)
  linarith only [hh,offset_size (hz z ha) (he z ha)]
theorem rank_bound (hx : 4 ≤ x) (hl : 1 ≤ log x)
    (hn : 0 < N) (hnx : N^2 ≤ x) (hf : f ≠ 0)
    (he : ∀ z ∈ I, Equation f z) (hz : ∀ z ∈ I, ranges N J z) :
    (chenRankBits I:ℝ) ≤ (1+2/log 2) * log x := by
  have hc : (I.card:ℝ) ≤ x^2 := by
    let V := Icc 1 ⌊2*N⌋₊
    have hm (n : ℕ) (h : (n:ℝ) ∈ Set.Icc N (2*N)) : n ∈ V :=
      mem_Icc.mpr ⟨Nat.cast_pos.mp (hn.trans_le h.1),Nat.le_floor h.2⟩
    have hi := card_le_card_of_injOn (fun z : (ℕ × ℕ × ℕ) => z.2)
      (t := V ×ˢ V) (fun z ha => mem_product.mpr ⟨hm _ (hz _ ha).1,hm _ (hz _ ha).2.1⟩)
      (inject hf he)
    refine (Nat.cast_le.mpr hi).trans ?_
    have hV : (V.card:ℝ) ≤ 2*N := by simpa [V] using (Nat.floor_le (by positivity : 0 ≤ 2*N))
    rw [card_product,← sq,Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hV 2).trans (by nlinarith only [hnx,hx])
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  by_cases hi : I.card = 0
  · simp only [chenRankBits,hi,Nat.log_zero_right,zero_add,Nat.cast_one]
    exact hl.trans (le_mul_of_one_le_left (by linarith only [hl])
      (le_add_of_nonneg_right (by positivity)))
  have hp : (2:ℝ)^(Nat.log 2 I.card) ≤ (I.card:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hi
  have ht := log_le_log (by positivity) (hp.trans hc)
  rw [log_pow,log_pow] at ht
  push_cast at ht
  rw [chenRankBits,Nat.cast_add,Nat.cast_one,add_mul,one_mul,div_mul_eq_mul_div]
  linarith only [hl,(le_div_iff₀ h2).mpr ht]
theorem dyad_top (hne : I.Nonempty) (hq : ∀ z ∈ I, 0 < z.1 ∧ (z.1:ℝ) ≤ Q)
    {i : ℕ} (hi : ∀ z ∈ I, index z = i) :
    ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ Q ∧ ∀ z ∈ I, z.1 ≤ u ∧ (u:ℝ) ≤ 2*(z.1:ℝ) := by
  obtain ⟨w,hw,hu⟩ := exists_max_image I (fun z => z.1) hne
  refine ⟨w.1,(hq w hw).1,(hq w hw).2,fun z hz => ⟨hu z hz,?_⟩⟩
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) w.1
  change w.1 < 2^(index w+1) at hh
  rw [hi _ hw,← hi _ hz,pow_succ,mul_comm] at hh
  exact_mod_cast hh.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (hq z hz).1.ne'))
theorem roots (hx : 4 ≤ x) (hl : 1 ≤ log x) (hQx : Q ≤ x)
    (hq : ∀ z ∈ I, 0 < z.1 ∧ (z.1:ℝ) ≤ Q) (hJ : 0 < J)
    (hz : ∀ z ∈ I, ranges N J z) (he : ∀ z ∈ I, Equation (step z) z)
    (hf : ∀ z ∈ I, step z ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) (y : (ℕ × ℕ × ℕ) → ℝ)
    (hb : ∀ (u : ℕ), 0 < u → (u:ℝ) ≤ Q → ∀ f ∈ Mixed.freq (4*J/u),
      ∀ T ⊆ I, (∀ z ∈ T, z.1 ≤ u ∧ (u:ℝ) ≤ 2*(z.1:ℝ)) →
      (∀ z ∈ T, step z = f) → ∑ z ∈ T, y z ≤ K*u) :
    ∑ z ∈ I, y z ≤ ((1+2/log 2)*log x)*(8*J*K) := by
  have hx' : 0 < x := by linarith only [hx]
  let D := range (chenSwitchBits x)
  have hd (z : (ℕ × ℕ × ℕ)) (hz : z ∈ I) : index z ∈ D := by
    have hu : z.1 ≤ ⌊2*x⌋₊ := Nat.le_floor (by linarith only [(hq z hz).2,hQx,hx'])
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : z.1 ≤ ⌊2*x⌋₊+2)))
  rw [← sum_fiberwise_of_maps_to hd]
  refine le_trans (b := ∑ _i ∈ D, 8*J*K) (sum_le_sum fun i _ => ?_) ?_
  · let S := I.filter fun z => index z = i
    have hs : S ⊆ I := filter_subset _ _
    rcases S.eq_empty_or_nonempty with h0|hne
    · change (∑ z ∈ S,y z) ≤ _
      rw [h0,sum_empty]; positivity
    obtain ⟨u,hu,huQ,hqu⟩ := dyad_top hne (fun z h => hq z (hs h))
      (fun z h => (mem_filter.mp h).2)
    have hF := signed_sizes hJ hu (fun z h => (hqu z h).2) (fun z h => hz z (hs h))
      (fun z h => he z (hs h)) (fun z h => hf z (hs h))
    change (∑ z ∈ S,y z) ≤ _
    rw [← sum_fiberwise_of_maps_to hF]
    refine (sum_le_sum (fun f h => hb u hu huQ f h _ ((filter_subset _ _).trans hs)
      (fun z hz => hqu z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Mixed.freq_card (by positivity)) (by positivity : 0 ≤ K*u)).trans_eq ?_
    field_simp
    ring
  · rw [sum_const,nsmul_eq_mul,show D = range _ from rfl,card_range]
    exact mul_le_mul_of_nonneg_right (chenSwitchBits_le hx hl) (by positivity)
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
variable {M N Q P R J T W K x : ℝ} {u : ℕ} {I : Finset (ℕ × ℕ × ℕ)}
  {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {f : ℤ} {β : (ℕ × ℕ) → ℝ}
private def CrossBound (N J : ℝ) (A : Finset (ℕ × ℕ)) (F : Finset ℤ) (c : ℤ) (W K : ℝ) :=
  ∀ w : (ℕ × ℕ) → ℤ → ℂ, (∀ a ∈ A, ∀ h ∈ F, ‖w a h‖ ≤ W) →
    ∀ b : ℝ, b = 14 ∨ b = 10 →
      ‖cross N (12*J) (slope b J N) A F w c‖ ≤ K
theorem fixed (hN : 1 ≤ N) (hJ : 1 ≤ J) (hf : f ≠ 0)
    (he : ∀ z ∈ I, Equation f z) (hs : ∀ z ∈ I, step z = f)
    (hz : ∀ z ∈ I, ranges N J z)
    (hA : ∀ a ∈ A, 0 < vol a) (hsep : separated A) (hF : 0 ∉ F)
    (hT : DivisorBound A F T) (hW : 0 ≤ W)
    (hc : CrossBound N J A F (-2*f) W K) :
    Cut.UniformSquare I (A ×ˢ F) Cut.kernel W
      (2*(W^2*(12*N*(12*J))*((A.card:ℝ)*F.card*T^2)+K)) := by
  intro v hv
  let w (a : (ℕ × ℕ)) (h : ℤ) := v (a,h)
  have hw (a : (ℕ × ℕ)) (ha : a ∈ A) (h : ℤ) (hh : h ∈ F) : ‖w a h‖ ≤ W :=
    hv _ (mem_product.mpr ⟨ha,hh⟩)
  have H : -2*f ≠ 0 := mul_ne_zero (by norm_num) hf
  let X (n k : ℕ) := ‖row A F w (-2*f) n k‖^2
  have hB (b : ℝ) (hb : b = 14 ∨ b = 10) :
      blur N (12*J) (slope b J N) X ≤ W^2*(12*N*(12*J))*((A.card:ℝ)*F.card*T^2)+K :=
    (price hN (by linarith only [hJ]) hA hsep hF hT H hW hw _).trans
      (add_le_add le_rfl (hc w hw b hb))
  rw [two_mul]
  refine le_trans (b := ∑ z ∈ I, X z.2.1 z.2.2) (le_of_eq ?_)
    ((cover (zero_lt_one.trans_le hN) (zero_lt_one.trans_le hJ) hf he
      (fun z h => (hz z h).1) (fun z h => (hz z h).2.2) (fun _ _ => sq_nonneg _)).trans
      (add_le_add (hB 14 (.inl rfl)) (hB 10 (.inr rfl))))
  refine sum_congr rfl fun z ha => ?_
  have hh : offset z.1 z.2.1 z.2.2 = f := hs _ ha
  simp only [sum_product,Cut.kernel,hh,X,row,w]
private def priceUnit (M N P J T : ℝ) := N*J*M*P*T^6
theorem diag (hM : 0 < M) (hP : 0 < P) (hR : 0 < R) (hN : 0 < N) (hJ : 0 < J)
    (ha : (A.card:ℝ) ≤ R^2) (u : ℕ) (T : ℝ) :
    (4*T^2*M/R^2)^2*(12*N*(12*J))*
        ((A.card:ℝ)*(Mixed.freq (height M P R u)).card*T^2) ≤
      4608*priceUnit M N P J T*u := by
  have hH : 0 ≤ height M P R u := by unfold height; positivity
  have hb := Mixed.freq_card hH
  calc
    _ ≤ (4*T^2*M/R^2)^2*(12*N*(12*J))*(R^2*(2*height M P R u)*T^2) := by gcongr
    _ = _ := by unfold height priceUnit; field_simp; ring
private def rate := 1+2/log 2
theorem rate_pos : 0 < rate := by
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  unfold rate
  positivity
theorem piece (hx : 4 ≤ x) (hl : 1 ≤ log x) (hM : 1 ≤ M) (hP : 0 < P) (hR : 0 < R)
    (hN : 1 ≤ N) (hnx : N^2 ≤ x) (hJ : 1 ≤ J)
    (hK : 0 ≤ K) (hA : ∀ a ∈ A, 0 < vol a ∧ R^2 ≤ 4*(vol a:ℝ) ∧
      (a.1:ℝ) ≤ R ∧ (a.2:ℝ) ≤ R) (ha : (A.card:ℝ) ≤ R^2)
    (hsep : separated A) (hβ : ∀ a ∈ A, |β a| ≤ T^2)
    (hu : 0 < u) (hf : f ≠ 0) (he : ∀ z ∈ I, Equation f z)
    (hs : ∀ z ∈ I, step z = f) (hz : ∀ z ∈ I, ranges N J z)
    (hq : ∀ z ∈ I, z.1 ≤ u ∧ (u:ℝ) ≤ 2*(z.1:ℝ))
    (hT : DivisorBound A (Mixed.freq (height M P R u)) T)
    (hc : CrossBound N J A (Mixed.freq (height M P R u)) (-2*f) (4*T^2*M/R^2)
      (K*priceUnit M N P J T*u)) :
    ∑ z ∈ I, (wave M P R A β z.1 z.2.1 z.2.2).re^2 ≤
      ((10*(rate*log x))^2*(2*(4608+K)*priceUnit M N P J T))*u := by
  have hM' := zero_lt_one.trans_le hM
  have hN' := zero_lt_one.trans_le hN
  have hJ' := zero_lt_one.trans_le hJ
  have hlog := zero_lt_one.trans_le hl
  have hp : 0 ≤ priceUnit M N P J T := by unfold priceUnit; positivity
  have hr := rate_pos
  have hF : (0:ℤ) ∉ Mixed.freq (height M P R u) :=
    fun h => ((Mixed.mem_freq (by unfold height; positivity)).mp h).1 rfl
  have hm := fixed hN hJ hf he hs hz (fun a h => (hA a h).1) hsep hF hT (by positivity) hc
  have hq' (z : (ℕ × ℕ × ℕ)) (h : z ∈ I) : z.1 ≤ u ∧ (u:ℝ) ≤ 2*(z.1:ℝ) ∧ 0 < z.2.1 :=
    ⟨(hq z h).1,(hq z h).2,Nat.cast_pos.mp (hN'.trans_le (hz z h).1.1)⟩
  refine (Cut.actual hM hP hR hu hq' (sq_nonneg _) hβ hA hm).trans ?_
  have hb := rank_bound hx hl hN' hnx hf he hz
  have hd := diag hM' hP hR hN' hJ' ha u T
  calc
    _ ≤ (10*(rate*log x))^2*(2*(4608*priceUnit M N P J T*u+K*priceUnit M N P J T*u)) := by
      unfold rate
      gcongr
    _ = _ := by ring
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
variable {x ν t L M N Q P J T K : ℝ} {B : Finset ℕ} {l : ℕ}
private def small (x : ℝ) := x^(pad/48)
private def total (K : ℝ) := 1600*(4608+K)*rate^3
theorem total_pos (hK : 0 ≤ K) : 0 < total K := by
  have hr := rate_pos
  unfold total
  positivity
theorem trial_data (hx : 1 < x) (p : Profile t ν L)
    (hB : B ⊆ (fullLevelShortSupport x ν).filter Squarefree)
    (hl : 0 < l) (hlJ : (l:ℝ) ≤ 2*J) (hQ : 0 ≤ Q)
    (z : (ℕ × ℕ × ℕ)) (hz : z ∈ trials B Q l) :
    (0 < z.1 ∧ (z.1:ℝ) ≤ Q) ∧ ranges (x^ν) J z ∧ Equation (step z) z ∧ step z ≠ 0 := by
  obtain ⟨hqo,hn,hk,hb,hc,hw⟩ := mem_trials.mp hz
  have hq := outer_data hQ hqo
  have hi (n : ℕ) (hn : n ∈ B) : (n:ℝ) ∈ Set.Icc (x^ν) (2*x^ν) := by
    have h := (mem_filter.mp (mem_filter.mp (hB hn)).1).2
    exact ⟨h.1.le,h.2.1⟩
  refine ⟨hq,⟨hi _ hn,hi _ hk,?_⟩,offset_eq hq.1 hw,
    (short_offset hx p hB hn hk hq.1 hw hc).1⟩
  have hs : z.2.2 ≤ z.2.1 + l ∧ z.2.1 ≤ z.2.2 + l := by
    have h := block_interval hl z.2.1 z.2.2 hb
    have h' := block_interval hl z.2.1 z.2.1 rfl
    omega
  have ha : (z.2.2:ℝ) ≤ z.2.1+(l:ℝ) := by exact_mod_cast hs.1
  have he : (z.2.1:ℝ) ≤ z.2.2+(l:ℝ) := by exact_mod_cast hs.2
  exact abs_le.mpr (by constructor <;> linarith only [ha,he,hlJ])
theorem real_square {v : ℕ → ℝ} (hv : ∀ n ∈ B, |v n| ≤ 1)
    (M Q P R : ℝ) (l : ℕ) (A : Finset (ℕ × ℕ)) (β : (ℕ × ℕ) → ℝ) :
    (layer B v M Q P R l A β)^2 ≤ ((trials B Q l).card:ℝ)*
      ∑ z ∈ trials B Q l, (wave M P R A β z.1 z.2.1 z.2.2).re^2 := by
  let I := trials B Q l
  let a (z : (ℕ × ℕ × ℕ)) := v z.2.1*v z.2.2
  let b (z : (ℕ × ℕ × ℕ)) := (wave M P R A β z.1 z.2.1 z.2.2).re
  refine (sum_mul_sq_le_sq_mul_sq I a b).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← mul_one (I.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨_,hn,hk,_⟩ := mem_trials.mp hz
  have hu : |a z| ≤ 1 := by
    unfold a
    rw [abs_mul]
    exact (mul_le_mul (hv _ hn) (hv _ hk) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq (one_pow 2)
theorem short_square (hx : 1 < x) (hν : ν ≤ 1/2) : (x^ν)^2 ≤ x := by
  have hx₀ := zero_lt_one.trans hx
  rw [← rpow_mul_natCast hx₀.le]
  refine (rpow_le_rpow_of_exponent_le hx.le (show ν*(↑(2:ℕ):ℝ) ≤ 1 by push_cast; linarith only [hν])).trans_eq
    (rpow_one x)
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
private def Box (A : Finset (ℕ × ℕ)) (R : ℝ) : Prop :=
  separated A ∧ (A.card:ℝ) ≤ R^2 ∧ ∀ a ∈ A,
    (0 < a.1 ∧ (a.1:ℝ) ≤ R ∧ R ≤ 2*(a.1:ℝ)) ∧
    (0 < a.2 ∧ (a.2:ℝ) ≤ R ∧ R ≤ 2*(a.2:ℝ))
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu
end
end
/- H1DoubleSpectrum -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
private def unit (x : ℝ) := x^(pad/16)
private def heightCut (E R : ℝ) := ⌊16*R^4/E^10⌋₊
variable {x ν R E N J L S P F : ℝ} {u : ℕ} {f : ℤ}
theorem powers (hx : 1 < x) (hν : ν ≤ 1/2) :
    1 ≤ unit x ∧ x^(ν-pad/2)*unit x^8 = x^ν ∧
    x^(pad/4)*x^(ν-pad)*unit x^12 ≤ x^(1-ν) ∧
    x^(pad/4)*x^(ν-7*pad/8)*unit x^10 ≤ x^(1-ν) := by
  have hx₀ := zero_lt_one.trans hx
  unfold unit
  refine ⟨one_le_rpow hx.le (by linarith only [pad_range.1]),?_,?_,?_⟩
  · rw [← rpow_mul_natCast hx₀.le,← rpow_add hx₀]
    push_cast
    ring_nf
  all_goals
    rw [← rpow_mul_natCast hx₀.le,← rpow_add hx₀,← rpow_add hx₀]
    apply rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith only [hν]
theorem heights (hx : 1 < x) (hν : ν ≤ 1/2) (hR : 0 < R) (hu : 0 < u)
    (hu' : (u:ℝ) ≤ x^(ν-pad)) (hf : f ∈ Mixed.freq (4*x^(ν-7*pad/8)/u)) :
    let H := height (x^(1-ν)) (x^(pad/4)) R u
    H*unit x^12 ≤ R^2 ∧ 4*(f.natAbs:ℝ)*H*R^2 ≤ 16*R^4/unit x^10 := by
  intro H
  have hx₀ := zero_lt_one.trans hx
  have hE : 0 < unit x := by unfold unit; positivity
  obtain ⟨_,_,hp,hz⟩ := powers hx hν
  have hfu := (le_div_iff₀ (by positivity)).mp ((Mixed.mem_freq (by positivity)).mp hf).2
  constructor
  · unfold H height
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ = R^2*(x^(pad/4)*u*unit x^12) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by gcongr) hp) (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  unfold H height
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = 4*R^4*(x^(pad/4)*((f.natAbs:ℝ)*u)*unit x^10) := by ring
    _ ≤ 4*R^4*(x^(pad/4)*(4*x^(ν-7*pad/8))*unit x^10) := by gcongr
    _ = 16*R^4*(x^(pad/4)*x^(ν-7*pad/8)*unit x^10) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {x t ν L R E C M : ℝ}
theorem margin_exp (p : Profile t ν L) (h : Upper t ν) :
    4*L+256*(pad/16) ≤ 1-ν ∧ 11*L+2*ν+512*(pad/16) ≤ 4*(1-ν) := by
  have hi := p.inner
  have hs := h.1
  unfold pad gap slack κ at *
  constructor <;> linarith only [p.lo,hi,hs,p.half]
theorem margin_real (hx : 1 < x) (p : Profile t ν L) (h : Upper t ν)
    (hR : 0 < R) (hu : R ≤ x^L) :
    R^4*unit x^256 ≤ x^(1-ν) ∧
      R^5*sqrt R*x^ν*unit x^256 ≤ (x^(1-ν))^2 := by
  have hx₀ := zero_lt_one.trans hx
  obtain ⟨h₁,h₂⟩ := margin_exp p h
  have he : 0 < unit x := by unfold unit; positivity
  constructor
  · calc
      _ ≤ (x^L)^4*unit x^256 := by gcongr
      _ ≤ _ := by
        rw [unit,← rpow_mul_natCast hx₀.le,← rpow_mul_natCast hx₀.le,← rpow_add hx₀]
        apply rpow_le_rpow_of_exponent_le hx.le
        push_cast
        linarith only [h₁]
  · calc
      _ ≤ (x^L)^5*sqrt (x^L)*x^ν*unit x^256 := by gcongr
      _ ≤ _ := by
        rw [unit,sqrt_eq_rpow,← rpow_mul hx₀.le,← rpow_mul_natCast hx₀.le,
          ← rpow_mul_natCast hx₀.le,← rpow_mul_natCast hx₀.le,← rpow_add hx₀,
          ← rpow_add hx₀,← rpow_add hx₀]
        apply rpow_le_rpow_of_exponent_le hx.le
        push_cast
        linarith only [h₂]
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleSigns -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
private structure Window (E R C D M ε : ℝ) : Prop where
  large : 4096 ≤ E
  base : 1 ≤ R
  room : E^12 ≤ R^2
  outer : 16 ≤ C
  inner : 0 < D
  size : 0 < M
  regular : R^4*E^256 ≤ M
  exceptional : R^5*sqrt R*C*E^256 ≤ M^2
  loss : (R^8)^ε ≤ E
  logs : 1+log (C^2*R^6) ≤ E
private structure Tile (Q : Finset (ℕ × ℕ)) (E R L S : ℝ) : Prop where
  low : R^4 ≤ 16*L
  high : L ≤ R^4
  bottom : R^2 ≤ 4*S
  top : S ≤ R^2
  data : ∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
    ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L)
  first : ∀ q : Q, (q.val.1:ℝ) ≤ R^2
  second : ∀ q : Q, (q.val.2:ℝ) ∈ Set.Icc S (2*S)
  divisors : ∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ E
  count : (Q.card:ℝ) ≤ R^4
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {Q : Finset (ℕ × ℕ)} {E R C D M ε L S α V : ℝ} {A K r s b : ℕ}
private structure Recovery (E R C D : ℝ) (A : ℕ) : Prop where
  width : 1 ≤ D
  translate : 12*C ≤ D*E^8
  power : 18*C^2*R^2 ≤ E^A
private def capped (E : ℝ) (I : ℕ) : Prop :=
  ∀ l ∈ fouvrySmallFactorNonzero I, (l.natAbs.divisors.card:ℝ) ≤ E
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {T : Finset ((ℕ × ℕ) × ℤ)} {I : ℕ} {C D α : ℝ}
private def projection (T : Finset ((ℕ × ℕ) × ℤ)) := T.image Prod.fst
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoublePackets -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {ε : ℝ}
private def price (V W E D M A B : ℝ) := V*(D*M/E^86)*sqrt B + A*(W*D*E)
section
theorem weighted (hInput : TailBalancedFine.Inputs) (hε : 0 < ε) (k : ℕ) :
    ∃ V ≥ 0, ∃ W > (0:ℝ), ∀ {E R C D M L S α : ℝ} {T : Finset ((ℕ × ℕ) × ℤ)},
      Window E R C D M ε → Recovery E R C D k → Tile (projection T) E R L S →
      0 ≤ α → α ≤ 1 → capped E (heightCut E R) →
      (∀ y ∈ T, y.2 ∈ fouvrySmallFactorNonzero (heightCut E R)) →
      ∀ g : ((ℕ × ℕ) × ℤ) → ℂ, ‖∑ y ∈ T, g y*Strip.outer C D α y‖ ≤
        price V W E D M (∑ y ∈ T, ‖g y‖) (∑ y ∈ T, ‖g y‖^2) :=
  by
  obtain ⟨V,hV,W,hW,h⟩ := hInput.estimate ε hε k
  refine ⟨V,hV,W,hW,?_⟩
  intro E R C D M L S a T hw hr ht ha ha' hc hz g
  have hroot : 1 ≤ sqrt R := by simpa only [sqrt_one] using sqrt_le_sqrt hw.base
  have hR : R^5 ≤ R^5 * sqrt R :=
    le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hw.base) _) hroot
  have hC : 0 ≤ C := by linarith only [hw.outer]
  have hE : 0 ≤ E := by linarith only [hw.large]
  have hex : R^5 * C * E^256 ≤ M^2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hC) (pow_nonneg hE _)).trans hw.exceptional
  exact h E R C D M L S a T hw.large hw.base hw.room hw.outer hw.inner hw.size
    hw.regular hex hw.loss hw.logs hr.width hr.translate hr.power
    ht.low ht.high ht.bottom ht.top (fun q =>
      ⟨(ht.data q).1,(ht.data q).2.1,(ht.data q).2.2.1,(ht.data q).2.2.2,
        ht.first q,ht.second q,ht.divisors q⟩) ht.count ha ha' hc hz g
end
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {T : Finset ((ℕ × ℕ) × ℤ)} {R E B : ℝ}
theorem halves (g : ((ℕ × ℕ) × ℤ) → ℂ) (f : ((ℕ × ℕ) × ℤ) → ℝ) {a b c : ℝ}
    (ht : ∀ y ∈ T, f y ∈ Set.Icc a c)
    (h₁ : ∀ U ⊆ T, (∀ y ∈ U, f y ∈ Set.Icc a b) → ‖∑ y ∈ U, g y‖ ≤ B)
    (h₂ : ∀ U ⊆ T, (∀ y ∈ U, f y ∈ Set.Icc b c) → ‖∑ y ∈ U, g y‖ ≤ B) :
    ‖∑ y ∈ T, g y‖ ≤ 2*B := by
  rw [← sum_filter_add_sum_filter_not T (fun y => f y ≤ b),two_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add (h₁ _ (filter_subset _ _) (fun y hy =>
    ⟨(ht y (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩))
    (h₂ _ (filter_subset _ _) (fun y hy =>
      ⟨le_of_not_ge (mem_filter.mp hy).2,(ht y (mem_filter.mp hy).1).2⟩))
private def product (y : ((ℕ × ℕ) × ℤ)) := ((y.1.1*y.1.2:ℕ):ℝ)
private def second (y : ((ℕ × ℕ) × ℤ)) := (y.1.2:ℝ)
theorem eight (hr : 0 ≤ R) (g : ((ℕ × ℕ) × ℤ) → ℂ)
    (hl : ∀ y ∈ T, product y ∈ Set.Icc (R^4/16) (R^4))
    (hs : ∀ y ∈ T, second y ∈ Set.Icc (R^2/4) (R^2))
    (h : ∀ U ⊆ T, ∀ L S : ℝ, R^4 ≤ 16*L → L ≤ R^4 → R^2 ≤ 4*S → S ≤ R^2 →
      (∀ y ∈ U, product y ∈ Set.Icc L (2*L)) →
      (∀ y ∈ U, second y ∈ Set.Icc S (2*S)) → ‖∑ y ∈ U, g y‖ ≤ B) :
    ‖∑ y ∈ T, g y‖ ≤ 8*B := by
  have h4 : 0 ≤ R^4 := by positivity
  have h2 := sq_nonneg R
  have aux (U : Finset ((ℕ × ℕ) × ℤ)) (hu : U ⊆ T) (L : ℝ) (hlo : R^4 ≤ 16*L) (hhi : L ≤ R^4)
      (hp : ∀ y ∈ U, product y ∈ Set.Icc L (2*L)) : ‖∑ y ∈ U, g y‖ ≤ 2*B := by
    apply halves g second (b := R^2/2) (fun y hy => hs y (hu hy))
    · intro Z hz hh
      refine h Z (hz.trans hu) L (R^2/4) hlo hhi (by linarith only) (by linarith only [h2])
        (fun y hy => hp y (hz hy)) ?_
      intro y hy
      exact ⟨(hh y hy).1,by linarith only [(hh y hy).2]⟩
    · intro Z hz hh
      refine h Z (hz.trans hu) L (R^2/2) hlo hhi (by linarith only [h2]) (by linarith only [h2])
        (fun y hy => hp y (hz hy)) ?_
      intro y hy
      exact ⟨(hh y hy).1,by linarith only [(hh y hy).2]⟩
  have mid (U : Finset ((ℕ × ℕ) × ℤ)) (hu : U ⊆ T) (L : ℝ) (hlo : R^4 ≤ 16*L) (hhi : 2*L ≤ R^4)
      (hp : ∀ y ∈ U, product y ∈ Set.Icc L (4*L)) : ‖∑ y ∈ U, g y‖ ≤ 2*(2*B) := by
    apply halves g product (b := 2*L) hp
    · intro Z hz hh
      exact aux Z (hz.trans hu) L hlo (by linarith only [hhi,h4]) hh
    · intro Z hz hh
      refine aux Z (hz.trans hu) (2*L) (by linarith only [hlo,h4]) hhi ?_
      intro y hy
      exact ⟨(hh y hy).1,by linarith only [(hh y hy).2]⟩
  rw [show 8*B = 2*(2*(2*B)) by ring]
  apply halves g product (b := R^4/4) hl
  · intro Z hz hh
    refine mid Z hz (R^4/16) (by linarith only) (by linarith only [h4]) ?_
    intro y hy
    exact ⟨(hh y hy).1,by linarith only [(hh y hy).2]⟩
  · intro Z hz hh
    refine mid Z hz (R^4/4) (by linarith only [h4]) (by linarith only [h4]) ?_
    intro y hy
    exact ⟨(hh y hy).1,by linarith only [(hh y hy).2]⟩
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleNarrow -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two
private def fineLen (x ν : ℝ) := ⌊x^(ν-7*pad/8)⌋₊+1
private def fineCount (x : ℝ) := ⌊2*x^(7*pad/8)⌋₊+1
theorem fine_size {x ν t L : ℝ} (hx : 1 < x) (p : Profile t ν L) :
    0 < fineLen x ν ∧ (fineLen x ν:ℝ) ≤ 2*x^(ν-7*pad/8) ∧
    (fineCount x:ℝ)*x^(ν-7*pad/8) ≤ 3*x^ν := by
  have hx₀ := zero_lt_one.trans hx
  have hu := one_le_rpow hx.le (show 0 ≤ 7*pad/8 by linarith only [pad_range.1])
  have hd : 1 ≤ x^(ν-7*pad/8) := (p.scales hx).1.trans (rpow_le_rpow_of_exponent_le hx.le
    (by linarith only [pad_range.1]))
  have hc : (fineCount x:ℝ) ≤ 3*x^(7*pad/8) := by
    unfold fineCount
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*x^(7*pad/8)),hu]
  refine ⟨Nat.succ_pos _,?_,(mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x^(ν-7*pad/8))).trans_eq ?_⟩
  · unfold fineLen
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ x^(ν-7*pad/8)),hd]
  · rw [mul_assoc,← rpow_add hx₀]
    ring_nf
private def FineCore (η : ℝ) (A : ℕ) : Prop :=
  ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ t ν L : ℝ,
    Profile t ν L → Upper t ν → splitExponent ν < L →
    ∀ (i : ℕ) (B S : Finset ℕ) (v g : ℕ → ℝ),
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    (∀ r ∈ S, aboveSplit x ν r) →
    (∀ r ∈ S, Nat.log 2 r = i) → x^(splitExponent ν) < (S.card:ℝ) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) →
    doubleAxis B S v g (x^(1-ν)) (x^(ν-pad)) (x^(pad/4)) (fineLen x ν) ≤
      K*(x*x^(ν-7*pad/8))/(log x)^A
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
theorem pay_fine {x M N K J P T B : ℝ} (hx : 1 < x) (hK : 0 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hJ : 0 < J) (hB : 0 < B) (he : M*N = x) (a : ℕ)
    (hMN : N ≤ M) (h : (log x)^(2*a+4)*J*P*T^6 ≤ N) :
    12*N*B*log x * ((rate*log x)*(8*B*((10*(rate*log x))^2*
      (2*(4608+K*(M/N))*priceUnit M N P J T)))) ≤
      (sqrt (12*total K)*(x*B)/(log x)^a)^2 := by
  have hr := rate_pos
  have ht := total_pos hK
  have hl := log_pos hx
  have hx₀ := zero_lt_one.trans hx
  rw [div_pow,mul_pow (sqrt _),sq_sqrt (by positivity),le_div_iff₀ (by positivity)]
  calc
    _ = 12*total (K*(M/N))*N^2*M*B^2*((log x)^(2*a+4)*J*P*T^6) := by
      unfold total priceUnit
      rw [pow_add,pow_mul' (log x) 2 a]
      ring
    _ ≤ 12*total (K*(M/N))*N^2*M*B^2*N := by
      have := total_pos (show 0 ≤ K*(M/N) by positivity)
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = 12*1600*rate^3*N^2*M*B^2*(4608*N+K*M) := by unfold total; field_simp
    _ ≤ 12*1600*rate^3*N^2*M*B^2*(4608*M+K*M) := by gcongr
    _ = _ := by rw [← he]; unfold total; ring
theorem saving_fine {x ν : ℝ} (hx : 1 < x) (a : ℕ)
    (h : (log x)^(2*a+4) ≤ x^(pad/8)) :
    (log x)^(2*a+4)*x^(ν-pad/2)*x^(pad/4)*small x^6 ≤ x^ν := by
  have hx₀ := zero_lt_one.trans hx
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (by positivity)) (by positivity)) ?_
  rw [small,← rpow_mul_natCast hx₀.le,← rpow_add hx₀,← rpow_add hx₀,← rpow_add hx₀]
  apply rpow_le_rpow_of_exponent_le hx.le
  push_cast
  exact le_of_eq (by ring)
private def FineTranslated : Prop :=
  ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ t ν L : ℝ, Profile t ν L → Upper t ν →
    ∀ R : ℝ, x^(splitExponent ν) < R → R ≤ x^L →
    ∀ A : Finset (ℕ × ℕ), Box A R →
    ∀ u : ℕ, 0 < u → (u:ℝ) ≤ x^(ν-pad) →
    let M := x^(1-ν)
    let N := x^ν
    let P := x^(pad/4)
    let J := x^(ν-pad/2)
    let T := small x
    ∀ f ∈ Mixed.freq (4*x^(ν-7*pad/8)/u), CrossBound N J A (Mixed.freq (height M P R u)) (-2*f)
      (4*T^2*M/R^2) (K*(M/N)*priceUnit M N P J T*u)
theorem fine_of_translated (hh : FineTranslated) (η : ℝ) (a : ℕ) :
    FineCore η a := by
  obtain ⟨K,hK,h⟩ := hh
  have ht := total_pos hK.le
  refine ⟨sqrt (12*total K),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    Mixed.small_divisors (show 0 < pad/48 by linarith only [pad_range.1]),
    eventually_log_pow_le (2*a+4) (show 0 < pad/8 by linarith only [pad_range.1])]
    with x h hx₄ hlog hτ hpow
  intro t ν L p hp _ i B S v g hB hS _ hi hcard hv hg
  have hx : 1 < x := by linarith only [hx₄]
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hs : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((rpow_pos_of_pos hx₀ _).trans hcard))
  obtain ⟨R,hR,hu,hSR⟩ := Mixed.dyad_range hs
    (fun r hr => ⟨(hS r hr).1,(hS r hr).2.1⟩) hi
  have hlow := hcard.trans_le (card_scale hR.le (fun r hr => ⟨(hSR r hr).1,(hSR r hr).2.1⟩))
  let M := x^(1-ν)
  let N := x^ν
  let Q := x^(ν-pad)
  let P := x^(pad/4)
  let J := x^(ν-pad/2)
  let T := small x
  let Z := x^(ν-7*pad/8)
  let l := fineLen x ν
  have hM : 0 < M := by unfold M; positivity
  have hN : 0 < N := by unfold N; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hP : 0 < P := by unfold P; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hT : 0 < T := by unfold T small; positivity
  obtain ⟨hQ₁,hQN,hNx,hM₁,hLx,he⟩ := p.scales hx
  obtain ⟨hl₀,hlJ,_⟩ := fine_size hx p
  have hQJ : Q ≤ J := rpow_le_rpow_of_exponent_le hx.le (by linarith only [pad_range.1])
  have hQZ : Q ≤ Z := rpow_le_rpow_of_exponent_le hx.le (by linarith only [pad_range.1])
  have hZJ : Z ≤ J := rpow_le_rpow_of_exponent_le hx.le (by linarith only [pad_range.1])
  have hZ : 0 < Z := by unfold Z; positivity
  have hct := trials_card hx hlog hQ (hQN.trans hNx) hl₀ hlJ hQZ hN.le (short_in_span hx₀.le hB)
  obtain ⟨D,hD⟩ := exists_layer hM hP hQ hR
    (fun r hr => ⟨(hSR r hr).1,(hSR r hr).2.1⟩) (fun n hn => (short_size hB n hn).1) v g l
  let A := colored S D
  obtain ⟨ha,hc⟩ := colored_data hR hSR D
  have hsep := colored_separated (fun r hr => (hSR r hr).1) D
  have hbox : Box A R := by
    refine ⟨hsep,hc,?_⟩
    intro b hb
    obtain ⟨hr,hs⟩ := mem_product.mp (colored_subset S D hb)
    exact ⟨hSR _ hr,hSR _ hs⟩
  have hβ : ∀ b ∈ A, |factor g b| ≤ T^2 := by
    refine factor_bound hT.le (fun r hr => ⟨(hSR _ hr).1,hτ _ (hSR _ hr).1 ?_⟩) hg D
    exact ((hSR _ hr).2.1.trans (hu.trans hLx)).trans (le_self_pow₀ hx.le (by decide))
  have hz := trial_data hx p hB hl₀ hlJ hQ
  have hwide (z : (ℕ × ℕ × ℕ)) (hz' : z ∈ trials B Q l) : ranges N J z := by
    obtain ⟨hn,hk,hd⟩ := (hz z hz').2.1
    exact ⟨hn,hk,hd.trans (by gcongr)⟩
  have hr := rate_pos
  have hPU : 0 < priceUnit M N P J T := by unfold priceUnit; positivity
  have hpiece (u : ℕ) (hu₀ : 0 < u) (huq : (u:ℝ) ≤ Q) (f : ℤ) (hf : f ∈ Mixed.freq (4*x^(ν-7*pad/8)/u))
      (I : Finset (ℕ × ℕ × ℕ)) (hi : I ⊆ trials B Q l)
      (hq : ∀ z ∈ I, z.1 ≤ u ∧ (u:ℝ) ≤ 2*(z.1:ℝ)) (hstep : ∀ z ∈ I, step z = f) :
      ∑ z ∈ I, (wave M P R A (factor g) z.1 z.2.1 z.2.2).re^2 ≤
        ((10*(rate*log x))^2*(2*(4608+K*(M/N))*priceUnit M N P J T))*u := by
    have hd := divisor_input hM hP hR (A := A) (fun b hb => ⟨(ha b hb).1,(ha b hb).2.2⟩)
      (height_small hx (by linarith only [hx₄]) p hR hu huq) hτ
    have hfa := h t ν L p hp R hlow hu A hbox u hu₀ huq f hf
    refine piece hx₄ hlog hM₁ hP hR (hQ₁.trans hQN) (short_square hx p.half)
      (hQ₁.trans hQJ) (show 0 ≤ K*(M/N) by positivity) (fun b hb => ⟨(ha b hb).1,(ha b hb).2.1,
        (hbox.2.2 b hb).1.2.1,(hbox.2.2 b hb).2.2.1⟩) hc hsep hβ hu₀
      ((Mixed.mem_freq (by positivity)).mp hf).1 ?_ hstep (fun z h => hwide z (hi h)) hq hd hfa
    intro z hz'
    rw [← hstep z hz']
    exact (hz z (hi hz')).2.2.1
  have hsum := roots hx₄ hlog (hQN.trans hNx) (fun z hz' => (hz z hz').1) hZ
    (fun z hz' => (hz z hz').2.1) (fun z hz' => (hz z hz').2.2.1)
    (fun z hz' => (hz z hz').2.2.2)
    (show 0 ≤ (10*(rate*log x))^2*(2*(4608+K*(M/N))*priceUnit M N P J T) by positivity)
    (fun z => (wave M P R A (factor g) z.1 z.2.1 z.2.2).re^2) hpiece
  refine hD.trans (le_of_sq_le_sq ?_ (by positivity))
  refine (real_square hv M Q P R l A (factor g)).trans ?_
  exact (mul_le_mul hct hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    (pay_fine hx hK.le hM hN hJ hZ he a (rpow_le_rpow_of_exponent_le hx.le (by linarith only [p.half]))
      (saving_fine hx a hpow))
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu
end
end
/- H1DoubleActive -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {R E H : ℝ} {c f : ℤ}
private def axis (R : ℝ) (a : ℕ) := 0 < a ∧ (a:ℝ) ≤ R ∧ R ≤ 2*(a:ℝ)
theorem axis_pair {a b : ℕ} (hr : 0 ≤ R) (ha : axis R a) (hb : axis R b) :
    0 < a*b ∧ ((a*b:ℕ):ℝ) ∈ Set.Icc (R^2/4) (R^2) := by
  refine ⟨Nat.mul_pos ha.1 hb.1,?_⟩
  rw [Nat.cast_mul,sq]
  have hl := mul_le_mul ha.2.2 hb.2.2 hr (by positivity)
  exact ⟨by linarith only [hl],mul_le_mul ha.2.1 hb.2.1 (Nat.cast_nonneg _) hr⟩
theorem volumes (hr : 0 ≤ R) (b : Strip.Box A R) (a : (ℕ × ℕ)) (ha : a ∈ A) :
    0 < vol a ∧ (vol a:ℝ) ∈ Set.Icc (R^2/4) (R^2) :=
  axis_pair hr (b.2.2 a ha).1 (b.2.2 a ha).2
theorem axes (hr : 0 ≤ R) (b : Strip.Box A R) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ A ×ˢ A) :
    (0 < (level p).1 ∧ ((level p).1:ℝ) ∈ Set.Icc (R^2/4) (R^2)) ∧
    (0 < (level p).2 ∧ ((level p).2:ℝ) ∈ Set.Icc (R^2/4) (R^2)) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact ⟨axis_pair hr (b.2.2 _ ha).1 (b.2.2 _ hb).1,axis_pair hr (b.2.2 _ ha).2 (b.2.2 _ hb).2⟩
theorem sizes (hr : 0 ≤ R) (b : Strip.Box A R) (y : ((ℕ × ℕ) × ℤ)) (hy : y ∈ active A F c) :
    product y ∈ Set.Icc (R^4/16) (R^4) ∧
    second y ∈ Set.Icc (R^2/4) (R^2) ∧ (y.1.1:ℝ) ∈ Set.Icc (R^2/4) (R^2) ∧ 0 < y.1.2 := by
  obtain ⟨_,_,p,hp,_,_,he,_⟩ := active_data hy
  obtain ⟨ha,hb⟩ := axes hr b p hp
  unfold product second
  rw [he,Nat.cast_mul]
  refine ⟨⟨?_,?_⟩,hb.2,ha.2,hb.1⟩
  · exact (show R^4/16 = R^2/4*(R^2/4) by ring).trans_le
      (mul_le_mul ha.2.1 hb.2.1 (by positivity) (by positivity))
  · exact (mul_le_mul ha.2.2 hb.2.2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
theorem projection_count (b : Strip.Box A R) {U : Finset ((ℕ × ℕ) × ℤ)} (hu : U ⊆ active A F c) :
    ((projection U).card:ℝ) ≤ R^4 := by
  have h : projection U ⊆ (A ×ˢ A).image level := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨_,_,p,hp,_,_,he,_⟩ := active_data (hu hy)
    exact mem_image.mpr ⟨p,hp,he.symm⟩
  refine (Nat.cast_le.mpr ((card_le_card h).trans card_image_le)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul b.2.1 b.2.1 (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (by ring)
theorem to_tile {L S : ℝ} (hr : 0 < R) (hr' : 4 < R^2) (b : Strip.Box A R)
    (hτ : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ R^4 → (m.divisors.card:ℝ) ≤ E)
    {U : Finset ((ℕ × ℕ) × ℤ)} (hu : U ⊆ active A F c) (hl : R^4 ≤ 16*L) (hl' : L ≤ R^4)
    (hs : R^2 ≤ 4*S) (hs' : S ≤ R^2) (hp : ∀ y ∈ U, product y ∈ Set.Icc L (2*L))
    (hq : ∀ y ∈ U, second y ∈ Set.Icc S (2*S)) : Tile (projection U) E R L S := by
  have hx (q : projection U) : ∃ y ∈ U, y.1 = q.val := mem_image.mp q.property
  have ht (y : ((ℕ × ℕ) × ℤ)) (hy : y ∈ U) : 1 < y.1.1 := by
    have h := (sizes hr.le b y (hu hy)).2.2.1.1
    exact_mod_cast (by linarith only [hr',h] : (1:ℝ) < y.1.1)
  refine ⟨hl,hl',hs,hs',?_,?_,?_,?_,projection_count b hu⟩
  all_goals
    intro q
    obtain ⟨y,hy,he⟩ := hx q
    rw [← he]
    have ha := sizes hr.le b y (hu hy)
  · exact ⟨ht y hy,ha.2.2.2,(active_data (hu hy)).2.1,hp y hy⟩
  · exact ha.2.2.1.2
  · exact hq y hy
  · exact hτ _ (Nat.mul_pos (zero_lt_one.trans (ht y hy)) ha.2.2.2) ha.1.2
theorem det_cut (hr : 0 ≤ R) (b : Strip.Box A R) (hh : 0 ≤ H)
    (hf : 4*(f.natAbs:ℝ)*H*R^2 ≤ 16*R^4/E^10)
    (y : ((ℕ × ℕ) × ℤ)) (hy : y ∈ active A (Mixed.freq H) (-2*f)) :
    y.2 ∈ fouvrySmallFactorNonzero (heightCut E R) := by
  obtain ⟨hn,_,p,hp,v,hv,_,he⟩ := active_data hy
  have hz (a : (ℕ × ℕ)) (ha : a ∈ A) (j : ℤ) (hj : j ∈ Mixed.freq H) :
      ((j*(vol a:ℤ)).natAbs:ℝ) ≤ H*R^2 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
    exact mul_le_mul ((Mixed.mem_freq hh).mp hj).2 (volumes hr b a ha).2.2 (by positivity) hh
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hj,hk⟩ := mem_product.mp hv
  have hd : ((delta p v).natAbs:ℝ) ≤ 2*(H*R^2) := by
    unfold delta
    rw [sub_eq_add_neg]
    refine (Nat.cast_le.mpr (Int.natAbs_add_le _ _)).trans ?_
    rw [Nat.cast_add,Int.natAbs_neg,two_mul]
    exact add_le_add (hz _ hb _ hj) (hz _ ha _ hk)
  have hu : y.2.natAbs ≤ heightCut E R := by
    apply Nat.le_floor
    rw [he,Int.natAbs_mul,Int.natAbs_mul,Nat.cast_mul,Nat.cast_mul]
    rw [show (-2:ℤ).natAbs = 2 by decide,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2*f.natAbs)).trans
      ((show 2*(f.natAbs:ℝ)*(2*(H*R^2)) = 4*(f.natAbs:ℝ)*H*R^2 by ring).trans_le hf)
  exact mem_erase.mpr ⟨hn,mem_Icc.mpr ⟨by omega,by omega⟩⟩
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {R H E W M P u T J N V Z a d : ℝ}
theorem two_moments (he : 1 ≤ E) (hh : 0 ≤ H) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ha' : a ≤ R^2) (hd' : d ≤ 2*H) (hh' : H*E^12 ≤ R^2) (W : ℝ) :
    a^2*d^2*W^2 ≤ 4*R^4*H^2*W^2 ∧
    sqrt (E^2*((W^2)^2*(a^2*d^2+a*d^3*E^2))) ≤ 4*E*W^2*R^2*H := by
  have he' := zero_lt_one.trans_le he
  have h₁ : H*E^2 ≤ R^2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ he (by decide : 2 ≤ 12)) hh).trans hh'
  have h₂ : a^2*d^2 ≤ 4*R^4*H^2 := calc
    _ ≤ (R^2)^2*(2*H)^2 := by gcongr
    _ = _ := by ring
  have h₃ : a*d^3*E^2 ≤ 8*R^4*H^2 := calc
    _ ≤ R^2*(2*H)^3*E^2 := by gcongr
    _ = 8*R^2*H^2*(H*E^2) := by ring
    _ ≤ 8*R^2*H^2*R^2 := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring
  refine ⟨mul_le_mul_of_nonneg_right h₂ (sq_nonneg _), (sqrt_le_left (by positivity)).mpr ?_⟩
  have h₄ : a^2*d^2+a*d^3*E^2 ≤ 16*R^4*H^2 :=
    by linarith only [h₂,h₃,show 0 ≤ R^4*H^2 by positivity]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
    (sq_nonneg _)).trans_eq (by ring)
theorem payment (he : 1 ≤ E) (hr : 0 < R) (hm : 0 < M) (hp : 0 < P) (hu : 0 < u)
    (ht : 1 ≤ T) (hj : 0 < J) (hn : 0 < N) (hv : 0 ≤ V) (hz : 0 ≤ Z)
    (h₁ : R^4*E^256 ≤ M) (h₂ : H*E^12 ≤ R^2) (heq : H = P*u*R^2/M)
    (hw : W = 4*T^2*M/R^2) :
    V*(12*J*M/E^86)*(4*E*W^2*R^2*H) + (4*R^4*H^2*W^2)*(Z*(12*J)*E) ≤
      768*(V+Z)*(M/N)*Strip.priceUnit M N P J T*u := by
  have he' := zero_lt_one.trans_le he
  have ht' := zero_lt_one.trans_le ht
  have hu' : P*u ≤ M := by
    have ha : H ≤ R^2 := (le_mul_of_one_le_right
      (show 0 ≤ H by rw [heq]; positivity) (one_le_pow₀ he (n := 12))).trans h₂
    rw [heq,div_le_iff₀ hm,mul_comm (R^2) M] at ha
    exact le_of_mul_le_mul_right ha (by positivity)
  have hr' : R^4*E ≤ M := (mul_le_mul_of_nonneg_left
    (le_self_pow₀ he (by decide : (256:ℕ) ≠ 0)) (by positivity)).trans h₁
  have ht₄ : T^4 ≤ T^6 := pow_le_pow_right₀ ht (by decide)
  have hE : E/E^86 ≤ 1 := (div_le_one (by positivity)).mpr (le_self_pow₀ he (by decide))
  rw [hw,heq]
  calc
    _ = 768*V*J*M^2*P*u*T^4*(E/E^86)+768*Z*J*P*u*T^4*(P*u)*(R^4*E) := by
      field_simp
      ring
    _ ≤ 768*V*J*M^2*P*u*T^6*1+768*Z*J*P*u*T^6*M*M := by gcongr
    _ = _ := by unfold Strip.priceUnit; field_simp
theorem price_mono {X Y X' Y' D : ℝ} (he : 0 < E) (hd : 0 < D) (hm : 0 < M)
    (hv : 0 ≤ V) (hz : 0 ≤ Z) (h₁ : X ≤ X') (h₂ : sqrt Y ≤ Y') :
    price V Z E D M X Y ≤ V*(D*M/E^86)*Y'+X'*(Z*D*E) :=
  add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) (mul_le_mul_of_nonneg_right h₁
    (by positivity))
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {A : Finset (ℕ × ℕ)} {F : Finset ℤ} {R E H W C D M P N J T V Z ε : ℝ} {c f : ℤ}
    {w : (ℕ × ℕ) → ℤ → ℂ} {u : ℕ}
theorem local_price (b : Strip.Box A R) (hr : 0 < R)
    (he : 1 ≤ E) (hd : 0 < D) (hm : 0 < M) (hv : 0 ≤ V) (hz : 0 ≤ Z)
    (hh : 0 ≤ H) (hh' : H*E^12 ≤ R^2) (hF : (F.card:ℝ) ≤ 2*H) (hc : c ≠ 0)
    (h₁ : DivisorBound A F E) (h₂ : LevelBound A E)
    (hW : 0 ≤ W) (hw : ∀ a ∈ A, ∀ h ∈ F, ‖w a h‖ ≤ W)
    {U : Finset ((ℕ × ℕ) × ℤ)} (hu : U ⊆ active A F c) :
    let g := coeff A F c (paired w)
    price V Z E D M (∑ y ∈ U, ‖g y‖) (∑ y ∈ U, ‖g y‖^2) ≤
      V*(D*M/E^86)*(4*E*W^2*R^2*H)+(4*R^4*H^2*W^2)*(Z*D*E) := by
  intro g
  obtain ⟨hx,hy⟩ := two_moments he hh (Nat.cast_nonneg _) (Nat.cast_nonneg _) b.2.1 hF hh' W
  have ha : ∀ a ∈ A, 0 < vol a := fun a ha => (volumes hr.le b a ha).1
  have hx' := (active_mass hW hw c).trans hx
  have hy' := (sqrt_le_sqrt (active_energy ha h₁ h₂ hc hW hw)).trans hy
  refine price_mono (zero_lt_one.trans_le he) hd hm hv hz ?_ ?_
  · exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)).trans hx'
  · exact (sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hu
      (fun _ _ _ => sq_nonneg _))).trans hy'
theorem level_bound (b : Strip.Box A R) (hr : 1 ≤ R)
    (hτ : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ R^4 → (m.divisors.card:ℝ) ≤ E) :
    LevelBound A E := by
  intro p hp
  obtain ⟨ha,hb⟩ := axes (zero_le_one.trans hr) b p hp
  have hu := pow_le_pow_right₀ hr (by decide : 2 ≤ 4)
  rw [sq]
  have hx := hτ _ ha.1 (ha.2.2.trans hu)
  exact mul_le_mul hx (hτ _ hb.1 (hb.2.2.trans hu)) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hx)
section
theorem cross (hInput : TailBalancedFine.Inputs) (hε : 0 < ε) (k : ℕ) :
    ∃ K > (0:ℝ), ∀ {E R N J M P T : ℝ} {A : Finset (ℕ × ℕ)} {u : ℕ} {f : ℤ},
      Window E R N (12*J) M ε → Recovery E R N (12*J) k → Strip.Box A R →
      0 < P → 1 ≤ T → 0 < u → f ≠ 0 →
      (∀ m : ℕ, 0 < m → (m:ℝ) ≤ R^4 → (m.divisors.card:ℝ) ≤ E) →
      capped E (heightCut E R) →
      let H := height M P R u
      H*E^12 ≤ R^2 → 4*(f.natAbs:ℝ)*H*R^2 ≤ 16*R^4/E^10 →
      DivisorBound A (Mixed.freq H) E →
      (∀ d : ℝ, d = 14 ∨ d = 10 → Strip.slope d J N ∈ Set.Icc (0:ℝ) 1) →
      Strip.CrossBound N J A (Mixed.freq H) (-2*f) (4*T^2*M/R^2)
        (K*(M/N)*Strip.priceUnit M N P J T*u) := by
  obtain ⟨V,hV,Z,hZ,h⟩ := weighted hInput hε k
  refine ⟨8*(768*(V+Z)),by positivity,?_⟩
  intro E R N J M P T A u f win recov b hp ht hu hf hτ hcap H hh hcut hdiv hs w hw d hd
  have he : 1 ≤ E := by linarith only [win.large]
  have hr := zero_lt_one.trans_le win.base
  have hr' : 4 < R^2 := lt_of_lt_of_le (show 4 < E^12 from
    lt_of_lt_of_le (by linarith only [win.large] : 4 < E) (le_self_pow₀ he (by decide))) win.room
  have hn : 0 < N := by linarith only [win.outer]
  have hm := win.size
  have hj : 0 < J := by linarith only [win.inner]
  have hH : 0 ≤ H := by unfold H height; positivity
  have hc : -2*f ≠ 0 := mul_ne_zero (by norm_num) hf
  let F := Mixed.freq H
  let g := coeff A F (-2*f) (paired w)
  let B := 768*(V+Z)*(M/N)*Strip.priceUnit M N P J T*u
  have hB : 8*B = 8*(768*(V+Z))*(M/N)*Strip.priceUnit M N P J T*u := by unfold B; ring
  rw [← hB]
  refine eight hr.le (fun y => g y*Strip.outer N (12*J) (Strip.slope d J N) y)
    (fun y hy => (sizes hr.le b y hy).1) (fun y hy => (sizes hr.le b y hy).2.1) ?_
  intro U hU L S hl hl' hb hb' hprod hsecond
  have ht' := to_tile hr hr' b hτ hU hl hl' hb hb' hprod hsecond
  refine (h win recov ht' (hs d hd).1 (hs d hd).2 hcap
    (fun y hy => det_cut hr.le b hH hcut y (hU hy)) g).trans ?_
  refine (local_price b hr he win.inner hm hV hZ.le hH hh (Mixed.freq_card hH) hc hdiv
    (level_bound b win.base hτ) (by positivity) hw hU).trans ?_
  exact payment he hr hm hp (Nat.cast_pos.mpr hu) ht hj hn hV hZ.le win.regular hh rfl rfl
end
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1OrdinaryDone -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {x t ν L R E J N M P : ℝ} {A : Finset (ℕ × ℕ)} {k u : ℕ} {f : ℤ}
private def lossExp := pad/128
theorem loss_pos : 0 < lossExp := by unfold lossExp; linarith only [pad_range.1]
theorem order_exists : ∃ k : ℕ, 5 ≤ pad/16*(k:ℝ) := by
  have hp : 0 < pad/16 := by linarith only [pad_range.1]
  obtain ⟨k,hk⟩ := exists_nat_gt (5/(pad/16))
  exact ⟨k,by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hk |>.le⟩
section
theorem eventual_units (hInput : TailBalancedFine.Inputs) :
    ∀ᶠ x : ℝ in atTop, 18 ≤ x ∧ 4096 ≤ unit x ∧ 1+log (x^8) ≤ unit x ∧
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^2 → (m.divisors.card:ℝ) ≤ unit x :=
  by
    have hExp : pad/16=(1:ℝ)/32000000000 := by norm_num [pad,gap,slack,κ]
    simpa only [unit,hExp] using hInput.large
end
theorem large_scales (hx : 1 < x) (p : Profile t ν L) (he : 4096 ≤ unit x) :
    1 ≤ x^(ν-pad/2) ∧ 16 ≤ x^ν ∧ 1 ≤ Strip.small x ∧
    (∀ d : ℝ, d = 14 ∨ d = 10 → Strip.slope d (x^(ν-pad/2)) (x^ν) ∈ Set.Icc (0:ℝ) 1) := by
  have hx₀ := zero_lt_one.trans hx
  have he' : 1 ≤ unit x := by linarith only [he]
  have hj := (p.scales hx).1.trans (rpow_le_rpow_of_exponent_le hx.le
    (show ν-pad ≤ ν-pad/2 by linarith only [pad_range.1]))
  have hjn := (powers hx p.half).2.1
  have hu : 16 ≤ unit x^8 := le_trans (by linarith only [he] : 16 ≤ unit x)
    (le_self_pow₀ he' (by decide))
  have hn : 16 ≤ x^ν := hu.trans ((le_mul_of_one_le_left (by positivity) hj).trans_eq hjn)
  refine ⟨hj,hn,one_le_rpow hx.le (by linarith only [pad_range.1] : 0 ≤ pad/48),?_⟩
  intro d hd
  have hd' : 0 ≤ d ∧ d ≤ 16 := by rcases hd with rfl|rfl <;> norm_num
  unfold Strip.slope
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by
    rw [mul_comm d]
    exact (mul_le_mul_of_nonneg_left (hd'.2.trans hu) (by positivity)).trans_eq hjn)),
    sub_le_self _ (div_nonneg (mul_nonneg hd'.1 (by positivity)) (by positivity))⟩
theorem lower_available {H : ℝ} (hh : H*E^12 ≤ R^2) (hn : (Mixed.freq H).Nonempty)
    (hh₀ : 0 ≤ H) : E^12 ≤ R^2 := by
  obtain ⟨l,hl⟩ := hn
  obtain ⟨hne,hu⟩ := (Mixed.mem_freq hh₀).mp hl
  have hl' : 1 ≤ (l.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hne
  exact (le_mul_of_one_le_left (by positivity) (hl'.trans hu)).trans hh
theorem calcs (hx : 18 ≤ x) (hk : 5 ≤ pad/16*(k:ℝ)) (hr : 1 ≤ R) (hr' : R ≤ x)
    (hn : 16 ≤ N) (hn' : N ≤ x) (hj : 1 ≤ J) (he : J*unit x^8 = N)
    (hl : 1+log (x^8) ≤ unit x) :
    (R^8)^lossExp ≤ unit x ∧ 1+log (N^2*R^6) ≤ unit x ∧
    Recovery (unit x) R N (12*J) k := by
  have hx' : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx'
  have hn₀ : 0 < N := by linarith only [hn]
  have hr₀ := zero_lt_one.trans_le hr
  refine ⟨?_,?_,by linarith only [hj],?_,?_⟩
  · calc
      _ ≤ (x^8)^lossExp := rpow_le_rpow (by positivity) (by gcongr) loss_pos.le
      _ = _ := by rw [← rpow_natCast_mul hx₀.le,unit,lossExp]; push_cast; ring_nf
  · refine le_trans (add_le_add le_rfl (log_le_log (by positivity : 0 < N^2*R^6) ?_)) hl
    exact (show N^2*R^6 ≤ x^2*x^6 by gcongr).trans_eq (by ring)
  · rw [mul_assoc,he]
  · calc
      _ ≤ x*x^2*x^2 := by gcongr
      _ = x^(5:ℝ) := by norm_num; ring
      _ ≤ _ := by
        rw [unit,← rpow_mul_natCast hx₀.le]
        exact rpow_le_rpow_of_exponent_le hx'.le hk
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {x ν t L R E : ℝ} {A : Finset (ℕ × ℕ)}
theorem cap_divisors (he : 4096 ≤ E) (hr : R^4 ≤ x^2)
    (hτ : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^2 → (m.divisors.card:ℝ) ≤ E) :
    capped E (heightCut E R) := by
  have he' : 1 ≤ E := by linarith only [he]
  have hu : (heightCut E R:ℝ) ≤ R^4 := by
    refine (Nat.floor_le (by positivity : 0 ≤ 16*R^4/E^10)).trans ?_
    rw [div_le_iff₀ (by positivity),mul_comm (R^4)]
    exact mul_le_mul_of_nonneg_right ((show 16 ≤ E by linarith only [he]).trans
      (le_self_pow₀ he' (by decide))) (by positivity)
  intro l hl
  obtain ⟨hne,hb⟩ := mem_erase.mp hl
  obtain ⟨ha,hb⟩ := mem_Icc.mp hb
  have hl' : l.natAbs ≤ heightCut E R := by omega
  exact hτ _ (Int.natAbs_pos.mpr hne) ((Nat.cast_le.mpr hl').trans (hu.trans hr))
theorem empty_cross (A : Finset (ℕ × ℕ)) (N J W : ℝ) (c : ℤ) {K : ℝ} (hk : 0 ≤ K) :
    Strip.CrossBound N J A ∅ c W K := by
  intro w hw b hb
  have hh : active A ∅ c = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨_,_,_,_,v,hv,_⟩ := active_data hy
    exact notMem_empty _ (mem_product.mp hv).1
  rw [Strip.cross,hh,sum_empty,norm_zero]
  exact hk
theorem enough (hx : 1 < x) (p : Profile t ν L) (hu : Upper t ν)
    (hr : 1 ≤ R) (hr' : R ≤ x^L) :
    R^4 ≤ x^2 := by
  have hx₀ := zero_lt_one.trans hx
  have he := (powers hx p.half).1
  have hn : 0 ≤ ν := by linarith only [p.short,p.lo,κ_pos]
  have hm := (margin_real hx p hu (zero_lt_one.trans_le hr) hr').1
  have h : R^4 ≤ x^(1-ν) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he (n := 256))).trans hm
  exact h.trans ((rpow_le_rpow_of_exponent_le hx.le (show 1-ν ≤ 2 by linarith only [hn])).trans_eq
    (by norm_num))
section
theorem fine (hInput : TailBalancedFine.Inputs) : Strip.FineTranslated := by
  obtain ⟨k,hk⟩ := order_exists
  obtain ⟨K,hK,h⟩ := cross hInput loss_pos k
  refine ⟨K,hK,?_⟩
  filter_upwards [eventual_units hInput] with x hx'
  obtain ⟨hx₁,he,hl,hτ⟩ := hx'
  intro t ν L p hu R hR hR' A b u hu₀ hu' M N P J T f hf
  have hx : 1 < x := by linarith only [hx₁]
  have hx₀ := zero_lt_one.trans hx
  have hr := (one_le_rpow hx.le (split_pos p).le).trans hR.le
  have hr₀ := zero_lt_one.trans_le hr
  have hm : 0 < M := by unfold M; positivity
  have hn : 0 < N := by unfold N; positivity
  have hp : 0 < P := by unfold P; positivity
  have hj : 0 < J := by unfold J; positivity
  let H := height M P R u
  have hH : 0 ≤ H := by unfold H height; positivity
  rcases (Mixed.freq H).eq_empty_or_nonempty with hh|hh
  · rw [show Mixed.freq (height M P R u) = ∅ from hh]
    exact empty_cross _ _ _ _ _ (by unfold Strip.priceUnit; positivity)
  obtain ⟨hJ,hN,hT,hs⟩ := large_scales hx p he
  obtain ⟨_,_,hNx,_,hLx,_⟩ := p.scales hx
  obtain ⟨h₂,h₃⟩ := heights hx p.half hr₀ hu₀ hu' hf
  obtain ⟨hrg,hex⟩ := margin_real hx p hu hr₀ hR'
  obtain ⟨hloss,hlog,recov⟩ := calcs hx₁ hk hr (hR'.trans hLx) hN hNx hJ
    (powers hx p.half).2.1 hl
  have win : Window (unit x) R N (12*J) M lossExp :=
    ⟨he,hr,lower_available h₂ hh hH,hN,by positivity,hm,hrg,hex,hloss,hlog⟩
  have hR₂ := enough hx p hu hr hR'
  have hdiv := divisor_input hm hp hr₀ (A := A) (fun a ha =>
    ⟨(volumes hr₀.le b a ha).1,(volumes hr₀.le b a ha).2.2⟩)
    (height_small hx (by linarith only [hx₁]) p hr₀ hR' hu') hτ
  exact h win recov b hp hT hu₀ ((Mixed.mem_freq (by positivity)).mp hf).1
    (fun m h₁ h₂ => hτ m h₁ (h₂.trans hR₂)) (cap_divisors he hR₂ hτ) h₂ h₃ hdiv hs
end
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
open Filter Finset Real H1Tail H1Tail.TypeIII H1LowTail H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform
open H1Tail.Flow.PrimeBox.Two.Double H1Tail.Flow.PrimeBox.Two.Double.Strip
namespace TailBalancedFine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem printed_prime_product (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  refine prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter]
  tauto

private theorem copied_product (x : ℝ) :
    roughSiftingPrimeProduct (roughSiftingThreshold x) = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  P := by
  rw [printed_prime_product]
  rfl

private theorem printed_short (x v : ℝ) : fullLevelShortSupport x v = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  J := by
  ext n
  simp only [fullLevelShortSupport,copied_product,mem_filter]


private theorem explicit_window (M Z : ℝ) (c : ℕ→ℕ→ℕ→ℕ→ℤ)
    (hc : ∀ d e n k : ℕ, WCompatible d e n k →
      Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))
    (d e n k : ℕ) (hd : 0<d) (he : 0<e) :
    chenShiftWindow M Z (-2) d e n k =
      let b : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
      let R (d e n k:ℕ) : Prop := n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
      if R d e n k then
   let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
   (∑ a∈Icc (-H) H,if a=0 then 0 else
     (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
       fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
   else 0 := by
  have hb : (⇑dyadicCutoffSchwartz : ℝ→ℂ) =
      fun y => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) y : ℂ) := by
    funext y
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  dsimp only
  by_cases h : WCompatible d e n k
  · have hPhase := wPhase_circle_eq_of_modEq (Nat.lcm_pos hd he)
      (((productCRTResidue_spec (-2) h).2.2 _).mp (hc d e n k h))
    have hPrint : n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k := h
    simp only [chenShiftWindow,chenCut,wPoissonFrequency,if_pos h,if_pos hPrint,
      dyadicCutoffPoissonRemainder,SchwartzMap.fourier_coe,hb,hPhase]
  · have hPrint : ¬(n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k) := h
    simp only [chenShiftWindow,if_neg h,if_neg hPrint]
private theorem printed_dense_support (x v : ℝ) : (fullLevelShortSupport x v).filter Squarefree =
      (let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  J) := by
  ext n
  simp only [printed_short,mem_filter,and_assoc]



theorem checked (hInput : Inputs) :
  ∀ η>(0:ℝ),∀ A:ℕ,∃ K>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ),∀ i:ℕ,
  (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,|g r|≤1)→(∀ r∈U,∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→
  (∀ r∈U,r.Coprime 2)→
  (∀ r∈U,Nat.log 2 r=i)→x^e<(U.card:ℝ)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-1/2000000000);let Z:=x^(1/8000000000:ℝ);
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→
  Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let F(d e n k:ℕ):ℝ:=if R d e n k then
  let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
  (∑ a∈Icc (-H) H,if a=0 then 0 else
  (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
  fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
  else 0;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  let l:=⌊x^(v-7/16000000000)⌋₊+1;
  (∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),∑ n∈B,∑ r∈U,∑ k∈B,∑ s∈U,
  if n/l=k/l∧n.Coprime k∧r.Coprime s∧n.Coprime r∧k.Coprime s then
  (q:ℝ)*(h n*h k)*(g r*g s)*F (q*r) (q*s) n k else 0)≤K*x*x^(v-7/16000000000)/(log x)^A := by
  intro η hη A
  obtain ⟨K,hK,h⟩ := fine_of_translated (Translate.fine hInput) η A
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x h hx
  dsimp only
  intro t v L ht ht' htv hL hLex hv hLow hWidth U g i hU hg hRough hLarge hOdd hi hCard c hc B hBwt hB hh
  have hGap : gap = (1:ℝ)/2000000/500 := by norm_num [gap,slack,κ]
  have hPad : pad = (1:ℝ)/2000000000 := by norm_num [pad,gap,slack,κ]
  have hCut : pad/4 = (1:ℝ)/8000000000 := by rw [hPad]; ring
  have hFine : 7*pad/8 = (7:ℝ)/16000000000 := by rw [hPad]; ring
  have hProfile : Profile t v L := ⟨ht,ht',htv,hv,hL,by simpa only [hGap,κ] using hLex⟩
  have hUp : Upper t v := ⟨hLow,by simpa only [width,hGap] using hWidth⟩
  have hU' (r : ℕ) (hr : r∈U) :
      0<r ∧ (r:ℝ)≤x^L ∧ (2:ℕ).Coprime r ∧ ∀ p∈r.primeFactors,x^η≤(p:ℝ) :=
    ⟨(hU r hr).1,(hU r hr).2,Nat.coprime_comm.mp (hOdd r hr),hRough r hr⟩
  have hSupport : B⊆(fullLevelShortSupport x v).filter Squarefree := by
    simpa only [TailBalancedFine.printed_dense_support] using hB
  have hAbove (r : ℕ) (hr : r∈U) : aboveSplit x v r := by
    simpa only [aboveSplit,splitExponent,hCut] using hLarge r hr
  have hCard' : x^(splitExponent v)<(U.card:ℝ) := by
    simpa only [splitExponent,hCut] using hCard
  have hLt : splitExponent v<L := (rpow_lt_rpow_left_iff hx).mp
    (hCard'.trans_le (card_scale (by positivity) hU))
  have hEstimate := h t v L hProfile hUp hLt i B U hBwt g hSupport hU' hAbove hi hCard' hh hg
  let M := x^(1-v)
  let Q := x^(v-1/2000000000)
  let Z := x^(1/8000000000:ℝ)
  let b : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let R (d e n k : ℕ) : Prop := n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
  let F (d e n k : ℕ) : ℝ := if R d e n k then
   let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
   (∑ a∈Icc (-H) H,if a=0 then 0 else
     (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
       fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
   else 0
  let l : ℕ := ⌊x^(v-7/16000000000)⌋₊+1
  have hLength : fineLen x v = l := by
    simp only [fineLen,hFine,l]
  have hOuterScale : x^(v-pad) = Q := by
    simp only [hPad,Q]
  have hFrequencyScale : x^(pad/4) = Z := by
    simp only [hCut,Z]
  change (∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),∑ n∈B,∑ r∈U,∑ k∈B,∑ s∈U,
   if n/l=k/l∧n.Coprime k∧r.Coprime s∧n.Coprime r∧k.Coprime s then
     (q:ℝ)*(hBwt n*hBwt k)*(g r*g s)*F (q*r) (q*s) n k else 0)≤_
  have hOuter : chenOuter Q = (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => q.Coprime 2) := by
    unfold chenOuter
    exact filter_congr fun q _ => Nat.coprime_comm
  have he : chenFreeSum B U hBwt g Q l (fun q r s n k =>
      chenShiftWindow M Z (-2) (q*r) (q*s) n k) = (∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),∑ n∈B,∑ r∈U,∑ k∈B,∑ s∈U,
   if n/l=k/l∧n.Coprime k∧r.Coprime s∧n.Coprime r∧k.Coprime s then
     (q:ℝ)*(hBwt n*hBwt k)*(g r*g s)*F (q*r) (q*s) n k else 0) := by
    rw [chenFreeSum,hOuter]
    refine sum_congr rfl fun q hq => sum_congr rfl fun n _ => sum_congr rfl fun r hr =>
      sum_congr rfl fun k _ => sum_congr rfl fun s hs => ?_
    have hq₀ := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hW := explicit_window M Z c hc (q*r) (q*s) n k
      (Nat.mul_pos hq₀ (hU r hr).1) (Nat.mul_pos hq₀ (hU s hs).1)
    simp only [chenFreeGate,hW,F,b,R]
  rw [← he]
  simpa only [doubleAxis,hOuterScale,hFrequencyScale,hLength,hFine,M,mul_assoc]
    using hEstimate

end TailBalancedFine

end TailBalancedFineLibrary
end

/-! The double and mixed Fourier sums on fine blocks. -/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
private def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
private def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
private def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
private def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
theorem scaledDyadicCutoffSchwartz_apply
    (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
/-- A telescoping majorant that remains bounded when the mesh tends to zero. -/
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring

theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)

theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)

theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)

/-- The decay majorant with the main (zero-frequency) term removed. -/
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2

/-- Both halves of the nonzero integer lattice have mass at most one. -/
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
private def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) :
    m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
private def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
private def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo_balancedDense {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem product_congruences_compatible {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a m : ℤ} (ha : Int.gcd a q = 1)
    (h₁ : Int.ModEq q (m * n₁) a) (h₂ : Int.ModEq r (m * n₂) a) :
    Nat.ModEq (q.gcd r) n₁ n₂ := by
  have hdq : (q.gcd r : ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q r
  have hdr : (q.gcd r : ℤ) ∣ r := by exact_mod_cast Nat.gcd_dvd_right q r
  have hag : Int.gcd a (q.gcd r) = 1 :=
    Nat.dvd_one.mp (ha ▸ Int.gcd_dvd_gcd_of_dvd_right a hdq)
  have hcross : Int.ModEq (q.gcd r) (a * n₁) (a * n₂) := by
    have hleft := (h₂.of_dvd hdr).mul_right (n₁ : ℤ)
    have hright := (h₁.of_dvd hdq).mul_right (n₂ : ℤ)
    exact hleft.symm.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hright)
  have hgpos : (0 : ℤ) < q.gcd r := by
    exact_mod_cast Nat.gcd_pos_of_pos_left r hq
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.gcd_comm (q.gcd r : ℤ) a, hag, Nat.cast_one, Int.ediv_one]
    using hcross.cancel_left_div_gcd hgpos
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
private def productProgressionWeight (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ)
    (q r n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ S, if Int.ModEq q ((m : ℤ) * n₁) a ∧
    Int.ModEq r ((m : ℤ) * n₂) a then w m else 0
private def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
private def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
theorem productProgressionWeight_eq_crt_progression
    (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ =
      ∑ m ∈ S, if Int.ModEq (q.lcm r) (m : ℤ) (productCRTResidue q r n₁ n₂ a)
        then w m else 0 := by
  unfold productProgressionWeight
  simp_rw [(productCRTResidue_spec a hc).2.2]
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
private def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h
theorem productProgressionWeight_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ =
      (M / (q.lcm r)) * dyadicCutoffMass +
        (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re := by
  rw [productProgressionWeight_eq_crt_progression _ _ a hc]
  exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicPoissonTail (t x : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h
theorem dyadicPoissonTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * (H : ℝ) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * (H : ℝ)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, if_neg hh, dyadicCutoffPoissonRemainder,
        if_neg hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
theorem dyadicPoissonRemainder_eq_truncation {t : ℝ} (ht : 0 < t)
    (x : ℝ) (H : ℕ) :
    (∑' h : ℤ, dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, dyadicCutoffPoissonRemainder t x h) +
        ∑' h : ℤ, dyadicPoissonTail t x H h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    if h ∈ Finset.Icc (-(H : ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h : ℤ) : h ∈ Finset.Icc (-(H : ℤ)) H ↔ h.natAbs ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg : Summable g := summable_of_ne_finset_zero
    (s := Finset.Icc (-(H : ℤ)) H) (fun h hh ↦ by simp only [g, if_neg hh])
  obtain ⟨C, _, htail⟩ := dyadicPoissonTail_uniform 0
  have hr := (htail t ht x H).1.of_norm
  have he : dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h := by
    funext h
    by_cases hh : h.natAbs ≤ H <;> simp [g, hmem, dyadicPoissonTail, hh]
  calc
    _ = ∑' h : ℤ, (g h + dyadicPoissonTail t x H h) := congrArg tsum he
    _ = (∑' h : ℤ, g h) + ∑' h : ℤ, dyadicPoissonTail t x H h := hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) H)
        (fun h hh ↦ by simp only [g, if_neg hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g, if_pos hh]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m
theorem wPhaseInverse_spec {n m : ℕ} (h : n.Coprime m) :
    Int.ModEq m ((n : ℤ) * wPhaseInverse n m) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith
theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H2CommonGcdWeight -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
private def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
theorem sum_one_div_multiples_eq (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := by
  rw [← sum_filter]
  symm
  rw [commonHarmonic, sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter, mem_Icc]
    have hk' := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter, mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
end TwinH2.Linnik
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
theorem roughSiftingPrimeProduct_primeFactors_balancedDense (z : ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z) := by
  exact Nat.primeFactors_prod fun p hp => (mem_primesUpTo_balancedDense.mp (mem_filter.mp hp).1).1
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughWeights -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem roughSiftingThreshold_le_prime_of_coprime_balancedDense {z : ℝ} {n p : ℕ}
    (hn : n.Coprime (roughSiftingPrimeProduct z)) (hp : p.Prime) (hd : p ∣ n) :
    z ≤ (p : ℝ) := by
  by_contra! h
  have hmem : p ∈ (roughSiftingPrimeProduct z).primeFactors := by
    rw [roughSiftingPrimeProduct_primeFactors_balancedDense]
    exact mem_filter.mpr
      ⟨AnalyticNumberTheory.Mertens.mem_primesUpTo_balancedDense.mpr ⟨hp, Nat.le_floor h.le⟩, h⟩
  have hg := Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hmem)
  rw [show n.gcd (roughSiftingPrimeProduct z) = 1 from hn] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)
private theorem roughWeight_prod_cast_rpow (P : Finset ℕ) (f : ℕ → ℕ) (a : ℝ) :
    (∏ p ∈ P, ((f p : ℕ) : ℝ)^a) = ((∏ p ∈ P, f p : ℕ) : ℝ)^a := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem roughOrdered_divisors_le_log_sq_balancedDense {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    {n : ℕ} (hn : n ≠ 0) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : ∀ p ∈ n.primeFactors, roughSiftingThreshold x ≤ (p : ℝ)) :
    (n.divisors.card : ℝ) ≤ (Real.log x)^2 := by
  let a := Real.log (Real.log x) / Real.log x
  have hx₀ : 0 < x := by linarith
  have hlog₀ : 0 < Real.log x := zero_lt_one.trans hlog
  have hll₀ : 0 < Real.log (Real.log x) := Real.log_pos hlog
  have ha : 0 ≤ a := div_nonneg hll₀.le hlog₀.le
  have hz : (roughSiftingThreshold x)^a = Real.exp 1 := by
    rw [roughSiftingThreshold, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx₀ _),
      Real.log_rpow hx₀]
    congr 1
    dsimp only [a]
    field_simp
  have hxpow : x^a = Real.log x := by
    have heq : Real.log x * a = Real.log (Real.log x) := by
      dsimp only [a]
      field_simp
    rw [Real.rpow_def_of_pos hx₀, heq, Real.exp_log hlog₀]
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℕ) : ℝ)+1 ≤ ((p^n.factorization p : ℕ) : ℝ)^a := by
    have hp₂ : (2 : ℝ) ≤ (p : ℝ)^a := calc
      _ ≤ Real.exp 1 := by simpa only [add_comm, one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
      _ ≤ _ := hz ▸ Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) (hrough p hp) ha
    let m := n.factorization p
    change (m : ℝ)+1 ≤ ((p^m : ℕ) : ℝ)^a
    have htwo (k : ℕ) : (k : ℝ)+1 ≤ (2 : ℝ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (2 : ℝ)^m := htwo m
      _ ≤ ((p : ℝ)^a)^m := pow_le_pow_left₀ (by norm_num) hp₂ m
      _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm a, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ∏ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ)+1) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ) : ℝ)^a :=
      prod_le_prod (fun _ _ => by positivity) hlocal
    _ = (n : ℝ)^a := by rw [roughWeight_prod_cast_rpow, hprod]
    _ ≤ (x*x)^a :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (hnx.trans (mul_le_mul_of_nonneg_right hx hx₀.le)) ha
    _ = _ := by rw [Real.mul_rpow hx₀.le hx₀.le, hxpow, pow_two]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughCutoff -/
section
noncomputable section
open Filter
open scoped Topology
namespace H1Tail.TypeIII
theorem eventually_roughOrdered_integerCutoff (B : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      let z := ⌈roughSiftingThreshold x⌉₊-1
      1 ≤ z ∧ (Real.log x)^B ≤ (z : ℝ) ∧
      (∀ N : ℝ, 1 ≤ N → N ≤ x → 2*Real.exp (Real.sqrt (Real.log N)) ≤ (z : ℝ)) ∧
      ∀ p : ℕ, z < p ↔ roughSiftingThreshold x ≤ (p : ℝ) := by
  have hlarge : Tendsto (fun x : ℝ => (Real.log x)^(1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ),
    hlarge.eventually_ge_atTop (4*((B : ℝ)+4))] with x hx hL hu
  let L := Real.log x
  let u := L^(1/4 : ℝ)
  let Z := roughSiftingThreshold x
  let z := ⌈Z⌉₊-1
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by positivity
  have hu₀ : 0 < u := by dsimp only [u]; positivity
  have hBu : 4*(B : ℝ)+16 ≤ u := by linarith only [hu]
  have hu₁ : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hlogL : Real.log L ≤ 4*u := by
    have h := Real.log_le_sub_one_of_pos hu₀
    dsimp only [u] at h
    rw [Real.log_rpow hL₀] at h
    linarith
  have hu₂ : u^2 = Real.sqrt L := by
    dsimp only [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hu₄ : u^4 = L := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hlogZ : Real.log Z = L/Real.log L := by
    dsimp only [Z, roughSiftingThreshold, L]
    rw [Real.log_rpow hx₀]
    ring
  have hroot : 2*u^2 ≤ Real.log Z := by
    rw [hlogZ, le_div_iff₀ (Real.log_pos hL), ← hu₄]
    calc
      _ ≤ 2*u^2*(4*u) := mul_le_mul_of_nonneg_left hlogL (by positivity)
      _ = u^3*8 := by ring
      _ ≤ u^3*u := by
        refine mul_le_mul_of_nonneg_left (show 8 ≤ u by linarith [Nat.cast_nonneg (α := ℝ) B])
          (by positivity)
      _ = _ := by ring
  have hBlog : (B : ℝ)*Real.log L ≤ u^2 := calc
    _ ≤ (B : ℝ)*(4*u) := mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg _)
    _ = (4*(B : ℝ))*u := by ring
    _ ≤ u*u := mul_le_mul_of_nonneg_right (by linarith only [hBu]) hu₀.le
    _ = _ := by ring
  have h4 : Real.log 4 ≤ u^2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    have hu₄' : 4 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) B]
    nlinarith only [h,hu₄',mul_nonneg hu₀.le (sub_nonneg.mpr hu₁)]
  have hZ₀ : 0 < Z := Real.rpow_pos_of_pos hx₀ _
  have hlogCut : 2*L^B ≤ Z := by
    apply (Real.log_le_log_iff (by positivity) hZ₀).mp
    rw [Real.log_mul (by norm_num) (pow_pos hL₀ _).ne',Real.log_pow]
    have h2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ 4 by norm_num)
    linarith only [hroot,hBlog,h4,h2]
  have hZ2 : 2 ≤ Z := by nlinarith only [hlogCut,one_le_pow₀ hL.le (n := B)]
  have hceil : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil _
  have hceil₁ : 1 ≤ ⌈Z⌉₊ := by
    exact_mod_cast (show (1 : ℝ) ≤ (⌈Z⌉₊ : ℝ) by linarith)
  have hz : Z/2 ≤ (z : ℝ) := by
    dsimp only [z]
    rw [Nat.cast_sub hceil₁, Nat.cast_one]
    linarith
  refine ⟨?_,by linarith only [hlogCut,hz],?_,?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ (z : ℝ) by linarith)
  · intro N hN hNx
    have hNs : Real.sqrt (Real.log N) ≤ u^2 := by
      rw [hu₂]
      exact Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hNx)
    have hExp : 4*Real.exp (Real.sqrt (Real.log N)) ≤ Z := by
      apply (Real.log_le_log_iff (by positivity) hZ₀).mp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      linarith only [hroot,hNs,h4]
    linarith only [hExp,hz]
  · intro p
    change ⌈Z⌉₊-1 < p ↔ Z ≤ (p : ℝ)
    rw [← Nat.ceil_le]
    omega
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
private def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
end H1LowTail
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuEdgeBV -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Tail.Uniform
private def edge : ℝ := 2/5-1/100000000
end H1Tail.Uniform
end
end
/- H1WuTwoProfile -/
section
noncomputable section
open Filter Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def slack : ℝ := κ/10
private def gap : ℝ := 2*(slack/100)
private def width (t v : ℝ) : Prop := v ≤ 1-(2-t)/3-gap
private structure Profile (t v L : ℝ) : Prop where
  lo : 1/3 ≤ t
  hi : t ≤ Uniform.edge
  short : t+19*κ/1000 ≤ v
  half : v ≤ 1/2
  pos : 0 ≤ L
  inner : L ≤ (2-t)/3-κ-v+gap
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchPoisson -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
private def chenRest (M : ℝ) (D b : ℕ) : ℝ :=
  (∑' h : ℤ, dyadicCutoffPoissonRemainder (M/D) ((b:ℝ)/D) h).re
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCutoff -/
section
noncomputable section
open Finset Real Filter BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail
private def chenCut (M P : ℝ) (D : ℕ) : ℕ := ⌊P*(D:ℝ)/M⌋₊
private def chenFiniteRest (M P : ℝ) (D b : ℕ) : ℝ :=
  let H := chenCut M P D
  (∑ h ∈ Icc (-(H:ℤ)) H, dyadicCutoffPoissonRemainder (M/D) ((b:ℝ)/D) h).re
theorem chenCut_omitted {M P : ℝ} (hM : 0 < M) (hP : 0 < P) {D : ℕ} (hD : 0 < D)
    {h : ℤ} (hh : ¬ h.natAbs ≤ chenCut M P D) : P < |M/(D:ℝ)*(h:ℝ)| := by
  have hD' := Nat.cast_pos (α := ℝ) |>.mpr hD
  have h₁ := (Nat.floor_lt (by positivity : 0 ≤ P*(D:ℝ)/M)).mp (lt_of_not_ge hh)
  have hnat : (h.natAbs:ℝ) = |(h:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [hnat] at h₁
  rw [abs_mul,abs_of_pos (div_pos hM hD'),div_mul_eq_mul_div]
  exact (lt_div_iff₀ hD').mpr (by rw [mul_comm M]; exact (div_lt_iff₀ hM).mp h₁)
theorem chenFiniteRest_error (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {M P : ℝ}, 0 < M → 0 < P → ∀ {D : ℕ}, 0 < D → ∀ b : ℕ,
      |chenRest M D b-chenFiniteRest M P D b| ≤ C/P^k := by
  obtain ⟨C,hC,hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C,by positivity,?_⟩
  intro M P hM hP D hD b
  let t := M/(D:ℝ)
  let z := (b:ℝ)/D
  let H := chenCut M P D
  have ht : 0 < t := div_pos hM (Nat.cast_pos.mpr hD)
  have hpt (h : ℤ) : ‖dyadicPoissonTail t z H h‖ ≤ (C/P^k)*poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail,if_pos hh,norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    have hne : h ≠ 0 := by intro he; subst h; simp at hh
    have hpow : P^k ≤ (1+|t*(h:ℝ)|)^k := pow_le_pow_left₀ hP.le
      ((chenCut_omitted hM hP hD hh).le.trans (le_add_of_nonneg_left zero_le_one)) k
    simp only [dyadicPoissonTail,if_neg hh,dyadicCutoffPoissonRemainder,if_neg hne,
      norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,fourier_apply,Circle.norm_coe,
      mul_one,poissonNonzeroDecay]
    calc
      _ ≤ t*(C/(1+|t*(h:ℝ)|)^(k+2)) := mul_le_mul_of_nonneg_left (hdecay _) ht.le
      _ = (C/(1+|t*(h:ℝ)|)^k)*(t/(1+|t*(h:ℝ)|)^2) := by
        simp only [pow_add,div_eq_mul_inv,mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC.le (by positivity) hpow) (by positivity)
  obtain ⟨hs,hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hs' := (hs.mul_left (C/P^k)).of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  unfold chenRest chenFiniteRest
  rw [dyadicPoissonRemainder_eq_truncation ht z H,Complex.add_re,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs').trans ?_)
  refine (hs'.tsum_le_tsum hpt (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C/P^k)).trans_eq (by ring)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchRowMass -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
private def chenOuter (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime 2 q)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCompanion -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
variable {X Q R U T z Y : ℝ} {m N q p r : ℕ} {B : Finset ℕ}
theorem chenPrimeFactors_card {r : ℕ} (hr : 0 < r) :
    r.primeFactors.card ≤ r.divisors.card := by
  exact card_le_card (fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,hr.ne'⟩)
theorem chenCommonPrime {r s : ℕ} (hr : 0 < r) (h : ¬r.Coprime s) :
    ∃ p ∈ r.primeFactors, p ∣ s := by
  have hn : r.gcd s ≠ 1 := h
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hg.trans (Nat.gcd_dvd_left ..),hr.ne'⟩,
    hg.trans (Nat.gcd_dvd_right ..)⟩
end H1Tail
end
end
/- H1WuTwoCovered -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def Upper (t v : ℝ) : Prop := 4/9-κ/2 ≤ v ∧ ¬width t v
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualKernel -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def hit (q y : ℕ) : ℝ := if q ∣ y+2 then 1 else 0
private def plain (q r n y : ℕ) : ℝ :=
  hit (q*r) y-(if n.Coprime r then 1/(r:ℝ) else 0)*hit q y
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchBand -/
section
noncomputable section
open Finset Real
open scoped Classical
namespace H1Tail
private def chenBlock (L c : ℕ) (v : ℕ → ℝ) (n : ℕ) : ℝ := if n/L = c then v n else 0
theorem chenBlock_sum {C L n : ℕ} (hn : n/L < C) (v : ℕ → ℝ) :
    (∑ c ∈ range C, chenBlock L c v n) = v n := by
  simp only [chenBlock,sum_ite_eq,mem_range,if_pos hn]
theorem chenBlock_pair {C L n : ℕ} (hn : n/L < C) (v w : ℕ → ℝ) (k : ℕ) :
    (∑ c ∈ range C, chenBlock L c v n*chenBlock L c w k) =
      if n/L = k/L then v n*w k else 0 := by
  rw [sum_eq_single_of_mem (n/L) (mem_range.mpr hn)]
  · simp only [chenBlock,if_true,mul_ite,mul_zero,eq_comm]
  · intro c _ hne
    simp [chenBlock,Ne.symm hne]
end H1Tail
end
end
/- H1WuEqualSpacing -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem hit_iff (q m n : ℕ) :
    Int.ModEq q ((m : ℤ)*n) (-2) ↔ q ∣ m*n+2 := by
  constructor
  · intro h
    have h' : (q : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by
      simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
    exact_mod_cast h'
  · intro h
    have h' : (q : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by exact_mod_cast h
    apply Int.modEq_iff_dvd.mpr
    apply dvd_neg.mp
    simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
theorem hit_coprime {q m k : ℕ} (ho : Nat.Coprime 2 q) (h : q ∣ m*k+2) :
    m.Coprime q ∧ k.Coprime q :=
  coprime_of_product_congruent (a := -2) (q := q) (by exact ho) ((hit_iff q m k).mpr h)
theorem hit_difference {q m k j : ℕ} (ho : Nat.Coprime 2 q)
    (hk : q ∣ m*k+2) (hj : q ∣ m*j+2) (hkj : k ≤ j) : q ∣ j-k := by
  have hc := (hit_coprime ho hk).1
  have h : m*k+2 ≡ m*j+2 [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr hk).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm
  exact (Nat.modEq_iff_dvd' hkj).mp (Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one
    (Nat.ModEq.add_right_cancel' 2 h))
theorem spaced_card {V : Finset ℕ} {A L D : ℕ} (hD : 0 < D)
    (hV : ∀ k ∈ V, A ≤ k ∧ k ≤ A+L)
    (hp : ∀ k ∈ V, ∀ j ∈ V, k ≤ j → D ∣ j-k) :
    (V.card:ℝ) ≤ (L:ℝ)/D+1 := by
  let f (k : ℕ) := (k-A)/D
  have he (k : ℕ) (hk : k ∈ V) (j : ℕ) (hj : j ∈ V) (hkj : k ≤ j)
      (hf : f k = f j) : k = j := by
    have h₁ := (hV _ hk).1
    have h₂ := (hV _ hj).1
    have h : k-A ≡ j-A [MOD D] := by
      apply (Nat.modEq_iff_dvd' (Nat.sub_le_sub_right hkj A)).mpr
      rw [show j-A-(k-A) = j-k by omega]
      exact hp k hk j hj hkj
    have hm : (k-A)%D+D*((k-A)/D) = (j-A)%D+D*((j-A)/D) := by
      rw [show (k-A)%D = (j-A)%D from h,show (k-A)/D = (j-A)/D from hf]
    rw [Nat.mod_add_div,Nat.mod_add_div] at hm
    omega
  have hi : Set.InjOn f V := by
    intro k hk j hj hf
    rcases le_total k j with h|h
    · exact he _ hk _ hj h hf
    · exact (he _ hj _ hk h hf.symm).symm
  have hsub : V.image f ⊆ range (L/D+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have hk' := hV k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k-A ≤ L)))
  have hcard : V.card ≤ L/D+1 := (card_image_iff.mpr hi).symm.trans_le
    ((card_le_card hsub).trans_eq (card_range _))
  have hdiv : ((L/D:ℕ):ℝ) ≤ (L:ℝ)/D := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hD)).mpr
    exact_mod_cast Nat.div_mul_le_self L D
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; gcongr)
theorem block_interval {L : ℕ} (hL : 0 < L) (n k : ℕ) (h : n/L = k/L) :
    L*(n/L) ≤ k ∧ k ≤ L*(n/L)+L := by
  rw [h]
  have := Nat.mod_lt k hL
  have := Nat.mod_add_div k L
  omega
theorem hit_count {B : Finset ℕ} {A L q p : ℕ}
    (hB : ∀ k ∈ B, A ≤ k ∧ k ≤ A+L) (hq : 0 < q) (ho : Nat.Coprime 2 q)
    (hp : 0 < p) (m : ℕ) :
    (∑ k ∈ B, if p ∣ k then |hit q (m*k)| else 0) ≤ (L:ℝ)/(q*p:ℕ)+1 := by
  let V := (B.filter fun k => p ∣ k).filter fun k => q ∣ m*k+2
  have he (k : ℕ) : |hit q (m*k)| = if q ∣ m*k+2 then (1:ℝ) else 0 := by
    unfold hit
    split_ifs <;> simp
  rw [← sum_filter]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine spaced_card (V := V) (A := A) (Nat.mul_pos hq hp)
    (fun k hk => hB k (mem_filter.mp (mem_filter.mp hk).1).1) ?_
  intro k hk j hj hkj
  obtain ⟨hk,hkq⟩ := mem_filter.mp hk
  obtain ⟨hj,hjq⟩ := mem_filter.mp hj
  have hpk := (mem_filter.mp hk).2
  have hc := ((hit_coprime ho hkq).2.of_dvd_left hpk).symm
  exact hc.mul_dvd_of_dvd_of_dvd (hit_difference ho hkq hjq hkj)
    (Nat.dvd_sub (mem_filter.mp hj).2 hpk)
theorem hit_count_all {B : Finset ℕ} {A L q : ℕ}
    (hB : ∀ k ∈ B, A ≤ k ∧ k ≤ A+L) (hq : 0 < q) (ho : Nat.Coprime 2 q) (m : ℕ) :
    (∑ k ∈ B, |hit q (m*k)|) ≤ (L:ℝ)/q+1 := by
  simpa only [one_dvd,if_true,mul_one] using hit_count hB hq ho Nat.one_pos m
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualDivisors -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem rough_family_card {x : ℝ} (hx : 2 ≤ x) (hl : 1 < log x)
    {y : ℕ} (hy : 0 < y) (hxy : (y:ℝ) ≤ 2*x)
    {S : Finset ℕ} (hd : ∀ d ∈ S, d ∣ y)
    (hr : ∀ d ∈ S, ∀ p ∈ d.primeFactors, roughSiftingThreshold x ≤ (p:ℝ)) :
    (S.card:ℝ) ≤ (log x)^2 := by
  let D := Nat.gcd y (∏ d ∈ S, d)
  have hD : 0 < D := Nat.gcd_pos_of_pos_left _ hy
  have hs : S ⊆ D.divisors := by
    intro d hd'
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (hd _ hd') (dvd_prod_of_mem (fun i => i) hd'),hD.ne'⟩
  have hDX : (D:ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hy (Nat.gcd_dvd_left _ _))).trans hxy
  refine (Nat.cast_le.mpr (card_le_card hs)).trans
    (roughOrdered_divisors_le_log_sq_balancedDense hx hl hD.ne' hDX ?_)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpD : p ∣ ∏ d ∈ S, d :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨d,hds,hpd⟩ := ((Nat.prime_iff.mp hp').dvd_finsetProd_iff (fun i => i)).mp hpD
  exact hr d hds p (Nat.mem_primeFactors.mpr ⟨hp',hpd,(Nat.pos_of_dvd_of_pos (hd _ hds) hy).ne'⟩)
theorem rough_hit_total {x : ℝ} (hx : 2 ≤ x) (hl : 1 < log x)
    {S : Finset ℕ} (hr : ∀ d ∈ S, ∀ p ∈ d.primeFactors, roughSiftingThreshold x ≤ (p:ℝ))
    (q y : ℕ) (hxy : (y:ℝ)+2 ≤ 2*x) :
    (∑ r ∈ S, |hit (q*r) y|) ≤ (log x)^2*|hit q y| := by
  by_cases hd : q ∣ y+2
  · let V := S.filter fun r => q*r ∣ y+2
    have he (r : ℕ) : |hit (q*r) y| = if q*r ∣ y+2 then (1:ℝ) else 0 := by
      unfold hit
      split_ifs <;> simp
    simp_rw [he]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hit,if_pos hd,abs_one,mul_one]
    exact rough_family_card hx hl (show 0 < y+2 by omega) (by push_cast; exact hxy)
      (S := V) (fun r h => (dvd_mul_left _ _).trans (mem_filter.mp h).2)
      (fun r h => hr r (mem_filter.mp h).1)
  have ht (r : ℕ) : hit (q*r) y = 0 :=
    if_neg (fun h => hd ((dvd_mul_right _ _).trans h))
  simp only [ht,abs_zero,sum_const_zero]
  positivity
theorem rough_n_card {x : ℝ} (hx : 2 ≤ x) (hl : 1 < log x)
    {n : ℕ} (hn : 0 < n) (hnx : (n:ℝ) ≤ 2*x)
    (hr : ∀ p ∈ n.primeFactors, roughSiftingThreshold x ≤ (p:ℝ)) :
    (n.primeFactors.card:ℝ) ≤ (log x)^2 :=
  (Nat.cast_le.mpr (chenPrimeFactors_card hn)).trans
    (roughOrdered_divisors_le_log_sq_balancedDense hx hl hn.ne' hnx hr)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSplit -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def oddPart (V : Finset ℕ) := V.filter fun q => (2:ℕ).Coprime q
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideFold -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1Head.Pascadi H1AWu
private def pad : ℝ := gap/2
theorem pad_range : 0 < pad ∧ pad < 1/8 := by norm_num [pad,gap,slack,κ]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCost -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem card_scale {S : Finset ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    (hS : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ Z) : (S.card:ℝ) ≤ Z := by
  have hsub : S ⊆ Icc 1 ⌊Z⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs : S.card ≤ ⌊Z⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualRow -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1AWu TwinH2.Linnik
private structure RowData (B S : Finset ℕ) (m : ℕ) (X Z T : ℝ) : Prop where
  scale : 2 ≤ X
  large : 1 < log X
  logs : (log X)^2 ≤ T
  harm : 1+log X ≤ T
  prod : ∀ k ∈ B, ((m*k:ℕ):ℝ)+2 ≤ 2*X
  inner : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ X ∧ Nat.Coprime 2 s ∧
    ∀ p ∈ s.primeFactors, roughSiftingThreshold X ≤ (p:ℝ)
  zpos : 0 < Z
  short : ∀ n ∈ B, 0 < n ∧ (n.primeFactors.card:ℝ) ≤ T ∧
    ∀ p ∈ n.primeFactors, Z ≤ (p:ℝ)
  rough : ∀ s ∈ S, ∀ p ∈ s.primeFactors, Z ≤ (p:ℝ)
variable {B S : Finset ℕ} {m q k p : ℕ} {X Z T : ℝ}
theorem RowData.nonneg (h : RowData B S m X Z T) : 0 ≤ T :=
  (sq_nonneg _).trans h.logs
theorem RowData.div_mass (h : RowData B S m X Z T) (hp : 0 < p) :
    (∑ s ∈ S.filter (fun s => p ∣ s), 1/(s:ℝ)) ≤ T/p := by
  have hx : 1 ≤ X := by linarith only [h.scale]
  have hX : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have hX' : (1:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hX
  have hh : commonHarmonic ⌊X⌋₊ ≤ T :=
    (BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log ⌊X⌋₊).trans
      ((add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hX')
        (Nat.floor_le (zero_le_one.trans hx)))).trans h.harm)
  have hs : S ⊆ Icc 1 ⌊X⌋₊ := fun s hs =>
    mem_Icc.mpr ⟨(h.inner _ hs).1,Nat.le_floor (h.inner _ hs).2.1⟩
  rw [sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split_ifs <;> positivity)).trans ?_
  exact (sum_one_div_multiples_le _ _ hp).trans (div_le_div_of_nonneg_right hh (by positivity))
theorem RowData.div_hits (h : RowData B S m X Z T) (hk : k ∈ B) (q p : ℕ) :
    (∑ s ∈ S.filter (fun s => p ∣ s), |hit (q*s) (m*k)|) ≤ T*|hit (q*p) (m*k)| := by
  by_cases hx : q*p ∣ m*k+2
  · have he : hit q (m*k) = hit (q*p) (m*k) := by
      rw [hit,hit,if_pos hx,if_pos ((dvd_mul_right q p).trans hx)]
    refine (rough_hit_total h.scale h.large (S := S.filter fun s => p ∣ s)
      (fun s hs => (h.inner s (mem_filter.mp hs).1).2.2.2) q (m*k) (h.prod _ hk)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right h.logs (abs_nonneg _)
  have hz (s : ℕ) (hs : s ∈ S.filter (fun s => p ∣ s)) : hit (q*s) (m*k) = 0 :=
    if_neg (fun hy => hx ((Nat.mul_dvd_mul_left q (mem_filter.mp hs).2).trans hy))
  rw [sum_eq_zero (fun s hs => by rw [hz s hs,abs_zero])]
  exact mul_nonneg h.nonneg (abs_nonneg _)
theorem RowData.div_plain (h : RowData B S m X Z T) (hk : k ∈ B) (q : ℕ) (hp : 0 < p) :
    (∑ s ∈ S.filter (fun s => p ∣ s), |plain q s k (m*k)|) ≤
      T*|hit (q*p) (m*k)| + T/p*|hit q (m*k)| := by
  refine le_trans ?_ (add_le_add (h.div_hits hk q p)
    (mul_le_mul_of_nonneg_right (h.div_mass hp) (abs_nonneg _)))
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split_ifs
  · exact (abs_of_nonneg (by positivity : 0 ≤ 1/(s:ℝ))).le
  · rw [abs_zero]; positivity
theorem RowData.all_plain (h : RowData B S m X Z T) (hk : k ∈ B) (q : ℕ) :
    (∑ s ∈ S, |plain q s k (m*k)|) ≤ 2*T*|hit q (m*k)| := by
  have hh := h.div_plain hk q Nat.one_pos
  simp only [one_dvd,filter_true,mul_one,Nat.cast_one,div_one] at hh
  exact hh.trans_eq (by ring)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCompanion -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S K : Finset ℕ} {m q p A L : ℕ} {X Z T : ℝ}
theorem RowData.mass (h : RowData B S m X Z T) (hK : K ⊆ B)
    (hk : ∀ k ∈ K, A ≤ k ∧ k ≤ A+L) (hq : 0 < q) (ho : Nat.Coprime 2 q) :
    (∑ k ∈ K, ∑ s ∈ S, |plain q s k (m*k)|) ≤ 2*T*((L:ℝ)/q+1) := by
  have ht := h.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_count_all hk hq ho m) (by positivity : 0 ≤ 2*T))
  rw [mul_sum]
  exact sum_le_sum fun k hkk => h.all_plain (hK hkk) q
theorem RowData.short_pair (h : RowData B S m X Z T) (hK : K ⊆ B)
    (hk : ∀ k ∈ K, A ≤ k ∧ k ≤ A+L) (hq : 0 < q) (ho : Nat.Coprime 2 q)
    (hp : 0 < p) (hpz : Z ≤ (p:ℝ)) :
    (q:ℝ)*(∑ k ∈ K, ∑ s ∈ S, if p ∣ k then |plain q s k (m*k)| else 0) ≤
      2*T*((L:ℝ)/Z+q) := by
  have ht := h.nonneg
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hs : (∑ k ∈ K, ∑ s ∈ S, if p ∣ k then |plain q s k (m*k)| else 0) ≤
      2*T*((L:ℝ)/(q*p:ℕ)+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_count hk hq ho hp m) (by positivity : 0 ≤ 2*T))
    rw [mul_sum]
    apply sum_le_sum
    intro k hkk
    by_cases hd : p ∣ k
    · simp only [if_pos hd]; exact h.all_plain (hK hkk) q
    · simp only [if_neg hd,sum_const_zero,mul_zero,le_refl]
  refine (mul_le_mul_of_nonneg_left hs hq'.le).trans ?_
  rw [Nat.cast_mul,mul_left_comm (q:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,mul_one,show (q:ℝ)*((L:ℝ)/(q*p:ℝ)) = (L:ℝ)/p by field_simp]
  exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) h.zpos hpz) le_rfl
theorem RowData.inner_pair (h : RowData B S m X Z T) (hK : K ⊆ B)
    (hk : ∀ k ∈ K, A ≤ k ∧ k ≤ A+L) (hq : 0 < q) (ho : Nat.Coprime 2 q)
    (hp : 0 < p) (hpo : Nat.Coprime 2 p) (hpz : Z ≤ (p:ℝ)) :
    (q:ℝ)*(∑ k ∈ K, ∑ s ∈ S, if p ∣ s then |plain q s k (m*k)| else 0) ≤
      2*T*((L:ℝ)/Z+q) := by
  have ht := h.nonneg
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hs : (∑ k ∈ K, ∑ s ∈ S, if p ∣ s then |plain q s k (m*k)| else 0) ≤
      T*((L:ℝ)/(q*p:ℕ)+1)+T/p*((L:ℝ)/q+1) := by
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (hit_count_all hk (Nat.mul_pos hq hp) (ho.mul_right hpo) m) ht)
      (mul_le_mul_of_nonneg_left (hit_count_all hk hq ho m) (by positivity : 0 ≤ T/p)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun k hkk => by rw [← sum_filter]; exact h.div_plain (hK hkk) q hp
  refine (mul_le_mul_of_nonneg_left hs hq'.le).trans ?_
  rw [Nat.cast_mul]
  calc
    _ = T*((L:ℝ)/p+q)+T*((L:ℝ)/p+(q:ℝ)/p) := by field_simp
    _ ≤ T*((L:ℝ)/Z+q)+T*((L:ℝ)/Z+q) := by
      have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg L) h.zpos hpz
      have hq₁ := div_le_self hq'.le hp₁
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) ht)
        (mul_le_mul_of_nonneg_left (add_le_add hh hq₁) ht)
    _ = _ := by ring
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSquare -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def row (B S : Finset ℕ) (v g : ℕ → ℝ) (q m : ℕ) : ℝ :=
  ∑ n ∈ B, ∑ r ∈ S, v n*g r*plain q r n (m*n)
private def energy (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) : ℝ :=
  ∑ q ∈ chenOuter Q, (q:ℝ)*∑ m ∈ dyadicCutoffNatSupport M,
    scaledDyadicCutoff M m*(row B S v g q m)^2
private def bandEnergy (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) (L C : ℕ) : ℝ :=
  ∑ c ∈ range C, energy B S (chenBlock L c v) g M Q
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchPlainWave -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
private def chenBaseMean (M : ℝ) (q n k : ℕ) : ℝ :=
  if WCompatible q q n k then M/q*dyadicCutoffMass else 0
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchShift -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
private def chenShiftWindow (M P : ℝ) (a : ℤ) (d e n k : ℕ) : ℝ :=
  let H := chenCut M P (d.lcm e)
  if WCompatible d e n k then
    (∑ h ∈ Icc (-(H:ℤ)) H, wPoissonFrequency M a d e n k h).re else 0
private def chenShiftFour (M P : ℝ) (a : ℤ) (q r s n k : ℕ) : ℝ :=
  chenShiftWindow M P a (q*r) (q*s) n k-
    1/(s:ℝ)*chenShiftWindow M P a (q*r) q n k-
    1/(r:ℝ)*chenShiftWindow M P a q (q*s) n k+
    1/(r:ℝ)*(1/(s:ℝ))*chenShiftWindow M P a q q n k
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchFree -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
private def chenFreeGate (L r s n k : ℕ) : Prop :=
  n/L = k/L ∧ n.Coprime k ∧ r.Coprime s ∧
    n.Coprime r ∧ k.Coprime s
private def chenFreeSum (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (L : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S,
    ∑ k ∈ B, ∑ s ∈ S,
      if chenFreeGate L r s n k then (q:ℝ)*(v n*v k)*(g r*g s)*F q r s n k else 0
private def chenFreeEnergy (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) (L : ℕ)
    (P : ℝ) (a : ℤ) : ℝ :=
  chenFreeSum B S v g Q L (chenShiftFour M P a)
theorem chenFreeSum_sub (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (L : ℕ)
    (F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    chenFreeSum B S v g Q L F - chenFreeSum B S v g Q L G =
      chenFreeSum B S v g Q L (fun q r s n k => F q r s n k - G q r s n k) := by
  simp only [chenFreeSum,← sum_sub_distrib]
  refine sum_congr rfl (fun q _ => sum_congr rfl (fun n _ => sum_congr rfl (fun r _ =>
    sum_congr rfl (fun k _ => sum_congr rfl (fun s _ => ?_)))))
  split_ifs <;> ring
theorem chenFreeSum_add (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (L : ℕ)
    (F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    chenFreeSum B S v g Q L F + chenFreeSum B S v g Q L G =
      chenFreeSum B S v g Q L (fun q r s n k => F q r s n k + G q r s n k) := by
  simp only [chenFreeSum,← sum_add_distrib]
  refine sum_congr rfl (fun q _ => sum_congr rfl (fun n _ => sum_congr rfl (fun r _ =>
    sum_congr rfl (fun k _ => sum_congr rfl (fun s _ => ?_)))))
  split_ifs <;> ring
theorem chenFreeEnergy_eq (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) (L : ℕ)
    (P : ℝ) (a : ℤ) :
    chenFreeEnergy B S v g M Q L P a =
      chenFreeSum B S v g Q L (fun q r s n k => chenShiftWindow M P a (q*r) (q*s) n k)-
      chenFreeSum B S v g Q L (fun q r s n k => 1/(s:ℝ)*chenShiftWindow M P a (q*r) q n k)-
      chenFreeSum B S v g Q L (fun q r s n k => 1/(r:ℝ)*chenShiftWindow M P a q (q*s) n k)+
      chenFreeSum B S v g Q L (fun q r s n k => 1/(r:ℝ)*(1/(s:ℝ))*chenShiftWindow M P a q q n k) := by
  rw [chenFreeSum_sub,chenFreeSum_sub,chenFreeSum_add]
  rfl
end H1Tail
end
end
/- H1WuEqualWave -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem hit_int (q m n : ℕ) :
    hit q (m*n) = if Int.ModEq q ((m:ℤ)*n) (-2) then 1 else 0 := by
  simp only [hit,hit_iff]
private def indicator (d e n k m : ℕ) : ℝ :=
  if Int.ModEq d ((m:ℤ)*n) (-2) ∧ Int.ModEq e ((m:ℤ)*k) (-2) then 1 else 0
private def modes (M : ℝ) (d e n k : ℕ) : ℝ :=
  if WCompatible d e n k then (∑' h : ℤ, wPoissonFrequency M (-2) d e n k h).re else 0
theorem compatible_neg {d e n k m : ℕ} (hd : 0 < d)
    (hdo : Nat.Coprime 2 d) (heo : Nat.Coprime 2 e)
    (h₁ : Int.ModEq d ((m:ℤ)*n) (-2)) (h₂ : Int.ModEq e ((m:ℤ)*k) (-2)) :
    WCompatible d e n k :=
  ⟨(coprime_of_product_congruent (a := -2) (q := d) (by exact hdo) h₁).2,
    (coprime_of_product_congruent (a := -2) (q := e) (by exact heo) h₂).2,
    product_congruences_compatible (a := -2) hd (by exact hdo) h₁ h₂⟩
theorem plain_zero {q r n : ℕ} (hqo : Nat.Coprime 2 q) (hro : Nat.Coprime 2 r)
    (hn : ¬ n.Coprime r) (m : ℕ) : plain q r n (m*n) = 0 := by
  have he : ¬Int.ModEq (q*r:ℕ) ((m:ℤ)*n) (-2) := by
    intro h
    exact hn ((coprime_of_product_congruent (a := -2) (q := q*r)
      (by exact (hqo.mul_right hro).gcd_eq_one) h).2.of_dvd_right (dvd_mul_left r q))
  rw [plain,hit_int,if_neg he,if_neg hn,zero_mul,sub_zero]
private def hitPair (M : ℝ) (d e n k : ℕ) : ℝ :=
  ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*(hit d (m*n)*hit e (m*k))
theorem hitPair_eq {M : ℝ} (hM : 0 < M) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdo : Nat.Coprime 2 d) (heo : Nat.Coprime 2 e) (n k : ℕ) :
    hitPair M d e n k =
      (if WCompatible d e n k then M/(d.lcm e:ℝ)*dyadicCutoffMass else 0)+
        modes M d e n k := by
  have hid (m : ℕ) : hit d (m*n)*hit e (m*k) = indicator d e n k m := by
    rw [hit_int,hit_int,indicator]
    split_ifs <;> first | ring1 | tauto
  unfold hitPair
  simp_rw [hid]
  by_cases hc : WCompatible d e n k
  · have hw : (∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*indicator d e n k m) =
        productProgressionWeight (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m) (-2) d e n k := by
      simp only [productProgressionWeight,indicator,mul_ite,mul_one,mul_zero]
    rw [hw,productProgressionWeight_eq_main_add_fourier hM (-2) hd.ne' he.ne' hc,
      modes,if_pos hc,if_pos hc]
  · have hz (m : ℕ) : indicator d e n k m = 0 :=
      if_neg (fun h => hc (compatible_neg hd hdo heo h.1 h.2))
    simp only [hz,mul_zero,sum_const_zero,modes,if_neg hc,add_zero]
theorem hitPair_common {M : ℝ} (hM : 0 < M) {q r s n k : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hqo : Nat.Coprime 2 q) (hro : Nat.Coprime 2 r) (hso : Nat.Coprime 2 s)
    (hc : r.Coprime s) (hn : n.Coprime r) (hk : k.Coprime s) :
    hitPair M (q*r) (q*s) n k =
      1/(r:ℝ)*(1/(s:ℝ))*chenBaseMean M q n k+modes M (q*r) (q*s) n k := by
  have he : WCompatible (q*r) (q*s) n k ↔ WCompatible q q n k := by
    simp only [WCompatible,Nat.coprime_mul_iff_right,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one,
      Nat.gcd_self]
    tauto
  rw [hitPair_eq hM (Nat.mul_pos hq hr) (Nat.mul_pos hq hs)
    (hqo.mul_right hro) (hqo.mul_right hso),chenBaseMean,Nat.lcm_mul_left,hc.lcm_eq_mul]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv]
  split_ifs <;> first | ring1 | tauto
private def plainWave (M : ℝ) (q r s n k : ℕ) : ℝ :=
  if n.Coprime r ∧ k.Coprime s then
    modes M (q*r) (q*s) n k-1/(s:ℝ)*modes M (q*r) q n k-
    1/(r:ℝ)*modes M q (q*s) n k+1/(r:ℝ)*(1/(s:ℝ))*modes M q q n k
  else 0
theorem plainWave_eq {M : ℝ} (hM : 0 < M) {q r s : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hqo : Nat.Coprime 2 q) (hro : Nat.Coprime 2 r) (hso : Nat.Coprime 2 s)
    (hc : r.Coprime s) (n k : ℕ) :
    (∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*
      (plain q r n (m*n)*plain q s k (m*k))) = plainWave M q r s n k := by
  by_cases hn : n.Coprime r
  swap
  · simp [plain_zero hqo hro hn,plainWave,hn]
  by_cases hk : k.Coprime s
  swap
  · simp [plain_zero hqo hso hk,plainWave,hk]
  have h₁ := hitPair_common hM hq hr hs hqo hro hso hc hn hk
  have h₂ := hitPair_common hM hq hr Nat.one_pos hqo hro (Nat.coprime_one_right 2)
    (Nat.coprime_one_right _) hn (Nat.coprime_one_right k)
  have h₃ := hitPair_common hM hq Nat.one_pos hs hqo (Nat.coprime_one_right 2) hso
    (Nat.coprime_one_left _) (Nat.coprime_one_right n) hk
  have h₄ := hitPair_common hM hq Nat.one_pos Nat.one_pos hqo
    (Nat.coprime_one_right 2) (Nat.coprime_one_right 2) (Nat.coprime_one_left _)
    (Nat.coprime_one_right n) (Nat.coprime_one_right k)
  simp only [mul_one,Nat.cast_one,div_one,one_mul] at h₂ h₃ h₄
  calc
    _ = hitPair M (q*r) (q*s) n k-1/(s:ℝ)*hitPair M (q*r) q n k-
        1/(r:ℝ)*hitPair M q (q*s) n k+1/(r:ℝ)*(1/(s:ℝ))*hitPair M q q n k := by
      simp only [hitPair,plain,if_pos hn,if_pos hk,mul_sum,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [plainWave,if_pos ⟨hn,hk⟩,h₁,h₂,h₃,h₄]
      ring
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualWindow -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem window_error {M P E : ℝ} (hE : 0 ≤ E)
    (h : ∀ {D : ℕ}, 0 < D → ∀ b, |chenRest M D b-chenFiniteRest M P D b| ≤ E)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (n k : ℕ) :
    |modes M d e n k-chenShiftWindow M P (-2) d e n k| ≤ E := by
  let D := d.lcm e
  have hD : 0 < D := Nat.lcm_pos hd he
  let b := productCRTResidue d e n k (-2)
  let u := (b%D).toNat
  have hmod : Int.ModEq D b u := by
    have hD' : 0 < (D:ℤ) := by exact_mod_cast hD
    unfold Int.ModEq u
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hD'.ne'),Int.emod_emod]
  have hcircle := wPhase_circle_eq_of_modEq hD hmod
  rw [Int.cast_natCast] at hcircle
  have hp (j : ℤ) : wPoissonFrequency M (-2) d e n k j =
      dyadicCutoffPoissonRemainder (M/D) ((u:ℝ)/D) j := by
    unfold wPoissonFrequency dyadicCutoffPoissonRemainder
    rw [hcircle]
  by_cases hc : WCompatible d e n k
  · simp only [modes,chenShiftWindow,if_pos hc,hp]
    exact h hD u
  · simpa only [modes,chenShiftWindow,if_neg hc,sub_zero,abs_zero] using hE
theorem wave_error {M P E : ℝ} (hE : 0 ≤ E)
    (h : ∀ {D : ℕ}, 0 < D → ∀ b, |chenRest M D b-chenFiniteRest M P D b| ≤ E)
    {q r s : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    {n k : ℕ} (hn : n.Coprime r) (hk : k.Coprime s) :
    |plainWave M q r s n k-chenShiftFour M P (-2) q r s n k| ≤ 4*E := by
  have hqr := Nat.mul_pos hq hr
  have hqs := Nat.mul_pos hq hs
  have h₁ := window_error hE h hqr hqs n k
  have h₂ := window_error hE h hqr hq n k
  have h₃ := window_error hE h hq hqs n k
  have h₄ := window_error hE h hq hq n k
  have hr₁ : |1/(r:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/(r:ℝ))]
    exact div_le_self zero_le_one (by exact_mod_cast hr)
  have hs₁ : |1/(s:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/(s:ℝ))]
    exact div_le_self zero_le_one (by exact_mod_cast hs)
  have hprod : |1/(r:ℝ)*(1/(s:ℝ))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hr₁ hs₁ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let F (d e : ℕ) := modes M d e n k-chenShiftWindow M P (-2) d e n k
  have he : plainWave M q r s n k-chenShiftFour M P (-2) q r s n k =
      F (q*r) (q*s)-1/(s:ℝ)*F (q*r) q-1/(r:ℝ)*F q (q*s)+1/(r:ℝ)*(1/(s:ℝ))*F q q := by
    rw [plainWave,if_pos ⟨hn,hk⟩,chenShiftFour]
    unfold F
    ring
  have hm {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ E) : |a*b| ≤ E := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ (hm hs₁ h₂)))
      (hm hr₁ h₃))) (hm hprod h₄)).trans_eq ?_)
  ring
theorem wave_window (j : ℕ) :
    ∃ C > (0:ℝ), ∀ {M P : ℝ}, 0 < M → 0 < P →
      ∀ {q r s n k : ℕ}, 0 < q → 0 < r → 0 < s → n.Coprime r → k.Coprime s →
      |plainWave M q r s n k-chenShiftFour M P (-2) q r s n k| ≤ C/P^j := by
  obtain ⟨C,hC,h⟩ := chenFiniteRest_error j
  refine ⟨4*C,by positivity,?_⟩
  intro M P hM hP q r s n k hq hr hs hn hk
  exact (wave_error (by positivity : 0 ≤ C/P^j) (h hM hP) hq hr hs hn hk).trans_eq (by ring)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {m q r n L : ℕ} {X Z T : ℝ}
private def missed (B S : Finset ℕ) (L m q n r : ℕ) : ℝ :=
  ∑ k ∈ B, ∑ s ∈ S, if n/L = k/L ∧ ¬(n.Coprime k ∧ r.Coprime s) then
    |plain q s k (m*k)| else 0
theorem RowData.missed_bound (h : RowData B S m X Z T) (hL : 0 < L)
    (hq : 0 < q) (ho : Nat.Coprime 2 q) (hn : n ∈ B) (hr : r ∈ S) :
    (q:ℝ)*missed B S L m q n r ≤ 4*T^2*((L:ℝ)/Z+q) := by
  let K := B.filter fun k => n/L = k/L
  let D := 2*T*((L:ℝ)/Z+q)
  have ht := h.nonneg
  have hz := h.zpos
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hK : K ⊆ B := filter_subset _ _
  have hI (k : ℕ) (hk : k ∈ K) := block_interval hL n k (mem_filter.mp hk).2
  obtain ⟨hn₀,hnc,hnz⟩ := h.short _ hn
  obtain ⟨hr₀,hrx,hro,hrough⟩ := h.inner _ hr
  have hrc : (r.primeFactors.card:ℝ) ≤ T :=
    (rough_n_card h.scale h.large hr₀ (hrx.trans (by linarith only [h.scale])) hrough).trans h.logs
  let F (k s : ℕ) := |plain q s k (m*k)|
  let G (p k s : ℕ) := if p ∣ k then F k s else 0
  let H (p k s : ℕ) := if p ∣ s then F k s else 0
  have hG (p k s : ℕ) : 0 ≤ G p k s := by unfold G F; split_ifs <;> positivity
  have hH (p k s : ℕ) : 0 ≤ H p k s := by unfold H F; split_ifs <;> positivity
  have hsmall (k s : ℕ) :
      (if ¬(n.Coprime k ∧ r.Coprime s) then F k s else 0) ≤
        (∑ p ∈ n.primeFactors, G p k s)+(∑ p ∈ r.primeFactors, H p k s) := by
    have hg := sum_nonneg (s := n.primeFactors) (fun p _ => hG p k s)
    have hh := sum_nonneg (s := r.primeFactors) (fun p _ => hH p k s)
    split
    next hb =>
      rcases not_and_or.mp hb with hb|hb
      · obtain ⟨p,hp,hpk⟩ := chenCommonPrime hn₀ hb
        refine le_trans ?_ (le_add_of_le_of_nonneg
          (single_le_sum (fun p _ => hG p k s) hp) hh)
        exact (if_pos hpk : G p k s = F k s).ge
      · obtain ⟨p,hp,hps⟩ := chenCommonPrime hr₀ hb
        refine le_trans ?_ (le_add_of_nonneg_of_le hg
          (single_le_sum (fun p _ => hH p k s) hp))
        exact (if_pos hps : H p k s = F k s).ge
    next => exact add_nonneg hg hh
  have hbase : missed B S L m q n r =
      ∑ k ∈ K, ∑ s ∈ S, if ¬(n.Coprime k ∧ r.Coprime s) then F k s else 0 := by
    unfold missed K
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    by_cases hc : n/L = k/L
    · simp only [hc,true_and,if_true,F]
    · simp only [hc,false_and,if_false,sum_const_zero]
  have htot (V : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) (hc : (V.card:ℝ) ≤ T)
      (hh : ∀ p ∈ V, (q:ℝ)*(∑ k ∈ K, ∑ s ∈ S, f p k s) ≤ D) :
      (q:ℝ)*(∑ k ∈ K, ∑ s ∈ S, ∑ p ∈ V, f p k s) ≤ T*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hD)
    conv_rhs => rw [← nsmul_eq_mul,← sum_const]
    have he (k : ℕ) : (∑ s ∈ S, ∑ p ∈ V, f p k s) = ∑ p ∈ V, ∑ s ∈ S, f p k s := sum_comm
    simp_rw [he]
    rw [sum_comm,mul_sum]
    exact sum_le_sum hh
  rw [hbase]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun s _ => hsmall k s)
    (Nat.cast_nonneg q)).trans ?_
  simp only [sum_add_distrib]
  rw [mul_add]
  refine (add_le_add (htot _ G hnc ?_) (htot _ H hrc ?_)).trans_eq ?_
  · intro p hp
    exact h.short_pair hK hI hq ho (Nat.prime_of_mem_primeFactors hp).pos (hnz _ hp)
  · intro p hp
    exact h.inner_pair hK hI hq ho (Nat.prime_of_mem_primeFactors hp).pos
      (hro.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)) (h.rough r hr _ hp)
  · dsimp only [D]; ring
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def corr (m q r s n k : ℕ) := plain q r n (m*n)*plain q s k (m*k)
private def failed (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (L m : ℕ) : ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S, ∑ k ∈ B, ∑ s ∈ S,
    if n/L = k/L ∧ ¬(n.Coprime k ∧ r.Coprime s) then
      (q:ℝ)*(v n*v k)*(g r*g s)*corr m q r s n k else 0
private def retained (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (L m : ℕ) : ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S, ∑ k ∈ B, ∑ s ∈ S,
    if n/L = k/L ∧ n.Coprime k ∧ r.Coprime s then
      (q:ℝ)*(v n*v k)*(g r*g s)*corr m q r s n k else 0
private def smoothed (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) (L : ℕ) : ℝ :=
  ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*failed B S v g Q L m
theorem same_block_sum (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (L C m : ℕ)
    (hb : ∀ n ∈ B, n/L < C) :
    (∑ c ∈ range C, ∑ q ∈ chenOuter Q, (q:ℝ)*(row B S (chenBlock L c v) g q m)^2) =
      failed B S v g Q L m+retained B S v g Q L m := by
  simp only [row,sq,sum_mul]
  simp only [failed,retained,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = (q:ℝ)*(∑ c ∈ range C, chenBlock L c v n*chenBlock L c v k)*
        (g r*g s)*corr m q r s n k := by
      rw [mul_sum,sum_mul,sum_mul]
      exact sum_congr rfl fun _ _ => by unfold corr; ring
    _ = _ := by
      rw [chenBlock_pair (hb n hn)]
      by_cases h : n/L = k/L
      · by_cases hp : n.Coprime k ∧ r.Coprime s
        · rw [if_pos h, if_neg (fun h' => h'.2 hp), if_pos ⟨h,hp⟩, zero_add]
        · simp only [h,hp,true_and,if_true,not_false_eq_true,if_false,add_zero]
      · simp only [h,false_and,if_false,mul_zero,zero_mul,zero_add]
theorem retained_wave {M : ℝ} (hM : 0 < M) (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ)
    (L : ℕ) (hS : ∀ r ∈ S, 0 < r ∧ Nat.Coprime 2 r) :
    (∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*retained B S v g Q L m) =
      chenFreeSum B S v g Q L (plainWave M) := by
  simp only [retained,chenFreeSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hgate : chenFreeGate L r s n k ↔
      (n/L = k/L ∧ n.Coprime k ∧ r.Coprime s) ∧ (n.Coprime r ∧ k.Coprime s) := by
    unfold chenFreeGate; tauto
  by_cases hc : n/L = k/L ∧ n.Coprime k ∧ r.Coprime s
  case neg =>
    have he : ¬chenFreeGate L r s n k := fun h => hc (hgate.mp h).1
    simp only [if_neg hc,if_neg he,mul_zero,sum_const_zero]
  obtain ⟨hq',hqo⟩ := mem_filter.mp hq
  have hw := plainWave_eq hM (mem_Icc.mp hq').1 (hS _ hr).1 (hS _ hs).1
    hqo (hS _ hr).2 (hS _ hs).2 hc.2.2 n k
  calc
    _ = (q:ℝ)*(v n*v k)*(g r*g s)*plainWave M q r s n k := by
      simp only [if_pos hc,← hw,corr,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      by_cases hu : n.Coprime r ∧ k.Coprime s
      · rw [if_pos (hgate.mpr ⟨hc,hu⟩)]
      · rw [if_neg (fun h => hu (hgate.mp h).2),plainWave,if_neg hu,mul_zero]
theorem band_split {M : ℝ} (hM : 0 < M) (B S : Finset ℕ) (v g : ℕ → ℝ)
    (Q : ℝ) (L C : ℕ) (hb : ∀ n ∈ B, n/L < C) (hS : ∀ r ∈ S, 0 < r ∧ Nat.Coprime 2 r) :
    bandEnergy B S v g M Q L C =
      smoothed B S v g M Q L + chenFreeSum B S v g Q L (plainWave M) := by
  rw [← retained_wave hM B S v g Q L hS,smoothed,← sum_add_distrib]
  simp_rw [← mul_add,← same_block_sum B S v g Q L C _ hb]
  unfold bandEnergy energy
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun q _ => by ring
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {m q r n L : ℕ} {X Z T Q N M : ℝ} {v g : ℕ → ℝ}
theorem outer_card (Q : ℝ) (hQ : 0 ≤ Q) : ((chenOuter Q).card:ℝ) ≤ Q :=
  card_scale hQ fun q hq => by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact ⟨h₁,(Nat.cast_le.mpr h₂).trans (Nat.floor_le hQ)⟩
theorem outer_bound (hQ : 1 ≤ Q) :
    (∑ q ∈ chenOuter Q, 1/(q:ℝ)) ≤ 1+log Q := by
  have hX : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
  have hX' : (1:ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hX
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
  exact (BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log ⌊Q⌋₊).trans
    (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hX') (Nat.floor_le (zero_le_one.trans hQ))))
theorem RowData.first_abs (h : RowData B S m X Z T) (hQ : 1 ≤ Q) (hQN : Q ≤ N)
    (hQT : 1+log Q ≤ T) (hB : ∀ n ∈ B, (n:ℝ) ≤ 2*N) :
    (∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S, |plain q r n (m*n)|) ≤ 6*T^2*N := by
  have ht := h.nonneg
  have ht' : 1 ≤ T := (le_add_of_nonneg_right (log_nonneg hQ)).trans hQT
  have hq₀ := zero_le_one.trans hQ
  have hn₀ := hq₀.trans hQN
  let D := ⌊2*N⌋₊
  have hd : (D:ℝ) ≤ 2*N := Nat.floor_le (by positivity)
  have hb (n : ℕ) (hn : n ∈ B) : 0 ≤ n ∧ n ≤ 0+D :=
    ⟨Nat.zero_le _,by rw [zero_add]; exact Nat.le_floor (hB n hn)⟩
  have hq := (outer_bound hQ).trans hQT
  calc
    _ ≤ ∑ q ∈ chenOuter Q, 2*T*((D:ℝ)/q+1) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq,ho⟩ := mem_filter.mp hq
      exact h.mass (Subset.refl _) hb (mem_Icc.mp hq).1 ho
    _ = 2*T*((D:ℝ)*(∑ q ∈ chenOuter Q, 1/(q:ℝ))+(chenOuter Q).card) := by
      rw [← mul_sum,sum_add_distrib,mul_sum,sum_const,nsmul_eq_mul,mul_one]
      simp only [mul_one_div]
    _ ≤ 2*T*(2*N*T+N) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hd hq (sum_nonneg (fun _ _ => by positivity)) (by positivity))
        ((outer_card Q hq₀).trans hQN)) (by positivity)
    _ ≤ 2*T*(2*N*T+N*T) := by gcongr; exact le_mul_of_one_le_right hn₀ ht'
    _ = _ := by ring
theorem RowData.failed_bound (h : RowData B S m X Z T) (hL : 0 < L)
    (hQ : 1 ≤ Q) (hQN : Q ≤ N) (hQT : 1+log Q ≤ T)
    (hB : ∀ n ∈ B, (n:ℝ) ≤ 2*N) (hv : ∀ n ∈ B, |v n| ≤ 1)
    (hg : ∀ r ∈ S, |g r| ≤ 1) :
    |failed B S v g Q L m| ≤ 24*T^4*N*((L:ℝ)/Z+Q) := by
  have ht := h.nonneg
  have hz := h.zpos
  have hq₀ := zero_le_one.trans hQ
  let D := 4*T^2*((L:ℝ)/Z+Q)
  have hD : 0 ≤ D := by unfold D; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h.first_abs hQ hQN hQT hB) hD).trans_eq
    (by unfold D; ring))
  unfold failed
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨hqi,ho⟩ := mem_filter.mp hq
  obtain ⟨hp,hub⟩ := mem_Icc.mp hqi
  have hqq := (Nat.cast_le.mpr hub).trans (Nat.floor_le hq₀)
  have hmiss : (q:ℝ)*missed B S L m q n r ≤ D :=
    (h.missed_bound hL hp ho hn hr).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hqq) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmiss (abs_nonneg _))
  unfold missed
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  split_ifs
  · have h₁ : |v n| * |v k| ≤ 1 :=
      (mul_le_mul (hv _ hn) (hv _ hk) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₂ : |g r| * |g s| ≤ 1 :=
      (mul_le_mul (hg _ hr) (hg _ hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp only [corr,abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    calc
      _ ≤ (q:ℝ)*1*1*(|plain q r n (m*n)| * |plain q s k (m*k)|) := by gcongr
      _ = _ := by ring
  · simp only [abs_zero,mul_zero,le_refl]
theorem smoothed_bound (hM : 1 ≤ M) (hL : 0 < L)
    (hQ : 1 ≤ Q) (hQN : Q ≤ N) (hQT : 1+log Q ≤ T)
    (hZ : 0 < Z) (hB : ∀ n ∈ B, (n:ℝ) ≤ 2*N)
    (hv : ∀ n ∈ B, |v n| ≤ 1) (hg : ∀ r ∈ S, |g r| ≤ 1)
    (h : ∀ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m ≠ 0 → RowData B S m X Z T) :
    |smoothed B S v g M Q L| ≤ 120*T^4*(M*N)*((L:ℝ)/Z+Q) := by
  have hq₀ := zero_le_one.trans hQ
  have hn₀ := hq₀.trans hQN
  have hm₀ := zero_le_one.trans hM
  have hs : ((dyadicCutoffNatSupport M).card:ℝ) ≤ 5*M := by
    rw [dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*M),hM]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 24*T^4*N*((L:ℝ)/Z+Q))).trans_eq (by ring))
  rw [← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  by_cases hw : scaledDyadicCutoff M m = 0
  · rw [hw,zero_mul,abs_zero]; positivity
  rw [abs_mul,abs_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (scaledDyadicCutoff_le_one _ _)).trans
    ((h m hm hw).failed_bound hL hQ hQN hQT hB hv hg)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {v g : ℕ → ℝ} {Q M P X E : ℝ}
theorem free_mass (hQ : 0 ≤ Q) (hQX : Q ≤ X) (hB : (B.card : ℝ) ≤ X)
    (hS : (S.card : ℝ) ≤ X) (hv : ∀ n ∈ B, |v n| ≤ 1) (hg : ∀ r ∈ S, |g r| ≤ 1)
    (L : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hE : 0 ≤ E)
    (hF : ∀ q ∈ chenOuter Q, ∀ n ∈ B, ∀ r ∈ S, ∀ k ∈ B, ∀ s ∈ S,
      chenFreeGate L r s n k → |F q r s n k| ≤ E) :
    |chenFreeSum B S v g Q L F| ≤ X^6*E := by
  have hx := hQ.trans hQX
  have hq (q : ℕ) (hq : q ∈ chenOuter Q) : 0 < q ∧ (q:ℝ) ≤ X := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact ⟨hl,(Nat.cast_le.mpr hu).trans ((Nat.floor_le hQ).trans hQX)⟩
  have hc := card_scale hx hq
  calc
    _ ≤ ∑ _q ∈ chenOuter Q, ∑ _n ∈ B, ∑ _r ∈ S, ∑ _k ∈ B, ∑ _s ∈ S, X*E := by
      unfold chenFreeSum
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq' => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
      split_ifs with h
      · simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
        have h₁ := (hq _ hq').2
        have h₂ := hv n hn
        have h₃ := hv k hk
        have h₄ := hg r hr
        have h₅ := hg s hs
        have h₆ := hF q hq' n hn r hr k hk s hs h
        calc
          _ ≤ X*(1*1)*(1*1)*E := by gcongr
          _ = _ := by ring
      · rw [abs_zero]; positivity
    _ = ((chenOuter Q).card:ℝ)*(B.card*(S.card*(B.card*(S.card*(X*E))))) := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ X*(X*(X*(X*(X*(X*E))))) := by gcongr
    _ = _ := by ring
theorem finite_total (j : ℕ) :
    ∃ C > (0:ℝ), ∀ {X M P Q : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ},
    0 < M → 0 < P → 0 ≤ Q → Q ≤ X → (B.card:ℝ) ≤ X → (S.card:ℝ) ≤ X →
    (∀ r ∈ S, 0 < r) → (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) → ∀ L : ℕ,
    |chenFreeSum B S v g Q L (plainWave M) - chenFreeEnergy B S v g M Q L P (-2)| ≤
      X^6*(C/P^j) := by
  obtain ⟨C,hC,h⟩ := wave_window j
  refine ⟨C,hC,?_⟩
  intro X M P Q B S v g hM hP hQ hQX hB hS hs hv hg L
  rw [chenFreeEnergy,chenFreeSum_sub]
  refine free_mass hQ hQX hB hS hv hg L _ (by positivity) ?_
  intro q hq n _ r hr k _ s hss hg'
  exact h hM hP (mem_Icc.mp (mem_filter.mp hq).1).1 (hs _ hr) (hs _ hss)
    hg'.2.2.2.1 hg'.2.2.2.2
theorem eventually_finite_total {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ {M Q : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ},
    0 < M → 0 ≤ Q → Q ≤ x → (B.card:ℝ) ≤ 2*x → (S.card:ℝ) ≤ x →
    (∀ r ∈ S, 0 < r) → (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) → ∀ L : ℕ,
    |chenFreeSum B S v g Q L (plainWave M) -
      chenFreeEnergy B S v g M Q L (x^δ) (-2)| ≤ 1/x := by
  let j := ⌈(8:ℝ)/δ⌉₊
  have hj : 8 ≤ δ*(j:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  obtain ⟨C,hC,h⟩ := finite_total j
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64*C)] with x hx hcx
  intro M Q B S v g hM hQ hQx hB hS hs hv hg L
  have hx₀ := zero_lt_one.trans_le hx
  have hx' : x ≤ 2*x := by linarith only [hx]
  have hpow : x^8 ≤ (x^δ)^j := by
    rw [← rpow_natCast _ j,← rpow_mul hx₀.le,← rpow_natCast _ 8]
    exact rpow_le_rpow_of_exponent_le hx (by exact_mod_cast hj)
  refine (h hM (by positivity) hQ (hQx.trans hx') hB (hS.trans hx') hs hv hg L).trans ?_
  calc
    _ ≤ (2*x)^6*(C/x^8) := by gcongr
    _ = (64*C)/x^2 := by field_simp; ring
    _ ≤ x/x^2 := by gcongr
    _ = _ := by field_simp
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem eventually_log_pow_le (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (log x)^A ≤ x^η := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) hη).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hm hx
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul] using hm
theorem eventually_inner_cutoff {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, roughSiftingThreshold (x^2) ≤ x^η := by
  have ht := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually_ge_atTop (2/η)] with x hx h
  change 2/η ≤ log (log x) at h
  have hh := h.trans (log_le_log (log_pos hx) (log_le_log (zero_lt_one.trans hx)
    (show x ≤ x^2 by nlinarith only [hx])))
  have hl := (by positivity : 0 < 2/η).trans_le hh
  have he : roughSiftingThreshold (x^2) = x^((2:ℝ)*(1/log (log (x^2)))) := by
    rw [roughSiftingThreshold, rpow_mul (zero_lt_one.trans hx).le, rpow_two]
  rw [he]
  apply rpow_le_rpow_of_exponent_le hx.le
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hl]
  exact (div_le_iff₀ hη).mp hh |>.trans_eq (mul_comm _ _)
theorem Profile.inner_le_one {t ν L : ℝ} (p : Profile t ν L) : L ≤ 1 := by
  have h := p.inner
  unfold gap slack at h
  linarith only [h,p.lo,p.short,κ_pos]
theorem short_size {x ν : ℝ} {B : Finset ℕ}
    (hB : B ⊆ (fullLevelShortSupport x ν).filter Squarefree) :
    ∀ n ∈ B, 0 < n ∧ (n:ℝ) ≤ 2*x^ν := by
  intro n hn
  obtain ⟨hi,_,hu,_⟩ := mem_filter.mp (mem_filter.mp (hB hn)).1
  exact ⟨(mem_Icc.mp hi).1,hu⟩
theorem Profile.scales {t ν L x : ℝ} (p : Profile t ν L) (hx : 1 < x) :
    1 ≤ x^(ν-pad) ∧ x^(ν-pad) ≤ x^ν ∧ x^ν ≤ x ∧ 1 ≤ x^(1-ν) ∧ x^L ≤ x ∧
    x^(1-ν)*x^ν = x := by
  refine ⟨one_le_rpow hx.le (by linarith only [p.lo,p.short,κ_pos,pad_range.2]),
    rpow_le_rpow_of_exponent_le hx.le (sub_le_self _ pad_range.1.le),?_,
    one_le_rpow hx.le (by linarith only [p.half]),?_,?_⟩
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
      (show ν ≤ 1 by linarith only [p.half])
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le p.inner_le_one
  · rw [← rpow_add (zero_lt_one.trans hx),sub_add_cancel,rpow_one]
theorem eventually_rows {η : ℝ} (hη : 0 < η) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {t ν L : ℝ} {B S : Finset ℕ}, Profile t ν L →
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    ∀ m ∈ dyadicCutoffNatSupport (x^(1-ν)),
      RowData B S m (x^2) ((log x)^A) (4*(log x)^2) := by
  filter_upwards [eventually_ge_atTop (6:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_roughOrdered_integerCutoff A,eventually_inner_cutoff hη,
    eventually_log_pow_le A hη] with x hx hl hcut hi hlog
  intro t ν L B S p hB hS m hm
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hl₀ := log_pos hx₁
  have hx₂ : x ≤ x^2 := by nlinarith only [hx]
  have he : log (x^2) = 2*log x := by rw [log_pow]; norm_num
  obtain ⟨_,_,hnx,hM,hL,hprod⟩ := p.scales hx₁
  have hm' : (m:ℝ) ≤ 4*x^(1-ν) := by
    have hu := (mem_Icc.mp hm).2
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*x^(1-ν))
    exact (Nat.cast_le.mpr hu).trans (hc.le.trans (by linarith only [hM]))
  refine ⟨by linarith only [hx,hx₂],by rw [he]; linarith only [hl],
    by rw [he]; exact le_of_eq (by ring), by rw [he]; nlinarith only [hl],
    ?_,?_,by positivity,?_,?_⟩
  · intro n hn
    rw [Nat.cast_mul]
    have hmn := mul_le_mul hm' (short_size hB n hn).2 (Nat.cast_nonneg _) (by positivity)
    rw [mul_mul_mul_comm, hprod] at hmn
    nlinarith only [hx,hmn]
  · intro r hr
    obtain ⟨hr₀,hrx,hro,hrp⟩ := hS r hr
    exact ⟨hr₀,hrx.trans (hL.trans hx₂),hro,fun a ha => hi.trans (hrp a ha)⟩
  · intro n hn
    obtain ⟨hn₀,hnu⟩ := short_size hB n hn
    have hnc := (mem_filter.mp (mem_filter.mp (hB hn)).1).2.2.2
    have hnr (a : ℕ) (ha : a ∈ n.primeFactors) : roughSiftingThreshold x ≤ (a:ℝ) :=
      roughSiftingThreshold_le_prime_of_coprime_balancedDense hnc (Nat.prime_of_mem_primeFactors ha)
        (Nat.dvd_of_mem_primeFactors ha)
    have hc := rough_n_card (by linarith only [hx] : 2 ≤ x) hl hn₀
      (hnu.trans (mul_le_mul_of_nonneg_left hnx (by norm_num))) hnr
    obtain ⟨_,hpow,_,hiff⟩ := hcut
    exact ⟨hn₀,hc.trans (by nlinarith only [sq_nonneg (log x)]),
      fun a ha => hpow.trans (Nat.cast_le.mpr ((hiff a).mpr (hnr a ha)).le)⟩
  · exact fun r hr a ha => hlog.trans ((hS r hr).2.2.2 a ha)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def fullSpan (N : ℝ) := ⌊2*N⌋₊+1
theorem fullSpan_mem {B : Finset ℕ} {N : ℝ} (hB : ∀ n ∈ B, (n:ℝ) ≤ 2*N) :
    ∀ n ∈ B, n / fullSpan N < 1 := by
  intro n hn
  rw [Nat.div_eq_of_lt (show n < fullSpan N from Nat.lt_succ_of_le (Nat.le_floor (hB n hn)))]
  exact Nat.one_pos
theorem log_outer {x Q : ℝ} (_hx : 1 < x) (hl : 1 ≤ log x)
    (hq : 1 ≤ Q) (hqx : Q ≤ x) : 1+log Q ≤ 2*log x := by
  linarith only [log_le_log (zero_lt_one.trans_le hq) hqx, hl]
theorem overlap_price {x ν : ℝ} (hx : 1 < x) (hN : 1 ≤ x^ν)
    (A : ℕ) (hpow : (log x)^(A+8) ≤ x^pad) :
    120*(4*(log x)^2)^4*x*((fullSpan (x^ν):ℝ)/(log x)^(A+8)+x^(ν-pad))
      ≤ 122880*(x*x^ν)/(log x)^A := by
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hL : (fullSpan (x^ν):ℝ) ≤ 3*x^ν := by
    unfold fullSpan
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*x^ν),hN]
  have hq : x^(ν-pad) ≤ x^ν/(log x)^(A+8) := by
    rw [rpow_sub hx₀]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  calc
    _ ≤ 120*(4*(log x)^2)^4*x*(3*x^ν/(log x)^(A+8)+x^ν/(log x)^(A+8)) := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring
theorem eventually_energy_error {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {t ν L : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ}, Profile t ν L →
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) →
    |bandEnergy B S v g (x^(1-ν)) (x^(ν-pad)) (fullSpan (x^ν)) 1 -
      chenFreeEnergy B S v g (x^(1-ν)) (x^(ν-pad)) (fullSpan (x^ν)) (x^δ) (-2)| ≤
      122881*(x*x^ν)/(log x)^A := by
  filter_upwards [eventually_rows hη (A+8),eventually_finite_total hδ,
    eventually_log_pow_le (A+8) pad_range.1,eventually_log_pow_le A zero_lt_one,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1]
    with x rows trunc hpow hlog hx hl
  intro t ν L B S v g p hB hS hv hg
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  obtain ⟨hQ,hQN,hNx,hM,hL,hprod⟩ := p.scales hx
  have hN := hQ.trans hQN
  have hBx := short_size hB
  have hb (n : ℕ) (hn : n ∈ B) := (hBx n hn).2
  have hSx (r : ℕ) (hr : r ∈ S) : 0 < r ∧ (r:ℝ) ≤ x :=
    ⟨(hS r hr).1,(hS r hr).2.1.trans hL⟩
  have hQT : 1+log (x^(ν-pad)) ≤ 4*(log x)^2 :=
    (log_outer hx hl.le hQ (hQN.trans hNx)).trans (by nlinarith only [hl])
  have ho := smoothed_bound hM (Nat.succ_pos ⌊2*x^ν⌋₊) hQ hQN hQT
    (by positivity : 0 < (log x)^(A+8)) hb hv hg (fun m hm _ => rows p hB hS m hm)
  rw [hprod] at ho
  have hf := trunc (zero_lt_one.trans_le hM) (zero_le_one.trans hQ) (hQN.trans hNx)
    ((card_scale (by positivity) hBx).trans (mul_le_mul_of_nonneg_left hNx (by norm_num)))
    (card_scale hx₀.le hSx) (fun r hr => (hSx r hr).1) hv hg (fullSpan (x^ν))
  have he : 1/x ≤ x*x^ν/(log x)^A := by
    rw [rpow_one] at hlog
    exact (div_le_self zero_le_one hx.le).trans ((one_le_div (by positivity)).mpr
      (hlog.trans (le_mul_of_one_le_right hx₀.le hN)))
  rw [band_split (zero_lt_one.trans_le hM) B S v g _ _ _ (fullSpan_mem hb)
    (fun r hr => ⟨(hS r hr).1,(hS r hr).2.2.1⟩),add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add (ho.trans (overlap_price hx hN A hpow))
    (hf.trans he)).trans_eq (by ring))
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {M P Q : ℝ} {d e q r s n k : ℕ}
theorem shift_window_empty (hM : 0 < M) (h : P*((d.lcm e):ℝ) < M) (a : ℤ) (n k : ℕ) :
    chenShiftWindow M P a d e n k = 0 := by
  have hcut : chenCut M P (d.lcm e) = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hM).mpr h)
  simp [chenShiftWindow,hcut,wPoissonFrequency,dyadicCutoffPoissonRemainder]
theorem shift_window_incompatible (hd : q ∣ d) (he : q ∣ e)
    (h : ¬WCompatible q q n k) (M P : ℝ) (a : ℤ) :
    chenShiftWindow M P a d e n k = 0 := by
  have hh : ¬WCompatible d e n k := by
    intro hw
    apply h
    refine ⟨hw.1.of_dvd_right hd,hw.2.1.of_dvd_right he,?_⟩
    rw [Nat.gcd_self]
    exact hw.2.2.of_dvd (Nat.dvd_gcd hd he)
  simp only [chenShiftWindow,if_neg hh]
theorem outer_empty {x t ν L δ : ℝ} (hx : 1 < x) (p : Profile t ν L)
    (hδ : δ < pad) (hq : q ∈ chenOuter (x^(ν-pad))) (n k : ℕ) :
    chenShiftWindow (x^(1-ν)) (x^δ) (-2) q q n k = 0 := by
  have hx₀ := zero_lt_one.trans hx
  have hq' := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hq).1).2).trans
    (Nat.floor_le (rpow_nonneg hx₀.le (ν-pad)))
  apply shift_window_empty (by positivity)
  rw [Nat.lcm_self]
  refine (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ x^δ)).trans_lt ?_
  rw [← rpow_add hx₀]
  exact rpow_lt_rpow_of_exponent_lt hx (by linarith only [p.half,hδ])
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def splitExponent (ν : ℝ) := (1-2*ν)/2+pad/4
private def aboveSplit (x ν : ℝ) (r : ℕ) := x^(splitExponent ν) < (r:ℝ)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open MeasureTheory
open scoped FourierTransform
variable {M P x ν t L : ℝ} {q r s n k l : ℕ}
theorem pair_compatible (hw : WCompatible q q n k) (hrs : r.Coprime s)
    (hnr : n.Coprime r) (hks : k.Coprime s) :
    WCompatible (q*r) (q*s) n k := by
  refine ⟨hw.1.mul_right hnr,hw.2.1.mul_right hks,?_⟩
  simpa only [Nat.gcd_mul_left,hrs.gcd_eq_one,mul_one,Nat.gcd_self] using
    (show Nat.ModEq (q.gcd q) n k from hw.2.2)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {q r s d e n k l : ℕ} {M P Q : ℝ}
theorem compat_flip (hw : WCompatible d e n k) : WCompatible e d k n := by
  refine ⟨hw.2.1,hw.1,?_⟩
  rw [Nat.gcd_comm]
  exact hw.2.2.symm
theorem window_flip (hd : 0 < d) (he : 0 < e) (M P : ℝ) (a : ℤ) (n k : ℕ) :
    chenShiftWindow M P a d e n k = chenShiftWindow M P a e d k n := by
  by_cases hw : WCompatible d e n k
  · have hw' := compat_flip hw
    obtain ⟨h₁,h₂,_⟩ := productCRTResidue_spec a hw'
    have h := ((productCRTResidue_spec a hw).2.2 _).mp ⟨h₂,h₁⟩
    have hp := wPhase_circle_eq_of_modEq (Nat.lcm_pos hd he) h
    simp only [chenShiftWindow,if_pos hw,if_pos hw',wPoissonFrequency,
      dyadicCutoffPoissonRemainder,Nat.lcm_comm e d,hp]
  · have hw' : ¬WCompatible e d k n := fun h => hw (compat_flip h)
    simp only [chenShiftWindow,if_neg hw,if_neg hw']
private def progressionWindow (M P : ℝ) (d n : ℕ) : ℝ :=
  let H := chenCut M P d
  (∑ h ∈ Icc (-(H:ℤ)) H, dyadicCutoffPoissonRemainder (M/d)
    (((-2*wPhaseInverse n d:ℤ):ℝ)/d) h).re
theorem mixed_window (hq : 0 < q) (hr : 0 < r) (hn : n.Coprime r)
    (M P : ℝ) (k : ℕ) :
    chenShiftWindow M P (-2) (q*r) q n k =
      if WCompatible q q n k then progressionWindow M P (q*r) n else 0 := by
  by_cases hw : WCompatible q q n k
  swap
  · rw [if_neg hw,shift_window_incompatible (dvd_mul_right q r) (dvd_refl q) hw]
  have hc := pair_compatible hw (Nat.coprime_one_right r) hn (Nat.coprime_one_right k)
  rw [mul_one] at hc
  have hqr := Nat.mul_pos hq hr
  let u := -2*wPhaseInverse n (q*r)
  have h₁ : Int.ModEq (q*r:ℕ) (u*n) (-2) := by
    have h := (wPhaseInverse_spec hc.1).mul_left (-2)
    unfold u
    rw [mul_assoc,mul_comm (wPhaseInverse _ _)]
    simpa only [mul_one] using h
  have he := hw.2.2
  rw [Nat.gcd_self] at he
  have h₂ : Int.ModEq q (u*k) (-2) := by
    have hm := (Int.natCast_modEq_iff.mpr he.symm).mul_left u
    exact hm.trans (h₁.of_dvd (by exact_mod_cast dvd_mul_right q r))
  have hm := ((productCRTResidue_spec (-2) hc).2.2 u).mp ⟨h₁,h₂⟩
  have hl : (q*r).lcm q = q*r := Nat.lcm_eq_left (dvd_mul_right _ _)
  rw [hl] at hm
  have hp := wPhase_circle_eq_of_modEq hqr hm.symm
  simp only [chenShiftWindow,if_pos hc,if_pos hw,wPoissonFrequency,
    dyadicCutoffPoissonRemainder,hl,hp,progressionWindow,u]
theorem gate_flip (l r s n k : ℕ) :
    chenFreeGate l r s n k ↔ chenFreeGate l s r k n := by
  unfold chenFreeGate
  rw [eq_comm (a := n/l),Nat.coprime_comm (m := n) (n := k),Nat.coprime_comm (m := r) (n := s)]
  tauto
theorem sum_flip (B S : Finset ℕ) (v g : ℕ → ℝ) (Q : ℝ) (l : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    chenFreeSum B S v g Q l F =
    chenFreeSum B S v g Q l (fun q r s n k => F q s r k n) := by
  unfold chenFreeSum
  refine sum_congr rfl fun q _ => ?_
  let G (n r k s : ℕ) :=
    if chenFreeGate l r s n k then (q:ℝ)*(v n*v k)*(g r*g s)*F q r s n k else 0
  have h := sum_comm (s := B ×ˢ S) (t := B ×ˢ S)
    (f := fun a b => G a.1 a.2 b.1 b.2)
  simp only [sum_product,G] at h
  refine h.trans (sum_congr rfl fun n _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_)
  rw [gate_flip l s r k n,mul_comm (v k),mul_comm (g s)]
private def mixedMass (S : Finset ℕ) (g : ℕ → ℝ) (r k : ℕ) :=
  ∑ s ∈ S, if (r*k).Coprime s then g s/(s:ℝ) else 0
private def mixedAxis (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q P : ℝ) (l : ℕ) :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S,
    if n.Coprime r then
      (q:ℝ)*v n*g r*progressionWindow M P (q*r) n *
        ∑ k ∈ B, if n/l = k/l ∧ n.Coprime k ∧ WCompatible q q n k then
          v k*mixedMass S g r k else 0
    else 0
theorem mixed_factor (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q P : ℝ) (l : ℕ)
    (hS : ∀ r ∈ S, 0 < r) :
    chenFreeSum B S v g Q l (fun q r s n k =>
      1/(s:ℝ)*chenShiftWindow M P (-2) (q*r) q n k) =
    mixedAxis B S v g M Q P l := by
  unfold chenFreeSum mixedAxis
  refine sum_congr rfl fun q hq => sum_congr rfl fun n _ => sum_congr rfl fun r hr => ?_
  by_cases hn : n.Coprime r
  swap
  · simp only [chenFreeGate,hn,false_and,and_false,if_false,sum_const_zero]
  rw [if_pos hn,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mixed_window (mem_Icc.mp (mem_filter.mp hq).1).1 (hS _ hr) hn]
  by_cases h : n/l = k/l ∧ n.Coprime k ∧ WCompatible q q n k
  · rw [if_pos h,if_pos h.2.2,mixedMass,mul_sum,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have hg : chenFreeGate l r s n k ↔ (r*k).Coprime s := by
      rw [chenFreeGate,Nat.coprime_mul_iff_left]
      exact ⟨fun he => ⟨he.2.2.1,he.2.2.2.2⟩,fun he => ⟨h.1,h.2.1,he.1,hn,he.2⟩⟩
    rw [if_congr hg rfl rfl]
    split_ifs <;> ring
  rw [if_neg h,mul_zero]
  refine sum_eq_zero fun s _ => ?_
  split_ifs <;> first | ring1 | unfold chenFreeGate at *; tauto
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def doubleAxis (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q P : ℝ) (l : ℕ) :=
  chenFreeSum B S v g Q l (fun q r s n k =>
    chenShiftWindow M P (-2) (q*r) (q*s) n k)
theorem mixed_flip (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q P : ℝ) (l : ℕ)
    (hS : ∀ r ∈ S, 0 < r) :
    chenFreeSum B S v g Q l (fun q r s n k =>
      1/(r:ℝ)*chenShiftWindow M P (-2) q (q*s) n k) =
      mixedAxis B S v g M Q P l := by
  rw [sum_flip,← mixed_factor B S v g M Q P l hS]
  simp only [chenFreeSum]
  refine sum_congr rfl fun q hq => sum_congr rfl fun n _ => sum_congr rfl fun r hr =>
    sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
  have hp := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [window_flip hp (Nat.mul_pos hp (hS r hr)) M P (-2) k n]
theorem two_terms {x t ν L : ℝ} (hx : 1 < x) (p : Profile t ν L)
    (B S : Finset ℕ) (v g : ℕ → ℝ) (l : ℕ) (hS : ∀ r ∈ S, 0 < r) :
    chenFreeEnergy B S v g (x^(1-ν)) (x^(ν-pad)) l (x^(pad/4)) (-2) =
      doubleAxis B S v g (x^(1-ν)) (x^(ν-pad)) (x^(pad/4)) l -
      2*mixedAxis B S v g (x^(1-ν)) (x^(ν-pad)) (x^(pad/4)) l := by
  have hδ : pad/4 < pad := by linarith only [pad_range.1]
  have hz : chenFreeSum B S v g (x^(ν-pad)) l (fun q r s n k =>
      1/(r:ℝ)*(1/(s:ℝ))*chenShiftWindow (x^(1-ν)) (x^(pad/4)) (-2) q q n k) = 0 := by
    simp only [chenFreeSum]
    refine sum_eq_zero fun q hq => sum_eq_zero fun n _ => sum_eq_zero fun r _ =>
      sum_eq_zero fun k _ => sum_eq_zero fun s _ => ?_
    simp only [outer_empty hx p hδ hq,mul_zero,ite_self]
  rw [chenFreeEnergy_eq,mixed_factor B S v g _ _ _ _ hS,mixed_flip B S v g _ _ _ _ hS,hz,
    doubleAxis]
  ring
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private def DyadCore (η : ℝ) (A : ℕ) : Prop :=
  ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ t ν L : ℝ,
    Profile t ν L → Upper t ν → splitExponent ν < L →
    ∀ (i : ℕ) (B S : Finset ℕ) (v g : ℕ → ℝ),
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    (∀ r ∈ S, aboveSplit x ν r) →
    (∀ r ∈ S, Nat.log 2 r = i) → x^(splitExponent ν) < (S.card:ℝ) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) →
    let M := x^(1-ν)
    let Q := x^(ν-pad)
    let P := x^(pad/4)
    let l := fullSpan (x^ν)
    doubleAxis B S v g M Q P l - 2*mixedAxis B S v g M Q P l ≤ K*(x*x^ν)/(log x)^A
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu H1Transfer
end
end
/- H1MixedContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Mixed
variable {q r s d D n : ℕ} {h k : ℤ} {N : ℝ}
private def span (N : ℝ) := Ioc ⌊N⌋₊ ⌊2*N⌋₊
end Mixed
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
theorem short_in_span {x ν : ℝ} (hx : 0 ≤ x) {B : Finset ℕ}
    (hB : B ⊆ (fullLevelShortSupport x ν).filter Squarefree) : B ⊆ Mixed.span (x^ν) := by
  intro n hn
  obtain ⟨hn',hlo,_,_⟩ := mem_filter.mp (mem_filter.mp (hB hn)).1
  exact mem_Ioc.mpr ⟨(Nat.floor_lt (rpow_nonneg hx _)).mpr hlo,(mem_Icc.mp hn').2⟩
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu
end
end
/- H1LocalEnergy -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem band_dominates {B : Finset ℕ} {L C : ℕ} (hb : ∀ n ∈ B, n/L < C)
    (S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) :
    energy B S v g M Q ≤ (C:ℝ)*bandEnergy B S v g M Q L C := by
  have he (q m : ℕ) : row B S v g q m =
      ∑ c ∈ range C, row B S (chenBlock L c v) g q m := by
    unfold row
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun r _ => by rw [← sum_mul,← sum_mul,chenBlock_sum (hb n hn)]
  unfold bandEnergy energy
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_sum,mul_left_comm (C:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← mul_sum,mul_left_comm (C:ℝ),he]
  apply mul_le_mul_of_nonneg_left _ (scaledDyadicCutoff_nonneg _ _)
  simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq (range C) (fun _ => (1:ℝ)) (fun c => row B S (chenBlock L c v) g q m)
theorem full_energy {B : Finset ℕ} {N : ℝ} (hb : ∀ n ∈ B, (n:ℝ) ≤ 2*N)
    (S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) :
    bandEnergy B S v g M Q (fullSpan N) 1 = energy B S v g M Q := by
  have hr (q m : ℕ) : row B S (chenBlock (fullSpan N) 0 v) g q m = row B S v g q m := by
    refine sum_congr rfl fun n hn => ?_
    have hh := fullSpan_mem hb _ hn
    have hz : n / fullSpan N = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)
    simp only [chenBlock,hz,if_true]
  simp only [bandEnergy,sum_range_one,energy,hr]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1DoubleNarrow -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two
private def fineLen (x ν : ℝ) := ⌊x^(ν-7*pad/8)⌋₊+1
private def fineCount (x : ℝ) := ⌊2*x^(7*pad/8)⌋₊+1
theorem fine_cover {x ν : ℝ} {B : Finset ℕ} (hx : 1 < x)
    (hb : ∀ n ∈ B, (n:ℝ) ≤ 2*x^ν) :
    ∀ n ∈ B, n / fineLen x ν < fineCount x := by
  intro n hn
  have hx₀ := zero_lt_one.trans hx
  have h₁ : x^(ν-7*pad/8) < (fineLen x ν:ℝ) := by
    simpa only [fineLen,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (x^(ν-7*pad/8))
  have h₂ : 2*x^(7*pad/8) < (fineCount x:ℝ) := by
    simpa only [fineCount,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2*x^(7*pad/8))
  rw [Nat.div_lt_iff_lt_mul (show 0 < fineLen x ν from Nat.succ_pos _)]
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine (hb n hn).trans_lt ?_
  rw [show 2*x^ν = 2*x^(7*pad/8)*x^(ν-7*pad/8) by rw [mul_assoc,← rpow_add hx₀]; ring_nf]
  exact mul_lt_mul_of_pos_right h₂ (by positivity : 0 < x^(ν-7*pad/8)) |>.trans
    (mul_lt_mul_of_pos_left h₁ ((by positivity : 0 < 2*x^(7*pad/8)).trans h₂))
theorem fine_size {x ν t L : ℝ} (hx : 1 < x) (p : Profile t ν L) :
    0 < fineLen x ν ∧ (fineLen x ν:ℝ) ≤ 2*x^(ν-7*pad/8) ∧
    (fineCount x:ℝ)*x^(ν-7*pad/8) ≤ 3*x^ν := by
  have hx₀ := zero_lt_one.trans hx
  have hu := one_le_rpow hx.le (show 0 ≤ 7*pad/8 by linarith only [pad_range.1])
  have hd : 1 ≤ x^(ν-7*pad/8) := (p.scales hx).1.trans (rpow_le_rpow_of_exponent_le hx.le
    (by linarith only [pad_range.1]))
  have hc : (fineCount x:ℝ) ≤ 3*x^(7*pad/8) := by
    unfold fineCount
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*x^(7*pad/8)),hu]
  refine ⟨Nat.succ_pos _,?_,(mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x^(ν-7*pad/8))).trans_eq ?_⟩
  · unfold fineLen
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ x^(ν-7*pad/8)),hd]
  · rw [mul_assoc,← rpow_add hx₀]
    ring_nf
theorem fine_overlap_price {x ν : ℝ} (hx : 1 < x) (hN : 1 ≤ x^(ν-7*pad/8))
    (A : ℕ) (hpow : (log x)^(A+8) ≤ x^(pad/8)) :
    120*(4*(log x)^2)^4*x*((fineLen x ν:ℝ)/(log x)^(A+8)+x^(ν-pad))
      ≤ 122880*(x*x^(ν-7*pad/8))/(log x)^A := by
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hL : (fineLen x ν:ℝ) ≤ 3*x^(ν-7*pad/8) := by
    unfold fineLen
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ x^(ν-7*pad/8)),hN]
  have hq : x^(ν-pad) ≤ x^(ν-7*pad/8)/(log x)^(A+8) := by
    rw [show ν-pad = ν-7*pad/8-pad/8 by ring,rpow_sub hx₀]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  calc
    _ ≤ 120*(4*(log x)^2)^4*x*(3*x^(ν-7*pad/8)/(log x)^(A+8)+x^(ν-7*pad/8)/(log x)^(A+8)) := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring
theorem eventually_fine_error {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {t ν L : ℝ} {B S : Finset ℕ} {v g : ℕ → ℝ}, Profile t ν L →
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) →
    |bandEnergy B S v g (x^(1-ν)) (x^(ν-pad)) (fineLen x ν) (fineCount x) -
      chenFreeEnergy B S v g (x^(1-ν)) (x^(ν-pad)) (fineLen x ν) (x^δ) (-2)| ≤
      122881*(x*x^(ν-7*pad/8))/(log x)^A := by
  filter_upwards [eventually_rows hη (A+8),eventually_finite_total hδ,
    eventually_log_pow_le (A+8) (show 0 < pad/8 by linarith only [pad_range.1]),eventually_log_pow_le A zero_lt_one,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1]
    with x rows trunc hpow hlog hx hl
  intro t ν L B S v g p hB hS hv hg
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  obtain ⟨hQ,hQN,hNx,hM,hL,hprod⟩ := p.scales hx
  have hN : 1 ≤ x^(ν-7*pad/8) := hQ.trans (rpow_le_rpow_of_exponent_le hx.le
    (by linarith only [pad_range.1]))
  have hBx := short_size hB
  have hb (n : ℕ) (hn : n ∈ B) := (hBx n hn).2
  have hSx (r : ℕ) (hr : r ∈ S) : 0 < r ∧ (r:ℝ) ≤ x :=
    ⟨(hS r hr).1,(hS r hr).2.1.trans hL⟩
  have hQT : 1+log (x^(ν-pad)) ≤ 4*(log x)^2 :=
    (log_outer hx hl.le hQ (hQN.trans hNx)).trans (by nlinarith only [hl])
  have ho := smoothed_bound hM (Nat.succ_pos ⌊x^(ν-7*pad/8)⌋₊) hQ hQN hQT
    (by positivity : 0 < (log x)^(A+8)) hb hv hg (fun m hm _ => rows p hB hS m hm)
  rw [hprod] at ho
  have hf := trunc (zero_lt_one.trans_le hM) (zero_le_one.trans hQ) (hQN.trans hNx)
    ((card_scale (by positivity) hBx).trans (mul_le_mul_of_nonneg_left hNx (by norm_num)))
    (card_scale hx₀.le hSx) (fun r hr => (hSx r hr).1) hv hg (fineLen x ν)
  have he : 1/x ≤ x*x^(ν-7*pad/8)/(log x)^A := by
    rw [rpow_one] at hlog
    exact (div_le_self zero_le_one hx.le).trans ((one_le_div (by positivity)).mpr
      (hlog.trans (le_mul_of_one_le_right hx₀.le hN)))
  rw [band_split (zero_lt_one.trans_le hM) B S v g _ _ _ (fine_cover hx hb)
    (fun r hr => ⟨(hS r hr).1,(hS r hr).2.2.1⟩),add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add (ho.trans (fine_overlap_price hx hN A hpow))
    (hf.trans he)).trans_eq (by ring))
private def FineCore (η : ℝ) (A : ℕ) : Prop :=
  ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ t ν L : ℝ,
    Profile t ν L → Upper t ν → splitExponent ν < L →
    ∀ (i : ℕ) (B S : Finset ℕ) (v g : ℕ → ℝ),
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    (∀ r ∈ S, aboveSplit x ν r) →
    (∀ r ∈ S, Nat.log 2 r = i) → x^(splitExponent ν) < (S.card:ℝ) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) →
    doubleAxis B S v g (x^(1-ν)) (x^(ν-pad)) (x^(pad/4)) (fineLen x ν) ≤
      K*(x*x^(ν-7*pad/8))/(log x)^A
theorem dyad_of_fine {η : ℝ} (hη : 0 < η) {A : ℕ} (hd : FineCore η A) (hMixed : ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ {t ν L : ℝ} {i : ℕ} {B S : Finset ℕ} {v g : ℕ → ℝ},
    Profile t ν L → B ⊆ Mixed.span (x^ν) →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L) → (∀ r ∈ S, Nat.log 2 r = i) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) → ∀ l : ℕ, 0 < l → (l:ℝ) ≤ 2*x^(ν-7*pad/8) →
    |mixedAxis B S v g (x^(1-ν)) (x^(ν-pad)) (x^(pad/4)) l| ≤ K*(x*x^(ν-7*pad/8))/(log x)^A) : DyadCore η A := by
  obtain ⟨K,hK,h⟩ := hd
  obtain ⟨D,hD,hm⟩ := hMixed
  have hδ : 0 < pad/4 := by linarith only [pad_range.1]
  let J := 122881+K+2*D
  have hj : 0 < J := by unfold J; positivity
  refine ⟨3*J+122881,by positivity,?_⟩
  filter_upwards [h,hm,eventually_fine_error hη hδ A,eventually_energy_error hη hδ A,
    eventually_gt_atTop (1:ℝ)] with x h hm he hf hx
  intro t ν L p hu hlt i B S v g hB hS hsp hi hcard hv hg M Q P l
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hb (n : ℕ) (hn : n ∈ B) := (short_size hB n hn).2
  have hs (r : ℕ) (hr : r ∈ S) := (hS r hr).1
  obtain ⟨hl₀,hlN,hsize⟩ := fine_size hx p
  have hh := h t ν L p hu hlt i B S v g hB hS hsp hi hcard hv hg
  have hmix := hm p (short_in_span hx₀.le hB) (fun r hr => ⟨hs r hr,(hS r hr).2.1⟩) hi hv hg
    (fineLen x ν) hl₀ hlN
  have he' := (abs_le.mp (he p hB hS hv hg)).2
  rw [two_terms hx p B S v g _ hs] at he'
  have hloc : bandEnergy B S v g M Q (fineLen x ν) (fineCount x) ≤
      J*(x*x^(ν-7*pad/8))/(log x)^A := by
    have heq := sub_le_sub hh (mul_le_mul_of_nonneg_left (abs_le.mp hmix).1
      (show (0:ℝ) ≤ 2 by norm_num))
    exact (sub_le_iff_le_add.mp he').trans ((add_le_add le_rfl heq).trans_eq (by unfold J; ring))
  have htot : energy B S v g M Q ≤ (3*J)*(x*x^ν)/(log x)^A := by
    refine (band_dominates (fine_cover hx hb) S v g M Q).trans
      ((mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg _)).trans ?_)
    calc
      _ = J*x*((fineCount x:ℝ)*x^(ν-7*pad/8))/(log x)^A := by ring
      _ ≤ J*x*(3*x^ν)/(log x)^A := by gcongr
      _ = _ := by ring
  have hfull := (abs_sub_comm _ _).trans_le (hf p hB hS hv hg)
  rw [two_terms hx p B S v g _ hs,full_energy hb] at hfull
  exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hfull)).trans
    ((add_le_add le_rfl htot).trans_eq (by ring))
end H1Tail.Flow.PrimeBox.Two
end
end
open Filter Finset Real H1Tail H1Tail.TypeIII H1LowTail H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform
namespace TailBalancedDense
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem printed_prime_product (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  refine prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter]
  tauto

private theorem copied_product (x : ℝ) :
    roughSiftingPrimeProduct (roughSiftingThreshold x) = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  P := by
  rw [printed_prime_product]
  rfl

private theorem printed_short (x v : ℝ) : fullLevelShortSupport x v = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  J := by
  ext n
  simp only [fullLevelShortSupport,copied_product,mem_filter]


private theorem printed_row (U B : Finset ℕ) (h g : ℕ → ℝ) (q m : ℕ) :
    row B (oddPart U) h g q m =
      ∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then plain q r n (m*n) else 0) := by
  unfold row oddPart
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have hOdd : (2:ℕ).Coprime r ↔ r.Coprime 2 := Nat.coprime_comm
  by_cases hr : r.Coprime 2
  · simp only [if_pos hr,if_pos (hOdd.mpr hr)]
  · simp only [if_neg hr,if_neg (fun h => hr (hOdd.mp h)),mul_zero]

private theorem printed_outer (Q : ℝ) :
    chenOuter Q = (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => q.Coprime 2) := by
  unfold chenOuter
  exact filter_congr fun q _ => Nat.coprime_comm


private theorem pad_exact : pad = (1:ℝ)/2000000000 := by norm_num [pad,gap,slack,κ]
private theorem gap_exact : gap = (1:ℝ)/2000000/500 := by norm_num [gap,slack,κ]
private theorem cutoff_exact : pad/4 = (1:ℝ)/8000000000 := by rw [pad_exact]; ring
private theorem fine_exact : 7*pad/8 = (7:ℝ)/16000000000 := by rw [pad_exact]; ring
private theorem cutoff_ratio : ((1:ℝ)/2000000000)/4 = (1:ℝ)/8000000000 := by norm_num
private theorem fine_ratio : 7*((1:ℝ)/2000000000)/8 = (7:ℝ)/16000000000 := by norm_num

private theorem show_residue (d e n k : ℕ)
    (h : n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k) :
    Int.ModEq d (productCRTResidue d e n k (-2)*n) (-2) ∧
      Int.ModEq e (productCRTResidue d e n k (-2)*k) (-2) :=
  ⟨(productCRTResidue_spec (-2) h).1,(productCRTResidue_spec (-2) h).2.1⟩

private theorem window_explicit (M Z : ℝ) (d e n k : ℕ) :
    chenShiftWindow M Z (-2) d e n k =
      let b : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
      let R (d e n k:ℕ) : Prop := n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
      let c (d e n k:ℕ) := productCRTResidue d e n k (-2)
      if R d e n k then
   let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
   (∑ a∈Icc (-H) H,if a=0 then 0 else
     (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
       fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
   else 0 := by
  have hb : (⇑dyadicCutoffSchwartz : ℝ→ℂ) =
      fun y => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) y : ℂ) := by
    funext y
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  dsimp only
  by_cases hh : n.Coprime d ∧ k.Coprime e ∧ Nat.ModEq (d.gcd e) n k
  · simp only [chenShiftWindow,chenCut,wPoissonFrequency,WCompatible,if_pos hh,
      dyadicCutoffPoissonRemainder,SchwartzMap.fourier_coe,hb]
  · have hCompat : ¬ WCompatible d e n k := hh
    rw [chenShiftWindow,if_neg hCompat,if_neg hh]

private theorem printed_dense_support (x v : ℝ) : (fullLevelShortSupport x v).filter Squarefree =
      (let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  J) := by
  ext n
  simp only [printed_short,mem_filter,and_assoc]

end TailBalancedDense
namespace DenseEnergyExplicitA3

def H1 : Prop :=
  ∀ᶠ x:ℝ in atTop,18≤x∧4096≤x^(1/32000000000:ℝ)∧
  1+log (x^8)≤x^(1/32000000000:ℝ)∧
  ∀ n:ℕ,0<n→(n:ℝ)≤x^2→(n.divisors.card:ℝ)≤x^(1/32000000000:ℝ)

def H2 : Prop :=
  ∀ A:ℕ,∃ K>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ)(i:ℕ),
  (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,Nat.log 2 r=i)→(∀ r∈U,|g r|≤1)→
  let M:=x^(1-v);let Q:=x^(v-1/2000000000);let Z:=x^(1/8000000000:ℝ);
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→
  Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let F(d e n k:ℕ):ℝ:=if R d e n k then
  let D:ℝ:=d.lcm e;let H:ℤ:=(⌊Z*D/M⌋₊:ℕ);
  (∑ a∈Icc (-H) H,if a=0 then 0 else
  (M/D:ℝ) • (𝓕 (fun y:ℝ=>(b y:ℂ))) (M/D*a)*
  fourier a ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)).re
  else 0;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ)(l:ℕ),B⊆Ioc ⌊x^v⌋₊ ⌊2*x^v⌋₊→(∀ n∈B,|h n|≤1)→0<l→(l:ℝ)≤2*x^(v-7/16000000000)→
  |∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),∑ n∈B,∑ r∈U,∑ k∈B,∑ s∈U,
  if n/l=k/l∧n.Coprime k∧r.Coprime s∧n.Coprime r∧k.Coprime s then
  (q:ℝ)*(h n*h k)*(g r*g s)*1/(s:ℝ)*F (q*r) q n k else 0|≤K*x*x^(v-7/16000000000)/(log x)^A

section


theorem main : H1 → H2 → (
  (let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  ∀ e>(0:ℝ),∀ k:ℕ,∃ V≥(0:ℝ),∃ W>(0:ℝ),∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)),
  let Q:=T.image Prod.fst
  let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
  4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→ (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→ (∀ q:Q,let u:=q.val.1;let s:=q.val.2
   1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
   ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→ (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→∀ g:(ℕ×ℕ)×ℤ→ℂ, ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)*
    if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤
    V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*(W*D*E))→ ∀ η>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→ 4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→ ∀ (U:Finset ℕ)(g:ℕ→ℝ),∀ i:ℕ, (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,|g r|≤1)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→ (∀ r∈U,r.Coprime 2∧g r≠0)→ (∀ r∈U,Nat.log 2 r=i)→x^e<(U.card:ℝ)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^A) := by
  intro hCosts hMixed weighted η hη A
  let hInput : TailBalancedFineLibrary.TailBalancedFine.Inputs := ⟨weighted,hCosts⟩
  have hFine := TailBalancedFineLibrary.TailBalancedFine.checked hInput
  have hFine' : FineCore η A := by
    obtain ⟨K,hK,hFine⟩ := hFine η hη A
    refine ⟨K,hK,hFine.mono ?_⟩
    intro x hFine
    intro t v L hProf hUpper hLt i B U h g hB hU hLarge hDyad hCard hh hg
    have hSize (r : ℕ) (hr : r∈U) : 0<r ∧ (r:ℝ)≤x^L := ⟨(hU r hr).1,(hU r hr).2.1⟩
    have hRough (r : ℕ) (hr : r∈U) := (hU r hr).2.2.2
    have hOdd (r : ℕ) (hr : r∈U) := Nat.coprime_comm.mp (hU r hr).2.2.1
    have hB' := hB
    rw [TailBalancedDense.printed_dense_support] at hB'
    have hLarge' (r : ℕ) (hr : r∈U) : x^((1-2*v)/2+1/8000000000)<(r:ℝ) := by
      simpa only [aboveSplit,splitExponent,TailBalancedDense.cutoff_exact] using hLarge r hr
    have hCard' : x^((1-2*v)/2+1/8000000000)<(U.card:ℝ) := by
      simpa only [splitExponent,TailBalancedDense.cutoff_exact] using hCard
    have hb := hFine t v L hProf.lo hProf.hi hProf.short hProf.pos
      (by simpa only [TailBalancedDense.gap_exact,κ] using hProf.inner) hProf.half hUpper.1
      (by simpa only [width,TailBalancedDense.gap_exact] using hUpper.2) U g i
      hSize hg hRough hLarge' hOdd hDyad hCard'
      (fun d e n k => productCRTResidue d e n k (-2)) TailBalancedDense.show_residue B h hB' hh
    simpa only [doubleAxis,chenFreeSum,chenFreeGate,TailBalancedDense.window_explicit,
      TailBalancedDense.printed_outer,fineLen,TailBalancedDense.fine_exact,
      TailBalancedDense.pad_exact,TailBalancedDense.cutoff_exact,TailBalancedDense.fine_ratio,
      TailBalancedDense.cutoff_ratio,mul_assoc] using hb
  have hMixed' : (∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ {t ν L : ℝ} {i : ℕ} {B S : Finset ℕ} {v g : ℕ → ℝ},
    Profile t ν L → B ⊆ Mixed.span (x^ν) →
    (∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ x^L) → (∀ r ∈ S, Nat.log 2 r = i) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) → ∀ l : ℕ, 0 < l → (l:ℝ) ≤ 2*x^(ν-7*pad/8) →
    |mixedAxis B S v g (x^(1-ν)) (x^(ν-pad)) (x^(pad/4)) l| ≤ K*(x*x^(ν-7*pad/8))/(log x)^A) := by
    obtain ⟨D,hD,hMixed⟩ := hMixed A
    refine ⟨D,hD,hMixed.mono ?_⟩
    intro x hMixed t v L i B U h g p hB hU hDyad hh hg l hl hlN
    have hm := hMixed t v L p.lo p.hi p.short p.pos
      (by simpa only [TailBalancedDense.gap_exact,κ] using p.inner) p.half U g i hU hDyad hg
      (fun d e n k => productCRTResidue d e n k (-2)) TailBalancedDense.show_residue B h l hB hh hl
      (by simpa only [TailBalancedDense.fine_exact] using hlN)
    rw [← mixed_factor B U h g _ _ _ _ (fun r hr => (hU r hr).1)]
    simp only [chenFreeSum,chenFreeGate,TailBalancedDense.window_explicit,
      TailBalancedDense.printed_outer,TailBalancedDense.fine_exact,TailBalancedDense.pad_exact,
      TailBalancedDense.cutoff_exact,TailBalancedDense.fine_ratio,TailBalancedDense.cutoff_ratio]
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_assoc] using hm
  obtain ⟨K,hK,hDyad⟩ := dyad_of_fine hη hFine' hMixed'
  have hδ : 0<pad/4 := by rw [TailBalancedDense.cutoff_exact]; norm_num
  refine ⟨K+122881,by positivity,?_⟩
  filter_upwards [hDyad,eventually_energy_error hη hδ A,eventually_gt_atTop (1:ℝ)] with x hDyad he hx
  dsimp only
  intro t v L ht ht' htv hL hLex hv hLow hWidth U g i hU hg hRough hLarge hOdd hi hCard B h hB hh
  have hProfile : Profile t v L := ⟨ht,ht',htv,hv,hL,by simpa only [TailBalancedDense.gap_exact,κ] using hLex⟩
  have hUpper : Upper t v := ⟨hLow,by simpa only [width,TailBalancedDense.gap_exact] using hWidth⟩
  have hB' : B⊆(fullLevelShortSupport x v).filter Squarefree := by
    simpa only [TailBalancedDense.printed_dense_support] using hB
  have hShort (n : ℕ) (hn : n∈B) := (short_size hB' n hn).2
  have hU' (r : ℕ) (hr : r∈U) :
      0<r ∧ (r:ℝ)≤x^L ∧ (2:ℕ).Coprime r ∧ ∀ p∈r.primeFactors,x^η≤(p:ℝ) :=
    ⟨(hU r hr).1,(hU r hr).2,Nat.coprime_comm.mp (hOdd r hr).1,hRough r (hOdd r hr).2⟩
  have hLarge' (r : ℕ) (hr : r∈U) : aboveSplit x v r := by
    simpa only [aboveSplit,splitExponent,TailBalancedDense.cutoff_exact] using hLarge r hr
  have hCard' : x^(splitExponent v)<(U.card:ℝ) := by
    simpa only [splitExponent,TailBalancedDense.cutoff_exact] using hCard
  have hL' : splitExponent v<L := (rpow_lt_rpow_left_iff hx).mp
    (hCard'.trans_le (card_scale (by positivity) hU))
  have hm := hDyad t v L hProfile hUpper hL' i B U h g hB' hU' hLarge' hi hCard' hh hg
  have hErr := (le_abs_self _).trans (he hProfile hB' hU' hh hg)
  rw [two_terms hx hProfile B U h g _ (fun r hr => (hU r hr).1),full_energy hShort] at hErr
  have hEnergy : energy B U h g (x^(1-v)) (x^(v-pad))≤(K+122881)*(x*x^v)/(log x)^A := by
    exact (sub_le_iff_le_add.mp hErr).trans ((add_le_add le_rfl hm).trans_eq (by ring))
  have hFilter : oddPart U = U := filter_eq_self.mpr fun r hr => Nat.coprime_comm.mp (hOdd r hr).1
  rw [← hFilter] at hEnergy
  simpa only [energy,TailBalancedDense.printed_outer,TailBalancedDense.printed_row,dyadicCutoffNatSupport,
    scaledDyadicCutoff,dyadicCutoff,dyadicBump,plain,hit,one_div,TailBalancedDense.pad_exact,mul_assoc] using hEnergy
end
end DenseEnergyExplicitA3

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

section
open Finset Filter Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.zeta

/- Actual old #205.H2. The translated reciprocal-row bound is its original first argument. -/
theorem denseEnergyA3 (hInterval : ∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
  ‖∑ i∈Finset.Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
    if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*Real.sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ)) :
  (let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  ∀ e>(0:ℝ),∀ k:ℕ,∃ V≥(0:ℝ),∃ W>(0:ℝ),∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)),
  let Q:=T.image Prod.fst
  let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
  4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→ (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→ (∀ q:Q,let u:=q.val.1;let s:=q.val.2
   1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
   ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→ (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→∀ g:(ℕ×ℕ)×ℤ→ℂ, ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)*
    if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤
    V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*(W*D*E))→ ∀ η>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→ 4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→ ∀ (U:Finset ℕ)(g:ℕ→ℝ),∀ i:ℕ, (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,|g r|≤1)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→ (∀ r∈U,r.Coprime 2∧g r≠0)→ (∀ r∈U,Nat.log 2 r=i)→x^e<(U.card:ℝ)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^A := by
  exact DenseEnergyExplicitA3.main
    TailBalancedFineUnits.checkedA3 (H1MixedFourierLeaf.TailMixedProof.TailBalancedMixed.checkedA3 hInterval)

end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hInterval hRows
  exact denseEnergyA3 hInterval (InversePhase.estimate_of_uniform hRows)
