import OMAReductions.R_mo_515583_R1_H4_R1
/-
eth: a Lean 4 formalization of "A 2^o(n) Time Algorithm for 3-SAT"
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

The comments of the Lean files and the documents of this product quote statements and sentences of the paper named
above, which lies in this folder as paper.pdf. The paper is included under the Apache License, Version 2.0.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set, fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 mhuisi). None of these dependencies is included in this product.

Adapted for mo-515583 by consolidating the necessary declarations and adjusting Lean proofs.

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
noncomputable section
-- AppHalfPiecesStatement
section
namespace AppHalfPieces
open Finset MvPolynomial
def binom (k j : ℤ) : ℤ := if 0 ≤ j then Ring.choose k j.toNat else 0
abbrev Ptn : Type := Multiset ℕ+
def wt (μ : Ptn) : ℕ := (μ.map fun k : ℕ+ => (k : ℕ)).sum
def ptns (E : ℕ) : Finset Ptn := (univ : Finset (Nat.Partition E)).image fun q => q.parts.map Nat.toPNat'
def ptnsZ (E : ℤ) : Finset Ptn := if 0 ≤ E then ptns E.toNat else ∅
abbrev V : Type := MvPolynomial ℕ+ ℚ
noncomputable def tpow (μ : Ptn) : V := monomial (Multiset.toFinsupp μ) 1
noncomputable def coef (μ : Ptn) (f : V) : ℚ := coeff (Multiset.toFinsupp μ) f
noncomputable def VE (E : ℤ) : Submodule ℚ V :=
  if 0 ≤ E then weightedHomogeneousSubmodule ℚ (fun k : ℕ+ => (k : ℕ)) E.toNat else ⊥
def pn (k : ℤ) : ℕ+ := k.natAbs.toPNat'
noncomputable def nabla (k : ℤ) (f : V) : V :=
  if k < 0 then X (pn k) * f else if 0 < k then (k : ℚ) • pderiv (pn k) f else 0
def Choices (μ : List ℕ+) (r : ℤ) : Set (List ℤ) := {ks | ks.length = μ.length ∧ (∀ k ∈ ks, k ≠ 0) ∧ ks.sum = -r}
noncomputable def term (μ : List ℕ+) (ks : List ℤ) (f : V) : V :=
  (((List.zipWith (fun (m : ℕ+) (k : ℤ) => binom (-k - 1) ((m : ℤ) - 1)) μ ks).prod : ℤ) : ℚ) •
    (ks.filter (· < 0)).foldr nabla ((ks.filter (0 < ·)).foldr nabla f)
noncomputable def opMon (μ : List ℕ+) (r : ℤ) (f : V) : V := ∑ᶠ ks ∈ Choices μ r, term μ ks f
noncomputable def op (a : V) (r : ℤ) (f : V) : V := ∑ m ∈ a.support, coeff m a • opMon (Finsupp.toMultiset m).toList r f
structure OpFacts : Prop where
  finite : ∀ (μ : List ℕ+) (r : ℤ) (f : V), {ks ∈ Choices μ r | term μ ks f ≠ 0}.Finite
  perm : ∀ (μ μ' : List ℕ+) (r : ℤ) (f : V), μ.Perm μ' → opMon μ r f = opMon μ' r f
  mono : ∀ (μ : List ℕ+) (r : ℤ) (f : V), op (tpow (μ : Multiset ℕ+)) r f = opMon μ r f
  add_right : ∀ (a : V) (r : ℤ) (f f' : V), op a r (f + f') = op a r f + op a r f'
  smul_right : ∀ (a : V) (r : ℤ) (q : ℚ) (f : V), op a r (q • f) = q • op a r f
  add_left : ∀ (a a' : V) (r : ℤ) (f : V), op (a + a') r f = op a r f + op a' r f
  smul_left : ∀ (a : V) (r : ℤ) (q : ℚ) (f : V), op (q • a) r f = q • op a r f
def IsInt (f : V) : Prop := ∀ m, ∃ z : ℤ, coeff m f = z
structure O1 : Prop where
  maps : ∀ (a : V) (r E : ℤ) (f : V), f ∈ VE E → op a r f ∈ VE (E + r)
  zero : ∀ (a : V) (r E : ℤ) (f : V), f ∈ VE E → E + r < 0 → op a r f = 0
  int : ∀ (a : V) (r : ℤ) (f : V), IsInt a → IsInt f → IsInt (op a r f)
  one : ∀ (r : ℤ) (f : V), op 1 r f = if r = 0 then f else 0
noncomputable def pairing (h : ℕ) (a b : V) : ℚ := coeff 0 (op a (-(h : ℤ)) b)
noncomputable def part (h' : ℕ) (a : V) : V := weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) h' a
def WtLe (h : ℕ) (a : V) : Prop := a = ∑ h' ∈ range (h + 1), part h' a
noncomputable def angle (h i : ℕ) (a : V) : V := ∑ h' ∈ range (h + 1), ((h' + h).choose i : ℚ) • part h' a
noncomputable def Q (h : ℕ) (s : ℤ) (a b f : V) : V :=
  ∑ i ∈ range (2 * h + 1), (-1 : ℚ) ^ i • op (angle h i a) (s - h + i) (op b (h - s - i) f)
noncomputable def Q' (h : ℕ) (s : ℤ) (a b f : V) : V :=
  ∑ i ∈ range (2 * h + 1), (-1 : ℚ) ^ i • op b (h - s - i) (op (angle h i a) (s - h + i) f)
structure LemmaQ : Prop where
  a : ∀ (h : ℕ) (a b : V), 1 ≤ h → b ∈ VE h → WtLe h a → ∀ (E : ℕ) (f : V), f ∈ VE E → ∀ s : ℤ, Q h s a b f = Q' h s a b f
  b : ∀ (h : ℕ) (a b : V), 1 ≤ h → b ∈ VE h → WtLe h a → ∀ (E : ℕ) (f : V), f ∈ VE E → ∀ s : ℤ, (E : ℤ) + h < |s| → Q h s a b f = 0
  c : ∀ (h : ℕ) (a b : V), 1 ≤ h → b ∈ VE h → WtLe h a → ∀ (E : ℕ) (f : V), f ∈ VE E →
    ∑ s ∈ Icc (-((E : ℤ) + h)) ((E : ℤ) + h), Q h s a b f = pairing h a b • f
end AppHalfPieces
end
-- ClauseBound.Boson.Defs
section
namespace ClauseBound.Boson
open Finset
abbrev Ker : Type := Multiset ℕ → Multiset ℕ → ℤ
def bet (n : ℕ) (r : ℤ) : ℤ := if r = 0 then 0 else Ring.choose (r - 1) (n - 1)
def cre (l : ℕ) (K : Ker) : Ker := fun π σ => if l ∈ π then K (π.erase l) σ else 0
def ann (K : Ker) (k : ℕ) : Ker := fun π σ => k * σ.count k * K π (σ.erase k)
def nop (n : ℕ) (F : ℤ → Ker) (r : ℤ) : Ker := fun π σ =>
  ∑ l ∈ π.toFinset, bet n l * cre l (F (r - l)) π σ + ∑ k ∈ σ.toFinset, bet n (-(k : ℤ)) * ann (F (r + k)) k π σ
def one : Ker := fun π σ => if π = σ then 1 else 0
def op : List ℕ → ℤ → Ker
  | [], r => if r = 0 then one else 0
  | n :: a, r => nop n (op a) r
def P (m : ℕ) : Finset (Multiset ℕ) := (univ : Finset (Nat.Partition m)).image fun q => q.parts
def Pz (m : ℤ) : Finset (Multiset ℕ) := if 0 ≤ m then P m.toNat else ∅
def mul2 (a : List ℕ) (r : ℤ) (b : List ℕ) (r' : ℤ) : Ker := fun π σ => ∑ τ ∈ Pz (σ.sum + r'), op a r π τ * op b r' τ σ
def Gam (j n : ℕ) : ℤ := n * Ring.choose (-(n : ℤ) - 1) (j - 1)
def Pos (a : List ℕ) : Prop := ∀ n ∈ a, 1 ≤ n
end ClauseBound.Boson
end
-- ClauseBound.Boson.Defs2
section
namespace ClauseBound.Boson
open Finset
abbrev FA : Type := List (ℤ × List ℕ)
def Qk (A : FA) (b : List ℕ) (s : ℤ) : Ker := fun π σ =>
  ∑ i ∈ range (2 * b.sum + 1), (-1) ^ i *
    (A.map fun c => c.1 * ((c.2.sum + b.sum).choose i : ℤ) * mul2 c.2 (s - b.sum + i) b (b.sum - s - i) π σ).sum
def Qk' (A : FA) (b : List ℕ) (s : ℤ) : Ker := fun π σ =>
  ∑ i ∈ range (2 * b.sum + 1), (-1) ^ i *
    (A.map fun c => c.1 * ((c.2.sum + b.sum).choose i : ℤ) * mul2 b (b.sum - s - i) c.2 (s - b.sum + i) π σ).sum
def FA.Ok (A : FA) (h : ℕ) : Prop := ∀ c ∈ A, Pos c.2 ∧ c.2.sum ≤ h
end ClauseBound.Boson
end
-- GeneralPieces.Ring.Defs
section
namespace GeneralPieces
open AppHalfPieces
def toN (μ : Ptn) : Multiset ℕ := μ.map fun k : ℕ+ => (k : ℕ)
def toL (a : List ℕ+) : List ℕ := a.map fun k : ℕ+ => (k : ℕ)
def StBridge : Prop := ∀ (a : List ℕ+) (r : ℤ) (π σ : Ptn), coef π (opMon a r (tpow σ)) = (ClauseBound.Boson.op (toL a) r (toN π) (toN σ) : ℚ)
end GeneralPieces
end
-- ClauseBound.Boson.Basic
section
namespace ClauseBound.Boson
open Finset
namespace Basic
theorem nop_ne_zero {n : ℕ} {F : ℤ → Ker} {r : ℤ} {π σ : Multiset ℕ} (h : nop n F r π σ ≠ 0) :
    (∃ l ∈ π, F (r - l) (π.erase l) σ ≠ 0) ∨ ∃ k ∈ σ, F (r + k) π (σ.erase k) ≠ 0 := by
  by_contra hcon
  rw [not_or] at hcon
  have h1 : ∀ l ∈ π, F (r - l) (π.erase l) σ = 0 := fun l hl => by
    by_contra h0
    exact hcon.1 ⟨l, hl, h0⟩
  have h2 : ∀ k ∈ σ, F (r + k) π (σ.erase k) = 0 := fun k hk => by
    by_contra h0
    exact hcon.2 ⟨k, hk, h0⟩
  apply h
  unfold nop
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro k hk
    simp [ann, h2 k (Multiset.mem_toFinset.1 hk)]
  · intro l hl
    have hl' := Multiset.mem_toFinset.1 hl
    simp [cre, hl', h1 l hl']
theorem sum_erase_cast {π : Multiset ℕ} {l : ℕ} (h : l ∈ π) : ((π.erase l).sum : ℤ) = π.sum - l := by
  have := Multiset.sum_erase h
  omega
end Basic
open Basic
theorem mem_P {m : ℕ} {τ : Multiset ℕ} : τ ∈ P m ↔ τ.sum = m ∧ 0 ∉ τ := by
  unfold P
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, -, rfl⟩
    exact ⟨q.parts_sum, fun h => lt_irrefl 0 (q.parts_pos h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨τ, fun {i} hi => Nat.pos_of_ne_zero fun h0 => h2 (h0 ▸ hi), h1⟩, Finset.mem_univ _, rfl⟩
theorem mem_Pz {m : ℤ} {τ : Multiset ℕ} : τ ∈ Pz m ↔ (τ.sum : ℤ) = m ∧ 0 ∉ τ := by
  unfold Pz
  split_ifs with h
  · rw [mem_P]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  · constructor
    · intro h0
      simp at h0
    · rintro ⟨h1, -⟩
      omega
theorem op_grade {a : List ℕ} {r : ℤ} {π σ : Multiset ℕ} (h : op a r π σ ≠ 0) : (π.sum : ℤ) = σ.sum + r := by
  induction a generalizing r π σ with
  | nil =>
    unfold op at h
    split_ifs at h with h0
    · unfold one at h
      split_ifs at h with h1
      · rw [h0, h1, add_zero]
      · exact absurd rfl h
    · exact absurd rfl h
  | cons n a ih =>
    rcases nop_ne_zero (show nop n (op a) r π σ ≠ 0 from h) with ⟨l, hl, h1⟩ | ⟨k, hk, h1⟩
    · have := ih h1
      rw [sum_erase_cast hl] at this
      omega
    · have := ih h1
      rw [sum_erase_cast hk] at this
      omega
theorem nop_eq_sum (n : ℕ) (F : ℤ → Ker) (r : ℤ) (π σ : Multiset ℕ) {S T : Finset ℕ} (hS : π.toFinset ⊆ S) (hT : σ.toFinset ⊆ T) :
    nop n F r π σ = ∑ l ∈ S, bet n l * cre l (F (r - l)) π σ + ∑ k ∈ T, bet n (-(k : ℤ)) * ann (F (r + k)) k π σ := by
  unfold nop
  rw [Finset.sum_subset hS, Finset.sum_subset hT]
  · intro k _ hk
    have : σ.count k = 0 := Multiset.count_eq_zero.2 fun h => hk (Multiset.mem_toFinset.2 h)
    simp [ann, this]
  · intro l _ hl
    have : l ∉ π := fun h => hl (Multiset.mem_toFinset.2 h)
    simp [cre, this]
namespace Basic
end Basic
end ClauseBound.Boson
end
-- ClauseBound.Boson.Scalars
section
namespace ClauseBound.Boson.Scalars
open Finset
theorem choose_eq_zero {r : ℤ} {k : ℕ} (h0 : 0 ≤ r) (h : r < k) : Ring.choose r k = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by exact_mod_cast h)]
  simp
theorem succ_mul_choose (r : ℤ) (n : ℕ) : ((n : ℤ) + 1) * Ring.choose r (n + 1) = r * Ring.choose (r - 1) n := by
  have h := Ring.choose_smul_choose r (n := n + 1) (k := 1) (by omega)
  simpa [Ring.choose_one_right] using h
end ClauseBound.Boson.Scalars
namespace ClauseBound.Boson
open Finset Scalars
namespace Scalars
end Scalars
end ClauseBound.Boson
end
-- ClauseBound.Boson.WickPlus
section
namespace ClauseBound.Boson.WickPlus
open Finset
theorem toFinset_subset_Icc {τ : Multiset ℕ} (h0 : 0 ∉ τ) {M : ℕ} (hM : τ.sum ≤ M) : τ.toFinset ⊆ Icc 1 M := by
  intro x hx
  have hx' := Multiset.mem_toFinset.1 hx
  have h1 : x ≠ 0 := fun h => h0 (h ▸ hx')
  have h2 : x ≤ τ.sum := Multiset.le_sum_of_mem hx'
  exact mem_Icc.2 ⟨by omega, by omega⟩
end ClauseBound.Boson.WickPlus
namespace ClauseBound.Boson
open Finset WickPlus
end ClauseBound.Boson
end
-- ClauseBound.Boson.Text
section
namespace ClauseBound.Boson
open Finset
end ClauseBound.Boson
namespace ClauseBound.Boson
open Finset MvPolynomial
abbrev Rg : Type := MvPolynomial ℕ ℤ
noncomputable def mon (μ : Multiset ℕ) : Rg := monomial (Multiset.toFinsupp μ) 1
noncomputable def coef (μ : Multiset ℕ) (f : Rg) : ℤ := f.coeff (Multiset.toFinsupp μ)
noncomputable def nabPos (k : ℤ) (f : Rg) : Rg := k • pderiv k.toNat f
noncomputable def nord (ks : List ℤ) (f : Rg) : Rg :=
  ((ks.filter fun k => decide (k < 0)).map fun k => (X (-k).toNat : Rg)).prod * (ks.filter fun k => decide (0 < k)).foldl (fun g k => nabPos k g) f
def wt (a : List ℕ) (ks : List ℤ) : ℤ := (List.zipWith (fun (n : ℕ) (k : ℤ) => Ring.choose (-k - 1) (n - 1)) a ks).prod
def win (M : ℕ) : Finset ℤ := ((Icc 1 M).image fun l : ℕ => -(l : ℤ)) ∪ (Icc 1 M).image fun k : ℕ => (k : ℤ)
def tup (M : ℕ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | q + 1 => (win M ×ˢ tup M q).image fun p => p.1 :: p.2
namespace Text
theorem mem_win {M : ℕ} {k : ℤ} : k ∈ win M ↔ k ≠ 0 ∧ -(M : ℤ) ≤ k ∧ k ≤ M := by
  simp only [win, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨l, ⟨h1, h2⟩, rfl⟩ | ⟨l, ⟨h1, h2⟩, rfl⟩) <;> omega
  · rintro ⟨h0, h1, h2⟩
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inl ⟨(-k).toNat, by omega, by omega⟩
    · exact Or.inr ⟨k.toNat, by omega, by omega⟩
theorem mem_tup {M : ℕ} : ∀ {q : ℕ} {ks : List ℤ}, ks ∈ tup M q ↔ ks.length = q ∧ ∀ k ∈ ks, k ≠ 0 ∧ -(M : ℤ) ≤ k ∧ k ≤ M
  | 0, ks => by
    simp only [tup, mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
  | q + 1, ks => by
    simp only [tup, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨k, ks', ⟨h1, h2⟩, rfl⟩
      obtain ⟨h3, h4⟩ := mem_tup.1 h2
      refine ⟨by simp [h3], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact mem_win.1 h1
      · exact h4 x hx
    · rintro ⟨h1, h2⟩
      rcases ks with _ | ⟨k, ks'⟩
      · simp at h1
      · exact ⟨k, ks', ⟨mem_win.2 (h2 k (by simp)), mem_tup.2 ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩⟩, rfl⟩
theorem sum_win (M : ℕ) (G : ℤ → ℤ) : ∑ k ∈ win M, G k = ∑ l ∈ Icc 1 M, G (-(l : ℤ)) + ∑ k ∈ Icc 1 M, G (k : ℤ) := by
  unfold win
  rw [sum_union, sum_image, sum_image]
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    obtain ⟨k, hk, h⟩ := mem_image.1 hy
    have := (mem_Icc.1 hl).1
    have := (mem_Icc.1 hk).1
    omega
theorem sum_tup_succ (M q : ℕ) (G : List ℤ → ℤ) : ∑ ks ∈ tup M (q + 1), G ks = ∑ k ∈ win M, ∑ ks ∈ tup M q, G (k :: ks) := by
  rw [tup, sum_image, sum_product]
  rintro ⟨k, ks⟩ _ ⟨k', ks'⟩ _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2
theorem toFinsupp_erase (π : Multiset ℕ) (l : ℕ) : Multiset.toFinsupp (π.erase l) = Multiset.toFinsupp π - Finsupp.single l 1 := by
  ext x
  rw [Finsupp.coe_tsub, Pi.sub_apply, Multiset.toFinsupp_apply, Multiset.toFinsupp_apply]
  by_cases h : x = l
  · subst h
    rw [Multiset.count_erase_self, Finsupp.single_eq_same]
  · rw [Multiset.count_erase_of_ne h, Finsupp.single_eq_of_ne h, Nat.sub_zero]
theorem coef_X_mul (π : Multiset ℕ) (l : ℕ) (f : Rg) : coef π (X l * f) = if l ∈ π then coef (π.erase l) f else 0 := by
  unfold coef
  rw [coeff_X_mul', Multiset.toFinsupp_support, toFinsupp_erase]
  simp only [Multiset.mem_toFinset]
theorem nabPos_mon (k : ℕ) (σ : Multiset ℕ) : nabPos (k : ℤ) (mon σ) = ((k : ℤ) * σ.count k) • mon (σ.erase k) := by
  unfold nabPos mon
  rw [Int.toNat_natCast, pderiv_monomial, toFinsupp_erase, Multiset.toFinsupp_apply, smul_monomial, smul_monomial]
  simp
theorem coef_mon (π σ : Multiset ℕ) : coef π (mon σ) = if π = σ then 1 else 0 := by
  unfold coef mon
  rw [coeff_monomial]
  by_cases h : π = σ
  · simp [h]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (Multiset.toFinsupp.injective h'.symm)
theorem nabPos_smul (k c : ℤ) (f : Rg) : nabPos k (c • f) = c • nabPos k f := by
  unfold nabPos
  rw [Derivation.map_smul, smul_comm]
theorem foldl_smul (ks : List ℤ) : ∀ (c : ℤ) (f : Rg), ks.foldl (fun g k => nabPos k g) (c • f) = c • ks.foldl (fun g k => nabPos k g) f := by
  induction ks with
  | nil => intro c f; rfl
  | cons k ks ih => intro c f; rw [List.foldl_cons, List.foldl_cons, nabPos_smul, ih]
theorem nord_smul (ks : List ℤ) (c : ℤ) (f : Rg) : nord ks (c • f) = c • nord ks f := by
  unfold nord
  rw [foldl_smul, mul_smul_comm]
theorem nord_nil (f : Rg) : nord [] f = f := by simp [nord]
theorem nord_cons_neg {k : ℤ} (hk : k < 0) (ks : List ℤ) (f : Rg) : nord (k :: ks) f = X (-k).toNat * nord ks f := by
  unfold nord
  rw [List.filter_cons_of_pos (by simpa using hk), List.filter_cons_of_neg (by simp; omega), List.map_cons, List.prod_cons, mul_assoc]
theorem nord_cons_pos {k : ℤ} (hk : 0 < k) (ks : List ℤ) (f : Rg) : nord (k :: ks) f = nord ks (nabPos k f) := by
  unfold nord
  rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_pos (by simpa using hk), List.foldl_cons]
theorem sum_erase_le (π : Multiset ℕ) (l : ℕ) : (π.erase l).sum ≤ π.sum := by
  by_cases h : l ∈ π
  · have := Multiset.sum_erase h
    omega
  · rw [Multiset.erase_of_notMem h]
theorem coef_smul (π : Multiset ℕ) (c : ℤ) (f : Rg) : coef π (c • f) = c * coef π f := by
  unfold coef
  rw [coeff_smul, smul_eq_mul]
theorem wt_cons (n : ℕ) (a : List ℕ) (k : ℤ) (ks : List ℤ) : wt (n :: a) (k :: ks) = Ring.choose (-k - 1) (n - 1) * wt a ks := by
  simp [wt]
end Text
open Text
theorem op_eq_sum (a : List ℕ) : ∀ (r : ℤ) (π σ : Multiset ℕ) (M : ℕ), 0 ∉ π → 0 ∉ σ → π.sum ≤ M → σ.sum ≤ M →
    op a r π σ = ∑ ks ∈ tup M a.length with ks.sum = -r, wt a ks * coef π (nord ks (mon σ)) := by
  induction a with
  | nil =>
    intro r π σ M _ _ _ _
    show (if r = 0 then one else 0) π σ = _
    rw [sum_filter]
    simp only [List.length_nil, tup, sum_singleton, List.sum_nil, nord_nil, coef_mon]
    by_cases hr : r = 0
    · subst hr
      simp [one, wt]
    · rw [if_neg hr, if_neg (by omega)]
      rfl
  | cons n a ih =>
    intro r π σ M hπ hσ hπM hσM
    show nop n (op a) r π σ = _
    rw [nop_eq_sum n (op a) r π σ (WickPlus.toFinset_subset_Icc hπ hπM) (WickPlus.toFinset_subset_Icc hσ hσM), sum_filter,
      List.length_cons, sum_tup_succ, sum_win]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      have hl1 := (mem_Icc.1 hl).1
      have hb : bet n l = Ring.choose (-(-(l : ℤ)) - 1) (n - 1) := by rw [bet, if_neg (by omega), neg_neg]
      have hN : (-(-(l : ℤ))).toNat = l := by simp
      unfold cre
      by_cases hlπ : l ∈ π
      · rw [if_pos hlπ, ih (r - l) (π.erase l) σ M (fun h => hπ (Multiset.mem_of_mem_erase h)) hσ (le_trans (sum_erase_le π l) hπM) hσM,
          sum_filter, mul_sum]
        refine sum_congr rfl fun ks _ => ?_
        have hc : (-(l : ℤ) :: ks).sum = -r ↔ ks.sum = -(r - l) := by
          rw [List.sum_cons]; constructor <;> intro h <;> omega
        rw [if_congr hc rfl rfl, nord_cons_neg (by omega), coef_X_mul, hN, if_pos hlπ, wt_cons, hb]
        split_ifs
        · ring
        · ring
      · rw [if_neg hlπ, mul_zero]
        symm
        refine sum_eq_zero fun ks _ => ?_
        rw [nord_cons_neg (by omega), coef_X_mul, hN, if_neg hlπ, mul_zero, ite_self]
    · refine sum_congr rfl fun k hk => ?_
      have hk1 := (mem_Icc.1 hk).1
      have hb : bet n (-(k : ℤ)) = Ring.choose (-(k : ℤ) - 1) (n - 1) := by rw [bet, if_neg (by omega)]
      unfold ann
      rw [ih (r + k) π (σ.erase k) M hπ (fun h => hσ (Multiset.mem_of_mem_erase h)) hπM (le_trans (sum_erase_le σ k) hσM), sum_filter,
        mul_sum, mul_sum]
      refine sum_congr rfl fun ks _ => ?_
      have hc : ((k : ℤ) :: ks).sum = -r ↔ ks.sum = -(r + k) := by
        rw [List.sum_cons]; constructor <;> intro h <;> omega
      rw [if_congr hc rfl rfl, nord_cons_pos (by omega), nabPos_mon, nord_smul, coef_smul, wt_cons, hb]
      split_ifs
      · ring
      · ring
end ClauseBound.Boson
end
-- GeneralPieces.Ring.Bridge
section
namespace GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
theorem nabla_neg {k : ℤ} (hk : k < 0) (f : V) : nabla k f = X (pn k) * f := by rw [nabla, if_pos hk]
theorem nabla_pos {k : ℤ} (hk : 0 < k) (f : V) : nabla k f = (k : ℚ) • pderiv (pn k) f := by rw [nabla, if_neg (by omega), if_pos hk]
theorem nabla_smul (k : ℤ) (q : ℚ) (f : V) : nabla k (q • f) = q • nabla k f := by
  unfold nabla
  split_ifs
  · rw [mul_smul_comm]
  · rw [Derivation.map_smul, smul_comm]
  · rw [smul_zero]
theorem nabla_zero_right (k : ℤ) : nabla k (0 : V) = 0 := by
  have := nabla_smul k 0 0
  simpa using this
theorem pn_coe {k : ℤ} (hk : k ≠ 0) : ((pn k : ℕ+) : ℕ) = k.natAbs := PNat.toPNat'_coe (by omega)
theorem pderiv_comm (i j : ℕ+) (f : V) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have h : ⁅(pderiv i : Derivation ℚ V V), pderiv j⁆ = 0 := derivation_ext fun k => by
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h' := congrArg (fun D : Derivation ℚ V V => D f) h
  simp only [Derivation.commutator_apply] at h'
  exact sub_eq_zero.1 h'
theorem nabla_comm_pos {k k' : ℤ} (hk : 0 < k) (hk' : 0 < k') (f : V) : nabla k (nabla k' f) = nabla k' (nabla k f) := by
  rw [nabla_pos hk, nabla_pos hk', nabla_pos hk', nabla_pos hk, Derivation.map_smul, Derivation.map_smul, pderiv_comm, smul_comm]
theorem toFinsupp_erase (π : Ptn) (l : ℕ+) : Multiset.toFinsupp (π.erase l) = Multiset.toFinsupp π - Finsupp.single l 1 := by
  ext x
  rw [Finsupp.coe_tsub, Pi.sub_apply, Multiset.toFinsupp_apply, Multiset.toFinsupp_apply]
  by_cases h : x = l
  · subst h
    rw [Multiset.count_erase_self, Finsupp.single_eq_same]
  · rw [Multiset.count_erase_of_ne h, Finsupp.single_eq_of_ne h, Nat.sub_zero]
theorem coef_X_mul (π : Ptn) (l : ℕ+) (f : V) : coef π (X l * f) = if l ∈ π then coef (π.erase l) f else 0 := by
  unfold coef
  rw [coeff_X_mul', Multiset.toFinsupp_support, toFinsupp_erase]
  simp only [Multiset.mem_toFinset]
theorem nabla_pos_tpow {k : ℤ} (hk : 0 < k) (σ : Ptn) : nabla k (tpow σ) = ((k : ℚ) * σ.count (pn k)) • tpow (σ.erase (pn k)) := by
  rw [nabla_pos hk]
  unfold tpow
  rw [pderiv_monomial, toFinsupp_erase, Multiset.toFinsupp_apply, smul_monomial, smul_monomial]
  simp
theorem coef_tpow (π σ : Ptn) : coef π (tpow σ) = if π = σ then 1 else 0 := by
  unfold coef tpow
  rw [coeff_monomial]
  by_cases h : π = σ
  · simp [h]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (Multiset.toFinsupp.injective h'.symm)
theorem coef_smul (π : Ptn) (q : ℚ) (f : V) : coef π (q • f) = q * coef π f := by
  unfold coef
  rw [coeff_smul, smul_eq_mul]
theorem foldr_nabla_smul (l : List ℤ) (q : ℚ) (f : V) : l.foldr nabla (q • f) = q • l.foldr nabla f := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.foldr_cons, List.foldr_cons, ih, nabla_smul]
theorem nabla_foldr_pos {k : ℤ} (hk : 0 < k) (l : List ℤ) (hl : ∀ x ∈ l, 0 < x) (f : V) : nabla k (l.foldr nabla f) = l.foldr nabla (nabla k f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, List.foldr_cons, nabla_comm_pos hk (hl x (by simp)), ih fun y hy => hl y (by simp [hy])]
noncomputable def nordQ (ks : List ℤ) (f : V) : V := (ks.filter (· < 0)).foldr nabla ((ks.filter (0 < ·)).foldr nabla f)
def wtQ (μ : List ℕ+) (ks : List ℤ) : ℤ := (List.zipWith (fun (m : ℕ+) (k : ℤ) => binom (-k - 1) ((m : ℤ) - 1)) μ ks).prod
theorem term_eq (μ : List ℕ+) (ks : List ℤ) (f : V) : term μ ks f = ((wtQ μ ks : ℤ) : ℚ) • nordQ ks f := rfl
theorem nordQ_nil (f : V) : nordQ [] f = f := rfl
theorem nordQ_cons_neg {k : ℤ} (hk : k < 0) (ks : List ℤ) (f : V) : nordQ (k :: ks) f = X (pn k) * nordQ ks f := by
  have e1 : (k :: ks).filter (· < 0) = k :: ks.filter (· < 0) := List.filter_cons_of_pos (by simpa using hk)
  have e2 : (k :: ks).filter (0 < ·) = ks.filter (0 < ·) := List.filter_cons_of_neg (by simp; omega)
  unfold nordQ
  rw [e1, e2, List.foldr_cons, nabla_neg hk]
theorem nordQ_cons_pos {k : ℤ} (hk : 0 < k) (ks : List ℤ) (f : V) : nordQ (k :: ks) f = nordQ ks (nabla k f) := by
  have e1 : (k :: ks).filter (· < 0) = ks.filter (· < 0) := List.filter_cons_of_neg (by simp; omega)
  have e2 : (k :: ks).filter (0 < ·) = k :: ks.filter (0 < ·) := List.filter_cons_of_pos (by simpa using hk)
  unfold nordQ
  rw [e1, e2, List.foldr_cons, nabla_foldr_pos hk _ fun x hx => by simpa using (List.mem_filter.1 hx).2]
theorem nordQ_smul (ks : List ℤ) (q : ℚ) (f : V) : nordQ ks (q • f) = q • nordQ ks f := by
  unfold nordQ
  rw [foldr_nabla_smul, foldr_nabla_smul]
theorem toN_injective : Function.Injective toN := Multiset.map_injective PNat.coe_injective
theorem toN_erase (π : Ptn) (l : ℕ+) : toN (π.erase l) = (toN π).erase (l : ℕ) := Multiset.map_erase _ PNat.coe_injective l π
theorem mem_toN (π : Ptn) (l : ℕ+) : (l : ℕ) ∈ toN π ↔ l ∈ π := Multiset.mem_map_of_injective PNat.coe_injective
theorem count_toN (π : Ptn) (l : ℕ+) : (toN π).count (l : ℕ) = π.count l := Multiset.count_map_eq_count' _ π PNat.coe_injective l
theorem zero_notMem_toN (π : Ptn) : 0 ∉ toN π := fun h => by
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h
  exact k.pos.ne' hk
theorem sum_toN (π : Ptn) : (toN π).sum = wt π := rfl
theorem wt_erase {σ : Ptn} {l : ℕ+} (h : l ∈ σ) : wt (σ.erase l) + l = wt σ := by
  rw [← sum_toN, ← sum_toN, toN_erase, add_comm]
  exact Multiset.sum_erase ((mem_toN σ l).2 h)
theorem coef_nordQ (ks : List ℤ) : (∀ k ∈ ks, k ≠ 0) → ∀ π σ : Ptn,
    coef π (nordQ ks (tpow σ)) = ((ClauseBound.Boson.coef (toN π) (ClauseBound.Boson.nord ks (ClauseBound.Boson.mon (toN σ))) : ℤ) : ℚ) := by
  induction ks with
  | nil =>
    intro _ π σ
    rw [nordQ_nil, coef_tpow, ClauseBound.Boson.Text.nord_nil, ClauseBound.Boson.Text.coef_mon]
    by_cases h : π = σ
    · simp [h]
    · rw [if_neg h, if_neg fun h' => h (toN_injective h')]
      simp
  | cons k ks ih =>
    intro h0 π σ
    have hk0 : k ≠ 0 := h0 k (by simp)
    have ih' := ih fun x hx => h0 x (by simp [hx])
    rcases lt_or_gt_of_ne hk0 with hk | hk
    · have e : (-k).toNat = ((pn k : ℕ+) : ℕ) := by rw [pn_coe hk0]; omega
      rw [nordQ_cons_neg hk, coef_X_mul, ClauseBound.Boson.Text.nord_cons_neg hk, ClauseBound.Boson.Text.coef_X_mul, e]
      by_cases hm : pn k ∈ π
      · rw [if_pos hm, if_pos ((mem_toN π _).2 hm), ih', toN_erase]
      · rw [if_neg hm, if_neg fun h => hm ((mem_toN π _).1 h)]
        simp
    · have e : k = (((pn k : ℕ+) : ℕ) : ℤ) := by rw [pn_coe hk0]; omega
      rw [nordQ_cons_pos hk, nabla_pos_tpow hk, nordQ_smul, coef_smul, ih', ClauseBound.Boson.Text.nord_cons_pos hk]
      conv_rhs => rw [e, ClauseBound.Boson.Text.nabPos_mon, ClauseBound.Boson.Text.nord_smul, ClauseBound.Boson.Text.coef_smul, count_toN, ← toN_erase, ← e]
      push_cast
      ring
theorem wtQ_eq (μ : List ℕ+) (ks : List ℤ) : wtQ μ ks = ClauseBound.Boson.wt (toL μ) ks := by
  unfold wtQ ClauseBound.Boson.wt toL
  rw [List.zipWith_map_left]
  congr 1
  refine congrArg (fun F => List.zipWith F μ ks) ?_
  funext m k
  have hm := m.pos
  rw [binom, if_pos (by omega)]
  congr 1
  omega
theorem pos_eq_zero (l : List ℤ) : (∀ x ∈ l, 0 < x) → ∀ σ : Ptn, (wt σ : ℤ) < l.sum → l.foldr nabla (tpow σ) = 0 := by
  induction l with
  | nil =>
    intro _ σ h
    simp at h
    omega
  | cons k l ih =>
    intro hl σ h
    have hk : 0 < k := hl k (by simp)
    have hl' : ∀ x ∈ l, 0 < x := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, nabla_foldr_pos hk l hl', nabla_pos_tpow hk, foldr_nabla_smul]
    by_cases hm : pn k ∈ σ
    · rw [ih hl' (σ.erase (pn k)) ?_, smul_zero]
      have h1 := wt_erase hm
      have h2 := pn_coe hk.ne'
      rw [List.sum_cons] at h
      omega
    · rw [Multiset.count_eq_zero_of_notMem hm]
      simp
theorem foldr_nabla_zero (l : List ℤ) : l.foldr nabla (0 : V) = 0 := by
  have := foldr_nabla_smul l 0 0
  simpa using this
theorem filter_sums (ks : List ℤ) : (ks.filter (· < 0)).sum ≤ 0 ∧ 0 ≤ (ks.filter (0 < ·)).sum ∧ ks.sum = (ks.filter (· < 0)).sum + (ks.filter (0 < ·)).sum ∧
    ∀ k ∈ ks, (ks.filter (· < 0)).sum ≤ k ∧ k ≤ (ks.filter (0 < ·)).sum := by
  induction ks with
  | nil => simp
  | cons x ks ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [List.filter_cons_of_pos (by simpa using hx), List.filter_cons_of_neg (by simp; omega), List.sum_cons, List.sum_cons]
      refine ⟨by omega, h2, by omega, fun k hk => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · omega
      · have := h4 k hk; omega
    · rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega), List.sum_cons]
      refine ⟨h1, h2, by omega, fun k hk => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · omega
      · exact h4 k hk
    · rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_pos (by simpa using hx), List.sum_cons, List.sum_cons]
      refine ⟨h1, by omega, by omega, fun k hk => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · omega
      · have := h4 k hk; omega
theorem term_eq_zero (μ : List ℕ+) (r : ℤ) (σ : Ptn) (ks : List ℤ) (hs : ks.sum = -r) (hb : ∃ k ∈ ks, k < -((wt σ : ℤ) + |r|) ∨ (wt σ : ℤ) + |r| < k) :
    term μ ks (tpow σ) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := filter_sums ks
  obtain ⟨k, hk, hk'⟩ := hb
  have h5 := h4 k hk
  have hr1 := le_abs_self r
  have hr2 := neg_abs_le r
  have hr3 := abs_nonneg r
  rw [term_eq, nordQ, pos_eq_zero _ (fun x hx => by simpa using (List.mem_filter.1 hx).2) σ (by omega), foldr_nabla_zero, smul_zero]
theorem opMon_eq_sum (μ : List ℕ+) (r : ℤ) (σ : Ptn) (M : ℕ) (hM : (wt σ : ℤ) + |r| ≤ M) :
    opMon μ r (tpow σ) = ∑ ks ∈ ClauseBound.Boson.tup M μ.length with ks.sum = -r, term μ ks (tpow σ) := by
  unfold opMon
  refine finsum_mem_eq_sum_of_subset _ (fun ks hks => ?_) fun ks hks => ?_
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hks
    refine mem_coe.2 (mem_filter.2 ⟨ClauseBound.Boson.Text.mem_tup.2 ⟨h1, fun k hk => ⟨h2 k hk, ?_⟩⟩, h3⟩)
    by_contra hcon
    exact h4 (term_eq_zero μ r σ ks h3 ⟨k, hk, by omega⟩)
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hks)
    obtain ⟨h3, h4⟩ := ClauseBound.Boson.Text.mem_tup.1 h1
    exact ⟨h3, fun k hk => (h4 k hk).1, h2⟩
end GeneralPieces.Ring
namespace GeneralPieces
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring
theorem stBridge : StBridge := by
  intro a r π σ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = wt σ + r.natAbs + wt π := ⟨_, rfl⟩
  have hlen : (toL a).length = a.length := List.length_map _
  rw [opMon_eq_sum a r σ M (by rw [Int.abs_eq_natAbs]; omega),
    ClauseBound.Boson.op_eq_sum (toL a) r (toN π) (toN σ) M (zero_notMem_toN π) (zero_notMem_toN σ) (by rw [sum_toN]; omega) (by rw [sum_toN]; omega), hlen]
  unfold coef
  rw [coeff_sum]
  push_cast
  refine sum_congr rfl fun ks hks => ?_
  have h0 : ∀ k ∈ ks, k ≠ 0 := fun k hk => ((ClauseBound.Boson.Text.mem_tup.1 (mem_filter.1 hks).1).2 k hk).1
  have := coef_nordQ ks h0 π σ
  unfold coef at this
  rw [term_eq, coeff_smul, smul_eq_mul, this, wtQ_eq]
end GeneralPieces
end
-- GeneralPieces.Ring.Basic
section
namespace GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
theorem map_toPNat'_toN (μ : Ptn) : (toN μ).map Nat.toPNat' = μ := by
  unfold toN
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id μ]
  exact Multiset.map_congr rfl fun k _ => PNat.coe_toPNat' k
theorem toN_map_toPNat' {s : Multiset ℕ} (hs : ∀ i ∈ s, 0 < i) : toN (s.map Nat.toPNat') = s := by
  unfold toN
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl fun k hk => PNat.toPNat'_coe (hs k hk)
theorem mem_ptns (E : ℕ) (μ : Ptn) : μ ∈ ptns E ↔ wt μ = E := by
  unfold ptns
  rw [mem_image]
  constructor
  · rintro ⟨q, -, rfl⟩
    rw [← sum_toN, toN_map_toPNat' fun i hi => q.parts_pos hi, q.parts_sum]
  · intro h
    refine ⟨⟨toN μ, fun {i} hi => Nat.pos_of_ne_zero fun h0 => zero_notMem_toN μ (h0 ▸ hi), h⟩, mem_univ _, map_toPNat'_toN μ⟩
theorem mem_ptnsZ (E : ℤ) (μ : Ptn) : μ ∈ ptnsZ E ↔ (wt μ : ℤ) = E := by
  unfold ptnsZ
  split_ifs with h
  · rw [mem_ptns]; omega
  · simp only [notMem_empty, false_iff]; omega
def wgt : ℕ+ → ℕ := fun k => (k : ℕ)
theorem weight_toFinsupp (μ : Ptn) : Finsupp.weight wgt (Multiset.toFinsupp μ) = wt μ := by
  induction μ using Multiset.induction_on with
  | empty => simp [wt]
  | cons a s ih =>
    rw [← Multiset.singleton_add, map_add, map_add, ih, Multiset.toFinsupp_singleton, Finsupp.weight_single]
    simp [wt, wgt]
theorem VE_natCast (E : ℕ) : VE (E : ℤ) = weightedHomogeneousSubmodule ℚ wgt E := by
  rw [VE, if_pos (by omega), Int.toNat_natCast]
  rfl
theorem VE_neg {E : ℤ} (hE : E < 0) : VE E = ⊥ := by rw [VE, if_neg (by omega)]
theorem mem_VE_natCast (E : ℕ) (f : V) : f ∈ VE (E : ℤ) ↔ IsWeightedHomogeneous wgt f E := by
  rw [VE_natCast, mem_weightedHomogeneousSubmodule]
theorem ext_coef {f g : V} (h : ∀ π, coef π f = coef π g) : f = g := by
  ext d
  have := h (Finsupp.toMultiset d)
  unfold coef at this
  rwa [Finsupp.toMultiset_toFinsupp] at this
theorem mem_VE_iff (E : ℤ) (f : V) : f ∈ VE E ↔ ∀ μ, coef μ f ≠ 0 → (wt μ : ℤ) = E := by
  by_cases hE : 0 ≤ E
  · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hE
    rw [mem_VE_natCast]
    constructor
    · intro h μ hμ
      have := h hμ
      rw [weight_toFinsupp] at this
      exact_mod_cast this
    · intro h d hd
      have := h (Finsupp.toMultiset d) (by unfold coef; rwa [Finsupp.toMultiset_toFinsupp])
      rw [← weight_toFinsupp, Finsupp.toMultiset_toFinsupp] at this
      exact_mod_cast this
  · rw [VE_neg (by omega), Submodule.mem_bot]
    constructor
    · rintro rfl μ hμ
      exact absurd (coeff_zero _) hμ
    · intro h
      refine ext_coef fun π => ?_
      by_contra hπ
      have h0 : coef π (0 : V) = 0 := coeff_zero _
      have := h π (by rwa [h0] at hπ)
      omega
theorem tpow_mem_VE (μ : Ptn) : tpow μ ∈ VE (wt μ : ℤ) := by
  rw [mem_VE_natCast]
  exact isWeightedHomogeneous_monomial _ _ _ (weight_toFinsupp μ)
theorem eq_sum_tpow (f : V) : f = ∑ d ∈ f.support, coeff d f • tpow (Finsupp.toMultiset d) := by
  conv_lhs => rw [f.as_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold tpow
  rw [Finsupp.toMultiset_toFinsupp, smul_monomial, smul_eq_mul, mul_one]
theorem nabla_add (k : ℤ) (f g : V) : nabla k (f + g) = nabla k f + nabla k g := by
  unfold nabla
  split_ifs
  · rw [mul_add]
  · rw [map_add, smul_add]
  · rw [add_zero]
theorem nabla_mem {k E : ℤ} {f : V} (hk : k ≠ 0) (hf : f ∈ VE E) : nabla k f ∈ VE (E - k) := by
  by_cases hE : 0 ≤ E
  · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hE
    have hf' := (mem_VE_natCast e f).1 hf
    have hp := pn_coe hk
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · have e1 : (e : ℤ) - k = ((wgt (pn k) + e : ℕ) : ℤ) := by unfold wgt; push_cast; omega
      rw [nabla_neg hk', e1, mem_VE_natCast]
      exact (isWeightedHomogeneous_X ℚ wgt (pn k)).mul hf'
    · rw [nabla_pos hk']
      refine Submodule.smul_mem _ _ ((mem_VE_iff _ _).2 fun μ hμ => ?_)
      unfold coef at hμ
      rw [coeff_pderiv] at hμ
      have h1 := hf' (left_ne_zero_of_mul hμ)
      rw [map_add, weight_toFinsupp, Finsupp.weight_single] at h1
      simp only [wgt, smul_eq_mul, one_mul] at h1
      omega
  · rw [VE_neg (by omega), Submodule.mem_bot] at hf
    rw [hf, nabla_zero_right]
    exact Submodule.zero_mem _
end GeneralPieces.Ring
namespace GeneralPieces
open AppHalfPieces Finset GeneralPieces.Ring
end GeneralPieces
end
-- GeneralPieces.Ring.OpFacts
section
namespace GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
noncomputable def nablaL (k : ℤ) : V →ₗ[ℚ] V where
  toFun := nabla k
  map_add' := nabla_add k
  map_smul' := nabla_smul k
theorem nabla_sum {ι : Type} (k : ℤ) (s : Finset ι) (F : ι → V) : nabla k (∑ i ∈ s, F i) = ∑ i ∈ s, nabla k (F i) := map_sum (nablaL k) F s
theorem foldr_nabla_add (l : List ℤ) (f g : V) : l.foldr nabla (f + g) = l.foldr nabla f + l.foldr nabla g := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih, nabla_add]
theorem nordQ_add (ks : List ℤ) (f g : V) : nordQ ks (f + g) = nordQ ks f + nordQ ks g := by
  unfold nordQ
  rw [foldr_nabla_add, foldr_nabla_add]
noncomputable def termL (μ : List ℕ+) (ks : List ℤ) : V →ₗ[ℚ] V where
  toFun := term μ ks
  map_add' := fun f g => by rw [term_eq, term_eq, term_eq, nordQ_add, smul_add]
  map_smul' := fun q f => by rw [term_eq, term_eq, nordQ_smul, smul_comm]; rfl
theorem term_add (μ : List ℕ+) (ks : List ℤ) (f g : V) : term μ ks (f + g) = term μ ks f + term μ ks g := map_add (termL μ ks) f g
theorem term_smul (μ : List ℕ+) (ks : List ℤ) (q : ℚ) (f : V) : term μ ks (q • f) = q • term μ ks f := map_smul (termL μ ks) q f
def Bd (f : V) (E : ℤ) : Prop := ∀ μ, coef μ f ≠ 0 → (wt μ : ℤ) ≤ E
theorem exists_Bd (f : V) : ∃ E : ℕ, Bd f E := by
  refine ⟨f.support.sup fun d => wt (Finsupp.toMultiset d), fun μ hμ => ?_⟩
  have h := le_sup (f := fun d => wt (Finsupp.toMultiset d)) (mem_support_iff.2 hμ)
  simp only [Multiset.toFinsupp_toMultiset] at h
  exact_mod_cast h
theorem Bd.mono {f : V} {E E' : ℤ} (h : Bd f E) (hE : E ≤ E') : Bd f E' := fun μ hμ => (h μ hμ).trans hE
theorem Bd.add {f g : V} {E : ℤ} (hf : Bd f E) (hg : Bd g E) : Bd (f + g) E := fun μ hμ => by
  by_cases h : coef μ f = 0
  · refine hg μ fun h' => hμ ?_
    unfold coef at *
    rw [coeff_add, h, h', add_zero]
  · exact hf μ h
theorem Bd.smul {f : V} {E : ℤ} (hf : Bd f E) (q : ℚ) : Bd (q • f) E := fun μ hμ => hf μ fun h => hμ (by rw [coef_smul, h, mul_zero])
theorem nordQ_eq_zero {f : V} {E : ℤ} (hf : Bd f E) (ks : List ℤ) (h : E < (ks.filter (0 < ·)).sum) : nordQ ks f = 0 := by
  have h0 : (ks.filter (0 < ·)).foldr nabla f = 0 := by
    rw [eq_sum_tpow f]
    have hs : ∀ (l : List ℤ) (s : Finset (ℕ+ →₀ ℕ)) (F : (ℕ+ →₀ ℕ) → V), l.foldr nabla (∑ d ∈ s, F d) = ∑ d ∈ s, l.foldr nabla (F d) := by
      intro l s F
      induction l with
      | nil => rfl
      | cons k l ih => rw [List.foldr_cons, ih, nabla_sum]; rfl
    rw [hs]
    refine sum_eq_zero fun d hd => ?_
    rw [foldr_nabla_smul, pos_eq_zero _ (fun x hx => by simpa using (List.mem_filter.1 hx).2), smul_zero]
    refine lt_of_le_of_lt (hf _ ?_) h
    unfold coef
    rw [Finsupp.toMultiset_toFinsupp]
    exact mem_support_iff.1 hd
  rw [nordQ, h0, foldr_nabla_zero]
theorem term_eq_zero_of_Bd {f : V} {E : ℤ} (hf : Bd f E) (μ : List ℕ+) {r : ℤ} {M : ℕ} (h1 : E ≤ M) (h2 : E + r ≤ M) (ks : List ℤ) (hs : ks.sum = -r)
    (hb : ∃ k ∈ ks, k < -(M : ℤ) ∨ (M : ℤ) < k) : term μ ks f = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := filter_sums ks
  obtain ⟨k, hk, hk'⟩ := hb
  have a5 := a4 k hk
  rw [term_eq, nordQ_eq_zero hf ks (by omega), smul_zero]
noncomputable def opWin (μ : List ℕ+) (M : ℕ) (r : ℤ) (f : V) : V := ∑ ks ∈ ClauseBound.Boson.tup M μ.length with ks.sum = -r, term μ ks f
theorem opMon_eq_opWin {f : V} {E : ℤ} (hf : Bd f E) (μ : List ℕ+) {r : ℤ} {M : ℕ} (h1 : E ≤ M) (h2 : E + r ≤ M) : opMon μ r f = opWin μ M r f := by
  unfold opMon opWin
  refine finsum_mem_eq_sum_of_subset _ (fun ks hks => ?_) fun ks hks => ?_
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hks
    refine mem_coe.2 (mem_filter.2 ⟨ClauseBound.Boson.Text.mem_tup.2 ⟨a1, fun k hk => ⟨a2 k hk, ?_⟩⟩, a3⟩)
    by_contra hcon
    exact a4 (term_eq_zero_of_Bd hf μ h1 h2 ks a3 ⟨k, hk, by omega⟩)
  · obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 hks)
    obtain ⟨a3, a4⟩ := ClauseBound.Boson.Text.mem_tup.1 a1
    exact ⟨a3, fun k hk => (a4 k hk).1, a2⟩
theorem exists_window (f : V) (r : ℤ) : ∃ (E : ℤ) (M : ℕ), Bd f E ∧ E ≤ M ∧ E + r ≤ M := by
  obtain ⟨E, hE⟩ := exists_Bd f
  exact ⟨E, E + r.natAbs, hE, by omega, by omega⟩
theorem finite_terms (μ : List ℕ+) (r : ℤ) (f : V) : {ks ∈ Choices μ r | term μ ks f ≠ 0}.Finite := by
  obtain ⟨E, M, hE, h1, h2⟩ := exists_window f r
  refine (finite_toSet (ClauseBound.Boson.tup M μ.length)).subset fun ks hks => ?_
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hks
  refine mem_coe.2 (ClauseBound.Boson.Text.mem_tup.2 ⟨a1, fun k hk => ⟨a2 k hk, ?_⟩⟩)
  by_contra hcon
  exact a4 (term_eq_zero_of_Bd hE μ h1 h2 ks a3 ⟨k, hk, by omega⟩)
theorem opWin_add (μ : List ℕ+) (M : ℕ) (r : ℤ) (f g : V) : opWin μ M r (f + g) = opWin μ M r f + opWin μ M r g := by
  unfold opWin
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ks _ => term_add μ ks f g
theorem opWin_smul (μ : List ℕ+) (M : ℕ) (r : ℤ) (q : ℚ) (f : V) : opWin μ M r (q • f) = q • opWin μ M r f := by
  unfold opWin
  rw [smul_sum]
  exact sum_congr rfl fun ks _ => term_smul μ ks q f
theorem opMon_add (μ : List ℕ+) (r : ℤ) (f g : V) : opMon μ r (f + g) = opMon μ r f + opMon μ r g := by
  obtain ⟨E, hE⟩ := exists_Bd f
  obtain ⟨E', hE'⟩ := exists_Bd g
  have hf : Bd f ((E + E' : ℕ) : ℤ) := hE.mono (by push_cast; omega)
  have hg : Bd g ((E + E' : ℕ) : ℤ) := hE'.mono (by push_cast; omega)
  have h1 : ((E + E' : ℕ) : ℤ) ≤ ((E + E' + r.natAbs : ℕ) : ℤ) := by omega
  have h2 : ((E + E' : ℕ) : ℤ) + r ≤ ((E + E' + r.natAbs : ℕ) : ℤ) := by omega
  rw [opMon_eq_opWin (hf.add hg) μ h1 h2, opMon_eq_opWin hf μ h1 h2, opMon_eq_opWin hg μ h1 h2, opWin_add]
theorem opMon_smul (μ : List ℕ+) (r : ℤ) (q : ℚ) (f : V) : opMon μ r (q • f) = q • opMon μ r f := by
  obtain ⟨E, M, hE, h1, h2⟩ := exists_window f r
  rw [opMon_eq_opWin (hE.smul q) μ h1 h2, opMon_eq_opWin hE μ h1 h2, opWin_smul]
theorem sum_win' {A : Type} [AddCommMonoid A] (M : ℕ) (G : ℤ → A) :
    ∑ k ∈ ClauseBound.Boson.win M, G k = ∑ l ∈ Icc 1 M, G (-(l : ℤ)) + ∑ k ∈ Icc 1 M, G (k : ℤ) := by
  unfold ClauseBound.Boson.win
  rw [sum_union, sum_image, sum_image]
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    obtain ⟨k, hk, h⟩ := mem_image.1 hy
    have := (mem_Icc.1 hl).1
    have := (mem_Icc.1 hk).1
    omega
theorem sum_tup_succ' {A : Type} [AddCommMonoid A] (M q : ℕ) (G : List ℤ → A) :
    ∑ ks ∈ ClauseBound.Boson.tup M (q + 1), G ks = ∑ k ∈ ClauseBound.Boson.win M, ∑ ks ∈ ClauseBound.Boson.tup M q, G (k :: ks) := by
  rw [ClauseBound.Boson.tup, sum_image, sum_product]
  rintro ⟨k, ks⟩ _ ⟨k', ks'⟩ _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2
theorem wtQ_cons (n : ℕ+) (μ : List ℕ+) (k : ℤ) (ks : List ℤ) : wtQ (n :: μ) (k :: ks) = binom (-k - 1) ((n : ℤ) - 1) * wtQ μ ks := by
  simp [wtQ]
theorem term_cons_neg (n : ℕ+) (μ : List ℕ+) {k : ℤ} (hk : k < 0) (ks : List ℤ) (f : V) :
    term (n :: μ) (k :: ks) f = (binom (-k - 1) ((n : ℤ) - 1) : ℚ) • nabla k (term μ ks f) := by
  rw [term_eq, term_eq, wtQ_cons, nordQ_cons_neg hk, nabla_smul, nabla_neg hk, smul_smul]
  push_cast
  rfl
theorem term_cons_pos (n : ℕ+) (μ : List ℕ+) {k : ℤ} (hk : 0 < k) (ks : List ℤ) (f : V) :
    term (n :: μ) (k :: ks) f = (binom (-k - 1) ((n : ℤ) - 1) : ℚ) • term μ ks (nabla k f) := by
  rw [term_eq, term_eq, wtQ_cons, nordQ_cons_pos hk, smul_smul]
  push_cast
  rfl
theorem opWin_cons (n : ℕ+) (μ : List ℕ+) (M : ℕ) (r : ℤ) (f : V) : opWin (n :: μ) M r f =
    ∑ l ∈ Icc 1 M, (binom ((l : ℤ) - 1) ((n : ℤ) - 1) : ℚ) • nabla (-(l : ℤ)) (opWin μ M (r - l) f) +
      ∑ k ∈ Icc 1 M, (binom (-(k : ℤ) - 1) ((n : ℤ) - 1) : ℚ) • opWin μ M (r + k) (nabla k f) := by
  unfold opWin
  rw [sum_filter, List.length_cons, sum_tup_succ', sum_win']
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    have hl1 := (mem_Icc.1 hl).1
    rw [nabla_sum, smul_sum, sum_filter]
    refine sum_congr rfl fun ks _ => ?_
    have hc : (-(l : ℤ) :: ks).sum = -r ↔ ks.sum = -(r - l) := by
      rw [List.sum_cons]; constructor <;> intro h <;> omega
    rw [if_congr hc rfl rfl, term_cons_neg n μ (by omega), neg_neg]
  · refine sum_congr rfl fun k hk => ?_
    have hk1 := (mem_Icc.1 hk).1
    rw [smul_sum, sum_filter]
    refine sum_congr rfl fun ks _ => ?_
    have hc : ((k : ℤ) :: ks).sum = -r ↔ ks.sum = -(r + k) := by
      rw [List.sum_cons]; constructor <;> intro h <;> omega
    rw [if_congr hc rfl rfl, term_cons_pos n μ (by omega)]
theorem nordQ_perm {ks ks' : List ℤ} (h : ks.Perm ks') (f : V) : nordQ ks f = nordQ ks' f := by
  unfold nordQ
  rw [(h.filter (0 < ·)).foldr_eq' (f := nabla) (fun x hx y hy z => nabla_comm_pos (by simpa using (List.mem_filter.1 hy).2) (by simpa using (List.mem_filter.1 hx).2) z) f,
    (h.filter (· < 0)).foldr_eq' (f := nabla) (fun x hx y hy z => by
      rw [nabla_neg (by simpa using (List.mem_filter.1 hy).2), nabla_neg (by simpa using (List.mem_filter.1 hx).2),
        nabla_neg (by simpa using (List.mem_filter.1 hx).2), nabla_neg (by simpa using (List.mem_filter.1 hy).2), mul_left_comm]) _]
theorem term_swap (x y : ℕ+) (μ : List ℕ+) (k k' : ℤ) (ks : List ℤ) (f : V) : term (y :: x :: μ) (k :: k' :: ks) f = term (x :: y :: μ) (k' :: k :: ks) f := by
  rw [term_eq, term_eq, wtQ_cons, wtQ_cons, wtQ_cons, wtQ_cons, mul_left_comm, nordQ_perm (List.Perm.swap k' k ks)]
theorem opWin_perm {μ μ' : List ℕ+} (h : μ.Perm μ') : ∀ (M : ℕ) (r : ℤ) (f : V), opWin μ M r f = opWin μ' M r f := by
  induction h with
  | nil => intro M r f; rfl
  | cons x _ ih =>
    intro M r f
    rw [opWin_cons, opWin_cons]
    simp only [ih]
  | swap x y μ =>
    intro M r f
    unfold opWin
    rw [sum_filter, sum_filter, List.length_cons, List.length_cons, List.length_cons, List.length_cons, sum_tup_succ', sum_tup_succ']
    simp only [sum_tup_succ']
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => sum_congr rfl fun ks _ => ?_
    have hc : (k' :: k :: ks).sum = -r ↔ (k :: k' :: ks).sum = -r := by
      simp only [List.sum_cons]; constructor <;> intro h <;> omega
    rw [if_congr hc rfl rfl, term_swap]
  | trans _ _ ih1 ih2 => intro M r f; rw [ih1, ih2]
theorem opMon_perm {μ μ' : List ℕ+} (h : μ.Perm μ') (r : ℤ) (f : V) : opMon μ r f = opMon μ' r f := by
  obtain ⟨E, M, hE, h1, h2⟩ := exists_window f r
  rw [opMon_eq_opWin hE μ h1 h2, opMon_eq_opWin hE μ' h1 h2, opWin_perm h]
theorem op_eq_sum (a : V) (r : ℤ) (f : V) {S : Finset (ℕ+ →₀ ℕ)} (hS : a.support ⊆ S) :
    op a r f = ∑ m ∈ S, coeff m a • opMon (Finsupp.toMultiset m).toList r f := by
  unfold op
  refine sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, zero_smul]
theorem op_tpow (μ : List ℕ+) (r : ℤ) (f : V) : op (tpow (μ : Multiset ℕ+)) r f = opMon μ r f := by
  unfold op tpow
  rw [support_monomial, if_neg one_ne_zero, sum_singleton, coeff_monomial, if_pos rfl, one_smul, Multiset.toFinsupp_toMultiset]
  exact opMon_perm (Multiset.coe_eq_coe.1 (Multiset.coe_toList _)) r f
theorem op_add_right (a : V) (r : ℤ) (f g : V) : op a r (f + g) = op a r f + op a r g := by
  unfold op
  rw [← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [opMon_add, smul_add]
theorem op_smul_right (a : V) (r : ℤ) (q : ℚ) (f : V) : op a r (q • f) = q • op a r f := by
  unfold op
  rw [smul_sum]
  exact sum_congr rfl fun m _ => by rw [opMon_smul, smul_comm]
theorem op_add_left (a a' : V) (r : ℤ) (f : V) : op (a + a') r f = op a r f + op a' r f := by
  rw [op_eq_sum (a + a') r f (S := a.support ∪ a'.support) support_add, op_eq_sum a r f (S := a.support ∪ a'.support) subset_union_left,
    op_eq_sum a' r f (S := a.support ∪ a'.support) subset_union_right, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [coeff_add, add_smul]
theorem op_smul_left (a : V) (r : ℤ) (q : ℚ) (f : V) : op (q • a) r f = q • op a r f := by
  rw [op_eq_sum (q • a) r f (S := a.support) support_smul, op_eq_sum a r f (S := a.support) (Subset.refl _), smul_sum]
  exact sum_congr rfl fun m _ => by rw [coeff_smul, smul_eq_mul, mul_smul]
end GeneralPieces.Ring
namespace GeneralPieces
open AppHalfPieces GeneralPieces.Ring
theorem opFacts : OpFacts where
  finite := finite_terms
  perm := fun _ _ r f h => opMon_perm h r f
  mono := op_tpow
  add_right := op_add_right
  smul_right := op_smul_right
  add_left := op_add_left
  smul_left := op_smul_left
end GeneralPieces
end
-- GeneralPieces.Ring.Op
section
namespace GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
theorem foldr_nabla_mem (l : List ℤ) (hl : ∀ k ∈ l, k ≠ 0) {E : ℤ} {f : V} (hf : f ∈ VE E) : l.foldr nabla f ∈ VE (E - l.sum) := by
  induction l with
  | nil => simpa using hf
  | cons k l ih =>
    rw [List.foldr_cons, List.sum_cons]
    have := nabla_mem (hl k (by simp)) (ih fun x hx => hl x (by simp [hx]))
    rwa [show E - l.sum - k = E - (k + l.sum) by ring] at this
theorem term_mem (μ : List ℕ+) (ks : List ℤ) {E : ℤ} {f : V} (hf : f ∈ VE E) : term μ ks f ∈ VE (E - ks.sum) := by
  obtain ⟨-, -, a3, -⟩ := filter_sums ks
  rw [term_eq]
  refine Submodule.smul_mem _ _ ?_
  have h1 := foldr_nabla_mem (ks.filter (0 < ·)) (fun k hk => (by simpa using (List.mem_filter.1 hk).2 : 0 < k).ne') hf
  have h2 := foldr_nabla_mem (ks.filter (· < 0)) (fun k hk => (by simpa using (List.mem_filter.1 hk).2 : k < 0).ne) h1
  rwa [show E - (ks.filter (0 < ·)).sum - (ks.filter (· < 0)).sum = E - ks.sum by rw [a3]; ring] at h2
theorem opMon_mem (μ : List ℕ+) (r : ℤ) {E : ℤ} {f : V} (hf : f ∈ VE E) : opMon μ r f ∈ VE (E + r) := by
  obtain ⟨E', M, hE, h1, h2⟩ := exists_window f r
  rw [opMon_eq_opWin hE μ h1 h2]
  refine Submodule.sum_mem _ fun ks hks => ?_
  have := term_mem μ ks hf
  rwa [(mem_filter.1 hks).2, sub_neg_eq_add] at this
theorem op_mem (a : V) (r : ℤ) {E : ℤ} {f : V} (hf : f ∈ VE E) : op a r f ∈ VE (E + r) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (opMon_mem _ r hf)
theorem op_eq_zero (a : V) (r : ℤ) {E : ℤ} {f : V} (hf : f ∈ VE E) (h : E + r < 0) : op a r f = 0 := by
  have := op_mem a r hf
  rwa [VE_neg h, Submodule.mem_bot] at this
theorem isInt_zero : IsInt 0 := fun m => ⟨0, by simp⟩
theorem isInt_add {f g : V} (hf : IsInt f) (hg : IsInt g) : IsInt (f + g) := fun m => by
  obtain ⟨z, hz⟩ := hf m
  obtain ⟨z', hz'⟩ := hg m
  exact ⟨z + z', by rw [coeff_add, hz, hz']; push_cast; rfl⟩
theorem isInt_sum {ι : Type} (s : Finset ι) (F : ι → V) (h : ∀ i ∈ s, IsInt (F i)) : IsInt (∑ i ∈ s, F i) :=
  sum_induction F IsInt (fun _ _ => isInt_add) isInt_zero h
theorem isInt_zsmul {f : V} (hf : IsInt f) (z : ℤ) : IsInt ((z : ℚ) • f) := fun m => by
  obtain ⟨z', hz'⟩ := hf m
  exact ⟨z * z', by rw [coeff_smul, hz', smul_eq_mul]; push_cast; rfl⟩
theorem isInt_nabla {f : V} (hf : IsInt f) (k : ℤ) : IsInt (nabla k f) := by
  unfold AppHalfPieces.nabla
  split_ifs
  · intro m
    rw [coeff_X_mul']
    split_ifs
    · exact hf _
    · exact ⟨0, by simp⟩
  · refine isInt_zsmul (fun m => ?_) k
    obtain ⟨z, hz⟩ := hf (m + Finsupp.single (pn k) 1)
    exact ⟨z * (m (pn k) + 1), by rw [coeff_pderiv, hz]; push_cast; rfl⟩
  · exact isInt_zero
theorem isInt_foldr {f : V} (hf : IsInt f) (l : List ℤ) : IsInt (l.foldr AppHalfPieces.nabla f) := by
  induction l with
  | nil => exact hf
  | cons k l ih => exact isInt_nabla ih k
theorem isInt_term {f : V} (hf : IsInt f) (μ : List ℕ+) (ks : List ℤ) : IsInt (term μ ks f) := by
  rw [term_eq]
  exact isInt_zsmul (isInt_foldr (isInt_foldr hf _) _) _
theorem isInt_opMon {f : V} (hf : IsInt f) (μ : List ℕ+) (r : ℤ) : IsInt (opMon μ r f) := by
  obtain ⟨E, M, hE, h1, h2⟩ := exists_window f r
  rw [opMon_eq_opWin hE μ h1 h2]
  exact isInt_sum _ _ fun ks _ => isInt_term hf μ ks
theorem isInt_op {a f : V} (ha : IsInt a) (hf : IsInt f) (r : ℤ) : IsInt (op a r f) :=
  isInt_sum _ _ fun m _ => by
    obtain ⟨z, hz⟩ := ha m
    rw [hz]
    exact isInt_zsmul (isInt_opMon hf _ r) z
theorem opMon_nil (r : ℤ) (f : V) : opMon [] r f = if r = 0 then f else 0 := by
  obtain ⟨E, M, hE, h1, h2⟩ := exists_window f r
  rw [opMon_eq_opWin hE [] h1 h2]
  unfold opWin
  rw [sum_filter]
  simp only [List.length_nil, ClauseBound.Boson.tup, sum_singleton]
  have ht : term [] [] f = f := by rw [term_eq, nordQ_nil]; simp [wtQ]
  by_cases hr : r = 0
  · rw [if_pos hr, if_pos (by rw [List.sum_nil]; omega), ht]
  · rw [if_neg hr, if_neg (by rw [List.sum_nil]; omega)]
theorem op_one (r : ℤ) (f : V) : op 1 r f = if r = 0 then f else 0 := by
  have h : (1 : V) = tpow (([] : List ℕ+) : Multiset ℕ+) := by simp [tpow]
  rw [h, op_tpow, opMon_nil]
end GeneralPieces.Ring
namespace GeneralPieces
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring
theorem o1 : O1 where
  maps := fun a r _ _ hf => op_mem a r hf
  zero := fun a r _ _ hf h => op_eq_zero a r hf h
  int := fun _ r _ ha hf => isInt_op ha hf r
  one := op_one
end GeneralPieces
end
-- GeneralPieces.Series.Rings
local instance (priority := high) {A : Type} [Semiring A] [Algebra ℚ A] :
    Algebra ℚ (HahnSeries ℤ A) := HahnSeries.instAlgebra
section
namespace GeneralPieces.Series
open LaurentPolynomial
abbrev L : Type := AddMonoidAlgebra ℚ (ℤ × ℤ)
abbrev S : Type := HahnSeries ℤ (LaurentPolynomial ℚ)
abbrev Lp : Type := S
abbrev Lm : Type := S
noncomputable def mo (x y : ℤ) : S := HahnSeries.single y (T x)
noncomputable def cf (f : S) (x y : ℤ) : ℚ := (f.coeff y).coeff x
theorem ext_cf {f g : S} (h : ∀ x y, cf f x y = cf g x y) : f = g := by
  ext y x
  exact h x y
@[simp] theorem cf_zero (x y : ℤ) : cf 0 x y = 0 := rfl
@[simp] theorem cf_add (f g : S) (x y : ℤ) : cf (f + g) x y = cf f x y + cf g x y := rfl
@[simp] theorem cf_neg (f : S) (x y : ℤ) : cf (-f) x y = -cf f x y := rfl
@[simp] theorem cf_sub (f g : S) (x y : ℤ) : cf (f - g) x y = cf f x y - cf g x y := rfl
@[simp] theorem cf_smul (r : ℚ) (f : S) (x y : ℤ) : cf (r • f) x y = r * cf f x y := rfl
theorem cf_mo (a b x y : ℤ) : cf (mo a b) x y = if x = a ∧ y = b then 1 else 0 := by
  unfold cf mo
  by_cases hy : y = b
  · subst hy
    simp [eq_comm]
  · rw [HahnSeries.coeff_single_of_ne hy]
    simp [hy]
theorem mo_zero : mo 0 0 = 1 := rfl
theorem mo_mul_mo (a b c d : ℤ) : mo a b * mo c d = mo (a + c) (b + d) := by
  unfold mo
  rw [HahnSeries.single_mul_single, T_add]
theorem cf_mo_mul (a b : ℤ) (f : S) (x y : ℤ) : cf (mo a b * f) x y = cf f (x - a) (y - b) := by
  unfold cf mo
  rw [HahnSeries.coeff_single_mul, T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x - a) (fun m _ => by constructor <;> intro h <;> omega), one_mul]
theorem cf_sum {α : Type} (s : Finset α) (g : α → S) (x y : ℤ) : cf (∑ c ∈ s, g c) x y = ∑ c ∈ s, cf (g c) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => simp [Finset.sum_insert hc, ih]
theorem diag_bddBelow (d : ℤ) (c : ℤ → ℚ) (j₀ : ℤ) :
    BddBelow (Function.support fun j : ℤ => if j₀ ≤ j then (C (c j) * T (d - j) : LaurentPolynomial ℚ) else 0) :=
  ⟨j₀, fun j hj => by
    by_contra h
    exact hj (if_neg h)⟩
noncomputable def diag (d : ℤ) (c : ℤ → ℚ) (j₀ : ℤ) : S :=
  HahnSeries.ofSuppBddBelow (fun j => if j₀ ≤ j then C (c j) * T (d - j) else 0) (diag_bddBelow d c j₀)
theorem cf_diag (d : ℤ) (c : ℤ → ℚ) (j₀ x y : ℤ) : cf (diag d c j₀) x y = if j₀ ≤ y ∧ x + y = d then c y else 0 := by
  unfold cf diag
  rw [HahnSeries.coeff_ofSuppBddBelow]
  by_cases h : j₀ ≤ y
  · rw [if_pos h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h2 : x + y = d
    · rw [if_pos (by omega), if_pos ⟨h, h2⟩]
    · rw [if_neg (by omega), if_neg (fun g => h2 g.2)]
  · rw [if_neg h, if_neg (fun g => h g.1)]
    rfl
noncomputable def moHom : Multiplicative (ℤ × ℤ) →* S where
  toFun p := mo p.toAdd.1 p.toAdd.2
  map_one' := mo_zero
  map_mul' _ _ := (mo_mul_mo _ _ _ _).symm
noncomputable def moHom' : Multiplicative (ℤ × ℤ) →* S where
  toFun p := mo p.toAdd.2 p.toAdd.1
  map_one' := mo_zero
  map_mul' _ _ := (mo_mul_mo _ _ _ _).symm
noncomputable def toP : L →ₐ[ℚ] Lp := AddMonoidAlgebra.lift ℚ S (ℤ × ℤ) moHom
noncomputable def toM : L →ₐ[ℚ] Lm := AddMonoidAlgebra.lift ℚ S (ℤ × ℤ) moHom'
noncomputable def cfP (f : Lp) (x y : ℤ) : ℚ := cf f x y
noncomputable def cfM (f : Lm) (x y : ℤ) : ℚ := cf f y x
noncomputable def W (x y : ℤ) : L := AddMonoidAlgebra.single (x, y) 1
theorem toP_single (x y : ℤ) (r : ℚ) : toP (AddMonoidAlgebra.single (x, y) r) = r • mo x y := AddMonoidAlgebra.lift_single _ _ _
theorem toM_single (x y : ℤ) (r : ℚ) : toM (AddMonoidAlgebra.single (x, y) r) = r • mo y x := AddMonoidAlgebra.lift_single _ _ _
theorem toP_W (x y : ℤ) : toP (W x y) = mo x y := by rw [W, toP_single, one_smul]
theorem toM_W (x y : ℤ) : toM (W x y) = mo y x := by rw [W, toM_single, one_smul]
theorem cfP_toP (F : L) (x y : ℤ) : cfP (toP F) x y = F.coeff (x, y) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [cfP]
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← hf, ← hg]
    rfl
  | single p r =>
    obtain ⟨a, b⟩ := p
    rw [toP_single, cfP, cf_smul, cf_mo, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : x = a ∧ y = b
    · rw [if_pos h, if_pos (by rw [h.1, h.2]), mul_one]
    · rw [if_neg h, if_neg (fun g => h ⟨(congrArg Prod.fst g).symm, (congrArg Prod.snd g).symm⟩), mul_zero]
theorem cfM_toM (F : L) (x y : ℤ) : cfM (toM F) x y = F.coeff (x, y) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [cfM]
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← hf, ← hg]
    rfl
  | single p r =>
    obtain ⟨a, b⟩ := p
    rw [toM_single, cfM, cf_smul, cf_mo, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : y = b ∧ x = a
    · rw [if_pos h, if_pos (by rw [h.1, h.2]), mul_one]
    · rw [if_neg h, if_neg (fun g => h ⟨(congrArg Prod.snd g).symm, (congrArg Prod.fst g).symm⟩), mul_zero]
theorem toP_injective : Function.Injective toP := fun F G h => by
  ext ⟨x, y⟩
  rw [← cfP_toP, ← cfP_toP, h]
noncomputable def eps : S := diag (-1) (fun _ => 1) 0
theorem cf_sub_mul (f : S) (x y : ℤ) : cf ((mo 1 0 - mo 0 1) * f) x y = cf f (x - 1) y - cf f x (y - 1) := by
  rw [sub_mul, cf_sub, cf_mo_mul, cf_mo_mul, sub_zero, sub_zero]
theorem cf_one (x y : ℤ) : cf 1 x y = if x = 0 ∧ y = 0 then 1 else 0 := by rw [← mo_zero, cf_mo]
theorem sub_mul_eps : (mo 1 0 - mo 0 1) * eps = 1 := by
  refine ext_cf fun x y => ?_
  rw [cf_sub_mul, eps, cf_diag, cf_diag, cf_one]
  split_ifs <;> first | rfl | omega | norm_num
noncomputable def dW : L := W 1 0 - W 0 1
noncomputable def epsP : Lp := eps
noncomputable def epsM : Lm := -eps
theorem toP_dW : toP dW = mo 1 0 - mo 0 1 := by rw [dW, map_sub, toP_W, toP_W]
theorem toM_dW : toM dW = -(mo 1 0 - mo 0 1) := by rw [dW, map_sub, toM_W, toM_W, neg_sub]
theorem dW_mul_epsP : toP dW * epsP = 1 := by rw [toP_dW, epsP, sub_mul_eps]
theorem dW_mul_epsM : toM dW * epsM = 1 := by
  rw [toM_dW, epsM]
  linear_combination sub_mul_eps
theorem eps_pow_succ (N : ℕ) : eps ^ (N + 1) = diag (-(N : ℤ) - 1) (fun j => ((j.toNat + N).choose N : ℚ)) 0 := by
  induction N with
  | zero =>
    rw [zero_add, pow_one, eps]
    refine ext_cf fun x y => ?_
    rw [cf_diag, cf_diag]
    simp
  | succ N ih =>
    have key : (mo 1 0 - mo 0 1) * diag (-((N + 1 : ℕ) : ℤ) - 1) (fun j => ((j.toNat + (N + 1)).choose (N + 1) : ℚ)) 0 = eps ^ (N + 1) := by
      rw [ih]
      refine ext_cf fun x y => ?_
      rw [cf_sub_mul, cf_diag, cf_diag, cf_diag]
      by_cases hd : x + y = -(N : ℤ) - 1
      · rcases lt_trichotomy y 0 with hy | hy | hy
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
        · subst hy
          rw [if_pos ⟨le_refl _, by push_cast; omega⟩, if_neg (by omega), if_pos ⟨le_refl _, hd⟩]
          simp
        · obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = n + 1 := ⟨(y - 1).toNat, by omega⟩
          rw [if_pos ⟨by omega, by push_cast; omega⟩, if_pos ⟨by omega, by push_cast; omega⟩, if_pos ⟨by omega, hd⟩]
          have e1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
          have e2 : ((n : ℤ) + 1 - 1).toNat = n := by omega
          rw [e1, e2, show n + 1 + (N + 1) = (n + 1 + N) + 1 by ring, Nat.choose_succ_succ, show n + 1 + N = n + (N + 1) by ring]
          push_cast
          ring
      · rw [if_neg (fun g => hd (by have := g.2; push_cast at this; omega)), if_neg (fun g => hd (by have := g.2; push_cast at this; omega)),
          if_neg (fun g => hd g.2), sub_zero]
    calc eps ^ (N + 1 + 1) = eps ^ (N + 1) * eps := pow_succ _ _
      _ = ((mo 1 0 - mo 0 1) * eps) * diag (-((N + 1 : ℕ) : ℤ) - 1) (fun j => ((j.toNat + (N + 1)).choose (N + 1) : ℚ)) 0 := by rw [← key]; ring
      _ = _ := by rw [sub_mul_eps, one_mul]
end GeneralPieces.Series
end
-- GeneralPieces.Series.Deriv
section
namespace GeneralPieces.Series
open LaurentPolynomial
section Twist
variable {R : Type} [CommRing R]
def twist (D : ℤ → R →+ R) (f : HahnSeries ℤ R) : HahnSeries ℤ R where
  coeff y := D y (f.coeff y)
  isPWO_support' := f.isPWO_support.mono fun y hy h => hy (by simp [h])
theorem support_twist (D : ℤ → R →+ R) (f : HahnSeries ℤ R) : (twist D f).support ⊆ f.support :=
  fun y hy h => hy (by simp [twist, h])
theorem twist_mul (D : ℤ → R →+ R) (hD : ∀ i j a b, D (i + j) (a * b) = D i a * b + a * D j b) (f g : HahnSeries ℤ R) :
    twist D (f * g) = twist D f * g + f * twist D g := by
  ext y
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (support_twist D f),
    HahnSeries.coeff_mul_right' g.isPWO_support (support_twist D g), ← Finset.sum_add_distrib]
  change D y ((f * g).coeff y) = _
  rw [HahnSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h : ij.1 + ij.2 = y := (Finset.mem_antidiagonal.1 hij).2.2
  rw [← h, hD]
  rfl
end Twist
noncomputable def thI : LaurentPolynomial ℚ →+ LaurentPolynomial ℚ where
  toFun p := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.coeff.support (fun x => (x : ℚ) * p.coeff x) fun x h => by
    rw [Finsupp.mem_support_iff]
    exact right_ne_zero_of_mul h)
  map_zero' := by ext x; simp
  map_add' p q := by ext x; simp [mul_add]
theorem coeff_thI (p : LaurentPolynomial ℚ) (x : ℤ) : (thI p).coeff x = x * p.coeff x := rfl
theorem thI_single (a : ℤ) (r : ℚ) : thI (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single a ((a : ℚ) * r) := by
  ext x
  rw [coeff_thI, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]
theorem thI_mul (p q : LaurentPolynomial ℚ) : thI (p * q) = thI p * q + p * thI q := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, map_add, hf, hg, map_add]; ring
  | single a r =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add]; ring
    | single b s =>
      rw [thI_single, thI_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, thI_single,
        ← AddMonoidAlgebra.single_add]
      congr 1
      push_cast
      ring
noncomputable def thU (f : S) : S := twist (fun _ => thI) f
noncomputable def thV (f : S) : S := twist (fun y => (y : ℚ) • AddMonoidHom.id _) f
theorem cf_thU (f : S) (x y : ℤ) : cf (thU f) x y = x * cf f x y := rfl
theorem cf_thV (f : S) (x y : ℤ) : cf (thV f) x y = y * cf f x y := rfl
theorem thU_mul (f g : S) : thU (f * g) = thU f * g + f * thU g := twist_mul _ (fun _ _ a b => thI_mul a b) f g
theorem thV_mul (f g : S) : thV (f * g) = thV f * g + f * thV g :=
  twist_mul _ (fun i j a b => by
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
    push_cast
    rw [add_smul, smul_mul_assoc, mul_smul_comm]) f g
theorem thU_add (f g : S) : thU (f + g) = thU f + thU g := ext_cf fun x y => by simp [cf_thU, mul_add]
theorem thV_add (f g : S) : thV (f + g) = thV f + thV g := ext_cf fun x y => by simp [cf_thV, mul_add]
theorem thU_smul (r : ℚ) (f : S) : thU (r • f) = r • thU f := ext_cf fun x y => by simp [cf_thU, mul_left_comm]
theorem thV_smul (r : ℚ) (f : S) : thV (r • f) = r • thV f := ext_cf fun x y => by simp [cf_thV, mul_left_comm]
noncomputable def du : Derivation ℚ S S :=
  Derivation.mk'
    { toFun := fun f => mo (-1) 0 * thU f
      map_add' := fun f g => by rw [thU_add, mul_add]
      map_smul' := fun r f => by rw [thU_smul, mul_smul_comm, RingHom.id_apply] }
    fun a b => by
      change mo (-1) 0 * thU (a * b) = a • (mo (-1) 0 * thU b) + b • (mo (-1) 0 * thU a)
      rw [thU_mul, smul_eq_mul, smul_eq_mul]
      ring
noncomputable def dv : Derivation ℚ S S :=
  Derivation.mk'
    { toFun := fun f => mo 0 (-1) * thV f
      map_add' := fun f g => by rw [thV_add, mul_add]
      map_smul' := fun r f => by rw [thV_smul, mul_smul_comm, RingHom.id_apply] }
    fun a b => by
      change mo 0 (-1) * thV (a * b) = a • (mo 0 (-1) * thV b) + b • (mo 0 (-1) * thV a)
      rw [thV_mul, smul_eq_mul, smul_eq_mul]
      ring
theorem cf_du (f : S) (x y : ℤ) : cf (du f) x y = ((x : ℚ) + 1) * cf f (x + 1) y := by
  change cf (mo (-1) 0 * thU f) x y = _
  rw [cf_mo_mul, cf_thU, sub_neg_eq_add, sub_zero]
  push_cast
  rfl
theorem cf_dv (f : S) (x y : ℤ) : cf (dv f) x y = ((y : ℚ) + 1) * cf f x (y + 1) := by
  change cf (mo 0 (-1) * thV f) x y = _
  rw [cf_mo_mul, cf_thV, sub_neg_eq_add, sub_zero]
  push_cast
  rfl
theorem du_mo (a b : ℤ) : du (mo a b) = (a : ℚ) • mo (a - 1) b := by
  refine ext_cf fun x y => ?_
  rw [cf_du, cf_smul, cf_mo, cf_mo]
  by_cases h : x = a - 1 ∧ y = b
  · rw [if_pos h, if_pos ⟨by omega, h.2⟩, h.1]
    push_cast
    ring
  · rw [if_neg h, if_neg (fun g => h ⟨by omega, g.2⟩), mul_zero, mul_zero]
theorem dv_mo (a b : ℤ) : dv (mo a b) = (b : ℚ) • mo a (b - 1) := by
  refine ext_cf fun x y => ?_
  rw [cf_dv, cf_smul, cf_mo, cf_mo]
  by_cases h : x = a ∧ y = b - 1
  · rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2]
    push_cast
    ring
  · rw [if_neg h, if_neg (fun g => h ⟨g.1, by omega⟩), mul_zero, mul_zero]
theorem du_sub : du (mo 1 0 - mo 0 1) = 1 := by
  rw [map_sub, du_mo, du_mo, sub_self, mo_zero]
  simp
theorem dv_sub : dv (mo 1 0 - mo 0 1) = -1 := by
  rw [map_sub, dv_mo, dv_mo, sub_self, mo_zero]
  simp
theorem eps_mul_sub : eps * (mo 1 0 - mo 0 1) = 1 := by rw [mul_comm, sub_mul_eps]
theorem du_eps : du eps = -eps ^ 2 := by
  rw [du.leibniz_of_mul_eq_one eps_mul_sub, du_sub, smul_eq_mul, mul_one]
theorem dv_eps : dv eps = eps ^ 2 := by
  rw [dv.leibniz_of_mul_eq_one eps_mul_sub, dv_sub, smul_eq_mul]
  ring
noncomputable def d1P : Derivation ℚ Lp Lp := du
noncomputable def d2P : Derivation ℚ Lp Lp := dv
noncomputable def d1M : Derivation ℚ Lm Lm := dv
noncomputable def d2M : Derivation ℚ Lm Lm := du
theorem d1P_epsP : d1P epsP = -epsP ^ 2 := du_eps
theorem d2P_epsP : d2P epsP = epsP ^ 2 := dv_eps
theorem d1M_epsM : d1M epsM = -epsM ^ 2 := by
  rw [epsM, d1M, map_neg, dv_eps]
  ring
theorem d2M_epsM : d2M epsM = epsM ^ 2 := by
  rw [epsM, d2M, map_neg, du_eps]
  ring
section Abstract
variable {A : Type} [CommRing A] [Algebra ℚ A]
theorem iter_smul (D : Derivation ℚ A A) (a : ℕ) (r : ℚ) (z : A) : D^[a] (r • z) = r • D^[a] z := by
  induction a generalizing z with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply, D.map_smul, ih, Function.iterate_succ_apply]
theorem deriv_pow (D : Derivation ℚ A A) {ε : A} {s : ℚ} (h : D ε = s • ε ^ 2) (m : ℕ) : D (ε ^ m) = (s * m) • ε ^ (m + 1) := by
  rcases m with _ | m
  · simp
  · rw [D.leibniz_pow, h, Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← pow_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm s]
theorem iter_pos (D : Derivation ℚ A A) {ε : A} (h : D ε = ε ^ 2) (b m : ℕ) :
    (m.factorial : ℚ) • D^[b] (ε ^ (m + 1)) = ((m + b).factorial : ℚ) • ε ^ (m + 1 + b) := by
  induction b generalizing m with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, deriv_pow D (s := 1) (by rw [one_smul, h]), iter_smul, smul_smul, one_mul]
    have e : (m.factorial : ℚ) * ((m + 1 : ℕ) : ℚ) = ((m + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [e, ih (m + 1), show m + 1 + b = m + (b + 1) by omega, show m + 1 + 1 + b = m + 1 + (b + 1) by omega]
theorem iter_neg (D : Derivation ℚ A A) {ε : A} (h : D ε = -ε ^ 2) (a m : ℕ) :
    D^[a] (ε ^ m) = ((a.factorial : ℚ) * (Ring.choose (-(m : ℤ)) a : ℤ)) • ε ^ (m + a) := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, deriv_pow D (s := -1) (by rw [neg_one_smul, h]), iter_smul, ih (m + 1), smul_smul,
      show m + 1 + a = m + (a + 1) by omega]
    congr 1
    have e := congrArg (Int.cast : ℤ → ℚ) (ClauseBound.Boson.Scalars.succ_mul_choose (-(m : ℤ)) a)
    push_cast at e
    rw [Nat.factorial_succ]
    push_cast
    rw [show (-((m : ℤ) + 1)) = -(m : ℤ) - 1 by ring]
    linear_combination (a.factorial : ℚ) * (-e)
theorem displayGamma (D₁ D₂ : Derivation ℚ A A) {ε : A} (h₁ : D₁ ε = -ε ^ 2) (h₂ : D₂ ε = ε ^ 2) {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (1 / (((j - 1).factorial : ℚ) * ((n - 1).factorial : ℚ))) • D₁^[j - 1] (D₂^[n - 1] (ε ^ 2)) = (ClauseBound.Boson.Gam j n : ℚ) • ε ^ (j + n) := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have e := iter_pos D₂ h₂ b 1
  rw [Nat.factorial_one, Nat.cast_one, one_smul] at e
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, e, iter_smul, iter_neg D₁ h₁, smul_smul, smul_smul,
    show 1 + 1 + b + a = a + 1 + (b + 1) by omega]
  congr 1
  have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  rw [ClauseBound.Boson.Gam, Nat.add_sub_cancel, show 1 + b = b + 1 by omega, Nat.factorial_succ]
  push_cast
  rw [show (-(2 + (b : ℤ))) = -((b : ℤ) + 1) - 1 by ring]
  field_simp
end Abstract
theorem displayGamma_P {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (1 / (((j - 1).factorial : ℚ) * ((n - 1).factorial : ℚ))) • d1P^[j - 1] (d2P^[n - 1] (epsP ^ 2)) = (ClauseBound.Boson.Gam j n : ℚ) • epsP ^ (j + n) :=
  displayGamma d1P d2P d1P_epsP d2P_epsP hj hn
theorem displayGamma_M {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (1 / (((j - 1).factorial : ℚ) * ((n - 1).factorial : ℚ))) • d1M^[j - 1] (d2M^[n - 1] (epsM ^ 2)) = (ClauseBound.Boson.Gam j n : ℚ) • epsM ^ (j + n) :=
  displayGamma d1M d2M d1M_epsM d2M_epsM hj hn
noncomputable def ser (p q : ℕ) (c : ℤ → ℚ) : S := diag (-((p : ℤ) + q)) (fun y => c (y + q)) (1 - q)
theorem cf_ser (p q : ℕ) (c : ℤ → ℚ) (x y : ℤ) : cf (ser p q c) x y = if 1 ≤ y + q ∧ x + y = -((p : ℤ) + q) then c (y + q) else 0 := by
  rw [ser, cf_diag]
  exact if_congr (by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩) rfl rfl
theorem ser_congr (p q : ℕ) {c c' : ℤ → ℚ} (h : ∀ k, c k = c' k) : ser p q c = ser p q c' := by
  rw [funext h]
theorem smul_ser (r : ℚ) (p q : ℕ) (c : ℤ → ℚ) : r • ser p q c = ser p q fun k => r * c k := by
  refine ext_cf fun x y => ?_
  rw [cf_smul, cf_ser, cf_ser]
  split_ifs
  · rfl
  · rw [mul_zero]
theorem du_ser (p q : ℕ) (c : ℤ → ℚ) : du (ser p q c) = ser (p + 1) q fun k => (-(k : ℚ) - p) * c k := by
  refine ext_cf fun x y => ?_
  rw [cf_du, cf_ser, cf_ser]
  by_cases h : 1 ≤ y + q ∧ x + y = -(((p + 1 : ℕ) : ℤ) + q)
  · have h2 := h.2
    push_cast at h2
    rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    have e : (x : ℚ) = -((p : ℚ) + 1 + q) - y := by
      have : x = -((p : ℤ) + 1 + q) - y := by omega
      exact_mod_cast this
    rw [e]
    push_cast
    ring
  · rw [if_neg h, if_neg (fun g => h ⟨g.1, by have := g.2; push_cast; omega⟩), mul_zero]
theorem dv_ser (p q : ℕ) (c : ℤ → ℚ) : dv (ser p q c) = ser p (q + 1) fun k => ((k : ℚ) - q) * c k := by
  refine ext_cf fun x y => ?_
  rw [cf_dv, cf_ser, cf_ser]
  have e : y + 1 + (q : ℤ) = y + ((q + 1 : ℕ) : ℤ) := by push_cast; ring
  by_cases h : 1 ≤ y + ((q + 1 : ℕ) : ℤ) ∧ x + y = -((p : ℤ) + ((q + 1 : ℕ) : ℤ))
  · have h2 := h.2
    push_cast at h2
    rw [if_pos h, if_pos ⟨by rw [e]; exact h.1, by omega⟩, e]
    push_cast
    ring
  · rw [if_neg h, if_neg (fun g => h ⟨by rw [← e]; exact g.1, by have := g.2; push_cast; omega⟩), mul_zero]
theorem du_iter_ser (a p q : ℕ) (c : ℤ → ℚ) :
    du^[a] (ser p q c) = ser (p + a) q fun k => (a.factorial : ℚ) * (Ring.choose (-k - (p : ℤ)) a : ℤ) * c k := by
  induction a generalizing p c with
  | zero => exact ser_congr _ _ fun k => by simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, du_ser, ih, show p + 1 + a = p + (a + 1) by omega]
    refine ser_congr _ _ fun k => ?_
    have e := congrArg (Int.cast : ℤ → ℚ) (ClauseBound.Boson.Scalars.succ_mul_choose (-k - (p : ℤ)) a)
    push_cast at e
    rw [Nat.factorial_succ, show -k - ((p + 1 : ℕ) : ℤ) = -k - (p : ℤ) - 1 by push_cast; ring]
    push_cast
    linear_combination (-(a.factorial : ℚ) * c k) * e
theorem dv_iter_ser (b p q : ℕ) (c : ℤ → ℚ) :
    dv^[b] (ser p q c) = ser p (q + b) fun k => (b.factorial : ℚ) * (Ring.choose (k - (q : ℤ)) b : ℤ) * c k := by
  induction b generalizing q c with
  | zero => exact ser_congr _ _ fun k => by simp
  | succ b ih =>
    rw [Function.iterate_succ_apply, dv_ser, ih, show q + 1 + b = q + (b + 1) by omega]
    refine ser_congr _ _ fun k => ?_
    have e := congrArg (Int.cast : ℤ → ℚ) (ClauseBound.Boson.Scalars.succ_mul_choose (k - (q : ℤ)) b)
    push_cast at e
    rw [Nat.factorial_succ, show k - ((q + 1 : ℕ) : ℤ) = k - (q : ℤ) - 1 by push_cast; ring]
    push_cast
    linear_combination (-(b.factorial : ℚ) * c k) * e
theorem dv_eps_eq : dv eps = ser 1 1 fun k => (k : ℚ) := by
  refine ext_cf fun x y => ?_
  rw [cf_dv, eps, cf_diag, cf_ser]
  by_cases h : 1 ≤ y + ((1 : ℕ) : ℤ) ∧ x + y = -(((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ))
  · have h1 := h.1
    have h2 := h.2
    push_cast at h1 h2
    rw [if_pos h, if_pos ⟨by omega, by omega⟩]
    push_cast
    ring
  · rw [if_neg h]
    by_cases h' : 0 ≤ y + 1 ∧ x + (y + 1) = -1
    · have hy : y = -1 := by
        by_contra hne
        exact h ⟨by push_cast; omega, by push_cast; omega⟩
      rw [hy]
      norm_num
    · rw [if_neg h', mul_zero]
noncomputable def sumP (j n : ℕ) (c : ℤ → ℚ) : Lp := ser j n c
noncomputable def sumM (j n : ℕ) (c : ℤ → ℚ) : Lm := ser n j c
theorem cfP_sumP (j n : ℕ) (c : ℤ → ℚ) (x y : ℤ) : cfP (sumP j n c) x y = if 1 ≤ y + n ∧ x + y = -((j : ℤ) + n) then c (y + n) else 0 := cf_ser j n c x y
theorem epsP_sq : epsP ^ 2 = d2P epsP ∧ d2P epsP = sumP 1 1 fun k => (k : ℚ) := ⟨d2P_epsP.symm, dv_eps_eq⟩
theorem epsM_sq : epsM ^ 2 = -d1M epsM ∧ -d1M epsM = sumM 1 1 fun k => (k : ℚ) :=
  ⟨by rw [d1M_epsM, neg_neg], by rw [epsM, d1M, map_neg, neg_neg]; exact dv_eps_eq⟩
theorem leftGamma_P {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (1 / (((j - 1).factorial : ℚ) * ((n - 1).factorial : ℚ))) • d1P^[j - 1] (d2P^[n - 1] (epsP ^ 2)) =
      sumP j n fun k => (k : ℚ) * (Ring.choose (-k - 1) (j - 1) : ℤ) * (Ring.choose (k - 1) (n - 1) : ℤ) := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  rw [epsP_sq.1, epsP_sq.2, Nat.add_sub_cancel, Nat.add_sub_cancel, sumP, sumP, d1P, d2P, dv_iter_ser, du_iter_ser, smul_ser,
    Nat.add_comm 1 a, Nat.add_comm 1 b]
  refine ser_congr _ _ fun k => ?_
  push_cast
  field_simp
theorem leftGamma_M {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (1 / (((j - 1).factorial : ℚ) * ((n - 1).factorial : ℚ))) • d1M^[j - 1] (d2M^[n - 1] (epsM ^ 2)) =
      sumM j n fun k => (k : ℚ) * (Ring.choose (k - 1) (j - 1) : ℤ) * (Ring.choose (-k - 1) (n - 1) : ℤ) := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  rw [epsM_sq.1, epsM_sq.2, Nat.add_sub_cancel, Nat.add_sub_cancel, sumM, sumM, d1M, d2M, du_iter_ser, dv_iter_ser, smul_ser,
    Nat.add_comm 1 a, Nat.add_comm 1 b]
  refine ser_congr _ _ fun k => ?_
  push_cast
  field_simp
theorem kappa_sum {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (sumP j n fun k => (k : ℚ) * (Ring.choose (-k - 1) (j - 1) : ℤ) * (Ring.choose (k - 1) (n - 1) : ℤ)) = (ClauseBound.Boson.Gam j n : ℚ) • epsP ^ (j + n) := by
  rw [← leftGamma_P hj hn, displayGamma_P hj hn]
theorem kappa'_sum {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (sumM j n fun k => (k : ℚ) * (Ring.choose (k - 1) (j - 1) : ℤ) * (Ring.choose (-k - 1) (n - 1) : ℤ)) = (ClauseBound.Boson.Gam j n : ℚ) • epsM ^ (j + n) := by
  rw [← leftGamma_M hj hn, displayGamma_M hj hn]
end GeneralPieces.Series
end
-- GeneralPieces.Series.Expansion
section
namespace GeneralPieces.Series
open ClauseBound.Boson
theorem mul2_eq_zero (a b : List ℕ) (r : ℤ) {r' : ℤ} (π : Multiset ℕ) {σ : Multiset ℕ} (h : (σ.sum : ℤ) + r' < 0) : mul2 a r b r' π σ = 0 := by
  rw [mul2, Pz, if_neg (by omega), Finset.sum_empty]
noncomputable def fP (a b : List ℕ) (π σ : Multiset ℕ) : Lp :=
  diag (-((a.sum : ℤ) + b.sum)) (fun j => (mul2 a (-j - b.sum) b (j + b.sum) π σ : ℚ)) (-(σ.sum : ℤ) - b.sum)
noncomputable def fM (a b : List ℕ) (π σ : Multiset ℕ) : Lm :=
  diag (-((a.sum : ℤ) + b.sum)) (fun j => (mul2 b (-j - a.sum) a (j + a.sum) π σ : ℚ)) (-(σ.sum : ℤ) - a.sum)
theorem cfP_fP (a b : List ℕ) (π σ : Multiset ℕ) (x y : ℤ) :
    cfP (fP a b π σ) x y = if x + y = -((a.sum : ℤ) + b.sum) then (mul2 a (x + a.sum) b (y + b.sum) π σ : ℚ) else 0 := by
  rw [cfP, fP, cf_diag]
  by_cases h : x + y = -((a.sum : ℤ) + b.sum)
  · rw [if_pos h, show -y - (b.sum : ℤ) = x + a.sum by omega]
    by_cases h2 : -(σ.sum : ℤ) - b.sum ≤ y
    · rw [if_pos ⟨h2, h⟩]
    · rw [if_neg (fun g => h2 g.1), mul2_eq_zero a b _ π (by omega), Int.cast_zero]
  · rw [if_neg h, if_neg (fun g => h g.2)]
theorem cfM_fM (a b : List ℕ) (π σ : Multiset ℕ) (x y : ℤ) :
    cfM (fM a b π σ) x y = if x + y = -((a.sum : ℤ) + b.sum) then (mul2 b (y + b.sum) a (x + a.sum) π σ : ℚ) else 0 := by
  rw [cfM, fM, cf_diag]
  by_cases h : x + y = -((a.sum : ℤ) + b.sum)
  · rw [if_pos h, show -x - (a.sum : ℤ) = y + b.sum by omega]
    by_cases h2 : -(σ.sum : ℤ) - a.sum ≤ x
    · rw [if_pos ⟨h2, by omega⟩]
    · rw [if_neg (fun g => h2 g.1), mul2_eq_zero b a _ π (by omega), Int.cast_zero]
  · rw [if_neg h, if_neg (fun g => h (by omega))]
structure Expansion (a b : List ℕ) (G : ℚ) (π σ : Multiset ℕ) where
  terms : List (ℚ × ℕ × L)
  le : ∀ c ∈ terms, c.2.1 ≤ a.sum + b.sum
  plus : fP a b π σ = (terms.map fun c => c.1 • (epsP ^ c.2.1 * toP c.2.2)).sum
  minus : fM a b π σ = (terms.map fun c => c.1 • (epsM ^ c.2.1 * toM c.2.2)).sum
  top : ∀ c ∈ terms, c.2.1 = a.sum + b.sum → c.2.2 = if π = σ then 1 else 0
  tot : ((terms.filter fun c => c.2.1 = a.sum + b.sum).map fun c => c.1).sum = G
  vac : π = 0 → σ = 0 → ∀ c ∈ terms, c.2.1 < a.sum + b.sum → c.2.2 = 0
def StExpansion : Prop := ∀ a b : List ℕ, Pos a → Pos b → ∃ G : ℚ, ∀ π σ : Multiset ℕ, 0 ∉ π → 0 ∉ σ → Nonempty (Expansion a b G π σ)
end GeneralPieces.Series
end
-- GeneralPieces.GenF.Exp
section
namespace GeneralPieces.GenF
open Finset MvPowerSeries
variable {X R : Type} [CommRing R] [Algebra ℚ R]
theorem sum_triangle {M : Type} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) (h : ∀ i j, N ≤ i + j → F i j = 0) :
    ∑ n ∈ range N, ∑ p ∈ antidiagonal n, F p.1 p.2 = ∑ i ∈ range N, ∑ j ∈ range N, F i j := by
  rw [← sum_product' (range N) (range N) F]
  have h1 : ∑ p ∈ range N ×ˢ range N, F p.1 p.2 = ∑ p ∈ (range N ×ˢ range N) with p.1 + p.2 < N, F p.1 p.2 := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rfl
    · exact h p.1 p.2 (by omega)
  rw [h1, ← sum_fiberwise_of_maps_to (t := range N) (g := fun p : ℕ × ℕ => p.1 + p.2) fun p hp => mem_range.2 (mem_filter.1 hp).2]
  refine sum_congr rfl fun n hn => sum_congr ?_ fun _ _ => rfl
  have hn' := mem_range.1 hn
  ext p
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, mem_filter, mem_product, mem_range]
  omega
noncomputable def expN (N : ℕ) (w : MvPowerSeries X R) : MvPowerSeries X R := ∑ n ∈ range N, ((n.factorial : ℚ)⁻¹) • w ^ n
noncomputable def expW (w : MvPowerSeries X R) : MvPowerSeries X R := fun α => coeff α (expN (α.degree + 1) w)
theorem coeff_expW_def (w : MvPowerSeries X R) (α : X →₀ ℕ) : coeff α (expW w) = coeff α (expN (α.degree + 1) w) := rfl
theorem coeff_rat_smul (α : X →₀ ℕ) (q : ℚ) (f : MvPowerSeries X R) : coeff α (q • f) = q • coeff α f := map_rat_smul (coeff α) q f
omit [Algebra ℚ R] in
theorem coeff_pow_eq_zero {w : MvPowerSeries X R} (hw : constantCoeff w = 0) {α : X →₀ ℕ} {n : ℕ} (h : α.degree < n) : coeff α (w ^ n) = 0 :=
  coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rw [pow_one, hw]) (by omega)
theorem coeff_expW {w : MvPowerSeries X R} (hw : constantCoeff w = 0) {α : X →₀ ℕ} {N : ℕ} (h : α.degree < N) : coeff α (expW w) = coeff α (expN N w) := by
  rw [coeff_expW_def]
  unfold expN
  rw [map_sum, map_sum]
  refine sum_subset (range_subset_range.2 (by omega)) fun n _ hn => ?_
  rw [coeff_rat_smul, coeff_pow_eq_zero hw (by simpa using hn), smul_zero]
omit [Algebra ℚ R] in
theorem coeff_mul_congr {f f' g g' : MvPowerSeries X R} {α : X →₀ ℕ} (hf : ∀ β : X →₀ ℕ, β.degree ≤ α.degree → coeff β f = coeff β f')
    (hg : ∀ β : X →₀ ℕ, β.degree ≤ α.degree → coeff β g = coeff β g') : coeff α (f * g) = coeff α (f' * g') := by
  classical
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have h := congrArg Finsupp.degree (mem_antidiagonal.1 hp)
  rw [map_add] at h
  rw [hf p.1 (by omega), hg p.2 (by omega)]
omit [Algebra ℚ R] in
theorem coeff_pow_mul_pow_eq_zero {a b : MvPowerSeries X R} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) {α : X →₀ ℕ} {i j : ℕ}
    (h : α.degree < i + j) : coeff α (a ^ i * b ^ j) = 0 := by
  classical
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have h' := congrArg Finsupp.degree (mem_antidiagonal.1 hp)
  rw [map_add] at h'
  by_cases h1 : p.1.degree < i
  · rw [coeff_pow_eq_zero ha h1, zero_mul]
  · rw [coeff_pow_eq_zero hb (by omega : p.2.degree < j), mul_zero]
theorem constantCoeff_expW (w : MvPowerSeries X R) : constantCoeff (expW w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expW_def]
  simp [expN]
theorem add_pow_div (a b : MvPowerSeries X R) (n : ℕ) :
    ((n.factorial : ℚ)⁻¹) • (a + b) ^ n = ∑ p ∈ antidiagonal n, ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹) • (a ^ p.1 * b ^ p.2) := by
  rw [(Commute.all a b).add_pow', smul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hn := mem_antidiagonal.1 hp
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [hn, ← Nat.choose_symm_of_eq_add hn.symm] at h
  have h' : ((n.choose p.1 : ℕ) : ℚ) * p.1.factorial * p.2.factorial = n.factorial := by exact_mod_cast h
  have h1 : (p.1.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (p.2.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  linarith
theorem expW_add {a b : MvPowerSeries X R} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) : expW (a + b) = expW a * expW b := by
  ext α
  have hab : constantCoeff (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  rw [coeff_mul_congr (f' := expN (α.degree + 1) a) (g' := expN (α.degree + 1) b) (fun β hβ => coeff_expW ha (by omega)) fun β hβ => coeff_expW hb (by omega),
    coeff_expW_def]
  unfold expN
  rw [sum_mul_sum, map_sum, map_sum]
  simp only [add_pow_div, map_sum, smul_mul_smul_comm]
  refine sum_triangle (α.degree + 1) (fun i j => coeff α (((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • (a ^ i * b ^ j))) fun i j hij => ?_
  rw [coeff_rat_smul, coeff_pow_mul_pow_eq_zero ha hb (by omega), smul_zero]
theorem map_expN {Y R' : Type} [CommRing R'] [Algebra ℚ R'] (Φ : MvPowerSeries X R →+* MvPowerSeries Y R') (N : ℕ) (w : MvPowerSeries X R) :
    Φ (expN N w) = expN N (Φ w) := by
  unfold expN
  rw [map_sum]
  exact sum_congr rfl fun n _ => by rw [map_rat_smul, map_pow]
theorem map_expW {R' : Type} [CommRing R'] [Algebra ℚ R'] (φ : R →+* R') (w : MvPowerSeries X R) : map φ (expW w) = expW (map φ w) := by
  ext α
  rw [coeff_map, coeff_expW_def, coeff_expW_def, ← map_expN, coeff_map]
theorem hom_expW (Φ : MvPowerSeries X R →+* MvPowerSeries X R)
    (hΦ : ∀ (α : X →₀ ℕ) (f g : MvPowerSeries X R), (∀ β : X →₀ ℕ, β.degree ≤ α.degree → coeff β f = coeff β g) → coeff α (Φ f) = coeff α (Φ g))
    {w : MvPowerSeries X R} (hw : constantCoeff w = 0) : Φ (expW w) = expW (Φ w) := by
  ext α
  rw [hΦ α (expW w) (expN (α.degree + 1) w) fun β hβ => coeff_expW hw (by omega), map_expN, coeff_expW_def]
noncomputable def twF (wt : (X →₀ ℕ) →+ ℕ) (ε : R) (f : MvPowerSeries X ℚ) : MvPowerSeries X R := fun α => algebraMap ℚ R (coeff α f) * ε ^ wt α
theorem coeff_twF (wt : (X →₀ ℕ) →+ ℕ) (ε : R) (f : MvPowerSeries X ℚ) (α : X →₀ ℕ) : coeff α (twF wt ε f) = algebraMap ℚ R (coeff α f) * ε ^ wt α := rfl
noncomputable def tw (wt : (X →₀ ℕ) →+ ℕ) (ε : R) : MvPowerSeries X ℚ →+* MvPowerSeries X R where
  toFun := twF wt ε
  map_one' := by
    classical
    ext α
    rw [coeff_twF, coeff_one, coeff_one]
    split_ifs with h
    · rw [h, map_zero, pow_zero, map_one, mul_one]
    · rw [map_zero, zero_mul]
  map_mul' f g := by
    classical
    ext α
    rw [coeff_twF, coeff_mul, coeff_mul, map_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [coeff_twF, coeff_twF, ← mem_antidiagonal.1 hp, map_add, pow_add, map_mul]
    ring
  map_zero' := by
    ext α
    rw [coeff_twF, map_zero, map_zero, map_zero, zero_mul]
  map_add' f g := by
    ext α
    rw [coeff_twF, map_add, map_add, map_add, add_mul, coeff_twF, coeff_twF]
theorem coeff_tw (wt : (X →₀ ℕ) →+ ℕ) (ε : R) (f : MvPowerSeries X ℚ) (α : X →₀ ℕ) : coeff α (tw wt ε f) = algebraMap ℚ R (coeff α f) * ε ^ wt α := rfl
theorem expW_tw (wt : (X →₀ ℕ) →+ ℕ) (ε : R) (q : MvPowerSeries X ℚ) : expW (tw wt ε q) = tw wt ε (expW q) := by
  ext α
  rw [coeff_expW_def, ← map_expN, coeff_tw, coeff_tw, coeff_expW_def]
theorem coeff_expW_of_weight (wt : (X →₀ ℕ) →+ ℕ) (ε : R) (q : MvPowerSeries X ℚ) {w : MvPowerSeries X R}
    (hw : ∀ α, coeff α w = algebraMap ℚ R (coeff α q) * ε ^ wt α) (α : X →₀ ℕ) : coeff α (expW w) = algebraMap ℚ R (coeff α (expW q)) * ε ^ wt α := by
  have h : w = tw wt ε q := by ext β; rw [hw, coeff_tw]
  rw [h, expW_tw, coeff_tw]
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Taylor
section
namespace GeneralPieces.GenF
open Finset MvPowerSeries
variable {X A : Type} [CommRing A] [Algebra ℚ A]
def Low (d : ℕ) (f : MvPowerSeries X A) : Prop := ∀ β : X →₀ ℕ, β.degree < d → coeff β f = 0
omit [Algebra ℚ A] in
theorem Low.mul {i j : ℕ} {f g : MvPowerSeries X A} (hf : Low i f) (hg : Low j g) : Low (i + j) (f * g) := fun α h => by
  classical
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have h' := congrArg Finsupp.degree (mem_antidiagonal.1 hp)
  rw [map_add] at h'
  by_cases h1 : p.1.degree < i
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]
theorem sub_single_add {β : X →₀ ℕ} {v : X} (hv : v ∈ β.support) : β - Finsupp.single v 1 + Finsupp.single v 1 = β :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)))
theorem degree_sub_single {β : X →₀ ℕ} {v : X} (hv : v ∈ β.support) : (β - Finsupp.single v 1).degree + 1 = β.degree := by
  have h := congrArg Finsupp.degree (sub_single_add hv)
  rwa [map_add, Finsupp.degree_single] at h
noncomputable def mapE (D : A →ₗ[ℚ] A) : MvPowerSeries X A →ₗ[ℚ] MvPowerSeries X A where
  toFun f := fun α => D (coeff α f)
  map_add' f g := by
    ext α
    show D (coeff α (f + g)) = D (coeff α f) + D (coeff α g)
    rw [map_add, map_add]
  map_smul' q f := by
    ext α
    show D (coeff α (q • f)) = q • D (coeff α f)
    rw [coeff_rat_smul, map_smul]
theorem coeff_mapE (D : A →ₗ[ℚ] A) (f : MvPowerSeries X A) (α : X →₀ ℕ) : coeff α (mapE D f) = D (coeff α f) := rfl
noncomputable def opX (O : X → A →ₗ[ℚ] A) : MvPowerSeries X A →ₗ[ℚ] MvPowerSeries X A where
  toFun f := fun α => ∑ v ∈ α.support, O v (coeff (α - Finsupp.single v 1) f)
  map_add' f g := by
    ext α
    show ∑ v ∈ α.support, O v (coeff (α - Finsupp.single v 1) (f + g)) =
      ∑ v ∈ α.support, O v (coeff (α - Finsupp.single v 1) f) + ∑ v ∈ α.support, O v (coeff (α - Finsupp.single v 1) g)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [map_add, map_add]
  map_smul' q f := by
    ext α
    show ∑ v ∈ α.support, O v (coeff (α - Finsupp.single v 1) (q • f)) = q • ∑ v ∈ α.support, O v (coeff (α - Finsupp.single v 1) f)
    rw [smul_sum]
    exact sum_congr rfl fun v _ => by rw [coeff_rat_smul, map_smul]
theorem coeff_opX (O : X → A →ₗ[ℚ] A) (f : MvPowerSeries X A) (α : X →₀ ℕ) :
    coeff α (opX O f) = ∑ v ∈ α.support, O v (coeff (α - Finsupp.single v 1) f) := rfl
theorem Low.opX {d : ℕ} {f : MvPowerSeries X A} (hf : Low d f) (O : X → A →ₗ[ℚ] A) : Low (d + 1) (GenF.opX O f) := fun β h => by
  rw [coeff_opX]
  refine sum_eq_zero fun v hv => ?_
  have := degree_sub_single hv
  rw [hf _ (by omega), map_zero]
theorem Low.iterate {d : ℕ} {f : MvPowerSeries X A} (hf : Low d f) (O : X → A →ₗ[ℚ] A) (n : ℕ) : Low (d + n) ((GenF.opX O)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.opX O
omit [Algebra ℚ A] in
theorem low_zero (f : MvPowerSeries X A) : Low 0 f := fun _ h => absurd h (Nat.not_lt_zero _)
theorem coeff_iterate_eq_zero (O : X → A →ₗ[ℚ] A) (f : MvPowerSeries X A) {α : X →₀ ℕ} {n : ℕ} (h : α.degree < n) : coeff α ((opX O)^[n] f) = 0 :=
  (low_zero f).iterate O n α (by omega)
theorem coeff_opX_eq (O : X → A →ₗ[ℚ] A) (f : MvPowerSeries X A) {α : X →₀ ℕ} {s : Finset X} (hs : α.support ⊆ s) :
    coeff α (opX O f) = coeff α (∑ v ∈ s, MvPowerSeries.X v * mapE (O v) f) := by
  classical
  have h : ∀ v, coeff α (MvPowerSeries.X v * mapE (O v) f) = if v ∈ α.support then O v (coeff (α - Finsupp.single v 1) f) else 0 := fun v => by
    rw [X_def, coeff_monomial_mul, one_mul, coeff_mapE]
    refine if_congr ?_ rfl rfl
    rw [Finsupp.single_le_iff, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero]
  rw [coeff_opX, map_sum]
  simp only [h]
  rw [sum_ite_mem, inter_eq_right.2 hs]
def IsDer {B : Type} [CommRing B] [Algebra ℚ B] (D : B →ₗ[ℚ] B) : Prop := ∀ a b, D (a * b) = a * D b + D a * b
theorem mapE_mul {D : A →ₗ[ℚ] A} (hD : IsDer D) : IsDer (mapE (X := X) D) := fun f g => by
  classical
  ext α
  rw [coeff_mapE, map_add, coeff_mul, coeff_mul, coeff_mul, map_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [hD, coeff_mapE, coeff_mapE]
theorem opX_mul {O : X → A →ₗ[ℚ] A} (hO : ∀ v, IsDer (O v)) : IsDer (opX O) := fun f g => by
  classical
  ext α
  have h1 : ∑ v ∈ α.support, MvPowerSeries.X v * mapE (O v) (f * g) =
      f * ∑ v ∈ α.support, MvPowerSeries.X v * mapE (O v) g + (∑ v ∈ α.support, MvPowerSeries.X v * mapE (O v) f) * g := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [mapE_mul (hO v)]; ring
  have hsub : ∀ p ∈ antidiagonal α, p.1.support ⊆ α.support ∧ p.2.support ⊆ α.support := fun p hp => by
    have h := mem_antidiagonal.1 hp
    exact ⟨Finsupp.support_mono (h ▸ le_self_add), Finsupp.support_mono (h ▸ le_add_self)⟩
  rw [coeff_opX_eq O (f * g) (Subset.refl _), h1, map_add, map_add, coeff_mul, coeff_mul, coeff_mul, coeff_mul]
  congr 1
  · exact sum_congr rfl fun p hp => by rw [coeff_opX_eq O g (hsub p hp).2]
  · exact sum_congr rfl fun p hp => by rw [coeff_opX_eq O f (hsub p hp).1]
theorem iterate_mul {B : Type} [CommRing B] [Algebra ℚ B] {D : B →ₗ[ℚ] B} (hD : IsDer D) (n : ℕ) (a b : B) :
    D^[n] (a * b) = ∑ p ∈ antidiagonal n, n.choose p.1 • (D^[p.1] a * D^[p.2] b) := by
  have hD' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := B) (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hD', smul_add, sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
theorem iterate_mul_div {B : Type} [CommRing B] [Algebra ℚ B] {D : B →ₗ[ℚ] B} (hD : IsDer D) (n : ℕ) (a b : B) :
    ((n.factorial : ℚ)⁻¹) • D^[n] (a * b) = ∑ p ∈ antidiagonal n, ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹) • (D^[p.1] a * D^[p.2] b) := by
  rw [iterate_mul hD, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hn := mem_antidiagonal.1 hp
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [hn, ← Nat.choose_symm_of_eq_add hn.symm] at h
  have h' : ((n.choose p.1 : ℕ) : ℚ) * p.1.factorial * p.2.factorial = n.factorial := by exact_mod_cast h
  have h1 : (p.1.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (p.2.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  linarith
noncomputable def opN (O : X → A →ₗ[ℚ] A) (N : ℕ) (f : MvPowerSeries X A) : MvPowerSeries X A := ∑ n ∈ range N, ((n.factorial : ℚ)⁻¹) • (opX O)^[n] f
noncomputable def expOp (O : X → A →ₗ[ℚ] A) (f : MvPowerSeries X A) : MvPowerSeries X A := fun α => coeff α (opN O (α.degree + 1) f)
theorem coeff_expOp_def (O : X → A →ₗ[ℚ] A) (f : MvPowerSeries X A) (α : X →₀ ℕ) : coeff α (expOp O f) = coeff α (opN O (α.degree + 1) f) := rfl
theorem coeff_expOp (O : X → A →ₗ[ℚ] A) (f : MvPowerSeries X A) {α : X →₀ ℕ} {N : ℕ} (h : α.degree < N) : coeff α (expOp O f) = coeff α (opN O N f) := by
  rw [coeff_expOp_def]
  unfold opN
  rw [map_sum, map_sum]
  refine sum_subset (range_subset_range.2 (by omega)) fun n _ hn => ?_
  rw [coeff_rat_smul, coeff_iterate_eq_zero O f (by simpa using hn), smul_zero]
theorem iterate_add (O : X → A →ₗ[ℚ] A) (n : ℕ) (f g : MvPowerSeries X A) : (opX O)^[n] (f + g) = (opX O)^[n] f + (opX O)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]
theorem iterate_smul (O : X → A →ₗ[ℚ] A) (n : ℕ) (q : ℚ) (f : MvPowerSeries X A) : (opX O)^[n] (q • f) = q • (opX O)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
theorem opN_add (O : X → A →ₗ[ℚ] A) (N : ℕ) (f g : MvPowerSeries X A) : opN O N (f + g) = opN O N f + opN O N g := by
  unfold opN
  rw [← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [iterate_add, smul_add]
theorem expOp_add (O : X → A →ₗ[ℚ] A) (f g : MvPowerSeries X A) : expOp O (f + g) = expOp O f + expOp O g := by
  ext α
  rw [map_add, coeff_expOp_def, coeff_expOp_def, coeff_expOp_def, opN_add, map_add]
theorem expOp_smul (O : X → A →ₗ[ℚ] A) (q : ℚ) (f : MvPowerSeries X A) : expOp O (q • f) = q • expOp O f := by
  ext α
  rw [coeff_rat_smul, coeff_expOp_def, coeff_expOp_def]
  unfold opN
  rw [← coeff_rat_smul, smul_sum]
  congr 1
  exact sum_congr rfl fun n _ => by rw [iterate_smul, smul_comm]
theorem expOp_zero (O : X → A →ₗ[ℚ] A) : expOp O 0 = 0 := by
  have := expOp_smul O 0 0
  simpa using this
theorem expOp_mul {O : X → A →ₗ[ℚ] A} (hO : ∀ v, IsDer (O v)) (f g : MvPowerSeries X A) : expOp O (f * g) = expOp O f * expOp O g := by
  ext α
  rw [coeff_mul_congr (f' := opN O (α.degree + 1) f) (g' := opN O (α.degree + 1) g) (fun β hβ => coeff_expOp O f (by omega)) fun β hβ => coeff_expOp O g (by omega),
    coeff_expOp_def]
  unfold opN
  rw [sum_mul_sum, map_sum, map_sum]
  simp only [iterate_mul_div (opX_mul hO), map_sum, smul_mul_smul_comm]
  refine sum_triangle (α.degree + 1) (fun i j => coeff α (((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • ((opX O)^[i] f * (opX O)^[j] g))) fun i j hij => ?_
  have h := ((low_zero f).iterate O i).mul ((low_zero g).iterate O j) α (by omega)
  rw [coeff_rat_smul, h, smul_zero]
theorem expOp_of_sq_zero (O : X → A →ₗ[ℚ] A) {f : MvPowerSeries X A} (h : opX O (opX O f) = 0) : expOp O f = f + opX O f := by
  ext α
  rw [coeff_expOp O f (N := α.degree + 2) (by omega)]
  unfold opN
  have hz : ∀ n, (opX O)^[n + 2] f = 0 := fun n => by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [sum_range_succ', sum_range_succ', sum_eq_zero fun n _ => by rw [hz, smul_zero]]
  simp [add_comm]
theorem expOp_of_zero (O : X → A →ₗ[ℚ] A) {f : MvPowerSeries X A} (h : opX O f = 0) : expOp O f = f := by
  rw [expOp_of_sq_zero O (by rw [h, map_zero]), h, add_zero]
theorem IsDer.one {B : Type} [CommRing B] [Algebra ℚ B] {D : B →ₗ[ℚ] B} (hD : IsDer D) : D 1 = 0 := by
  have h := hD 1 1
  rw [mul_one, one_mul, mul_one] at h
  exact left_eq_add.1 h
theorem expOp_one {O : X → A →ₗ[ℚ] A} (hO : ∀ v, IsDer (O v)) : expOp O 1 = 1 := expOp_of_zero O (opX_mul hO).one
noncomputable def expOpHom (O : X → A →ₗ[ℚ] A) (hO : ∀ v, IsDer (O v)) : MvPowerSeries X A →+* MvPowerSeries X A where
  toFun := expOp O
  map_one' := expOp_one hO
  map_mul' := expOp_mul hO
  map_zero' := expOp_zero O
  map_add' := expOp_add O
theorem coeff_expOp_congr (O : X → A →ₗ[ℚ] A) (α : X →₀ ℕ) (f g : MvPowerSeries X A) (h : ∀ β : X →₀ ℕ, β.degree ≤ α.degree → coeff β f = coeff β g) :
    coeff α (expOp O f) = coeff α (expOp O g) := by
  have hl : Low (α.degree + 1) (f - g) := fun β hβ => by rw [map_sub, h β (by omega), sub_self]
  have h0 : coeff α (expOp O (f - g)) = 0 := by
    rw [coeff_expOp_def]
    unfold opN
    rw [map_sum]
    exact sum_eq_zero fun n _ => by rw [coeff_rat_smul, hl.iterate O n α (by omega), smul_zero]
  have h1 : f = (f - g) + g := (sub_add_cancel f g).symm
  rw [h1, expOp_add, map_add, h0, zero_add]
theorem expOp_expW {O : X → A →ₗ[ℚ] A} (hO : ∀ v, IsDer (O v)) {w : MvPowerSeries X A} (hw : constantCoeff w = 0) : expOp O (expW w) = expW (expOp O w) :=
  hom_expW (expOpHom O hO) (coeff_expOp_congr O) hw
theorem constantCoeff_expOp (O : X → A →ₗ[ℚ] A) (f : MvPowerSeries X A) : constantCoeff (expOp O f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_expOp_def]
  simp [opN]
noncomputable def lin (b : X → A) : MvPowerSeries X A := fun α => if α.degree = 1 then ∑ v ∈ α.support, b v else 0
omit [Algebra ℚ A] in
theorem coeff_lin (b : X → A) (α : X →₀ ℕ) : coeff α (lin b) = if α.degree = 1 then ∑ v ∈ α.support, b v else 0 := rfl
omit [Algebra ℚ A] in
theorem constantCoeff_lin (b : X → A) : constantCoeff (lin b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lin, map_zero, if_neg zero_ne_one]
theorem isDer_derivation (d : Derivation ℚ A A) : IsDer d.toLinearMap := fun a b => by
  show d (a * b) = a * d b + d a * b
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
noncomputable def mapD (d : Derivation ℚ A A) : MvPowerSeries X A →ₗ[ℚ] MvPowerSeries X A := mapE d.toLinearMap
theorem coeff_mapD (d : Derivation ℚ A A) (f : MvPowerSeries X A) (α : X →₀ ℕ) : coeff α (mapD d f) = d (coeff α f) := rfl
noncomputable def dsum (D : X → Derivation ℚ A A) : MvPowerSeries X A →ₗ[ℚ] MvPowerSeries X A := opX fun i => (D i).toLinearMap
theorem coeff_dsum (D : X → Derivation ℚ A A) (f : MvPowerSeries X A) (α : X →₀ ℕ) :
    coeff α (dsum D f) = ∑ i ∈ α.support, D i (coeff (α - Finsupp.single i 1) f) := rfl
noncomputable def expD (D : X → Derivation ℚ A A) : MvPowerSeries X A →+* MvPowerSeries X A :=
  expOpHom (fun i => (D i).toLinearMap) fun i => isDer_derivation (D i)
theorem expD_of_zero (D : X → Derivation ℚ A A) {w : MvPowerSeries X A} (h : ∀ i α, D i (coeff α w) = 0) : expD D w = w := by
  refine expOp_of_zero _ ?_
  ext α
  rw [coeff_opX, map_zero]
  exact sum_eq_zero fun i _ => h i _
theorem expD_of_sq_zero (D : X → Derivation ℚ A A) {w : MvPowerSeries X A} (h : ∀ i j α, D i (D j (coeff α w)) = 0) : expD D w = w + dsum D w := by
  refine expOp_of_sq_zero _ ?_
  ext α
  rw [coeff_opX, map_zero]
  refine sum_eq_zero fun i _ => ?_
  rw [coeff_opX, map_sum]
  exact sum_eq_zero fun j _ => h i j _
theorem expD_expW (D : X → Derivation ℚ A A) {w : MvPowerSeries X A} (hw : constantCoeff w = 0) : expD D (expW w) = expW (expD D w) :=
  expOp_expW (fun i => isDer_derivation (D i)) hw
theorem constantCoeff_expD (D : X → Derivation ℚ A A) (f : MvPowerSeries X A) : constantCoeff (expD D f) = constantCoeff f := constantCoeff_expOp _ f
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Defs
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
abbrev Lu : Type := LaurentPolynomial ℚ
abbrev Vu : Type := MvPolynomial ℕ Lu
abbrev Tv : Type := HahnSeries ℤ Vu
abbrev X : Type := ℕ ⊕ ℕ
abbrev W : Type := MvPowerSeries X Tv
abbrev PS : Type := MvPowerSeries X S
noncomputable def emb : S →+* Tv where
  toFun f := f.map (MvPolynomial.C : Lu →+* Vu)
  map_one' := HahnSeries.map_one (MvPolynomial.C : Lu →+* Vu).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (MvPolynomial.C : Lu →+* Vu).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (MvPolynomial.C : Lu →+* Vu).toZeroHom
  map_add' _ _ := HahnSeries.map_add (MvPolynomial.C : Lu →+* Vu).toAddMonoidHom
noncomputable def embW : PS →+* W := MvPowerSeries.map emb
noncomputable def tT (k : ℕ) : Tv := HahnSeries.C (MvPolynomial.X k)
noncomputable def bra (σ : Multiset ℕ) (f : Tv) : S := f.map (MvPolynomial.coeffAddMonoidHom (Multiset.toFinsupp σ) : Vu →+ Lu)
noncomputable def braW (σ : Multiset ℕ) (w : W) : PS := fun α => bra σ (MvPowerSeries.coeff α w)
def xi (rd : Bool) (n : ℕ) : X := if rd then Sum.inr n else Sum.inl n
def xo (rd : Bool) (n : ℕ) : X := if rd then Sum.inl n else Sum.inr n
def z0 {R : Type} [Zero R] (f : ℕ → R) : ℕ → R := fun n => if n = 0 then 0 else f n
def sel {R : Type} [Zero R] (rd : Bool) (f g : ℕ → R) : X → R := if rd then Sum.elim (z0 g) (z0 f) else Sum.elim (z0 f) (z0 g)
noncomputable def bil {R : Type} [Semiring R] (q : X → X → R) : MvPowerSeries X R :=
  fun α => if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, q i i' else 0
theorem JpV_bddBelow (n : ℕ) :
    BddBelow (Function.support fun y : ℤ => if 0 ≤ y then (MvPolynomial.C (C (bet n (y + n) : ℚ)) * MvPolynomial.X (y + n).toNat : Vu) else 0) :=
  ⟨0, fun y hy => by
    by_contra h
    exact hy (if_neg h)⟩
noncomputable def JpV (n : ℕ) : Tv :=
  HahnSeries.ofSuppBddBelow (fun y : ℤ => if 0 ≤ y then MvPolynomial.C (C (bet n (y + n) : ℚ)) * MvPolynomial.X (y + n).toNat else 0) (JpV_bddBelow n)
noncomputable def JpU (E n : ℕ) : Vu := ∑ l ∈ Finset.Icc 1 E, MvPolynomial.C (C (bet n l : ℚ) * T (l - n)) * MvPolynomial.X l
noncomputable def JmU (n : ℕ) : Derivation Lu Vu Vu :=
  MvPolynomial.mkDerivation Lu fun k => MvPolynomial.C (C ((k : ℚ) * (bet n (-(k : ℤ)) : ℚ)) * T (-(k : ℤ) - n))
noncomputable def sfB' (rd : Bool) (k : ℕ) : PS := lin (sel rd 0 (fun n => (bet n (-(k : ℤ)) : ℚ) • mo 0 (-(k : ℤ) - n)))
noncomputable def Bp (rd : Bool) : W := lin (sel rd 0 JpV)
noncomputable def Ap (rd : Bool) (E : ℕ) : W := lin (sel rd (fun n => HahnSeries.C (JpU E n)) 0)
noncomputable def ket (rd : Bool) (σ' : Multiset ℕ) : W := (σ'.map fun k => MvPowerSeries.C (tT k) + (k : ℚ) • embW (sfB' rd k)).prod
noncomputable def kapS (p q : ℕ) : S := sumP p q fun k => (k : ℚ) * (Ring.choose (-k - 1) (p - 1) : ℤ) * (Ring.choose (k - 1) (q - 1) : ℤ)
noncomputable def kap (rd : Bool) : PS := bil fun i i' => sel rd (fun p => sel rd 0 (fun q => kapS p q) i') 0 i
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Hahn
section
namespace GeneralPieces.GenF
open Finset HahnSeries
variable {A : Type} [CommRing A] [Algebra ℚ A]
noncomputable def hmap (d : Derivation ℚ A A) : HahnSeries ℤ A →ₗ[ℚ] HahnSeries ℤ A where
  toFun f := f.map d
  map_add' f g := by
    ext y
    simp
  map_smul' q f := by
    ext y
    simp
theorem coeff_hmap (d : Derivation ℚ A A) (f : HahnSeries ℤ A) (y : ℤ) : (hmap d f).coeff y = d (f.coeff y) := rfl
theorem support_hmap (d : Derivation ℚ A A) (f : HahnSeries ℤ A) : (hmap d f).support ⊆ f.support := fun y hy => by
  rw [mem_support] at hy ⊢
  intro h
  exact hy (by rw [coeff_hmap, h, map_zero])
noncomputable def hder (d : Derivation ℚ A A) : Derivation ℚ (HahnSeries ℤ A) (HahnSeries ℤ A) :=
  Derivation.mk' (hmap d) fun f g => by
    ext y
    rw [coeff_hmap, smul_eq_mul, smul_eq_mul, coeff_add, mul_comm g, coeff_mul, coeff_mul_right' g.isPWO_support (support_hmap d g),
      coeff_mul_left' f.isPWO_support (support_hmap d f), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_hmap, coeff_hmap, mul_comm (g.coeff p.2)]
theorem coeff_hder (d : Derivation ℚ A A) (f : HahnSeries ℤ A) (y : ℤ) : (hder d f).coeff y = d (f.coeff y) := rfl
theorem hder_comm {d d' : Derivation ℚ A A} (h : ∀ a, d (d' a) = d' (d a)) (f : HahnSeries ℤ A) : hder d (hder d' f) = hder d' (hder d f) := by
  ext y
  rw [coeff_hder, coeff_hder, coeff_hder, coeff_hder, h]
theorem hder_single (d : Derivation ℚ A A) (y : ℤ) (a : A) : hder d (single y a) = single y (d a) := by
  ext z
  rw [coeff_hder]
  by_cases h : z = y
  · rw [h, coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne h, coeff_single_of_ne h, map_zero]
theorem hder_C (d : Derivation ℚ A A) (a : A) : hder d (HahnSeries.C a) = HahnSeries.C (d a) := hder_single d 0 a
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.PDeriv
section
namespace GeneralPieces.GenF
open Finset MvPowerSeries
variable {X A : Type} [CommRing A] [Algebra ℚ A]
theorem degree_add_single (α : X →₀ ℕ) (i : X) : (α + Finsupp.single i 1).degree = α.degree + 1 := by
  rw [map_add, Finsupp.degree_single]
theorem inv_factorial_succ_mul (n : ℕ) : (((n + 1).factorial : ℚ)⁻¹) * ((n + 1 : ℕ) : ℚ) = ((n.factorial : ℚ)⁻¹) := by
  have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp
theorem pderiv_expN (i : X) (N : ℕ) (w : MvPowerSeries X A) : pderiv A i (expN (N + 1) w) = pderiv A i w * expN N w := by
  unfold expN
  rw [sum_range_succ', map_add, map_sum, mul_sum]
  have h0 : pderiv A i (((Nat.factorial 0 : ℚ)⁻¹) • w ^ 0) = 0 := by rw [map_rat_smul, pow_zero, pderiv_one, smul_zero]
  rw [h0, add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [map_rat_smul, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_factorial_succ_mul,
    mul_smul_comm, mul_comm]
theorem pderiv_expW (i : X) {w : MvPowerSeries X A} (hw : constantCoeff w = 0) : pderiv A i (expW w) = pderiv A i w * expW w := by
  ext α
  rw [coeff_pderiv, coeff_expW hw (N := α.degree + 1 + 1) (by rw [degree_add_single]; omega), ← coeff_pderiv, pderiv_expN]
  exact coeff_mul_congr (fun _ _ => rfl) fun β hβ => (coeff_expW hw (by omega)).symm
theorem pderiv_mapE (D : A →ₗ[ℚ] A) (i : X) (f : MvPowerSeries X A) : pderiv A i (mapE D f) = mapE D (pderiv A i f) := by
  ext α
  rw [coeff_pderiv, coeff_mapE, coeff_mapE, coeff_pderiv]
  have h : ∀ c : A, c * ((α i : A) + 1) = (α i + 1) • c := fun c => by rw [nsmul_eq_mul]; push_cast; ring
  rw [h, h, map_nsmul]
theorem pderiv_opX (O : X → A →ₗ[ℚ] A) (i : X) (f : MvPowerSeries X A) : pderiv A i (opX O f) = opX O (pderiv A i f) + mapE (O i) f := by
  classical
  ext α
  have hs1 : (α + Finsupp.single i 1).support ⊆ insert i α.support := by
    refine Finsupp.support_add.trans (union_subset (subset_insert _ _) ?_)
    exact Finsupp.support_single_subset.trans (singleton_subset_iff.2 (mem_insert_self _ _))
  have h : ∀ v, pderiv A i (MvPowerSeries.X v * mapE (O v) f) = MvPowerSeries.X v * mapE (O v) (pderiv A i f) + if v = i then mapE (O v) f else 0 := fun v => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_mapE]
    split_ifs with hv
    · rw [hv, pderiv_X_self, mul_one]
    · rw [pderiv_X_of_ne hv, mul_zero]
  rw [coeff_pderiv, coeff_opX_eq O f hs1, ← coeff_pderiv, map_sum]
  simp only [h]
  rw [sum_add_distrib, sum_ite_eq' _ i, if_pos (mem_insert_self _ _), map_add, map_add, ← coeff_opX_eq O _ (subset_insert _ _)]
theorem mapE_opX {O : X → A →ₗ[ℚ] A} (hc : ∀ v v' a, O v (O v' a) = O v' (O v a)) (i : X) (f : MvPowerSeries X A) : mapE (O i) (opX O f) = opX O (mapE (O i) f) := by
  ext α
  rw [coeff_mapE, coeff_opX, coeff_opX, map_sum]
  exact sum_congr rfl fun v _ => by rw [hc, coeff_mapE]
theorem mapE_iterate {O : X → A →ₗ[ℚ] A} (hc : ∀ v v' a, O v (O v' a) = O v' (O v a)) (i : X) (n : ℕ) (f : MvPowerSeries X A) :
    mapE (O i) ((opX O)^[n] f) = (opX O)^[n] (mapE (O i) f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mapE_opX hc, ih]
theorem pderiv_iterate {O : X → A →ₗ[ℚ] A} (hc : ∀ v v' a, O v (O v' a) = O v' (O v a)) (i : X) (n : ℕ) (f : MvPowerSeries X A) :
    pderiv A i ((opX O)^[n + 1] f) = (opX O)^[n + 1] (pderiv A i f) + (n + 1) • (opX O)^[n] (mapE (O i) f) := by
  induction n with
  | zero =>
    rw [zero_add, one_smul]
    exact pderiv_opX O i f
  | succ n ih =>
    rw [Function.iterate_succ_apply', pderiv_opX, ih, map_add, map_nsmul, mapE_iterate hc, ← Function.iterate_succ_apply' (opX O), ← Function.iterate_succ_apply' (opX O),
      add_assoc, ← succ_nsmul]
theorem pderiv_opN {O : X → A →ₗ[ℚ] A} (hc : ∀ v v' a, O v (O v' a) = O v' (O v a)) (i : X) (N : ℕ) (f : MvPowerSeries X A) :
    pderiv A i (opN O (N + 1) f) = opN O (N + 1) (pderiv A i f) + opN O N (mapE (O i) f) := by
  unfold opN
  rw [sum_range_succ', sum_range_succ' (fun n => ((n.factorial : ℚ)⁻¹) • (opX O)^[n] (pderiv A i f)), map_add, map_sum, add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun n _ => ?_
    rw [map_rat_smul, pderiv_iterate hc, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_factorial_succ_mul]
  · rw [map_rat_smul]
    rfl
theorem pderiv_expOp {O : X → A →ₗ[ℚ] A} (hc : ∀ v v' a, O v (O v' a) = O v' (O v a)) (i : X) (f : MvPowerSeries X A) :
    pderiv A i (expOp O f) = expOp O (pderiv A i f) + expOp O (mapE (O i) f) := by
  ext α
  rw [coeff_pderiv, coeff_expOp O f (N := α.degree + 1 + 1) (by rw [degree_add_single]; omega), ← coeff_pderiv, pderiv_opN hc, map_add, map_add,
    ← coeff_expOp O _ (by omega), ← coeff_expOp O _ (by omega)]
theorem pderiv_expD {D : X → Derivation ℚ A A} (hc : ∀ i j a, D i (D j a) = D j (D i a)) (i : X) (w : MvPowerSeries X A) :
    pderiv A i (expD D w) = expD D (pderiv A i w) + expD D (mapD (D i) w) :=
  pderiv_expOp (O := fun i => (D i).toLinearMap) hc i w
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Coeff
section
namespace GeneralPieces.GenF
open Finset MvPowerSeries
variable {X A : Type} [CommRing A] [Algebra ℚ A]
noncomputable def fac (α : X →₀ ℕ) : ℚ := α.prod fun _ m => (m.factorial : ℚ)
theorem fac_zero : fac (0 : X →₀ ℕ) = 1 := Finsupp.prod_zero_index
theorem fac_add_single (α : X →₀ ℕ) (i : X) : fac (α + Finsupp.single i 1) = ((α i : ℚ) + 1) * fac α := by
  classical
  have hs1 : (α + Finsupp.single i 1).support ⊆ insert i α.support := by
    refine Finsupp.support_add.trans (union_subset (subset_insert _ _) ?_)
    exact Finsupp.support_single_subset.trans (singleton_subset_iff.2 (mem_insert_self _ _))
  have key : ∀ β : X →₀ ℕ, β.support ⊆ insert i α.support → fac β = ∏ v ∈ insert i α.support, ((β v).factorial : ℚ) :=
    fun β h => Finsupp.prod_of_support_subset β h _ fun _ _ => by simp
  have h2 : ∏ v ∈ (insert i α.support).erase i, ((((α + Finsupp.single i 1 : X →₀ ℕ)) v).factorial : ℚ) = ∏ v ∈ (insert i α.support).erase i, ((α v).factorial : ℚ) :=
    prod_congr rfl fun v hv => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hv), add_zero]
  rw [key _ hs1, key α (subset_insert _ _), ← mul_prod_erase _ _ (mem_insert_self i _), ← mul_prod_erase _ (fun v => ((α v).factorial : ℚ)) (mem_insert_self i _), h2,
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring
theorem induction_single {p : (X →₀ ℕ) → Prop} (h0 : p 0) (hs : ∀ α i, p α → p (α + Finsupp.single i 1)) (α : X →₀ ℕ) : p α := by
  induction h : α.degree generalizing α with
  | zero => rw [(Finsupp.degree_eq_zero_iff α).1 h]; exact h0
  | succ n ih =>
    have hne : α.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp at h
    obtain ⟨i, hi⟩ := hne
    rw [← sub_single_add hi]
    exact hs _ i (ih _ (by have := degree_sub_single hi; omega))
theorem mul_natCast_succ (a : A) (n : ℕ) : a * ((n : A) + 1) = ((n : ℚ) + 1) • a := by
  rw [Algebra.smul_def, map_add, map_natCast, map_one, mul_comm]
omit [Algebra ℚ A] in
theorem pderiv_lin (c : X → A) (i : X) : pderiv A i (lin c) = C (c i) := by
  classical
  ext α
  rw [coeff_pderiv, coeff_lin, degree_add_single, coeff_C]
  by_cases h : α = 0
  · subst h
    rw [map_zero, zero_add, if_pos rfl, zero_add, Finsupp.support_single i one_ne_zero, sum_singleton, if_pos rfl]
    simp
  · have h' : α.degree ≠ 0 := fun h0 => h ((Finsupp.degree_eq_zero_iff α).1 h0)
    rw [if_neg (by omega), if_neg h, zero_mul]
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Products
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson
noncomputable def JmT (n : ℕ) : Derivation ℚ Tv Tv := hder ((JmU n).restrictScalars ℚ)
noncomputable def DD (rd : Bool) : X → Derivation ℚ Tv Tv := sel rd JmT 0
noncomputable def Phi (rd : Bool) : W →+* W := expD (X := X) (A := Tv) (DD rd)
noncomputable def plusSide (rd : Bool) (E : ℕ) (σ σ' : Multiset ℕ) : PS := braW σ (expW (Ap rd E) * Phi rd (expW (Bp rd) * ket rd σ'))
noncomputable def normal (rd : Bool) (E : ℕ) (σ σ' : Multiset ℕ) : PS := braW σ (expW (Ap rd E) * (expW (Bp rd) * Phi rd (ket rd σ')))
noncomputable def aL (ι : ℕ → X) (a : List ℕ) : X →₀ ℕ := (a.map fun n => Finsupp.single (ι n) 1).sum
def StTwoOrders : Prop := ∀ (rd : Bool) (E : ℕ) (σ σ' : Multiset ℕ), plusSide rd E σ σ' = expW (kap rd) * normal rd E σ σ'
def StN1 : Prop := ∀ (E : ℕ) (σ σ' : Multiset ℕ) (γ : X →₀ ℕ), σ.sum ≤ E →
  ∃ n : L, MvPowerSeries.coeff γ (normal false E σ σ') = toP n ∧ MvPowerSeries.coeff γ (normal true E σ σ') = toM n
def StN2 : Prop := ∀ (rd : Bool) (E : ℕ) (σ σ' : Multiset ℕ), MvPowerSeries.constantCoeff (normal rd E σ σ') = if σ = σ' then 1 else 0
def StN3 : Prop := ∀ (rd : Bool) (E : ℕ), normal rd E 0 0 = 1
def StY : Prop := ∀ (rd : Bool) (E : ℕ) (a b : List ℕ) (σ σ' : Multiset ℕ), Pos a → Pos b → 0 ∉ σ → 0 ∉ σ' → σ.sum = σ'.sum → σ.sum ≤ E →
  fac (aL (xi rd) a + aL (xo rd) b) • MvPowerSeries.coeff (aL (xi rd) a + aL (xo rd) b) (plusSide rd E σ σ') = fP a b σ σ'
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Bra
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
section Sel
variable {R : Type} [Zero R]
theorem sel_xi (rd : Bool) (f g : ℕ → R) {n : ℕ} (hn : 1 ≤ n) : sel rd f g (xi rd n) = f n := by
  have h : n ≠ 0 := by omega
  cases rd <;> simp [sel, xi, z0, h]
theorem sel_xo (rd : Bool) (f g : ℕ → R) {n : ℕ} (hn : 1 ≤ n) : sel rd f g (xo rd n) = g n := by
  have h : n ≠ 0 := by omega
  cases rd <;> simp [sel, xo, z0, h]
theorem sel_xi_zero (rd : Bool) (f g : ℕ → R) : sel rd f g (xi rd 0) = 0 := by
  cases rd <;> simp [sel, xi, z0]
theorem sel_xo_zero (rd : Bool) (f g : ℕ → R) : sel rd f g (xo rd 0) = 0 := by
  cases rd <;> simp [sel, xo, z0]
theorem sel_xi' (rd : Bool) (f g : ℕ → R) (n : ℕ) : sel rd f g (xi rd n) = z0 f n := by
  cases rd <;> simp [sel, xi]
theorem sel_xo' (rd : Bool) (f g : ℕ → R) (n : ℕ) : sel rd f g (xo rd n) = z0 g n := by
  cases rd <;> simp [sel, xo]
theorem sel_zero_xi (rd : Bool) (g : ℕ → R) (n : ℕ) : sel rd 0 g (xi rd n) = 0 := by
  rw [sel_xi']
  simp [z0]
end Sel
theorem xi_or_xo (rd : Bool) (x : X) : (∃ n, x = xi rd n) ∨ ∃ n, x = xo rd n := by
  cases rd <;> rcases x with n | n <;> simp [xi, xo]
theorem map_sel {R R' : Type} [Zero R] [Zero R'] (φ : R → R') (h0 : φ 0 = 0) (rd : Bool) (f g : ℕ → R) (x : X) :
    φ (sel rd f g x) = sel rd (fun n => φ (f n)) (fun n => φ (g n)) x := by
  cases rd <;> rcases x with n | n <;> by_cases hn : n = 0 <;> simp [sel, z0, hn, h0]
section Lin
variable {Y A : Type} [CommRing A]
theorem map_lin {A' : Type} [CommRing A'] (φ : A →+* A') (c : Y → A) : MvPowerSeries.map φ (lin c) = lin fun i => φ (c i) := by
  ext α
  rw [MvPowerSeries.coeff_map, coeff_lin, coeff_lin]
  split_ifs
  · rw [map_sum]
  · rw [map_zero]
end Lin
section Bil
variable {R : Type}
theorem coeff_bil [Semiring R] (q : X → X → R) (α : X →₀ ℕ) :
    MvPowerSeries.coeff α (bil q) = if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, q i i' else 0 := rfl
theorem coeff_bil_of_degree_ne [Semiring R] (q : X → X → R) {α : X →₀ ℕ} (h : α.degree ≠ 2) : MvPowerSeries.coeff α (bil q) = 0 := by
  rw [coeff_bil, if_neg h]
theorem constantCoeff_bil [Semiring R] (q : X → X → R) : MvPowerSeries.constantCoeff (bil q) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_bil_of_degree_ne q (by simp)
end Bil
theorem coeff_bra (σ : Multiset ℕ) (f : Tv) (y : ℤ) : (bra σ f).coeff y = MvPolynomial.coeff (Multiset.toFinsupp σ) (f.coeff y) := rfl
theorem coeff_emb (s : S) (y : ℤ) : (emb s).coeff y = MvPolynomial.C (s.coeff y) := rfl
theorem support_bra (σ : Multiset ℕ) (f : Tv) : (bra σ f).support ⊆ f.support := fun y hy h => hy (by rw [coeff_bra, h, MvPolynomial.coeff_zero])
theorem support_emb (s : S) : (emb s).support ⊆ s.support := fun y hy h => hy (by rw [coeff_emb, h, map_zero])
theorem bra_zero (σ : Multiset ℕ) : bra σ 0 = 0 := by
  ext y : 2
  rw [coeff_bra, HahnSeries.coeff_zero, HahnSeries.coeff_zero, MvPolynomial.coeff_zero]
theorem bra_add (σ : Multiset ℕ) (f g : Tv) : bra σ (f + g) = bra σ f + bra σ g := by
  ext y : 2
  rw [HahnSeries.coeff_add, coeff_bra, coeff_bra, coeff_bra, HahnSeries.coeff_add, MvPolynomial.coeff_add]
noncomputable def braH (σ : Multiset ℕ) : Tv →+ S where
  toFun := bra σ
  map_zero' := bra_zero σ
  map_add' := bra_add σ
theorem bra_sum {ι : Type} (σ : Multiset ℕ) (s : Finset ι) (F : ι → Tv) : bra σ (∑ i ∈ s, F i) = ∑ i ∈ s, bra σ (F i) := map_sum (braH σ) F s
theorem coeff_mul_big {R : Type} [CommRing R] (f g : HahnSeries ℤ R) {A B : Set ℤ} (hA : A.IsPWO) (hB : B.IsPWO) (hf : f.support ⊆ A) (hg : g.support ⊆ B) (y : ℤ) :
    (f * g).coeff y = ∑ ij ∈ Finset.antidiagonal hA hB y, f.coeff ij.1 * g.coeff ij.2 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_subset (fun ij h => ?_) fun ij h hn => ?_
  · rw [Finset.mem_antidiagonal] at h ⊢
    exact ⟨hf h.1, hg h.2.1, h.2.2⟩
  · by_contra hne
    refine hn ?_
    rw [Finset.mem_antidiagonal]
    exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, (Finset.mem_antidiagonal.1 h).2.2⟩
theorem bra_emb_mul (σ : Multiset ℕ) (s : S) (f : Tv) : bra σ (emb s * f) = s * bra σ f := by
  ext y : 2
  rw [coeff_bra, coeff_mul_big (emb s) f s.isPWO_support f.isPWO_support (support_emb s) subset_rfl,
    coeff_mul_big s (bra σ f) s.isPWO_support f.isPWO_support subset_rfl (support_bra σ f), MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun ij _ => by rw [coeff_emb, MvPolynomial.coeff_C_mul, coeff_bra]
theorem bra_emb (σ : Multiset ℕ) (s : S) : bra σ (emb s) = if σ = 0 then s else 0 := by
  classical
  ext y : 2
  rw [coeff_bra, coeff_emb, MvPolynomial.coeff_C]
  by_cases h : σ = 0
  · rw [if_pos h, h, map_zero, if_pos rfl]
  · rw [if_neg h, if_neg, HahnSeries.coeff_zero]
    intro h0
    exact h (Multiset.toFinsupp.injective (by rw [← h0, map_zero]))
theorem bra_one (σ : Multiset ℕ) : bra σ 1 = if σ = 0 then 1 else 0 := by
  rw [← map_one emb, bra_emb]
theorem toFinsupp_erase (σ : Multiset ℕ) (l : ℕ) : Multiset.toFinsupp (σ.erase l) = Multiset.toFinsupp σ - Finsupp.single l 1 := by
  ext x
  rw [Finsupp.coe_tsub, Pi.sub_apply, Multiset.toFinsupp_apply, Multiset.toFinsupp_apply]
  by_cases h : x = l
  · subst h
    rw [Multiset.count_erase_self, Finsupp.single_eq_same]
  · rw [Multiset.count_erase_of_ne h, Finsupp.single_eq_of_ne h, Nat.sub_zero]
theorem eq_single_of_degree {Y : Type} {m : Y →₀ ℕ} (h : m.degree = 1) : ∃ l, m = Finsupp.single l 1 := by
  have hm : m ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact absurd h (by norm_num)
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hm
  have h1 := degree_sub_single hl
  have h2 : m - Finsupp.single l 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
  refine ⟨l, ?_⟩
  have h3 := sub_single_add hl
  rw [h2, zero_add] at h3
  exact h3.symm
theorem coeff_linear_mul {p : Vu} (hp : ∀ m, MvPolynomial.coeff m p ≠ 0 → m.degree = 1) (q : Vu) (m : ℕ →₀ ℕ) :
    MvPolynomial.coeff m (p * q) = ∑ l ∈ m.support, MvPolynomial.coeff (Finsupp.single l 1) p * MvPolynomial.coeff (m - Finsupp.single l 1) q := by
  classical
  rw [MvPolynomial.coeff_mul]
  have hinj : Set.InjOn (fun l : ℕ => ((Finsupp.single l 1 : ℕ →₀ ℕ), m - Finsupp.single l 1)) m.support := fun a _ b _ hab => by
    have := congrArg Prod.fst hab
    exact (Finsupp.single_left_injective one_ne_zero) this
  rw [← Finset.sum_image (f := fun x : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) => MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q) hinj]
  symm
  refine Finset.sum_subset (fun x hx => ?_) fun x hx hn => ?_
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
    exact sub_single_add hl
  · by_contra hne
    obtain ⟨l, hl⟩ := eq_single_of_degree (hp x.1 (left_ne_zero_of_mul hne))
    have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hn (Finset.mem_image.2 ⟨l, ?_, ?_⟩)
    · rw [Finsupp.mem_support_iff, ← hsum, hl]
      simp
    · refine Prod.ext hl.symm ?_
      rw [← hsum, hl]
      simp
def Lin1 (g : Tv) : Prop := ∀ (y : ℤ) (m : ℕ →₀ ℕ), MvPolynomial.coeff m (g.coeff y) ≠ 0 → m.degree = 1
theorem bra_lin_mul {g : Tv} (hg : Lin1 g) (σ : Multiset ℕ) (f : Tv) : bra σ (g * f) = ∑ l ∈ σ.toFinset, bra {l} g * bra (σ.erase l) f := by
  ext y : 2
  rw [coeff_bra, HahnSeries.coeff_mul, MvPolynomial.coeff_sum, HahnSeries.coeff_sum]
  simp only [coeff_mul_big _ _ g.isPWO_support f.isPWO_support (support_bra _ g) (support_bra _ f), coeff_linear_mul (hg _), Multiset.toFinsupp_support]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ij _ => ?_
  rw [coeff_bra, coeff_bra, Multiset.toFinsupp_singleton, toFinsupp_erase]
theorem coeff_single_X (l k : ℕ) : MvPolynomial.coeff (Finsupp.single l 1) (MvPolynomial.X k : Vu) = if l = k then 1 else 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  by_cases h : l = k
  · rw [if_pos h, h, if_pos rfl]
  · rw [if_neg h, if_neg fun e => h (Finsupp.single_left_injective one_ne_zero e).symm]
theorem degree_of_coeff_C_mul_X {c : Lu} {k : ℕ} {m : ℕ →₀ ℕ} (h : MvPolynomial.coeff m (MvPolynomial.C c * MvPolynomial.X k : Vu) ≠ 0) : m.degree = 1 := by
  classical
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at h
  by_cases e : Finsupp.single k 1 = m
  · rw [← e, Finsupp.degree_single]
  · rw [if_neg e, mul_zero] at h
    exact absurd rfl h
theorem lin1_tT (k : ℕ) : Lin1 (tT k) := fun y m h => by
  unfold tT at h
  rw [HahnSeries.C_apply, HahnSeries.coeff_single] at h
  split_ifs at h
  · refine degree_of_coeff_C_mul_X (c := 1) (k := k) ?_
    rwa [map_one, one_mul]
  · exact absurd (MvPolynomial.coeff_zero m) h
theorem bra_single_tT (l k : ℕ) : bra {l} (tT k) = if l = k then 1 else 0 := by
  ext y : 2
  unfold tT
  rw [coeff_bra, HahnSeries.C_apply, HahnSeries.coeff_single, Multiset.toFinsupp_singleton]
  by_cases hy : y = 0
  · rw [if_pos hy, coeff_single_X, hy]
    split_ifs <;> simp
  · rw [if_neg hy, MvPolynomial.coeff_zero]
    split_ifs
    · rw [HahnSeries.coeff_one, if_neg hy]
    · rfl
theorem bra_tT_mul (σ : Multiset ℕ) (k : ℕ) (f : Tv) : bra σ (tT k * f) = if k ∈ σ then bra (σ.erase k) f else 0 := by
  rw [bra_lin_mul (lin1_tT k)]
  simp only [bra_single_tT, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Multiset.mem_toFinset]
theorem bet_eq_zero_of_lt {n l : ℕ} (h : l < n) : bet n (l : ℤ) = 0 := by
  unfold bet
  split_ifs with h0
  · rfl
  · exact ClauseBound.Boson.Scalars.choose_eq_zero (by omega) (by omega)
theorem coeff_JpV (n : ℕ) (y : ℤ) : (JpV n).coeff y = if 0 ≤ y then MvPolynomial.C (C (bet n (y + n) : ℚ)) * MvPolynomial.X (y + n).toNat else 0 := rfl
theorem lin1_JpV (n : ℕ) : Lin1 (JpV n) := fun y m h => by
  rw [coeff_JpV] at h
  split_ifs at h
  · exact degree_of_coeff_C_mul_X h
  · exact absurd (MvPolynomial.coeff_zero m) h
theorem coeff_smul_mo (q : ℚ) (x y y' : ℤ) : (q • mo x y).coeff y' = if y' = y then C q * T x else 0 := by
  unfold mo
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs
  · rw [← LaurentPolynomial.smul_eq_C_mul]
  · rw [smul_zero]
theorem bra_single_JpV (l n : ℕ) : bra {l} (JpV n) = (bet n l : ℚ) • mo 0 ((l : ℤ) - n) := by
  ext y : 2
  rw [coeff_bra, coeff_JpV, coeff_smul_mo, Multiset.toFinsupp_singleton, T_zero, mul_one]
  by_cases hy : 0 ≤ y
  · rw [if_pos hy, MvPolynomial.coeff_C_mul, coeff_single_X]
    by_cases e : l = (y + n).toNat
    · rw [if_pos e, if_pos (by omega), mul_one, show y + (n : ℤ) = (l : ℤ) by omega]
    · rw [if_neg e, if_neg (by omega), mul_zero]
  · rw [if_neg hy, MvPolynomial.coeff_zero]
    split_ifs with e
    · rw [bet_eq_zero_of_lt (by omega)]
      simp
    · rfl
theorem bra_JpV_mul (σ : Multiset ℕ) (n : ℕ) (f : Tv) :
    bra σ (JpV n * f) = ∑ l ∈ σ.toFinset, ((bet n l : ℚ) • mo 0 ((l : ℤ) - n)) * bra (σ.erase l) f := by
  rw [bra_lin_mul (lin1_JpV n)]
  simp only [bra_single_JpV]
theorem lin1_JpU (E n : ℕ) : Lin1 (HahnSeries.C (JpU E n)) := fun y m h => by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single] at h
  split_ifs at h
  · unfold JpU at h
    rw [MvPolynomial.coeff_sum] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact degree_of_coeff_C_mul_X hl
  · exact absurd (MvPolynomial.coeff_zero m) h
theorem bra_single_JpU {E l : ℕ} (hl : l ≤ E) (n : ℕ) : bra {l} (HahnSeries.C (JpU E n)) = (bet n l : ℚ) • mo ((l : ℤ) - n) 0 := by
  ext y : 2
  rw [coeff_bra, HahnSeries.C_apply, HahnSeries.coeff_single, coeff_smul_mo, Multiset.toFinsupp_singleton]
  by_cases hy : y = 0
  · rw [if_pos hy, if_pos hy]
    unfold JpU
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, coeff_single_X, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · have h0 : l = 0 := by
        by_contra hne
        exact hm (Finset.mem_Icc.2 ⟨by omega, hl⟩)
      rw [h0]
      simp [bet]
  · rw [if_neg hy, if_neg hy, MvPolynomial.coeff_zero]
theorem bra_prod_tT (σ σ' : Multiset ℕ) : bra σ ((σ'.map tT).prod) = if σ = σ' then 1 else 0 := by
  induction σ' using Multiset.induction_on generalizing σ with
  | empty => rw [Multiset.map_zero, Multiset.prod_zero, bra_one]
  | cons k σ' ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, bra_tT_mul]
    by_cases hk : k ∈ σ
    · rw [if_pos hk, ih]
      by_cases e : σ.erase k = σ'
      · rw [if_pos e, if_pos (by rw [← e, Multiset.cons_erase hk])]
      · rw [if_neg e, if_neg fun e' => e (by rw [e', Multiset.erase_cons_head])]
    · rw [if_neg hk, if_neg fun e' => hk (by rw [e']; exact Multiset.mem_cons_self k σ')]
theorem coeff_braW (σ : Multiset ℕ) (w : W) (α : X →₀ ℕ) : MvPowerSeries.coeff α (braW σ w) = bra σ (MvPowerSeries.coeff α w) := rfl
theorem constantCoeff_braW (σ : Multiset ℕ) (w : W) : MvPowerSeries.constantCoeff (braW σ w) = bra σ (MvPowerSeries.constantCoeff w) := rfl
theorem braW_zero (σ : Multiset ℕ) : braW σ 0 = 0 := by
  ext α : 1
  rw [coeff_braW, map_zero, map_zero, bra_zero]
theorem braW_add (σ : Multiset ℕ) (w w' : W) : braW σ (w + w') = braW σ w + braW σ w' := by
  ext α : 1
  rw [coeff_braW, map_add, map_add, bra_add, coeff_braW, coeff_braW]
noncomputable def braWH (σ : Multiset ℕ) : W →+ PS where
  toFun := braW σ
  map_zero' := braW_zero σ
  map_add' := braW_add σ
theorem braW_sum {ι : Type} (σ : Multiset ℕ) (s : Finset ι) (F : ι → W) : braW σ (∑ i ∈ s, F i) = ∑ i ∈ s, braW σ (F i) := map_sum (braWH σ) F s
theorem braW_smul (σ : Multiset ℕ) (q : ℚ) (w : W) : braW σ (q • w) = q • braW σ w := map_rat_smul (braWH σ) q w
theorem braW_embW_mul (σ : Multiset ℕ) (e : PS) (w : W) : braW σ (embW e * w) = e * braW σ w := by
  classical
  ext α : 1
  rw [coeff_braW, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, bra_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [embW, MvPowerSeries.coeff_map, bra_emb_mul, coeff_braW]
theorem pderiv_braW (σ : Multiset ℕ) (i : X) (w : W) : MvPowerSeries.pderiv S i (braW σ w) = braW σ (MvPowerSeries.pderiv Tv i w) := by
  ext α : 1
  rw [MvPowerSeries.coeff_pderiv, coeff_braW, coeff_braW, MvPowerSeries.coeff_pderiv]
  have e : ((α i : Tv) + 1) = emb ((α i : S) + 1) := by rw [map_add, map_natCast, map_one]
  rw [e, mul_comm _ (emb _), bra_emb_mul, mul_comm]
theorem braW_C_lin_mul {g : Tv} (hg : Lin1 g) (σ : Multiset ℕ) (w : W) :
    braW σ (MvPowerSeries.C g * w) = ∑ l ∈ σ.toFinset, MvPowerSeries.C (bra {l} g) * braW (σ.erase l) w := by
  ext α : 1
  rw [coeff_braW, MvPowerSeries.coeff_C_mul, bra_lin_mul hg, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [MvPowerSeries.coeff_C_mul, coeff_braW]
theorem braW_C_JpV_mul (σ : Multiset ℕ) (n : ℕ) (w : W) :
    braW σ (MvPowerSeries.C (JpV n) * w) = ∑ l ∈ σ.toFinset, MvPowerSeries.C ((bet n l : ℚ) • mo 0 ((l : ℤ) - n)) * braW (σ.erase l) w := by
  rw [braW_C_lin_mul (lin1_JpV n)]
  simp only [bra_single_JpV]
theorem braW_C_JpU_mul {σ : Multiset ℕ} {E : ℕ} (h : σ.sum ≤ E) (n : ℕ) (w : W) :
    braW σ (MvPowerSeries.C (HahnSeries.C (JpU E n)) * w) = ∑ l ∈ σ.toFinset, MvPowerSeries.C ((bet n l : ℚ) • mo ((l : ℤ) - n) 0) * braW (σ.erase l) w := by
  rw [braW_C_lin_mul (lin1_JpU E n)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [bra_single_JpU ((Multiset.single_le_sum (fun _ _ => Nat.zero_le _) l (Multiset.mem_toFinset.1 hl)).trans h)]
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Commute
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
open MvPowerSeries hiding C X
theorem JmU_C_mul_X (p : ℕ) (c : Lu) (k : ℕ) :
    JmU p (MvPolynomial.C c * MvPolynomial.X k) = MvPolynomial.C (c * (C ((k : ℚ) * (bet p (-(k : ℤ)) : ℚ)) * T (-(k : ℤ) - p))) := by
  have h0 : JmU p (MvPolynomial.C c) = 0 := (JmU p).map_algebraMap c
  rw [Derivation.leibniz, h0, smul_zero, add_zero, JmU, MvPolynomial.mkDerivation_X, smul_eq_mul, ← map_mul]
theorem JmT_JpV (p q : ℕ) : JmT p (JpV q) = emb (kapS p q) := by
  refine HahnSeries.ext (funext fun y => ?_)
  show JmU p ((JpV q).coeff y) = MvPolynomial.C ((kapS p q).coeff y)
  rw [JpV, HahnSeries.coeff_ofSuppBddBelow]
  have hR : ∀ x : ℤ, ((kapS p q).coeff y).coeff x = cfP (kapS p q) x y := fun _ => rfl
  by_cases hy : 0 ≤ y
  · rw [if_pos hy, JmU_C_mul_X]
    congr 1
    ext x
    rw [hR, kapS, cfP_sumP, ← mul_assoc, ← map_mul, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hk : (((y + q).toNat : ℕ) : ℤ) = y + q := Int.toNat_of_nonneg (by omega)
    rw [hk]
    have hkq : (((y + q).toNat : ℕ) : ℚ) = (y : ℚ) + q := by exact_mod_cast congrArg (Int.cast : ℤ → ℚ) hk
    rw [hkq]
    by_cases h0 : y + q = 0
    · have hb : bet q (y + q) = 0 := by rw [bet, if_pos h0]
      rw [hb, Int.cast_zero, zero_mul, ite_self, if_neg (by omega)]
    · by_cases hx : x + y = -((p : ℤ) + q)
      · rw [if_pos (by omega), if_pos ⟨by omega, hx⟩, bet, if_neg h0, bet, if_neg (by omega)]
        push_cast
        ring
      · rw [if_neg (by omega), if_neg (fun g => hx g.2)]
  · rw [if_neg hy, map_zero]
    symm
    rw [← map_zero (MvPolynomial.C : Lu →+* Vu)]
    congr 1
    ext x
    rw [hR, kapS, cfP_sumP]
    split_ifs with h
    · rw [Scalars.choose_eq_zero (r := y + q - 1) (k := q - 1) (by omega) (by omega)]
      simp
    · rfl
theorem JmT_emb (p : ℕ) (s : S) : JmT p (emb s) = 0 := by
  refine HahnSeries.ext (funext fun y => ?_)
  show JmU p (MvPolynomial.C (s.coeff y)) = 0
  exact (JmU p).map_algebraMap (s.coeff y)
noncomputable def kq (rd : Bool) (i i' : X) : S := sel rd (fun p => sel rd 0 (fun q => kapS p q) i') 0 i
theorem kap_eq (rd : Bool) : kap rd = bil (kq rd) := rfl
theorem DD_sel (rd : Bool) (i v : X) : DD rd i (sel rd 0 JpV v) = emb (kq rd i v) := by
  cases rd <;> rcases i with i | i <;> rcases v with v | v <;> simp only [DD, kq, sel, z0, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, if_false, if_true, Pi.zero_apply] <;>
    split_ifs <;> simp [JmT_JpV]
theorem DD_emb (rd : Bool) (i : X) (s : S) : DD rd i (emb s) = 0 := by
  cases rd <;> rcases i with i | i <;> simp only [DD, sel, z0, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, if_false, if_true, Pi.zero_apply] <;>
    split_ifs <;> simp [JmT_emb]
theorem kq_self (rd : Bool) (i : X) : kq rd i i = 0 := by
  cases rd <;> rcases i with i | i <;> simp only [kq, sel, z0, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, if_false, if_true, Pi.zero_apply] <;>
    split_ifs <;> rfl
theorem dsum_Bp (rd : Bool) : dsum (DD rd) (Bp rd) = embW (kap rd) := by
  refine MvPowerSeries.ext fun α => ?_
  have hL := coeff_dsum (X := X) (A := Tv) (DD rd) (Bp rd) α
  have hlin : ∀ β : X →₀ ℕ, coeff β (Bp rd) = if β.degree = 1 then ∑ v ∈ β.support, sel rd 0 JpV v else 0 := fun _ => rfl
  rw [hL, embW, coeff_map, kap_eq, coeff_bil]
  by_cases h2 : α.degree = 2
  · rw [if_pos h2, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hlin, if_pos (by have := degree_sub_single hi; omega), map_sum, map_sum]
    simp only [DD_sel]
    refine Finset.sum_subset Finsupp.support_tsub fun v hv hv' => ?_
    have hvi : v = i := by
      by_contra hne
      apply hv'
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, tsub_zero]
      exact Finsupp.mem_support_iff.1 hv
    rw [hvi, kq_self, map_zero]
  · rw [if_neg h2, map_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hlin, if_neg (by have := degree_sub_single hi; omega), map_zero]
theorem Phi_Bp (rd : Bool) : Phi rd (Bp rd) = Bp rd + embW (kap rd) := by
  have h : ∀ (i j : X) (α : X →₀ ℕ), DD rd i (DD rd j (coeff α (Bp rd))) = 0 := by
    intro i j α
    have hlin : coeff α (Bp rd) = if α.degree = 1 then ∑ v ∈ α.support, sel rd 0 JpV v else 0 := rfl
    rw [hlin]
    split_ifs
    · rw [map_sum]
      simp only [DD_sel]
      rw [← map_sum, DD_emb]
    · simp
  have h1 := expD_of_sq_zero (X := X) (A := Tv) (w := Bp rd) (DD rd) h
  rw [dsum_Bp] at h1
  exact h1
theorem constantCoeff_embW_kap (rd : Bool) : constantCoeff (embW (kap rd)) = 0 := by
  rw [embW, constantCoeff_map, kap_eq, constantCoeff_bil, map_zero]
theorem Phi_expW_Bp_mul (rd : Bool) (w : W) : Phi rd (expW (Bp rd) * w) = embW (expW (kap rd)) * (expW (Bp rd) * Phi rd w) := by
  have h0 : constantCoeff (Bp rd) = 0 := constantCoeff_lin (X := X) (A := Tv) _
  have h1 := expD_expW (X := X) (A := Tv) (w := Bp rd) (DD rd) h0
  have h2 : Phi rd (expW (Bp rd)) = expW (Phi rd (Bp rd)) := h1
  have h3 := expW_add (X := X) (R := Tv) h0 (constantCoeff_embW_kap rd)
  have h4 := map_expW (X := X) (R := S) (R' := Tv) emb (kap rd)
  have h5 : embW (expW (kap rd)) = expW (embW (kap rd)) := h4
  rw [map_mul, h2, Phi_Bp, h3, h5]
  ring
theorem stTwoOrders : StTwoOrders := by
  intro rd E σ σ'
  rw [plusSide, normal, Phi_expW_Bp_mul, ← braW_embW_mul]
  apply congrArg (braW σ)
  ring
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.DDComm
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson
theorem JmU_comm (n m : ℕ) (p : Vu) : JmU n (JmU m p) = JmU m (JmU n p) := by
  have h : ⁅JmU n, JmU m⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, JmU, JmU, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X, MvPolynomial.derivation_C, MvPolynomial.derivation_C, sub_zero]
    rfl
  have h' := congrArg (fun D : Derivation Lu Vu Vu => D p) h
  simp only [Derivation.commutator_apply] at h'
  exact sub_eq_zero.1 h'
theorem JmT_comm (n m : ℕ) (f : Tv) : JmT n (JmT m f) = JmT m (JmT n f) := hder_comm (fun a => JmU_comm n m a) f
theorem DD_xi (rd : Bool) {n : ℕ} (hn : 1 ≤ n) : DD rd (xi rd n) = JmT n := sel_xi rd JmT 0 hn
theorem DD_xo (rd : Bool) (n : ℕ) : DD rd (xo rd n) = 0 := by
  rw [DD, sel_xo']
  unfold z0
  split_ifs <;> rfl
theorem DD_eq (rd : Bool) (i : X) : DD rd i = 0 ∨ ∃ n, DD rd i = JmT n := by
  rcases xi_or_xo rd i with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · by_cases hn : n = 0
    · subst hn
      exact Or.inl (sel_xi_zero rd JmT 0)
    · exact Or.inr ⟨n, DD_xi rd (by omega)⟩
  · exact Or.inl (DD_xo rd n)
theorem DD_comm (rd : Bool) (i j : X) (a : Tv) : DD rd i (DD rd j a) = DD rd j (DD rd i a) := by
  rcases DD_eq rd i with hi | ⟨n, hi⟩ <;> rcases DD_eq rd j with hj | ⟨m, hj⟩ <;> rw [hi, hj]
  · simp
  · simp
  · exact JmT_comm n m a
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.NormalL
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson
noncomputable def cS (rd : Bool) (i : X) (r : ℤ) : S := sel rd (fun n => (bet n r : ℚ) • mo (r - n) 0) (fun n => (bet n r : ℚ) • mo 0 (r - n)) i
def StNeq : Prop := ∀ (rd : Bool) (E : ℕ) (σ σ' : Multiset ℕ) (i : X), σ.sum ≤ E →
  MvPowerSeries.pderiv S i (normal rd E σ σ') =
    ∑ l ∈ σ.toFinset, MvPowerSeries.C (cS rd i l) * normal rd E (σ.erase l) σ' +
      ∑ k ∈ σ'.toFinset, MvPowerSeries.C (((k : ℚ) * σ'.count k) • cS rd i (-(k : ℤ))) * normal rd E σ (σ'.erase k)
noncomputable def cL (i : X) (r : ℤ) : L :=
  Sum.elim (z0 fun n => (bet n r : ℚ) • Series.W (r - n) 0) (z0 fun n => (bet n r : ℚ) • Series.W 0 (r - n)) i
theorem toP_cL (i : X) (r : ℤ) : toP (cL i r) = cS false i r := by
  rcases i with n | n <;> by_cases hn : n = 0 <;> simp [cS, cL, sel, z0, hn, toP_W]
theorem toM_cL (i : X) (r : ℤ) : toM (cL i r) = cS true i r := by
  rcases i with n | n <;> by_cases hn : n = 0 <;> simp [cS, cL, sel, z0, hn, toM_W]
theorem coeff_add_single (F : PS) (γ : X →₀ ℕ) (i : X) :
    MvPowerSeries.coeff (γ + Finsupp.single i 1) F = ((γ i : ℚ) + 1)⁻¹ • MvPowerSeries.coeff γ (MvPowerSeries.pderiv S i F) := by
  have h : ((γ i : ℚ) + 1) ≠ 0 := by positivity
  rw [MvPowerSeries.coeff_pderiv, mul_natCast_succ, smul_smul, inv_mul_cancel₀ h, one_smul]
theorem constantCoeff_ket (rd : Bool) (σ' : Multiset ℕ) : MvPowerSeries.constantCoeff (ket rd σ') = (σ'.map tT).prod := by
  unfold ket
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun k _ => ?_
  have e : MvPowerSeries.constantCoeff ((k : ℚ) • embW (sfB' rd k)) = (k : ℚ) • MvPowerSeries.constantCoeff (embW (sfB' rd k)) :=
    coeff_rat_smul (X := X) (R := Tv) 0 _ _
  rw [Function.comp_apply, map_add, MvPowerSeries.constantCoeff_C, e, embW, MvPowerSeries.constantCoeff_map, sfB', constantCoeff_lin, map_zero, smul_zero, add_zero]
theorem stN2 : StN2 := by
  intro rd E σ σ'
  rw [normal, constantCoeff_braW, map_mul, map_mul, constantCoeff_expW (X := X) (R := Tv), constantCoeff_expW (X := X) (R := Tv), one_mul, one_mul, Phi,
    constantCoeff_expD (X := X) (A := Tv), constantCoeff_ket, bra_prod_tT]
theorem coeff_rhs (rd : Bool) (E : ℕ) (σ σ' : Multiset ℕ) (i : X) (γ : X →₀ ℕ) :
    MvPowerSeries.coeff γ (∑ l ∈ σ.toFinset, MvPowerSeries.C (cS rd i l) * normal rd E (σ.erase l) σ' +
      ∑ k ∈ σ'.toFinset, MvPowerSeries.C (((k : ℚ) * σ'.count k) • cS rd i (-(k : ℤ))) * normal rd E σ (σ'.erase k)) =
    ∑ l ∈ σ.toFinset, cS rd i l * MvPowerSeries.coeff γ (normal rd E (σ.erase l) σ') +
      ∑ k ∈ σ'.toFinset, (((k : ℚ) * σ'.count k) • cS rd i (-(k : ℤ))) * MvPowerSeries.coeff γ (normal rd E σ (σ'.erase k)) := by
  rw [map_add, map_sum, map_sum]
  simp only [MvPowerSeries.coeff_C_mul]
theorem sum_erase_le_of_le {σ : Multiset ℕ} {E : ℕ} (h : σ.sum ≤ E) (l : ℕ) : (σ.erase l).sum ≤ E := by
  by_cases hl : l ∈ σ
  · have := Multiset.sum_erase hl
    omega
  · rwa [Multiset.erase_of_notMem hl]
theorem stN1 (hN : StNeq) : StN1 := by
  intro E σ σ' γ hσ
  suffices H : ∀ γ : X →₀ ℕ, ∀ σ σ' : Multiset ℕ, ∃ n : L, σ.sum ≤ E →
      MvPowerSeries.coeff γ (normal false E σ σ') = toP n ∧ MvPowerSeries.coeff γ (normal true E σ σ') = toM n by
    obtain ⟨n, hn⟩ := H γ σ σ'
    exact ⟨n, hn hσ⟩
  intro γ
  induction γ using induction_single with
  | h0 =>
    intro σ σ'
    refine ⟨if σ = σ' then 1 else 0, fun _ => ?_⟩
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, stN2, stN2]
    split_ifs <;> simp
  | hs γ i ih =>
    intro σ σ'
    choose nf hnf using ih
    refine ⟨((γ i : ℚ) + 1)⁻¹ • (∑ l ∈ σ.toFinset, cL i l * nf (σ.erase l) σ' +
      ∑ k ∈ σ'.toFinset, (((k : ℚ) * σ'.count k) • cL i (-(k : ℤ))) * nf σ (σ'.erase k)), fun hσ => ⟨?_, ?_⟩⟩
    · rw [coeff_add_single, hN false E σ σ' i hσ, coeff_rhs, map_smul, map_add, map_sum, map_sum]
      congr 2
      · exact Finset.sum_congr rfl fun l _ => by rw [map_mul, toP_cL, (hnf _ _ (sum_erase_le_of_le hσ l)).1]
      · exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_smul, toP_cL, (hnf _ _ hσ).1]
    · rw [coeff_add_single, hN true E σ σ' i hσ, coeff_rhs, map_smul, map_add, map_sum, map_sum]
      congr 2
      · exact Finset.sum_congr rfl fun l _ => by rw [map_mul, toM_cL, (hnf _ _ (sum_erase_le_of_le hσ l)).2]
      · exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_smul, toM_cL, (hnf _ _ hσ).2]
theorem stN3 (hN : StNeq) : StN3 := by
  intro rd E
  ext γ : 1
  induction γ using induction_single with
  | h0 => rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, stN2, if_pos rfl, MvPowerSeries.coeff_zero_one]
  | hs γ i _ =>
    classical
    rw [coeff_add_single, hN rd E 0 0 i (by simp), MvPowerSeries.coeff_one, if_neg]
    · simp
    · intro h
      have := congrArg (fun m : X →₀ ℕ => m i) h
      simp at this
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Normal
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
theorem der_multiset_prod {B ι : Type} [CommRing B] [DecidableEq ι] (d : B →+ B) (hd : ∀ a b, d (a * b) = a * d b + d a * b) (s : Multiset ι) (f : ι → B) :
    d (s.map f).prod = ∑ k ∈ s.toFinset, s.count k • (d (f k) * ((s.erase k).map f).prod) := by
  rw [← Finset.sum_multiset_map_count]
  induction s using Multiset.induction_on with
  | empty =>
    have h1 : d 1 = 0 := by
      have := hd 1 1
      simpa using this
    simpa using h1
  | cons k s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, hd, ih, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head, add_comm, ← Multiset.sum_map_mul_left]
    congr 1
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j hj => ?_)
    rw [Multiset.erase_cons_tail_of_mem hj, Multiset.map_cons, Multiset.prod_cons]
    ring
section Generic
variable {Y A : Type} [CommRing A] [Algebra ℚ A]
theorem Normal.mapD_C (d : Derivation ℚ A A) (a : A) : mapD (X := Y) d (MvPowerSeries.C a) = MvPowerSeries.C (d a) := by
  classical
  ext1 α
  rw [coeff_mapD, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs
  · rfl
  · exact map_zero d
theorem Normal.pderiv_rat_smul (i : Y) (q : ℚ) (f : MvPowerSeries Y A) : MvPowerSeries.pderiv A i (q • f) = q • MvPowerSeries.pderiv A i f :=
  map_rat_smul (MvPowerSeries.pderiv A i).toLinearMap q f
theorem Normal.C_rat_smul (q : ℚ) (a : A) : MvPowerSeries.C (σ := Y) (q • a) = q • MvPowerSeries.C (σ := Y) a :=
  map_rat_smul (MvPowerSeries.C (σ := Y) (R := A)) q a
theorem pderiv_expD_prod {D : Y → Derivation ℚ A A} (hc : ∀ i j a, D i (D j a) = D j (D i a)) (i : Y) {ι : Type} [DecidableEq ι] (s : Multiset ι)
    (f g : ι → MvPowerSeries Y A) (hf : ∀ k, MvPowerSeries.pderiv A i (f k) + mapD (D i) (f k) = g k) (hg : ∀ k, expD D (g k) = g k) :
    MvPowerSeries.pderiv A i (expD D (s.map f).prod) = ∑ k ∈ s.toFinset, s.count k • (g k * expD D ((s.erase k).map f).prod) := by
  have h1 := der_multiset_prod ((MvPowerSeries.pderiv A i : MvPowerSeries Y A →ₗ[A] MvPowerSeries Y A).toAddMonoidHom)
    (fun a b => by
      show MvPowerSeries.pderiv A i (a * b) = a * MvPowerSeries.pderiv A i b + MvPowerSeries.pderiv A i a * b
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]) s f
  have h2 := der_multiset_prod ((mapD (X := Y) (D i)).toAddMonoidHom) (fun a b => mapE_mul (isDer_derivation (D i)) a b) s f
  have h1' : MvPowerSeries.pderiv A i (s.map f).prod = ∑ k ∈ s.toFinset, s.count k • (MvPowerSeries.pderiv A i (f k) * ((s.erase k).map f).prod) := h1
  have h2' : mapD (D i) (s.map f).prod = ∑ k ∈ s.toFinset, s.count k • (mapD (D i) (f k) * ((s.erase k).map f).prod) := h2
  rw [pderiv_expD hc, ← map_add, h1', h2', ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← nsmul_add, ← add_mul, hf, map_nsmul, map_mul, hg]
theorem pderiv_three (i : Y) {a b : MvPowerSeries Y A} (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) (c : MvPowerSeries Y A) :
    MvPowerSeries.pderiv A i (expW a * (expW b * c)) =
      (MvPowerSeries.pderiv A i a + MvPowerSeries.pderiv A i b) * (expW a * (expW b * c)) + expW a * (expW b * MvPowerSeries.pderiv A i c) := by
  rw [Derivation.leibniz, Derivation.leibniz, pderiv_expW i ha, pderiv_expW i hb]
  simp only [smul_eq_mul]
  ring
end Generic
theorem Normal.JmT_emb (n : ℕ) (s : S) : JmT n (emb s) = 0 := by
  refine HahnSeries.ext (funext fun y => ?_)
  rw [JmT, coeff_hder]
  exact MvPolynomial.derivation_C (JmU n) (s.coeff y)
theorem Normal.DD_emb (rd : Bool) (i : X) (s : S) : DD rd i (emb s) = 0 := by
  rcases DD_eq rd i with h | ⟨n, h⟩
  · rw [h]
    rfl
  · rw [h, Normal.JmT_emb]
theorem Normal.sel_add {R : Type} [AddZeroClass R] (rd : Bool) (f g : ℕ → R) (i : X) : sel rd f 0 i + sel rd 0 g i = sel rd f g i := by
  cases rd <;> rcases i with n | n <;> by_cases hn : n = 0 <;> simp [sel, z0, hn]
theorem Normal.mapD_embW (rd : Bool) (i : X) (e : PS) : mapD (DD rd i) (embW e) = 0 := by
  ext1 α
  refine (coeff_mapD (DD rd i) (embW e) α).trans ?_
  rw [embW, MvPowerSeries.coeff_map, Normal.DD_emb, map_zero]
theorem Phi_embW (rd : Bool) (e : PS) : Phi rd (embW e) = embW e := by
  rw [Phi, expD_of_zero (X := X) (A := Tv) (DD rd)]
  intro i α
  rw [embW, MvPowerSeries.coeff_map, Normal.DD_emb]
theorem Normal.emb_rat_smul (q : ℚ) (s : S) : emb (q • s) = q • emb s := by
  refine HahnSeries.ext (funext fun y => ?_)
  show MvPolynomial.C (q • s.coeff y) = q • MvPolynomial.C (s.coeff y)
  exact map_rat_smul (MvPolynomial.C : Lu →+* Vu) q _
theorem Normal.emb_smul_mo (q : ℚ) (x : ℤ) : emb (q • mo x 0) = HahnSeries.C (MvPolynomial.C (C q * T x)) := by
  refine HahnSeries.ext (funext fun y => ?_)
  show MvPolynomial.C (q • (mo x 0).coeff y) = _
  rw [mo, HahnSeries.C_apply]
  by_cases h : y = 0
  · rw [h, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, LaurentPolynomial.smul_eq_C_mul]
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, smul_zero, map_zero]
theorem JmT_tT (n k : ℕ) : JmT n (tT k) = emb ((k : ℚ) • ((bet n (-(k : ℤ)) : ℚ) • mo (-(k : ℤ) - n) 0)) := by
  rw [smul_smul, Normal.emb_smul_mo, JmT, tT, hder_C]
  congr 1
  exact MvPolynomial.mkDerivation_X _ _ _
theorem DD_tT (rd : Bool) (i : X) (k : ℕ) : DD rd i (tT k) = emb ((k : ℚ) • sel rd (fun n => (bet n (-(k : ℤ)) : ℚ) • mo (-(k : ℤ) - n) 0) 0 i) := by
  rw [DD, map_sel (fun d : Derivation ℚ Tv Tv => d (tT k)) rfl, map_sel (fun s : S => emb ((k : ℚ) • s)) (by simp)]
  congr 1
  · funext n
    exact JmT_tT n k
  · funext n
    simp
theorem der_factor (rd : Bool) (i : X) (k : ℕ) :
    MvPowerSeries.pderiv Tv i (MvPowerSeries.C (tT k) + (k : ℚ) • embW (sfB' rd k)) + mapD (DD rd i) (MvPowerSeries.C (tT k) + (k : ℚ) • embW (sfB' rd k)) =
      embW (MvPowerSeries.C ((k : ℚ) • cS rd i (-(k : ℤ)))) := by
  have h1 : MvPowerSeries.pderiv Tv i (MvPowerSeries.C (tT k) + (k : ℚ) • embW (sfB' rd k)) =
      embW (MvPowerSeries.C ((k : ℚ) • sel rd 0 (fun n => (bet n (-(k : ℤ)) : ℚ) • mo 0 (-(k : ℤ) - n)) i)) := by
    rw [map_add, MvPowerSeries.pderiv_C, zero_add, Normal.pderiv_rat_smul (Y := X) (A := Tv), sfB', embW, map_lin (Y := X) (A := S) (A' := Tv),
      pderiv_lin (X := X) (A := Tv), MvPowerSeries.map_C, Normal.emb_rat_smul, Normal.C_rat_smul (Y := X) (A := Tv)]
  have h2 : mapD (DD rd i) (MvPowerSeries.C (tT k) + (k : ℚ) • embW (sfB' rd k)) =
      embW (MvPowerSeries.C ((k : ℚ) • sel rd (fun n => (bet n (-(k : ℤ)) : ℚ) • mo (-(k : ℤ) - n) 0) 0 i)) := by
    rw [map_add, map_smul, Normal.mapD_embW, smul_zero, add_zero, embW, MvPowerSeries.map_C, ← DD_tT, Normal.mapD_C (Y := X) (A := Tv)]
  rw [h1, h2, ← map_add, ← map_add, ← smul_add, add_comm, Normal.sel_add, cS]
theorem pderiv_Phi_ket (rd : Bool) (i : X) (σ' : Multiset ℕ) :
    MvPowerSeries.pderiv Tv i (Phi rd (ket rd σ')) =
      ∑ k ∈ σ'.toFinset, σ'.count k • (embW (MvPowerSeries.C ((k : ℚ) • cS rd i (-(k : ℤ)))) * Phi rd (ket rd (σ'.erase k))) := by
  unfold ket
  rw [Phi, pderiv_expD_prod (Y := X) (A := Tv) (D := DD rd) (g := fun k : ℕ => embW (MvPowerSeries.C ((k : ℚ) • cS rd i (-(k : ℤ)))))]
  · exact DD_comm rd
  · exact der_factor rd i
  · intro k
    rw [← Phi, Phi_embW]
theorem braW_C_sel_mul (rd : Bool) {E : ℕ} {σ : Multiset ℕ} (hσ : σ.sum ≤ E) (i : X) (w : W) :
    braW σ (MvPowerSeries.C (sel rd (fun n => HahnSeries.C (JpU E n)) JpV i) * w) = ∑ l ∈ σ.toFinset, MvPowerSeries.C (cS rd i (l : ℤ)) * braW (σ.erase l) w := by
  rcases xi_or_xo rd i with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · by_cases hn : n = 0
    · subst hn
      simp only [cS, sel_xi_zero]
      simp [braW_zero]
    · simp only [cS, sel_xi rd _ _ (show 1 ≤ n by omega)]
      exact braW_C_JpU_mul hσ n w
  · by_cases hn : n = 0
    · subst hn
      simp only [cS, sel_xo_zero]
      simp [braW_zero]
    · simp only [cS, sel_xo rd _ _ (show 1 ≤ n by omega)]
      exact braW_C_JpV_mul σ n w
theorem pderiv_normal (rd : Bool) {E : ℕ} {σ : Multiset ℕ} (hσ : σ.sum ≤ E) (σ' : Multiset ℕ) (i : X) :
    MvPowerSeries.pderiv S i (normal rd E σ σ') =
      ∑ l ∈ σ.toFinset, MvPowerSeries.C (cS rd i (l : ℤ)) * normal rd E (σ.erase l) σ' +
        ∑ k ∈ σ'.toFinset, MvPowerSeries.C (((k : ℚ) * σ'.count k) • cS rd i (-(k : ℤ))) * normal rd E σ (σ'.erase k) := by
  have hp : MvPowerSeries.pderiv Tv i (Ap rd E) + MvPowerSeries.pderiv Tv i (Bp rd) = MvPowerSeries.C (sel rd (fun n => HahnSeries.C (JpU E n)) JpV i) := by
    rw [Ap, Bp, pderiv_lin (X := X) (A := Tv), pderiv_lin (X := X) (A := Tv), ← map_add, Normal.sel_add]
  rw [normal, pderiv_braW, pderiv_three (Y := X) (A := Tv) i (by rw [Ap, constantCoeff_lin (X := X) (A := Tv)]) (by rw [Bp, constantCoeff_lin (X := X) (A := Tv)]), hp,
    pderiv_Phi_ket, braW_add, braW_C_sel_mul rd hσ, Finset.mul_sum, Finset.mul_sum, braW_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, braW_smul, mul_left_comm (expW (Bp rd)), mul_left_comm (expW (Ap rd E)), braW_embW_mul,
    mul_comm (k : ℚ), ← smul_smul, Normal.C_rat_smul (Y := X) (A := S) (σ'.count k : ℚ), smul_mul_assoc, normal]
theorem stNeq : StNeq := fun rd _ _ σ' i h => pderiv_normal rd h σ' i
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Borel
section
namespace GeneralPieces.GenF
open Finset MvPowerSeries
variable {Y R : Type} [CommRing R]
noncomputable def expo (L : List Y) : Y →₀ ℕ := (L.map fun i => Finsupp.single i 1).sum
theorem expo_nil : expo ([] : List Y) = 0 := rfl
theorem expo_cons (i : Y) (L : List Y) : expo (i :: L) = Finsupp.single i 1 + expo L := by simp [expo]
theorem expo_append (L L' : List Y) : expo (L ++ L') = expo L + expo L' := by simp [expo]
noncomputable def pdL : List Y → MvPowerSeries Y R → MvPowerSeries Y R
  | [], F => F
  | i :: L, F => pdL L (pderiv R i F)
theorem pdL_nil (F : MvPowerSeries Y R) : pdL [] F = F := rfl
theorem pdL_cons (i : Y) (L : List Y) (F : MvPowerSeries Y R) : pdL (i :: L) F = pdL L (pderiv R i F) := rfl
theorem pdL_append (L L' : List Y) (F : MvPowerSeries Y R) : pdL (L ++ L') F = pdL L' (pdL L F) := by
  induction L generalizing F with
  | nil => rfl
  | cons i L ih => rw [List.cons_append, pdL_cons, pdL_cons, ih]
theorem pdL_add (L : List Y) (F G : MvPowerSeries Y R) : pdL L (F + G) = pdL L F + pdL L G := by
  induction L generalizing F G with
  | nil => rfl
  | cons i L ih => rw [pdL_cons, pdL_cons, pdL_cons, map_add, ih]
theorem pdL_zero (L : List Y) : pdL L (0 : MvPowerSeries Y R) = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [pdL_cons, map_zero, ih]
theorem pdL_sum {ι : Type} (L : List Y) (s : Finset ι) (F : ι → MvPowerSeries Y R) : pdL L (∑ j ∈ s, F j) = ∑ j ∈ s, pdL L (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, pdL_zero]
  | insert j s hj ih => rw [sum_insert hj, sum_insert hj, pdL_add, ih]
theorem pderiv_C_mul (i : Y) (c : R) (F : MvPowerSeries Y R) : pderiv R i (C c * F) = C c * pderiv R i F := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
theorem pdL_C_mul (L : List Y) (c : R) (F : MvPowerSeries Y R) : pdL L (C c * F) = C c * pdL L F := by
  induction L generalizing F with
  | nil => rfl
  | cons i L ih => rw [pdL_cons, pdL_cons, pderiv_C_mul, ih]
theorem pderiv_pderiv (i j : Y) (F : MvPowerSeries Y R) : pderiv R i (pderiv R j F) = pderiv R j (pderiv R i F) := by
  by_cases h : i = j
  · rw [h]
  · ext α
    rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h),
      Finsupp.single_eq_of_ne h, add_zero, add_zero]
    ring
theorem pderiv_pdL (i : Y) (L : List Y) (F : MvPowerSeries Y R) : pderiv R i (pdL L F) = pdL L (pderiv R i F) := by
  induction L generalizing F with
  | nil => rfl
  | cons j L ih => rw [pdL_cons, pdL_cons, ih, pderiv_pderiv]
variable [Algebra ℚ R]
theorem borel_step (β : Y →₀ ℕ) (i : Y) (F : MvPowerSeries Y R) :
    fac (β + Finsupp.single i 1) • coeff (β + Finsupp.single i 1) F = fac β • coeff β (pderiv R i F) := by
  rw [coeff_pderiv, mul_natCast_succ, fac_add_single, smul_smul, mul_comm]
theorem borel (L : List Y) : ∀ (β : Y →₀ ℕ) (F : MvPowerSeries Y R), fac (β + expo L) • coeff (β + expo L) F = fac β • coeff β (pdL L F) := by
  induction L with
  | nil => intro β F; rw [expo_nil, add_zero, pdL_nil]
  | cons i L ih =>
    intro β F
    rw [expo_cons, add_left_comm, add_comm (Finsupp.single i 1), borel_step, ih, pdL_cons]
theorem borel_zero (L : List Y) (F : MvPowerSeries Y R) : fac (expo L) • coeff (expo L) F = constantCoeff (pdL L F) := by
  have h := borel L 0 F
  rwa [zero_add, fac_zero, one_smul, coeff_zero_eq_constantCoeff_apply] at h
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Y
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson MvPowerSeries
section Yent
variable {R : Type} [CommRing R] [Algebra ℚ R]
noncomputable def Yent (e : ℤ → R) (b : List ℕ) (τ σ : Multiset ℕ) : R := ((op b ((τ.sum : ℤ) - σ.sum) τ σ : ℤ) : ℚ) • e ((τ.sum : ℤ) - σ.sum - b.sum)
theorem Yent_nil (e : ℤ → R) (h0 : e 0 = 1) (τ σ : Multiset ℕ) : Yent e [] τ σ = if τ = σ then 1 else 0 := by
  unfold Yent
  by_cases h : τ = σ
  · subst h
    simp [op, one, h0]
  · rw [if_neg h]
    have : op [] ((τ.sum : ℤ) - σ.sum) τ σ = 0 := by
      unfold op
      split_ifs
      · exact if_neg h
      · rfl
    rw [this, Int.cast_zero, zero_smul]
theorem Yent_cons (e : ℤ → R) (he : ∀ x y, e x * e y = e (x + y)) (n : ℕ) (b : List ℕ) (τ σ : Multiset ℕ) :
    Yent e (n :: b) τ σ = ∑ l ∈ τ.toFinset, ((bet n l : ℚ) • e ((l : ℤ) - n)) * Yent e b (τ.erase l) σ +
      ∑ k ∈ σ.toFinset, (((k : ℚ) * σ.count k * bet n (-(k : ℤ))) • e (-(k : ℤ) - n)) * Yent e b τ (σ.erase k) := by
  unfold Yent
  rw [op, nop, Int.cast_add, Int.cast_sum, Int.cast_sum, add_smul, Finset.sum_smul, Finset.sum_smul]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Multiset.mem_toFinset.1 hl
    rw [cre, if_pos hl', Basic.sum_erase_cast hl', smul_mul_smul_comm, he, Int.cast_mul, List.sum_cons, Nat.cast_add]
    congr 2
    · congr 2
      ring
    · ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Multiset.mem_toFinset.1 hk
    rw [ann, Basic.sum_erase_cast hk', smul_mul_smul_comm, he, List.sum_cons, Nat.cast_add, show (τ.sum : ℤ) - σ.sum + k = τ.sum - (σ.sum - k) by ring,
      Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    congr 1
    · ring
    · congr 1
      ring
end Yent
namespace Y
theorem der_prod {R B ι : Type} [CommRing R] [CommRing B] [Algebra R B] [DecidableEq ι] (d : Derivation R B B) (s : Multiset ι) (f : ι → B) :
    d (s.map f).prod = ∑ k ∈ s.toFinset, s.count k • (d (f k) * ((s.erase k).map f).prod) := by
  rw [← Finset.sum_multiset_map_count]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons k s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head, add_comm,
      ← Multiset.sum_map_mul_left, mul_comm]
    congr 1
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j hj => ?_)
    rw [Multiset.erase_cons_tail_of_mem hj, Multiset.map_cons, Multiset.prod_cons]
    ring
variable {Z R : Type} [CommRing R] [Algebra ℚ R]
theorem pderiv_rat_smul (i : Z) (q : ℚ) (F : MvPowerSeries Z R) : pderiv R i (q • F) = q • pderiv R i F := map_rat_smul (pderiv R i).toLinearMap q F
theorem C_rat_smul (q : ℚ) (r : R) : (C (q • r) : MvPowerSeries Z R) = q • C r := map_rat_smul (C (σ := Z) (R := R)) q r
theorem mo_zero_mul (x y : ℤ) : mo 0 x * mo 0 y = mo 0 (x + y) := by rw [mo_mul_mo, add_zero]
theorem aL_nil (ι : ℕ → X) : aL ι [] = 0 := rfl
theorem aL_cons (ι : ℕ → X) (n : ℕ) (a : List ℕ) : aL ι (n :: a) = aL ι a + Finsupp.single (ι n) 1 := by
  rw [aL, aL, List.map_cons, List.sum_cons, add_comm]
end Y
open Y
noncomputable def outer (rd : Bool) (σ' : Multiset ℕ) : W := expW (Bp rd) * ket rd σ'
namespace Y
noncomputable def cB (rd : Bool) (k : ℕ) : X → S := sel rd 0 fun n => (bet n (-(k : ℤ)) : ℚ) • mo 0 (-(k : ℤ) - n)
theorem emb_rat_smul (q : ℚ) (s : S) : emb (q • s) = q • emb s := by
  have h := map_rat_smul emb.toAddMonoidHom q s
  exact h
theorem embW_lin (c : X → S) : embW (lin c) = lin fun i => emb (c i) := by
  have h := map_lin (Y := X) (A := S) (A' := Tv) emb c
  exact h
theorem pderiv_factor (rd : Bool) (i : X) (k : ℕ) : pderiv Tv i (C (tT k) + (k : ℚ) • embW (sfB' rd k)) = C (emb ((k : ℚ) • cB rd k i)) := by
  rw [map_add, pderiv_C, zero_add, pderiv_rat_smul (R := Tv), sfB', embW_lin, pderiv_lin, emb_rat_smul, C_rat_smul (R := Tv)]
  rfl
theorem pderiv_ket (rd : Bool) (i : X) (σ' : Multiset ℕ) :
    pderiv Tv i (ket rd σ') = ∑ k ∈ σ'.toFinset, C (emb (((k : ℚ) * σ'.count k) • cB rd k i)) * ket rd (σ'.erase k) := by
  rw [ket, der_prod (R := Tv) (B := W) (pderiv Tv i) σ']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_factor, ← Nat.cast_smul_eq_nsmul ℚ, ← smul_mul_assoc, ← C_rat_smul (R := Tv), ← emb_rat_smul, smul_smul, mul_comm (σ'.count k : ℚ), ket]
theorem constantCoeff_outer (rd : Bool) (σ' : Multiset ℕ) : constantCoeff (outer rd σ') = (σ'.map tT).prod := by
  rw [outer, map_mul, constantCoeff_expW (Bp rd), one_mul, constantCoeff_ket]
end Y
theorem pderiv_xo_outer (rd : Bool) {n : ℕ} (hn : 1 ≤ n) (σ' : Multiset ℕ) :
    pderiv Tv (xo rd n) (outer rd σ') = C (JpV n) * outer rd σ' +
      ∑ k ∈ σ'.toFinset, C (emb (((k : ℚ) * σ'.count k * bet n (-(k : ℤ))) • mo 0 (-(k : ℤ) - n))) * outer rd (σ'.erase k) := by
  rw [outer, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_expW (xo rd n) (w := Bp rd) (constantCoeff_lin _), Bp, pderiv_lin, sel_xo rd _ _ hn, pderiv_ket, Finset.mul_sum, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [cB, sel_xo rd _ _ hn, smul_smul, outer, Bp]
    ring
theorem pderiv_xi_outer (rd : Bool) (n : ℕ) (σ' : Multiset ℕ) : pderiv Tv (xi rd n) (outer rd σ') = 0 := by
  rw [outer, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_expW (xi rd n) (w := Bp rd) (constantCoeff_lin _), Bp, pderiv_lin, sel_zero_xi, pderiv_ket, map_zero, zero_mul, mul_zero, add_zero,
    Finset.sum_eq_zero fun k _ => by rw [cB, sel_zero_xi, smul_zero, map_zero, map_zero, zero_mul], mul_zero]
theorem bra_coeff_outer (rd : Bool) (b : List ℕ) (hb : Pos b) (τ σ' : Multiset ℕ) :
    bra τ (fac (aL (xo rd) b) • coeff (aL (xo rd) b) (outer rd σ')) = Yent (mo 0) b τ σ' := by
  induction b generalizing τ σ' with
  | nil => rw [aL_nil, fac_zero, one_smul, coeff_zero_eq_constantCoeff_apply, constantCoeff_outer, bra_prod_tT, Yent_nil _ mo_zero]
  | cons n b ih =>
    have hn : 1 ≤ n := hb n List.mem_cons_self
    have hb' : Pos b := fun m hm => hb m (List.mem_cons_of_mem _ hm)
    rw [aL_cons, borel_step (aL (xo rd) b) (xo rd n) (outer rd σ'), pderiv_xo_outer rd hn, map_add, map_sum, coeff_C_mul, smul_add, Finset.smul_sum, bra_add, bra_sum, ← mul_smul_comm, bra_JpV_mul,
      Yent_cons _ mo_zero_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun l _ => by rw [ih hb']
    · exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul, ← mul_smul_comm, bra_emb_mul, ih hb']
theorem Y1 (rd : Bool) (b : List ℕ) (hb : Pos b) (τ σ' : Multiset ℕ) :
    bra τ (fac (aL (xo rd) b) • coeff (aL (xo rd) b) (expW (Bp rd) * ket rd σ')) =
      ((op b ((τ.sum : ℤ) - σ'.sum) τ σ' : ℤ) : ℚ) • mo 0 ((τ.sum : ℤ) - σ'.sum - b.sum) :=
  bra_coeff_outer rd b hb τ σ'
theorem op_eq_zero_of_zero_mem (b : List ℕ) (r : ℤ) {τ σ : Multiset ℕ} (hτ : 0 ∈ τ) (hσ : 0 ∉ σ) : op b r τ σ = 0 := by
  induction b generalizing r τ σ with
  | nil =>
    unfold op
    split_ifs
    · exact if_neg fun h : τ = σ => hσ (h ▸ hτ)
    · rfl
  | cons n b ih =>
    rw [op, nop, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro k _
      rw [ann, ih _ hτ fun h => hσ (Multiset.mem_of_mem_erase h), mul_zero, mul_zero]
    · intro l hl
      by_cases h0 : l = 0
      · rw [h0, bet, if_pos Nat.cast_zero, zero_mul]
      · rw [cre, if_pos (Multiset.mem_toFinset.1 hl), ih _ ((Multiset.mem_erase_of_ne (Ne.symm h0)).2 hτ) hσ, mul_zero]
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Y2
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial Finset
noncomputable def y0 : List ℕ → Multiset ℕ → (Vu →ₗ[Lu] Lu)
  | [], σ => MvPolynomial.lcoeff Lu (Multiset.toFinsupp σ)
  | n :: a, σ => ∑ l ∈ σ.toFinset, (C (bet n l : ℚ) * T ((l : ℤ) - n)) • y0 a (σ.erase l) + (y0 a σ).comp (JmU n).toLinearMap
theorem y0_nil (σ : Multiset ℕ) (p : Vu) : y0 [] σ p = MvPolynomial.coeff (Multiset.toFinsupp σ) p := rfl
theorem y0_cons (n : ℕ) (a : List ℕ) (σ : Multiset ℕ) (p : Vu) :
    y0 (n :: a) σ p = ∑ l ∈ σ.toFinset, (C (bet n l : ℚ) * T ((l : ℤ) - n)) * y0 a (σ.erase l) p + y0 a σ (JmU n p) := by
  show (∑ l ∈ σ.toFinset, (C (bet n l : ℚ) * T ((l : ℤ) - n)) • y0 a (σ.erase l) + (y0 a σ).comp (JmU n).toLinearMap) p = _
  rw [LinearMap.add_apply, LinearMap.sum_apply]
  rfl
theorem JmU_monomial (n : ℕ) (τ : Multiset ℕ) : JmU n (MvPolynomial.monomial (Multiset.toFinsupp τ) 1) =
    ∑ k ∈ τ.toFinset, ((τ.count k : Lu) * (C ((k : ℚ) * (bet n (-(k : ℤ)) : ℚ)) * T (-(k : ℤ) - n))) • MvPolynomial.monomial (Multiset.toFinsupp (τ.erase k)) (1 : Lu) := by
  rw [JmU, MvPolynomial.mkDerivation_monomial, one_smul, Finsupp.sum, Multiset.toFinsupp_support]
  refine sum_congr rfl fun k _ => ?_
  rw [Multiset.toFinsupp_apply, smul_eq_mul, toFinsupp_erase, MvPolynomial.C_apply, MvPolynomial.monomial_mul, add_zero, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
theorem CT_mul (q q' : ℚ) (x x' : ℤ) : (C q * T x : Lu) * (C q' * T x') = C (q * q') * T (x + x') := by
  rw [T_add, map_mul]
  ring
theorem y0_monomial (a : List ℕ) : ∀ σ τ : Multiset ℕ, y0 a σ (MvPolynomial.monomial (Multiset.toFinsupp τ) 1) =
    C ((op a ((σ.sum : ℤ) - τ.sum) σ τ : ℤ) : ℚ) * T ((σ.sum : ℤ) - τ.sum - a.sum) := by
  induction a with
  | nil =>
    intro σ τ
    rw [y0_nil, MvPolynomial.coeff_monomial]
    by_cases h : σ = τ
    · subst h
      simp [op, one]
    · have h0 : op [] ((σ.sum : ℤ) - τ.sum) σ τ = 0 := by
        unfold op
        split_ifs <;> simp [one, h]
      rw [if_neg fun h' => h (Multiset.toFinsupp.injective h').symm, h0]
      simp
  | cons n a ih =>
    intro σ τ
    rw [y0_cons, JmU_monomial, map_sum]
    show _ = C ((nop n (op a) ((σ.sum : ℤ) - τ.sum) σ τ : ℤ) : ℚ) * _
    unfold nop
    rw [Int.cast_add, Int.cast_sum, Int.cast_sum, map_add, map_sum, map_sum, add_mul, sum_mul, sum_mul]
    have hs : (((n :: a).sum : ℕ) : ℤ) = (n : ℤ) + a.sum := by rw [List.sum_cons, Nat.cast_add]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      have hl' := Multiset.mem_toFinset.1 hl
      have e : (l : ℤ) - n + ((σ.sum : ℤ) - τ.sum - l - a.sum) = (σ.sum : ℤ) - τ.sum - ((n :: a).sum : ℕ) := by rw [hs]; ring
      rw [ih, Basic.sum_erase_cast hl', CT_mul, cre, if_pos hl', show (σ.sum : ℤ) - l - τ.sum = (σ.sum : ℤ) - τ.sum - l by ring, e, Int.cast_mul]
    · refine sum_congr rfl fun k hk => ?_
      have hk' := Multiset.mem_toFinset.1 hk
      have e : -(k : ℤ) - n + ((σ.sum : ℤ) - τ.sum + k - a.sum) = (σ.sum : ℤ) - τ.sum - ((n :: a).sum : ℕ) := by rw [hs]; ring
      have e2 : ((τ.count k : ℕ) : Lu) = C ((τ.count k : ℕ) : ℚ) := (map_natCast (C : ℚ →+* Lu) _).symm
      rw [map_smul, ih, Basic.sum_erase_cast hk', smul_eq_mul, e2, ← mul_assoc (C _) (C _) (T _), ← map_mul, CT_mul, ann,
        show (σ.sum : ℤ) - ((τ.sum : ℤ) - k) = (σ.sum : ℤ) - τ.sum + k by ring, e]
      congr 2
      push_cast
      ring
noncomputable def GG (rd : Bool) (E : ℕ) (σ : Multiset ℕ) (w : W) : PS := braW σ (expW (Ap rd E) * Phi rd w)
theorem mapD_zero (w : W) : mapD (0 : Derivation ℚ Tv Tv) w = 0 := by
  ext α : 1
  show (0 : Derivation ℚ Tv Tv) (MvPowerSeries.coeff α w) = 0
  rfl
theorem pderiv_prod (rd : Bool) (E : ℕ) (i : X) (w : W) : MvPowerSeries.pderiv Tv i (expW (Ap rd E) * Phi rd w) =
    MvPowerSeries.C (sel rd (fun n => HahnSeries.C (JpU E n)) 0 i) * (expW (Ap rd E) * Phi rd w) +
      expW (Ap rd E) * (Phi rd (MvPowerSeries.pderiv Tv i w) + Phi rd (mapD (DD rd i) w)) := by
  have h1 : MvPowerSeries.pderiv Tv i (expW (Ap rd E)) = MvPowerSeries.C (sel rd (fun n => HahnSeries.C (JpU E n)) 0 i) * expW (Ap rd E) := by
    rw [pderiv_expW (A := Tv) i (w := Ap rd E) (constantCoeff_lin _), Ap, pderiv_lin (A := Tv) _ i]
  have h2 : MvPowerSeries.pderiv Tv i (Phi rd w) = Phi rd (MvPowerSeries.pderiv Tv i w) + Phi rd (mapD (DD rd i) w) := pderiv_expD (DD_comm rd) i w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2]
  ring
theorem pderiv_GG_xo (rd : Bool) (E : ℕ) (σ : Multiset ℕ) (n : ℕ) (w : W) :
    MvPowerSeries.pderiv S (xo rd n) (GG rd E σ w) = GG rd E σ (MvPowerSeries.pderiv Tv (xo rd n) w) := by
  have h : (sel rd (fun n => (HahnSeries.C (JpU E n) : Tv)) 0 (xo rd n) : Tv) = 0 := by
    rw [sel_xo']
    unfold z0
    split_ifs <;> rfl
  rw [GG, pderiv_braW, pderiv_prod, h, DD_xo, mapD_zero, map_zero, map_zero, zero_mul, zero_add, add_zero]
  rfl
theorem pderiv_GG_xi (rd : Bool) {E : ℕ} {σ : Multiset ℕ} (hσ : σ.sum ≤ E) {n : ℕ} (hn : 1 ≤ n) {w : W} (hw : MvPowerSeries.pderiv Tv (xi rd n) w = 0) :
    MvPowerSeries.pderiv S (xi rd n) (GG rd E σ w) =
      ∑ l ∈ σ.toFinset, MvPowerSeries.C ((bet n l : ℚ) • mo ((l : ℤ) - n) 0) * GG rd E (σ.erase l) w + GG rd E σ (mapD (JmT n) w) := by
  rw [GG, pderiv_braW, pderiv_prod, sel_xi rd _ _ hn, DD_xi rd hn, hw, map_zero, zero_add, braW_add, braW_C_JpU_mul hσ]
  rfl
theorem constantCoeff_GG (rd : Bool) (E : ℕ) (σ : Multiset ℕ) (w : W) : MvPowerSeries.constantCoeff (GG rd E σ w) = bra σ (MvPowerSeries.constantCoeff w) := by
  rw [GG, constantCoeff_braW, map_mul, constantCoeff_expW (Ap rd E), one_mul, Phi, constantCoeff_expD (DD rd) w]
theorem pdL_GG_xo (rd : Bool) (E : ℕ) (σ : Multiset ℕ) (b : List ℕ) : ∀ w : W, pdL (b.map (xo rd)) (GG rd E σ w) = GG rd E σ (pdL (b.map (xo rd)) w) := by
  induction b with
  | nil => intro w; rfl
  | cons n b ih => intro w; rw [List.map_cons, pdL_cons, pdL_cons, pderiv_GG_xo, ih]
theorem sum_erase_le_sum (σ : Multiset ℕ) (l : ℕ) : (σ.erase l).sum ≤ σ.sum := by
  by_cases h : l ∈ σ
  · have := Multiset.sum_erase h
    omega
  · rw [Multiset.erase_of_notMem h]
theorem coeff_smul_mo_mul (q : ℚ) (x : ℤ) (f : S) (y : ℤ) : ((q • mo x 0) * f).coeff y = (C q * T x) * f.coeff y := by
  rw [smul_mul_assoc, HahnSeries.coeff_smul, mo, HahnSeries.coeff_single_zero_mul, Algebra.smul_def, mul_assoc]
  rfl
theorem Y2 (rd : Bool) (E : ℕ) (a : List ℕ) : Pos a → ∀ (σ : Multiset ℕ) (w : W), σ.sum ≤ E → (∀ n, MvPowerSeries.pderiv Tv (xi rd n) w = 0) →
    MvPowerSeries.constantCoeff (pdL (a.map (xi rd)) (GG rd E σ w)) = (MvPowerSeries.constantCoeff w).map (y0 a σ) := by
  induction a with
  | nil =>
    intro _ σ w _ _
    rw [List.map_nil, pdL_nil, constantCoeff_GG]
    rfl
  | cons n a ih =>
    intro ha σ w hσ hw
    have ha' : Pos a := fun m hm => ha m (List.mem_cons_of_mem _ hm)
    have hw' : ∀ m, MvPowerSeries.pderiv Tv (xi rd m) (mapD (JmT n) w) = 0 := fun m => by
      rw [mapD, pderiv_mapE (A := Tv) (JmT n).toLinearMap (xi rd m) w, hw m, map_zero]
    rw [List.map_cons, pdL_cons, pderiv_GG_xi rd hσ (ha n List.mem_cons_self) (hw n), pdL_add, pdL_sum, map_add, map_sum, ih ha' σ _ hσ hw',
      sum_congr rfl fun l _ => by rw [pdL_C_mul, map_mul, MvPowerSeries.constantCoeff_C, ih ha' (σ.erase l) w ((sum_erase_le_sum σ l).trans hσ) hw]]
    ext y : 2
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sum]
    simp only [coeff_smul_mo_mul]
    show _ = y0 (n :: a) σ ((MvPowerSeries.constantCoeff w).coeff y)
    rw [y0_cons]
    rfl
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.YY
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial Finset
def StY1 : Prop := ∀ (rd : Bool) (b : List ℕ), Pos b → ∀ τ σ' : Multiset ℕ,
  bra τ (fac (aL (xo rd) b) • MvPowerSeries.coeff (aL (xo rd) b) (expW (Bp rd) * ket rd σ')) =
    ((op b ((τ.sum : ℤ) - σ'.sum) τ σ' : ℤ) : ℚ) • mo 0 ((τ.sum : ℤ) - σ'.sum - b.sum)
def StY1' : Prop := ∀ (rd : Bool) (n : ℕ) (σ' : Multiset ℕ), MvPowerSeries.pderiv Tv (xi rd n) (expW (Bp rd) * ket rd σ') = 0
def StOp0 : Prop := ∀ (b : List ℕ) (r : ℤ) (τ σ : Multiset ℕ), 0 ∈ τ → 0 ∉ σ → op b r τ σ = 0
def StY2 : Prop := ∀ (rd : Bool) (E : ℕ) (a : List ℕ) (σ : Multiset ℕ), Pos a → σ.sum ≤ E → ∃ ℓ : Vu →ₗ[Lu] Lu,
  (∀ τ : Multiset ℕ, ℓ (MvPolynomial.monomial (Multiset.toFinsupp τ) 1) = C ((op a ((σ.sum : ℤ) - τ.sum) σ τ : ℤ) : ℚ) * T ((σ.sum : ℤ) - τ.sum - a.sum)) ∧
    ∀ w : W, (∀ n, MvPowerSeries.pderiv Tv (xi rd n) w = 0) →
      MvPowerSeries.constantCoeff (pdL (a.map (xi rd)) (braW σ (expW (Ap rd E) * Phi rd w))) = (MvPowerSeries.constantCoeff w).map ℓ
def StXo : Prop := ∀ (rd : Bool) (E : ℕ) (σ : Multiset ℕ) (b : List ℕ) (w : W),
  pdL (b.map (xo rd)) (braW σ (expW (Ap rd E) * Phi rd w)) = braW σ (expW (Ap rd E) * Phi rd (pdL (b.map (xo rd)) w))
theorem form_eq_sum (ℓ : Vu →ₗ[Lu] Lu) (p : Vu) : ℓ p = ∑ m ∈ p.support, MvPolynomial.coeff m p * ℓ (MvPolynomial.monomial m 1) := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  have e : MvPolynomial.monomial m (MvPolynomial.coeff m p) = MvPolynomial.coeff m p • MvPolynomial.monomial m (1 : Lu) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, smul_eq_mul]
theorem map_eq_fP (h0 : StOp0) {a b : List ℕ} {σ σ' : Multiset ℕ} (hσ' : 0 ∉ σ') (hw : σ.sum = σ'.sum) (ℓ : Vu →ₗ[Lu] Lu)
    (hℓ : ∀ τ : Multiset ℕ, ℓ (MvPolynomial.monomial (Multiset.toFinsupp τ) 1) = C ((op a ((σ.sum : ℤ) - τ.sum) σ τ : ℤ) : ℚ) * T ((σ.sum : ℤ) - τ.sum - a.sum))
    (g : Tv) (hg : ∀ τ : Multiset ℕ, bra τ g = ((op b ((τ.sum : ℤ) - σ'.sum) τ σ' : ℤ) : ℚ) • mo 0 ((τ.sum : ℤ) - σ'.sum - b.sum)) :
    g.map ℓ = fP a b σ σ' := by
  classical
  ext y : 2
  change ℓ (g.coeff y) = _
  have hc : ∀ τ : Multiset ℕ, MvPolynomial.coeff (Multiset.toFinsupp τ) (g.coeff y) =
      if y = (τ.sum : ℤ) - σ'.sum - b.sum then C ((op b ((τ.sum : ℤ) - σ'.sum) τ σ' : ℤ) : ℚ) else 0 := fun τ => by
    rw [← coeff_bra, hg, coeff_smul_mo, T_zero, mul_one]
  have hw' : (σ.sum : ℤ) = σ'.sum := by exact_mod_cast hw
  have key : ℓ (g.coeff y) = C ((mul2 a (-y - b.sum) b (y + b.sum) σ σ' : ℤ) : ℚ) * T (-((a.sum : ℤ) + b.sum) - y) := by
    have e1 : ∑ m ∈ (g.coeff y).support, MvPolynomial.coeff m (g.coeff y) * ℓ (MvPolynomial.monomial m 1) =
        ∑ τ ∈ (g.coeff y).support.image Finsupp.toMultiset,
          MvPolynomial.coeff (Multiset.toFinsupp τ) (g.coeff y) * ℓ (MvPolynomial.monomial (Multiset.toFinsupp τ) 1) := by
      rw [sum_image fun m _ m' _ h => by
        have h' := congrArg Multiset.toFinsupp h
        rwa [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at h']
      exact sum_congr rfl fun m _ => by rw [Finsupp.toMultiset_toFinsupp]
    rw [form_eq_sum, e1, mul2, Int.cast_sum, map_sum, sum_mul]
    refine sum_congr_of_eq_on_inter (fun τ _ h2 => ?_) (fun τ h1 h2 => ?_) fun τ _ h2 => ?_
    · rw [hc]
      split_ifs with hy
      · have h3 : 0 ∈ τ := by
          by_contra h3
          exact h2 (mem_Pz.2 ⟨by omega, h3⟩)
        rw [h0 b _ τ σ' h3 hσ', Int.cast_zero, map_zero, zero_mul]
      · rw [zero_mul]
    · have h3 := (mem_Pz.1 h1).1
      have h4 : MvPolynomial.coeff (Multiset.toFinsupp τ) (g.coeff y) = 0 := by
        by_contra h4
        exact h2 (mem_image.2 ⟨Multiset.toFinsupp τ, MvPolynomial.mem_support_iff.2 h4, Multiset.toFinsupp_toMultiset τ⟩)
      rw [hc, if_pos (by omega), show (τ.sum : ℤ) - σ'.sum = y + b.sum by omega] at h4
      rw [Int.cast_mul, map_mul, h4, mul_zero, zero_mul]
    · have h3 := (mem_Pz.1 h2).1
      rw [hc, if_pos (by omega), hℓ, show (τ.sum : ℤ) - σ'.sum = y + b.sum by omega, show (σ.sum : ℤ) - τ.sum = -y - b.sum by omega,
        show -y - (b.sum : ℤ) - a.sum = -((a.sum : ℤ) + b.sum) - y by ring, Int.cast_mul, map_mul]
      ring
  rw [key, fP, Series.diag, HahnSeries.coeff_ofSuppBddBelow]
  split_ifs with hy
  · rfl
  · rw [mul2_eq_zero a b _ σ (by omega), Int.cast_zero, map_zero, zero_mul]
theorem aL_eq_expo (ι : ℕ → X) (a : List ℕ) : aL ι a = expo (a.map ι) := by
  rw [aL, expo, List.map_map]
  rfl
theorem stY_of (h1 : StY1) (h1' : StY1') (h0 : StOp0) (h2 : StY2) (hxo : StXo) : StY := by
  intro rd E a b σ σ' ha hb _ hσ' hw hE
  obtain ⟨ℓ, hℓ, hform⟩ := h2 rd E a σ ha hE
  have hfree : ∀ n, MvPowerSeries.pderiv Tv (xi rd n) (pdL (b.map (xo rd)) (expW (Bp rd) * ket rd σ')) = 0 := fun n =>
    (pderiv_pdL (R := Tv) (xi rd n) (b.map (xo rd)) (expW (Bp rd) * ket rd σ')).trans (by rw [h1' rd n σ']; exact pdL_zero (R := Tv) _)
  have e : aL (xi rd) a + aL (xo rd) b = expo (b.map (xo rd) ++ a.map (xi rd)) := by
    rw [expo_append, aL_eq_expo, aL_eq_expo, add_comm]
  have hb0 := borel_zero (R := Tv) (b.map (xo rd)) (expW (Bp rd) * ket rd σ')
  rw [e, borel_zero, pdL_append, plusSide, hxo, hform _ hfree, ← hb0, ← aL_eq_expo]
  exact map_eq_fP h0 hσ' hw ℓ hℓ _ (h1 rd b hb · σ')
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.YMain
section
namespace GeneralPieces.GenF
theorem stY1 : StY1 := fun rd b hb τ σ' => Y1 rd b hb τ σ'
theorem stY1' : StY1' := fun rd n σ' => pderiv_xi_outer rd n σ'
theorem stOp0 : StOp0 := fun b r _ _ h h' => op_eq_zero_of_zero_mem b r h h'
theorem stY2 : StY2 := fun rd E a σ ha hE => ⟨y0 a σ, y0_monomial a σ, fun w hw => Y2 rd E a ha σ w hE hw⟩
theorem stXo : StXo := fun rd E σ b w => pdL_GG_xo rd E σ b w
theorem stY : StY := stY_of stY1 stY1' stOp0 stY2 stXo
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Kappa
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson MvPowerSeries Finset
noncomputable def wtX : (X →₀ ℕ) →+ ℕ := Finsupp.weight (Sum.elim id id : X → ℕ)
theorem wtX_single (i : X) (m : ℕ) : wtX (Finsupp.single i m) = m * Sum.elim id id i := by
  rw [wtX, Finsupp.weight_single, smul_eq_mul]
theorem wtX_xi (rd : Bool) (n : ℕ) : wtX (Finsupp.single (xi rd n) 1) = n := by
  rw [wtX_single, one_mul]
  cases rd <;> rfl
theorem wtX_xo (rd : Bool) (n : ℕ) : wtX (Finsupp.single (xo rd n) 1) = n := by
  rw [wtX_single, one_mul]
  cases rd <;> rfl
theorem wtX_list_sum (ι : ℕ → X) (hι : ∀ n, wtX (Finsupp.single (ι n) 1) = n) (a : List ℕ) : wtX (a.map fun n => Finsupp.single (ι n) 1).sum = a.sum := by
  induction a with
  | nil => simp
  | cons n a ih => rw [List.map_cons, List.sum_cons, map_add, hι, ih, List.sum_cons]
theorem wtX_list_xi (rd : Bool) (a : List ℕ) : wtX (a.map fun n => Finsupp.single (xi rd n) 1).sum = a.sum := wtX_list_sum _ (wtX_xi rd) a
theorem wtX_list_xo (rd : Bool) (a : List ℕ) : wtX (a.map fun n => Finsupp.single (xo rd n) 1).sum = a.sum := wtX_list_sum _ (wtX_xo rd) a
theorem wtX_list_inl (a : List ℕ) : wtX (a.map fun n => Finsupp.single (Sum.inl n : X) 1).sum = a.sum := wtX_list_xi false a
theorem wtX_list_inr (a : List ℕ) : wtX (a.map fun n => Finsupp.single (Sum.inr n : X) 1).sum = a.sum := wtX_list_xo false a
theorem eq_add_single {α : X →₀ ℕ} (hα : α.degree = 2) {i i' : X} (hi : i ∈ α.support) (hi' : i' ∈ α.support) (hne : i ≠ i') :
    α = Finsupp.single i 1 + Finsupp.single i' 1 := by
  classical
  have h1 : 1 ≤ α i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have h2 : 1 ≤ α i' := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi')
  have hle : Finsupp.single i 1 + Finsupp.single i' 1 ≤ α := by
    intro x
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with a b b
    · exact absurd (a.trans b.symm) hne
    · subst a
      simpa using h1
    · subst b
      simpa using h2
    · simp
  obtain ⟨γ, hγ⟩ := exists_add_of_le hle
  have hd : γ.degree = 0 := by
    have := congrArg Finsupp.degree hγ
    rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hα] at this
    omega
  rw [Finsupp.degree_eq_zero_iff] at hd
  rw [hγ, hd, add_zero]
def GamX (i i' : X) : ℚ := sel false (fun p => sel false 0 (fun q => (Gam p q : ℚ)) i') 0 i
noncomputable def kapQ : MvPowerSeries X ℚ := bil GamX
noncomputable def gam (α : X →₀ ℕ) : ℚ := coeff α (expW kapQ)
theorem kapS_eq_P {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : kapS p q = (Gam p q : ℚ) • epsP ^ (p + q) := kappa_sum hp hq
theorem kapS_eq_M {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : kapS p q = (Gam q p : ℚ) • epsM ^ (q + p) := by
  rw [← kappa'_sum hq hp, kapS, sumP, sumM]
  exact ser_congr _ _ fun k => by ring
theorem z0_zero' {R : Type} [Zero R] (n : ℕ) : z0 (0 : ℕ → R) n = 0 := by
  unfold z0
  split_ifs <;> rfl
theorem z0_at_zero {R : Type} [Zero R] (f : ℕ → R) : z0 f 0 = 0 := if_pos rfl
theorem z0_of_pos {R : Type} [Zero R] (f : ℕ → R) {n : ℕ} (hn : 1 ≤ n) : z0 f n = f n := if_neg (by omega)
theorem entry_false {α : X →₀ ℕ} (hα : α.degree = 2) {i i' : X} (hi : i ∈ α.support) (hi' : i' ∈ α.support) :
    sel false (fun p => sel false 0 (fun q => kapS p q) i') 0 i = algebraMap ℚ S (GamX i i') * epsP ^ wtX α := by
  rcases i with p | p
  · rcases i' with q | q
    · change z0 (fun p => z0 (0 : ℕ → S) q) p = algebraMap ℚ S (z0 (fun p => z0 (0 : ℕ → ℚ) q) p) * _
      simp only [z0_zero']
      rw [show (fun _ : ℕ => (0 : S)) = 0 from rfl, show (fun _ : ℕ => (0 : ℚ)) = 0 from rfl, z0_zero', z0_zero', map_zero, zero_mul]
    · change z0 (fun p => z0 (fun q => kapS p q) q) p = algebraMap ℚ S (z0 (fun p => z0 (fun q => (Gam p q : ℚ)) q) p) * _
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [z0_at_zero, z0_at_zero, map_zero, zero_mul]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [z0_of_pos _ hp, z0_of_pos _ hp, z0_at_zero, z0_at_zero, map_zero, zero_mul]
      rw [z0_of_pos _ hp, z0_of_pos _ hp, z0_of_pos _ hq, z0_of_pos _ hq, kapS_eq_P hp hq, eq_add_single hα hi hi' (by simp), map_add, wtX_single,
        wtX_single, Algebra.smul_def]
      simp
  · change z0 (0 : ℕ → S) p = algebraMap ℚ S (z0 (0 : ℕ → ℚ) p) * _
    rw [z0_zero', z0_zero', map_zero, zero_mul]
theorem entry_true {α : X →₀ ℕ} (hα : α.degree = 2) {i i' : X} (hi : i ∈ α.support) (hi' : i' ∈ α.support) :
    sel true (fun p => sel true 0 (fun q => kapS p q) i') 0 i = algebraMap ℚ S (GamX i' i) * epsM ^ wtX α := by
  rcases i with p | p
  · change z0 (0 : ℕ → S) p = _
    rw [z0_zero']
    rcases i' with q | q
    · change 0 = algebraMap ℚ S (z0 (fun q => z0 (0 : ℕ → ℚ) p) q) * _
      simp only [z0_zero']
      rw [show (fun _ : ℕ => (0 : ℚ)) = 0 from rfl, z0_zero', map_zero, zero_mul]
    · change 0 = algebraMap ℚ S (z0 (0 : ℕ → ℚ) q) * _
      rw [z0_zero', map_zero, zero_mul]
  · rcases i' with q | q
    · change z0 (fun p => z0 (fun q => kapS p q) q) p = algebraMap ℚ S (z0 (fun q => z0 (fun p => (Gam q p : ℚ)) p) q) * _
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [z0_at_zero, z0_at_zero, map_zero, zero_mul]
        · rw [z0_at_zero, z0_of_pos _ hq, z0_at_zero, map_zero, zero_mul]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [z0_of_pos _ hp, z0_at_zero, z0_at_zero, map_zero, zero_mul]
      rw [z0_of_pos _ hp, z0_of_pos _ hq, z0_of_pos _ hq, z0_of_pos _ hp, kapS_eq_M hp hq, eq_add_single hα hi' hi (by simp), map_add, wtX_single,
        wtX_single, Algebra.smul_def]
      simp
    · change z0 (fun p => z0 (0 : ℕ → S) q) p = algebraMap ℚ S (z0 (0 : ℕ → ℚ) q) * _
      simp only [z0_zero']
      rw [show (fun _ : ℕ => (0 : S)) = 0 from rfl, z0_zero', map_zero, zero_mul]
theorem coeff_kap_false (α : X →₀ ℕ) : coeff α (kap false) = algebraMap ℚ S (coeff α kapQ) * epsP ^ wtX α := by
  change (if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, sel false (fun p => sel false 0 (fun q => kapS p q) i') 0 i else 0) =
    algebraMap ℚ S (if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, GamX i i' else 0) * _
  split_ifs with h
  · rw [map_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [map_sum, sum_mul]
    exact sum_congr rfl fun i' hi' => entry_false h hi hi'
  · rw [map_zero, zero_mul]
theorem coeff_kap_true (α : X →₀ ℕ) : coeff α (kap true) = algebraMap ℚ S (coeff α kapQ) * epsM ^ wtX α := by
  change (if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, sel true (fun p => sel true 0 (fun q => kapS p q) i') 0 i else 0) =
    algebraMap ℚ S (if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, GamX i i' else 0) * _
  split_ifs with h
  · rw [sum_comm (f := fun i i' => GamX i i'), map_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [map_sum, sum_mul]
    exact sum_congr rfl fun i' hi' => entry_true h hi hi'
  · rw [map_zero, zero_mul]
theorem coeff_expW_kap_false (α : X →₀ ℕ) : coeff α (expW (kap false)) = gam α • epsP ^ wtX α := by
  rw [coeff_expW_of_weight wtX epsP kapQ coeff_kap_false, Algebra.smul_def, gam]
theorem coeff_expW_kap_true (α : X →₀ ℕ) : coeff α (expW (kap true)) = gam α • epsM ^ wtX α := by
  rw [coeff_expW_of_weight wtX epsM kapQ coeff_kap_true, Algebra.smul_def, gam]
end GeneralPieces.GenF
end
-- GeneralPieces.GenF.Assemble
section
namespace GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson MvPowerSeries Finset
noncomputable def ex (a b : List ℕ) : X →₀ ℕ := aL Sum.inl a + aL Sum.inr b
theorem ex_false (a b : List ℕ) : aL (xi false) a + aL (xo false) b = ex a b := rfl
theorem ex_true (a b : List ℕ) : aL (xi true) b + aL (xo true) a = ex a b := add_comm _ _
theorem wtX_ex (a b : List ℕ) : wtX (ex a b) = a.sum + b.sum := by
  rw [ex, map_add, aL, aL, wtX_list_inl, wtX_list_inr]
theorem aL_apply_ne_zero {ι : ℕ → X} {a : List ℕ} {i : X} (h : aL ι a i ≠ 0) : ∃ n ∈ a, i = ι n := by
  classical
  induction a with
  | nil => exact absurd rfl h
  | cons n a ih =>
    unfold aL at h ih
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply] at h
    by_cases h1 : Finsupp.single (ι n) 1 i = 0
    · rw [h1, zero_add] at h
      obtain ⟨m, hm, e⟩ := ih h
      exact ⟨m, List.mem_cons_of_mem _ hm, e⟩
    · rw [Finsupp.single_apply] at h1
      have h2 : ι n = i := by
        by_contra h2
        exact h1 (if_neg h2)
      exact ⟨n, List.mem_cons_self, h2.symm⟩
theorem eq_zero_of_wtX {a b : List ℕ} (ha : Pos a) (hb : Pos b) {γ : X →₀ ℕ} (hγ : γ ≤ ex a b) (h0 : wtX γ = 0) : γ = 0 := by
  ext i
  by_contra hi
  have h1 : ex a b i ≠ 0 := fun h => hi (Nat.le_zero.1 (h ▸ hγ i))
  have h2 : (Sum.elim id id : X → ℕ) i ≠ 0 := by
    rw [ex, Finsupp.add_apply] at h1
    by_cases h3 : aL Sum.inl a i = 0
    · rw [h3, zero_add] at h1
      obtain ⟨n, hn, rfl⟩ := aL_apply_ne_zero h1
      exact (Nat.pos_iff_ne_zero.1 (hb n hn))
    · obtain ⟨n, hn, rfl⟩ := aL_apply_ne_zero h3
      exact (Nat.pos_iff_ne_zero.1 (ha n hn))
  have h4 := Finsupp.le_weight (Sum.elim id id : X → ℕ) h2 γ
  exact hi (Nat.le_zero.1 (h0 ▸ h4))
theorem snd_eq_zero {a b : List ℕ} (ha : Pos a) (hb : Pos b) {p : (X →₀ ℕ) × (X →₀ ℕ)} (hp : p ∈ antidiagonal (ex a b)) (hw : wtX p.1 = a.sum + b.sum) :
    p.2 = 0 := by
  have e := mem_antidiagonal.1 hp
  have h1 : wtX p.1 + wtX p.2 = a.sum + b.sum := by rw [← map_add, e, wtX_ex]
  exact eq_zero_of_wtX ha hb (e ▸ le_add_self) (by omega)
theorem fM_eq_fP (a b : List ℕ) (π σ : Multiset ℕ) : fM a b π σ = fP b a π σ := by
  unfold fM fP
  rw [add_comm]
theorem mul2_eq_zero_of_sum_ne (a b : List ℕ) {r r' : ℤ} (h : r + r' = 0) {π σ : Multiset ℕ} (hne : π.sum ≠ σ.sum) : mul2 a r b r' π σ = 0 := by
  unfold mul2
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_contra h0
  have h1 := op_grade (left_ne_zero_of_mul h0)
  have h2 := op_grade (right_ne_zero_of_mul h0)
  exact hne (by omega)
theorem fP_eq_zero (a b : List ℕ) {π σ : Multiset ℕ} (hne : π.sum ≠ σ.sum) : fP a b π σ = 0 := ext_cf fun x y => by
  have h := cfP_fP a b π σ x y
  rw [cfP] at h
  rw [h, cf_zero]
  split_ifs with h1
  · rw [mul2_eq_zero_of_sum_ne a b (by omega) hne, Int.cast_zero]
  · rfl
theorem compare_plus (h15 : StTwoOrders) (hY : StY) {a b : List ℕ} (ha : Pos a) (hb : Pos b) {π σ : Multiset ℕ} (hπ : 0 ∉ π) (hσ : 0 ∉ σ) (hw : π.sum = σ.sum)
    {E : ℕ} (hE : π.sum ≤ E) : fP a b π σ = fac (ex a b) • ∑ p ∈ antidiagonal (ex a b), (gam p.1 • epsP ^ wtX p.1) * coeff p.2 (normal false E π σ) := by
  rw [← hY false E a b π σ ha hb hπ hσ hw hE, ex_false, h15, coeff_mul]
  simp_rw [coeff_expW_kap_false]
theorem compare_minus (h15 : StTwoOrders) (hY : StY) {a b : List ℕ} (ha : Pos a) (hb : Pos b) {π σ : Multiset ℕ} (hπ : 0 ∉ π) (hσ : 0 ∉ σ) (hw : π.sum = σ.sum)
    {E : ℕ} (hE : π.sum ≤ E) : fM a b π σ = fac (ex a b) • ∑ p ∈ antidiagonal (ex a b), (gam p.1 • epsM ^ wtX p.1) * coeff p.2 (normal true E π σ) := by
  rw [fM_eq_fP, ← hY true E b a π σ hb ha hπ hσ hw hE, ex_true, h15, coeff_mul]
  simp_rw [coeff_expW_kap_true]
theorem sum_filter_map {ι : Type} (l : List ι) (F : ι → ℚ × ℕ × L) (H : ℕ) :
    (((l.map F).filter fun c => c.2.1 = H).map fun c => c.1).sum = (l.map fun x => if (F x).2.1 = H then (F x).1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, List.sum_cons]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, ih]
    · rw [ih, zero_add]
end GeneralPieces.GenF
namespace GeneralPieces
open GeneralPieces.Series GeneralPieces.GenF ClauseBound.Boson MvPowerSeries Finset
theorem stExpansion_of (h15 : StTwoOrders) (hN1 : StN1) (hN2 : StN2) (hN3 : StN3) (hY : StY) : StExpansion := by
  intro a b ha hb
  refine ⟨fac (ex a b) * gam (ex a b), fun π σ hπ hσ => ?_⟩
  by_cases hw : π.sum = σ.sum
  swap
  · have hne : π ≠ σ := fun h => hw (by rw [h])
    exact ⟨{  terms := [(fac (ex a b) * gam (ex a b), a.sum + b.sum, 0)]
              le := fun c hc => by rw [List.mem_singleton.1 hc]
              plus := by simp [fP_eq_zero a b hw]
              minus := by simp [fM_eq_fP, fP_eq_zero b a hw]
              top := fun c hc _ => by rw [List.mem_singleton.1 hc, if_neg hne]
              tot := by simp
              vac := fun h1 h2 => absurd (h1.trans h2.symm) hne }⟩
  choose n hnP hnM using fun γ => hN1 π.sum π σ γ le_rfl
  have hsum : ∀ (ε : S) (φ : L → S), (((antidiagonal (ex a b)).toList.map fun p => (fac (ex a b) * gam p.1, wtX p.1, n p.2)).map
      fun c : ℚ × ℕ × L => c.1 • (ε ^ c.2.1 * φ c.2.2)).sum = fac (ex a b) • ∑ p ∈ antidiagonal (ex a b), (gam p.1 • ε ^ wtX p.1) * φ (n p.2) := by
    intro ε φ
    rw [List.map_map, Finset.sum_map_toList, smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Function.comp_apply, smul_mul_assoc, smul_smul]
  refine ⟨{ terms := (antidiagonal (ex a b)).toList.map fun p => (fac (ex a b) * gam p.1, wtX p.1, n p.2)
            le := ?_, plus := ?_, minus := ?_, top := ?_, tot := ?_, vac := ?_ }⟩
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have e := mem_antidiagonal.1 (mem_toList.1 hp)
    have h1 : wtX p.1 + wtX p.2 = a.sum + b.sum := by rw [← map_add, e, wtX_ex]
    exact h1 ▸ Nat.le_add_right _ _
  · rw [hsum epsP toP, compare_plus h15 hY ha hb hπ hσ hw le_rfl]
    simp_rw [hnP]
  · rw [hsum epsM toM, compare_minus h15 hY ha hb hπ hσ hw le_rfl]
    simp_rw [hnM]
  · intro c hc hH
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have h0 := snd_eq_zero ha hb (mem_toList.1 hp) hH
    refine toP_injective ?_
    change toP (n p.2) = _
    rw [← hnP, h0, coeff_zero_eq_constantCoeff_apply, hN2]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  · rw [sum_filter_map, Finset.sum_map_toList]
    rw [Finset.sum_eq_single (ex a b, 0)]
    · rw [if_pos (wtX_ex a b)]
    · intro p hp hne
      refine if_neg fun hH => hne ?_
      have h0 := snd_eq_zero ha hb hp hH
      have e := mem_antidiagonal.1 hp
      rw [h0, add_zero] at e
      exact Prod.ext e h0
    · intro h
      exact absurd (mem_antidiagonal.2 (add_zero _)) h
  · intro hπ0 hσ0 c hc hlt
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have e := mem_antidiagonal.1 (mem_toList.1 hp)
    have hne : p.2 ≠ 0 := by
      intro h0
      rw [h0, add_zero] at e
      have h1 : wtX p.1 < a.sum + b.sum := hlt
      rw [e, wtX_ex] at h1
      exact lt_irrefl _ h1
    refine toP_injective ?_
    change toP (n p.2) = _
    rw [← hnP, hπ0, hσ0, hN3, map_zero, coeff_one, if_neg hne]
end GeneralPieces
end
-- GeneralPieces.Series.OneLaurent
section
namespace GeneralPieces.Series
open ClauseBound.Boson
variable {a b : List ℕ} {G : ℚ} {π σ : Multiset ℕ}
noncomputable def Expansion.F (X : Expansion a b G π σ) : L := (X.terms.map fun c => c.1 • (dW ^ (a.sum + b.sum - c.2.1) * c.2.2)).sum
theorem pow_mul_term {A : Type} [CommRing A] [Algebra ℚ A] {d e : A} (h : d * e = 1) {N H : ℕ} (hN : N ≤ H) (r : ℚ) (n : A) :
    d ^ H * (r • (e ^ N * n)) = r • (d ^ (H - N) * n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_sub_cancel_left, mul_smul_comm, pow_add, show d ^ N * d ^ k * (e ^ N * n) = (d * e) ^ N * (d ^ k * n) by rw [mul_pow]; ring, h, one_pow, one_mul]
theorem pow_mul_terms (φ : L →ₐ[ℚ] S) {e : S} (h : φ dW * e = 1) (H : ℕ) (l : List (ℚ × ℕ × L)) (hl : ∀ c ∈ l, c.2.1 ≤ H) :
    φ dW ^ H * (l.map fun c => c.1 • (e ^ c.2.1 * φ c.2.2)).sum = φ (l.map fun c => c.1 • (dW ^ (H - c.2.1) * c.2.2)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'), map_add,
      pow_mul_term h (hl c List.mem_cons_self), map_smul, map_mul, map_pow]
theorem Expansion.dW_pow_mul_fP (X : Expansion a b G π σ) : toP dW ^ (a.sum + b.sum) * fP a b π σ = toP X.F := by
  rw [X.plus, Expansion.F]
  exact pow_mul_terms toP dW_mul_epsP _ _ X.le
theorem Expansion.dW_pow_mul_fM (X : Expansion a b G π σ) : toM dW ^ (a.sum + b.sum) * fM a b π σ = toM X.F := by
  rw [X.minus, Expansion.F]
  exact pow_mul_terms toM dW_mul_epsM _ _ X.le
noncomputable def ev : L →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ (ℤ × ℤ) 1
theorem ev_W (x y : ℤ) : ev (W x y) = 1 := by
  rw [ev, W, AddMonoidAlgebra.lift_single]
  simp
theorem ev_dW : ev dW = 0 := by rw [dW, map_sub, ev_W, ev_W, sub_self]
theorem ev_terms (H : ℕ) (v : L) (l : List (ℚ × ℕ × L)) (hl : ∀ c ∈ l, c.2.1 ≤ H) (ht : ∀ c ∈ l, c.2.1 = H → c.2.2 = v) :
    ev (l.map fun c => c.1 • (dW ^ (H - c.2.1) * c.2.2)).sum = ((l.filter fun c => c.2.1 = H).map fun c => c.1).sum * ev v := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) (fun c' hc' => ht c' (List.mem_cons_of_mem _ hc')),
      map_smul, map_mul, map_pow, ev_dW]
    by_cases h : c.2.1 = H
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ht c List.mem_cons_self h, h, Nat.sub_self, pow_zero, one_mul, smul_eq_mul, add_mul]
    · have h2 := hl c List.mem_cons_self
      rw [List.filter_cons_of_neg (by simpa using h), zero_pow (by omega), zero_mul, smul_zero, zero_add]
theorem Expansion.ev_F (X : Expansion a b G π σ) : ev X.F = if π = σ then G else 0 := by
  rw [Expansion.F, ev_terms _ _ _ X.le X.top, X.tot]
  split_ifs <;> simp
end GeneralPieces.Series
end
-- GeneralPieces.Series.ReadOff
section
namespace GeneralPieces.Series
open ClauseBound.Boson Finset
theorem W_mul_W (x y x' y' : ℤ) : W x y * W x' y' = W (x + x') (y + y') := by
  rw [W, W, W, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk]
theorem W_pow (x y : ℤ) (n : ℕ) : W x y ^ n = W (n * x) (n * y) := by
  rw [W, W, AddMonoidAlgebra.single_pow, one_pow]
  simp
theorem dW_pow (H : ℕ) : dW ^ H = ∑ i ∈ range (H + 1), ((-1) ^ i * (H.choose i : ℚ)) • W (H - i) i := by
  rw [dW, sub_eq_neg_add, add_pow]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ H := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [neg_pow, W_pow, W_pow, mul_assoc ((-1 : L) ^ i), W_mul_W, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast, Nat.cast_sub hi']
  simp only [mul_zero, mul_one, zero_add, add_zero]
  ring
theorem cfP_dW_pow_mul (H : ℕ) (f : Lp) (x y : ℤ) :
    cfP (toP dW ^ H * f) x y = ∑ i ∈ range (H + 1), ((-1) ^ i * (H.choose i : ℚ)) * cfP f (x - (H - i)) (y - i) := by
  rw [← map_pow, dW_pow, map_sum, sum_mul, cfP, cf_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, toP_W, smul_mul_assoc, cf_smul, cf_mo_mul, cfP]
theorem cfM_dW_pow_mul (H : ℕ) (f : Lm) (x y : ℤ) :
    cfM (toM dW ^ H * f) x y = ∑ i ∈ range (H + 1), ((-1) ^ i * (H.choose i : ℚ)) * cfM f (x - (H - i)) (y - i) := by
  rw [← map_pow, dW_pow, map_sum, sum_mul, cfM, cf_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, toM_W, smul_mul_assoc, cf_smul, cf_mo_mul, cfM]
def qP (a b : List ℕ) (s : ℤ) (π σ : Multiset ℕ) : ℤ :=
  ∑ i ∈ range (a.sum + b.sum + 1), (-1) ^ i * ((a.sum + b.sum).choose i : ℤ) * mul2 a (s - b.sum + i) b (b.sum - s - i) π σ
def qM (a b : List ℕ) (s : ℤ) (π σ : Multiset ℕ) : ℤ :=
  ∑ i ∈ range (a.sum + b.sum + 1), (-1) ^ i * ((a.sum + b.sum).choose i : ℤ) * mul2 b (b.sum - s - i) a (s - b.sum + i) π σ
variable {a b : List ℕ} {G : ℚ} {π σ : Multiset ℕ}
theorem Expansion.coeff_F_P (X : Expansion a b G π σ) (s : ℤ) : X.F.coeff (s, -s) = qP a b s π σ := by
  rw [← cfP_toP, ← X.dW_pow_mul_fP, cfP_dW_pow_mul, qP, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cfP_fP, if_pos (by push_cast; ring), show s - (((a.sum + b.sum : ℕ) : ℤ) - i) + a.sum = s - b.sum + i by push_cast; ring,
    show -s - (i : ℤ) + b.sum = b.sum - s - i by ring]
  push_cast
  ring
theorem Expansion.coeff_F_M (X : Expansion a b G π σ) (s : ℤ) : X.F.coeff (s, -s) = qM a b s π σ := by
  rw [← cfM_toM, ← X.dW_pow_mul_fM, cfM_dW_pow_mul, qM, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cfM_fM, if_pos (by push_cast; ring), show s - (((a.sum + b.sum : ℕ) : ℤ) - i) + a.sum = s - b.sum + i by push_cast; ring,
    show -s - (i : ℤ) + b.sum = b.sum - s - i by ring]
  push_cast
  ring
theorem Expansion.coeff_F_of_ne (X : Expansion a b G π σ) {x y : ℤ} (h : x + y ≠ 0) : X.F.coeff (x, y) = 0 := by
  rw [← cfP_toP, ← X.dW_pow_mul_fP, cfP_dW_pow_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [cfP_fP, if_neg (fun g => h (by push_cast at g; linarith)), mul_zero]
theorem Expansion.qP_eq_qM (X : Expansion a b G π σ) (s : ℤ) : qP a b s π σ = qM a b s π σ :=
  Int.cast_injective (α := ℚ) (by rw [← X.coeff_F_P, X.coeff_F_M])
theorem qP_eq_zero_of_lt (a b : List ℕ) (π : Multiset ℕ) {σ : Multiset ℕ} {s : ℤ} (h : (σ.sum : ℤ) + b.sum < s) : qP a b s π σ = 0 :=
  sum_eq_zero fun i _ => by rw [mul2_eq_zero a b _ π (by omega), mul_zero]
theorem qM_eq_zero_of_lt {a b : List ℕ} (hab : a.sum ≤ b.sum) (π : Multiset ℕ) {σ : Multiset ℕ} {s : ℤ} (h : s < -(σ.sum : ℤ) - b.sum) : qM a b s π σ = 0 :=
  sum_eq_zero fun i hi => by
    have := mem_range.1 hi
    rw [mul2_eq_zero b a _ π (by omega), mul_zero]
theorem Expansion.qP_eq_zero (X : Expansion a b G π σ) (hab : a.sum ≤ b.sum) {s : ℤ} (hs : (σ.sum : ℤ) + b.sum < |s|) : qP a b s π σ = 0 := by
  rcases lt_abs.1 hs with h | h
  · exact qP_eq_zero_of_lt a b π h
  · rw [X.qP_eq_qM, qM_eq_zero_of_lt hab π (by omega)]
theorem Expansion.F_eq (X : Expansion a b G π σ) (hab : a.sum ≤ b.sum) :
    X.F = ∑ s ∈ Icc (-((σ.sum : ℤ) + b.sum)) ((σ.sum : ℤ) + b.sum), (qP a b s π σ : ℚ) • W s (-s) := by
  ext ⟨x, y⟩
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [W, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : x + y = 0
  · obtain rfl : y = -x := by omega
    rw [X.coeff_F_P, sum_eq_single x]
    · simp
    · intro s _ hs
      rw [if_neg (fun g => hs g.1), mul_zero]
    · intro hx
      rw [X.qP_eq_zero hab (by rw [mem_Icc, not_and_or] at hx; rcases hx with g | g; exacts [lt_abs.2 (Or.inr (by omega)), lt_abs.2 (Or.inl (by omega))])]
      simp
  · rw [X.coeff_F_of_ne h]
    exact (sum_eq_zero fun s _ => by rw [if_neg (fun g => h (by omega)), mul_zero]).symm
theorem Expansion.sum_qP (X : Expansion a b G π σ) (hab : a.sum ≤ b.sum) :
    ∑ s ∈ Icc (-((σ.sum : ℤ) + b.sum)) ((σ.sum : ℤ) + b.sum), (qP a b s π σ : ℚ) = if π = σ then G else 0 := by
  rw [← X.ev_F, X.F_eq hab, map_sum]
  exact sum_congr rfl fun s _ => by rw [map_smul, ev_W, smul_eq_mul, mul_one]
end GeneralPieces.Series
end
-- GeneralPieces.Series.Constant
section
namespace GeneralPieces.Series
open ClauseBound.Boson Finset
theorem op_cons_vac (n : ℕ) (b : List ℕ) (r : ℤ) (τ : Multiset ℕ) :
    op (n :: b) r τ 0 = ∑ l ∈ τ.toFinset, bet n l * op b (r - l) (τ.erase l) 0 := by
  show nop n (op b) r τ 0 = _
  rw [nop, Multiset.toFinset_zero, sum_empty, add_zero]
  exact sum_congr rfl fun l hl => by rw [cre, if_pos (Multiset.mem_toFinset.1 hl)]
theorem bet_eq_zero {n l : ℕ} (h : l < n) : bet n l = 0 := by
  unfold bet
  split_ifs with h0
  · rfl
  · exact Scalars.choose_eq_zero (by omega) (by omega)
theorem bet_self {n : ℕ} (h : 1 ≤ n) : bet n n = 1 := by
  unfold bet
  rw [if_neg (by omega), show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
theorem op_vac_eq_zero (b : List ℕ) : ∀ {r : ℤ} (τ : Multiset ℕ), r < b.sum → op b r τ 0 = 0 := by
  induction b with
  | nil =>
    intro r τ h
    rw [op, if_neg (by simp at h; omega)]
    rfl
  | cons n b ih =>
    intro r τ h
    rw [op_cons_vac]
    refine sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l n with hl | hl
    · rw [bet_eq_zero hl, zero_mul]
    · rw [ih _ (by rw [List.sum_cons, Nat.cast_add] at h; omega), mul_zero]
theorem op_vac {b : List ℕ} (hb : Pos b) : ∀ τ : Multiset ℕ, op b b.sum τ 0 = if τ = (b : Multiset ℕ) then 1 else 0 := by
  induction b with
  | nil =>
    intro τ
    rw [op, if_pos (by simp), one, Multiset.coe_nil]
  | cons n b ih =>
    intro τ
    have hn : 1 ≤ n := hb n List.mem_cons_self
    have hb' : Pos b := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hterm : ∀ l ∈ τ.toFinset, l ≠ n → bet n l * op b (((n :: b).sum : ℕ) - (l : ℤ)) (τ.erase l) 0 = 0 := by
      intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [bet_eq_zero h, zero_mul]
      · rw [op_vac_eq_zero b _ (by rw [List.sum_cons]; push_cast; omega), mul_zero]
    rw [op_cons_vac]
    by_cases hmem : n ∈ τ
    · rw [sum_eq_single_of_mem n (Multiset.mem_toFinset.2 hmem) hterm, bet_self hn, one_mul,
        show (((n :: b).sum : ℕ) : ℤ) - n = (b.sum : ℕ) by rw [List.sum_cons]; push_cast; ring, ih hb']
      refine if_congr ?_ rfl rfl
      rw [← Multiset.cons_coe]
      constructor
      · intro h
        rw [← h, Multiset.cons_erase hmem]
      · intro h
        rw [h, Multiset.erase_cons_head]
    · rw [sum_eq_zero fun l hl => hterm l hl fun h => hmem (h ▸ Multiset.mem_toFinset.1 hl), if_neg]
      intro h
      exact hmem (by rw [h, ← Multiset.cons_coe]; exact Multiset.mem_cons_self _ _)
theorem mul2_vac (a : List ℕ) {b : List ℕ} (hb : Pos b) : mul2 a (-(b.sum : ℤ)) b b.sum 0 0 = op a (-(b.sum : ℤ)) 0 (b : Multiset ℕ) := by
  rw [mul2, sum_eq_single_of_mem (b : Multiset ℕ)]
  · rw [op_vac hb, if_pos rfl, mul_one]
  · rw [mem_Pz]
    refine ⟨by simp, fun h => ?_⟩
    have := hb 0 (by simpa using h)
    omega
  · intro τ _ hτ
    rw [op_vac hb, if_neg hτ, mul_zero]
theorem terms_vac (φ : L →ₐ[ℚ] S) (e : S) (H : ℕ) (l : List (ℚ × ℕ × L)) (hl : ∀ c ∈ l, c.2.1 ≤ H) (ht : ∀ c ∈ l, c.2.1 = H → c.2.2 = 1)
    (hv : ∀ c ∈ l, c.2.1 < H → c.2.2 = 0) :
    (l.map fun c => c.1 • (e ^ c.2.1 * φ c.2.2)).sum = ((l.filter fun c => c.2.1 = H).map fun c => c.1).sum • e ^ H := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) (fun c' hc' => ht c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => hv c' (List.mem_cons_of_mem _ hc'))]
    by_cases h : c.2.1 = H
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ht c List.mem_cons_self h, h, map_one, mul_one, add_smul]
    · rw [List.filter_cons_of_neg (by simpa using h), hv c List.mem_cons_self (lt_of_le_of_ne (hl c List.mem_cons_self) h), map_zero, mul_zero, smul_zero, zero_add]
variable {a b : List ℕ} {G : ℚ}
theorem Expansion.fP_vac (X : Expansion a b G 0 0) : fP a b 0 0 = G • epsP ^ (a.sum + b.sum) := by
  rw [X.plus, terms_vac toP epsP _ _ X.le (fun c hc h => by rw [X.top c hc h, if_pos rfl]) (X.vac rfl rfl), X.tot]
theorem cfP_epsP_pow (N : ℕ) : cfP (epsP ^ N) (-(N : ℤ)) 0 = 1 := by
  rw [cfP, epsP]
  rcases N with _ | N
  · rw [pow_zero, cf_one]
    simp
  · rw [eps_pow_succ, cf_diag, if_pos ⟨le_refl _, by push_cast; ring⟩]
    simp
theorem Expansion.const (X : Expansion a b G 0 0) (hb : Pos b) : G = op a (-(b.sum : ℤ)) 0 (b : Multiset ℕ) := by
  have h1 : cfP (fP a b 0 0) (-((a.sum + b.sum : ℕ) : ℤ)) 0 = G := by
    rw [X.fP_vac, cfP, cf_smul, ← cfP, cfP_epsP_pow, mul_one]
  rw [cfP_fP, if_pos (by push_cast; ring), show -((a.sum + b.sum : ℕ) : ℤ) + a.sum = -(b.sum : ℤ) by push_cast; ring, zero_add, mul2_vac a hb] at h1
  exact h1.symm
end GeneralPieces.Series
end
-- GeneralPieces.Series.LemmaQ
section
namespace GeneralPieces.Series
open ClauseBound.Boson Finset
def pairF (A : FA) (b : List ℕ) : ℤ := (A.map fun c => c.1 * op c.2 (-(b.sum : ℤ)) 0 (b : Multiset ℕ)).sum
theorem sum_list_comm {ι α : Type} (s : Finset ι) (A : List α) (f : ι → α → ℤ) : ∑ i ∈ s, (A.map (f i)).sum = (A.map fun c => ∑ i ∈ s, f i c).sum := by
  induction A with
  | nil => simp
  | cons c A ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
theorem sum_range_two_mul {H h : ℕ} (hH : H ≤ 2 * h) (g : ℕ → ℤ) :
    ∑ i ∈ range (2 * h + 1), (-1) ^ i * (H.choose i : ℤ) * g i = ∑ i ∈ range (H + 1), (-1) ^ i * (H.choose i : ℤ) * g i := by
  refine (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range, not_lt] at hi; omega)]
  simp
variable {A : FA} {b : List ℕ}
theorem Qk_eq_sum (hA : A.Ok b.sum) (s : ℤ) (π σ : Multiset ℕ) : Qk A b s π σ = (A.map fun c => c.1 * qP c.2 b s π σ).sum := by
  unfold Qk
  simp only [← List.sum_map_mul_left]
  rw [sum_list_comm]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [qP, ← sum_range_two_mul (h := b.sum) (by have := (hA c hc).2; omega), mul_sum]
  exact sum_congr rfl fun i _ => by ring
theorem Qk'_eq_sum (hA : A.Ok b.sum) (s : ℤ) (π σ : Multiset ℕ) : Qk' A b s π σ = (A.map fun c => c.1 * qM c.2 b s π σ).sum := by
  unfold Qk'
  simp only [← List.sum_map_mul_left]
  rw [sum_list_comm]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [qM, ← sum_range_two_mul (h := b.sum) (by have := (hA c hc).2; omega), mul_sum]
  exact sum_congr rfl fun i _ => by ring
theorem sum_qP_of (h : StExpansion) {a : List ℕ} (ha : Pos a) (hb : Pos b) (hab : a.sum ≤ b.sum) {π σ : Multiset ℕ} (hπ : 0 ∉ π) (hσ : 0 ∉ σ) :
    ∑ s ∈ Icc (-((σ.sum : ℤ) + b.sum)) ((σ.sum : ℤ) + b.sum), qP a b s π σ = if π = σ then op a (-(b.sum : ℤ)) 0 (b : Multiset ℕ) else 0 := by
  obtain ⟨G, hG⟩ := h a b ha hb
  obtain ⟨X⟩ := hG π σ hπ hσ
  obtain ⟨X0⟩ := hG 0 0 (by simp) (by simp)
  have h1 := X.sum_qP hab
  rw [X0.const hb] at h1
  exact_mod_cast h1
theorem Qk_eq_Qk'_of (h : StExpansion) (hA : A.Ok b.sum) (hb : Pos b) (s : ℤ) {π σ : Multiset ℕ} (hπ : 0 ∉ π) (hσ : 0 ∉ σ) : Qk A b s π σ = Qk' A b s π σ := by
  rw [Qk_eq_sum hA, Qk'_eq_sum hA]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨G, hG⟩ := h c.2 b (hA c hc).1 hb
  obtain ⟨X⟩ := hG π σ hπ hσ
  rw [X.qP_eq_qM]
theorem Qk_eq_zero_of (h : StExpansion) (hA : A.Ok b.sum) (hb : Pos b) {s : ℤ} {π σ : Multiset ℕ} (hπ : 0 ∉ π) (hσ : 0 ∉ σ) (hs : (σ.sum : ℤ) + b.sum < |s|) :
    Qk A b s π σ = 0 := by
  rw [Qk_eq_sum hA]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨G, hG⟩ := h c.2 b (hA c hc).1 hb
  obtain ⟨X⟩ := hG π σ hπ hσ
  rw [X.qP_eq_zero (hA c hc).2 hs, mul_zero]
theorem sum_Qk_of (h : StExpansion) (hA : A.Ok b.sum) (hb : Pos b) {π σ : Multiset ℕ} (hπ : 0 ∉ π) (hσ : 0 ∉ σ) :
    ∑ s ∈ Icc (-((σ.sum : ℤ) + b.sum)) ((σ.sum : ℤ) + b.sum), Qk A b s π σ = if π = σ then pairF A b else 0 := by
  simp only [Qk_eq_sum hA]
  rw [sum_list_comm]
  have h1 : (A.map fun c => ∑ s ∈ Icc (-((σ.sum : ℤ) + b.sum)) ((σ.sum : ℤ) + b.sum), c.1 * qP c.2 b s π σ)
      = A.map fun c => c.1 * if π = σ then op c.2 (-(b.sum : ℤ)) 0 (b : Multiset ℕ) else 0 :=
    List.map_congr_left fun c hc => by rw [← mul_sum, sum_qP_of h (hA c hc).1 hb (hA c hc).2 hπ hσ]
  rw [h1]
  by_cases hπσ : π = σ
  · simp only [if_pos hπσ, pairF]
  · simp only [if_neg hπσ, mul_zero, List.map_const', List.sum_replicate, smul_zero]
end GeneralPieces.Series
end
-- GeneralPieces.GenF.Main
section
namespace GeneralPieces.GenF
theorem stExpansion : GeneralPieces.Series.StExpansion := GeneralPieces.stExpansion_of stTwoOrders (stN1 stNeq) stN2 (stN3 stNeq) stY
end GeneralPieces.GenF
namespace GeneralPieces.Series
open ClauseBound.Boson Finset
variable {A : FA} {b : List ℕ}
end GeneralPieces.Series
end
-- GeneralPieces.Ring.LemmaQ
section
namespace GeneralPieces.LemQ
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring
def StMatA : Prop := ∀ (A : ClauseBound.Boson.FA) (b : List ℕ), A.Ok b.sum → ClauseBound.Boson.Pos b → 1 ≤ b.sum → ∀ (s : ℤ) (π σ : Multiset ℕ), 0 ∉ π → 0 ∉ σ →
  ClauseBound.Boson.Qk A b s π σ = ClauseBound.Boson.Qk' A b s π σ
def StMatB : Prop := ∀ (A : ClauseBound.Boson.FA) (b : List ℕ), A.Ok b.sum → ClauseBound.Boson.Pos b → 1 ≤ b.sum → ∀ (s : ℤ) (π σ : Multiset ℕ), 0 ∉ π → 0 ∉ σ →
  (σ.sum : ℤ) + b.sum < |s| → ClauseBound.Boson.Qk A b s π σ = 0
def StMatC : Prop := ∀ (A : ClauseBound.Boson.FA) (b : List ℕ), A.Ok b.sum → ClauseBound.Boson.Pos b → 1 ≤ b.sum → ∀ (π σ : Multiset ℕ), 0 ∉ π → 0 ∉ σ →
  ∑ s ∈ Icc (-((σ.sum : ℤ) + b.sum)) ((σ.sum : ℤ) + b.sum), ClauseBound.Boson.Qk A b s π σ =
    if π = σ then (A.map fun c => c.1 * ClauseBound.Boson.op c.2 (-(b.sum : ℤ)) 0 (b : Multiset ℕ)).sum else 0
theorem coef_sub (π : Ptn) (f g : V) : coef π (f - g) = coef π f - coef π g := coeff_sub _ _ _ _
theorem coef_zero (π : Ptn) : coef π (0 : V) = 0 := coeff_zero _
theorem coef_sum {ι : Type} (π : Ptn) (s : Finset ι) (F : ι → V) : coef π (∑ i ∈ s, F i) = ∑ i ∈ s, coef π (F i) := coeff_sum _ _ _
theorem eq_sum_of_subset (f : V) (S : Finset Ptn) (hS : ∀ μ, coef μ f ≠ 0 → μ ∈ S) : f = ∑ μ ∈ S, coef μ f • tpow μ := by
  refine ext_coef fun π => ?_
  rw [coef_sum]
  simp only [coef_smul, coef_tpow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra h'
    exact h (hS π h')
theorem eq_sum_ptnsZ {E : ℤ} {f : V} (hf : f ∈ VE E) : f = ∑ μ ∈ ptnsZ E, coef μ f • tpow μ :=
  eq_sum_of_subset f _ fun μ hμ => (mem_ptnsZ E μ).2 ((mem_VE_iff E f).1 hf μ hμ)
theorem coef_part (π : Ptn) (h' : ℕ) (a : V) : coef π (part h' a) = if wt π = h' then coef π a else 0 := by
  unfold coef part
  rw [coeff_weightedHomogeneousComponent]
  have := weight_toFinsupp π
  unfold wgt at this
  rw [this]
def ptnsLe (h : ℕ) : Finset Ptn := (range (h + 1)).biUnion ptns
theorem mem_ptnsLe (h : ℕ) (μ : Ptn) : μ ∈ ptnsLe h ↔ wt μ ≤ h := by
  unfold ptnsLe
  simp only [mem_biUnion, mem_range, mem_ptns]
  exact ⟨fun ⟨e, h1, h2⟩ => by omega, fun h1 => ⟨_, by omega, rfl⟩⟩
theorem eq_sum_ptnsLe {h : ℕ} {a : V} (ha : WtLe h a) : a = ∑ μ ∈ ptnsLe h, coef μ a • tpow μ := by
  refine eq_sum_of_subset a _ fun μ hμ => (mem_ptnsLe h μ).2 ?_
  by_contra hlt
  refine hμ ?_
  rw [ha, coef_sum]
  refine sum_eq_zero fun h' hh' => ?_
  rw [coef_part, if_neg (by have := mem_range.1 hh'; omega)]
structure Tri (T : V → V → V → V) : Prop where
  add₁ : ∀ a a' b f, T (a + a') b f = T a b f + T a' b f
  smul₁ : ∀ (q : ℚ) a b f, T (q • a) b f = q • T a b f
  add₂ : ∀ a b b' f, T a (b + b') f = T a b f + T a b' f
  smul₂ : ∀ (q : ℚ) a b f, T a (q • b) f = q • T a b f
  add₃ : ∀ a b f f', T a b (f + f') = T a b f + T a b f'
  smul₃ : ∀ (q : ℚ) a b f, T a b (q • f) = q • T a b f
namespace Tri
variable {T T' : V → V → V → V}
theorem smul (hT : Tri T) (c : ℚ) : Tri fun a b f => c • T a b f where
  add₁ a a' b f := by rw [hT.add₁, smul_add]
  smul₁ q a b f := by rw [hT.smul₁, smul_comm]
  add₂ a b b' f := by rw [hT.add₂, smul_add]
  smul₂ q a b f := by rw [hT.smul₂, smul_comm]
  add₃ a b f f' := by rw [hT.add₃, smul_add]
  smul₃ q a b f := by rw [hT.smul₃, smul_comm]
theorem sub (hT : Tri T) (hT' : Tri T') : Tri fun a b f => T a b f - T' a b f where
  add₁ a a' b f := by rw [hT.add₁, hT'.add₁]; abel
  smul₁ q a b f := by rw [hT.smul₁, hT'.smul₁, smul_sub]
  add₂ a b b' f := by rw [hT.add₂, hT'.add₂]; abel
  smul₂ q a b f := by rw [hT.smul₂, hT'.smul₂, smul_sub]
  add₃ a b f f' := by rw [hT.add₃, hT'.add₃]; abel
  smul₃ q a b f := by rw [hT.smul₃, hT'.smul₃, smul_sub]
theorem sum {ι : Type} (s : Finset ι) {F : ι → V → V → V → V} (hF : ∀ i, Tri (F i)) : Tri fun a b f => ∑ i ∈ s, F i a b f where
  add₁ a a' b f := by simp only [(hF _).add₁, sum_add_distrib]
  smul₁ q a b f := by simp only [(hF _).smul₁, smul_sum]
  add₂ a b b' f := by simp only [(hF _).add₂, sum_add_distrib]
  smul₂ q a b f := by simp only [(hF _).smul₂, smul_sum]
  add₃ a b f f' := by simp only [(hF _).add₃, sum_add_distrib]
  smul₃ q a b f := by simp only [(hF _).smul₃, smul_sum]
theorem zero₁ (hT : Tri T) (b f : V) : T 0 b f = 0 := by
  have := hT.smul₁ 0 0 b f
  simpa using this
theorem zero₂ (hT : Tri T) (a f : V) : T a 0 f = 0 := by
  have := hT.smul₂ 0 a 0 f
  simpa using this
theorem zero₃ (hT : Tri T) (a b : V) : T a b 0 = 0 := by
  have := hT.smul₃ 0 a b 0
  simpa using this
theorem sum₁ (hT : Tri T) (S : Finset Ptn) (q : Ptn → ℚ) (b f : V) : T (∑ μ ∈ S, q μ • tpow μ) b f = ∑ μ ∈ S, q μ • T (tpow μ) b f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hT.zero₁]
  | insert x S hx ih => rw [sum_insert hx, sum_insert hx, hT.add₁, hT.smul₁, ih]
theorem sum₂ (hT : Tri T) (S : Finset Ptn) (q : Ptn → ℚ) (a f : V) : T a (∑ μ ∈ S, q μ • tpow μ) f = ∑ μ ∈ S, q μ • T a (tpow μ) f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hT.zero₂]
  | insert x S hx ih => rw [sum_insert hx, sum_insert hx, hT.add₂, hT.smul₂, ih]
theorem sum₃ (hT : Tri T) (S : Finset Ptn) (q : Ptn → ℚ) (a b : V) : T a b (∑ μ ∈ S, q μ • tpow μ) = ∑ μ ∈ S, q μ • T a b (tpow μ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hT.zero₃]
  | insert x S hx ih => rw [sum_insert hx, sum_insert hx, hT.add₃, hT.smul₃, ih]
theorem eq_zero (hT : Tri T) {h E : ℕ} (hmon : ∀ μ ν σ : Ptn, wt μ ≤ h → wt ν = h → wt σ = E → T (tpow μ) (tpow ν) (tpow σ) = 0)
    {a b f : V} (ha : WtLe h a) (hb : b ∈ VE h) (hf : f ∈ VE E) : T a b f = 0 := by
  rw [eq_sum_ptnsLe ha, eq_sum_ptnsZ hb, eq_sum_ptnsZ hf, hT.sum₁]
  refine sum_eq_zero fun μ hμ => ?_
  rw [hT.sum₂, sum_eq_zero, smul_zero]
  intro ν hν
  rw [hT.sum₃, sum_eq_zero, smul_zero]
  intro σ hσ
  rw [hmon μ ν σ ((mem_ptnsLe h μ).1 hμ) (by exact_mod_cast (mem_ptnsZ _ ν).1 hν) (by exact_mod_cast (mem_ptnsZ _ σ).1 hσ), smul_zero]
end Tri
theorem angle_add (h i : ℕ) (a a' : V) : angle h i (a + a') = angle h i a + angle h i a' := by
  unfold angle part
  simp only [map_add, smul_add, sum_add_distrib]
theorem angle_smul (h i : ℕ) (q : ℚ) (a : V) : angle h i (q • a) = q • angle h i a := by
  unfold angle part
  simp only [map_smul, smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _
theorem tri_ab (hOp : OpFacts) (h i : ℕ) (r r' : ℤ) : Tri fun a b f => op (angle h i a) r (op b r' f) where
  add₁ a a' b f := by rw [angle_add, hOp.add_left]
  smul₁ q a b f := by rw [angle_smul, hOp.smul_left]
  add₂ a b b' f := by rw [hOp.add_left, hOp.add_right]
  smul₂ q a b f := by rw [hOp.smul_left, hOp.smul_right]
  add₃ a b f f' := by rw [hOp.add_right, hOp.add_right]
  smul₃ q a b f := by rw [hOp.smul_right, hOp.smul_right]
theorem tri_ba (hOp : OpFacts) (h i : ℕ) (r r' : ℤ) : Tri fun a b f => op b r' (op (angle h i a) r f) where
  add₁ a a' b f := by rw [angle_add, hOp.add_left, hOp.add_right]
  smul₁ q a b f := by rw [angle_smul, hOp.smul_left, hOp.smul_right]
  add₂ a b b' f := by rw [hOp.add_left]
  smul₂ q a b f := by rw [hOp.smul_left]
  add₃ a b f f' := by rw [hOp.add_right, hOp.add_right]
  smul₃ q a b f := by rw [hOp.smul_right, hOp.smul_right]
theorem tri_Q (hOp : OpFacts) (h : ℕ) (s : ℤ) : Tri (Q h s) := Tri.sum _ fun i => (tri_ab hOp h i _ _).smul _
theorem tri_Q' (hOp : OpFacts) (h : ℕ) (s : ℤ) : Tri (Q' h s) := Tri.sum _ fun i => (tri_ba hOp h i _ _).smul _
theorem tri_pairing (hOp : OpFacts) (h : ℕ) : Tri fun a b f => pairing h a b • f where
  add₁ a a' b f := by rw [pairing, hOp.add_left, coeff_add, add_smul]; rfl
  smul₁ q a b f := by rw [pairing, hOp.smul_left, coeff_smul, smul_eq_mul, mul_smul]; rfl
  add₂ a b b' f := by rw [pairing, hOp.add_right, coeff_add, add_smul]; rfl
  smul₂ q a b f := by rw [pairing, hOp.smul_right, coeff_smul, smul_eq_mul, mul_smul]; rfl
  add₃ a b f f' := smul_add _ _ _
  smul₃ q a b f := smul_comm _ _ _
noncomputable def lst (μ : Ptn) : List ℕ := toL μ.toList
theorem coe_lst (μ : Ptn) : (lst μ : Multiset ℕ) = toN μ := by
  unfold lst toL toN
  rw [← Multiset.map_coe, Multiset.coe_toList]
theorem sum_lst (μ : Ptn) : (lst μ).sum = wt μ := by
  rw [← Multiset.sum_coe, coe_lst]
  rfl
theorem pos_lst (μ : Ptn) : ClauseBound.Boson.Pos (lst μ) := fun n hn => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hn
  exact k.pos
theorem part_tpow (h' : ℕ) (μ : Ptn) : part h' (tpow μ) = if h' = wt μ then tpow μ else 0 := by
  refine ext_coef fun π => ?_
  rw [coef_part]
  by_cases h : h' = wt μ
  · rw [if_pos h]
    by_cases hπ : wt π = h'
    · rw [if_pos hπ]
    · rw [if_neg hπ, coef_tpow, if_neg]
      rintro rfl
      exact hπ h.symm
  · rw [if_neg h, coef_zero]
    split_ifs with hπ
    · rw [coef_tpow, if_neg]
      rintro rfl
      exact h hπ.symm
    · rfl
theorem angle_tpow {h : ℕ} (i : ℕ) {μ : Ptn} (hμ : wt μ ≤ h) : angle h i (tpow μ) = ((wt μ + h).choose i : ℚ) • tpow μ := by
  unfold angle
  simp only [part_tpow, smul_ite, smul_zero]
  rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
theorem coef_op_tpow (hB : StBridge) (hOp : OpFacts) (μ : Ptn) (r : ℤ) (π σ : Ptn) :
    coef π (op (tpow μ) r (tpow σ)) = (ClauseBound.Boson.op (lst μ) r (toN π) (toN σ) : ℚ) := by
  have h := hOp.mono μ.toList r (tpow σ)
  rw [Multiset.coe_toList] at h
  rw [h]
  exact hB _ _ _ _
theorem sum_Pz (m : ℤ) (F : Multiset ℕ → ℤ) : ∑ τ ∈ ClauseBound.Boson.Pz m, F τ = ∑ τ ∈ ptnsZ m, F (toN τ) := by
  unfold ClauseBound.Boson.Pz ptnsZ
  split_ifs
  · have e : ClauseBound.Boson.P m.toNat = (ptns m.toNat).image toN := by
      unfold ClauseBound.Boson.P ptns
      rw [image_image]
      exact image_congr fun q _ => (toN_map_toPNat' fun i hi => q.parts_pos hi).symm
    rw [e, sum_image toN_injective.injOn]
  · rfl
theorem op_sum_right (hOp : OpFacts) (a : V) (r : ℤ) (S : Finset Ptn) (q : Ptn → ℚ) :
    op a r (∑ μ ∈ S, q μ • tpow μ) = ∑ μ ∈ S, q μ • op a r (tpow μ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := hOp.smul_right a r 0 0
    simpa using this
  | insert x S hx ih => rw [sum_insert hx, sum_insert hx, hOp.add_right, hOp.smul_right, ih]
theorem coef_comp (hB : StBridge) (hOp : OpFacts) (h1 : O1) (μ ν : Ptn) (r r' : ℤ) (π σ : Ptn) :
    coef π (op (tpow μ) r (op (tpow ν) r' (tpow σ))) = (ClauseBound.Boson.mul2 (lst μ) r (lst ν) r' (toN π) (toN σ) : ℚ) := by
  have hg := h1.maps (tpow ν) r' (wt σ) (tpow σ) (tpow_mem_VE σ)
  rw [eq_sum_ptnsZ hg, op_sum_right hOp, coef_sum]
  unfold ClauseBound.Boson.mul2
  rw [sum_Pz, sum_toN]
  push_cast
  refine sum_congr rfl fun τ _ => ?_
  rw [coef_smul, coef_op_tpow hB hOp, coef_op_tpow hB hOp]
  ring
theorem ok_single {h : ℕ} {μ ν : Ptn} (hμ : wt μ ≤ h) (hν : wt ν = h) : ClauseBound.Boson.FA.Ok [((1 : ℤ), lst μ)] (lst ν).sum := fun c hc => by
  rw [List.mem_singleton.1 hc]
  exact ⟨pos_lst μ, by rw [sum_lst, sum_lst, hν]; exact hμ⟩
theorem coef_Q_mon (hB : StBridge) (hOp : OpFacts) (h1 : O1) {h : ℕ} {μ ν : Ptn} (hμ : wt μ ≤ h) (hν : wt ν = h) (s : ℤ) (π σ : Ptn) :
    coef π (Q h s (tpow μ) (tpow ν) (tpow σ)) = (ClauseBound.Boson.Qk [((1 : ℤ), lst μ)] (lst ν) s (toN π) (toN σ) : ℚ) := by
  unfold Q ClauseBound.Boson.Qk
  rw [coef_sum, sum_lst, hν]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [coef_smul, angle_tpow i hμ, hOp.smul_left, coef_smul, coef_comp hB hOp h1]
  simp [sum_lst]
theorem coef_Q'_mon (hB : StBridge) (hOp : OpFacts) (h1 : O1) {h : ℕ} {μ ν : Ptn} (hμ : wt μ ≤ h) (hν : wt ν = h) (s : ℤ) (π σ : Ptn) :
    coef π (Q' h s (tpow μ) (tpow ν) (tpow σ)) = (ClauseBound.Boson.Qk' [((1 : ℤ), lst μ)] (lst ν) s (toN π) (toN σ) : ℚ) := by
  unfold Q' ClauseBound.Boson.Qk'
  rw [coef_sum, sum_lst, hν]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [coef_smul, angle_tpow i hμ, hOp.smul_left, hOp.smul_right, coef_smul, coef_comp hB hOp h1]
  simp [sum_lst]
theorem pairing_mon (hB : StBridge) (hOp : OpFacts) (h : ℕ) (μ ν : Ptn) :
    pairing h (tpow μ) (tpow ν) = (ClauseBound.Boson.op (lst μ) (-(h : ℤ)) 0 (toN ν) : ℚ) := by
  have e := coef_op_tpow hB hOp μ (-(h : ℤ)) 0 ν
  unfold coef at e
  rw [map_zero] at e
  exact e
end GeneralPieces.LemQ
namespace GeneralPieces
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring GeneralPieces.LemQ
theorem lemmaQ (hB : StBridge) (hOp : OpFacts) (h1 : O1) (hMa : StMatA) (hMb : StMatB) (hMc : StMatC) : LemmaQ where
  a h a b hh hb ha E f hf s := by
    refine sub_eq_zero.1 (((tri_Q hOp h s).sub (tri_Q' hOp h s)).eq_zero (h := h) (E := E) (fun μ ν σ hμ hν _ => ?_) ha hb hf)
    refine ext_coef fun π => ?_
    rw [coef_sub, coef_Q_mon hB hOp h1 hμ hν, coef_Q'_mon hB hOp h1 hμ hν,
      hMa _ _ (ok_single hμ hν) (pos_lst ν) (by rw [sum_lst, hν]; exact hh) s _ _ (zero_notMem_toN π) (zero_notMem_toN σ), sub_self, coef_zero]
  b h a b hh hb ha E f hf s hs := by
    refine (tri_Q hOp h s).eq_zero (h := h) (E := E) (fun μ ν σ hμ hν hσ => ?_) ha hb hf
    refine ext_coef fun π => ?_
    rw [coef_Q_mon hB hOp h1 hμ hν,
      hMb _ _ (ok_single hμ hν) (pos_lst ν) (by rw [sum_lst, hν]; exact hh) s _ _ (zero_notMem_toN π) (zero_notMem_toN σ) (by rw [sum_toN, sum_lst, hσ, hν]; exact hs),
      coef_zero, Int.cast_zero]
  c h a b hh hb ha E f hf := by
    refine sub_eq_zero.1 (((Tri.sum (Icc (-((E : ℤ) + h)) ((E : ℤ) + h)) fun s => tri_Q hOp h s).sub (tri_pairing hOp h)).eq_zero (h := h) (E := E)
      (fun μ ν σ hμ hν hσ => ?_) ha hb hf)
    refine ext_coef fun π => ?_
    have e := hMc _ _ (ok_single hμ hν) (pos_lst ν) (by rw [sum_lst, hν]; exact hh) _ _ (zero_notMem_toN π) (zero_notMem_toN σ)
    rw [sum_toN, sum_lst, hσ, hν, coe_lst] at e
    rw [coef_sub, coef_sum, coef_smul, coef_tpow, pairing_mon hB hOp, coef_zero]
    simp only [coef_Q_mon hB hOp h1 hμ hν]
    rw [← Int.cast_sum, e]
    by_cases hπ : π = σ
    · rw [if_pos hπ, if_pos (by rw [hπ])]
      simp
    · rw [if_neg hπ, if_neg fun h' => hπ (toN_injective h')]
      simp
end GeneralPieces
end
-- GeneralPieces.Main
section
namespace AppHalfPieces
theorem opFacts : OpFacts :=
  GeneralPieces.opFacts
theorem o1 : O1 :=
  GeneralPieces.o1
theorem stExpansion : GeneralPieces.Series.StExpansion :=
  GeneralPieces.GenF.stExpansion
theorem lemmaQ : LemmaQ :=
  GeneralPieces.lemmaQ GeneralPieces.stBridge opFacts o1
    (fun _ _ hA hb _ s _ _ hπ hσ => GeneralPieces.Series.Qk_eq_Qk'_of stExpansion hA hb s hπ hσ)
    (fun _ _ hA hb _ _ _ _ hπ hσ hs => GeneralPieces.Series.Qk_eq_zero_of stExpansion hA hb hπ hσ hs)
    (fun _ _ hA hb _ _ _ hπ hσ => GeneralPieces.Series.sum_Qk_of stExpansion hA hb hπ hσ)
end AppHalfPieces
namespace AppRunningTime
end AppRunningTime
end
end
open AppHalfPieces
open OMA.R_mo_515583_R1_H4_R1
theorem OMA.solution : OMA.R_mo_515583_R1_H4_R1.H1 := by
  intro h a b hh hb p ha n f hf
  have hb' : b ∈ VE h := by simpa [VE] using hb
  have hf' : f ∈ VE n := by simpa [VE] using hf
  exact ⟨lemmaQ.a h a b hh hb' ha n f hf',lemmaQ.b h a b hh hb' ha n f hf',
    lemmaQ.c h a b hh hb' ha n f hf'⟩
