import OMAReductions.R_opg_growth_of_finitely_presented_groups_R2_H2_R1
import Mathlib

-- Credit: @Qwert-ly
/-!
Fourth-power growth and finite-by-nilpotent structure

The chart construction, packing, triangular box and subgroup arguments
below are adapted from Anish Gupta, The quantitative structure of
approximate groups, https://arxiv.org/abs/2612.19666
https://github.com/agupta/effective-approximate-groups/tree/main/lean/EffectiveBGT
Licensed under Apache 2.0, reproduced below.

Changes for this proof include combining the required modules in dependency
order, porting conditional rewrites to Lean 4.33.1, omitting unused results,
and using a qualitative bound from small-ball density in the global argument.
The final reduction uses two applications of the same cube cover.
-/

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ‘License’ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ‘Licensor’ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ‘Legal Entity’ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ‘control’ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ‘You’ (or ‘Your’) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ‘Source’ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ‘Object’ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ‘Work’ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ‘Derivative Works’ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ‘Contribution’ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to the Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ‘submitted’
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purposes of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ‘Not a Contribution.’

      ‘Contributor’ shall mean Licensor and any individual or Legal Entity
      authorized to submit on behalf of the Contributor and whose
      Contribution has been incorporated within the Work.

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
      with the Work to which such Contribution(s) were submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or indirect patent infringement, then any patent licenses
      granted to You under this License under this License for that Work
      shall terminate as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright notices, patent notices,
          and trademarks that are in the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Work; and

      (d) If the Work includes a ‘NOTICE’ text file as part of its
          distribution, You must retain, in any Derivative Works that
          You distribute, a readable copy of the attribution notices
          contained within such NOTICE file, excluding those notices
          that do not pertain to any part of the Work, in at least one
          of the following places: within a NOTICE file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own NOTICE
          notices within Derivative Works, alongside or as a separate
          text file from the Work, provided that such additional
          notices cannot be construed as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, or distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor for inclusion in the Work shall be under the
      terms and conditions of this License, without any additional terms
      or conditions. Notwithstanding the above, nothing herein shall
      supersede or modify the terms of any separate license agreement you
      may have executed with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, or service marks of the Licensor, except as required
      for reasonable and customary use in describing the origin of the Work
      and reproducing the content of the Work.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contribution) on an ‘AS IS’ BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of the Work and carrying out the License.

   8. Limitation of Liability. In no event and under no Legal Entity
      shall any Contributor be liable to You for damages, including any
      direct, indirect, incidental, or consequential damages of any
      character arising as of this License or out of the use or inability
      to use the Work (including but not limited to damages for loss of
      profit, loss of goodwill, loss of data or work stoppage, computer
      failure or malfunction, or any other commercial damages or losses),
      even if such Contributor has been advised of the possibility of
      such damages.

   9. Accepting Warranty or Liability. While redistributing
      the Work or Derivative Works thereof, You may act only on Your own
      basis, and not on behalf of any Contributor. You may accept
      support, warranty, or indemnity obligations for any such
      obligations, and only if You agree to indemnify, defend, and
      hold each Contributor harmless for any liability incurred by, or
      claims asserted against, such Contributor by reason of your accepting
      any such warranty or liability.

   END OF TERMS AND CONDITIONS

   Copyright 2026 Anish Gupta

   Licensed under the Apache License, Version 2.0 (the ‘License’);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ‘AS IS’ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

-- EffectiveBGT/Definitions
section
/-! BGT, The structure of approximate groups (2012).
The topology is discrete. Every subset is open. Products are graphs of
partial functions. No associativity or cancellation outside their domains. -/
namespace BGT

structure Local (G : Type) where
  e : G
  inv : G → G
  mul : G → G → G → Prop
  unique : ∀ {a b x y}, mul a b x → mul a b y → x = y
  assoc : ∀ {a b c ab bc x y}, mul a b ab → mul b c bc →
    mul ab c x → mul a bc y → x = y
  left : ∀ a, mul e a a
  right : ∀ a, mul a e a
  leftInv : ∀ a, mul (inv a) a e
  rightInv : ∀ a, mul a (inv a) e

namespace Local
variable {G : Type} (L : Local G)

/-- B.4. Assign a value to every contiguous subword. Repeated identical
subwords have the same value by uniqueness of binary products. -/
def Product (w : List G) (z : G) : Prop :=
  ∃ v : List G → G, v [] = L.e ∧ (∀ x, v [x] = x) ∧ v w = z ∧
    ∀ a b c d : List G, a ++ b ++ c ++ d = w → L.mul (v b) (v c) (v (b ++ c))

def Words (A : Set G) (n : ℕ) (w : List G) : Prop :=
  w.length = n ∧ ∀ x ∈ w, x ∈ A

def Domain (A : Set G) (n : ℕ) : Prop :=
  ∀ w, Words A n w → ∃ z, L.Product w z

def power (A : Set G) (n : ℕ) : Set G :=
  {z | ∃ w, Words A n w ∧ L.Product w z}

def pair (A B : Set G) : Set G :=
  {z | ∃ a ∈ A, ∃ b ∈ B, L.mul a b z}

def Symmetric (A : Set G) : Prop := L.e ∈ A ∧ ∀ a ∈ A, L.inv a ∈ A

/-- 1.1–1.2. Symmetry makes the domain on A ∪ A⁻¹ the domain on A. -/
def Approximate (K : ℝ) (A : Finset G) : Prop :=
  L.Symmetric A ∧ L.Domain A 200 ∧
  ∃ X : Finset G, L.Symmetric X ∧ (X : Set G) ⊆ L.power A 3 ∧
    (X.card : ℝ) ≤ K ∧ L.pair A A ⊆ L.pair X A

/-- B.7 in the restriction to V. -/
def Cancellative (V : Set G) : Prop :=
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul a b z → L.mul a c z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul b a z → L.mul c a z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ x ∈ V, ∀ y ∈ V, L.mul a b x →
    L.mul (L.inv b) (L.inv a) y → L.inv x = y)

def Subgroup (H : Set G) : Prop :=
  L.Symmetric H ∧ ∀ a ∈ H, ∀ b ∈ H, ∃ z ∈ H, L.mul a b z

/-- 2.9, B.11–12. W is saturated on both sides. The product graph
below specifies exactly when representatives can multiply inside W. -/
structure QuotientData (Q : Type) where
  H : Finset G
  V : Set G
  W : Set G
  groupH : L.Subgroup H
  inW : (H : Set G) ⊆ W
  inV : W ⊆ V
  symV : L.Symmetric V
  symW : L.Symmetric W
  cancel : L.Cancellative V
  normal : ∀ a ∈ V, ∀ h ∈ H, ∀ z ∈ V,
    L.Product [a,h,L.inv a] z → z ∈ H
  six : L.Domain W 6 ∧ L.power W 6 ⊆ V
  saturated : L.pair W H = W ∧ L.pair H W = W
  quotient : Local Q
  qcancel : quotient.Cancellative Set.univ
  π : G → Q
  onto : ∀ q, ∃ x ∈ W, π x = q
  identity : π L.e = quotient.e
  inverse : ∀ x ∈ W, π (L.inv x) = quotient.inv (π x)
  fibers : ∀ x ∈ W, ∀ y ∈ W, π x = π y ↔ ∃ z ∈ H, L.mul x (L.inv y) z
  graph : ∀ a b c, quotient.mul a b c ↔
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, π x = a ∧ π y = b ∧ π z = c ∧ L.mul x y z

abbrev Letter (r : ℕ) := Fin r × Bool
abbrev Word (r : ℕ) := List (Letter r)
variable {r : ℕ}

def readLetter (u : Fin r → G) (a : Letter r) : G :=
  if a.2 then u a.1 else L.inv (u a.1)

/-- 2.3 counts occurrences of both signs together, by formal index. -/
def Fits (N : Fin r → ℝ) (w : Word r) : Prop :=
  ∀ i, ((w.filter (fun a => a.1 == i)).length : ℝ) ≤ N i

def Box (u : Fin r → G) (N : Fin r → ℝ) (P : Set G) : Prop :=
  (∀ w, Fits N w → ∃ z, L.Product (w.map (L.readLetter u)) z) ∧
  ∀ z, z ∈ P ↔ ∃ w, Fits N w ∧ L.Product (w.map (L.readLetter u)) z

def reverseSigns (w : Word r) : Word r := w.reverse.map fun a => (a.1,!a.2)
def bracket (v w : Word r) : Word r := reverseSigns v ++ reverseSigns w ++ v ++ w

inductive Tree : ℕ → Word r → Prop
  | leaf (a : Letter r) : Tree 1 [a]
  | node {i j v w} : Tree i v → Tree j w → Tree (i+j) (bracket v w)

def ordered (n : Fin r → ℤ) : Word r :=
  (List.finRange r).flatMap fun i => List.replicate (n i).natAbs (i,decide (0 ≤ n i))

noncomputable def volume (N : Fin r → ℝ) : ℕ :=
  ((List.finRange r).map fun i => 2 * ⌊N i⌋₊ + 1).prod

/-- Outside the tail the admissible count is zero. Inside it the
auxiliary box uses precisely C Nₖ / (Nᵢ Nⱼ), including fractions. -/
def Triangular (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ i j : Fin r, i < j → ∀ a b : Bool,
    ∃ T : Set G, L.Box u (fun k => if j < k then C * N k / (N i * N j) else 0) T ∧
      ∃ z ∈ T, L.Product ((bracket [(i,a)] [(j,b)]).map (L.readLetter u)) z

def Proper (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ n : Fin r → ℤ, (∀ i, |(n i : ℝ)| ≤ N i / C) →
    ∃ z, L.Product ((ordered n).map (L.readLetter u)) z ∧
      ∀ m : Fin r → ℤ, (∀ i, |(m i : ℝ)| ≤ N i / C) →
        L.Product ((ordered m).map (L.readLetter u)) z → m = n

/-- Definitions 2.5 and 2.6 in the quotient, including volume there. -/
def Normal (P : Finset G) (r s : ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∃ (u : Fin r → G) (N : Fin r → ℝ), (∀ i, 0 < N i) ∧
    L.Box u N P ∧
    (∀ w, Tree (s+1) w → L.Product (w.map (L.readLetter u)) L.e) ∧
    L.Triangular u N C ∧ L.Proper u N C ∧
    (volume N : ℝ) ≤ C * P.card ∧ (P.card : ℝ) ≤ C * volume N
end Local
end BGT
end

-- EffectiveBGT/Subgroup
section
namespace BGT.Local
variable {G : Type} (L : Local G) {H : Set G}

theorem Product.cut {w : List G} {z} (h : L.Product w z) (l r : List G)
    (hw : w = l ++ r) : ∃ a b, L.Product l a ∧ L.Product r b ∧ L.mul a b z := by
  obtain ⟨v,e,s,rfl,m⟩ := h
  subst w
  refine ⟨v l, v r, ⟨v,e,s,rfl,?_⟩, ⟨v,e,s,rfl,?_⟩, m [] l r [] (by simp)⟩
  · intro a b c d h
    exact m a b c (d ++ r) (by rw [← List.append_assoc, h])
  · intro a b c d h
    exact m (l ++ a) b c d (by simp only [List.append_assoc] at h ⊢; rw [h])

theorem Product.nil {x} (h : L.Product [] x) : x = L.e := by
  obtain ⟨_,e,_,rfl,_⟩ := h
  exact e

theorem Product.single {x y} (h : L.Product [x] y) : y = x := by
  obtain ⟨_,_,s,rfl,_⟩ := h
  exact s x

theorem Product.unique {w : List G} {x y} (h : L.Product w x) (k : L.Product w y) :
    x = y := by
  induction w generalizing x y with
  | nil => exact (h.nil L).trans (k.nil L).symm
  | cons a w ih =>
    obtain ⟨b,c,hb,hc,hm⟩ := h.cut L [a] w rfl
    obtain ⟨d,e,kd,ke,km⟩ := k.cut L [a] w rfl
    rw [hb.single L, ih hc ke] at hm
    rw [kd.single L] at km
    exact L.unique hm km

/-- The two parameters separate the size of the square from subsequent
growth. The ordinary cover gives the diagonal choice. -/
structure Budget where
  base : ℝ
  rate : ℕ

noncomputable instance : Coe ℝ Budget := ⟨fun x => ⟨x,max 2 ⌈x⌉₊⟩⟩
noncomputable def param (K : Budget) : ℕ := max 2 ⌈K.base⌉₊
noncomputable def branch (K : Budget) : ℕ := max 1 (min K.rate (param K))

theorem param_two (K : Budget) : 2 ≤ param K := le_max_left _ _
theorem param_pos (K : Budget) : 0 < param K := (by decide : 0 < 2).trans_le (param_two K)
theorem param_big (K : Budget) : 2 ≤ (param K : ℝ) := by exact_mod_cast param_two K
theorem branch_pos (K : Budget) : 0 < branch K := le_max_left 1 _
theorem branch_le (K : Budget) : branch K ≤ param K :=
  max_le (param_pos K) (min_le_right _ _)
theorem branch_real (x : ℝ) : branch x = param x := by
  change max 1 (min (param x) (param x)) = _
  rw [min_self,max_eq_right (param_pos x)]

/-- Only powers up to 58 have quantitative uses. -/
def multiplier (k b i : ℕ) :=
  if i = 0 then 1 else if i = 1 then k else if i ≤ 6 then k^3*b^3
  else if i ≤ 23 then k^5*b^18 else if i ≤ 57 then k^6*b^(i-6) else k^i

def Profile (K : Budget) (A : Finset G) : Prop :=
  ∀ i : ℕ, i + 3 ≤ 200 → ∃ B : Finset G, L.power A (i+1) ⊆ (B : Set G) ∧
    (B.card : ℝ) ≤ (multiplier (param K) (branch K) i : ℝ) * A.card

def Covered (K : Budget) (A : Finset G) : Prop :=
  L.Symmetric A ∧ L.Domain A 200 ∧
    ((branch K = param K ∧ ∃ X : Finset G, (X : Set G) ⊆ L.power A 3 ∧
      (X.card : ℝ) ≤ K.base ∧ L.pair A A ⊆ L.pair X A) ∨ L.Profile K A)

theorem Approximate.covered {L : Local G} {K : ℝ} {A : Finset G}
    (h : L.Approximate K A) : L.Covered K A := by
  obtain ⟨s,d,X,_,sub,c,b⟩ := h
  exact ⟨s,d,.inl ⟨branch_real K,X,sub,c,b⟩⟩

/-- Every shorter product exists by padding the 200-letter word. -/
theorem shorter {A : Finset G} {K : Budget} (h : L.Covered K A)
    (w : List G) (len : w.length ≤ 200) (mem : ∀ x ∈ w, x ∈ A) :
    ∃ z, L.Product w z := by
  let r := List.replicate (200 - w.length) L.e
  obtain ⟨z,hz⟩ := h.2.1 (w ++ r) (by
    constructor
    · simp only [r,List.length_append,List.length_replicate]; omega
    · intro x hx
      rcases List.mem_append.mp hx with a | b
      · exact mem x a
      · rw [(List.mem_replicate.mp b).2]; exact h.1.1)
  obtain ⟨x,_,p,_,_⟩ := hz.cut L w r rfl
  exact ⟨x,p⟩

noncomputable def total (x y : G) : G := by
  classical
  exact if h : ∃ z, L.mul x y z then h.choose else L.e

theorem total_eq {x y z : G} (h : L.mul x y z) : L.total x y = z := by
  unfold total
  rw [dif_pos (show ∃ z, L.mul x y z from ⟨z,h⟩)]
  exact L.unique (Exists.choose_spec _) h

noncomputable def val (w : List G) := w.foldr L.total L.e

theorem val_mem (h : L.Subgroup H) (w : List G) (hw : ∀ x ∈ w, x ∈ H) :
    L.val w ∈ H := by
  induction w with
  | nil => exact h.1.1
  | cons a w ih =>
    obtain ⟨z,hz,m⟩ := h.2 a (hw a (by simp)) _ (ih fun x hx => hw x (by simp [hx]))
    change L.total a (L.val w) ∈ H
    rwa [L.total_eq m]

theorem val_split (h : L.Subgroup H) (a b : List G)
    (ha : ∀ x ∈ a, x ∈ H) (hb : ∀ x ∈ b, x ∈ H) :
    L.mul (L.val a) (L.val b) (L.val (a ++ b)) := by
  have binary : ∀ x ∈ H, ∀ y ∈ H, L.mul x y (L.total x y) := by
    intro x hx y hy
    obtain ⟨z,_,m⟩ := h.2 x hx y hy
    rwa [L.total_eq m]
  induction a with
  | nil => exact L.left _
  | cons x a ih =>
    have hx := ha x (by simp)
    have ht := fun y (hy : y ∈ a) => ha y (by simp [hy])
    have m := binary x hx _ (L.val_mem h a ht)
    have n := binary _ (L.val_mem h (x::a) ha) _ (L.val_mem h b hb)
    have p := binary x hx _ (L.val_mem h (a ++ b) (by
      intro y hy; exact (List.mem_append.mp hy).elim (ht y) (hb y)))
    have eq := L.assoc m (ih ht) n p
    rw [eq] at n
    exact n

theorem subgroup_product (h : L.Subgroup H) (w : List G) (hw : ∀ x ∈ w, x ∈ H) :
    L.Product w (L.val w) := by
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right x),rfl,?_⟩
  intro a b c d eq
  subst w
  exact L.val_split h b c (fun x hx => hw x (by simp [hx])) (fun x hx => hw x (by simp [hx]))
end BGT.Local
end

-- EffectiveBGT/Chart
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

def weightSum (d : G → ℝ) (w : List G) := (w.map d).sum

@[simp] theorem weightSum_nil (d : G → ℝ) : weightSum d [] = 0 := rfl
@[simp] theorem weightSum_cons (d : G → ℝ) (x : G) (w : List G) :
    weightSum d (x::w) = d x + weightSum d w := by simp [weightSum]
@[simp] theorem weightSum_append (d : G → ℝ) (u w : List G) :
    weightSum d (u++w) = weightSum d u + weightSum d w := by simp [weightSum]
@[simp] theorem weightSum_replicate (d : G → ℝ) (x : G) (n : ℕ) :
    weightSum d (List.replicate n x) = n*d x := by simp [weightSum,nsmul_eq_mul]

theorem weightSum_nn {d : G → ℝ} (pos : ∀ x, 0 ≤ d x) (w : List G) :
    0 ≤ weightSum d w := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact pos y

theorem weightSum_mem {d : G → ℝ} (pos : ∀ x, 0 ≤ d x) {w : List G} {x : G}
    (hx : x ∈ w) : d x ≤ weightSum d w := by
  apply List.single_le_sum _ _ (List.mem_map_of_mem hx)
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact pos y

theorem weightSum_abs {v d : G → ℝ} (bd : ∀ x, |v x| ≤ d x) (w : List G) :
    |weightSum v w| ≤ weightSum d w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [weightSum_cons,weightSum_cons]
    exact (abs_add_le _ _).trans (add_le_add (bd _) ih)

theorem weightSum_map_le {H : Type} {d : G → ℝ} {e : H → ℝ} {f : G → H} {c : ℝ}
    {w : List G} (b : ∀ x ∈ w, e (f x) ≤ c*d x) :
    weightSum e (w.map f) ≤ c * weightSum d w := by
  rw [weightSum,List.map_map,weightSum,← List.sum_map_mul_left]
  exact List.sum_le_sum b

/-- A finite vector chart. Values of length above one are allowed to
give room for binary products. All word bounds use the total cost. -/
structure Chart (L : Local G) where
  finite : Finite G
  cancel : L.Cancellative Set.univ
  I : Type
  v : G → I → ℝ
  d : G → ℝ
  nn : ∀ x, 0 ≤ d x
  zero : ∀ x, d x = 0 ↔ x = L.e
  inv : ∀ x, d (L.inv x) = d x
  coord : ∀ x i, |v x i| ≤ d x
  sup : ∀ x c, 0 ≤ c → (∀ i, |v x i| ≤ c) → d x ≤ c
  binary : ∀ {x y}, d x + d y ≤ 5 → L.mul x y (L.total x y)
  estimate : ∀ w : List G, weightSum d w ≤ 1 → ∀ i,
    |v (L.val w) i - weightSum (fun x => v x i) w| ≤ (weightSum d w)^2 / 1000
  bracket : ∀ x y, d x + d y ≤ 1/10 →
    ∃ z, L.mul (L.total y x) z (L.total x y) ∧ d z ≤ d x * d y

namespace Chart
variable (C : Chart L)

theorem unit : C.d L.e = 0 := (C.zero _).mpr rfl

theorem zero_v (i : C.I) : C.v L.e i = 0 :=
  abs_nonpos_iff.mp ((C.coord _ _).trans_eq C.unit)

theorem cost_bound (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ weightSum C.d w + (weightSum C.d w)^2/1000 := by
  have p := weightSum_nn C.nn w
  apply C.sup _ _ (by positivity)
  intro i
  have a := C.estimate w le i
  have b := weightSum_abs (fun x => C.coord x i) w
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).1],
    by linarith [(abs_le.mp a).2,(abs_le.mp b).2]⟩)

theorem short (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ 2 * weightSum C.d w :=
  (C.cost_bound w le).trans (by nlinarith [weightSum_nn C.nn w])

theorem split (x y : List G) (le : weightSum C.d x + weightSum C.d y ≤ 1) :
    L.mul (L.val x) (L.val y) (L.val (x++y)) := by
  induction x with
  | nil => exact L.left _
  | cons a x ih =>
    rw [weightSum_cons] at le
    have ax := weightSum_nn C.nn x
    have ay := weightSum_nn C.nn y
    have na := C.nn a
    have b := C.short x (by linarith)
    have c := C.short y (by linarith)
    have f := C.short (a::x) (by rw [weightSum_cons]; linarith)
    have g := C.short (x++y) (by rw [weightSum_append]; linarith)
    rw [weightSum_cons] at f
    rw [weightSum_append] at g
    have m := C.binary (x := a) (y := L.val x) (by linarith)
    have n := C.binary (x := L.val (a::x)) (y := L.val y) (by linarith)
    have p := C.binary (x := a) (y := L.val (x++y)) (by linarith)
    rw [L.assoc m (ih (by linarith)) n p] at n
    exact n

theorem product (w : List G) (le : weightSum C.d w ≤ 1) : L.Product w (L.val w) := by
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right _),rfl,?_⟩
  intro a b c d eq
  subst w
  simp only [weightSum_append] at le
  exact C.split b c (by linarith [weightSum_nn C.nn a,weightSum_nn C.nn d])

theorem total_le {x y : G} (le : C.d x + C.d y ≤ 1) :
    C.d (L.total x y) ≤ 2*(C.d x + C.d y) := by
  simpa [val,L.total_eq (L.right y)] using C.short [x,y] (by simpa)

theorem assoc {x y z : G} (le : C.d x + C.d y + C.d z ≤ 1) :
    L.total (L.total x y) z = L.total x (L.total y z) := by
  have p := C.nn x
  have q := C.nn y
  have r := C.nn z
  exact L.assoc (C.binary (by linarith)) (C.binary (by linarith))
    (C.binary (by linarith [C.total_le (x := x) (y := y) (by linarith)]))
    (C.binary (by linarith [C.total_le (x := y) (y := z) (by linarith)]))

theorem power_lower (x : G) (n : ℕ) (le : (n:ℝ)*C.d x ≤ 1) :
    (99:ℝ)/100*n*C.d x ≤ C.d (L.val (List.replicate n x)) := by
  let z := L.val (List.replicate n x)
  have nx := C.nn x
  have nz := C.nn z
  by_cases hn : n = 0
  · subst n; simpa [z] using nz
  have p : 0 < (n:ℝ) := by positivity
  have b : C.d x ≤ (C.d z + (n*C.d x)^2/1000)/n := by
    apply C.sup _ _ (by positivity)
    intro i
    have a := C.estimate (List.replicate n x) (by rwa [weightSum_replicate]) i
    rw [weightSum_replicate,weightSum_replicate] at a
    have c := C.coord z i
    rw [le_div_iff₀ p,mul_comm,← abs_of_pos p,← abs_mul,abs_of_pos p,abs_le]
    change |C.v z i - _| ≤ _ at a
    constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp c).1,(abs_le.mp c).2]
  rw [le_div_iff₀ p] at b
  change _ ≤ C.d z
  nlinarith [mul_nonneg p.le nx]

end Chart
end BGT.Local
end

-- EffectiveBGT/Translation
section
namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)

theorem letter {x : G} (hx : x ∈ A) (h : L.Covered K A) :
    x ∈ L.power A 1 := by
  obtain ⟨z,p⟩ := L.shorter h [x] (by simp) (by simp [hx])
  exact ⟨[x],⟨rfl,by simp [hx]⟩,p.single L ▸ p⟩

include h

theorem join {m n : ℕ} {x y : G}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (len : m+n ≤ 200) :
    ∃ z ∈ L.power A (m+n), L.mul x y z := by
  obtain ⟨a,⟨ha,ma⟩,pa⟩ := hx
  obtain ⟨b,⟨hb,mb⟩,pb⟩ := hy
  have mem : ∀ t ∈ a ++ b, t ∈ A := by
    intro t ht
    exact (List.mem_append.mp ht).elim (ma t) (mb t)
  have l : (a ++ b).length = m+n := by rw [List.length_append,ha,hb]
  obtain ⟨z,p⟩ := L.shorter h _ (l ▸ len : (a ++ b).length ≤ 200) mem
  obtain ⟨u,v,pu,pv,t⟩ := p.cut L a b rfl
  rw [pu.unique L pa,pv.unique L pb] at t
  exact ⟨z,⟨a ++ b,⟨l,mem⟩,p⟩,t⟩

theorem joined {m n : ℕ} {x y z : G}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (len : m+n ≤ 200)
    (p : L.mul x y z) : z ∈ L.power A (m+n) := by
  obtain ⟨u,hu,t⟩ := join h hx hy len
  rwa [L.unique p t]

theorem shift_undo {n : ℕ} {s x y : G} (hs : s ∈ A)
    (hx : x ∈ L.power A n) (len : 1+(1+n) ≤ 200)
    (p : L.mul (L.inv s) x y) : L.mul s y x := by
  have hy := joined h (letter (h.1.2 s hs) h) hx (by omega) p
  obtain ⟨z,_,q⟩ := join h (letter hs h) hy len
  rwa [L.assoc (L.rightInv s) p (L.left x) q]

theorem shift_cancel {n : ℕ} {s x y : G} (hs : s ∈ A)
    (hx : x ∈ L.power A n) (len : 1+(1+n) ≤ 200)
    (p : L.mul s x y) : L.mul (L.inv s) y x := by
  have hy := joined h (letter hs h) hx (by omega) p
  obtain ⟨z,_,q⟩ := join h (letter (h.1.2 s hs) h) hy len
  rwa [L.assoc (L.leftInv s) p (L.left x) q]

/-- Nonzero entries of the untruncated right-step kernel J. -/
def Edge (M : Local G) (B : Finset G) (x y : G) : Prop :=
  ∃ b ∈ B, M.mul x b y

/-- Entrywise R J L_s = (L_{s⁻¹})* J R*. No translation on the
outer boundary of the 60-fold domain is used. -/
theorem restricted_shift {s x y sx sy : G} (hs : s ∈ A)
    (hx : x ∈ L.power A 54) (hy : y ∈ L.power A 54)
    (px : L.mul (L.inv s) x sx) (py : L.mul s y sy) :
    L.Edge A x sy ↔ L.Edge A sx y := by
  have hsi := letter (h.1.2 s hs) h
  have hsx := joined h hsi hx (by decide) px
  constructor
  · rintro ⟨b,hb,t⟩
    obtain ⟨z,_,p⟩ := join h hsx (letter hb h) (by decide)
    have eq := L.assoc px t p (shift_cancel h hs hy (by decide) py)
    exact ⟨b,hb,eq ▸ p⟩
  · rintro ⟨b,hb,t⟩
    obtain ⟨z,_,p⟩ := join h hx (letter hb h) (by decide)
    have eq := L.assoc (shift_undo h hs hx (by decide) px) t p py
    exact ⟨b,hb,eq ▸ p⟩

end BGT.Local

namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

theorem inverse_of_left {x y : G} (m : L.mul y x L.e) : L.inv x = y :=
  L.assoc m (L.rightInv x) (L.left _) (L.right _)

variable (h : L.Covered K A)
include h

theorem inverse_power {n : ℕ} {x : G} (hx : x ∈ L.power A n) (l : n ≤ 100) :
    L.inv x ∈ L.power A n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w,⟨len,_⟩,p⟩ := hx
    have e := List.eq_nil_of_length_eq_zero len
    subst w
    rw [p.nil L, inverse_of_left (L.left L.e)]
    exact ⟨[],⟨rfl,by simp⟩,p.nil L ▸ p⟩
  | succ n ih =>
    obtain ⟨w,⟨len,mem⟩,p⟩ := hx
    cases w with
    | nil => simp at len
    | cons a w =>
      have ha := mem a (by simp)
      obtain ⟨b,y,pb,py,m⟩ := p.cut L [a] w rfl
      rw [pb.single L] at m
      have hy : y ∈ L.power A n :=
        ⟨w,⟨by simpa using len,fun u hu => mem u (by simp [hu])⟩,py⟩
      have hi := ih hy (by omega)
      obtain ⟨z,hz,q⟩ := join h hi (letter (h.1.2 a ha) h) (by omega)
      obtain ⟨u,_,t⟩ := join h hz (letter ha h) (by omega)
      have e := L.assoc q (L.leftInv a) t (L.right _)
      subst u
      have xx := joined h (letter ha h) hy (by omega) m
      obtain ⟨v,_,r⟩ := join h hz xx (by omega)
      have f := L.assoc t m (L.leftInv y) r
      subst v
      rwa [inverse_of_left r]

theorem edge_formula {x y : G} {m n : ℕ}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (l : m ≤ 99) (k : n ≤ 100) :
    L.Edge A x y ↔ ∃ b ∈ A, L.mul (L.inv x) y b := by
  constructor
  · rintro ⟨b,hb,p⟩
    obtain ⟨z,_,q⟩ := join h (inverse_power h hx (by omega)) hy (by omega)
    exact ⟨b,hb,(L.assoc (L.leftInv x) p (L.left b) q).symm ▸ q⟩
  · rintro ⟨b,hb,p⟩
    obtain ⟨z,_,q⟩ := join h hx (letter hb h) (by omega)
    exact ⟨b,hb,(L.assoc (L.rightInv x) p (L.left y) q).symm ▸ q⟩

theorem kernel_identity {s x y sx sy : G} (hs : s ∈ A)
    (hx : x ∈ L.power A 54) (hy : y ∈ L.power A 54)
    (px : L.mul (L.inv s) x sx) (py : L.mul s y sy) :
    (∃ b ∈ A, L.mul (L.inv x) sy b) ↔ (∃ b ∈ A, L.mul (L.inv sx) y b) := by
  have hsx := joined h (letter (h.1.2 s hs) h) hx (by decide) px
  have hsy := joined h (letter hs h) hy (by decide) py
  rw [← edge_formula h hx hsy (by decide) (by decide),
      ← edge_formula h hsx hy (by decide) (by decide)]
  exact restricted_shift h hs hx hy px py

end BGT.Local
end

-- EffectiveBGT/Action
section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
abbrev Window (L : Local G) (A : Finset G) := {x // x ∈ L.power A 72}

def Extends (g : G) (σ : Equiv.Perm (Window L A)) : Prop :=
  ∀ x : Window L A, x.val ∈ L.power A 60 → L.mul g x.val (σ x).val

variable (h : L.Covered K A)
include h

theorem pad {m n : ℕ} {x : G} (hx : x ∈ L.power A m) (le : m ≤ n) (hn : n ≤ 200) :
    x ∈ L.power A n := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using hx
  | succ n ih =>
    by_cases eq : m = n+1
    · rwa [← eq]
    exact joined h (ih (by omega) (by omega)) (letter h.1.1 h) hn (L.right _)

theorem cancel_shift {g x y : G} (hg : g ∈ L.power A 12)
    (hy : y ∈ L.power A 72) (p : L.mul g x y) : L.mul (L.inv g) y x := by
  obtain ⟨z,_,q⟩ := join h (inverse_power h hg (by decide)) hy (by decide)
  rwa [L.assoc (L.leftInv g) p (L.left _) q]

theorem extend_shift [Fintype (Window L A)] {g : G} (hg : g ∈ L.power A 12) :
    ∃ σ : Equiv.Perm (Window L A), Extends g σ := by
  let p : Window L A → Prop := fun x => x.val ∈ L.power A 60
  have ex : ∀ x : Subtype p, ∃ y : Window L A, L.mul g x.val.val y.val := by
    intro x
    obtain ⟨z,hz,m⟩ := join h hg x.property (by decide)
    exact ⟨⟨z,pad h hz (by decide) (by decide)⟩,m⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y e
    have a := cancel_shift h hg (f x).property (hf x)
    rw [e] at a
    exact Subtype.ext (Subtype.ext (L.unique a (cancel_shift h hg (f y).property (hf y))))
  let e := Equiv.ofInjective f inj
  refine ⟨e.extendSubtype,?_⟩
  intro x hx
  rw [e.extendSubtype_apply_of_mem x hx]
  exact hf ⟨x,hx⟩

theorem back_active {g : G} {σ : Equiv.Perm (Window L A)}
    (hg : g ∈ L.power A 12) (ext : Extends g σ)
    {x : Window L A} (hx : (σ x).val ∈ L.power A 36) : x.val ∈ L.power A 60 := by
  obtain ⟨z,hz,q⟩ := join h (inverse_power h hg (by decide)) hx (by decide)
  let y : Window L A := ⟨z,pad h hz (by decide) (by decide)⟩
  have m := ext y (pad h hz (by decide) (by decide))
  have e : σ x = σ y := Subtype.ext (L.assoc (L.rightInv g) q (L.left _) m)
  rw [σ.injective e]
  exact pad h hz (by decide) (by decide)

theorem edge_shift {g : G} {σ : Equiv.Perm (Window L A)}
    (hg : g ∈ L.power A 12) (ext : Extends g σ) (x y : Window L A)
    (hx : (σ x).val ∈ L.power A 36) (hy : y.val ∈ L.power A 36) :
    L.Edge A x y ↔ L.Edge A (σ x) (σ y) := by
  have px := ext x (back_active h hg ext hx)
  have py := ext y (pad h hy (by decide) (by decide))
  constructor
  · rintro ⟨b,hb,m⟩
    obtain ⟨z,_,q⟩ := join h (σ x).property (letter hb h) (by decide)
    exact ⟨b,hb,L.assoc px m q py ▸ q⟩
  · rintro ⟨b,hb,m⟩
    obtain ⟨z,_,q⟩ := join h x.property (letter hb h) (by decide)
    have a := cancel_shift h hg (σ x).property px
    have c := cancel_shift h hg (σ y).property py
    exact ⟨b,hb,L.assoc a m q c ▸ q⟩
end BGT.Local
end

-- EffectiveBGT/Path
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- Left paths in A²⁴. A common denominator clears finite-cap prices. -/
inductive Walk (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ)
    (start : G) : G → ℕ → Prop
  | nil (hs : start ∈ L.power A 24) : Walk L A V w start start 0
  | step {x y v n} : Walk L A V w start x n → v ∈ V →
      L.mul v x y → y ∈ L.power A 24 → Walk L A V w start y (n + w v)

namespace Paths
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

def Exit (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (n : ℕ) :=
  ∃ x, L.Walk A V w L.e x n ∧ x ∉ L.power A 4

def least (cap : ℕ) (P : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ n, n = cap ∨ P n from ⟨cap,Or.inl rfl⟩)

theorem least_spec (cap : ℕ) (P : ℕ → Prop) :
    least cap P = cap ∨ P (least cap P) := Nat.find_spec (show ∃ n, n = cap ∨ P n from ⟨cap,Or.inl rfl⟩)

theorem least_le {P : ℕ → Prop} {n : ℕ} (h : n = cap ∨ P n) :
    least cap P ≤ n := Nat.find_min' _ h

abbrev radius (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) :=
  least cap (Exit L A V w)

abbrev dist (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) (x : G) :=
  least cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)

theorem safe {x : G} {n : ℕ} (p : L.Walk A V w L.e x n)
    (l : n < radius L A V w cap) : x ∈ L.power A 4 := by
  by_contra bad
  exact Nat.not_le_of_lt l (least_le (.inr ⟨x,p,bad⟩))

variable (h : L.Covered K A)
include h

theorem identity_mem (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 200) : L.e ∈ L.power A n :=
  pad h (letter h.1.1 h) lo hi

theorem radius_pos (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) :
    0 < radius L A V w cap := by
  by_contra! hz
  have z : radius L A V w cap = 0 := by omega
  have sp := least_spec cap (Exit L A V w)
  change radius L A V w cap = cap ∨ Exit L A V w (radius L A V w cap) at sp
  rw [z] at sp
  rcases sp with e|⟨x,p,bad⟩
  · omega
  · generalize eq : 0 = n at p
    cases p with
    | nil => exact bad (identity_mem h 4 (by decide) (by decide))
    | @step x y v k _ hv _ _ =>
      have := hw v hv
      omega

/-- A cheap path from a ∈ A³ lifts one edge at a time. No product
with a number of letters proportional to the path length is formed. -/
theorem copy {a x : G} {n : ℕ} (small : V ⊆ L.power A 4)
    (ha : a ∈ L.power A 3) (p : L.Walk A V w a x n)
    (l : n < radius L A V w cap) :
    ∃ z ∈ L.power A 4, L.Walk A V w L.e z n ∧ L.mul z a x := by
  induction p with
  | nil =>
    exact ⟨_,identity_mem h 4 (by decide) (by decide),
      .nil (identity_mem h 24 (by decide) (by decide)), L.left a⟩
  | @step x y v n _ hv m _ ih =>
    obtain ⟨z,hz,pz,q⟩ := ih (by omega)
    obtain ⟨t,ht,u⟩ := join h (small hv) hz (by decide)
    have pt := Walk.step pz hv u (pad h ht (by decide) (by decide))
    obtain ⟨b,_,r⟩ := join h ht ha (by decide)
    exact ⟨t,safe pt l,pt,L.assoc u q r m ▸ r⟩

theorem support {x : G} (small : V ⊆ L.power A 4)
    (l : dist L A V w cap x < radius L A V w cap) : x ∈ L.power A 7 := by
  have rc : radius L A V w cap ≤ cap := least_le (.inl rfl)
  have p := least_spec cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)
  rcases p with e|⟨a,ha,path⟩
  · exact False.elim ((Nat.ne_of_lt (lt_of_lt_of_le l rc)) e)
  obtain ⟨z,hz,_,q⟩ := copy h small ha path l
  exact joined h hz ha (by decide) q

omit h in
def weight (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) (x : G) : ℝ :=
  max 0 (1 - (dist L A V w cap x : ℝ) / radius L A V w cap)

theorem weight_mem (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) (x : G) :
    weight L A V w cap x ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := radius_pos h pos hw
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem weight_one {x : G} (hx : x ∈ L.power A 3) : weight L A V w cap x = 1 := by
  have z : dist L A V w cap x ≤ 0 :=
    least_le (.inr ⟨x,hx,.nil (pad h hx (by decide) (by decide))⟩)
  simp [weight,Nat.eq_zero_of_le_zero z]

theorem weight_support (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v)
    (small : V ⊆ L.power A 4) (x : G) (nonzero : weight L A V w cap x ≠ 0) :
    x ∈ L.power A 7 := by
  have hr : 0 < (radius L A V w cap : ℝ) := Nat.cast_pos.mpr (radius_pos h pos hw)
  apply support h small (cap := cap) (w := w)
  by_contra! le
  have b : (1:ℝ) ≤ (dist L A V w cap x : ℝ) / radius L A V w cap :=
    (one_le_div hr).mpr (Nat.cast_le.mpr le)
  exact nonzero (max_eq_left (sub_nonpos.mpr b))

end Paths
end BGT.Local

namespace BGT.Local.Paths
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

theorem edge_cost {x y v : G} (hv : v ∈ V) (m : L.mul v x y)
    (hy : y ∈ L.power A 24) :
    dist L A V w cap y ≤ dist L A V w cap x + w v := by
  have hd := least_spec cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)
  rcases hd with hc | ⟨a,ha,p⟩
  · unfold dist
    rw [hc]
    exact Nat.le_trans (least_le (.inl rfl)) (Nat.le_add_right _ _)
  · exact least_le (.inr ⟨a,ha,p.step hv m hy⟩)

theorem weight_edge (h : L.Covered K A) (pos : 0 < cap)
    (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4)
    {x y v : G} (hv : v ∈ V) (m : L.mul v x y) :
    weight L A V w cap x - weight L A V w cap y ≤
      (w v : ℝ) / radius L A V w cap := by
  have hr : 0 < (radius L A V w cap : ℝ) := Nat.cast_pos.mpr (radius_pos h pos hw)
  by_cases z : weight L A V w cap x = 0
  · rw [z]
    exact (sub_nonpos.mpr (weight_mem h pos hw y).1).trans (by positivity)
  have hy := joined h (small hv) (weight_support h pos hw small x z) (by decide) m
  have d := edge_cost (w := w) (cap := cap) hv m (pad h hy (by decide) (by decide))
  have e : (dist L A V w cap y : ℝ) ≤ (dist L A V w cap x : ℝ) + w v := by
    exact_mod_cast d
  have q := div_le_div_of_nonneg_right e hr.le
  rw [add_div] at q
  apply sub_le_iff_le_add.mpr
  have y0 := (weight_mem h pos hw y).1
  unfold weight at *
  apply max_le
  · exact add_nonneg (by positivity) y0
  · linarith [le_max_right (0:ℝ) (1 - (dist L A V w cap y : ℝ) / radius L A V w cap)]

theorem radius_dichotomy :
    radius L A V w cap = cap ∨
    ∃ x, L.Walk A V w L.e x (radius L A V w cap) ∧ x ∉ L.power A 4 :=
  least_spec cap (Exit L A V w)
end BGT.Local.Paths
end

-- EffectiveBGT/Growth
section
namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)
include h

/-- Replace the first two letters using A² ⊆ XA. The reassociation
needs only 3 + (1 + n) letters in the original local domain. -/
theorem cover_step {X : Finset G} (cube : (X : Set G) ⊆ L.power A 3)
    (cover : L.pair A A ⊆ L.pair X A) {n : ℕ} (len : n + 4 ≤ 200) :
    L.power A (n+2) ⊆ L.pair X (L.power A (n+1)) := by
  rintro z ⟨w,⟨l,mem⟩,p⟩
  match w with
  | [] => simp at l
  | [_] => simp at l
  | a::b::w =>
    have ha := mem a (by simp)
    have hb := mem b (by simp)
    obtain ⟨t,v,pt,pv,m⟩ := p.cut L [a,b] w rfl
    obtain ⟨u,r,pu,pr,d⟩ := pt.cut L [a] [b] rfl
    rw [pu.single L,pr.single L] at d
    obtain ⟨x,hx,c,hc,f⟩ := cover (show t ∈ L.pair A A from ⟨a,ha,b,hb,d⟩)
    have hv : v ∈ L.power A n := by
      refine ⟨w,⟨?_,fun i hi => mem i (by simp [hi])⟩,pv⟩
      simp only [List.length_cons] at l
      omega
    obtain ⟨y,hy,g⟩ := join h (letter hc h) hv (by omega)
    obtain ⟨k,_,q⟩ := join h (cube hx) hy (by omega)
    rw [Nat.add_comm] at hy
    exact ⟨x,hx,y,hy,(L.assoc f g m q).symm ▸ q⟩

theorem cover_growth {X : Finset G} (cube : (X : Set G) ⊆ L.power A 3)
    (cover : L.pair A A ⊆ L.pair X A) (n : ℕ) (len : n+3 ≤ 200) :
    ∃ B : Finset G, L.power A (n+1) ⊆ (B : Set G) ∧
      (B.card : ℝ) ≤ (X.card:ℝ)^n * A.card := by
  classical
  induction n with
  | zero =>
    refine ⟨A,?_,by simp⟩
    rintro x ⟨w,⟨l,mem⟩,p⟩
    match w with
    | [] => simp at l
    | [a] => rw [p.single L]; exact mem a (by simp)
    | _::_::_ => simp at l
  | succ n ih =>
    obtain ⟨B,sub,bound⟩ := ih (by omega)
    let f : G × G → G := fun q => L.total q.1 q.2
    refine ⟨(X ×ˢ B).image f,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,y,hy,m⟩ := cover_step h cube cover (n := n) (by omega) hz
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,sub hy⟩,L.total_eq m⟩
    · have b : ((X ×ˢ B).image f).card ≤ X.card * B.card := by
        rw [← Finset.card_product]; exact Finset.card_image_le
      have bc := (Nat.cast_le (α := ℝ)).mpr b
      rw [Nat.cast_mul] at bc
      rw [pow_succ',mul_assoc]
      exact bc.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))

omit h in
theorem diagonal_le {k : ℕ} (p : 0 < k) (i : ℕ) :
    k^i ≤ multiplier k k i := by
  unfold multiplier
  split
  · subst i; simp
  split
  · subst i; simp
  split
  · rw [← pow_add]; exact Nat.pow_le_pow_right p (by omega)
  split
  · rw [← pow_add]; exact Nat.pow_le_pow_right p (by omega)
  split
  · rw [← pow_add,show 6+(i-6)=i by omega]
  exact le_rfl

theorem growth : L.Profile K A := by
  rcases h.2.2 with ⟨eq,X,cube,size,cover⟩ | bound
  · intro i hi
    obtain ⟨B,sub,bd⟩ := cover_growth h cube cover i hi
    refine ⟨B,sub,bd.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
    rw [eq]
    have le : (X.card:ℝ) ≤ param K :=
      size.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) le i).trans
    exact_mod_cast diagonal_le (param_pos K) i
  exact bound

theorem sixty :
    ∃ B : Finset G, L.power A 60 ⊆ (B : Set G) ∧
      (B.card : ℝ) ≤ (param K:ℝ)^59 * A.card := by
  simpa [multiplier] using growth h 59 (by decide)

end BGT.Local
end

-- EffectiveBGT/Kernel
noncomputable section
namespace BGT.Local
open Classical Matrix
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}


variable (h : L.Covered K A)
include h

theorem finite_window : (L.power A 72).Finite := by
  obtain ⟨B,sub,_⟩ := growth h 71 (by decide)
  exact B.finite_toSet.subset sub

theorem window_size [Fintype (Window L A)] :
    (Fintype.card (Window L A) : ℝ) ≤ (param K:ℝ)^71 * A.card := by
  obtain ⟨B,sub,size⟩ := growth h 71 (by decide)
  simp only [multiplier,show ¬ 71 = 0 by decide,show ¬ 71 = 1 by decide,
    show ¬ 71 ≤ 6 by decide,show ¬ 71 ≤ 23 by decide,show ¬ 71 ≤ 57 by decide,
    ite_false,Nat.cast_pow] at size
  let f : Window L A → ↥B := fun x => ⟨x.val,sub x.property⟩
  have inj : Function.Injective f := fun x y eq => Subtype.ext (congrArg (fun t : ↥B => (t.val : G)) eq)
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at b
  exact (Nat.cast_le.mpr b).trans size

theorem reverse_edge {x y : Window L A} (e : L.Edge A x y) : L.Edge A y x := by
  obtain ⟨a,ha,m⟩ := e
  obtain ⟨z,_,p⟩ := join h y.property (letter (h.1.2 a ha) h) (by decide)
  exact ⟨_,h.1.2 a ha,(L.assoc m (L.rightInv a) p (L.right x.val)) ▸ p⟩

omit h in
def kernel (L : Local G) (A : Finset G) : Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y => if L.Edge A x y then (A.card : ℝ)⁻¹ else 0

omit h in
def weighted (u : Window L A → ℝ) : Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y => u x * L.kernel A x y * u y

theorem hermitian (u : Window L A → ℝ) : (weighted u).IsHermitian := by
  ext x y
  have e : L.Edge A y x ↔ L.Edge A x y :=
    ⟨fun p => reverse_edge h (x := y) (y := x) p, fun p => reverse_edge h (x := x) (y := y) p⟩
  simp only [conjTranspose_apply, star_trivial, weighted, kernel, of_apply, e]
  ring

omit h in
theorem row_card [Fintype (Window L A)] (x : Window L A) :
    (Finset.univ.filter (fun y : Window L A => L.Edge A x y)).card ≤ A.card := by
  let f : Window L A → G := Subtype.val
  let S := Finset.univ.filter (fun y : Window L A => L.Edge A x y)
  have sub : S.image f ⊆ A.image (L.total x) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,m⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨a,ha,L.total_eq m⟩
  have t := Finset.card_le_card sub
  rw [Finset.card_image_of_injective S (show Function.Injective f from Subtype.val_injective)] at t
  exact t.trans Finset.card_image_le

theorem card_pos : 0 < (A.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨L.e,h.1.1⟩)

theorem row_energy [Fintype (Window L A)] (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Window L A) :
    ∑ y, weighted u x y ^ 2 ≤ (A.card : ℝ)⁻¹ := by
  have pos := card_pos h
  calc
    _ ≤ ∑ y : Window L A, if L.Edge A x y then ((A.card : ℝ)⁻¹)^2 else 0 := by
      apply Finset.sum_le_sum
      intro y _
      simp only [weighted, kernel, Matrix.of_apply]
      split
      · have hx := hu x
        have hy := hu y
        have nonneg : 0 ≤ u x * (A.card : ℝ)⁻¹ := mul_nonneg hx.1 (by positivity)
        apply pow_le_pow_left₀ (mul_nonneg nonneg hy.1)
        calc
          _ ≤ 1 * (A.card : ℝ)⁻¹ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hx.2 (by positivity)) hy.2 hy.1 (by positivity)
          _ = _ := by ring
      · simp
    _ = ((Finset.univ.filter (fun y : Window L A => L.Edge A x y)).card : ℝ) *
        ((A.card : ℝ)⁻¹)^2 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A.card : ℝ) * ((A.card : ℝ)⁻¹)^2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (row_card x)) (by positivity)
    _ = _ := by field_simp

theorem energy [Fintype (Window L A)] (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x, ∑ y, weighted u x y ^ 2 ≤ (param K:ℝ)^71 := by
  have pos := card_pos h
  calc
    _ ≤ ∑ _x : Window L A, (A.card : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun i _ => row_energy h u hu i)
    _ = (Fintype.card (Window L A) : ℝ) * (A.card : ℝ)⁻¹ := by simp
    _ ≤ (param K:ℝ)^71 * A.card * (A.card : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (window_size h) (by positivity)
    _ = _ := by field_simp
end BGT.Local
end

-- EffectiveBGT/Spectral
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mass (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

omit [DecidableEq ι] in
theorem mass_trace (M : Matrix ι ι ℝ) : mass M = trace (M * star M) := by
  simp [mass,trace,Matrix.mul_apply,pow_two,Matrix.star_eq_conjTranspose]

def change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  star (U : Matrix ι ι ℝ) * M * U

theorem change_mul (U : Matrix.unitaryGroup ι ℝ) (M N : Matrix ι ι ℝ) :
    change U (M*N) = change U M * change U N := by
  unfold change
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix ι ι ℝ) (star _),U.property.2,one_mul]

theorem mass_change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    mass (change U M) = mass M := by
  have st : star (change U M) = change U (star M) := by
    simp only [change,StarMul.star_mul,star_star,Matrix.mul_assoc]
  rw [mass_trace, st, ← change_mul, mass_trace]
  unfold change
  rw [trace_mul_cycle,U.property.2,one_mul]

theorem diag_change {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    change h.eigenvectorUnitary M = diagonal h.eigenvalues := by
  simpa [change,Unitary.conjStarAlgAut_star_apply] using h.conjStarAlgAut_star_eigenvectorUnitary

theorem spectral_mass {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    ∑ i, h.eigenvalues i ^ 2 = mass M := by
  rw [← mass_change h.eigenvectorUnitary M,diag_change h]
  simp [mass,Matrix.diagonal_apply]

omit [DecidableEq ι] in
/-- An empty open interval of width a³/(2H) with a = 1/L.
The argument counts disjoint occupied intervals using total energy. -/
theorem gap (v : ι → ℝ) (H L : ℕ) (hH : 0 < H) (hL : 0 < L)
    (bound : ∑ i, v i ^ 2 ≤ (H : ℝ)) :
    ∃ t : ℝ, (L : ℝ)⁻¹ ≤ t ∧ t + (2*(H:ℝ)*L^3)⁻¹ ≤ 2*(L:ℝ)⁻¹ ∧
      ∀ i, |v i| ≤ t ∨ t + (2*(H:ℝ)*L^3)⁻¹ ≤ |v i| := by
  classical
  let N := 2*H*L^2
  let a := (L:ℝ)⁻¹
  let d := (2*(H:ℝ)*L^3)⁻¹
  have dp : 0 < d := by unfold d; positivity
  have ap : 0 < a := by unfold a; positivity
  have span : (N:ℝ)*d = a := by unfold N d a; push_cast; field_simp
  by_contra fail
  have occ : ∀ k : Fin N, ∃ i, a + k.val*d < |v i| ∧ |v i| < a + k.val*d + d := by
    intro k
    by_contra empty
    apply fail
    refine ⟨a + k.val*d, le_add_of_nonneg_right (by positivity),?_,?_⟩
    · have le : ((k.val : ℝ) + 1)*d ≤ (N : ℝ)*d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) dp.le
      change a + k.val*d + d ≤ 2*a
      linarith
    · intro i
      by_cases e : |v i| ≤ a + k.val*d
      · exact .inl e
      exact .inr (le_of_not_gt (fun u => empty ⟨i,lt_of_not_ge e,u⟩))
  choose f hf using occ
  have sep : ∀ k j : Fin N, k < j → f k ≠ f j := by
    intro k j lt eq
    have le : ((k.val : ℝ) + 1)*d ≤ (j.val : ℝ)*d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val + 1 ≤ j.val from lt)) dp.le
    have u := (hf k).2
    rw [eq] at u
    linarith [(hf j).1]
  have inj : Function.Injective f := by
    intro k j eq
    rcases lt_trichotomy k j with lt|e|gt
    · exact (sep k j lt eq).elim
    · exact e
    · exact (sep j k gt eq.symm).elim
  have high : (N:ℝ)*a^2 ≤ (H:ℝ) := by
    calc
      _ = ∑ _ : Fin N, a^2 := by simp
      _ ≤ ∑ k : Fin N, v (f k)^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sq_abs (v (f k))]
        exact pow_le_pow_left₀ ap.le ((le_add_of_nonneg_right (by positivity)).trans (hf k).1.le) _
      _ = ∑ i ∈ univ.image f, v i^2 := by rw [sum_image inj.injOn]
      _ ≤ ∑ i, v i^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := bound
  have eq : (N:ℝ)*a^2 = 2*(H:ℝ) := by unfold N a; push_cast; field_simp
  have : 0 < (H:ℝ) := by positivity
  linarith
end BGT.Spectral
end

-- EffectiveBGT/Sylvester
noncomputable section
namespace BGT.Spectral
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cut (v : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => if t < |v i| then 1 else 0)

theorem cut_idem (v : ι → ℝ) (t : ℝ) : cut v t * cut v t = cut v t := by
  unfold cut
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  simp

omit [Fintype ι] in
theorem cut_star (v : ι → ℝ) (t : ℝ) : star (cut v t) = cut v t := by
  simp [cut, Matrix.star_eq_conjTranspose]

theorem separated_diag (v : ι → ℝ) (t b d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, b < |v i| → t + d ≤ |v i|) (U : Matrix ι ι ℝ) :
    d^2 * mass ((1 - cut v t) * U * cut v b) ≤
      mass (U * diagonal v - diagonal v * U) := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [sub_mul,one_mul,cut,cut,Matrix.mul_diagonal, Matrix.sub_apply,Matrix.diagonal_mul,
      Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : t < |v i|
  · simp [hi, sq_nonneg]
  by_cases hj : b < |v j|
  · have low := le_of_not_gt hi
    have high := sep j hj
    have dist : d ≤ |v j - v i| := by linarith [abs_sub_abs_le_abs_sub (v j) (v i)]
    have bd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd dist 2) (sq_nonneg (U i j))
    rw [sq_abs] at bd
    simp only [hi,hj,ite_true,ite_false,zero_mul,sub_zero,mul_one]
    exact bd.trans_eq (by ring)
  · simp [hj, sq_nonneg]

def back (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  U * M * star (U : Matrix ι ι ℝ)

theorem change_back (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    change U (back U M) = M := by
  simp only [change,back,← Matrix.mul_assoc,U.property.1,one_mul]
  rw [Matrix.mul_assoc,U.property.1,mul_one]

theorem back_change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    back U (change U M) = M := by
  simp only [change,back,← Matrix.mul_assoc,U.property.2,one_mul]
  rw [Matrix.mul_assoc,U.property.2,mul_one]

theorem change_sub (U : Matrix.unitaryGroup ι ℝ) (M N : Matrix ι ι ℝ) :
    change U (M-N) = change U M - change U N := by simp [change,mul_sub,sub_mul]

theorem change_one (U : Matrix.unitaryGroup ι ℝ) : change U 1 = 1 := by
  simp [change]

def projection {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t : ℝ) :=
  back h.eigenvectorUnitary (cut h.eigenvalues t)

theorem projection_laws {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t : ℝ) :
    let P := projection h t
    P * P = P ∧ star P = P := by
  dsimp only [projection]
  constructor
  · apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [change_mul, change_back, cut_idem]
  · simp only [back,StarMul.star_mul,star_star,cut_star,Matrix.mul_assoc]

theorem separated {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t b d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, b < |h.eigenvalues i| → t + d ≤ |h.eigenvalues i|)
    (U : Matrix ι ι ℝ) :
    d^2 * mass ((1 - projection h t) * U * projection h b) ≤ mass (U*M - M*U) := by
  let W := h.eigenvectorUnitary
  rw [← mass_change W ((1 - projection h t) * U * projection h b),
      ← mass_change W (U*M - M*U)]
  simp only [W, projection,change_mul,change_sub,change_one,change_back,diag_change h]
  exact separated_diag _ _ _ _ hd sep _

theorem sylvester {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, |h.eigenvalues i| ≤ t ∨ t + d ≤ |h.eigenvalues i|)
    (U : Matrix ι ι ℝ) :
    d^2 * mass ((1 - projection h t) * U * projection h t) ≤ mass (U*M - M*U) :=
  separated h t t d hd (fun i hi => (sep i).resolve_left (not_le.mpr hi)) U

end BGT.Spectral
end

-- EffectiveBGT/Commutator
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shift (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

theorem shift_diff (σ : Equiv.Perm ι) (T : Matrix ι ι ℝ) :
    mass (shift σ * T - T * shift σ) =
      ∑ x, ∑ y, (T x y - T (σ x) (σ y))^2 := by
  unfold mass
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [shift, Matrix.mul_apply]

private theorem scalar (a b c d x y : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (same : a ≠ 0 → d ≠ 0 → x = y) :
    (b*x*d - a*y*c)^2 ≤ 2*((b-a)^2*x^2 + (d-c)^2*y^2) := by
  have cut : a*x*d = a*y*d := by
    by_cases h : a = 0
    · simp [h]
    by_cases k : d = 0
    · simp [k]
    rw [same h k]
  have decomp : b*x*d - a*y*c = (b-a)*x*d + (d-c)*y*a := by linarith
  have small : ∀ r u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → (r*u)^2 ≤ r^2 := by
    intro r u hu
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hu.1,hu.2])
  rw [decomp]
  have l := small ((b-a)*x) d hd
  have r := small ((d-c)*y) a ha
  rw [mul_pow (b-a)] at l
  rw [mul_pow (d-c)] at r
  nlinarith [sq_nonneg ((b-a)*x*d - (d-c)*y*a)]

/-- Only mixed active indices require invariance. -/
theorem commutator (J : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (sym : ∀ x y, J x y = J y x)
    (same : ∀ i j, u (σ i) ≠ 0 → u j ≠ 0 → J i j = J (σ i) (σ j))
    (b : ℝ) (row : ∀ i, ∑ j, J i j ^ 2 ≤ b) :
    let T := Matrix.of (fun i j => u i * J i j * u j)
    mass (shift σ * T - T * shift σ) ≤ 4 * ((∑ i, (u i - u (σ i))^2)*b) := by
  let w := fun i => (u i - u (σ i))^2
  have block (f : ι → ι) (hf : ∀ i, ∑ j, J (f i) (f j)^2 ≤ b) :
      ∑ i, ∑ j, w i * J (f i) (f j)^2 ≤ (∑ i, w i)*b := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)
  have left := block id row
  have right := block σ (fun i => by
    rw [Equiv.sum_comp σ (fun j => J (σ i) j ^ 2)]
    exact row _)
  have swap : (∑ i, ∑ j, w j * J (σ i) (σ j)^2) =
      ∑ i, ∑ j, w i * J (σ i) (σ j)^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym (σ j)]
  dsimp only
  rw [shift_diff]
  calc
    _ ≤ ∑ i, ∑ j, 2 * (w i * J i j ^ 2 + w j * J (σ i) (σ j) ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        scalar _ _ _ _ _ _ (hu (σ i)) (hu j) (same i j)
    _ = 2 * ((∑ i, ∑ j, w i * J i j ^ 2) + (∑ i, ∑ j, w i * J (σ i) (σ j) ^ 2)) := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,swap]
    _ ≤ _ := by
      change _ ≤ 4 * ((∑ i, w i)*b)
      simp only [id] at left
      linarith
end BGT.Spectral
end

-- EffectiveBGT/Cutoff
noncomputable section
namespace BGT.Local
open Spectral Matrix Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

def H (K : Budget) : ℕ := param K ^ 5 * branch K ^ 18
theorem H_pos (K : Budget) : 0 < H K := Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)

def unitCost (K : Budget) := param K ^ 4 * branch K
def spread (K : Budget) := param K ^ 3 * branch K ^ 9
def cutoffD (K : Budget) := 2048 * unitCost K
def extra (K : Budget) := 8 * cutoffD K * spread K

theorem unit_pos (K : Budget) : 0 < unitCost K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (branch_pos K)
theorem spread_pos (K : Budget) : 0 < spread K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)
theorem cutoffD_pos (K : Budget) : 0 < cutoffD K := Nat.mul_pos (by decide) (unit_pos K)
theorem extra_pos (K : Budget) : 0 < extra K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (cutoffD_pos K)) (spread_pos K)

open Finset

def patch (L : Local G) (A : Finset G) [Fintype (Window L A)] (i : ℕ) :=
  univ.filter fun x : Window L A => x.val ∈ L.power A (i+1)

theorem patch_size [Fintype (Window L A)] (h : L.Covered K A) (_hK : 1 ≤ K.base)
    {i : ℕ} (hi : i+3 ≤ 200) :
    ((patch L A i).card:ℝ) ≤ (multiplier (param K) (branch K) i:ℝ) * A.card := by
  obtain ⟨B,hB,b⟩ := growth h i hi
  have sub : (patch L A i).image Subtype.val ⊆ B :=
    fun _ hx => by
      obtain ⟨x,hm,rfl⟩ := mem_image.mp hx
      exact hB (mem_filter.mp hm).2
  have le := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at le
  exact (Nat.cast_le.mpr le).trans b

theorem patch_energy [Fintype (Window L A)] (h : L.Covered K A) (hK : 1 ≤ K.base)
    {i : ℕ} (hi : i+3 ≤ 200) (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A (i+1)) :
    mass (weighted u) ≤ (multiplier (param K) (branch K) i:ℝ) := by
  have pos := card_pos h
  unfold mass
  rw [← sum_subset (subset_univ (patch L A i)) (by
    intro x _ hx
    have z : u x = 0 := Classical.byContradiction fun e => hx (mem_filter.mpr ⟨mem_univ _,supp x e⟩)
    simp [weighted,z])]
  apply (sum_le_sum (s := patch L A i) (fun x _ => row_energy h u hu x)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (patch_size h hK hi)
    (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans_eq (by field_simp)

/-- From the original local hypothesis, for each diagonal weight and
each reciprocal cutoff, construct the actual spectral projection.
The final inequality is the squared Frobenius form, before the
commutator is estimated by the translation of the weight. -/
theorem cutoff (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have T := weighted u
    have v := (hermitian h u).eigenvalues
    have d := (2*(H K:ℝ)*(D:ℝ)^3)⁻¹
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t + d ≤ 2*(D:ℝ)⁻¹ ∧
      (∀ i, |v i| ≤ t ∨ t+d ≤ |v i|) ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ U : Matrix (Window L A) (Window L A) ℝ,
        d^2 * mass ((1-P)*U*P) ≤ mass (U*T - T*U) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have ht := hermitian h u
  have bound : ∑ i, ht.eigenvalues i ^ 2 ≤ (H K:ℝ) := (spectral_mass ht).le.trans ((patch_energy h hK (i := 23) (by decide) u hu supp).trans_eq rfl)
  obtain ⟨t,lo,hi,sep⟩ := gap ht.eigenvalues (H K) D (H_pos K) hD bound
  have hp := projection_laws ht t
  exact ⟨t,lo,hi,sep,hp.1,hp.2,fun U => sylvester ht t _ (by positivity) sep U⟩

end BGT.Local

namespace BGT.Local
open Spectral Matrix Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

/-- Every allowed local shift has a permutation extension. For any one
of them the squared commutator bound uses only the weight displacement. -/
theorem comm_bound [Fintype (Window L A)] (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    {g : G} (hg : g ∈ L.power A 12) {σ : Equiv.Perm (Window L A)}
    (ext : Extends g σ) :
    mass (shift σ * weighted u - weighted u * shift σ) ≤
      4 * ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹) := by
  apply Spectral.commutator (L.kernel A) σ u hu
  · intro i j
    have e : L.Edge A i j ↔ L.Edge A j i :=
      ⟨fun p => reverse_edge h (x := i) (y := j) p,fun p => reverse_edge h (x := j) (y := i) p⟩
    simp only [kernel,of_apply,e]
  · intro i j a b
    simp only [kernel,of_apply,edge_shift h hg ext i j (pad h (supp _ a) (by decide) (by decide))
      (pad h (supp _ b) (by decide) (by decide))]
  · intro i
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i

/-- The same projection works for all g in A¹². No abstract spectral,
commutator, gap or local extension assumptions. -/
theorem leakage (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        mass ((1-P)*shift σ*P) ≤ (4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨t,lo,hi,_,p,s,b⟩ := cutoff hK h u hu supp D hD
  have hp : 0 < (H K:ℝ) := Nat.cast_pos.mpr (H_pos K)
  refine ⟨t,lo,(le_add_of_nonneg_right (by positivity)).trans hi,p,s,?_⟩
  intro g hg
  obtain ⟨σ,ex⟩ := extend_shift h hg
  refine ⟨σ,ex,?_⟩
  have r := (b (shift σ)).trans (comm_bound h u hu supp hg ex)
  apply le_of_mul_le_mul_left _ (show 0 < ((2*(H K:ℝ)*(D:ℝ)^3)⁻¹)^2 by positivity)
  apply r.trans_eq
  field_simp
  ring
end BGT.Local
end

-- EffectiveBGT/Operator
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι]

def normSq (v : ι → ℝ) := ∑ i, v i ^ 2

/-- A bound on the squared Euclidean operator norm. -/
def OpSq (M : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ v, normSq (M *ᵥ v) ≤ c * normSq v

theorem op_of_mass {M : Matrix ι ι ℝ} {c : ℝ} (b : mass M ≤ c) : OpSq M c := by
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (show 0 ≤ normSq v by
    unfold normSq; positivity))
  unfold mass normSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq univ (M i) v
end BGT.Spectral

namespace BGT.Local
open Spectral Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

/-- §1 leakage in operator form, with the normalisation written out.
The cutoff is simultaneous over the 12-fold domain. -/
theorem operator_leakage (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1-P)*shift σ*P) ((4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨t,lo,hi,p,s,b⟩ := leakage hK h u hu supp D hD
  refine ⟨t,lo,hi,p,s,?_⟩
  intro g hg
  obtain ⟨σ,ext,bd⟩ := b g hg
  exact ⟨σ,ext,op_of_mass bd⟩
end BGT.Local
end

-- EffectiveBGT/Smooth
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

def smooth (L : Local G) (A : Finset G) [Fintype (Window L A)]
    (V : Set G) (w : G → ℕ) (cap : ℕ) : Window L A → ℝ :=
  L.kernel A *ᵥ fun y => weight L A V w cap y.val

variable (h : L.Covered K A)
include h

theorem smooth_mem [Fintype (Window L A)] (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v)
    (x : Window L A) : smooth L A V w cap x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := card_pos h
  unfold smooth mulVec dotProduct
  constructor
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (by simp only [kernel,of_apply]; split <;> positivity)
      (weight_mem h pos hw i.val).1
  · calc
      _ ≤ ∑ y : Window L A, if L.Edge A x y then (A.card:ℝ)⁻¹ else 0 := by
        apply sum_le_sum
        intro i _
        simp only [kernel,of_apply]
        split
        · exact mul_le_of_le_one_right (by positivity) (weight_mem h pos hw i.val).2
        · simp
      _ ≤ (A.card:ℝ) * (A.card:ℝ)⁻¹ := by
        rw [← sum_filter, sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (row_card x)) (by positivity)
      _ = _ := by field_simp

theorem smooth_support [Fintype (Window L A)] (pos : 0 < cap)
    (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4)
    (x : Window L A) (nz : smooth L A V w cap x ≠ 0) :
    x.val ∈ L.power A 8 := by
  by_contra bad
  apply nz
  unfold smooth mulVec dotProduct
  apply sum_eq_zero
  intro y _
  by_cases hy : weight L A V w cap y.val = 0
  · simp [hy]
  have p := weight_support h pos hw small y.val hy
  have none : ¬ L.Edge A x y := by
    intro e
    obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := y) e
    exact bad (joined h p (letter ha h) (by decide) m)
  simp [kernel,none]

theorem smooth_one [Fintype (Window L A)] (x : Window L A) (hx : x.val ∈ L.power A 2) :
    smooth L A V w cap x = 1 := by
  have hn := card_pos h
  have ex : ∀ a ∈ A, ∃ y : Window L A, L.mul x a y := by
    intro a ha
    obtain ⟨z,hz,q⟩ := join h hx (letter ha h) (by decide)
    exact ⟨⟨z,pad h hz (by decide) (by decide)⟩,q⟩
  have : Nonempty (Window L A) := ⟨x⟩
  choose! f hf using ex
  let S := univ.filter (fun y : Window L A => L.Edge A x y)
  have eq : A.image f = S := by
    ext y
    constructor
    · intro e
      obtain ⟨a,ha,rfl⟩ := mem_image.mp e
      exact mem_filter.mpr ⟨mem_univ _,a,ha,hf a ha⟩
    · intro e
      obtain ⟨a,ha,m⟩ := (mem_filter.mp e).2
      exact mem_image.mpr ⟨a,ha,Subtype.ext (L.unique (hf a ha) m)⟩
  have inj : Set.InjOn f A := by
    intro a ha b hb e
    have pa := hf a ha
    rw [e] at pa
    obtain ⟨t,_,q⟩ := join h (inverse_power h hx (by decide)) (f b).property (by decide)
    exact (L.assoc (L.leftInv _) pa (L.left a) q).trans
      (L.assoc (L.leftInv _) (hf b hb) (L.left b) q).symm
  have card : S.card = A.card := by rw [← eq,card_image_of_injOn inj]
  unfold smooth mulVec dotProduct
  calc
    _ = ∑ y : Window L A, if L.Edge A x y then (A.card:ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro y _
      simp only [kernel,of_apply]
      split
      · rename_i e
        obtain ⟨a,ha,m⟩ := e
        rw [weight_one h (joined h hx (letter ha h) (by decide) m),mul_one]
      · rw [zero_mul]
    _ = 1 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,card]
      field_simp

end BGT.Local.Paths

namespace BGT.Local.Paths
open Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

/-- Specialize the spectral estimate to the distance cutoff smoothed
with the original averaging kernel. The threshold is H⁻². -/
theorem first_cut (hK : 1 ≤ K.base) (h : L.Covered K A)
    (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have u := smooth L A V w cap
    have D := H K ^ 2
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1-P)*shift σ*P) ((4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  exact ⟨fun x hx => smooth_one h x hx,
    operator_leakage hK h _ (smooth_mem h pos hw)
      (fun x nz => pad h (smooth_support h pos hw small x nz) (by decide) (by decide))
      _ (pow_pos (H_pos K) _)⟩
end BGT.Local.Paths
end

-- EffectiveBGT/Prices
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- J_g − J on the 16-fold square, extended by zero.
For g ∈ A⁴, the intermediate point gy lies in A²⁰. -/
def difference (L : Local G) (A : Finset G) (g : G) :
    Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y =>
    if x.val ∈ L.power A 16 ∧ y.val ∈ L.power A 16 then
      (if ∃ z, L.mul g y z ∧ L.Edge A x z then (A.card : ℝ)⁻¹ else 0) - L.kernel A x y
    else 0

def shifts (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget) : Set G :=
  {g | g ∈ L.power A 4 ∧ OpSq (difference L A g) (((272*(unitCost K:ℝ))⁻¹)^2)}

def Run (L : Local G) (V : Set G) (g : G) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ∃ z ∈ V, L.Product (List.replicate i g) z

def times (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  (range (N+1)).filter (Run L V g)

theorem times_nonempty (L : Local G) (V : Set G) (N : ℕ) (g : G) :
    (times L V N g).Nonempty :=
  ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), fun i hi h => by omega⟩⟩

def longest (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  (times L V N g).max' (times_nonempty L V N g)

def price (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  N.factorial / longest L V N g

theorem longest_spec (L : Local G) (V : Set G) (N : ℕ) (g : G) :
    longest L V N g ≤ N ∧ Run L V g (longest L V N g) ∧
    ∀ j, j ≤ N → Run L V g j → j ≤ longest L V N g := by
  have a := mem_filter.mp (max'_mem (times L V N g) (times_nonempty L V N g))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a.1),a.2,fun j hj r =>
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),r⟩)⟩

theorem single_product (L : Local G) (g : G) : L.Product [g] g := by
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right x),L.total_eq (L.right g),?_⟩
  intro a b c d eq
  have l := congrArg List.length eq
  simp only [List.length_append,List.length_singleton] at l
  by_cases e : b = []
  · subst b; exact L.left _
  · have n : 0 < b.length := List.length_pos_of_ne_nil e
    have z : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    rw [List.append_nil]
    exact L.right _

theorem price_spec {V : Set G} {N : ℕ} (L : Local G) (pos : 0 < N) (g : G) (hg : g ∈ V) :
    0 < longest L V N g ∧ price L V N g * longest L V N g = N.factorial ∧
    0 < price L V N g := by
  obtain ⟨le,_,m⟩ := longest_spec L V N g
  have a : 1 ≤ longest L V N g := by
    apply m 1 pos
    intro i hi l
    rw [show i = 1 by omega]
    exact ⟨g,hg,single_product L g⟩
  have p : price L V N g * longest L V N g = N.factorial :=
    Nat.div_mul_cancel (Nat.dvd_factorial a le)
  refine ⟨a,p,?_⟩
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,zero_mul] at p
  exact (Nat.factorial_pos N).ne p

/-- The capped exit problem has an actual minimizing path if the
normalized cost is below one. The common denominator is N!. -/
theorem capped (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have cap := N.factorial
    have R := radius L A V w cap
    have u := smooth L A V w cap
    0 < R ∧ (R = cap ∨ ∃ x, L.Walk A V w L.e x R ∧ x ∉ L.power A 4) ∧
    (∀ x, u x ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    (∀ x : Window L A, u x ≠ 0 → x.val ∈ L.power A 8) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have hw := fun g (hg : g ∈ shifts L A K) => (price_spec L pos g hg).2.2
  have cp := Nat.factorial_pos N
  exact ⟨radius_pos h cp hw, radius_dichotomy,smooth_mem h cp hw,
    fun x hx => smooth_one h x hx, smooth_support h cp hw (fun _ hx => hx.1)⟩
end BGT.Local.Paths

namespace BGT.Local.Paths
open Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- The single-cut estimate for the capped weight. The sharper proof
of the exit bound uses the two thresholds in priced_leakage. -/
theorem capped_leakage (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have u := smooth L A V (price L V N) N.factorial
    have D := H K ^ 2
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1-P)*shift σ*P) ((4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have hw := fun g (hg : g ∈ shifts L A K) => (price_spec L pos g hg).2.2
  exact first_cut hK h (Nat.factorial_pos N) hw (fun _ hx => hx.1)
end BGT.Local.Paths
end

-- EffectiveBGT/Mixed
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def Supported (n : ℕ) (b : Window L A → ℝ) : Prop :=
  ∀ x, b x ≠ 0 → x.val ∈ L.power A n

def delta {ι : Type} (σ : Equiv.Perm ι) (b : ι → ℝ) : ι → ℝ :=
  fun x => b x - b (σ.symm x)

variable (h : L.Covered K A)
include h

omit [Fintype (Window L A)] in
theorem delta_support (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 7 b) : Supported 11 (delta σ b) := by
  intro x nz
  by_cases eq : b x = 0
  · have p := hb (σ.symm x) (by intro e; exact nz (by simp [delta,eq,e]))
    have m := ext _ (pad h p (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at m
    exact joined h hg p (by decide) m
  exact pad h (hb x eq) (by decide) (by decide)

omit [Fintype (Window L A)] in
theorem kernel_move (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (x y : Window L A) (hy : y.val ∈ L.power A 11) :
    L.kernel A (σ.symm x) y = L.kernel A x (σ y) := by
  have py := ext y (pad h hy (by decide) (by decide))
  have eq : L.Edge A (σ.symm x) y ↔ L.Edge A x (σ y) := by
    by_cases hx : x.val ∈ L.power A 36
    · simpa using edge_shift h (pad h hg (by decide) (by decide)) ext (σ.symm x) y
        (by simpa using hx) (pad h hy (by decide) (by decide))
    constructor
    · intro e
      obtain ⟨a,ha,m⟩ := reverse_edge h (x := σ.symm x) (y := y) e
      have p := joined h hy (letter ha h) (by decide) m
      have t := ext _ (pad h p (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at t
      exact False.elim (hx (pad h (joined h hg p (by decide) t) (by decide) (by decide)))
    · intro e
      obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := σ y) e
      have p := joined h hg hy (by decide) py
      exact False.elim (hx (pad h (joined h p (letter ha h) (by decide) m) (by decide) (by decide)))
  simp only [kernel,of_apply,eq]

theorem kernel_commute (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    delta σ (L.kernel A *ᵥ b) = L.kernel A *ᵥ delta σ b := by
  funext x
  simp only [delta,mulVec,dotProduct,mul_sub,sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp σ (fun y => L.kernel A x y * b (σ.symm y))]
  apply sum_congr rfl
  intro y _
  rw [Equiv.symm_apply_apply]
  by_cases e : b y = 0
  · simp [e]
  rw [kernel_move h hg ext x y (hb y e)]

omit [Fintype (Window L A)] in
theorem shifted_entry (ext : Extends g σ)
    (x y : Window L A) (hy : y.val ∈ L.power A 16) :
    (∃ z, L.mul g y z ∧ L.Edge A x z) ↔ L.Edge A x (σ y) := by
  have p := ext y (pad h hy (by decide) (by decide))
  exact ⟨fun ⟨_,m,e⟩ => L.unique m p ▸ e,fun e => ⟨_,p,e⟩⟩

theorem difference_apply (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    difference L A g *ᵥ b = -delta σ (L.kernel A *ᵥ b) := by
  funext x
  simp only [Pi.neg_apply,delta,neg_sub,mulVec,dotProduct]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases e : b y = 0
  · simp [e]
  have hy := hb y e
  have py : y.val ∈ L.power A 16 := pad h hy (by decide) (by decide)
  rw [kernel_move h hg ext x y hy,← sub_mul]
  by_cases hx : x.val ∈ L.power A 16
  · simp only [difference,of_apply,if_pos (And.intro hx py),shifted_entry h ext x y py,kernel]
  have none : ∀ z : Window L A, z.val ∈ L.power A 15 → ¬ L.Edge A x z := by
    intro z hz edge
    obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := z) edge
    exact hx (pad h (joined h hz (letter ha h) (by decide) m) (by decide) (by decide))
  have p := ext y (pad h hy (by decide) (by decide))
  simp [difference,hx,kernel,none y (pad h hy (by decide) (by decide)),
    none (σ y) (joined h hg hy (by decide) p)]

theorem smooth_bound (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    normSq (delta σ (L.kernel A *ᵥ b)) ≤ ((272*(unitCost K:ℝ))⁻¹)^2 * normSq b := by
  have a := hg.2 b
  rw [difference_apply h hg.1 ext hb] at a
  simpa only [normSq,Pi.neg_apply,neg_sq] using a

theorem mixed_bound {v : G} {τ : Equiv.Perm (Window L A)}
    (hg : g ∈ shifts L A K) (ext : Extends g σ)
    (hv : v ∈ L.power A 4) (ev : Extends v τ)
    {b : Window L A → ℝ} (hb : Supported 7 b) :
    normSq (delta σ (delta τ (L.kernel A *ᵥ b))) ≤
      ((272*(unitCost K:ℝ))⁻¹)^2 * normSq (delta τ b) := by
  have hs : Supported 11 b := fun x e => pad h (hb x e) (by decide) (by decide)
  rw [kernel_commute h hv ev hs]
  exact smooth_bound h hg ext (delta_support h hv ev hb)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

theorem op_transpose {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {c : ℝ}
    (b : OpSq M c) : OpSq Mᵀ c := by
  intro v
  let u := Mᵀ *ᵥ v
  have eq : normSq u = v ⬝ᵥ (M *ᵥ u) := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    simp only [normSq,dotProduct,sq,u]
  have e : normSq u ^ 2 ≤ normSq v * (c * normSq u) := by
    calc
      _ = (v ⬝ᵥ (M *ᵥ u)) ^ 2 := congrArg (· ^ 2) eq
      _ ≤ normSq v * normSq (M *ᵥ u) := sum_mul_sq_le_sq_mul_sq univ v _
      _ ≤ _ := mul_le_mul_of_nonneg_left (b u) (by unfold normSq; positivity)
  by_cases p : 0 < normSq u
  · have hle : normSq u * normSq u ≤ (c * normSq v) * normSq u := by
      calc
        normSq u * normSq u = normSq u ^ 2 := by ring
        _ ≤ normSq v * (c * normSq u) := e
        _ = (c * normSq v) * normSq u := by ring
    exact le_of_mul_le_mul_right hle p
  have z : normSq u = 0 := le_antisymm (le_of_not_gt p) (by unfold normSq; positivity)
  have q := b v
  exact z.le.trans ((show 0 ≤ normSq (M *ᵥ v) by unfold normSq; positivity).trans q)

variable (h : L.Covered K A)
include h

theorem diff_transpose {g : G} (hg : g ∈ L.power A 4) :
    difference L A (L.inv g) = (difference L A g)ᵀ := by
  ext x y
  by_cases p : x.val ∈ L.power A 16 ∧ y.val ∈ L.power A 16
  · obtain ⟨z,hz,m⟩ := join h (inverse_power h hg (by decide)) p.2 (by decide)
    obtain ⟨t,ht,n⟩ := join h hg p.1 (by decide)
    let u : Window L A := ⟨z,pad h hz (by decide) (by decide)⟩
    let v : Window L A := ⟨t,pad h ht (by decide) (by decide)⟩
    have e : (∃ a, L.mul (L.inv g) y a ∧ L.Edge A x a) ↔
        (∃ a, L.mul g x a ∧ L.Edge A y a) := by
      constructor
      · rintro ⟨a,ma,ea⟩
        rw [L.unique ma m] at ea
        obtain ⟨b,hb,q⟩ := reverse_edge h (x := x) (y := u) ea
        obtain ⟨d,_,r⟩ := join h y.property (letter hb h) (by decide)
        obtain ⟨c,_,s⟩ := join h hg hz (by decide)
        have iden := L.assoc (L.rightInv g) m (L.left _) s
        subst c
        exact ⟨t,n,b,hb,L.assoc s q r n ▸ r⟩
      · rintro ⟨a,ma,ea⟩
        rw [L.unique ma n] at ea
        obtain ⟨b,hb,q⟩ := reverse_edge h (x := y) (y := v) ea
        obtain ⟨d,_,r⟩ := join h x.property (letter hb h) (by decide)
        have s := cancel_shift h (pad h hg (by decide) (by decide)) v.property n
        exact ⟨z,m,b,hb,L.assoc s q r m ▸ r⟩
    have ex : L.Edge A x y ↔ L.Edge A y x :=
      ⟨fun a => reverse_edge h (x := x) (y := y) a,fun a => reverse_edge h (x := y) (y := x) a⟩
    simp only [difference,transpose_apply,of_apply,kernel,e,ex,p.1,p.2]
  · have q := mt And.symm p
    simp only [difference,transpose_apply,of_apply,if_neg p,if_neg q]

theorem shifts_inv [Fintype (Window L A)] {g : G} (hg : g ∈ shifts L A K) :
    L.inv g ∈ shifts L A K := by
  refine ⟨inverse_power h hg.1 (by decide),?_⟩
  rw [diff_transpose h hg.1]
  exact op_transpose hg.2

theorem inv_mul_four {x y z : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4)
    (m : L.mul x y z) : L.mul (L.inv y) (L.inv x) (L.inv z) := by
  obtain ⟨t,ht,q⟩ := join h (inverse_power h hy (by decide))
    (inverse_power h hx (by decide)) (by decide)
  obtain ⟨u,_,s⟩ := join h ht hx (by decide)
  have e := L.assoc q (L.leftInv x) s (L.right _)
  subst u
  obtain ⟨r,_,p⟩ := join h ht (joined h hx hy (by decide) m) (by decide)
  have eq := L.assoc s m (L.leftInv y) p
  subst r
  rwa [inverse_of_left p]

theorem run_inv [Fintype (Window L A)] {g : G} {n : ℕ}
    (run : Run L (shifts L A K) g n) :
    Run L (shifts L A K) (L.inv g) n := by
  intro i hi lim
  obtain ⟨z,hz,⟨v,ve,vs,vz,vm⟩⟩ := run i hi lim
  have ii : ∀ a, L.inv (L.inv a) = a := fun a => inverse_of_left (L.rightInv a)
  let rev := fun w : List G => w.reverse.map L.inv
  have rr : rev (List.replicate i (L.inv g)) = List.replicate i g := by
    simp [rev,List.map_replicate,ii]
  have sm : ∀ a b c, a ++ b ++ c = List.replicate i g → v b ∈ L.power A 4 := by
    intro a b c eq
    by_cases e : b = []
    · rw [e,ve]
      exact pad h (letter h.1.1 h) (by decide) (by decide)
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_replicate] at len
    have l := List.length_pos_of_ne_nil e
    obtain ⟨x,hx,px⟩ := run b.length l (by omega)
    have bb : b = List.replicate b.length g := by
      apply List.ext_getElem
      · simp
      intro j hj _
      have mem : b[j] ∈ a ++ b ++ c := by simp [List.getElem_mem]
      rw [eq] at mem
      simpa using (List.mem_replicate.mp mem).2
    have pb : L.Product b (v b) := by
      refine ⟨v,ve,vs,rfl,?_⟩
      intro d f k t w
      apply vm (a ++ d) f k (t ++ c)
      rw [← eq,← w]
      simp [List.append_assoc]
    exact (pb.unique L (bb.symm ▸ px)).symm ▸ hx.1
  refine ⟨_,shifts_inv h hz,fun w => L.inv (v (rev w)),by simp [rev,ve,inverse_of_left (L.left L.e)],
    fun x => by simp [rev,vs,ii],by simp only [rr,vz],?_⟩
  intro a b c d eq
  have m : rev d ++ rev c ++ rev b ++ rev a = List.replicate i g := by
    rw [← rr,← eq]
    simp [rev,List.append_assoc]
  have q := inv_mul_four h (sm (rev d) (rev c) (rev b ++ rev a)
    (by rw [← List.append_assoc]; exact m)) (sm _ _ _ m) (vm _ _ _ _ m)
  simpa only [rev,List.reverse_append,List.map_append] using q

theorem price_inv [Fintype (Window L A)] (N : ℕ) (g : G) :
    price L (shifts L A K) N (L.inv g) = price L (shifts L A K) N g := by
  let V := shifts L A K
  have le : ∀ a, longest L V N a ≤ longest L V N (L.inv a) := by
    intro a
    obtain ⟨l,r,_⟩ := longest_spec L V N a
    exact (longest_spec L V N (L.inv a)).2.2 _ l (run_inv h r)
  have e := le (L.inv g)
  rw [inverse_of_left (L.rightInv g)] at e
  unfold price
  rw [le_antisymm e (le g)]
end BGT.Local.Paths
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def cutoffWeight (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : Window L A) : ℝ :=
  weight L A (shifts L A K) (price L (shifts L A K) N) N.factorial x.val

variable (h : L.Covered K A)
include h

theorem weight_supp {N : ℕ} (pos : 0 < N) : Supported 7 (cutoffWeight L A K N) :=
  fun x nz => weight_support h (V := shifts L A K) (Nat.factorial_pos N)
    (fun v hv => (price_spec L pos v hv).2.2) (fun _ hv => hv.1) x.val nz

theorem price_lipschitz {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (x : Window L A) :
    let V := shifts L A K
    let w := price L V N
    |delta σ (cutoffWeight L A K N) x| ≤ (w g : ℝ) / radius L A V w N.factorial := by
  let V := shifts L A K
  let w := price L V N
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have small : V ⊆ L.power A 4 := fun _ e => e.1
  have s := weight_supp h (K := K) pos
  by_cases a : (σ.symm x).val ∈ L.power A 60
  · have m := ext _ a
    rw [Equiv.apply_symm_apply] at m
    have r := cancel_shift h (pad h hg.1 (by decide) (by decide)) x.property m
    have u := weight_edge h (Nat.factorial_pos N) hw small (shifts_inv h hg) r
    have eq : w (L.inv g) = w g := price_inv h N g
    rw [eq] at u
    exact abs_sub_le_iff.mpr ⟨u,weight_edge h (Nat.factorial_pos N) hw small hg m⟩
  · have q : cutoffWeight L A K N (σ.symm x) = 0 :=
      Classical.byContradiction fun nz => a (pad h (s _ nz) (by decide) (by decide))
    have p : cutoffWeight L A K N x = 0 := by
      by_contra nz
      have b := back_active h (pad h hg.1 (by decide) (by decide)) ext
        (x := σ.symm x) (by rw [Equiv.apply_symm_apply]; exact pad h (s _ nz) (by decide) (by decide))
      exact a b
    simp only [delta,p,q,sub_zero,abs_zero]
    positivity

omit h [Fintype (Window L A)] in
theorem first_size (K : Budget) :
    2*(multiplier (param K) (branch K) 6:ℝ) ≤
      2*(param K:ℝ)^4*(branch K:ℝ)^2 := by
  have b : (branch K:ℝ) ≤ param K := by exact_mod_cast branch_le K
  simp only [show multiplier (param K) (branch K) 6 = param K^3 * branch K^3 from rfl,
    Nat.cast_mul,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ (param K:ℝ)^3 * (branch K:ℝ)^2)]

omit h [Fintype (Window L A)] in
theorem broad_size (K : Budget) :
    2*(multiplier (param K) (branch K) 23:ℝ) ≤ (spread K:ℝ)^2 := by
  change 2*((param K^5*branch K^18:ℕ):ℝ) ≤ _
  unfold spread
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (param_big K)
    (by positivity : 0 ≤ (param K:ℝ)^5 * (branch K:ℝ)^18)]

theorem norm_control (hK : 1 ≤ K.base) {b : Window L A → ℝ} {c : ℝ} {i : ℕ}
    (hi : i+3 ≤ 200) {d : ℝ} (hd : 2*(multiplier (param K) (branch K) i:ℝ) ≤ d)
    (σ : Equiv.Perm (Window L A))
    (supp : ∀ x, b x ≠ 0 → x ∈ patch L A i ∨ σ.symm x ∈ patch L A i)
    (bd : ∀ x, |b x| ≤ c) : normSq b ≤ d * A.card * c^2 := by
  let S := patch L A i
  let B := S ∪ S.image σ
  have size : B.card ≤ 2*S.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have big : (B.card:ℝ) ≤ d * A.card := by
    have e := Nat.cast_le (α := ℝ) |>.mpr size
    rw [Nat.cast_mul,Nat.cast_ofNat] at e
    apply (e.trans (mul_le_mul_of_nonneg_left (patch_size h hK hi) (by norm_num))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  unfold normSq
  rw [← sum_subset (subset_univ B) (by
    intro x _ hx
    have z : b x = 0 := by
      by_contra nz
      apply hx
      exact mem_union.mpr ((supp x nz).imp_right fun a =>
        mem_image.mpr ⟨_,a,σ.apply_symm_apply x⟩)
    rw [z,zero_pow (by decide : 2 ≠ 0)])]
  apply (sum_le_sum (s := B) (fun x _ => (sq_abs (b x)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (bd x) 2))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right big (sq_nonneg _)

omit h in
theorem delta_patch {b : Window L A → ℝ} {i : ℕ}
    (hb : Supported (i+1) b) (x : Window L A) (nz : delta σ b x ≠ 0) :
    x ∈ patch L A i ∨ σ.symm x ∈ patch L A i := by
  by_cases z : b x = 0
  · exact .inr (mem_filter.mpr ⟨mem_univ _,hb _ (fun e => nz (by simp [delta,z,e]))⟩)
  exact .inl (mem_filter.mpr ⟨mem_univ _,hb _ z⟩)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

/-- Average the first difference over an orbit segment. The error term
uses the mixed differences only at times strictly below the endpoint. -/
theorem average_delta (σ : Equiv.Perm ι) (b : ι → ℝ) (j : ℕ)
    {E D : ℝ} (last : normSq (delta (σ ^ j) b) ≤ E)
    (mix : ∀ i < j, normSq (delta (σ ^ i) (delta σ b)) ≤ D) :
    (j:ℝ)^2 * normSq (delta σ b) ≤ 2 * E + 2 * (j:ℝ)^2 * D := by
  let d := delta σ b
  let r := fun i => delta (σ ^ i) d
  have telesc : ∀ k : ℕ, ∀ x, ∑ i ∈ range k, d ((σ ^ i).symm x) =
      delta (σ ^ k) b x := by
    intro k x
    induction k with
    | zero => simp [delta, pull_end]
    | succ k ih =>
      rw [sum_range_succ,ih,pow_succ]
      change (b x - b ((σ ^ k).symm x)) + (b ((σ ^ k).symm x) - b (σ.symm ((σ ^ k).symm x))) = b x - b (σ.symm ((σ ^ k).symm x))
      ring
  have eq (x : ι) : (j:ℝ) * d x = delta (σ ^ j) b x + ∑ i ∈ range j, r i x := by
    change _ = _ + ∑ i ∈ range j, (d x - d ((σ ^ i).symm x))
    rw [sum_sub_distrib,telesc,sum_const,card_range,nsmul_eq_mul]
    ring
  have est (x : ι) : ((j:ℝ) * d x)^2 ≤ 2 * (delta (σ ^ j) b x)^2 +
      2 * (j:ℝ) * ∑ i ∈ range j, r i x ^ 2 := by
    have a := sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1:ℝ)) (fun i => r i x)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at a
    rw [eq]
    nlinarith [sq_nonneg (delta (σ ^ j) b x - ∑ i ∈ range j, r i x)]
  have s := sum_le_sum (s := univ) (fun x _ => est x)
  simp only [mul_pow,← mul_sum,sum_add_distrib] at s
  rw [sum_comm (s := univ) (t := range j)] at s
  have t : ∑ i ∈ range j, normSq (r i) ≤ (j:ℝ) * D := by
    simpa using (sum_le_sum (s := range j) (fun i hi => mix i (mem_range.mp hi)))
  refine s.trans (add_le_add (mul_le_mul_of_nonneg_left last (by norm_num)) ?_)
  rw [show 2 * (j:ℝ)^2 * D = 2 * j * (j * D) by ring]
  exact mul_le_mul_of_nonneg_left t (by positivity)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

omit [Fintype (Window L A)] in
theorem power_action (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {i : ℕ} {z : G} (p : L.Product (List.replicate i g) z)
    (r : Run L (L.power A 4) g i) (x : Window L A) (hx : x.val ∈ L.power A 36) :
    L.mul z x ((σ ^ i) x) := by
  induction i generalizing z with
  | zero =>
    rw [p.nil L,pow_zero]
    exact L.left _
  | succ i ih =>
    obtain ⟨a,b,pa,pb,m⟩ := p.cut L [g] (List.replicate i g) (by simp [List.replicate_succ])
    rw [pa.single L] at m
    have sm : b ∈ L.power A 4 := by
      by_cases e : i = 0
      · subst i
        rw [pb.nil L]
        exact pad h (letter h.1.1 h) (by decide) (by decide)
      obtain ⟨y,hy,q⟩ := r i (by omega) (by omega)
      rwa [pb.unique L q]
    have t := ih pb (fun j hj jl => r j hj (by omega))
    have s := ext _ (pad h (joined h sm hx (by decide) t) (by decide) (by decide))
    obtain ⟨y,_,u⟩ := join h (joined h hg sm (by decide) m) hx (by decide)
    rw [pow_succ',Equiv.Perm.mul_apply]
    rw [L.assoc m t u s] at u
    exact u

theorem delta_power {j : ℕ} (hg : g ∈ shifts L A K) (ext : Extends g σ)
    (r : Run L (shifts L A K) g j) {i : ℕ} (hi : 0 < i) (le : i ≤ j) :
    ∃ z ∈ shifts L A K, ∃ τ : Equiv.Perm (Window L A), Extends z τ ∧
      ∀ b : Window L A → ℝ, Supported 36 b → delta (σ ^ i) b = delta τ b := by
  obtain ⟨z,hz,p⟩ := r i hi le
  obtain ⟨τ,et⟩ := extend_shift h (pad h hz.1 (by decide) (by decide))
  refine ⟨z,hz,τ,et,?_⟩
  intro b hb
  have eq : ∀ y, b y ≠ 0 → (σ ^ i) y = τ y := by
    intro y hy
    have rs : Run L (L.power A 4) g i := by
      intro k lo up
      obtain ⟨v,hv,q⟩ := r k lo (up.trans le)
      exact ⟨v,hv.1,q⟩
    exact Subtype.ext (L.unique (power_action h hg.1 ext p rs y (hb y hy))
      (et y (pad h (hb y hy) (by decide) (by decide))))
  funext x
  unfold delta
  by_cases a : b ((σ ^ i).symm x) = 0
  · by_cases c : b (τ.symm x) = 0
    · rw [a,c]
    have w := eq _ c
    rw [Equiv.apply_symm_apply] at w
    rw [(Equiv.symm_apply_eq _).mpr w.symm]
  have w := eq _ a
  rw [Equiv.apply_symm_apply] at w
  rw [(Equiv.eq_symm_apply _).mpr w.symm]
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

/-- The first averaging estimate from §2, before taking square roots. -/
theorem weighted_smoothing (hK : 1 ≤ K.base) (h : L.Covered K A)
    {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K) (ext : Extends g σ) :
    let V := shifts L A K
    let w := price L V N
    let R := radius L A V w N.factorial
    let u := smooth L A V w N.factorial
    normSq (delta σ u) ≤ 4 * ((272*(unitCost K:ℝ))⁻¹)^2 * (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card * ((w g : ℝ) / R)^2 := by
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let j := longest L V N g
  let f := cutoffWeight L A K N
  let u := smooth L A V w N.factorial
  let c := (w g : ℝ) / R
  let E := ((272*(unitCost K:ℝ))⁻¹)^2 * ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card)
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have r := (longest_spec L V N g).2.1
  have hj : 0 < j := (price_spec L pos g hg).1
  have hs : Supported 7 f := weight_supp h pos
  have hu : Supported 8 u := smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1)
  have su : Supported 36 u := fun x p => pad h (hu x p) (by decide) (by decide)
  have sd : Supported 36 (delta σ u) := by
    intro x nz
    by_cases e : u x = 0
    · have p := hu (σ.symm x) (by intro z; exact nz (by simp [delta,e,z]))
      have t := ext _ (pad h p (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at t
      exact pad h (joined h hg.1 p (by decide) t) (by decide) (by decide)
    exact su x e
  have last : normSq (delta (σ ^ j) u) ≤ E := by
    obtain ⟨z,hz,τ,et,eq⟩ := delta_power h hg ext r hj le_rfl
    rw [eq u su]
    have nf : normSq f ≤ (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card := by
      rw [← mul_one ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card),← show (1:ℝ)^2 = 1 by norm_num]
      apply norm_control h hK (i := 6) (by decide) (first_size K) σ (fun x nz => .inl (mem_filter.mpr ⟨mem_univ _,hs x nz⟩))
      intro x
      have a := weight_mem h (Nat.factorial_pos N) hw x.val
      exact (abs_of_nonneg a.1).le.trans a.2
    exact (smooth_bound h hz et (b := f) (fun x p => pad h (hs x p) (by decide) (by decide))).trans
      (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have mix : ∀ i < j, normSq (delta (σ ^ i) (delta σ u)) ≤ E * c^2 := by
    intro i hi
    by_cases e : i = 0
    · subst i
      simp [normSq,delta,pull_end]
      unfold E
      positivity
    obtain ⟨z,hz,τ,et,eq⟩ := delta_power h hg ext r (show 0 < i by omega) hi.le
    rw [eq _ sd]
    have nf : normSq (delta σ f) ≤ (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card * c^2 :=
      norm_control h hK (i := 6) (by decide) (first_size K) σ (delta_patch hs) (price_lipschitz h pos hg ext)
    unfold E
    rw [mul_assoc _ ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card)]
    exact (mixed_bound h hz et hg.1 ext hs).trans (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have av := average_delta σ u j last mix
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have rc : R ≤ N.factorial := least_le (.inl rfl)
  have pc : 1 ≤ (j:ℝ) * c := by
    unfold c
    rw [← mul_div_assoc,one_le_div hr,mul_comm]
    exact_mod_cast rc.trans_eq (price_spec L pos g hg).2.1.symm
  have pe : 0 ≤ E := by unfold E; positivity
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one pc 2) pe
  rw [one_pow,mul_one,mul_pow] at a
  change normSq (delta σ u) ≤ _ * c^2
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  refine av.trans ?_
  unfold E at *
  linarith only [a]
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- Simultaneous leakage bound linear in the normalized step price
after taking square roots. No estimate on the radius is assumed. -/
theorem priced_leakage (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    have a := (6 * (param K:ℝ))⁻¹
    have P := projection (hermitian h u) (2*a)
    have Q := projection (hermitian h u) a
    ∀ g ∈ V, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
      OpSq ((1-Q)*shift σ*P) (1152/(272*(param K:ℝ))^2 * ((w g : ℝ) / R)^2) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let u := smooth L A V w N.factorial
  let a := (6 * (param K:ℝ))⁻¹
  have hp : 0 < (param K:ℝ) := Nat.cast_pos.mpr (param_pos K)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨_,_,hu,_,su⟩ := capped h N pos
  dsimp only
  intro g hg
  have gz := pad h hg.1 (n := 12) (by decide) (by decide)
  obtain ⟨σ,ext⟩ := extend_shift h gz
  refine ⟨σ,ext,op_of_mass ?_⟩
  have b := separated (hermitian h u) a (2*a) a ap.le
    (fun _ e => by rw [← two_mul]; exact e.le) (shift σ)
  have c := comm_bound h u hu (fun x z => pad h (su x z) (by decide) (by decide)) gz ext
  have e : (∑ i, (u i - u (σ i))^2) = normSq (delta σ u) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => delta σ u i ^ 2)]
    exact sum_congr rfl fun i _ => by simp [delta,sub_sq_comm]
  rw [e] at c
  have sm := weighted_smoothing hK h pos hg ext
  have hn := card_pos h
  apply le_of_mul_le_mul_left _ (pow_pos ap 2)
  apply (b.trans c).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sm
    (by positivity : 0 ≤ (A.card:ℝ)⁻¹)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  have bp : 0 < (branch K:ℝ) := Nat.cast_pos.mpr (branch_pos K)
  unfold a unitCost
  push_cast
  field_simp
  ring
end BGT.Local.Paths
end

-- EffectiveBGT/Compression
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

theorem norm_sub (x y : ι → ℝ) :
    normSq (x - y) ≤ 2 * normSq x + 2 * normSq y := by
  unfold normSq
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

theorem norm_delta (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (delta σ x) ≤ 4 * normSq x := by
  have e : normSq (fun i => x (σ.symm i)) = normSq x :=
    Equiv.sum_comp σ.symm (fun i => x i ^ 2)
  refine (norm_sub x (fun i => x (σ.symm i))).trans ?_
  rw [e]
  exact le_of_eq (by ring)

variable [DecidableEq ι]

theorem shift_apply (σ : Equiv.Perm ι) (x : ι → ℝ) (i : ι) :
    (shift σ *ᵥ x) i = x (σ.symm i) := by
  simp [shift,mulVec,dotProduct,← Equiv.symm_apply_eq]

theorem delta_apply (σ : Equiv.Perm ι) (x : ι → ℝ) :
    (1-shift σ) *ᵥ x = delta σ x := by
  rw [sub_mulVec,one_mulVec]
  funext i
  simp only [Pi.sub_apply,shift_apply,delta]

/-- Average on the projected range. The component outside the range
costs only the leakage of a single step. All bounds are squared. -/
theorem buffered_average (P Q : Matrix ι ι ℝ) (idem : Q * P = P)
    (σ : Equiv.Perm ι) (j : ℕ) {c l : ℝ} (small : c ≤ 1/8)
    (run : ∀ i ≤ j, OpSq ((1-shift (σ ^ i))*P) c)
    (outer : ∀ i ≤ j, OpSq ((1-shift (σ ^ i))*Q) c)
    (leak : OpSq ((1-Q)*shift σ*P) l) (x : ι → ℝ) :
    (j:ℝ)^2 * normSq (delta σ (P *ᵥ x)) ≤
      (4*c + 32*(j:ℝ)^2*l) * normSq x := by
  let d := delta σ (P *ᵥ x)
  let y := ((1-Q)*shift σ*P) *ᵥ x
  have eq : d = Q *ᵥ d - y := by
    have q : Q *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [mulVec_mulVec,idem]
    unfold d y
    rw [← delta_apply,sub_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      sub_mulVec,one_mulVec,mulVec_sub,q]
    funext i
    simp only [Pi.sub_apply]
    ring
  have power : ∀ i ≤ j, ∀ v, normSq (delta (σ ^ i) (Q *ᵥ v)) ≤ c * normSq v := by
    intro i hi v
    rw [← delta_apply,mulVec_mulVec]
    exact outer i hi v
  have mix : ∀ i < j, normSq (delta (σ ^ i) d) ≤ 2*c*normSq d + 8*l*normSq x := by
    intro i hi
    have r : delta (σ ^ i) d =
        delta (σ ^ i) (Q *ᵥ d) - delta (σ ^ i) y := by
      conv_lhs => rw [eq]
      funext a
      simp only [delta,Pi.sub_apply]
      ring
    rw [r]
    refine (norm_sub _ _).trans ?_
    have a := norm_delta (σ ^ i) y
    have b : normSq y ≤ l * normSq x := leak x
    linarith only [a,b,power i hi.le d]
  have last := run j le_rfl x
  rw [← mulVec_mulVec,delta_apply] at last
  have av := average_delta σ (P *ᵥ x) j last mix
  have bd := mul_le_mul_of_nonneg_right small
    (show 0 ≤ (j:ℝ)^2 * normSq d by unfold normSq; positivity)
  change (j:ℝ)^2 * normSq d ≤ _
  change (j:ℝ)^2 * normSq d ≤ _ at av
  linarith only [av,bd]

theorem compression_average (P : Matrix ι ι ℝ) (idem : P * P = P)
    (σ : Equiv.Perm ι) (j : ℕ) {c l : ℝ} (small : c ≤ 1/8)
    (run : ∀ i ≤ j, OpSq ((1-shift (σ ^ i))*P) c)
    (leak : OpSq ((1-P)*shift σ*P) l) (x : ι → ℝ) :
    (j:ℝ)^2 * normSq (delta σ (P *ᵥ x)) ≤
      (4*c + 32*(j:ℝ)^2*l) * normSq x :=
  buffered_average P P idem σ j small run run leak x

end BGT.Local.Paths
end

-- EffectiveBGT/Bounds
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι]

theorem normSq_nonneg (x : ι → ℝ) : 0 ≤ normSq x := by unfold normSq; positivity

theorem OpSq.mono {M : Matrix ι ι ℝ} {a b : ℝ} (p : OpSq M a) (le : a ≤ b) :
    OpSq M b := fun x => (p x).trans (mul_le_mul_of_nonneg_right le (normSq_nonneg x))

theorem OpSq.mul {M N : Matrix ι ι ℝ} {a b : ℝ} (p : OpSq M a) (q : OpSq N b)
    (ha : 0 ≤ a) : OpSq (M * N) (a * b) := by
  intro x
  rw [← mulVec_mulVec,mul_assoc]
  exact (p _).trans (mul_le_mul_of_nonneg_left (q _) ha)

theorem normSq_add {x y : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : normSq x ≤ a^2 * c) (hy : normSq y ≤ b^2 * c) :
    normSq (x + y) ≤ (a+b)^2 * c := by
  have cs : (∑ i, x i * y i)^2 ≤ (a*b*c)^2 := by
    refine (sum_mul_sq_le_sq_mul_sq univ x y).trans ?_
    exact (mul_le_mul hx hy (normSq_nonneg _) (by positivity)).trans_eq (by ring)
  have bd := le_of_sq_le_sq cs (by positivity)
  have e : normSq (x+y) = normSq x + normSq y + 2 * ∑ i, x i * y i := by
    simp only [normSq,← sum_add_distrib,mul_sum,Pi.add_apply]
    apply sum_congr rfl
    intros
    ring
  rw [e]
  linarith only [hx,hy,bd]

theorem OpSq.add {M N : Matrix ι ι ℝ} {a b : ℝ}
    (p : OpSq M (a^2)) (q : OpSq N (b^2)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpSq (M + N) ((a+b)^2) := by
  intro x
  rw [add_mulVec]
  exact normSq_add ha hb (normSq_nonneg _) (p _) (q _)

theorem normSq_diag {v : ι → ℝ} {a : ℝ} (bd : ∀ i, |v i| ≤ a) (x : ι → ℝ) :
    normSq (fun i => v i * x i) ≤ a^2 * normSq x := by
  unfold normSq
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow,← sq_abs (v i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bd i) _) (sq_nonneg _)

variable [DecidableEq ι]

theorem normSq_unitary {U : Matrix ι ι ℝ} (h : star U * U = 1) (x : ι → ℝ) :
    normSq (U *ᵥ x) = normSq x := by
  have t : Uᵀ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using h
  have e : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,t,one_mulVec]
  simpa only [normSq,dotProduct,sq] using e

theorem op_back (U : Matrix.unitaryGroup ι ℝ) {v : ι → ℝ} {a : ℝ}
    (bd : ∀ i, |v i| ≤ a) : OpSq (back U (diagonal v)) (a^2) := by
  intro x
  rw [back,← mulVec_mulVec,← mulVec_mulVec,normSq_unitary U.property.1]
  have e := normSq_diag bd (star (U : Matrix ι ι ℝ) *ᵥ x)
  rw [normSq_unitary (by rw [star_star]; exact U.property.2)] at e
  simpa only [normSq,mulVec_diagonal] using e

theorem projection_factor {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t a : ℝ}
    (ha : 0 < a) (lo : a ≤ t) :
    ∃ B, projection h t = T * B ∧ OpSq B (a⁻¹ ^ 2) := by
  let v := h.eigenvalues
  let b := fun i => if t < |v i| then (v i)⁻¹ else 0
  refine ⟨back h.eigenvectorUnitary (diagonal b),?_,op_back _ ?_⟩
  · apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [projection,change_back,change_mul,diag_change h,change_back,diagonal_mul_diagonal]
    unfold cut
    congr 1
    funext i
    change (if t < |v i| then _ else _) = v i * b i
    by_cases e : t < |v i|
    · have nz := abs_pos.mp (ha.trans (lo.trans_lt e))
      simp [b,e,nz]
    simp [b,e]
  · intro i
    unfold b
    split
    · rename_i hi
      rw [abs_inv]
      exact inv_anti₀ ha (lo.trans hi.le)
    simp [ha.le]

theorem projection_residual {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    OpSq ((1-projection h t)*T) (t^2) := by
  let v := h.eigenvalues
  let b := fun i => if t < |v i| then 0 else v i
  have e : (1-projection h t)*T = back h.eigenvectorUnitary (diagonal b) := by
    apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [change_mul,change_sub,change_one,projection,change_back,change_back,diag_change h,
      sub_mul,one_mul,cut,diagonal_mul_diagonal,diagonal_sub]
    congr 1
    funext i
    simp only [b,v]
    split <;> simp
  rw [e]
  apply op_back
  intro i
  unfold b
  split
  · simpa using ht
  exact le_of_not_gt (by assumption)

end BGT.Spectral

namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem op_delta {P : Matrix ι ι ℝ} {σ : Equiv.Perm ι} {c : ℝ} :
    OpSq ((1-shift σ)*P) c ↔ ∀ x, normSq (delta σ (P *ᵥ x)) ≤ c * normSq x := by
  simp only [OpSq,← mulVec_mulVec,delta_apply]

theorem lift_displacement {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t a c : ℝ}
    (ha : 0 < a) (lo : a ≤ t) (hc : 0 ≤ c)
    {σ : Equiv.Perm ι} (op : OpSq ((1-shift σ)*T) c) :
    OpSq ((1-shift σ)*projection h t) (c * (a⁻¹)^2) := by
  obtain ⟨B,e,b⟩ := projection_factor h ha lo
  rw [e,← Matrix.mul_assoc]
  exact op.mul b hc

theorem lower_displacement {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t c d : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (bd : OpSq T d)
    {σ : Equiv.Perm ι} (op : OpSq ((1-shift σ)*projection h t) c) :
    OpSq ((1-shift σ)*T) (2*c*d + 8*t^2) := by
  let P := projection h t
  intro x
  have e : (1-shift σ)*T = (1-shift σ)*P*T - (1-shift σ)*(-(1-P)*T) := by
    simp only [neg_mul,mul_neg,sub_neg_eq_add,← Matrix.mul_assoc,← add_mul,← mul_add,
      add_sub_cancel,mul_one]
  rw [e,sub_mulVec]
  refine (norm_sub _ _).trans ?_
  have a := (op.mul bd hc) x
  have b := (projection_residual h ht) x
  have r : normSq (((1-shift σ)*(-(1-P)*T)) *ᵥ x) ≤ 4 * (t^2 * normSq x) := by
    rw [← mulVec_mulVec,delta_apply]
    apply (norm_delta _ _).trans
    simp only [neg_mul,neg_mulVec,normSq,Pi.neg_apply,neg_sq]
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  change normSq (((1-shift σ)*P*T) *ᵥ x) ≤ _ at a
  linarith only [r,a]

end BGT.Local.Paths
end

-- EffectiveBGT/Displacement
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem delta_congr (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (eq : ∀ i, x i ≠ 0 → σ i = τ i) : delta σ x = delta τ x := by
  funext i
  unfold delta
  by_cases a : x (σ.symm i) = 0
  · by_cases c : x (τ.symm i) = 0
    · rw [a,c]
    have w := eq _ c
    rw [Equiv.apply_symm_apply] at w
    rw [(Equiv.symm_apply_eq _).mpr w.symm]
  have w := eq _ a
  rw [Equiv.apply_symm_apply] at w
  rw [(Equiv.eq_symm_apply _).mpr w.symm]

theorem delta_mul (σ τ : Equiv.Perm ι) (x : ι → ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (delta σ x) ≤ a^2*c) (q : normSq (delta τ x) ≤ b^2*c) :
    normSq (delta (σ * τ) x) ≤ (a+b)^2*c := by
  have e : delta (σ * τ) x = delta σ x + fun i => delta τ x (σ.symm i) := by
    funext i
    change x i - x (τ.symm (σ.symm i)) = x i - x (σ.symm i) + (x (σ.symm i) - _)
    ring
  rw [e]
  apply normSq_add ha hb hc p
  exact (Equiv.sum_comp σ.symm (fun i => (delta τ x i)^2)).le.trans q

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable {u : Window L A → ℝ}

theorem weighted_apply (x : Window L A → ℝ) (i : Window L A) :
    (weighted u *ᵥ x) i = u i * (L.kernel A *ᵥ (fun j => u j * x j)) i := by
  simp [mulVec,dotProduct,weighted,mul_sum,mul_assoc]

theorem kernel_contract (h : L.Covered K A) : OpSq (L.kernel A) 1 := by
  intro x
  let S := fun i : Window L A => univ.filter (fun j : Window L A => L.Edge A i j)
  have hn := card_pos h
  have b (i : Window L A) :
      ((L.kernel A *ᵥ x) i)^2 ≤ ∑ j ∈ S i, (A.card:ℝ)⁻¹ * x j ^ 2 := by
    have e : (L.kernel A *ᵥ x) i = ∑ j ∈ S i, L.kernel A i j * x j := by
      exact (sum_subset (subset_univ (S i)) (by
        intro j _ hj
        have ne : ¬ L.Edge A i j := fun z => hj (mem_filter.mpr ⟨mem_univ _,z⟩)
        simp [kernel,ne])).symm
    rw [e,← mul_sum]
    apply (sum_mul_sq_le_sq_mul_sq (S i) _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ (S i)) (by intros; positivity)).trans
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i
  apply (sum_le_sum (s := univ) (fun i _ => b i)).trans
  unfold S
  simp only [sum_filter]
  rw [sum_comm,one_mul]
  apply sum_le_sum
  intro j _
  simp_rw [show ∀ i : Window L A, L.Edge A i j ↔ L.Edge A j i from fun i =>
    ⟨fun p => reverse_edge h (x := i) (y := j) p, fun p => reverse_edge h (x := j) (y := i) p⟩]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (row_card j)) (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans_eq (mul_inv_cancel₀ hn.ne'))

theorem weighted_contract (h : L.Covered K A) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    OpSq (weighted u) 1 := by
  intro x
  have d (v : Window L A → ℝ) : normSq (fun i => u i * v i) ≤ normSq v := by
    simpa using normSq_diag (v := u) (a := 1)
      (fun i => (abs_of_nonneg (hu i).1).le.trans (hu i).2) v
  let y := fun i => u i * x i
  rw [show weighted u *ᵥ x = fun i => u i * (L.kernel A *ᵥ y) i from funext (weighted_apply x)]
  exact (d _).trans ((kernel_contract h y).trans (mul_le_mul_of_nonneg_left (d x) zero_le_one))

theorem projection_support (h : L.Covered K A) {n : ℕ} (supp : Supported n u)
    {t : ℝ} (ht : 0 < t) (x : Window L A → ℝ) :
    Supported n (projection (hermitian h u) t *ᵥ x) := by
  obtain ⟨B,e,_⟩ := projection_factor (hermitian h u) ht le_rfl
  rw [e,← mulVec_mulVec]
  intro i hi
  apply supp
  intro z
  exact hi (by rw [weighted_apply,z,zero_mul])

/-- Differentiate the two outer weights and the averaging operator.
The change of the output weight uses the squared row bound of J. -/
theorem weighted_delta (h : L.Covered K A) {n : ℕ} (supp : Supported n u)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (du : normSq (delta σ u) ≤ s * A.card)
    (dj : ∀ b : Window L A → ℝ, Supported n b →
      normSq (delta σ (L.kernel A *ᵥ b)) ≤ c * normSq b) :
    OpSq ((1-shift σ)*weighted u) (2*c + 2*s) := by
  rw [op_delta]
  intro x
  let b := fun i => u i * x i
  let y := L.kernel A *ᵥ b
  have ub : ∀ i, |u i| ≤ 1 := fun i => (abs_of_nonneg (hu i).1).le.trans (hu i).2
  have nb : normSq b ≤ normSq x := by simpa using normSq_diag ub x
  have sb : Supported n b := fun i nz => supp i (left_ne_zero_of_mul nz)
  have bd : normSq (fun i => u i * delta σ y i) ≤ c * normSq b :=
    (show normSq (fun i => u i * delta σ y i) ≤ normSq (delta σ y) by
      simpa using normSq_diag ub (delta σ y)).trans (dj b sb)
  have row (i : Window L A) : y i ^ 2 ≤ (A.card:ℝ)⁻¹ * normSq b := by
    refine (sum_mul_sq_le_sq_mul_sq univ (L.kernel A i) b).trans ?_
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i
  have err : normSq (fun i => -(delta σ u i) * y (σ.symm i)) ≤ s * normSq b := by
    calc
      _ ≤ normSq (delta σ u) * ((A.card:ℝ)⁻¹ * normSq b) := by
        unfold normSq
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [mul_pow,neg_sq]
        exact mul_le_mul_of_nonneg_left (row _) (sq_nonneg _)
      _ ≤ (s * A.card) * ((A.card:ℝ)⁻¹ * normSq b) :=
        mul_le_mul_of_nonneg_right du (mul_nonneg (by positivity) (normSq_nonneg _))
      _ = _ := by have := card_pos h; field_simp
  have e : delta σ (weighted u *ᵥ x) =
      (fun i => u i * delta σ y i) - (fun i => -(delta σ u i) * y (σ.symm i)) := by
    funext i
    simp only [delta,weighted_apply,Pi.sub_apply,y,b]
    ring
  rw [e]
  refine (norm_sub _ _).trans ?_
  linarith only [bd,err,mul_le_mul_of_nonneg_left nb hc,mul_le_mul_of_nonneg_left nb hs]

variable {P : Matrix (Window L A) (Window L A) ℝ}

theorem displacement_mul (h : L.Covered K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {v w : G} (hg : g ∈ L.power A 12)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : OpSq ((1-shift σ)*P) (a^2)) (q : OpSq ((1-shift τ)*P) (b^2)) :
    OpSq ((1-shift π)*P) ((a+b)^2) := by
  rw [op_delta]
  intro x
  have eq : delta π (P *ᵥ x) = delta (σ*τ) (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := supp x i nz
    have hi' := pad h hi (n := 60) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (pad h (joined h hg hi (by decide) t) (by decide) (by decide))))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (op_delta.mp p _) (op_delta.mp q _)

/-- The path can have arbitrarily many steps. Only the proper prefixes
need to lie inside A⁴, and the final displacement is independent of
the permutation extension at the endpoint. -/
theorem walk_displacement (h : L.Covered K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {V : Set G} {w : G → ℕ} {cap : ℕ}
    (pos : ∀ v ∈ V, 0 < w v) {a : ℝ} (ha : 0 ≤ a)
    (step : ∀ v ∈ V, ∃ τ : Equiv.Perm (Window L A), Extends v τ ∧
      OpSq ((1-shift τ)*P) ((a * w v)^2))
    {n : ℕ} (path : L.Walk A V w L.e g n) (le : n ≤ radius L A V w cap)
    (ext : Extends g σ) : OpSq ((1-shift σ)*P) ((a*n)^2) := by
  induction path generalizing σ with
  | nil =>
    rw [op_delta]
    intro x
    have e : delta σ (P *ᵥ x) = delta 1 (P *ᵥ x) :=
      delta_congr _ _ _ fun i nz => Subtype.ext
        (L.unique (ext i (pad h (supp x i nz) (by decide) (by decide))) (L.left _))
    rw [e]
    simp [normSq,delta,pull_end]
  | @step x y v n prev hv m _ ih =>
    have pv := pos v hv
    have hx := pad h (safe (cap := cap) prev (by omega)) (n := 12) (by decide) (by decide)
    obtain ⟨τ,et⟩ := extend_shift h hx
    obtain ⟨π,ep,p⟩ := step v hv
    rw [Nat.cast_add,mul_add,add_comm]
    exact displacement_mul h supp hx ep et ext m (by positivity) (by positivity)
      p (ih (by omega) et)

end BGT.Local.Paths
end

-- EffectiveBGT/Coeff
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

theorem normalized_dot {v w : ι → ℝ} {a b x y : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (p : normSq v ≤ a^2*x) (q : normSq w ≤ b^2*y) :
    |(v ⬝ᵥ w) / ((x+y)/2)| ≤ a*b := by
  by_cases z : (x+y)/2 = 0
  · rw [z,div_zero,abs_zero]; positivity
  have pos : 0 < (x+y)/2 := lt_of_le_of_ne (by positivity) (Ne.symm z)
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  calc
    _ ≤ normSq v * normSq w := sum_mul_sq_le_sq_mul_sq univ _ _
    _ ≤ a^2*x * (b^2*y) := mul_le_mul p q (normSq_nonneg _) (by positivity)
    _ = (a*b)^2 * (x*y) := by ring
    _ ≤ _ := by
      rw [mul_pow (a*b)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg _)

theorem delta_dot (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (delta σ x) = 2 * (x ⬝ᵥ delta σ x) := by
  have e := Equiv.sum_comp σ.symm (fun i => x i ^ 2)
  calc
    _ = 2 * (x ⬝ᵥ delta σ x) + ((∑ i, x (σ.symm i)^2) - ∑ i, x i ^ 2) := by
      simp only [normSq,dotProduct,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold delta
      ring
    _ = _ := by rw [e,sub_self,add_zero]

variable [DecidableEq ι]

theorem adjoint_shift (σ : Equiv.Perm ι) (v w : ι → ℝ) :
    v ⬝ᵥ (shift σ *ᵥ w) = (shift σ.symm *ᵥ v) ⬝ᵥ w := by
  unfold dotProduct
  rw [← Equiv.sum_comp σ (fun i => v i * (shift σ *ᵥ w) i)]
  simp [shift_apply]

theorem delta_adjoint_norm (σ : Equiv.Perm ι) (v : ι → ℝ) :
    normSq (v - shift σ.symm *ᵥ v) = normSq (delta σ v) := by
  unfold normSq
  rw [← Equiv.sum_comp σ (fun i => delta σ v i ^ 2)]
  apply sum_congr rfl
  intro i _
  simp [shift_apply,delta,sub_sq_comm]

theorem shift_agree {σ τ : Equiv.Perm ι} {v : ι → ℝ} (eq : ∀ i, v i ≠ 0 → σ i = τ i) :
    shift σ *ᵥ v = shift τ *ᵥ v := by
  have e := delta_congr σ τ v eq
  rw [← delta_apply,← delta_apply,sub_mulVec,sub_mulVec] at e
  exact sub_right_inj.mp e

theorem shift_compose (σ τ : Equiv.Perm ι) (v : ι → ℝ) :
    shift σ *ᵥ shift τ *ᵥ v = shift (σ*τ) *ᵥ v := by
  funext i
  simp only [shift_apply]
  rfl

end BGT.Local.Paths
end

-- EffectiveBGT/Cells
noncomputable section
namespace BGT.Spectral
open Matrix Finset Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The full product of the sixteen squared reciprocal thresholds. -/
def precision (k d : ℕ) := k^240 * d^32

def cellCount (w k d : ℕ) :=
  let l := 16*w*d^2
  (2*w*(precision k d*l)+1)^(l*l)

def retained {J : Matrix ι ι ℝ} (h : J.IsHermitian) (D : ℕ) :=
  univ.filter (fun i => (D:ℝ)⁻¹ < |h.eigenvalues i|)

theorem retained_card {J : Matrix ι ι ℝ} (h : J.IsHermitian)
    {H D : ℕ} (bound : mass J ≤ (H:ℝ)) (hd : 0 < D) :
    (retained h D).card ≤ H*D^2 := by
  let S := retained h D
  have b : (S.card:ℝ) * ((D:ℝ)⁻¹)^2 ≤ H := by
    calc
      _ = ∑ _ ∈ S, ((D:ℝ)⁻¹)^2 := by simp
      _ ≤ ∑ i ∈ S, h.eigenvalues i ^ 2 := by
        apply sum_le_sum
        intro i hi
        rw [← sq_abs (h.eigenvalues i)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2.le _
      _ ≤ ∑ i, h.eigenvalues i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := (spectral_mass h).le.trans bound
  field_simp at b
  rw [mul_comm H]
  exact_mod_cast b

omit [DecidableEq ι] in
theorem entry_bound {M : Matrix ι ι ℝ} {H : ℕ} (hh : 0 < H)
    (bound : mass M ≤ (H:ℝ)) (i j : ι) : |M i j| ≤ H := by
  have b : M i j ^ 2 ≤ H := by
    refine le_trans (single_le_sum (f := fun k => M i k ^ 2) (by intros; positivity)
      (mem_univ j)) ?_
    exact (single_le_sum (f := fun k => ∑ l, M k l ^ 2) (by intros; positivity)
      (mem_univ i)).trans bound
  have one : (1:ℝ) ≤ H := by exact_mod_cast hh
  exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (by positivity)

def bin (H m : ℕ) (x : ℝ) (hx : |x| ≤ H) : Fin (2*H*m+1) :=
  ⟨⌊(x+H)*m⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (by positivity)))⟩

theorem bin_dist {H m : ℕ} (hm : 0 < m) {x y : ℝ} {hx : |x| ≤ H} {hy : |y| ≤ H}
    (eq : bin H m x hx = bin H m y hy) : |x-y| ≤ (m:ℝ)⁻¹ := by
  have e : ⌊(x+H)*m⌋₊ = ⌊(y+H)*m⌋₊ := congrArg Fin.val eq
  have p := Nat.floor_le (mul_nonneg (show 0 ≤ x+H by linarith [(abs_le.mp hx).1])
    (Nat.cast_nonneg m))
  have q := Nat.floor_le (mul_nonneg (show 0 ≤ y+H by linarith [(abs_le.mp hy).1])
    (Nat.cast_nonneg m))
  have a := Nat.lt_floor_add_one ((x+H)*m)
  have b := Nat.lt_floor_add_one ((y+H)*m)
  rw [e] at p a
  rw [← one_div,le_div_iff₀ (by positivity),← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
    ← abs_mul,abs_le]
  constructor <;> linarith

/-- The nonzero eigenspaces of a Gram matrix give the two bases in
which the translated operators will be compared. -/
def active {J : Matrix ι ι ℝ} (h : J.IsHermitian) :=
  univ.filter (fun i => 0 < |h.eigenvalues i|)

theorem active_card {J : Matrix ι ι ℝ} (h : J.IsHermitian) :
    (active h).card ≤ J.rank := by
  have e : (active h).card = (diagonal h.eigenvalues).rank := by
    rw [rank_diagonal]
    simp [active,abs_pos,Fintype.card_subtype]
  rw [e,← diag_change h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem projection_rank {J : Matrix ι ι ℝ} (h : J.IsHermitian) (D : ℕ) :
    (projection h (D:ℝ)⁻¹).rank ≤ (retained h D).card := by
  apply (rank_mul_le_left _ _).trans
  apply (rank_mul_le_right _ _).trans
  rw [cut,rank_diagonal]
  simp [retained,Fintype.card_subtype]

omit [DecidableEq ι] in
theorem rank_sum (A B : Matrix ι ι ℝ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

theorem gram_right (N : Matrix ι ι ℝ) {J : Matrix ι ι ℝ} (h : J.IsHermitian) (e : Nᴴ*N = J) :
    N * (1 - projection h 0) = 0 := by
  subst J
  have e : (Nᴴ*N)*(1-projection h 0) = 0 := by
    apply Function.LeftInverse.injective (back_change h.eigenvectorUnitary)
    rw [change_mul,change_sub,change_one,projection,change_back,diag_change h,
      mul_sub,mul_one,cut,diagonal_mul_diagonal]
    have w : (fun i => h.eigenvalues i * (if 0 < |h.eigenvalues i| then 1 else 0)) =
        h.eigenvalues := by
      funext i
      by_cases z : h.eigenvalues i = 0
      · rw [z, zero_mul]
      · simp only [abs_pos, ne_eq, z, not_false_eq_true, ↓reduceIte, mul_one]
    rw [w,sub_self]
    simp [change]
  rw [← conjTranspose_mul_self_eq_zero,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Nᴴ,e,
    Matrix.mul_zero]

theorem gram_left (N : Matrix ι ι ℝ) :
    (1 - projection (isHermitian_mul_conjTranspose_self N) 0)*N = 0 := by
  have e := gram_right Nᴴ (isHermitian_mul_conjTranspose_self N) (by rw [conjTranspose_conjTranspose])
  have u := congrArg star e
  rw [StarMul.star_mul,star_sub,star_one,(projection_laws _ _).2,star_zero,
    Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose] at u
  exact u

def changeLR (U V : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :=
  star (U : Matrix ι ι ℝ) * M * (V : Matrix ι ι ℝ)

theorem mass_changeLR (U V : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    mass (changeLR U V M) = mass M := by
  rw [mass_trace, mass_trace]
  unfold changeLR
  rw [StarMul.star_mul,← Matrix.mul_assoc, Matrix.mul_assoc _ (V : Matrix ι ι ℝ),
    V.property.2,Matrix.mul_one,StarMul.star_mul,star_star,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,U.property.2,one_mul]

theorem compressed_dist {J K M N : Matrix ι ι ℝ} (h : J.IsHermitian) (g : K.IsHermitian)
    {l D : ℕ} (hl : 0 < l) (hd : 0 < D) (sl : (active h).card ≤ l) (rl : (active g).card ≤ l)
    (close : ∀ i ∈ active h, ∀ j ∈ active g,
      |changeLR h.eigenvectorUnitary g.eigenvectorUnitary M i j -
        changeLR h.eigenvectorUnitary g.eigenvectorUnitary N i j| ≤ ((D:ℝ)*l)⁻¹) :
    let P := projection h 0
    let Q := projection g 0
    OpSq (P*M*Q - P*N*Q) (((D:ℝ)⁻¹)^2) := by
  let S := active h
  let R := active g
  let U := h.eigenvectorUnitary
  let V := g.eigenvectorUnitary
  let T := cut h.eigenvalues 0
  let W := cut g.eigenvalues 0
  let B := T*changeLR U V M*W - T*changeLR U V N*W
  have point (i j : ι) : B i j ^ 2 ≤
      if i ∈ S then if j ∈ R then (((D:ℝ)*l)⁻¹)^2 else 0 else 0 := by
    simp only [B,T,W,cut,Matrix.sub_apply,mul_diagonal,diagonal_mul]
    by_cases hi : i ∈ S
    · have a := (mem_filter.mp hi).2
      by_cases hj : j ∈ R
      · have b := (mem_filter.mp hj).2
        simp only [a,b,hi,hj,ite_true,one_mul,mul_one]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (close i hi j hj) _
      have b : ¬ 0 < |g.eigenvalues j| := fun z => hj (mem_filter.mpr ⟨mem_univ _,z⟩)
      simp [hi,hj,b]
    have a : ¬ 0 < |h.eigenvalues i| := fun z => hi (mem_filter.mpr ⟨mem_univ _,z⟩)
    simp [hi,a]
  dsimp only
  apply op_of_mass
  rw [← mass_changeLR U V]
  have e (Z : Matrix ι ι ℝ) :
      changeLR U V (projection h 0 * Z * projection g 0) = T * changeLR U V Z * W := by
    change changeLR U V (back U T * Z * back V W) = _
    simp only [changeLR,back,← Matrix.mul_assoc,U.property.1,Matrix.one_mul]
    rw [Matrix.mul_assoc _ (star (V : Matrix ι ι ℝ)),V.property.1,Matrix.mul_one]
  rw [show ∀ X Y, changeLR U V (X-Y) = changeLR U V X - changeLR U V Y from
    fun _ _ => by simp [changeLR,mul_sub,sub_mul],e,e]
  change mass B ≤ _
  calc
    _ ≤ _ := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => point i j))
    _ = (S.card:ℝ)*((R.card:ℝ)*(((D:ℝ)*l)⁻¹)^2) := by
      simp only [sum_ite_irrel,sum_const_zero]
      simp only [← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_const,nsmul_eq_mul]
    _ ≤ (l:ℝ)*(l*(((D:ℝ)*l)⁻¹)^2) := by
      gcongr
    _ = _ := by
      field_simp

variable {α : Type}

theorem large_fiber {β : Type} [Fintype β] [DecidableEq β] (A : Finset α)
    (ha : A.Nonempty) (f : α → β) :
    ∃ F ⊆ A, A.card ≤ Fintype.card β * F.card ∧ ∀ s ∈ F, ∀ t ∈ F, f s = f t := by
  let B := fun i => A.filter (fun a => f a = i)
  obtain ⟨x,hx⟩ := ha
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset β) (fun j => (B j).card)
    ⟨f x,mem_univ _⟩
  refine ⟨B i,filter_subset _ _,?_,fun _ hs _ ht =>
    (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm⟩
  have e : ∑ j, (B j).card = A.card := by
    simpa [B] using sum_card_fiberwise_eq_card_filter A univ f
  simpa only [e,sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (f := fun j => (B j).card) (g := fun _ => (B i).card) hi

/-- The left and right bases come from the column and row spaces of a
single low-rank approximation. Both dimensions are at most its rank. -/
theorem spectral_cell {w k d : ℕ} (hw : 0 < w) (hk : 0 < k) (hd : 0 < d)
    (N : Matrix ι ι ℝ) (rank : N.rank ≤ 16*w*d^2)
    (A : Finset α) (ha : A.Nonempty) (M : α → Matrix ι ι ℝ)
    (energy : ∀ s, mass (M s) ≤ (w:ℝ)) :
    let P := projection (isHermitian_mul_conjTranspose_self N) 0
    let Q := projection (isHermitian_conjTranspose_mul_self N) 0
    ∃ F ⊆ A, A.card ≤ cellCount w k d * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, OpSq (P*M s*Q - P*M t*Q) (((precision k d:ℝ)⁻¹)^2) := by
  have h := isHermitian_mul_conjTranspose_self N
  have g := isHermitian_conjTranspose_mul_self N
  let S := active h
  let R := active g
  let l := 16*w*d^2
  let m := precision k d * l
  let B := fun s => changeLR h.eigenvectorUnitary g.eigenvectorUnitary (M s)
  have bd (s : α) : mass (B s) ≤ (w:ℝ) := (mass_changeLR _ _ _).le.trans (energy s)
  let color := fun s (i : ↥S) (j : ↥R) => bin w m (B s i j)
    (entry_bound hw (bd s) i j)
  obtain ⟨F,sub,size,eq⟩ := large_fiber A ha color
  have sl : S.card ≤ l := (active_card h).trans ((rank_mul_le_left _ _).trans rank)
  have rl : R.card ≤ l := (active_card g).trans ((rank_mul_le_right _ _).trans rank)
  refine ⟨F,sub,size.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul rl sl)
  intro s hs t ht
  have hl : 0 < l := by unfold l; positivity
  have pd : 0 < precision k d := by unfold precision; positivity
  apply compressed_dist h g hl pd sl rl
  intro i hi j hj
  have e := congrFun (congrFun (eq s hs t ht) ⟨i,hi⟩) ⟨j,hj⟩
  have hm : 0 < m := Nat.mul_pos pd hl
  simpa only [m,Nat.cast_mul] using bin_dist hm e

end BGT.Spectral
end

-- EffectiveBGT/Stages
/-! Approximate 32 right steps on inputs supported in the 26th power.
Stage i takes two steps on the (28 + 2i)-th power. The spectral threshold
increases by a factor b at each stage, offsetting the increase in mass. -/

noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

theorem projection_contract {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    OpSq (projection h t) (1^2) := by
  apply op_back
  intro i
  split <;> simp

theorem projection_commutes {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    J * (1-projection h t) = (1-projection h t) * J := by
  apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
  simp only [projection,change_mul,change_sub,change_back,diag_change h,
    cut,mul_sub,sub_mul,mul_one,one_mul,diagonal_mul_diagonal,mul_comm]

theorem power_residual {J : Matrix ι ι ℝ} (h : J.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) : OpSq ((1-projection h t)*J^(n+1)) ((t^(n+1))^2) := by
  let P := projection h t
  have comm := projection_commutes h t
  induction n with
  | zero => simpa using projection_residual h ht
  | succ n ih =>
    have e : (1-P)*J*((1-P)*J^(n+1)) = (1-P)*J^(n+1+1) := by
      have idem : (1-P)*(1-P) = 1-P := by
        rw [mul_sub,mul_one,sub_mul,one_mul,show P*P=P from (projection_laws h t).1,
          sub_self,sub_zero]
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (1-P) J,comm,← Matrix.mul_assoc,idem,
        Matrix.mul_assoc,← pow_succ']
    rw [← e,pow_succ' t (n+1),mul_pow]
    exact (projection_residual h ht).mul ih (sq_nonneg _)

theorem complement_contract {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    OpSq (1-projection h t) (1^2) := by
  have e : 1 - projection h t = back h.eigenvectorUnitary
      (diagonal (fun i => (1:ℝ) - if t < |h.eigenvalues i| then 1 else 0)) := by
    apply Function.LeftInverse.injective (back_change h.eigenvectorUnitary)
    rw [change_sub,change_one,projection,change_back,change_back,cut,← diagonal_one,
      diagonal_sub]
  rw [e]
  apply op_back
  intro i
  split <;> simp

omit [DecidableEq ι] in
theorem mass_left {J : Matrix ι ι ℝ} (b : OpSq J 1) (M : Matrix ι ι ℝ) :
    mass (J*M) ≤ mass M := by
  unfold mass
  rw [sum_comm,sum_comm (f := fun i j => M i j ^ 2)]
  apply sum_le_sum
  intro j _
  have hb := b (fun i => M i j)
  rw [one_mul] at hb
  exact hb

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

theorem kernel_commute_wide (ext : Extends g σ)
    (x : Window L A → ℝ) (supp : Supported 59 x) :
    shift σ *ᵥ L.kernel A *ᵥ x = L.kernel A *ᵥ shift σ *ᵥ x := by
  funext i
  rw [shift_apply]
  change ∑ j, L.kernel A (σ.symm i) j * x j = ∑ j, L.kernel A i j * (shift σ *ᵥ x) j
  rw [← Equiv.sum_comp σ (fun j => L.kernel A i j * (shift σ *ᵥ x) j)]
  apply sum_congr rfl
  intro j _
  rw [shift_apply,Equiv.symm_apply_apply]
  by_cases z : x j = 0
  · simp [z]
  have hj := supp j z
  have sj := ext j (pad h hj (by decide) (by decide))
  have same : L.Edge A (σ.symm i) j ↔ L.Edge A i (σ j) := by
    constructor
    · intro e
      obtain ⟨a,ha,q⟩ := reverse_edge h (x := σ.symm i) (y := j) e
      have u := ext _ (pad h (joined h hj (letter ha h) (by decide) q) (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at u
      obtain ⟨v,_,r⟩ := join h (σ j).property (letter ha h) (by decide)
      exact reverse_edge h (x := σ j) (y := i) ⟨a,ha,L.assoc sj q r u ▸ r⟩
    · intro e
      obtain ⟨a,ha,q⟩ := reverse_edge h (x := i) (y := σ j) e
      obtain ⟨v,hv,r⟩ := join h hj (letter ha h) (by decide)
      let y : Window L A := ⟨v,pad h hv (by decide) (by decide)⟩
      have u := ext y (pad h hv (by decide) (by decide))
      have eq : σ.symm i = y := (Equiv.symm_apply_eq _).mpr (Subtype.ext (L.assoc sj r q u))
      rw [eq]
      exact reverse_edge h (x := j) (y := y) ⟨a,ha,r⟩
  simp only [kernel,of_apply,same]

theorem kernel_supported {n : ℕ} (hn : n+1 ≤ 200)
    {b : Window L A → ℝ} (sb : Supported n b) : Supported (n+1) (L.kernel A *ᵥ b) := by
  intro i nz
  by_contra bad
  apply nz
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro j _
  by_cases z : b j = 0
  · simp [z]
  have no : ¬ L.Edge A i j := by
    intro e
    obtain ⟨a,ha,q⟩ := reverse_edge h (x := i) (y := j) e
    exact bad (joined h (sb j z) (letter ha h) hn q)
  simp [kernel,no]

theorem power_supported {n m : ℕ} (hm : n+m ≤ 200)
    {x : Window L A → ℝ} (sx : Supported n x) : Supported (n+m) (L.kernel A ^ m *ᵥ x) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,← Nat.add_assoc]
    exact kernel_supported h (by omega) (ih (by omega))

theorem power_commute (ext : Extends g σ) {n m : ℕ} (hm : n+m ≤ 60)
    {x : Window L A → ℝ} (sx : Supported n x) :
    shift σ *ᵥ L.kernel A ^ m *ᵥ x = L.kernel A ^ m *ᵥ shift σ *ᵥ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,← mulVec_mulVec,
      ← ih (by omega)]
    exact kernel_commute_wide h ext _ fun i nz =>
      pad h (power_supported h (m := m) (by omega) sx i nz) (by omega) (by decide)

omit h in
def mask (L : Local G) (A : Finset G) (a : ℕ) (x : Window L A) : ℝ :=
  if x.val ∈ L.power A a then 1 else 0

theorem masked_power {n m a : ℕ} (ha : a ≤ 200) (hm : n+m ≤ a)
    {x : Window L A → ℝ} (sx : Supported n x) :
    weighted (mask L A a) ^ m *ᵥ x = L.kernel A ^ m *ᵥ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ' (L.kernel A),← mulVec_mulVec,← mulVec_mulVec,ih (by omega)]
    let y := L.kernel A ^ m *ᵥ x
    have sy := power_supported h (m := m) (by omega) sx
    have e : (fun i => mask L A a i * y i) = y := by
      funext i
      by_cases z : y i = 0
      · simp [z]
      simp [mask,pad h (sy i z) (n := a) (by omega) ha]
    funext i
    change (weighted (mask L A a) *ᵥ y) i = (L.kernel A *ᵥ y) i
    rw [weighted_apply,e]
    by_cases z : (L.kernel A *ᵥ y) i = 0
    · simp [z]
    simp [mask,pad h (kernel_supported h (by omega) sy i z) (n := a) (by omega) ha]

omit h [Fintype (Window L A)] in
theorem mask_mem (a : ℕ) (i : Window L A) : mask L A a i ∈ Set.Icc (0:ℝ) 1 := by
  unfold mask
  split <;> simp

omit h in
def stages (L : Local G) (A : Finset G) [Fintype (Window L A)] :
    ℕ → Matrix (Window L A) (Window L A) ℝ
  | 0 => 1
  | i+1 => weighted (mask L A (27+2*i+1)) ^ 2 * stages L A i

theorem stages_exact {n : ℕ} (le : n ≤ 16) {x : Window L A → ℝ} (sx : Supported 26 x) :
    stages L A n *ᵥ x = L.kernel A ^ (2*n) *ᵥ x := by
  induction n with
  | zero => simp [stages]
  | succ n ih =>
    rw [stages,← mulVec_mulVec,ih (by omega),
      masked_power h (by omega) (by omega) (power_supported h (m := 2*n) (by omega) sx),
      mulVec_mulVec,← pow_add,show 2 + 2*n = 2*(n+1) by omega]

def stageMass (K : Budget) := param K^6 * branch K^51

omit h [Fintype (Window L A)] in
theorem stageMass_pos (K : Budget) : 0 < stageMass K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)

theorem stages_mass (hK : 1 ≤ K.base) (n : ℕ) :
    mass (stages L A (n+1)) ≤ ((stageMass K:ℕ):ℝ) := by
  induction n with
  | zero =>
    rw [stages,stages,Matrix.mul_one,sq]
    apply (mass_left (weighted_contract h (mask_mem _)) _).trans
    have le : multiplier (param K) (branch K) (27+2*0) ≤ stageMass K :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (branch_pos K) (by decide : 21 ≤ 51))
    apply le_trans _ (Nat.cast_le.mpr le)
    apply patch_energy h hK (by decide) _ (mask_mem _)
    intro i nz
    exact of_not_not fun e => nz (by simp [mask,e])
  | succ n ih =>
    rw [stages,sq,Matrix.mul_assoc]
    exact (mass_left (weighted_contract h (mask_mem _)) _).trans
      ((mass_left (weighted_contract h (mask_mem _)) _).trans ih)

/-- Product of the first n squared reciprocal thresholds, for n ≤ 16. -/
def stagePrecision (k d n : ℕ) := k^(n*(31-n)) * d^(2*n)

omit h [Fintype (Window L A)] in
theorem stagePrecision_step (k d i : ℕ) (le : i < 16) :
    stagePrecision k d (i+1) = (k^(15-i)*d)^2 * stagePrecision k d i := by
  have e : (i+1)*(31-(i+1)) = (15-i)*2+i*(31-i) := by
    have e₁ : i+(31-i) = 31 := by omega
    have e₂ : i+(31-(i+1)) = 30 := by omega
    nlinarith [congrArg (fun z : ℕ => i*z) e₁,congrArg (fun z : ℕ => i*z) e₂,
      show i+(15-i) = 15 by omega]
  rw [stagePrecision,stagePrecision,e,pow_add,show 2*(i+1) = 2 + 2*i by omega,pow_add,
    pow_mul,mul_pow]
  ring

/-- At each pair of right steps, only the previously unapproximated
part needs a new low-rank correction. The errors therefore multiply. -/
theorem stages_rank (hK : 1 ≤ K.base) {d : ℕ} (pd : 0 < d) {n : ℕ} (le : n ≤ 16) :
    ∃ N : Matrix (Window L A) (Window L A) ℝ, N.rank ≤ n * stageMass K * d^2 ∧
      OpSq (stages L A n - N) (((stagePrecision (branch K) d n:ℝ)⁻¹)^2) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    intro x
    simp [stages,stagePrecision]
  | succ i ih =>
    obtain ⟨N,r,a⟩ := ih (by omega)
    let k := branch K
    let D := k^(15-i)*d
    let u := mask L A (27+2*i+1)
    let J := weighted u
    have g := hermitian h u
    let P := projection g (D:ℝ)⁻¹
    let B := stages L A i
    have pk : 0 < k := branch_pos K
    have dp : 0 < D := by unfold D; positivity
    have m : mass J ≤ (multiplier (param K) k (27+2*i):ℝ) := by
      apply patch_energy h hK (by omega) _ (mask_mem _)
      intro x nz
      exact of_not_not fun e => nz (by simp [mask,e])
    have b : P.rank ≤ stageMass K*d^2 := by
      apply ((projection_rank g D).trans (retained_card g m dp)).trans
      unfold D
      have me : multiplier (param K) k (27+2*i) = param K^6 * k^(21+2*i) := by
        unfold multiplier
        split_ifs <;> first | omega | rw [show 27+2*i-6=21+2*i by omega]
      rw [me,mul_pow,← pow_mul,← mul_assoc,mul_assoc (param K^6),← pow_add,
        show 21+2*i+(15-i)*2=51 by omega]
      exact le_rfl
    refine ⟨J^2*N + P*J^2*(B-N),?_,?_⟩
    · apply (rank_sum _ _).trans
      apply (Nat.add_le_add ((rank_mul_le_right _ _).trans r)
        ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans b))).trans
      rw [Nat.succ_mul,add_mul]
    have e : stages L A (i+1) - (J^2*N + P*J^2*(B-N)) = (1-P)*J^2*(B-N) := by
      change J^2*B - _ = _
      rw [sub_mul,one_mul,sub_mul,Matrix.mul_sub (J^2),sub_add_eq_sub_sub]
    rw [e,stagePrecision_step _ _ _ le,Nat.cast_mul,Nat.cast_pow,mul_inv,← inv_pow,mul_pow]
    exact (power_residual g (by positivity : 0 ≤ (D:ℝ)⁻¹) 1).mul a (sq_nonneg _)

end BGT.Local.Paths
end

-- EffectiveBGT/Costs
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical

def scale (K : Budget) := (131072*(unitCost K:ℝ))⁻¹

def testLength (K : Budget) := 32*H K*(cutoffD K)^3*spread K*(131072*unitCost K)

theorem testLength_pos (K : Budget) : 0 < testLength K := by
  have := H_pos K
  have := cutoffD_pos K
  have := spread_pos K
  have := unit_pos K
  unfold testLength
  positivity

theorem scale_pos (K : Budget) : 0 < scale K := by
  have := unit_pos K
  unfold scale
  positivity

theorem test_cost (K : Budget) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 2*(cutoffD K:ℝ)⁻¹) :
    2*(200*scale K)^2*1 + 8*t^2 ≤ ((272*(unitCost K:ℝ))⁻¹)^2 := by
  have hp := unit_pos K
  calc
    _ ≤ 2*(200*scale K)^2*1 + 8*(2*(cutoffD K:ℝ)⁻¹)^2 := by gcongr
    _ ≤ _ := by
      unfold scale cutoffD
      push_cast
      field_simp
      norm_num

theorem run_small (K : Budget) : (100*scale K)^2 ≤ 1/8 := by
  have hp : 1 ≤ (unitCost K:ℝ) := by exact_mod_cast unit_pos K
  unfold scale
  field_simp
  nlinarith

theorem sharp_cost (K : Budget) {j : ℝ} (hj : 0 < j) :
    4*(1/8) + 32*j^2*((4*(H K:ℝ)*(cutoffD K:ℝ)^3)^2*((spread K:ℝ)^2*(j⁻¹)^2)) ≤
      j^2*(((testLength K:ℝ)/j)*scale K)^2 := by
  have hp := unit_pos K
  have high : 1 ≤ (H K:ℝ)^2*(cutoffD K:ℝ)^6*(spread K:ℝ)^2 := by
    have a : 1 ≤ (H K:ℝ) := by exact_mod_cast H_pos K
    have b : 1 ≤ (cutoffD K:ℝ) := by exact_mod_cast cutoffD_pos K
    have c : 1 ≤ (spread K:ℝ) := by exact_mod_cast spread_pos K
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (one_le_pow₀ b)) (one_le_pow₀ c)
  unfold testLength scale
  push_cast
  field_simp
  linarith only [high]

theorem dense_cost (K : Budget) :
    (2*((8*(cutoffD K:ℝ))⁻¹)^2 + 2*((spread K:ℝ)^2*((extra K:ℝ)⁻¹)^2))*
      (((cutoffD K:ℝ)⁻¹)⁻¹)^2 ≤ 1/8 := by
  have hp := cutoffD_pos K
  have sp := spread_pos K
  rw [inv_inv,extra]
  push_cast
  field_simp
  norm_num

def demand (K : Budget) (n : ℕ) :=
  5 * (extra K * (testLength K * n)) * (16*cutoffD K)^32

theorem resolution_exists (K : Budget) (n : ℕ) : ∃ d : ℕ, 0 < d ∧ demand K n ≤ precision (branch K) d :=
  ⟨demand K n + 1, Nat.succ_pos _,(Nat.le_succ _).trans
    ((le_self_pow₀ (Nat.succ_pos _) (by decide : 32 ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (branch_pos K) 240)))⟩

/-- Only the 32nd root of the demand enters the rank estimate. -/
def resolution (K : Budget) (n : ℕ) := Nat.find (resolution_exists K n)

theorem resolution_spec (K : Budget) (n : ℕ) :
    0 < resolution K n ∧ demand K n ≤ precision (branch K) (resolution K n) :=
  Nat.find_spec (resolution_exists K n)

theorem resolution_cost (K : Budget) (n : ℕ) :
    ((extra K * (testLength K * n) : ℕ):ℝ) * (5*(precision (branch K) (resolution K n):ℝ)⁻¹)
      ≤ ((16*(cutoffD K:ℝ))⁻¹)^32 := by
  have hp := branch_pos K
  have cp := cutoffD_pos K
  have hd : 0 < (resolution K n:ℝ) := Nat.cast_pos.mpr (resolution_spec K n).1
  have pd : 0 < (precision (branch K) (resolution K n):ℝ) := by
    unfold precision
    push_cast
    positivity
  rw [inv_pow,← mul_assoc,mul_comm _ (5:ℝ),← div_eq_mul_inv,
    div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast (resolution_spec K n).2

def coverCount (K : Budget) (n : ℕ) := cellCount (stageMass K) (branch K) (resolution K n)

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- The output of the second spectral cut. The same length function is
used for the power tests and for cells at every finer scale. -/
structure Tests (L : Local G) (A : Finset G) (K : Budget) where
  q : G → ℝ
  nonneg : ∀ g, 0 ≤ q g
  zero : q L.e = 0
  inv : ∀ {g}, g ∈ L.power A 12 → q (L.inv g) = q g
  add : ∀ {x y z}, x ∈ L.power A 12 → y ∈ L.power A 12 → L.mul x y z → q z ≤ q x + q y
  detect : ∀ {g}, g ∈ L.power A 12 → q g ≤ 200 → g ∈ L.power A 4
  sharp : ∀ {g j}, 0 < j → Run L {x | x ∈ L.power A 4 ∧ q x ≤ 100} g j →
    q g ≤ (testLength K:ℝ)/j
  dense : ∀ n : ℕ, 0 < n → ∃ F ⊆ A, A.card ≤ coverCount K n * F.card ∧
    ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g → q g ≤ (n:ℝ)⁻¹

end BGT.Local.Paths
end

-- EffectiveBGT/Gauge
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable {g : G} {σ : Equiv.Perm (Window L A)}

def rates (P : Matrix (Window L A) (Window L A) ℝ) (g : G) : Set ℝ :=
  {b | b = 0 ∨ ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
    ∃ x, b = normSq (delta σ (P *ᵥ x)) / normSq x}

def gauge (P : Matrix (Window L A) (Window L A) ℝ) (g : G) : ℝ :=
  Real.sqrt (sSup (rates P g))

variable {P : Matrix (Window L A) (Window L A) ℝ}
theorem gauge_nonneg (P : Matrix (Window L A) (Window L A) ℝ) (g : G) :
    0 ≤ gauge P g := Real.sqrt_nonneg _

theorem gauge_le {a : ℝ} (ha : 0 ≤ a)
    (b : ∀ τ : Equiv.Perm (Window L A), Extends g τ → OpSq ((1-shift τ)*P) (a^2)) :
    gauge P g ≤ a := by
  refine Real.sqrt_le_iff.mpr ⟨ha,csSup_le ⟨0,Or.inl rfl⟩ ?_⟩
  rintro _ (rfl | ⟨τ,ext,x,rfl⟩)
  · exact sq_nonneg _
  rcases (normSq_nonneg x).eq_or_lt with z|p
  · rw [← z,div_zero]; exact sq_nonneg _
  exact (div_le_iff₀ p).mpr (op_delta.mp (b τ ext) x)

theorem gauge_bound (ext : Extends g σ) :
    OpSq ((1-shift σ)*P) ((gauge P g)^2) := by
  have bound : BddAbove (rates P g) := by
    refine ⟨4*mass P,?_⟩
    rintro _ (rfl | ⟨τ,_,x,rfl⟩)
    · unfold mass; positivity
    rcases (normSq_nonneg x).eq_or_lt with z|p
    · rw [← z,div_zero]; unfold mass; positivity
    rw [div_le_iff₀ p,mul_assoc]
    exact (norm_delta τ _).trans (mul_le_mul_of_nonneg_left (op_of_mass le_rfl x) (by norm_num))
  rw [op_delta,gauge,Real.sq_sqrt (le_csSup bound (show 0 ∈ rates P g from .inl rfl))]
  intro x
  rcases (normSq_nonneg x).eq_or_lt with z|p
  · rw [← z,mul_zero]
    have b := op_of_mass (M := P) le_rfl x
    rw [← z,mul_zero] at b
    exact (norm_delta σ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) b)
  exact (div_le_iff₀ p).mp (le_csSup bound (.inr ⟨σ,ext,x,rfl⟩))

theorem gauge_op (ext : Extends g σ) {a : ℝ} (b : gauge P g ≤ a) :
    OpSq ((1-shift σ)*P) (a^2) :=
  (gauge_bound ext).mono (pow_le_pow_left₀ (gauge_nonneg _ _) b _)

variable (h : L.Covered K A) (supp : ∀ x, Supported 36 (P *ᵥ x))
include h supp

theorem gauge_of_op (ext : Extends g σ) {a : ℝ} (ha : 0 ≤ a)
    (op : OpSq ((1-shift σ)*P) (a^2)) : gauge P g ≤ a := by
  apply gauge_le ha
  intro τ et
  rw [op_delta]
  intro x
  have e : delta τ (P *ᵥ x) = delta σ (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := pad h (supp x i nz) (n := 60) (by decide) (by decide)
    exact Subtype.ext (L.unique (et i hi) (ext i hi))
  rw [e]
  exact op_delta.mp op x

theorem gauge_zero : gauge P L.e = 0 := by
  refine le_antisymm (gauge_of_op h supp (σ := 1) (fun _ _ => L.left _) le_rfl ?_)
    (gauge_nonneg _ _)
  rw [op_delta]
  intro x
  simp [normSq,delta,pull_end]

theorem gauge_add {x y z : G} (hx : x ∈ L.power A 12) (hy : y ∈ L.power A 12)
    (m : L.mul x y z) : gauge P z ≤ gauge P x + gauge P y := by
  obtain ⟨π,ep⟩ := extend_shift h hx
  obtain ⟨τ,et⟩ := extend_shift h hy
  have a := gauge_nonneg P x
  have b := gauge_nonneg P y
  exact gauge_le (add_nonneg a b) fun _ ez =>
    displacement_mul h supp hy ep et ez m a b (gauge_bound ep) (gauge_bound et)

theorem gauge_inv_le (hg : g ∈ L.power A 12) : gauge P (L.inv g) ≤ gauge P g := by
  obtain ⟨τ,et⟩ := extend_shift h hg
  apply gauge_le (gauge_nonneg P g)
  intro π ep
  rw [op_delta]
  intro x
  have eq : delta π (P *ᵥ x) = delta τ.symm (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := supp x i nz
    have q := ep _ (pad h hi (by decide) (by decide))
    have s := et _ (pad h (joined h (inverse_power h hg (by decide)) hi (by decide) q) (by decide) (by decide))
    exact (Equiv.eq_symm_apply _).mpr (Subtype.ext (L.assoc (L.rightInv g) q (L.left _) s).symm)
  rw [eq]
  refine le_trans (le_of_eq ?_) (op_delta.mp (gauge_bound et) x)
  unfold normSq
  rw [← Equiv.sum_comp τ (fun i => (delta τ (P *ᵥ x) i)^2)]
  apply sum_congr rfl
  intro i _
  simp [delta,sub_sq_comm]

theorem gauge_inv (hg : g ∈ L.power A 12) : gauge P (L.inv g) = gauge P g := by
  have e := gauge_inv_le h supp (inverse_power h hg (by decide))
  rw [inverse_of_left (L.rightInv g)] at e
  exact le_antisymm (gauge_inv_le h supp hg) e

end BGT.Local.Paths
end

-- EffectiveBGT/Detection
noncomputable section
namespace BGT.Local
open Matrix Finset Classical Spectral
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)
include h

/-- If translated A² intersects A², cancel on the 200-fold window. -/
theorem overlap {x y g : G} (hx : x ∈ L.power A 2) (hy : y ∈ L.power A 2)
    (m : L.mul g x y) : g ∈ L.power A 4 := by
  obtain ⟨b,hb,t⟩ := join h hy (inverse_power h hx (by decide)) (by decide)
  rwa [← L.assoc m (L.rightInv x) t (L.right g)]

variable [Fintype (Window L A)] (u : Window L A → ℝ)
  (one : ∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1)

include one in
theorem row_full (x : Window L A) (hx : x.val ∈ A) :
    ∑ y, weighted u x y = 1 := by
  have hx2 := pad h (letter hx h) (n := 2) (by decide) (by decide)
  rw [← Paths.smooth_one (V := ∅) (w := fun _ => 1) (cap := 1) h x hx2]
  unfold Paths.smooth mulVec dotProduct
  apply sum_congr rfl
  intro y _
  simp only [weighted,of_apply,one x hx2,one_mul]
  by_cases e : L.Edge A x y
  · obtain ⟨a,ha,m⟩ := e
    have hy := joined h (letter hx h) (letter ha h) (by decide) m
    rw [one y (pad h hy (by decide) (by decide)),
        Paths.weight_one h (pad h hy (by decide) (by decide))]
  · simp [kernel,e]

omit h in
def indicator (L : Local G) (A : Finset G) (x : Window L A) : ℝ :=
  if x.val ∈ A then 1 else 0

theorem test_support {x : Window L A} (nonzero : (weighted u *ᵥ L.indicator A) x ≠ 0) :
    x.val ∈ L.power A 2 := by
  by_contra bad
  apply nonzero
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro y _
  by_cases hy : y.val ∈ A
  · have no : ¬ L.Edge A x y := by
      intro e
      obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := y) e
      exact bad (joined h (letter hy h) (letter ha h) (by decide) m)
    simp [weighted,kernel,no]
  · simp [indicator,hy]

theorem test_mass :
    ∑ x : Window L A, L.indicator A x = (A.card:ℝ) := by
  let S := univ.filter fun x : Window L A => x.val ∈ A
  have e : S.image Subtype.val = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      exact mem_image.mpr ⟨⟨x,pad h (letter hx h) (by decide) (by decide)⟩,
        mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have card : S.card = A.card := by
    have t := congrArg Finset.card e
    rwa [card_image_of_injective _ Subtype.val_injective] at t
  unfold indicator
  rw [← sum_filter,sum_const,nsmul_eq_mul,card,mul_one]

include one in
theorem output_mass :
    ∑ x, (weighted u *ᵥ L.indicator A) x = (A.card:ℝ) := by
  rw [← test_mass h]
  unfold mulVec dotProduct
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hy : y.val ∈ A
  · have eq : ∀ x, weighted u x y = weighted u y x := by
      intro x
      have e := congrArg (fun M : Matrix (Window L A) (Window L A) ℝ => M y x)
        (hermitian h u).eq
      simpa using e
    simp_rw [eq]
    rw [← sum_mul,row_full h u one y hy,one_mul]
  · simp [indicator,hy]

include one in
theorem test_lower (hK : 1 ≤ K.base) :
    (A.card:ℝ) ≤ (param K:ℝ) * normSq (weighted u *ᵥ L.indicator A) := by
  let f := weighted u *ᵥ L.indicator A
  let B := patch L A 1
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ : Window L A => (1:ℝ)) f
  have mass : ∑ i ∈ B, f i = (A.card:ℝ) := by
    refine (sum_subset (subset_univ B) ?_).trans (output_mass h u one)
    intro i _ hi
    exact Classical.byContradiction fun e => hi (mem_filter.mpr ⟨mem_univ _,test_support h u e⟩)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mass] at cs
  have b : (B.card:ℝ) ≤ (param K:ℝ) * A.card := by
    simpa [B,multiplier] using patch_size h hK (i := 1) (by decide)
  have c := cs.trans (mul_le_mul b
    (sum_le_sum_of_subset_of_nonneg (f := fun i => f i ^ 2)
      (subset_univ B) (by intros; positivity)) (by positivity) (by positivity))
  apply le_of_mul_le_mul_left _ (card_pos h)
  change (A.card:ℝ)*A.card ≤ (A.card:ℝ)*((param K:ℝ)*(∑ i, f i ^ 2))
  exact (pow_two _).ge.trans (c.trans_eq (by ring))

end BGT.Local

namespace BGT.Local
open Matrix Finset Classical Spectral
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable [Fintype (Window L A)]

/-- The first detection step. A displacement with squared operator
norm strictly below 1/k forces membership in A⁴. -/
theorem detect (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (one : ∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1)
    {g : G} {σ : Equiv.Perm (Window L A)} (ext : Extends g σ) {c : ℝ}
    (small : (param K:ℝ)*c < 1) (op : OpSq ((1-shift σ)*weighted u) c) :
    g ∈ L.power A 4 := by
  by_contra bad
  let a := L.indicator A
  let f := weighted u *ᵥ a
  have disjoint : ∀ x, f x ≠ 0 → f (σ x) = 0 := by
    intro x hx
    by_contra hy
    have hx' := test_support h u hx
    exact bad (overlap h hx' (test_support h u hy) (ext x (pad h hx' (by decide) (by decide))))
  have lb : normSq f ≤ normSq ((1-shift σ) *ᵥ f) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => ((1-shift σ) *ᵥ f) i ^ 2)]
    apply sum_le_sum
    intro i _
    by_cases hi : f i = 0
    · rw [hi]; simp [sq_nonneg]
    have e : (shift σ *ᵥ f) (σ i) = f i := by simp [shift,mulVec,dotProduct]
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, disjoint i hi, e]
    simp
  have norm : normSq a = (A.card:ℝ) := by
    rw [← test_mass h]
    exact sum_congr rfl (fun i _ => by simp [a,indicator])
  have r := op a
  rw [← Matrix.mulVec_mulVec,norm] at r
  have lo := (test_lower h u one hK).trans
    (mul_le_mul_of_nonneg_left (lb.trans r) (Nat.cast_nonneg _))
  rw [← mul_assoc] at lo
  exact (not_lt_of_ge lo) (mul_lt_of_lt_one_left (card_pos h) small)
end BGT.Local

namespace BGT.Local.Paths
open Spectral Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

/-- Any strict saving forces a *specific* large-displacement endpoint
in A¹². The displacement lower bound applies to every allowed extension. -/
theorem exit_obstruction (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    R = N.factorial ∨
      ∃ g ∈ L.power A 12, L.Walk A V w L.e g R ∧ g ∉ L.power A 4 ∧
        (∃ σ : Equiv.Perm (Window L A), Extends g σ) ∧
        ∀ σ : Equiv.Perm (Window L A), Extends g σ →
          ∀ c : ℝ, OpSq ((1-shift σ)*weighted u) c → 1 ≤ (param K:ℝ)*c := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  obtain ⟨_,choice,_,one,_⟩ := capped h N pos
  rcases choice with full | ⟨g,p,bad⟩
  · exact .inl full
  have hg : g ∈ L.power A 12 := by
    have ends : ∀ x n, L.Walk A V w L.e x n → n = radius L A V w N.factorial →
        x ∈ L.power A 12 := by
      intro x n path eq
      cases path with
      | nil => exact identity_mem h 12 (by decide) (by decide)
      | @step a b v k prev hv m _ =>
        have pv : 0 < w v := (price_spec L pos v hv).2.2
        have short := safe (cap := N.factorial) prev (by omega)
        exact pad h (joined h (show v ∈ L.power A 4 from hv.1) short (by decide) m) (by decide) (by decide)
    exact ends _ _ p rfl
  refine .inr ⟨g,hg,p,bad,extend_shift h hg,?_⟩
  intro σ ext c op
  exact le_of_not_gt fun lt => bad (pad h (detect hK h _ one ext lt op) (by decide) (by decide))
end BGT.Local.Paths
end

-- EffectiveBGT/Exit
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical

private theorem coarse_cost (K : Budget) :
    (2*((272*(unitCost K:ℝ))⁻¹)^2 +
      2*(((272*(unitCost K:ℝ))⁻¹)^2*(2*(param K:ℝ)^4*(branch K:ℝ)^2)))*
      (((6*(param K:ℝ))⁻¹)⁻¹)^2 ≤ 216/(272*(param K:ℝ))^2 := by
  have p := param_big K
  have b : 1 ≤ (branch K:ℝ) := by exact_mod_cast branch_pos K
  have a : 1 ≤ (param K:ℝ)^4 * (branch K:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ b)
  rw [inv_inv,unitCost]
  push_cast
  field_simp
  linarith

private theorem fine_cost {k j a : ℝ} (big : 2 ≤ k) (p : 1 ≤ j*a) :
    4*(216/(272*k)^2) + 32*j^2*(1152/(272*k)^2*a^2) ≤ j^2*((0.73/k)*a)^2 := by
  have hp : 0 < k := by linarith
  have one := pow_le_pow_left₀ zero_le_one p 2
  rw [one_pow,mul_pow] at one
  field_simp
  linarith

private theorem detect_cost {k t : ℝ} (big : 2 ≤ k) (ht : 0 ≤ t) (hi : t ≤ 2*(6*k)⁻¹) :
    k * (2*(0.73/k)^2*1 + 8*t^2) < 1 := by
  have hp : 0 < k := by linarith
  calc
    _ ≤ k * (2*(0.73/k)^2*1 + 8*(2*(6*k)⁻¹)^2) := by gcongr
    _ < 1 := by field_simp; linarith

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (hK : 1 ≤ K.base) (h : L.Covered K A)

include hK h in
theorem uniform_displacement {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) {t : ℝ} (lo : (6*(param K:ℝ))⁻¹ ≤ t) :
    let V := shifts L A K
    let u := smooth L A V (price L V N) N.factorial
    OpSq ((1-shift σ)*projection (hermitian h u) t) (216/(272*(param K:ℝ))^2) := by
  let V := shifts L A K
  let w := price L V N
  let f := cutoffWeight L A K N
  let u := smooth L A V w N.factorial
  let ε := (272*(unitCost K:ℝ))⁻¹
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have su : Supported 11 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have nf : normSq f ≤ (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card := by
    rw [← mul_one ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card),← show (1:ℝ)^2 = 1 by norm_num]
    apply norm_control h hK (i := 6) (by decide) (first_size K) σ (fun x nz => .inl
      (mem_filter.mpr ⟨mem_univ _,weight_supp h pos x nz⟩))
    intro x
    have a := weight_mem h (Nat.factorial_pos N) hw x.val
    exact (abs_of_nonneg a.1).le.trans a.2
  have du : normSq (delta σ u) ≤ (ε^2 * (2*(param K:ℝ)^4*(branch K:ℝ)^2)) * A.card := by
    have hs : Supported 11 f := fun x p => pad h (weight_supp h pos x p) (by decide) (by decide)
    rw [mul_assoc]
    exact (smooth_bound h hg ext hs).trans (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have op := weighted_delta h su hu (sq_nonneg ε) (by positivity) du
    (fun _ sb => smooth_bound h hg ext sb)
  have hp : 0 < (param K:ℝ) := Nat.cast_pos.mpr (param_pos K)
  exact (lift_displacement (hermitian h u) (by positivity) lo (by positivity) op).mono
    (coarse_cost K)

include h in
theorem run_displacement {P : Matrix (Window L A) (Window L A) ℝ}
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {j : ℕ} (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (r : Run L (shifts L A K) g j)
    {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ z ∈ shifts L A K, ∀ τ : Equiv.Perm (Window L A), Extends z τ →
      OpSq ((1-shift τ)*P) c) :
    ∀ i ≤ j, OpSq ((1-shift (σ^i))*P) c := by
  intro i hi
  rw [op_delta]
  intro x
  by_cases e : i = 0
  · subst i
    simp [normSq,delta,pull_end]
    positivity
  obtain ⟨z,hz,τ,et,eq⟩ := delta_power h hg ext r (show 0 < i by omega) hi
  rw [eq _ (supp x)]
  exact op_delta.mp (bd z hz τ et) x

omit [Fintype (Window L A)] in
/-- Each shift costs at most 0.73/k times its price divided by R.
This is simultaneous for the same spectral projection. -/
theorem priced_displacement (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    ∃ t : ℝ, (6*(param K:ℝ))⁻¹ ≤ t ∧ t ≤ 2*(6*(param K:ℝ))⁻¹ ∧
      have P := projection (hermitian h u) t
      (∀ x, Supported 36 (P *ᵥ x)) ∧
      ∀ v ∈ V, ∃ σ : Equiv.Perm (Window L A), Extends v σ ∧
        OpSq ((1-shift σ)*P) (((0.73/(param K:ℝ)) / R * w v)^2) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have big := param_big K
  have hp : 0 < (param K:ℝ) := by linarith
  have leak := priced_leakage hK h N pos
  let a := (6*(param K:ℝ))⁻¹
  have ap : 0 < a := by unfold a; positivity
  let t := 2*a
  have lo : a ≤ t := by unfold t; linarith
  let Q := projection (hermitian h u) a
  let P := projection (hermitian h u) t
  have su : Supported 36 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have supp : ∀ x, Supported 36 (P *ᵥ x) :=
    projection_support h su (lt_of_lt_of_le (by positivity) lo)
  refine ⟨t,lo,le_rfl,supp,?_⟩
  intro v hv
  obtain ⟨σ,ext,bd⟩ := leak v hv
  refine ⟨σ,ext,op_delta.mpr ?_⟩
  intro x
  let j := longest L V N v
  have hj : 0 < j := (price_spec L pos v hv).1
  have pc : 1 ≤ (j:ℝ) * ((w v:ℝ)/R) := by
    rw [← mul_div_assoc,one_le_div hr,mul_comm]
    have rc : R ≤ N.factorial := least_le (.inl rfl)
    exact_mod_cast rc.trans_eq (price_spec L pos v hv).2.1.symm
  have run := run_displacement h supp hv ext (longest_spec L V N v).2.1
    (by positivity : 0 ≤ 216/(272*(param K:ℝ))^2) (fun _ hz _ ez => uniform_displacement hK h pos hz ez lo)
  have outer := run_displacement h (projection_support h su ap) hv ext
    (longest_spec L V N v).2.1 (by positivity : 0 ≤ 216/(272*(param K:ℝ))^2)
    (fun _ hz _ ez => uniform_displacement hK h pos hz ez le_rfl)
  have small : 216/(272*(param K:ℝ))^2 ≤ 1/8 := by
    field_simp
    nlinarith
  have nest : Q*P = P := by
    apply Function.LeftInverse.injective (back_change (hermitian h u).eigenvectorUnitary)
    unfold Q P
    rw [change_mul,projection,projection,change_back,change_back,cut,cut,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases b : t < |(hermitian h u).eigenvalues i|
    · simp [b,lo.trans_lt b]
    simp [b]
  have av := buffered_average P Q nest σ j small run outer bd x
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  refine av.trans ?_
  rw [← mul_assoc ((j:ℝ)^2),div_mul_eq_mul_div (0.73/_), mul_div_assoc (0.73/_)]
  exact mul_le_mul_of_nonneg_right (fine_cost big pc) (normSq_nonneg x)

omit [Fintype (Window L A)] in
/-- The normalized exit radius is one, for every positive finite cap. -/
theorem radius_eq (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    radius L A V (price L V N) N.factorial = N.factorial := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  rcases exit_obstruction hK h N pos with full | ⟨g,_,path,_,⟨σ,ext⟩,ob⟩
  · exact full
  obtain ⟨t,lo,hi,supp,step⟩ := priced_displacement hK h N pos
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have disp := walk_displacement h supp hw (by positivity) step path
    (cap := N.factorial) le_rfl ext
  rw [div_mul_cancel₀ _ hr.ne'] at disp
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have bound := weighted_contract h hu
  have ht := le_trans (by positivity : 0 ≤ (6*(param K:ℝ))⁻¹) lo
  have d := lower_displacement (hermitian h u) ht (sq_nonneg _) bound disp
  exact False.elim ((not_lt_of_ge (ob σ ext _ d)) (detect_cost (param_big K) ht hi))

end BGT.Local.Paths
end

-- EffectiveBGT/Plateau
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical Filter
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def reaches (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) (n : ℕ) : Prop :=
  let V := shifts L A K
  ∃ a ∈ L.power A 20, ∃ z, L.Walk A V (price L V N) L.e z n ∧ L.mul z a x

def level (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) := least N.factorial (reaches L A K N x)

def hill (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) : ℝ := 1 - (level L A K N x:ℝ) / N.factorial

def plateauWeight (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (x : G) := limsup (fun n : ℕ => hill L A K (n+1) x) atTop

def broad (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (x : Window L A) := plateauWeight L A K x.val

theorem hill_mem (N : ℕ) (x : G) : hill L A K N x ∈ Set.Icc (0:ℝ) 1 := by
  have b : level L A K N x ≤ N.factorial := least_le (.inl rfl)
  have p := Nat.factorial_pos N
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr b)),
    sub_le_self _ (by positivity)⟩

theorem plateau_mem (x : G) : plateauWeight L A K x ∈ Set.Icc (0:ℝ) 1 := by
  have z := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) x).1
  have o := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) x).2
  exact ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le o)
    (fun b hb => (z.and hb).exists.elim fun _ e => e.1.trans e.2),
    limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le o⟩

variable (h : L.Covered K A)
include h

theorem broad_one (x : Window L A) (hx : x.val ∈ L.power A 20) : broad L A K x = 1 := by
  have z (N : ℕ) : level L A K N x.val = 0 := Nat.eq_zero_of_le_zero
    (least_le (.inr ⟨x.val,hx,L.e,.nil (identity_mem h 24 (by decide) (by decide)),L.left _⟩))
  simp [broad,plateauWeight,hill,z,limsup_const]

variable (hK : 1 ≤ K.base)
include hK

theorem cheap_level {x : G} {N : ℕ} (pos : 0 < N) (lt : level L A K N x < N.factorial) :
    ∃ a ∈ L.power A 20, ∃ z ∈ L.power A 4,
      L.Walk A (shifts L A K) (price L (shifts L A K) N) L.e z (level L A K N x) ∧
      L.mul z a x := by
  have eq : radius L A (shifts L A K) (price L (shifts L A K) N) N.factorial =
      N.factorial := by
    have e := radius_eq hK h N pos
    dsimp only at e
    convert e using 1
    congr 3 <;> apply Subsingleton.elim
  obtain ⟨a,ha,z,p,m⟩ := (least_spec _ (reaches L A K N x)).resolve_left lt.ne
  exact ⟨a,ha,z,safe p (cap := N.factorial) (by rw [eq]; exact lt),p,m⟩

theorem broad_support : Supported 24 (broad L A K) := by
  intro i nz
  by_contra bad
  have z (n : ℕ) : hill L A K (n+1) i.val = 0 := by
    have e : level L A K (n+1) i.val = (n+1).factorial := by
      apply le_antisymm (least_le (.inl rfl))
      by_contra! lt
      obtain ⟨_,ha,_,hz,_,m⟩ := cheap_level h hK (Nat.succ_pos n) lt
      exact bad (joined h hz ha (by decide) m)
    have p := Nat.factorial_pos (n+1)
    rw [hill,e,div_self (by positivity),sub_self]
  apply nz
  unfold broad plateauWeight
  simp only [z,limsup_const]

theorem hill_edge {x y : G} (hg : g ∈ shifts L A K) (m : L.mul g x y)
    {j N : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) (le : j ≤ N) :
    hill L A K N x - hill L A K N y ≤ (j:ℝ)⁻¹ := by
  let V := shifts L A K
  let w := price L V N
  have hd : level L A K N y ≤ level L A K N x + w g := by
    by_cases lt : level L A K N x < N.factorial
    · obtain ⟨a,ha,z,hz,p,q⟩ := cheap_level h hK (pos.trans_le le) lt
      obtain ⟨b,hb,r⟩ := join h hg.1 hz (by decide)
      obtain ⟨c,_,s⟩ := join h hb ha (by decide)
      exact least_le (.inr ⟨a,ha,b,p.step hg r (pad h hb (by decide) (by decide)),L.assoc r q s m ▸ s⟩)
    exact le_trans (show level L A K N y ≤ N.factorial from least_le (.inl rfl)) (by omega)
  have pj : w g * j ≤ N.factorial := (Nat.mul_le_mul_left _
    ((longest_spec L V N g).2.2 _ le run)).trans_eq (price_spec L (pos.trans_le le) g hg).2.1
  have p := Nat.factorial_pos N
  have d : (level L A K N y:ℝ) ≤ level L A K N x + (w g:ℝ) := by exact_mod_cast hd
  have r : (w g:ℝ)*j ≤ N.factorial := by exact_mod_cast pj
  have u := div_le_div_of_nonneg_right d (Nat.cast_nonneg N.factorial)
  rw [add_div] at u
  have b : (w g:ℝ)/N.factorial ≤ (j:ℝ)⁻¹ := by field_simp; exact r
  unfold hill
  linarith only [u,b]

theorem plateau_edge {x y : G} (hg : g ∈ shifts L A K) (m : L.mul g x y)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) :
    plateauWeight L A K x - plateauWeight L A K y ≤ (j:ℝ)⁻¹ := by
  have z := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) x).1
  have o := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) y).2
  rw [sub_le_comm]
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le o)
  intro b hb
  rw [sub_le_iff_le_add]
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le
  apply (hb.and (eventually_ge_atTop j)).mono
  intro n hn
  exact (sub_le_iff_le_add.mp (hill_edge h hK hg m pos run (N := n+1) (by omega))).trans
    (by linarith [hn.1])

theorem broad_lipschitz (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) (x : Window L A) :
    |delta σ (broad L A K) x| ≤ (j:ℝ)⁻¹ := by
  have s := broad_support h hK
  by_cases a : (σ.symm x).val ∈ L.power A 60
  · have m := ext _ a
    rw [Equiv.apply_symm_apply] at m
    have r := cancel_shift h (pad h hg.1 (by decide) (by decide)) x.property m
    exact abs_sub_le_iff.mpr ⟨plateau_edge h hK (shifts_inv h hg) r pos (run_inv h run),
      plateau_edge h hK hg m pos run⟩
  have q : broad L A K (σ.symm x) = 0 :=
    Classical.byContradiction fun nz => a (pad h (s _ nz) (by decide) (by decide))
  have p : broad L A K x = 0 := by
    by_contra nz
    exact a (back_active h (pad h hg.1 (by decide) (by decide)) ext
      (x := σ.symm x) (by rw [Equiv.apply_symm_apply]; exact pad h (s _ nz) (by decide) (by decide)))
  simp only [delta,p,q,sub_zero,abs_zero]
  positivity

end BGT.Local.Paths
end

-- EffectiveBGT/Probe
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def Probe (σ : Equiv.Perm (Window L A)) (c : ℝ) :=
  ∀ x, Supported 24 x → normSq (delta σ (L.kernel A *ᵥ x)) ≤ c^2 * normSq x

def restrict16 (x : Window L A → ℝ) (i : Window L A) : ℝ :=
  if i.val ∈ L.power A 16 then x i else 0

theorem restrict_norm (x : Window L A → ℝ) : normSq (restrict16 x) ≤ normSq x := by
  apply sum_le_sum
  intro i _
  simp only [restrict16]
  split <;> simp [sq_nonneg]

omit [Fintype (Window L A)] in
theorem restrict_support (x : Window L A → ℝ) : Supported 16 (restrict16 x) := by
  intro i hi
  by_contra b
  simp [restrict16,b] at hi

variable (h : L.Covered K A)
include h

theorem plateau_apply (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1)
    (x : Window L A → ℝ) :
    difference L A g *ᵥ x = -restrict16 (delta σ (weighted u *ᵥ restrict16 x)) := by
  funext i
  simp only [Pi.neg_apply,delta,restrict16]
  by_cases hi : i.val ∈ L.power A 16
  · have inv := back_active h (pad h hg (by decide) (by decide)) ext (x := σ.symm i)
      (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
    have q := ext (σ.symm i) inv
    rw [Equiv.apply_symm_apply] at q
    have r := cancel_shift h (pad h hg (by decide) (by decide)) i.property q
    have hi' := joined h (inverse_power h hg (by decide)) hi (by decide) r
    rw [if_pos hi,neg_sub]
    simp only [mulVec,dotProduct,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j.val ∈ L.power A 16
    · have e := edge_shift h (pad h hg (by decide) (by decide)) ext (σ.symm i) j
        (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
        (pad h hj (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at e
      simp only [weighted,of_apply,flat _ hi',flat i (pad h hi (by decide) (by decide)),
        flat j (pad h hj (by decide) (by decide)),one_mul,mul_one,difference,
        if_pos (And.intro hi hj),shifted_entry h ext i j hj,restrict16,if_pos hj,kernel,e,sub_mul]
    simp [difference,restrict16,hj]
  simp [mulVec,dotProduct,difference,hi]

theorem plateau (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1)
    (op : ∀ x, Supported 16 x →
      normSq (delta σ (weighted u *ᵥ x)) ≤ ((272*(unitCost K:ℝ))⁻¹)^2 * normSq x) :
    g ∈ shifts L A K := by
  refine ⟨hg,?_⟩
  intro x
  rw [plateau_apply h hg ext u flat]
  simp only [normSq,Pi.neg_apply,neg_sq]
  exact (restrict_norm _).trans ((op _ (restrict_support x)).trans
    (mul_le_mul_of_nonneg_left (restrict_norm x) (sq_nonneg _)))

omit h in
def PowerProbe (σ : Equiv.Perm (Window L A)) (c : ℝ) :=
  ∀ x, Supported 24 x → normSq (delta σ (L.kernel A ^ 32 *ᵥ x)) ≤ c^2 * normSq x

theorem probe_mul {v w : G} (hg : g ∈ L.power A 4)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : PowerProbe σ a) (q : PowerProbe τ b) : PowerProbe π (a+b) := by
  intro x sx
  have eq : delta π (L.kernel A ^ 32 *ᵥ x) = delta (σ*τ) (L.kernel A ^ 32 *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := pad h (power_supported h (m := 32) (by decide) sx i nz) (n := 56) (by decide) (by decide)
    have hi' := pad h hi (n := 60) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (pad h (joined h hg hi (by decide) t) (by decide) (by decide))))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (p _ sx) (q _ sx)

omit [Fintype (Window L A)] h in
theorem kernel_unweighted : weighted (L := L) (A := A) (fun _ => 1) = L.kernel A := by
  ext
  simp [weighted]

/-- Local interpolation only needs commutation on the original input. -/
theorem probe_half (ext : Extends g σ) {m : ℕ} (hm : 24+(m+m) ≤ 60)
    {x : Window L A → ℝ} (sx : Supported 24 x) {b : ℝ}
    (bd : normSq (delta σ (L.kernel A ^ (m+m) *ᵥ x)) ≤
      (2*b^(m+m))^2 * normSq x) :
    normSq (delta σ (L.kernel A ^ m *ᵥ x)) ≤ (2*b^m)^2 * normSq x := by
  let J := L.kernel A
  let z := delta σ x
  have comm (j : ℕ) (hj : 24+j ≤ 60) : delta σ (J ^ j *ᵥ x) = J ^ j *ᵥ z := by
    unfold z J
    rw [← delta_apply,← delta_apply,sub_mulVec,one_mulVec,sub_mulVec,one_mulVec,
        mulVec_sub,power_commute h ext hj sx]
  rw [comm _ hm] at bd
  rw [comm _ (by omega)]
  have tr : Jᵀ = J := by
    have e := (hermitian h (fun _ => 1)).eq
    simpa [kernel_unweighted,J,Matrix.conjTranspose_eq_transpose_of_trivial] using e
  have eq : normSq (J^m *ᵥ z) = z ⬝ᵥ (J^(m+m) *ᵥ z) := by
    rw [show normSq (J^m *ᵥ z) = (J^m *ᵥ z) ⬝ᵥ (J^m *ᵥ z) by simp [dotProduct,normSq,sq],
      dotProduct_mulVec,← mulVec_transpose,transpose_pow,tr,mulVec_mulVec,pow_add,dotProduct_comm]
  apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  refine (mul_le_mul (norm_delta σ x) bd (normSq_nonneg _)
    (mul_nonneg (by norm_num) (normSq_nonneg _))).trans_eq ?_
  rw [pow_add]
  ring

theorem interpolate (ext : Extends g σ) {c : ℝ} (hc : 0 ≤ c)
    (cost : c ≤ ((16*(cutoffD K:ℝ))⁻¹) ^ 32) (p : PowerProbe σ c) :
    Probe σ (8*(cutoffD K:ℝ))⁻¹ := by
  intro x sx
  let b := (16*(cutoffD K:ℝ))⁻¹
  have h32 : normSq (delta σ (L.kernel A ^ (16+16) *ᵥ x)) ≤
      (2*b^(16+16))^2 * normSq x := by
    apply (p x sx).trans
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
    exact pow_le_pow_left₀ hc (cost.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) _
  have h16 := probe_half h ext (m := 16) (by decide) sx h32
  have h8 := probe_half h ext (m := 8) (by decide) sx h16
  have h4 := probe_half h ext (m := 4) (by decide) sx h8
  have h2 := probe_half h ext (m := 2) (by decide) sx h4
  have h1 := probe_half h ext (m := 1) (by decide) sx h2
  rw [pow_one,pow_one] at h1
  apply h1.trans
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
  have hp := cutoffD_pos K
  apply pow_le_pow_left₀ (by unfold b; positivity)
  unfold b
  field_simp
  norm_num

theorem probe_detect (hK : 1 ≤ K.base) (ext : Extends g σ) {c : ℝ}
    (small : (param K:ℝ)*c^2 < 1) (probe : Probe σ c) : g ∈ L.power A 4 := by
  let u := fun _ : Window L A => (1:ℝ)
  let a := L.indicator A
  let f := weighted u *ᵥ a
  by_contra bad
  have disjoint : ∀ x, f x ≠ 0 → f (σ x) = 0 := by
    intro x hx
    by_contra hy
    have hx' := test_support h u hx
    exact bad (overlap h hx' (test_support h u hy) (ext x (pad h hx' (by decide) (by decide))))
  have lb : normSq f ≤ normSq (delta σ f) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => (delta σ f) i ^ 2)]
    apply sum_le_sum
    intro i _
    by_cases hi : f i = 0
    · rw [hi]; simp [sq_nonneg]
    simp [delta,disjoint i hi]
  have norm : normSq a = (A.card:ℝ) := by
    rw [← test_mass h]
    exact sum_congr rfl (fun i _ => by simp [a,indicator])
  have sa : Supported 24 a := by
    intro i hi
    have hi' : i.val ∈ A := by simpa [a,indicator] using hi
    exact pad h (letter hi' h) (by decide) (by decide)
  have bd : normSq (delta σ f) ≤ c^2 * A.card := by
    unfold f u
    rw [kernel_unweighted,← norm]
    exact probe a sa
  have lo := (test_lower h u (fun _ _ => rfl) hK).trans
    (mul_le_mul_of_nonneg_left (lb.trans bd) (Nat.cast_nonneg _))
  rw [← mul_assoc] at lo
  exact (not_lt_of_ge lo) (mul_lt_of_lt_one_left (card_pos h) small)

omit h [Fintype (Window L A)] in
theorem test_small (K : Budget) : (param K:ℝ) * ((272*(unitCost K:ℝ))⁻¹)^2 < 1 := by
  have hp := param_big K
  have b : 1 ≤ (branch K:ℝ) := by exact_mod_cast branch_pos K
  have p : 0 < (param K:ℝ) := by linarith
  have le : (param K:ℝ) ≤ 272*(unitCost K:ℝ) := by
    unfold unitCost
    push_cast
    have e : (param K:ℝ) ≤ (param K:ℝ)^4 := le_self_pow₀ (by linarith) (by decide)
    linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (param K:ℝ)^4)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ p le) 2) p.le)
  field_simp
  linarith

theorem probe_shift (hK : 1 ≤ K.base) (ext : Extends g σ) {c : ℝ}
    (hc : 0 ≤ c) (small : c ≤ (272*(unitCost K:ℝ))⁻¹) (probe : Probe σ c) : g ∈ shifts L A K := by
  have tiny : (param K:ℝ) * c^2 < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc small _) (by positivity)) (test_small K)
  apply plateau h (probe_detect h hK ext tiny probe) ext (fun _ => 1) (by intros; rfl)
  intro x sx
  rw [kernel_unweighted]
  exact (probe x (fun i z => pad h (sx i z) (by decide) (by decide))).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc small _) (normSq_nonneg x))
end BGT.Local.Paths
end

-- EffectiveBGT/KernelCell
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

theorem triangle {x y z : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (x-y) ≤ a^2*c) (q : normSq (y-z) ≤ b^2*c) :
    normSq (x-z) ≤ (a+b)^2*c := by
  simpa only [sub_add_sub_cancel] using normSq_add ha hb hc p q

theorem normSq_comm (x y : ι → ℝ) : normSq (x-y) = normSq (y-x) := by
  unfold normSq
  exact sum_congr rfl fun i _ => sub_sq_comm _ _

variable [DecidableEq ι]

theorem shift_norm (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (shift σ *ᵥ x) = normSq x := by
  simp only [normSq,shift_apply]
  exact Equiv.sum_comp σ.symm (fun i => x i ^ 2)

theorem shift_mass (σ : Equiv.Perm ι) (J : Matrix ι ι ℝ) :
    mass (shift σ * J) = mass J := by
  have e (i j : ι) : (shift σ * J) i j = J (σ.symm i) j :=
    shift_apply σ (fun k => J k j) i
  simp only [mass,e]
  exact Equiv.sum_comp σ.symm (fun i => ∑ j, J i j ^ 2)

/-- Use the column and row spaces of the same low-rank approximation.
Only the left-hand residual requires commutation on the input. -/
theorem truncate_shift {J N : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (res : OpSq (J-N) (t^2)) (σ : Equiv.Perm ι) (x : ι → ℝ)
    (comm : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x) :
    let P := projection (isHermitian_mul_conjTranspose_self N) 0
    let Q := projection (isHermitian_conjTranspose_mul_self N) 0
    let M := shift σ * J
    normSq (M *ᵥ x - (P*M*Q) *ᵥ x) ≤ (t+t)^2 * normSq x := by
  have h := isHermitian_mul_conjTranspose_self N
  have g := isHermitian_conjTranspose_mul_self N
  let P := projection h 0
  let Q := projection g 0
  let M := shift σ * J
  apply triangle (y := P *ᵥ M *ᵥ x) ht ht (normSq_nonneg x)
  · have e := ((complement_contract h 0).mul res (sq_nonneg _)) (shift σ *ᵥ x)
    rw [shift_norm,Matrix.mul_sub,gram_left,sub_zero,← mulVec_mulVec,← comm,
      sub_mulVec,one_mulVec,mulVec_mulVec x,one_pow,one_mul] at e
    exact e
  · have e := res.mul (complement_contract g 0) (sq_nonneg _)
    rw [sub_mul,gram_right N g rfl,sub_zero,one_pow,mul_one] at e
    have eq : P *ᵥ M *ᵥ x - (P*M*Q) *ᵥ x =
        P *ᵥ shift σ *ᵥ (J*(1-Q)) *ᵥ x := by
      simp only [M,← mulVec_mulVec,sub_mulVec,one_mulVec,mulVec_sub]
    rw [eq]
    have b := projection_contract h 0 (shift σ *ᵥ (J*(1-Q)) *ᵥ x)
    rw [one_pow,one_mul,shift_norm] at b
    exact b.trans (e x)

theorem close_shifts {J N : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (res : OpSq (J-N) (t^2)) (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (cs : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x)
    (ct : shift τ *ᵥ J *ᵥ x = J *ᵥ shift τ *ᵥ x)
    (bd : let P := projection (isHermitian_mul_conjTranspose_self N) 0
          let Q := projection (isHermitian_conjTranspose_mul_self N) 0
          OpSq (P*(shift σ*J)*Q - P*(shift τ*J)*Q) (t^2)) :
    normSq (shift σ *ᵥ J *ᵥ x - shift τ *ᵥ J *ᵥ x) ≤ (5*t)^2 * normSq x := by
  have a := truncate_shift ht res σ x cs
  have b := truncate_shift ht res τ x ct
  have m := bd x
  rw [sub_mulVec] at m
  have p := triangle (by positivity) ht (normSq_nonneg x) a m
  dsimp only at b
  rw [normSq_comm] at b
  rw [mulVec_mulVec,mulVec_mulVec,show 5*t = t+t+t+(t+t) by ring]
  exact triangle (by positivity) (by positivity) (normSq_nonneg x) p b

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

theorem stages_commute {s : G} (hs : s ∈ A) (ext : Extends s σ)
    (x : Window L A → ℝ) (sx : Supported 25 x) :
    shift σ *ᵥ stages L A 16 *ᵥ x =
      stages L A 16 *ᵥ shift σ *ᵥ x := by
  have sy : Supported 26 (shift σ *ᵥ x) := by
    intro i nz
    rw [shift_apply] at nz
    have q := sx _ nz
    have a := ext _ (pad h q (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at a
    exact joined h (letter hs h) q (by decide) a
  have q : Supported 26 x := fun i nz => pad h (sx i nz) (by decide) (by decide)
  rw [stages_exact h (by decide) q,stages_exact h (by decide) sy]
  exact power_commute h ext (by decide) sx

theorem translated_cell {s t : G} {τ π : Equiv.Perm (Window L A)}
    (et : Extends t τ) (es : Extends s σ) (ht : t ∈ A)
    (m : L.mul s (L.inv t) g) (eg : Extends g π)
    {c : ℝ} (close : ∀ y, Supported 25 y →
      normSq (shift σ *ᵥ L.kernel A ^ 32 *ᵥ y - shift τ *ᵥ L.kernel A ^ 32 *ᵥ y) ≤ c * normSq y)
    (x : Window L A → ℝ) (sx : Supported 24 x) :
    normSq (delta π (L.kernel A ^ 32 *ᵥ x)) ≤ c * normSq x := by
  let y := shift τ.symm *ᵥ x
  have ty : shift τ *ᵥ y = x := by funext i; simp [y,shift_apply]
  have sy : Supported 25 y := by
    intro i nz
    have b := sx (τ i) (by simpa [y,shift_apply] using nz)
    have t12 := pad h (letter ht h) (n := 12) (by decide) (by decide)
    have q := cancel_shift h t12 (τ i).property (et i (back_active h t12 et (pad h b (by decide) (by decide))))
    exact pad h (joined h (letter (h.1.2 t ht) h) b (by decide) q) (by decide) (by decide)
  have kt : shift τ *ᵥ L.kernel A ^ 32 *ᵥ y = L.kernel A ^ 32 *ᵥ x := by
    rw [power_commute h et (by decide) sy,ty]
  have ks : shift σ *ᵥ L.kernel A ^ 32 *ᵥ y = shift π *ᵥ L.kernel A ^ 32 *ᵥ x := by
    have e : delta σ (L.kernel A ^ 32 *ᵥ y) = delta (π*τ) (L.kernel A ^ 32 *ᵥ y) := by
      apply delta_congr
      intro i nz
      have hi := power_supported h (m := 32) (by decide) sy i nz
      have t1 := letter ht h
      have ti := et i (pad h hi (by decide) (by decide))
      have pti := joined h t1 hi (by decide) ti
      have sgi := es i (pad h hi (by decide) (by decide))
      have undo := cancel_shift h (pad h t1 (by decide) (by decide)) (τ i).property ti
      exact Subtype.ext (L.assoc m undo (eg (τ i) (pad h pti (by decide) (by decide))) sgi).symm
    rw [← delta_apply,← delta_apply,sub_mulVec,sub_mulVec] at e
    rw [sub_right_inj.mp e,← kt]
    funext i
    simp only [shift_apply]
    rfl
  have b := close y sy
  rw [ks,kt,normSq_comm] at b
  rw [← delta_apply,sub_mulVec,one_mulVec]
  simpa only [y,shift_norm] using b

/-- All the ratios in a single large cell have small displacement on
J³² applied to inputs supported on A²⁴, including both cutoff weights. -/
theorem kernel_cell (hK : 1 ≤ K.base) {D : ℕ} (hd : 0 < D) :
    ∃ F ⊆ A, A.card ≤ cellCount (stageMass K) (branch K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        ∀ π : Equiv.Perm (Window L A), Extends g π →
        ∀ x, Supported 24 x →
          normSq (delta π (L.kernel A ^ 32 *ᵥ x)) ≤ (5*(precision (branch K) D:ℝ)⁻¹)^2 * normSq x := by
  have ex (s : G) (hs : s ∈ A) := extend_shift h
    (pad h (letter hs h) (n := 12) (by decide) (by decide))
  choose! σ ext using ex
  let J := stages L A 16
  obtain ⟨N,r,a⟩ := stages_rank h hK hd (le_refl 16)
  obtain ⟨F,sub,size,close⟩ := spectral_cell (stageMass_pos K) (branch_pos K) hd N r A ⟨_,h.1.1⟩
    (fun s => shift (σ s) * J) (fun s => (shift_mass _ _).le.trans (stages_mass h hK 15))
  refine ⟨F,sub,size,?_⟩
  intro s hs t ht v m π ep
  apply translated_cell h (ext t (sub ht)) (ext s (sub hs)) (sub ht) m ep
  intro y sy
  have q : Supported 26 y := fun i nz => pad h (sy i nz) (by decide) (by decide)
  rw [show 32 = 2*16 from rfl,← stages_exact h (le_refl 16) q]
  exact close_shifts (by positivity) a _ _ y (stages_commute h (sub hs) (ext s (sub hs)) y sy)
    (stages_commute h (sub ht) (ext t (sub ht)) y sy) (close s hs t ht)

end BGT.Local.Paths
end

-- EffectiveBGT/Runs
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} {S : Set G}

theorem product_val {w : List G} {z : G} (p : L.Product w z) : L.val w = z := by
  induction w generalizing z with
  | nil => exact (p.nil L).symm
  | cons a w ih =>
    obtain ⟨b,c,hb,hc,m⟩ := p.cut L [a] w rfl
    rw [hb.single L,← ih hc] at m
    exact L.total_eq m

variable (h : L.Covered K A)
include h

theorem total_mul {x y : G} {i j : ℕ} (hx : x ∈ L.power A i)
    (hy : y ∈ L.power A j) (len : i+j ≤ 200) : L.mul x y (L.total x y) := by
  obtain ⟨z,_,p⟩ := join h hx hy len
  rwa [L.total_eq p]

/-- A bound for the right fold on short words supplies all interval
products and all their splits, regardless of the number of letters. -/
theorem controlled_product {n : ℕ}
    (small : ∀ w : List G, w.length ≤ n → (∀ a ∈ w, a ∈ S) → L.val w ∈ L.power A 4)
    {w : List G} (len : w.length ≤ n) (mem : ∀ a ∈ w, a ∈ S) :
    L.Product w (L.val w) := by
  have split (b c : List G) (l : b.length+c.length ≤ n)
      (mb : ∀ a ∈ b, a ∈ S) (mc : ∀ a ∈ c, a ∈ S) :
      L.mul (L.val b) (L.val c) (L.val (b++c)) := by
    induction b with
    | nil => exact L.left _
    | cons x b ih =>
      rw [List.length_cons] at l
      have mx := mb x (by simp)
      have mt := fun a (ha : a ∈ b) => mb a (by simp [ha])
      have hx := small [x] (by simp; omega) (by simpa using mx)
      rw [show L.val [x] = x from L.total_eq (L.right _)] at hx
      have hb := small b (by omega) mt
      have hc := small c (by omega) mc
      have xb := total_mul h hx hb (by decide)
      have hxb := small (x::b) (by simp; omega) mb
      have hbc := small (b++c) (by rw [List.length_append]; omega)
        (fun a ha => (List.mem_append.mp ha).elim (mt a) (mc a))
      have q := total_mul h hxb hc (by decide)
      have r := total_mul h hx hbc (by decide)
      have e := L.assoc xb (ih (by omega) mt) q r
      rw [e] at q
      exact q
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right _),rfl,?_⟩
  intro a b c d eq
  subst w
  simp only [List.length_append] at len
  exact split b c (by omega) (fun x hx => mem x (by simp [hx]))
    (fun x hx => mem x (by simp [hx]))

theorem run_of_values {g : G} {j : ℕ} (small : S ⊆ L.power A 4)
    (p : ∀ i, 1 ≤ i → i ≤ j → L.val (List.replicate i g) ∈ S) :
    Run L S g j := by
  intro i hi le
  refine ⟨_,p i hi le,controlled_product h (S := {g}) (n := j) ?_ (by simpa) ?_⟩
  · intro w len mem
    by_cases hw : w = []
    · subst w
      exact identity_mem h 4 (by decide) (by decide)
    have e : w = List.replicate w.length g := by
      apply List.ext_getElem
      · simp
      intro k hk _
      simpa using mem w[k] (List.getElem_mem hk)
    rw [e]
    exact small (p _ (List.length_pos_of_ne_nil hw) len)
  · intro a ha
    exact (List.mem_replicate.mp ha).2

variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def Monitored (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (g : G) (j : ℕ) :=
  Run L (shifts L A K) g j ∧
  ∀ i ≤ j, ∃ z, L.Product (List.replicate i g) z ∧ ∃ τ : Equiv.Perm (Window L A),
    Extends z τ ∧ Probe τ (8*(cutoffD K:ℝ))⁻¹

/-- Each prefix is tested on the high power and then interpolated. -/
theorem probe_run (hK : 1 ≤ K.base) (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {c : ℝ} (hc : 0 ≤ c) (p : PowerProbe σ c)
    {j : ℕ} (cost : (j:ℝ)*c ≤ ((16*(cutoffD K:ℝ))⁻¹)^32) : Monitored L A K g j := by
  have sm : (8*(cutoffD K:ℝ))⁻¹ ≤ (272*(unitCost K:ℝ))⁻¹ :=
    inv_anti₀ (by have := unit_pos K; positivity)
      (by rw [cutoffD,Nat.cast_mul]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (unitCost K)])
  have aux (i : ℕ) (le : i ≤ j) :
      have z := L.val (List.replicate i g)
      z ∈ shifts L A K ∧ ∃ τ : Equiv.Perm (Window L A), Extends z τ ∧ PowerProbe τ (i*c) := by
    induction i with
    | zero =>
      have e : Extends (L.e) (1 : Equiv.Perm (Window L A)) := fun _ _ => L.left _
      have b : PowerProbe (1 : Equiv.Perm (Window L A)) (0*c) := by
        intro x _
        simp [normSq,delta,pull_end]
      simp only [List.replicate_zero,Nat.cast_zero]
      exact ⟨probe_shift h hK e (by positivity) sm (interpolate h e (by positivity) (by rw [zero_mul]; positivity) b),1,e,b⟩
    | succ i ih =>
      obtain ⟨hz,τ,et,q⟩ := ih (by omega)
      have m := total_mul h hg hz.1 (by decide)
      have sy := joined h hg hz.1 (by decide) m
      obtain ⟨π,ep⟩ := extend_shift h (pad h sy (n := 12) (by decide) (by decide))
      have r := probe_mul h hz.1 ext et ep m hc
        (by positivity) p q
      rw [show c+(i:ℝ)*c = (↑(i+1:ℕ):ℝ)*c by push_cast; ring] at r
      have b : (↑(i+1:ℕ):ℝ)*c ≤ ((16*(cutoffD K:ℝ))⁻¹)^32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hc).trans cost
      rw [List.replicate_succ]
      exact ⟨probe_shift h hK ep (by positivity) sm (interpolate h ep (by positivity) b r),π,ep,r⟩
  have mem (i : ℕ) (hi : i ≤ j) := (aux i hi).1
  refine ⟨run_of_values h (fun _ hz => hz.1) (fun i _ le => mem i le),?_⟩
  intro i hi
  obtain ⟨_,τ,et,q⟩ := aux i hi
  refine ⟨_,controlled_product h (S := {g}) (n := i) ?_ (by simp) ?_,τ,et,
    interpolate h et (by positivity)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hc).trans cost) q⟩
  · intro w len all
    rw [show w = List.replicate w.length g from by
      apply List.ext_getElem
      · simp
      intro k hk _
      simpa using all w[k] (List.getElem_mem hk)]
    exact (mem _ (len.trans hi)).1
  · intro x hx
    exact (List.mem_replicate.mp hx).2

theorem cell_runs (hK : 1 ≤ K.base) {D j : ℕ} (hd : 0 < D)
    (cost : (j:ℝ)*(5*(precision (branch K) D:ℝ)⁻¹) ≤ ((16*(cutoffD K:ℝ))⁻¹)^32) :
    ∃ F ⊆ A, A.card ≤ cellCount (stageMass K) (branch K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        Monitored L A K g j := by
  obtain ⟨F,sub,size,close⟩ := kernel_cell h hK hd
  refine ⟨F,sub,size,?_⟩
  intro s hs t ht v m
  have hv := pad h (joined h (letter (sub hs) h) (letter (h.1.2 t (sub ht)) h)
    (by decide) m) (n := 4) (by decide) (by decide)
  obtain ⟨τ,et⟩ := extend_shift h (pad h hv (n := 12) (by decide) (by decide))
  have b := close s hs t ht v m
  exact probe_run h hK hv et (by positivity) (b τ et) cost

end BGT.Local.Paths
end

-- EffectiveBGT/Second
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)

def second (t : ℝ) := projection (hermitian h (broad L A K)) t

variable (hK : 1 ≤ K.base) {t : ℝ} (lo : ((cutoffD K:ℝ))⁻¹ ≤ t) (hi : t ≤ 2*((cutoffD K:ℝ))⁻¹)
include h hK

theorem broad_change (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) :
    normSq (delta σ (broad L A K)) ≤ ((spread K:ℝ)^2*((j:ℝ)⁻¹)^2) * A.card :=
  (norm_control h hK (i := 23) (by decide) (broad_size K) σ (delta_patch (broad_support h hK)) (broad_lipschitz h hK hg ext pos run)).trans_eq (by ring)

include lo

theorem second_support (x : Window L A → ℝ) : Supported 36 (second h t *ᵥ x) :=
  projection_support h (fun i z => pad h (broad_support h hK i z) (by decide) (by decide)) (lt_of_lt_of_le
    (inv_pos.mpr (Nat.cast_pos.mpr (cutoffD_pos K))) lo) x

include hi in
theorem second_detect (hg : g ∈ L.power A 12)
    (b : gauge (second h t) g ≤ 200 * scale K) : g ∈ shifts L A K := by
  let u := broad L A K
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := fun i => plateau_mem i.val
  have ht := le_trans (by positivity : 0 ≤ ((cutoffD K:ℝ))⁻¹) lo
  obtain ⟨τ,ext⟩ := extend_shift h hg
  have op := (lower_displacement (hermitian h u) ht (sq_nonneg _)
    (weighted_contract h hu) (gauge_op ext b)).mono
    (test_cost K ht hi)
  have flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1 := broad_one h
  have sm := detect hK h u (fun i a => flat i (pad h a (by decide) (by decide))) ext
    (test_small K) op
  exact plateau h sm ext u flat (fun x _ => op_delta.mp op x)

omit h hK lo in
theorem delta_iteration {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (x : ι → ℝ)
    {c : ℝ} (bd : ∀ i, |delta π x i| ≤ c) (n : ℕ) (i : ι) :
    |delta (π^n) x i| ≤ n*c := by
  induction n generalizing i with
  | zero => simp [delta,pull_end]
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm]
    have e : delta (π*π^n) x i = delta π x i + delta (π^n) x (π.symm i) := by
      change x i - x ((π^n).symm (π.symm i)) = x i - x (π.symm i) + (x (π.symm i) - _)
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (bd i) (ih _))

theorem dense_step {j : ℕ} (hj : 0 < j) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (r : Monitored L A K g (extra K * j))
    (i : ℕ) (hi : 1 ≤ i) (le : i ≤ j) :
    OpSq ((1-shift (σ^i))*second h t) (1/8) := by
  let u := broad L A K
  have hp := extra_pos K
  have cp := cutoffD_pos K
  have il : i ≤ extra K*j := le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨z,p,τ,et,probe⟩ := r.2 i il
  obtain ⟨v,hv,pv⟩ := r.1 i hi il
  rw [p.unique L pv] at et
  have eq (b : Window L A → ℝ) (sb : Supported 36 b) : delta (σ^i) b = delta τ b := by
    apply delta_congr
    intro x nz
    have rs : Run L (L.power A 4) g i := by
      intro a ha la
      obtain ⟨w,hw,q⟩ := r.1 a ha (la.trans il)
      exact ⟨w,hw.1,q⟩
    exact Subtype.ext (L.unique (power_action h hg.1 ext pv rs _ (sb x nz))
      (et _ (pad h (sb x nz) (by decide) (by decide))))
  have su : Supported 24 u := broad_support h hK
  have du : normSq (delta τ u) ≤ (spread K:ℝ)^2 * (((extra K:ℝ))⁻¹)^2 * A.card := by
    rw [mul_right_comm,← eq u (fun x nz => pad h (su x nz) (by decide) (by decide))]
    apply norm_control h hK (i := 23) (by decide) (broad_size K) _ (delta_patch su)
    intro x
    have q := broad_lipschitz h hK hg ext (show 0 < extra K*j by positivity) r.1
    apply (delta_iteration σ u q i x).trans
    rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_right_comm]
    have a : (i:ℝ) * (j:ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one (by positivity)]; exact_mod_cast le
    exact mul_le_of_le_one_left (by positivity) a
  have op := weighted_delta h su (fun x => plateau_mem x.val) (sq_nonneg _) (by positivity) du probe
  have lift := (lift_displacement (hermitian h u) (by positivity) lo (by positivity) op).mono
    (dense_cost K)
  rw [op_delta]
  intro x
  rw [eq _ (second_support h hK lo x)]
  exact op_delta.mp lift x

theorem second_sharp_aux {j : ℕ} (hj : 0 < j)
    (ext : Extends g σ)
    (steps : ∀ i ≤ j, OpSq ((1-shift (σ^i))*second h t) (1/8))
    (leak : OpSq ((1-second h t)*shift σ*second h t)
      ((4*(H K:ℝ)*((cutoffD K:ℝ))^3)^2 *((spread K:ℝ)^2*((j:ℝ)⁻¹)^2))) :
    gauge (second h t) g ≤ ((testLength K:ℝ)/j)*scale K := by
  let P := second h t
  have supp := second_support h hK lo
  have hp := scale_pos K
  apply gauge_of_op h supp ext (by positivity)
  rw [op_delta]
  intro x
  have av := compression_average P (projection_laws _ _).1 σ j le_rfl steps leak x
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  rw [← mul_assoc ((j:ℝ)^2)]
  refine av.trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg x))
  exact sharp_cost K (Nat.cast_pos.mpr hj)

end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

structure Model (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    extends Tests L A K where
  P : Matrix (Window L A) (Window L A) ℝ
  support : ∀ x, Supported 36 (P *ᵥ x)
  contract : OpSq P (1^2)
  formula : ∀ g, gauge P g = q g * scale K

/-- The second projection gives one normalized length at all scales.
Neither an abstract trace nor a power-increment hypothesis is required. -/
theorem model_exists_monitored (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    ∃ M : Model L A K, ∀ {g j}, 0 < j → Monitored L A K g (extra K*j) →
      M.q g ≤ (testLength K:ℝ)/j := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let u := broad L A K
  obtain ⟨t,lo,hi,_,_,leak⟩ := operator_leakage hK h u
    (fun i => plateau_mem i.val) (broad_support h hK) (cutoffD K) (cutoffD_pos K)
  let P := second h t
  let q := fun g => gauge P g / scale K
  have hp := scale_pos K
  have supp := second_support h hK lo
  have enter (x : G) (hx : x ∈ L.power A 12) (b : q x ≤ 200) : x ∈ shifts L A K :=
    second_detect h hK lo hi hx ((div_le_iff₀ hp).mp b)
  have apply_run (g : G) (j : ℕ) (hj : 0 < j) (hg : g ∈ shifts L A K)
      (run : Run L (shifts L A K) g j)
      (steps : ∀ σ : Equiv.Perm (Window L A), Extends g σ →
        ∀ i ≤ j, OpSq ((1-shift (σ^i))*P) (1/8)) : q g ≤ (testLength K:ℝ)/j := by
    obtain ⟨σ,ext,bd⟩ := leak g (pad h hg.1 (by decide) (by decide))
    apply (div_le_iff₀ hp).mpr
    apply second_sharp_aux h hK lo hj ext (steps σ ext)
    · have e : (∑ i, (u i - u (σ i))^2) = normSq (delta σ u) := by
        unfold normSq
        rw [← Equiv.sum_comp σ (fun i => delta σ u i ^ 2)]
        exact sum_congr rfl fun i _ => by simp [delta,sub_sq_comm]
      rw [e] at bd
      have hn := card_pos h
      refine bd.mono (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have c := broad_change h hK hg ext hj run
      exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans_eq
        (by field_simp)
  have monitor {g : G} {j : ℕ} (hj : 0 < j) (mon : Monitored L A K g (extra K*j)) :
      q g ≤ (testLength K:ℝ)/j := by
    have pk := extra_pos K
    have jl : j ≤ extra K*j := Nat.le_mul_of_pos_left _ (by positivity)
    have run : Run L (shifts L A K) g j := fun i pi li => mon.1 i pi (li.trans jl)
    obtain ⟨z,hz,p⟩ := run 1 le_rfl hj
    have hg : g ∈ shifts L A K := p.single L ▸ hz
    apply apply_run g j hj hg run
    intro σ ext i li
    by_cases e : i = 0
    · subst i; rw [op_delta]; intro x; simp [normSq,delta,pull_end]; positivity
    exact dense_step h hK lo hj hg ext mon i (by omega) li
  refine ⟨⟨⟨q,fun g => div_nonneg (gauge_nonneg P g) hp.le,?_,?_,?_,?_,?_,?_⟩,
    P,supp,projection_contract _ _,fun _ => (div_mul_cancel₀ _ hp.ne').symm⟩,fun {_ _} hj mon => monitor hj mon⟩
  · unfold q
    rw [gauge_zero h supp,zero_div]
  · intro g hg
    unfold q
    rw [gauge_inv h supp hg]
  · intro x y z hx hy m
    unfold q
    rw [← add_div]
    exact div_le_div_of_nonneg_right (gauge_add h supp hx hy m) hp.le
  · exact fun hg b => (enter _ hg b).1
  · intro g j hj r
    have run : Run L (shifts L A K) g j := by
      intro i pi li
      obtain ⟨z,⟨hz,b⟩,p⟩ := r i pi li
      exact ⟨z,enter z (pad h hz (by decide) (by decide)) (b.trans (by norm_num)),p⟩
    obtain ⟨z,hz,p⟩ := run 1 le_rfl hj
    have hg : g ∈ shifts L A K := p.single L ▸ hz
    apply apply_run g j hj hg run
    intro σ ext i le
    rw [op_delta]
    intro x
    by_cases e : i = 0
    · subst i; simp [normSq,delta,pull_end]; positivity
    have pos : 1 ≤ i := by omega
    obtain ⟨z,hz,prod⟩ := run i pos le
    obtain ⟨τ,et⟩ := extend_shift h (pad h hz.1 (n := 12) (by decide) (by decide))
    have rs : Run L (L.power A 4) g i := by
      intro k hk lk
      obtain ⟨a,ha,pa⟩ := run k hk (lk.trans le)
      exact ⟨a,ha.1,pa⟩
    have eq : delta (σ^i) (P *ᵥ x) = delta τ (P *ᵥ x) := by
      apply delta_congr
      intro y nz
      have hy := supp x y nz
      exact Subtype.ext (L.unique (power_action h hg.1 ext prod rs y hy)
        (et y (pad h hy (by decide) (by decide))))
    rw [eq]
    obtain ⟨v,⟨_,b⟩,pv⟩ := r i pos le
    have bv := (div_le_iff₀ hp).mp b
    rw [← prod.unique L pv] at bv
    exact op_delta.mp ((gauge_op et bv).mono (run_small K)) x
  · intro n hn
    let j := testLength K * n
    have hj : 0 < j := Nat.mul_pos (testLength_pos K) hn
    obtain ⟨F,sub,size,r⟩ := cell_runs h hK (resolution_spec K n).1 (resolution_cost K n)
    refine ⟨F,sub,size,?_⟩
    intro s hs b hb g m
    have mon : Monitored L A K g (extra K*j) := r s hs b hb _ m
    refine (monitor hj mon).trans_eq ?_
    have := testLength_pos K
    unfold j
    rw [Nat.cast_mul]
    field_simp

theorem monitored_model (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    ∃ M : Model L A K, ∀ {g : G} {n : ℕ}, 0 < n →
      Monitored L A K g (extra K * (testLength K * n)) → M.q g ≤ (n:ℝ)⁻¹ := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M, hm⟩ := model_exists_monitored hK h
  refine ⟨M, fun {g n} hn mon => ?_⟩
  have hj : 0 < testLength K * n := Nat.mul_pos (testLength_pos K) hn
  refine (hm hj mon).trans_eq ?_
  have := testLength_pos K
  rw [Nat.cast_mul]
  field_simp

theorem model_exists (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    Nonempty (Model L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M,_⟩ := model_exists_monitored hK h
  exact ⟨M⟩

theorem tests_exist (hK : 1 ≤ K.base) (h : L.Covered K A) :
    Nonempty (Tests L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M⟩ := model_exists hK h
  exact ⟨M.toTests⟩

end BGT.Local.Paths
end

-- EffectiveBGT/PowerTests
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

def conjugate (L : Local G) (u x : G) := L.total (L.total u x) (L.inv u)

variable (h : L.Covered K A)
include h

theorem near_assoc {a b c : G} (ha : a ∈ L.power A 4) (hb : b ∈ L.power A 4)
    (hc : c ∈ L.power A 4) :
    L.total (L.total a b) c = L.total a (L.total b c) := by
  have p := total_mul h ha hb (by decide)
  have r := total_mul h hb hc (by decide)
  exact L.assoc p r (total_mul h (joined h ha hb (by decide) p) hc (by decide))
    (total_mul h ha (joined h hb hc (by decide) r) (by decide))

theorem undo_total {a b : G} (ha : a ∈ L.power A 4) (hb : b ∈ L.power A 4) :
    L.total (L.total b (L.inv a)) a = b := by
  rw [near_assoc h hb (inverse_power h ha (by decide)) ha,L.total_eq (L.leftInv _),
    L.total_eq (L.right _)]

namespace Tests

variable (T : Tests L A K)
def ball (r : ℝ) : Set G := {x | x ∈ L.power A 4 ∧ T.q x ≤ r}

omit h in
theorem ball_mono {a b : ℝ} (le : a ≤ b) : T.ball a ⊆ T.ball b :=
  fun _ e => ⟨e.1,e.2.trans le⟩

theorem unit {r : ℝ} (hr : 0 ≤ r) : L.e ∈ T.ball r :=
  ⟨identity_mem h 4 (by decide) (by decide),T.zero.le.trans hr⟩

theorem inverse {r : ℝ} {a : G} (ha : a ∈ T.ball r) : L.inv a ∈ T.ball r :=
  ⟨inverse_power h ha.1 (by decide),(T.inv (pad h ha.1 (by decide) (by decide))).le.trans ha.2⟩

theorem symm {r : ℝ} (hr : 0 ≤ r) : L.Symmetric (T.ball r) :=
  ⟨T.unit h hr,fun _ ha => T.inverse h ha⟩

theorem binary {r s : ℝ} {a b : G} (ha : a ∈ T.ball r) (hb : b ∈ T.ball s)
    (budget : r+s ≤ 200) : L.total a b ∈ T.ball (r+s) := by
  have m := total_mul h ha.1 hb.1 (by decide)
  have bd := (T.add (pad h ha.1 (by decide) (by decide))
    (pad h hb.1 (by decide) (by decide)) m).trans (add_le_add ha.2 hb.2)
  exact ⟨T.detect (pad h (joined h ha.1 hb.1 (by decide) m) (by decide) (by decide))
    (bd.trans budget),bd⟩

theorem fold {r : ℝ} (hr : 0 ≤ r) (w : List G) (mem : ∀ a ∈ w, a ∈ T.ball r)
    (budget : (w.length:ℝ)*r ≤ 200) :
    L.val w ∈ T.ball (w.length*r) := by
  induction w with
  | nil => simpa [val] using T.unit h (r := 0) le_rfl
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm] at budget ⊢
    exact T.binary h (mem a (by simp)) (ih (fun x hx => mem x (by simp [hx]))
      (by linarith)) budget

theorem product {r : ℝ} (hr : 0 ≤ r) (w : List G) (mem : ∀ a ∈ w, a ∈ T.ball r)
    (budget : (w.length:ℝ)*r ≤ 200) :
    L.Product w (L.val w) ∧ L.val w ∈ T.ball (w.length*r) := by
  refine ⟨controlled_product h (S := T.ball r) ?_ le_rfl mem,T.fold h hr w mem budget⟩
  intro u l m
  exact (T.fold h hr u m ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) hr).trans budget)).1

theorem domain {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (budget : (n:ℝ)*r ≤ 200) :
    L.Domain (T.ball r) n ∧ L.power (T.ball r) n ⊆ T.ball (n*r) := by
  constructor
  · rintro w ⟨l,m⟩
    exact ⟨_,(T.product h hr w m (by rwa [l])).1⟩
  · rintro a ⟨w,⟨l,m⟩,p⟩
    rw [← product_val p,← l]
    exact T.fold h hr w m (by rwa [l])

theorem power_ball {r : ℝ} {a : G} (ha : a ∈ T.ball r)
    {i : ℕ} (budget : (i:ℝ)*r ≤ 200) :
    L.val (List.replicate i a) ∈ T.ball (i*r) := by
  simpa only [List.length_replicate] using T.fold h ((T.nonneg a).trans ha.2)
    (List.replicate i a) (fun b hb => (List.mem_replicate.mp hb).2.symm ▸ ha)
    (by simpa)

theorem power_test {g : G} (p : Run L (L.power (T.ball 1) 100) g (testLength K)) :
    g ∈ T.ball 1 := by
  have pos := testLength_pos K
  have sub : L.power (T.ball 1) 100 ⊆ T.ball 100 := by
    simpa using (T.domain h (r := 1) (n := 100) zero_le_one (by norm_num)).2
  have run : Run L (T.ball 100) g (testLength K) := by
    intro i hi le
    obtain ⟨a,ha,e⟩ := p i hi le
    exact ⟨a,sub ha,e⟩
  obtain ⟨a,ha,e⟩ := run 1 le_rfl pos
  exact ⟨e.single L ▸ ha.1,(T.sharp pos run).trans_eq (div_self (by positivity))⟩

theorem conj_bound {u x : G} (hu : u ∈ T.ball 4) (hx : x ∈ T.ball 4) :
    conjugate L u x ∈ T.ball 12 :=
  T.ball_mono (by norm_num : (4:ℝ)+4+4 ≤ 12)
    (T.binary h (T.binary h hu hx (by norm_num)) (T.inverse h hu) (by norm_num))

theorem conjugate_power {u x : G} (hu : u ∈ T.ball 4) (hx : x ∈ T.ball 4)
    {i : ℕ} (powers : ∀ n ≤ i, L.val (List.replicate n x) ∈ T.ball 4) :
    L.val (List.replicate i (conjugate L u x)) =
      conjugate L u (L.val (List.replicate i x)) := by
  induction i with
  | zero =>
    change L.e = L.total (L.total u L.e) (L.inv u)
    rw [L.total_eq (L.right _),L.total_eq (L.rightInv _)]
  | succ i ih =>
    let y := L.val (List.replicate i x)
    have hy : y ∈ T.ball 4 := powers i (by omega)
    have nux := (T.binary h hu hx (by norm_num)).1
    have nuy := (T.binary h hu hy (by norm_num)).1
    have nc := (T.conj_bound h hu hx).1
    have nv := (T.inverse h hu).1
    rw [List.replicate_succ,List.replicate_succ]
    change L.total _ (L.val (List.replicate i (conjugate L u x))) =
      conjugate L u (L.total x y)
    rw [ih (fun n hn => powers n (by omega))]
    change L.total (conjugate L u x) (L.total (L.total u y) (L.inv u)) = _
    rw [← near_assoc h nc nuy nv,← near_assoc h nc hu.1 hy.1]
    unfold conjugate
    rw [undo_total h hu.1 nux,near_assoc h hu.1 hx.1 hy.1]

theorem conjugate_test {u x : G} (hu : u ∈ T.ball 4) {j : ℕ} (hj : 0 < j)
    (run : Run L (T.ball 4) x j) :
    conjugate L u x ∈ T.ball ((testLength K:ℝ)/j) := by
  have powers (i : ℕ) (hi : i ≤ j) : L.val (List.replicate i x) ∈ T.ball 4 := by
    by_cases z : i = 0
    · subst i; exact T.unit h (by norm_num)
    obtain ⟨a,ha,p⟩ := run i (by omega) hi
    rwa [product_val p]
  have hx : x ∈ T.ball 4 := by
    have a := powers 1 hj
    change L.total x L.e ∈ T.ball 4 at a
    rwa [L.total_eq (L.right _)] at a
  refine ⟨(T.conj_bound h hu hx).1,T.sharp hj (run_of_values h (S := T.ball 100)
    (fun _ hz => hz.1) ?_)⟩
  intro i _ hi
  rw [T.conjugate_power h hu hx (fun n le => powers n (le.trans hi))]
  exact T.ball_mono (by norm_num : (12:ℝ) ≤ 100) (T.conj_bound h hu (powers i hi))

def factors (M : ℕ) : Set G :=
  {z | ∃ u ∈ L.power (T.ball 1) 4, ∃ x, Run L (T.ball 1) x M ∧ conjugate L u x = z}

/-- The second power test, including all subproducts, for any target
number N of conjugated factors. -/
theorem product_test {N : ℕ} (hn : 0 < N) (w : List G) (len : w.length ≤ N)
    (mem : ∀ a ∈ w, a ∈ T.factors (testLength K * N)) :
    L.Product w (L.val w) ∧ L.val w ∈ T.ball 1 := by
  have hp := testLength_pos K
  have sub : L.power (T.ball 1) 4 ⊆ T.ball 4 := by
    simpa using (T.domain h (r := 1) (n := 4) zero_le_one (by norm_num)).2
  have each (a : G) (ha : a ∈ w) : a ∈ T.ball (N:ℝ)⁻¹ := by
    obtain ⟨u,hu,x,run,rfl⟩ := mem a ha
    have r : Run L (T.ball 4) x (testLength K * N) := by
      intro i lo hi
      obtain ⟨b,hb,p⟩ := run i lo hi
      exact ⟨b,T.ball_mono (by norm_num : (1:ℝ) ≤ 4) hb,p⟩
    apply T.ball_mono _ (T.conjugate_test h (sub hu) (Nat.mul_pos hp hn) r)
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  have cost : (w.length:ℝ)*(N:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact Nat.cast_le.mpr len
  obtain ⟨p,hp'⟩ := T.product h (by positivity) w each (cost.trans (by norm_num))
  exact ⟨p,T.ball_mono cost hp'⟩

end Tests
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

theorem Tests.ball_finite (h : L.Covered K A) (T : Tests L A K) (r : ℝ) :
    (T.ball r).Finite :=
  (finite_window h).subset (fun _ hx => pad h hx.1 (by decide) (by decide))

theorem Tests.ball_size (h : L.Covered K A) (T : Tests L A K) {n : ℕ} (hn : 0 < n)
    {B : Finset G} (sub : T.ball (n:ℝ)⁻¹ ⊆ B) :
    A.card ≤ coverCount K n * B.card := by
  obtain ⟨F,small,size,close⟩ := T.dense n hn
  have pos : 0 < A.card := Finset.card_pos.mpr ⟨L.e,h.1.1⟩
  have fpos : F.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at size
    omega
  obtain ⟨t,ht⟩ := fpos
  have hi := letter (h.1.2 t (small ht)) h
  let f := fun s => L.total s (L.inv t)
  have m (s : G) (hs : s ∈ F) : L.mul s (L.inv t) (f s) :=
    total_mul h (letter (small hs) h) hi (by decide)
  have undo (s : G) (hs : s ∈ F) : L.total (f s) t = s :=
    undo_total h (pad h (letter (small ht) h) (by decide) (by decide))
      (pad h (letter (small hs) h) (by decide) (by decide))
  have inj : Set.InjOn f F := by
    intro x hx y hy e
    exact (undo x hx).symm.trans ((congrArg (fun z => L.total z t) e).trans (undo y hy))
  refine size.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
  exact sub ⟨pad h (joined h (letter (small hs) h) hi (by decide) (m s hs))
    (by decide) (by decide),close s hs t ht _ (m s hs)⟩

/-- Both power tests, with a large finite symmetric witness obtained
directly from the approximate group and a uniform covering constant. -/
theorem power_tests (hK : 1 ≤ K.base) (h : L.Covered K A) :
    ∃ B : Finset G, L.Symmetric B ∧ A.card ≤ coverCount K 1 * B.card ∧
      L.Domain B 200 ∧ L.power B 200 ⊆ L.power A 4 ∧
      (∀ g, Run L (L.power B 100) g (testLength K) → g ∈ B) ∧
      ∀ N : ℕ, 0 < N → ∀ w : List G, w.length ≤ N →
        (∀ z ∈ w, ∃ u ∈ L.power B 4, ∃ x, Run L B x (testLength K*N) ∧ conjugate L u x = z) →
        L.Product w (L.val w) ∧ L.val w ∈ B := by
  obtain ⟨T⟩ := tests_exist hK h
  let B := (T.ball_finite h 1).toFinset
  have e : (B : Set G) = T.ball 1 := Set.Finite.coe_toFinset _
  have bound := T.ball_size h (n := 1) (by decide) (B := B) (by rw [e]; simp)
  have d := T.domain h zero_le_one (n := 200) (by norm_num)
  refine ⟨B,?_,bound,?_,?_,?_,?_⟩
  · rw [e]; exact T.symm h zero_le_one
  · rw [e]; exact d.1
  · rw [e]; exact fun _ hx => (d.2 hx).1
  · rw [e]
    intro g r
    exact show g ∈ (B : Set G) from e.symm ▸ T.power_test h r
  · rw [e]
    intro N pos w len mem
    obtain ⟨p,hp⟩ := T.product_test h pos w len mem
    exact ⟨p,show L.val w ∈ (B : Set G) from e.symm ▸ hp⟩
end BGT.Local.Paths
end

-- EffectiveBGT/Vector
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable (h : L.Covered K A)

def action (g : G) : Equiv.Perm (Window L A) :=
  if hg : g ∈ L.power A 12 then (extend_shift h hg).choose else 1

theorem action_ext {g : G} (hg : g ∈ L.power A 12) : Extends g (action h g) := by
  rw [action,dif_pos hg]
  exact (extend_shift h hg).choose_spec

theorem action_mul {x y z : G} (hx : x ∈ L.power A 12)
    (hy : y ∈ L.power A 12) (hz : z ∈ L.power A 12) (m : L.mul x y z)
    {v : Window L A → ℝ} (sv : Supported 36 v) :
    shift (action h z) *ᵥ v = shift (action h x) *ᵥ shift (action h y) *ᵥ v := by
  rw [shift_compose]
  apply shift_agree
  intro i hi
  have si := sv i hi
  have p := pad h si (n := 60) (by decide) (by decide)
  have a := action_ext h hy i p
  exact Subtype.ext (L.assoc m a (action_ext h hz i p)
    (action_ext h hx _ (pad h (joined h hy si (by decide) a) (by decide) (by decide))))

theorem action_zero {v : Window L A → ℝ} (sv : Supported 36 v) :
    shift (action h L.e) *ᵥ v = v := by
  have e := action_ext h (identity_mem h 12 (by decide) (by decide))
  have a : shift (action h L.e) *ᵥ v = shift 1 *ᵥ v := by
    apply shift_agree
    intro i hi
    exact Subtype.ext (L.unique (e i (pad h (sv i hi) (by decide) (by decide))) (L.left _))
  rw [a]
  funext i
  simp [shift_apply,pull_end]

theorem wide_delta {g : G} (hg : g ∈ L.power A 4) {v : Window L A → ℝ} (sv : Supported 36 v) :
    Supported 40 (delta (action h g) v) := by
  intro i nz
  by_cases z : v i = 0
  · have a := sv ((action h g).symm i) (fun e => nz (by simp [delta,z,e]))
    have m := action_ext h (pad h hg (by decide) (by decide)) _ (pad h a (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at m
    exact joined h hg a (by decide) m
  exact pad h (sv i z) (by decide) (by decide)

/-- Transport the left difference across a probe. The right input
can already have been differenced once, hence the 40-fold domain. -/
theorem move_probe {g y : G} (hg : g ∈ L.power A 4) (hy : y ∈ L.power A 4)
    {v : Window L A → ℝ} (sv : Supported 40 v) :
    shift (action h y) *ᵥ shift (action h g) *ᵥ v =
      shift (action h (conjugate L y g)) *ᵥ shift (action h y) *ᵥ v := by
  have m := total_mul h hy hg (by decide)
  have p := joined h hy hg (by decide) m
  have a := total_mul h p (inverse_power h hy (by decide)) (by decide)
  have b : conjugate L y g ∈ L.power A 12 :=
    joined h p (inverse_power h hy (by decide)) (by decide) a
  have undo : L.mul (conjugate L y g) y (L.total y g) := by
    have r := total_mul h b hy (by decide)
    rwa [L.assoc a (L.leftInv y) r (L.right _)] at r
  rw [shift_compose,shift_compose]
  apply shift_agree
  intro i hi
  have si := sv i hi
  have e := action_ext h (pad h hg (by decide) (by decide))
  have f := action_ext h (pad h hy (by decide) (by decide))
  have si' := pad h si (n := 60) (by decide) (by decide)
  have u := e i si'
  have r := f i si'
  have q := total_mul h p si (by decide)
  have s := f _ (pad h (joined h hg si (by decide) u) (by decide) (by decide))
  have t := action_ext h b _ (pad h (joined h hy si (by decide) r) (by decide) (by decide))
  exact Subtype.ext ((L.assoc m u q s).symm.trans (L.assoc undo r q t))

namespace Model
variable (M : Model L A K)
abbrev Index := ↥(M.toTests.ball 1) × (Window L A → ℝ)

def coeff (g : G) (i : M.Index) : ℝ :=
  let v := M.P *ᵥ i.2
  (v ⬝ᵥ (shift (action h i.1.val) *ᵥ delta (action h g) v)) / normSq i.2

def vector (g : G) (i : Bool × M.Index) : ℝ :=
  M.coeff h (if i.1 then g else L.inv g) i.2

def length (g : G) : ℝ :=
  sSup (Set.range (fun i => |M.vector h g i|) ∪ {0})

theorem delta_bound {g : G} (hg : g ∈ L.power A 12) (x : Window L A → ℝ) :
    normSq (delta (action h g) (M.P *ᵥ x)) ≤ (M.q g * scale K)^2 * normSq x := by
  rw [← M.formula]
  exact op_delta.mp (gauge_bound (action_ext h hg)) x

theorem coeff_bound {g : G} (hg : g ∈ L.power A 12) (i : M.Index) :
    |M.coeff h g i| ≤ M.q g * scale K := by
  let v := M.P *ᵥ i.2
  let w := shift (action h i.1.val) *ᵥ delta (action h g) v
  have bd : normSq w ≤ (M.q g * scale K)^2 * normSq i.2 :=
    (shift_norm _ _).le.trans (M.delta_bound h hg i.2)
  have p := normalized_dot zero_le_one (mul_nonneg (M.nonneg g) (scale_pos K).le)
    (normSq_nonneg i.2) (normSq_nonneg i.2) (M.contract i.2) bd
  rwa [one_mul,show (normSq i.2+normSq i.2)/2 = normSq i.2 by ring] at p

theorem length_le {g : G} {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ i, |M.vector h g i| ≤ c) : M.length h g ≤ c := by
  refine csSup_le ⟨0,Or.inr rfl⟩ ?_
  rintro _ (⟨i,rfl⟩|rfl)
  · exact bd i
  exact hc

theorem coord_bound {g : G} (hg : g ∈ L.power A 12) (i : Bool × M.Index) :
    |M.vector h g i| ≤ M.q g * scale K := by
  unfold vector
  split
  · exact M.coeff_bound h hg _
  simpa only [M.inv hg] using M.coeff_bound h (inverse_power h hg (by decide)) i.2

theorem length_bound {g : G} (hg : g ∈ L.power A 12) :
    M.length h g ≤ M.q g * scale K :=
  M.length_le h (mul_nonneg (M.nonneg _) (scale_pos K).le) (M.coord_bound h hg)

theorem length_bdd {g : G} (hg : g ∈ L.power A 12) :
    BddAbove (Set.range (fun i => |M.vector h g i|) ∪ {0}) := by
  refine ⟨M.q g * scale K,?_⟩
  rintro _ (⟨i,rfl⟩|rfl)
  · exact M.coord_bound h hg _
  exact mul_nonneg (M.nonneg _) (scale_pos K).le

theorem length_nn {g : G} (hg : g ∈ L.power A 12) : 0 ≤ M.length h g :=
  le_csSup (M.length_bdd h hg) (.inr rfl)

theorem coord_le {g : G} (hg : g ∈ L.power A 12) (i : Bool × M.Index) :
    |M.vector h g i| ≤ M.length h g :=
  le_csSup (M.length_bdd h hg) (.inl ⟨i,rfl⟩)

theorem coeff_le {g : G} (hg : g ∈ L.power A 12) (i : M.Index) :
    |M.coeff h g i| ≤ M.length h g := M.coord_le h hg (true,i)

theorem length_inv {g : G} (hg : g ∈ L.power A 12) :
    M.length h (L.inv g) = M.length h g := by
  have le (x : G) (hx : x ∈ L.power A 12) : M.length h (L.inv x) ≤ M.length h x := by
    apply M.length_le h (M.length_nn h hx)
    rintro ⟨b,i⟩
    have a := M.coord_le h hx (!b,i)
    cases b <;> simpa [vector,inverse_of_left (L.rightInv x)] using a
  have a := le (L.inv g) (inverse_power h hg (by decide))
  rw [inverse_of_left (L.rightInv _)] at a
  exact le_antisymm (le g hg) a

end Model
end BGT.Local.Paths
end

-- EffectiveBGT/Telescope
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable (h : L.Covered K A)

omit [Fintype (Window L A)] in
include h in
theorem power_right {g : G} (hg : g ∈ L.power A 4) {i : ℕ}
    (prev : ∀ k ≤ i, L.val (List.replicate k g) ∈ L.power A 4) :
    L.mul (L.val (List.replicate i g)) g (L.val (List.replicate (i+1) g)) := by
  induction i with
  | zero =>
    change L.mul L.e g (L.total g L.e)
    rw [L.total_eq (L.right _)]
    exact L.left _
  | succ i ih =>
    have p := ih (fun k hk => prev k (by omega))
    have m := total_mul h hg (prev i (by omega)) (by decide)
    have r := total_mul h (prev _ le_rfl) hg (by decide)
    have q := total_mul h hg (prev _ le_rfl) (by decide)
    rw [List.replicate_succ (n := i+1),List.replicate_succ (n := i)]
    rw [List.replicate_succ] at r q p
    have e := L.assoc m p r q
    rw [e] at r
    exact r

def slope (K : Budget) : ℝ := 32 * testLength K / (scale K)^2

theorem slope_pos (K : Budget) : 0 < slope K := by
  have := scale_pos K
  have := testLength_pos K
  unfold slope
  positivity

namespace Model
variable (M : Model L A K)
variable {g y z : G}

theorem square_step (hg : g ∈ L.power A 4) (hy : y ∈ M.toTests.ball 1)
    (m : L.mul y g z) (x : Window L A → ℝ) :
    let v := M.P *ᵥ x
    normSq (delta (action h z) v) ≤ normSq (delta (action h y) v) +
      2 * M.length h g * normSq x := by
  let v := M.P *ᵥ x
  have gy := pad h hg (n := 12) (by decide) (by decide)
  have yy := pad h hy.1 (n := 12) (by decide) (by decide)
  have zy := pad h (joined h hy.1 hg (by decide) m) (n := 12) (by decide) (by decide)
  have eq : delta (action h z) v = delta (action h y) v +
      shift (action h y) *ᵥ delta (action h g) v := by
    simp only [← delta_apply,sub_mulVec,one_mulVec,mulVec_sub,
      action_mul h yy gy zy m (M.support x),sub_add_sub_cancel,v]
  have est : (v ⬝ᵥ (shift (action h y) *ᵥ delta (action h g) v)) ≤ M.length h g * normSq x := by
    rcases (normSq_nonneg x).eq_or_lt with e|p
    · have b := M.contract x
      rw [← e,mul_zero] at b
      have zero : v = 0 := by
        funext i
        have a := (single_le_sum (f := fun j => v j ^ 2) (by intros; positivity)
          (mem_univ i)).trans b
        exact (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))
      rw [zero,zero_dotProduct,← e,mul_zero]
    exact (div_le_iff₀ p).mp ((le_abs_self _).trans (M.coeff_le h gy (⟨y,hy⟩,x)))
  dsimp only
  rw [delta_dot,delta_dot,eq,dotProduct_add]
  unfold v at est
  linarith only [est]

theorem square_bound (hz : z ∈ L.power A 12) {b : ℝ} (hb : 0 ≤ b)
    (bd : ∀ x, normSq (delta (action h z) (M.P *ᵥ x)) ≤ b * normSq x) :
    (M.q z * scale K)^2 ≤ b := by
  have op : OpSq ((1-shift (action h z))*M.P) ((Real.sqrt b)^2) := by
    rw [Real.sq_sqrt hb,op_delta]
    exact bd
  have q := gauge_of_op h M.support (action_ext h hz) (Real.sqrt_nonneg b) op
  rw [M.formula] at q
  exact (pow_le_pow_left₀ (mul_nonneg (M.nonneg z) (scale_pos K).le) q _).trans_eq
    (Real.sq_sqrt hb)

/-- Telescope the compressed coefficients at successive prefixes.
The bootstrap closes on the unit ball using the squared displacement. -/
theorem length_run (hg : g ∈ L.power A 4) {j : ℕ}
    (small : 2*(j:ℝ)*M.length h g ≤ (scale K)^2) :
    Run L (M.toTests.ball 1) g j := by
  let p := fun i => L.val (List.replicate i g)
  have hp := scale_pos K
  have nn := M.length_nn h (pad h hg (by decide) (by decide))
  have aux (i : ℕ) (le : i ≤ j) :
      p i ∈ M.toTests.ball 1 ∧ ∀ x, normSq (delta (action h (p i)) (M.P *ᵥ x)) ≤
        2*(i:ℝ)*M.length h g * normSq x := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero =>
        refine ⟨M.toTests.unit h zero_le_one,?_⟩
        intro x
        change normSq (delta (action h L.e) _) ≤ _
        rw [← delta_apply,sub_mulVec,one_mulVec,action_zero h (M.support x)]
        simp [normSq]
      | succ i =>
        have prev (k : ℕ) (hk : k ≤ i) := (ih k (by omega) (by omega)).1
        have m : L.mul (p i) g (p (i+1)) :=
          power_right h hg (fun k hk => (prev k hk).1)
        have bound (x) : normSq (delta (action h (p (i+1))) (M.P *ᵥ x)) ≤
            2*(↑(i+1:ℕ):ℝ)*M.length h g * normSq x := by
          refine (M.square_step h hg (prev i le_rfl) m x).trans ?_
          rw [Nat.cast_succ]
          linarith only [(ih i (by omega) (by omega)).2 x]
        have hz := pad h (joined h (prev i le_rfl).1 hg (by decide) m) (n := 12)
          (by decide) (by decide)
        have b := M.square_bound h hz (by positivity) bound
        have e : (M.q (p (i+1))*scale K)^2 ≤ (scale K)^2 :=
          b.trans (le_trans (by gcongr : 2*(↑(i+1:ℕ):ℝ)*M.length h g ≤ 2*(j:ℝ)*M.length h g) small)
        have q : M.q (p (i+1)) ≤ 1 := by
          apply le_of_mul_le_mul_right _ hp
          rw [one_mul]
          exact le_of_sq_le_sq e hp.le
        exact ⟨⟨M.detect hz (q.trans (by norm_num)),q⟩,bound⟩
  exact run_of_values h (fun _ hz => hz.1) (fun i _ le => (aux i le).1)

theorem slope_bound (hg : g ∈ L.power A 4) {a : ℝ} (ha : a ≤ 12)
    (test : ∀ j : ℕ, 0 < j → Run L (M.toTests.ball 1) g j → a ≤ (testLength K:ℝ)/j) :
    a ≤ slope K * M.length h g := by
  have ht := M.length_nn h (pad h hg (by decide) (by decide))
  have hp := scale_pos K
  have tp := testLength_pos K
  have one : (1:ℝ) ≤ testLength K := by exact_mod_cast tp
  by_contra! fail
  have pos : 0 < a := (mul_nonneg (slope_pos K).le ht).trans_lt fail
  let j := ⌊(testLength K:ℝ)/a⌋₊+1
  have hj : 0 < j := Nat.succ_pos _
  have lt : (testLength K:ℝ)/a < j := by
    simpa [j] using Nat.lt_floor_add_one ((testLength K:ℝ)/a)
  have ub : (j:ℝ)*a ≤ 13*testLength K := by
    have b := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity : 0 ≤ (testLength K:ℝ)/a))
    unfold j
    rw [Nat.cast_succ]
    linarith
  have small : 2*(j:ℝ)*M.length h g ≤ (scale K)^2 := by
    unfold slope at fail
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at fail
    apply le_of_mul_le_mul_right _ pos
    linarith only [fail,mul_le_mul_of_nonneg_right ub ht,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (testLength K)) ht]
  have b := (le_div_iff₀ (Nat.cast_pos.mpr hj)).mp (test j hj (M.length_run h hg small))
  linarith only [b,(div_lt_iff₀ pos).mp lt]

theorem linear_bound (hg : g ∈ M.toTests.ball 4) : M.q g ≤ slope K * M.length h g := by
  apply M.slope_bound h hg.1 (hg.2.trans (by norm_num))
  intro j hj r
  apply M.sharp hj
  intro i hi le
  obtain ⟨z,hz,p⟩ := r i hi le
  exact ⟨z,⟨hz.1,hz.2.trans (by norm_num)⟩,p⟩

theorem conjugate_bound (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) :
    M.q (conjugate L y g) ≤ slope K * M.length h g := by
  apply M.slope_bound h hg.1 (M.toTests.conj_bound h hy hg).2
  intro j hj r
  apply (M.toTests.conjugate_test h hy hj _).2
  intro i hi le
  obtain ⟨z,hz,p⟩ := r i hi le
  exact ⟨z,M.toTests.ball_mono (by norm_num : (1:ℝ) ≤ 4) hz,p⟩

end Model
end BGT.Local.Paths
end

-- EffectiveBGT/Defect
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]

def defect (K : Budget) := (slope K * scale K)^2

namespace Model
variable (h : L.Covered K A) (M : Model L A K)
variable {g y z : G}

theorem mixed_identity (hg : g ∈ L.power A 4) (hy : y ∈ L.power A 4) (m : L.mul g y z)
    (i : M.Index) :
    let v := M.P *ᵥ i.2
    let a := shift (action h i.1.val) *ᵥ delta (action h y) v
    let b := shift (action h (conjugate L i.1.val g)).symm *ᵥ v - v
    M.coeff h z i - M.coeff h g i - M.coeff h y i = (b ⬝ᵥ a) / normSq i.2 := by
  let v := M.P *ᵥ i.2
  have gx := pad h hg (n := 12) (by decide) (by decide)
  have yx := pad h hy (n := 12) (by decide) (by decide)
  have zx := pad h (joined h hg hy (by decide) m) (n := 12) (by decide) (by decide)
  have eq : delta (action h z) v - delta (action h g) v =
      shift (action h g) *ᵥ delta (action h y) v := by
    simp only [← delta_apply,sub_mulVec,one_mulVec,mulVec_sub,v,
      action_mul h gx yx zx m (M.support i.2),sub_sub_sub_cancel_left]
  have mov := move_probe h hg i.1.property.1 (wide_delta h hy (M.support i.2))
  dsimp only [coeff]
  rw [← sub_div,← dotProduct_sub,← mulVec_sub,eq,mov,adjoint_shift
    (action h (conjugate L i.1.val g)),← sub_div,sub_dotProduct]

theorem coeff_defect (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z)
    (i : M.Index) :
    |M.coeff h z i - M.coeff h g i - M.coeff h y i| ≤
      defect K * M.length h g * M.length h y := by
  let v := M.P *ᵥ i.2
  let a := shift (action h i.1.val) *ᵥ delta (action h y) v
  let w := conjugate L i.1.val g
  let b := shift (action h w).symm *ᵥ v - v
  have hw := M.toTests.ball_mono (by norm_num : (1:ℝ) ≤ 4) i.1.property
  have p := M.toTests.conj_bound h hw hg
  have hp := (scale_pos K).le
  have ca := mul_nonneg (M.nonneg y) hp
  have cb := mul_nonneg (M.nonneg w) hp
  have bd : normSq b ≤ (M.q w * scale K)^2 * normSq i.2 := by
    rw [show b = shift (action h w).symm *ᵥ v - v by rfl,normSq_comm,delta_adjoint_norm]
    exact M.delta_bound h (pad h p.1 (by decide) (by decide)) _
  have ad : normSq a ≤ (M.q y * scale K)^2 * normSq i.2 :=
    (shift_norm _ _).le.trans (M.delta_bound h (pad h hy.1 (by decide) (by decide)) _)
  have t := normalized_dot cb ca (normSq_nonneg i.2) (normSq_nonneg i.2) bd ad
  rw [show (normSq i.2+normSq i.2)/2 = normSq i.2 by ring] at t
  rw [M.mixed_identity h hg.1 hy.1 m i]
  refine t.trans ?_
  have e := mul_le_mul_of_nonneg_right (M.conjugate_bound h hg hw) hp
  have f := mul_le_mul_of_nonneg_right (M.linear_bound h hy) hp
  exact (mul_le_mul e f ca (cb.trans e)).trans_eq (by unfold defect; ring)

/-- Both signs of the coefficient vector have quadratic additive error.
The negative sign uses the reversed binary product inside A⁸. -/
theorem vector_defect (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z)
    (i : Bool × M.Index) :
    |M.vector h z i - M.vector h g i - M.vector h y i| ≤
      defect K * M.length h g * M.length h y := by
  unfold vector
  cases i.1 with
  | true => exact M.coeff_defect h hg hy m i.2
  | false =>
    have e := M.coeff_defect h (M.toTests.inverse h hy) (M.toTests.inverse h hg)
      (inv_mul_four h hg.1 hy.1 m) i.2
    rw [M.length_inv h (pad h hy.1 (by decide) (by decide)),
      M.length_inv h (pad h hg.1 (by decide) (by decide)),mul_right_comm,sub_right_comm] at e
    exact e

theorem length_mul (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z) :
    M.length h z ≤ M.length h g + M.length h y + defect K * M.length h g * M.length h y := by
  have a := pad h hg.1 (n := 12) (by decide) (by decide)
  have b := pad h hy.1 (n := 12) (by decide) (by decide)
  have ng := M.length_nn h a
  have ny := M.length_nn h b
  have nd : 0 ≤ defect K := sq_nonneg _
  apply M.length_le h (by positivity)
  intro i
  obtain ⟨p,q⟩ := abs_le.mp (M.vector_defect h hg hy m i)
  obtain ⟨e,f⟩ := abs_le.mp (M.coord_le h a i)
  obtain ⟨u,v⟩ := abs_le.mp (M.coord_le h b i)
  exact abs_le.mpr ⟨by linarith only [p,e,u],by linarith only [q,f,v]⟩

end Model
end BGT.Local.Paths
end

-- EffectiveBGT/Regular
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

def stretch (K : Budget) : ℝ := 1000000 * (1 + slope K + defect K)

theorem stretch_spec (K : Budget) :
    0 < stretch K ∧ 1000*slope K ≤ stretch K ∧ 1000000*defect K ≤ stretch K := by
  have a := slope_pos K
  have b : 0 ≤ defect K := sq_nonneg _
  unfold stretch
  constructor
  · positivity
  constructor <;> linarith

/-- Coefficient lengths normalized so that words of cost at most 200
remain in the unit ball of the first power tests. -/
structure Regular (L : Local G) (A : Finset G) (K : Budget) extends Tests L A K where
  I : Type
  v : G → I → ℝ
  t : G → ℝ
  nn : ∀ {g}, g ∈ L.power A 12 → 0 ≤ t g
  sym : ∀ {g}, g ∈ L.power A 12 → t (L.inv g) = t g
  lower : ∀ {g}, g ∈ toTests.ball 4 → 1000 * q g ≤ t g
  upper : ∀ {g}, g ∈ L.power A 12 → t g ≤ (stretch K * scale K) * q g
  coord : ∀ {g}, g ∈ L.power A 12 → ∀ i, |v g i| ≤ t g
  sup : ∀ {g c}, 0 ≤ c → (∀ i, |v g i| ≤ c) → t g ≤ c
  error : ∀ {g y z}, g ∈ toTests.ball 4 → y ∈ toTests.ball 4 → L.mul g y z →
    ∀ i, |v z i - v g i - v y i| ≤ t g * t y / 1000000
  normal : ∀ {g y}, g ∈ toTests.ball 4 → y ∈ toTests.ball 4 → t g = 0 →
    q (conjugate L y g) = 0

def Model.regular [Fintype (Window L A)] (h : L.Covered K A) (M : Model L A K) :
    Regular L A K := by
  have hp := (stretch_spec K).1
  have sl := (stretch_spec K).2.1
  have df := (stretch_spec K).2.2
  refine ⟨M.toTests,Bool × M.Index,fun g i => stretch K * M.vector h g i,
    fun g => stretch K * M.length h g,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hg => mul_nonneg hp.le (M.length_nn h hg)
  · intro g hg
    rw [M.length_inv h hg]
  · intro g hg
    have a := M.linear_bound h hg
    have b := M.length_nn h (pad h hg.1 (by decide) (by decide))
    linarith only [a,mul_le_mul_of_nonneg_right sl b]
  · intro g hg
    exact (mul_le_mul_of_nonneg_left (M.length_bound h hg) hp.le).trans_eq (by ring)
  · intro g hg i
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (M.coord_le h hg i) hp.le
  · intro g c hc bd
    rw [mul_comm,← le_div_iff₀ hp]
    apply M.length_le h (by positivity)
    intro i
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul]
    exact bd i
  · intro g y z hg hy m i
    have a := M.length_nn h (pad h hg.1 (by decide) (by decide))
    have b := M.length_nn h (pad h hy.1 (by decide) (by decide))
    rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (M.vector_defect h hg hy m i) hp.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right df
      (show 0 ≤ stretch K * M.length h g * M.length h y by positivity)]
  · intro g y hg hy z
    have eq := (mul_eq_zero.mp z).resolve_left hp.ne'
    have a := M.conjugate_bound h hg hy
    rw [eq,mul_zero] at a
    exact le_antisymm a (M.nonneg _)

theorem regular_exists (hK : 1 ≤ K.base) (h : L.Covered K A) : Nonempty (Regular L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M⟩ := model_exists hK h
  exact ⟨M.regular h⟩

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)

def inner (a : ℝ) : Set G := {g | g ∈ R.toTests.ball 1 ∧ R.t g ≤ a}

theorem mono {a b : ℝ} (le : a ≤ b) : R.inner a ⊆ R.inner b :=
  fun _ e => ⟨e.1,e.2.trans le⟩

include h

theorem near {x : G} {a : ℝ} (hx : x ∈ R.inner a) : x ∈ L.power A 12 :=
  pad h hx.1.1 (by decide) (by decide)

theorem zero_t : R.t L.e = 0 := by
  have u := identity_mem h 12 (by decide) (by decide)
  exact le_antisymm ((R.upper u).trans_eq (by rw [R.zero,mul_zero])) (R.nn u)

theorem zero_v (i : R.I) : R.v L.e i = 0 := by
  have a := R.coord (identity_mem h 12 (by decide) (by decide)) i
  rw [R.zero_t h] at a
  exact abs_nonpos_iff.mp a

theorem unit {a : ℝ} (ha : 0 ≤ a) : L.e ∈ R.inner a :=
  ⟨R.toTests.unit h zero_le_one,(R.zero_t h).le.trans ha⟩

theorem inverse {a : ℝ} {x : G} (hx : x ∈ R.inner a) : L.inv x ∈ R.inner a :=
  ⟨R.toTests.inverse h hx.1,(R.sym (R.near h hx)).le.trans hx.2⟩

theorem symm {a : ℝ} (ha : 0 ≤ a) : L.Symmetric (R.inner a) :=
  ⟨R.unit h ha,fun _ e => R.inverse h e⟩

theorem length_mul {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) :
    R.t z ≤ R.t x + R.t y + R.t x * R.t y / 1000000 := by
  have a := pad h hx.1 (n := 12) (by decide) (by decide)
  have b := pad h hy.1 (n := 12) (by decide) (by decide)
  have ng := R.nn a
  have ny := R.nn b
  apply R.sup (by positivity)
  intro i
  obtain ⟨p,q⟩ := abs_le.mp (R.error hx hy m i)
  obtain ⟨e,f⟩ := abs_le.mp (R.coord a i)
  obtain ⟨u,v⟩ := abs_le.mp (R.coord b i)
  exact abs_le.mpr ⟨by linarith only [p,e,u],by linarith only [q,f,v]⟩

omit h in
theorem four {x : G} {a : ℝ} (hx : x ∈ R.inner a) : x ∈ R.toTests.ball 4 :=
  R.toTests.ball_mono (by norm_num : (1:ℝ) ≤ 4) hx.1

theorem combine {x y z : G} {a b c : ℝ} (hx : x ∈ R.inner a) (hy : y ∈ R.inner b)
    (m : L.mul x y z) (le : a + b + a*b/1000000 ≤ c) (small : c ≤ 1000) :
    z ∈ R.inner c := by
  have p := R.toTests.binary h hx.1 hy.1 (by norm_num)
  rw [L.total_eq m] at p
  have q := R.toTests.ball_mono (by norm_num : (1:ℝ)+1 ≤ 4) p
  have nx := R.nn (R.near h hx)
  have ny := R.nn (R.near h hy)
  have ax := hx.2
  have ay := hy.2
  have na := nx.trans ax
  have t := (R.length_mul h (R.four hx) (R.four hy) m).trans
    (le_trans (by gcongr : R.t x + R.t y + R.t x * R.t y / 1000000 ≤ a+b+a*b/1000000) le)
  exact ⟨⟨p.1,by linarith only [R.lower q,t,small]⟩,t⟩

end Regular
end BGT.Local.Paths
end

-- EffectiveBGT/Fibers
noncomputable section
namespace BGT.Local.Paths.Regular
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)
include h

theorem inner_finite (a : ℝ) : (R.inner a).Finite :=
  (R.toTests.ball_finite h 1).subset (fun _ hx => hx.1)

theorem mul4 {a b : G} {r s : ℝ} (ha : a ∈ R.inner r) (hb : b ∈ R.inner s) :
    L.total a b ∈ R.toTests.ball 4 :=
  R.toTests.ball_mono (by norm_num : (1:ℝ)+1 ≤ 4) (R.toTests.binary h ha.1 hb.1 (by norm_num))

theorem vec_mul_zero {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) (e : R.t y = 0) : R.v z = R.v x := by
  funext i
  have b := R.coord (pad h hy.1 (by decide) (by decide)) i
  rw [e] at b
  have d := R.error hx hy m i
  rw [abs_nonpos_iff.mp b,e,mul_zero,zero_div,sub_zero] at d
  exact sub_eq_zero.mp (abs_nonpos_iff.mp d)

theorem zero_mul_vec {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) (e : R.t x = 0) : R.v z = R.v y := by
  funext i
  have b := R.coord (pad h hx.1 (by decide) (by decide)) i
  rw [e] at b
  have d := R.error hx hy m i
  rw [abs_nonpos_iff.mp b,e,zero_mul,zero_div,sub_zero] at d
  exact sub_eq_zero.mp (abs_nonpos_iff.mp d)

omit h in
theorem length_congr {x y : G} (hx : x ∈ L.power A 12) (hy : y ∈ L.power A 12)
    (e : R.v x = R.v y) : R.t x = R.t y := by
  apply le_antisymm
  · exact R.sup (R.nn hy) (fun i => by rw [e]; exact R.coord hy i)
  exact R.sup (R.nn hx) (fun i => by rw [← e]; exact R.coord hx i)

theorem zero_iff {a : G} {r : ℝ} (ha : a ∈ R.inner r) :
    a ∈ R.inner 0 ↔ R.t a = 0 :=
  ⟨fun z => le_antisymm z.2 (R.nn (R.near h ha)),fun e => ⟨ha.1,e.le⟩⟩

theorem small_of_vec {x y : G} (hx : x ∈ R.toTests.ball 4)
    (hy : y ∈ R.inner 1) (e : R.v x = R.v y) : x ∈ R.inner 1 := by
  have t := (R.length_congr (pad h hx.1 (by decide) (by decide)) (R.near h hy) e).le.trans hy.2
  exact ⟨⟨hx.1,by linarith only [R.lower hx,t]⟩,t⟩

theorem kernel_difference {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.inner 1)
    (m : L.mul x y z ∨ L.mul y x z) (e : R.v z = R.v y) : x ∈ R.inner 0 := by
  have p := R.nn (pad h hx.1 (by decide) (by decide))
  have b : R.t x ≤ R.t x/1000000 := by
    apply R.sup (by positivity)
    intro i
    have d : |R.v x i| ≤ R.t x * R.t y / 1000000 := by
      rcases m with m|m
      · have d := R.error hx (R.four hy) m i
        rwa [e,sub_right_comm,sub_self,zero_sub,abs_neg] at d
      have d := R.error (R.four hy) hx m i
      rwa [e,sub_self,zero_sub,abs_neg,mul_comm (R.t y)] at d
    exact d.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right p hy.2) (by norm_num))
  exact ⟨⟨hx.1,by linarith only [R.lower hx,b]⟩,by linarith⟩

theorem cancel_right {x y : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4) :
    L.mul (L.total x (L.inv y)) y x := by
  have z := total_mul h hx (inverse_power h hy (by decide)) (by decide)
  have m := total_mul h (joined h hx (inverse_power h hy (by decide)) (by decide) z) hy (by decide)
  rwa [undo_total h hy hx] at m

theorem cancel_left {x y : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4) :
    L.mul y (L.total (L.inv y) x) x := by
  have z := total_mul h (inverse_power h hy (by decide)) hx (by decide)
  have m := total_mul h hy (joined h (inverse_power h hy (by decide)) hx (by decide) z) (by decide)
  rwa [← L.assoc (L.rightInv y) z (L.left _) m] at m

theorem diff_iff {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1) :
    R.v x = R.v y ↔ L.total x (L.inv y) ∈ R.inner 0 := by
  have m := cancel_right h hx.1.1 hy.1.1
  have p := R.mul4 h hx (R.inverse h hy)
  exact ⟨R.kernel_difference h p hy (.inl m),fun z =>
    R.zero_mul_vec h p (R.four hy) m ((R.zero_iff h z).mp z)⟩

theorem inv_congr {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (e : R.v x = R.v y) : R.v (L.inv x) = R.v (L.inv y) := by
  apply (R.diff_iff h (R.inverse h hx) (R.inverse h hy)).mpr
  rw [inverse_of_left (L.rightInv y)]
  exact R.kernel_difference h (R.mul4 h (R.inverse h hx) hy) hx
    (.inr (cancel_left h hy.1.1 hx.1.1)) e.symm

theorem mul_congr {x y a b : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (ha : a ∈ R.inner 1) (hb : b ∈ R.inner 1)
    (ex : R.v x = R.v a) (ey : R.v y = R.v b) :
    R.v (L.total x y) = R.v (L.total a b) := by
  have u := (R.diff_iff h hx ha).mp ex
  have v := R.kernel_difference h (R.mul4 h (R.inverse h hb) hy) hb
    (.inr (cancel_left h hy.1.1 hb.1.1)) ey
  have l := R.zero_mul_vec h (R.four u) (R.mul4 h ha hy)
    (total_mul h u.1.1 (R.mul4 h ha hy).1 (by decide)) ((R.zero_iff h u).mp u)
  rw [← near_assoc h u.1.1 ha.1.1 hy.1.1,undo_total h ha.1.1 hx.1.1] at l
  have r := R.vec_mul_zero h (R.mul4 h ha hb) (R.four v)
    (total_mul h (R.mul4 h ha hb).1 v.1.1 (by decide)) ((R.zero_iff h v).mp v)
  rw [near_assoc h ha.1.1 hb.1.1 v.1.1,L.total_eq (cancel_left h hy.1.1 hb.1.1)] at r
  exact l.trans r

theorem kernel_group : L.Subgroup (R.inner 0) := by
  refine ⟨R.symm h le_rfl,?_⟩
  intro x hx y hy
  have m := total_mul h hx.1.1 hy.1.1 (by decide)
  exact ⟨_,R.combine h hx hy m (by norm_num) (by norm_num),m⟩

theorem saturated :
    L.pair (R.inner 1) (R.inner 0) = R.inner 1 ∧
    L.pair (R.inner 0) (R.inner 1) = R.inner 1 := by
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨_,hx,_,hy,m⟩
      exact R.combine h hx hy m (by norm_num) (by norm_num)
    exact fun x hx => ⟨x,hx,L.e,R.unit h le_rfl,L.right x⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨_,hx,_,hy,m⟩
    exact R.combine h hx hy m (by norm_num) (by norm_num)
  exact fun x hx => ⟨L.e,R.unit h le_rfl,x,hx,L.left x⟩

theorem kernel_normal {a x z : G} (ha : a ∈ R.inner 20) (hx : x ∈ R.inner 0)
    (prod : L.Product [a,x,L.inv a] z) : z ∈ R.inner 0 := by
  have p := R.toTests.conj_bound h (R.four ha) (R.four hx)
  obtain ⟨v,b,hv,hb,m⟩ := prod.cut L [a,x] [L.inv a] rfl
  have e : L.total a x = v := by
    have eq := product_val hv
    change L.total a (L.total x L.e) = v at eq
    rwa [L.total_eq (L.right _)] at eq
  have eq : conjugate L a x = z := by
    rw [conjugate,e,← hb.single L]
    exact L.total_eq m
  have zero := R.normal (R.four hx) (R.four ha) ((R.zero_iff h hx).mp hx)
  rw [← eq]
  exact ⟨⟨p.1,zero.le.trans zero_le_one⟩,
    (R.upper (pad h p.1 (by decide) (by decide))).trans_eq (by rw [zero,mul_zero])⟩

end BGT.Local.Paths.Regular
end

-- EffectiveBGT/Chain
noncomputable section
namespace BGT.Local.Paths.Regular
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)
include h

theorem fold {a : ℝ} (ha : 0 ≤ a) (w : List G) (mem : ∀ x ∈ w, x ∈ R.inner a)
    (budget : (w.length:ℝ)*a ≤ 200) :
    L.val w ∈ R.inner (2*(w.length*a)) := by
  induction w with
  | nil => simpa [val] using R.unit h (a := 0) le_rfl
  | cons x w ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at budget ⊢
    have hx := mem x (by simp)
    have le : (w.length:ℝ)*a ≤ 200 := by linarith
    have hy := ih (fun y hy => mem y (by simp [hy])) le
    exact R.combine h hx hy (total_mul h hx.1.1 hy.1.1 (by decide))
      (by linarith only [ha,mul_le_mul_of_nonneg_left le ha]) (by linarith)

theorem product {a : ℝ} (ha : 0 ≤ a) (w : List G) (mem : ∀ x ∈ w, x ∈ R.inner a)
    (budget : (w.length:ℝ)*a ≤ 200) :
    L.Product w (L.val w) ∧ L.val w ∈ R.inner (2*(w.length*a)) := by
  refine ⟨controlled_product h (S := R.inner a) ?_ le_rfl mem,R.fold h ha w mem budget⟩
  intro u l m
  exact (R.fold h ha u m ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) ha).trans budget)).1.1

theorem domain {n : ℕ} (le : n ≤ 200) :
    L.Domain (R.inner 1) n ∧ L.power (R.inner 1) n ⊆ R.inner (2*n) := by
  have b : (n:ℝ) ≤ 200 := by exact_mod_cast le
  constructor
  · rintro w ⟨l,m⟩
    exact ⟨_,(R.product h zero_le_one w m (by rwa [l,mul_one])).1⟩
  · rintro a ⟨w,⟨l,m⟩,p⟩
    rw [← product_val p]
    simpa only [l,mul_one] using R.fold h zero_le_one w m (by rwa [l,mul_one])

theorem power_linear {a : ℝ} {g : G} {j : ℕ} (ha : 0 ≤ a) (hg : g ∈ R.inner a)
    (run : Run L (R.inner a) g j) (i : R.I) :
    |R.v (L.val (List.replicate j g)) i - j*R.v g i| ≤
      j*(R.t g*a/1000000) := by
  induction j with
  | zero =>
    change |R.v L.e i - (↑(0:ℕ):ℝ)*R.v g i| ≤ _
    simp [R.zero_v h]
  | succ j ih =>
    let y := L.val (List.replicate j g)
    have hy : y ∈ R.inner a := by
      by_cases z : j = 0
      · subst j; exact R.unit h ha
      obtain ⟨v,hv,p⟩ := run j (by omega) (by omega)
      unfold y
      rwa [product_val p]
    have m := total_mul h hg.1.1 hy.1.1 (by decide)
    have p := R.error (R.four hg) (R.four hy) m i
    have q := ih (fun k hk lk => run k hk (by omega))
    have b := mul_le_mul_of_nonneg_left hy.2 (R.nn (R.near h hg))
    rw [List.replicate_succ,Nat.cast_succ]
    change |R.v (L.total g y) i - ((j:ℝ)+1)*R.v g i| ≤ _
    change |R.v y i - (j:ℝ)*R.v g i| ≤ _ at q
    obtain ⟨u,v⟩ := abs_le.mp p
    obtain ⟨r,s⟩ := abs_le.mp q
    exact abs_le.mpr ⟨by linarith only [b,u,r],by linarith only [b,v,s]⟩

theorem sharpen {a : ℝ} {g : G} {j : ℕ} (ha : 0 ≤ a) (la : a ≤ 200) (hj : 0 < j)
    (run : Run L (R.inner a) g j) : g ∈ R.inner (2*a/j) := by
  obtain ⟨x,hx,p⟩ := run 1 le_rfl hj
  have hg : g ∈ R.inner a := p.single L ▸ hx
  obtain ⟨z,hz,q⟩ := run j hj le_rfl
  have nj : 0 < (j:ℝ) := by positivity
  have nt := R.nn (R.near h hg)
  have bd : R.t g ≤ (a + j*(R.t g*a/1000000))/j := by
    apply R.sup (by positivity)
    intro i
    have e := R.power_linear h ha hg run i
    rw [product_val q] at e
    have f := (R.coord (R.near h hz) i).trans hz.2
    rw [le_div_iff₀ nj,mul_comm,← abs_of_pos nj,← abs_mul,abs_of_pos nj]
    rw [abs_le] at e f ⊢
    constructor <;> linarith only [e.1,e.2,f.1,f.2]
  rw [le_div_iff₀ nj] at bd
  refine ⟨hg.1,(le_div_iff₀ nj).mpr ?_⟩
  have np := mul_nonneg nj.le nt
  linarith only [bd,np,mul_le_mul_of_nonneg_left la np]

theorem first_test {g : G} (run : Run L (L.power (R.inner 1) 100) g 1000) :
    g ∈ R.inner 1 := by
  have p : Run L (R.inner 200) g 1000 := by
    intro i hi le
    obtain ⟨z,hz,q⟩ := run i hi le
    exact ⟨z,R.mono (by norm_num : (2:ℝ)*(↑(100:ℕ):ℝ) ≤ 200)
      ((R.domain h (by decide : 100 ≤ 200)).2 hz),q⟩
  exact R.mono (by norm_num : (2:ℝ)*200/(↑(1000:ℕ):ℝ) ≤ 1)
    (R.sharpen h (by norm_num) le_rfl (by decide) p)

theorem conjugate_run {u g : G} (hu : u ∈ L.power (R.inner 1) 4)
    {j : ℕ} (hj : 0 < j) (run : Run L (R.inner 1) g j) :
    Run L (R.inner 18) (conjugate L u g) j := by
  have su := (R.domain h (by decide : 4 ≤ 200)).2 hu
  have pu := R.four su
  have inv := R.inverse h su
  obtain ⟨a,ha,pa⟩ := run 1 le_rfl hj
  have hg : g ∈ R.inner 1 := pa.single L ▸ ha
  have powers (i : ℕ) (le : i ≤ j) : L.val (List.replicate i g) ∈ R.inner 1 := by
    by_cases e : i = 0
    · subst i; exact R.unit h zero_le_one
    obtain ⟨z,hz,q⟩ := run i (by omega) le
    rwa [product_val q]
  refine run_of_values h (fun _ hz => hz.1.1) ?_
  intro i _ le
  rw [R.toTests.conjugate_power h pu (R.four hg) (fun n hn => R.four (powers n (hn.trans le)))]
  have hx := powers i le
  have b := R.combine h su hx (total_mul h su.1.1 hx.1.1 (by decide))
    (by norm_num : (2:ℝ)*(↑(4:ℕ):ℝ)+1+2*↑(4:ℕ)*1/1000000 ≤ 9.1) (by norm_num)
  exact R.combine h b inv (total_mul h b.1.1 inv.1.1 (by decide)) (by norm_num) (by norm_num)

def factors (M : ℕ) : Set G :=
  {z | ∃ u ∈ L.power (R.inner 1) 4, ∃ x, Run L (R.inner 1) x M ∧ conjugate L u x = z}

theorem conjugate_count {N M : ℕ} (hm : 0 < M) (count : 72*N ≤ M) (w : List G)
    (len : w.length ≤ N) (mem : ∀ z ∈ w, z ∈ R.factors M) :
    L.Product w (L.val w) ∧ L.val w ∈ R.inner 1 := by
  have each (z : G) (hz : z ∈ w) : z ∈ R.inner (2*18/M) := by
    obtain ⟨u,hu,x,run,rfl⟩ := mem z hz
    exact R.sharpen h (by norm_num) (by norm_num) hm (R.conjugate_run h hu hm run)
  have e : (72:ℝ)*w.length ≤ M := by exact_mod_cast (Nat.mul_le_mul_left 72 len).trans count
  have small : 2*((w.length:ℝ)*(2*18/(M:ℝ))) ≤ 1 := by field_simp; linarith
  obtain ⟨p,hp⟩ := R.product h (by positivity) w each (by linarith)
  exact ⟨p,R.mono small hp⟩

end BGT.Local.Paths.Regular
end

-- EffectiveBGT/Quotient
noncomputable section
namespace BGT.Local.Paths
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

theorem cancellative_four (h : L.Covered K A) {V : Set G} (sub : V ⊆ L.power A 4) :
    L.Cancellative V := by
  constructor
  · intro a ha b _ c _ z hz p q
    have a12 := pad h (sub ha) (n := 12) (by decide) (by decide)
    have z60 := pad h (sub hz) (n := 72) (by decide) (by decide)
    exact L.unique (cancel_shift h a12 z60 p) (cancel_shift h a12 z60 q)
  constructor
  · intro a ha b _ c _ z hz p q
    have r := total_mul h (sub hz) (inverse_power h (sub ha) (by decide)) (by decide)
    exact (L.assoc p (L.rightInv a) r (L.right _)).symm.trans
      (L.assoc q (L.rightInv a) r (L.right _))
  intro a ha b hb x _ y _ m n
  exact L.unique (inv_mul_four h (sub ha) (sub hb) m) n

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)

abbrev Class := {c : R.I → ℝ // ∃ g ∈ R.inner 1, R.v g = c}

def rep (a : R.Class) : G := a.property.choose

theorem rep_mem (a : R.Class) : R.rep a ∈ R.inner 1 := a.property.choose_spec.1
theorem rep_vec (a : R.Class) : R.v (R.rep a) = a.val := a.property.choose_spec.2

def pi (x : G) : R.Class :=
  if hx : x ∈ R.inner 1 then ⟨R.v x,x,hx,rfl⟩
  else ⟨R.v L.e,L.e,R.unit h zero_le_one,rfl⟩

theorem pi_val {x : G} (hx : x ∈ R.inner 1) : (R.pi h x).val = R.v x := by
  rw [pi,dif_pos hx]

theorem pi_rep (a : R.Class) : R.pi h (R.rep a) = a :=
  Subtype.ext ((R.pi_val h (R.rep_mem a)).trans (R.rep_vec a))

include h in
theorem class_finite : Finite R.Class := by
  have b := R.inner_finite h 1
  have : Fintype (R.inner 1) := b.fintype
  let f : R.Class → ↥(R.inner 1) := fun x => ⟨R.rep x,R.rep_mem x⟩
  refine Finite.of_injective f ?_
  intro x y e
  apply Subtype.ext
  rw [← R.rep_vec x,← R.rep_vec y,show R.rep x = R.rep y from congrArg Subtype.val e]

def mult (a b c : R.Class) : Prop :=
  R.v (L.total (R.rep a) (R.rep b)) = c.val

def flipClass (a : R.Class) : R.Class := R.pi h (L.inv (R.rep a))

theorem flip_pi {x : G} (hx : x ∈ R.inner 1) :
    R.flipClass h (R.pi h x) = R.pi h (L.inv x) := by
  apply Subtype.ext
  rw [flipClass,pi_val h R (R.inverse h (R.rep_mem _)),pi_val h R (R.inverse h hx)]
  exact R.inv_congr h (R.rep_mem _) hx ((R.rep_vec _).trans (R.pi_val h hx))

theorem mult_iff {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1) (c : R.Class) :
    R.mult (R.pi h x) (R.pi h y) c ↔ R.v (L.total x y) = c.val := by
  unfold mult
  rw [R.mul_congr h (R.rep_mem _) (R.rep_mem _) hx hy
    ((R.rep_vec _).trans (R.pi_val h hx)) ((R.rep_vec _).trans (R.pi_val h hy))]

theorem descend {x y z : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (hz : z ∈ R.inner 1) (m : L.mul x y z) : R.mult (R.pi h x) (R.pi h y) (R.pi h z) := by
  rw [R.mult_iff h hx hy,L.total_eq m,R.pi_val h hz]

theorem lift {x y : G} {c : R.Class} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (m : R.mult (R.pi h x) (R.pi h y) c) :
    ∃ z ∈ R.inner 1, R.pi h z = c ∧ L.mul x y z := by
  have e := (R.mult_iff h hx hy c).mp m
  have hz := R.small_of_vec h (R.mul4 h hx hy) (R.rep_mem c) (e.trans (R.rep_vec c).symm)
  exact ⟨_,hz,Subtype.ext ((R.pi_val h hz).trans e),total_mul h hx.1.1 hy.1.1 (by decide)⟩

theorem lift_rep {a b c : R.Class} (m : R.mult a b c) :
    ∃ z ∈ R.inner 1, R.pi h z = c ∧ L.mul (R.rep a) (R.rep b) z :=
  R.lift h (R.rep_mem a) (R.rep_mem b) (by rwa [R.pi_rep,R.pi_rep])

def quotient : Local R.Class where
  e := R.pi h L.e
  inv := R.flipClass h
  mul := R.mult
  unique := fun m n => Subtype.ext (Eq.trans (Eq.symm m) n)
  assoc := by
    intro a b c ab bc x y p q r s
    obtain ⟨u,hu,eu,mu⟩ := R.lift_rep h p
    obtain ⟨v,hv,ev,mv⟩ := R.lift_rep h q
    obtain ⟨w,_,ew,mw⟩ := R.lift h hu (R.rep_mem c) (c := x) (by rwa [eu,R.pi_rep])
    obtain ⟨t,_,et,mt⟩ := R.lift h (R.rep_mem a) hv (c := y) (by rwa [ev,R.pi_rep])
    exact ew.symm.trans ((congrArg (R.pi h) (L.assoc mu mv mw mt)).trans et)
  left := by
    intro a
    have p := R.descend h (R.unit h zero_le_one) (R.rep_mem a) (R.rep_mem a) (L.left _)
    rwa [R.pi_rep] at p
  right := by
    intro a
    have p := R.descend h (R.rep_mem a) (R.unit h zero_le_one) (R.rep_mem a) (L.right _)
    rwa [R.pi_rep] at p
  leftInv := by
    intro a
    have p := R.descend h (R.inverse h (R.rep_mem a)) (R.rep_mem a) (R.unit h zero_le_one)
      (L.leftInv _)
    rw [R.pi_rep] at p
    exact p
  rightInv := by
    intro a
    have p := R.descend h (R.rep_mem a) (R.inverse h (R.rep_mem a)) (R.unit h zero_le_one)
      (L.rightInv _)
    rw [R.pi_rep] at p
    exact p

theorem quotient_cancel : (R.quotient h).Cancellative Set.univ := by
  have undo {a b c : R.Class} (p : R.mult a b c) :
      R.mult (R.flipClass h a) c b ∧ R.mult c (R.flipClass h b) a ∧
        R.mult (R.flipClass h b) (R.flipClass h a) (R.flipClass h c) := by
    obtain ⟨z,hz,ez,m⟩ := R.lift_rep h p
    have ha := R.rep_mem a
    have hb := R.rep_mem b
    have ia := R.inverse h ha
    have ib := R.inverse h hb
    have iz := R.inverse h hz
    have s := cancel_shift h (R.near h ha) (pad h hz.1.1 (by decide) (by decide)) m
    have q := total_mul h hz.1.1 ib.1.1 (by decide)
    have e := L.assoc m (L.rightInv _) q (L.right _)
    rw [e] at q
    have u := R.descend h ia hz hb s
    have v := R.descend h hz ib ha q
    have w := R.descend h ib ia iz (inv_mul_four h ha.1.1 hb.1.1 m)
    rw [ez,R.pi_rep] at u v
    rw [← R.flip_pi h hz,ez] at w
    exact ⟨u,v,w⟩
  refine ⟨?_,?_,?_⟩
  · intro a _ b _ c _ z _ p q
    exact (R.quotient h).unique (undo p).1 (undo q).1
  · intro a _ b _ c _ z _ p q
    exact (R.quotient h).unique (undo p).2.1 (undo q).2.1
  intro a _ b _ x _ y _ p q
  exact (R.quotient h).unique (undo p).2.2 q

/-- The window, normal subgroup, and quotient product graph required
by Definition 2.9. Classes are represented by their coefficient vectors. -/
def quotientData : L.QuotientData R.Class where
  H := (R.inner_finite h 0).toFinset
  V := R.inner 20
  W := R.inner 1
  groupH := by rw [Set.Finite.coe_toFinset]; exact R.kernel_group h
  inW := by rw [Set.Finite.coe_toFinset]; exact R.mono zero_le_one
  inV := R.mono (by norm_num)
  symV := R.symm h (by norm_num)
  symW := R.symm h zero_le_one
  cancel := cancellative_four h (fun _ hx => hx.1.1)
  normal := by
    intro a ha x hx z _ p
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact R.kernel_normal h ha hx p
  six := by
    have d := R.domain h (by decide : 6 ≤ 200)
    exact ⟨d.1,d.2.trans (R.mono (by norm_num))⟩
  saturated := by rw [Set.Finite.coe_toFinset]; exact R.saturated h
  quotient := R.quotient h
  qcancel := R.quotient_cancel h
  π := R.pi h
  onto := fun a => ⟨_,R.rep_mem a,R.pi_rep h a⟩
  identity := rfl
  inverse := fun _ hx => (R.flip_pi h hx).symm
  fibers := by
    intro x hx y hy
    rw [Subtype.ext_iff,R.pi_val h hx,R.pi_val h hy,R.diff_iff h hx hy]
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun p => ⟨_,p,total_mul h hx.1.1 (R.inverse h hy).1.1 (by decide)⟩,
      fun ⟨_,p,m⟩ => (L.total_eq m).symm ▸ p⟩
  graph := by
    intro a b c
    constructor
    · intro m
      obtain ⟨z,hz,ez,p⟩ := R.lift_rep h m
      exact ⟨_,R.rep_mem a,_,R.rep_mem b,z,hz,R.pi_rep h a,R.pi_rep h b,ez,p⟩
    rintro ⟨x,hx,y,hy,z,hz,rfl,rfl,rfl,m⟩
    exact R.descend h hx hy hz m

end Regular
end BGT.Local.Paths
end

-- EffectiveBGT/FirstChart
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

/-- Before any central quotient we have a stronger binary estimate. -/
structure Initial (L : Local G) where
  finite : Finite G
  cancel : L.Cancellative Set.univ
  I : Type
  v : G → I → ℝ
  d : G → ℝ
  nn : ∀ x, 0 ≤ d x
  zero : ∀ x, d x = 0 ↔ x = L.e
  inv : ∀ x, d (L.inv x) = d x
  coord : ∀ x i, |v x i| ≤ d x
  sup : ∀ x c, 0 ≤ c → (∀ i, |v x i| ≤ c) → d x ≤ c
  binary : ∀ {x y}, d x + d y ≤ 5 → L.mul x y (L.total x y)
  error : ∀ {x y z}, L.mul x y z → ∀ i, |v z i - v x i - v y i| ≤ d x * d y / 1000000

namespace Initial
variable (C : Initial L)

theorem bound {x y z : G} (m : L.mul x y z) :
    C.d z ≤ C.d x + C.d y + C.d x * C.d y / 1000000 := by
  have a := C.nn x
  have b := C.nn y
  apply C.sup _ _ (by positivity)
  intro i
  obtain ⟨p,q⟩ := abs_le.mp (C.error m i)
  obtain ⟨e,f⟩ := abs_le.mp (C.coord x i)
  obtain ⟨u,v⟩ := abs_le.mp (C.coord y i)
  exact abs_le.mpr ⟨by linarith only [p,e,u],by linarith only [q,f,v]⟩

theorem word (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ 2*weightSum C.d w ∧
    ∀ i, |C.v (L.val w) i - weightSum (fun x => C.v x i) w| ≤ (weightSum C.d w)^2/1000 := by
  induction w with
  | nil =>
    have e := (C.zero L.e).mpr rfl
    simp [val,e,fun i => abs_nonpos_iff.mp ((C.coord _ i).trans_eq e)]
  | cons x w ih =>
    rw [weightSum_cons] at le ⊢
    have nx := C.nn x
    have ny := weightSum_nn C.nn w
    obtain ⟨b,est⟩ := ih (by linarith)
    have m := C.binary (x := x) (y := L.val w) (by linarith)
    have bd := mul_le_mul_of_nonneg_left b nx
    constructor
    · change C.d (L.total x (L.val w)) ≤ _
      refine (C.bound m).trans ?_
      nlinarith
    intro i
    rw [weightSum_cons]
    change |C.v (L.total x (L.val w)) i - _| ≤ _
    obtain ⟨p,q⟩ := abs_le.mp (C.error m i)
    obtain ⟨u,v⟩ := abs_le.mp (est i)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg nx ny]

theorem bracket (x y : G) (le : C.d x + C.d y ≤ 1/10) :
    ∃ z, L.mul (L.total y x) z (L.total x y) ∧ C.d z ≤ C.d x * C.d y := by
  let a := L.total y x
  let b := L.total x y
  let z := L.total (L.inv a) b
  have nx := C.nn x
  have ny := C.nn y
  have p := C.binary (x := y) (y := x) (by linarith)
  have q := C.binary (x := x) (y := y) (by linarith)
  have na : C.d a ≤ 1/5 := (C.bound p).trans (by nlinarith)
  have nb : C.d b ≤ 1/5 := (C.bound q).trans (by nlinarith)
  have r : L.mul (L.inv a) b z := C.binary (by rw [C.inv]; linarith)
  have nz := C.nn z
  have s := C.bound r
  rw [C.inv] at s
  have t := C.binary (x := a) (y := z) (by nlinarith [C.nn a,C.nn b])
  rw [← L.assoc (L.rightInv a) r (L.left b) t] at t
  refine ⟨z,t,?_⟩
  have u : C.d z ≤ 2*C.d x*C.d y/1000000 + C.d a*C.d z/1000000 := by
    have := C.nn a
    apply C.sup _ _ (by positivity)
    intro i
    obtain ⟨a1,a2⟩ := abs_le.mp (C.error p i)
    obtain ⟨b1,b2⟩ := abs_le.mp (C.error q i)
    obtain ⟨c1,c2⟩ := abs_le.mp (C.error t i)
    unfold a b at c1 c2
    unfold a
    rw [abs_le]
    constructor <;> linarith only [a1,a2,b1,b2,c1,c2]
  linarith only [u,mul_le_mul_of_nonneg_right na nz,nz]

def chart : Chart L where
  finite := C.finite
  cancel := C.cancel
  I := C.I
  v := C.v
  d := C.d
  nn := C.nn
  zero := C.zero
  inv := C.inv
  coord := C.coord
  sup := C.sup
  binary := C.binary
  estimate := fun w le => (C.word w le).2
  bracket := C.bracket

end Initial

namespace Paths.Regular
variable {A : Finset G} {K : Budget} (h : L.Covered K A) (R : Regular L A K)

def size (x : R.Class) := 10 * R.t (R.rep x)

theorem size_pi {x : G} (hx : x ∈ R.inner 1) : R.size (R.pi h x) = 10 * R.t x := by
  rw [size,R.length_congr (R.near h (R.rep_mem _)) (R.near h hx)
    ((R.rep_vec _).trans (R.pi_val h hx))]

include h in
theorem size_nn (x : R.Class) : 0 ≤ R.size x :=
  mul_nonneg (by norm_num) (R.nn (R.near h (R.rep_mem x)))

theorem size_zero (x : R.Class) : R.size x = 0 ↔ x = (R.quotient h).e := by
  constructor
  · intro e
    unfold size at e
    have z := (mul_eq_zero.mp e).resolve_left (by norm_num)
    apply Subtype.ext
    change x.val = (R.pi h L.e).val
    rw [R.pi_val h (R.unit h zero_le_one),← R.rep_vec x]
    funext i
    exact (abs_nonpos_iff.mp ((R.coord (R.near h (R.rep_mem x)) i).trans_eq z)).trans
      (R.zero_v h i).symm
  rintro rfl
  change R.size (R.pi h L.e) = _
  rw [R.size_pi h (R.unit h zero_le_one),R.zero_t h,mul_zero]

theorem size_binary {x y : R.Class} (le : R.size x + R.size y ≤ 5) :
    (R.quotient h).mul x y ((R.quotient h).total x y) := by
  have hx := R.rep_mem x
  have hy := R.rep_mem y
  have nx := R.nn (R.near h hx)
  have ny := R.nn (R.near h hy)
  unfold size at le
  have ax : R.rep x ∈ R.inner (1/2) := ⟨hx.1,by linarith⟩
  have ay : R.rep y ∈ R.inner (1/2) := ⟨hy.1,by linarith⟩
  have m := total_mul h hx.1.1 hy.1.1 (by decide)
  have b := R.combine h (c := 1) (show R.rep x ∈ R.inner (R.t (R.rep x)) from ⟨hx.1,le_rfl⟩)
    (show R.rep y ∈ R.inner (R.t (R.rep y)) from ⟨hy.1,le_rfl⟩) m
    (by nlinarith [ax.2,ay.2]) (by norm_num)
  have r := R.descend h hx hy b m
  rw [R.pi_rep,R.pi_rep] at r
  rw [(R.quotient h).total_eq r]
  exact r

def initial : Initial (R.quotient h) where
  finite := R.class_finite h
  cancel := R.quotient_cancel h
  I := R.I
  v := fun x i => 10*x.val i
  d := R.size
  nn := R.size_nn h
  zero := R.size_zero h
  inv := by
    intro x
    change R.size (R.pi h (L.inv (R.rep x))) = _
    rw [R.size_pi h (R.inverse h (R.rep_mem _)),R.sym (R.near h (R.rep_mem _))]
    rfl
  coord := by
    intro x i
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10),← R.rep_vec x]
    exact mul_le_mul_of_nonneg_left (R.coord (R.near h (R.rep_mem x)) i) (by norm_num)
  sup := by
    intro x c hc b
    change 10*R.t (R.rep x) ≤ c
    rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
    apply R.sup (by positivity)
    intro i
    rw [R.rep_vec,le_div_iff₀ (by norm_num : (0:ℝ) < 10),mul_comm]
    simpa [abs_mul] using b i
  binary := R.size_binary h
  error := by
    intro x y z m i
    obtain ⟨a,ha,ea,p⟩ := R.lift_rep h m
    have e := R.error (R.four (R.rep_mem x)) (R.four (R.rep_mem y)) p i
    rw [← ea,R.pi_val h ha,← R.rep_vec x,← R.rep_vec y,← mul_sub,← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 10)]
    have nx := R.nn (R.near h (R.rep_mem x))
    have ny := R.nn (R.near h (R.rep_mem y))
    unfold size
    linarith only [e,mul_nonneg nx ny]

def chart : Chart (R.quotient h) := (R.initial h).chart

end Paths.Regular
end BGT.Local
end

-- EffectiveBGT/Packing
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

namespace Chart
variable (C : Chart L)
def dist (x y : G) := C.d (L.total (L.inv x) y)

def Packed (a s : ℝ) {α : Type} (f : α → G) : Prop :=
  (∀ i, C.d (f i) ≤ a) ∧ ∀ i j, C.dist (f i) (f j) < s → i = j

def HalfPacking (P : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/10 → ∀ {α : Type} [Fintype α] (f : α → G),
    C.Packed a (a/2) f → Fintype.card α ≤ P

theorem pair_error {x y : G} (le : C.d x + C.d y ≤ 1) (i : C.I) :
    |C.v (L.total x y) i - C.v x i - C.v y i| ≤ (C.d x + C.d y)^2 / 1000 := by
  rw [sub_sub]
  simpa [val,L.total_eq (L.right y)] using C.estimate [x,y] (by simpa) i

theorem inv_error (x : G) (le : 2*C.d x ≤ 1) (i : C.I) :
    |C.v (L.inv x) i + C.v x i| ≤ (2*C.d x)^2/1000 := by
  have b := C.pair_error (x := L.inv x) (y := x) (by rw [C.inv]; linarith) i
  rw [L.total_eq (L.leftInv _),C.zero_v,sub_sub,zero_sub,abs_neg,C.inv,← two_mul] at b
  exact b

theorem dist_small {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {x y : G}
    (hx : C.d x ≤ a) (hy : C.d y ≤ a)
    (close : ∀ i, |C.v x i - C.v y i| ≤ a/4) : C.dist x y < a/2 := by
  refine lt_of_le_of_lt (C.sup _ (a/3) (by positivity) ?_) (by linarith)
  intro i
  have b := C.pair_error (x := L.inv x) (y := y) (by rw [C.inv]; linarith) i
  rw [C.inv] at b
  have nx := C.nn x
  have ny := C.nn y
  have e := pow_le_pow_left₀ (add_nonneg nx ny) (add_le_add hx hy) 2
  obtain ⟨p,q⟩ := abs_le.mp b
  obtain ⟨r,s⟩ := abs_le.mp (C.inv_error x (by linarith) i)
  obtain ⟨u,v⟩ := abs_le.mp (close i)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left le pos.le]

theorem amplify {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {x y : G}
    (hx : C.d x ≤ a) (hy : C.d y ≤ a)
    {k : ℕ} (low : 1/20 ≤ (k:ℝ)*a) (high : (k:ℝ)*a ≤ 1/10)
    (close : ∀ i, |C.v (L.val (List.replicate k x)) i -
      C.v (L.val (List.replicate k y)) i| ≤ 1/200) :
    C.dist x y < a/2 := by
  apply C.dist_small pos le hx hy
  intro i
  have p (z : G) (hz : C.d z ≤ a) :
      |C.v (L.val (List.replicate k z)) i - k*C.v z i| ≤ 1/100000 := by
    have d := (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)).trans high
    have b := C.estimate (List.replicate k z) (by rw [weightSum_replicate]; linarith) i
    rw [weightSum_replicate,weightSum_replicate] at b
    exact b.trans (by nlinarith [pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (C.nn z)) d 2])
  have kp : 0 < (k:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (k:ℝ)*a) pos.le
  apply le_of_mul_le_mul_left _ kp
  rw [← abs_of_pos kp,← abs_mul,abs_of_pos kp,abs_le]
  obtain ⟨b,c⟩ := abs_le.mp (p x hx)
  obtain ⟨d,e⟩ := abs_le.mp (p y hy)
  obtain ⟨s,t⟩ := abs_le.mp (close i)
  constructor <;> linarith

theorem amplify_family {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10)
    {α : Type} {f : α → G} (p : C.Packed a (a/2) f) :
    ∃ g : α → G, (∀ i, C.d (g i) ≤ 1/5) ∧
      ∀ i j, (∀ k, |C.v (g i) k - C.v (g j) k| ≤ 1/200) → i = j := by
  let k := ⌊(1/10:ℝ)/a⌋₊
  have b : 1 ≤ (1/10:ℝ)/a := (one_le_div pos).mpr le
  have hi : (k:ℝ)*a ≤ 1/10 := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have hk : 1 ≤ k := Nat.le_floor (by simpa using b)
  have l : 1/10 < ((k:ℝ)+1)*a := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have u := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast hk) pos.le
  have lo : 1/20 ≤ (k:ℝ)*a := by linarith
  refine ⟨fun i => L.val (List.replicate k (f i)),?_,fun i j e =>
    p.2 i j (C.amplify pos le (p.1 i) (p.1 j) lo hi e)⟩
  intro i
  have d := (mul_le_mul_of_nonneg_left (p.1 i) (Nat.cast_nonneg k)).trans hi
  refine (C.short _ ?_).trans ?_ <;> rw [weightSum_replicate] <;> linarith

end Chart

namespace Paths
open Spectral
variable {A : Finset G} {K : Budget}

def densityScale (K : Budget) (a : ℝ) := ⌈10 * stretch K * scale K / a⌉₊ + 1
def densityCount (K : Budget) (a : ℝ) := coverCount K (densityScale K a)
def packingCount (K : Budget) := H K * densityCount K (1/1000)

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)
include h

theorem small_density {a : ℝ} (ha : 0 < a) {B : Finset G}
    (sub : R.inner (a/10) ⊆ B) : A.card ≤ densityCount K a * B.card := by
  let n := densityScale K a
  have hn : 0 < n := Nat.succ_pos _
  have s := (stretch_spec K).1
  have p := scale_pos K
  have b : 10*stretch K*scale K/a ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Nat.le_succ _))
  apply R.toTests.ball_size h hn
  intro x hx
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have le : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one
  have q := R.toTests.ball_mono le hx
  apply sub
  refine ⟨q,(R.upper (pad h q.1 (by decide) (by decide))).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans ?_
  rw [div_le_iff₀ ha] at b
  field_simp
  linarith

theorem packing_shift {x y : R.Class} (hx : R.size x ≤ 1/5) (hy : R.size y ≤ 1/5)
    {a b : G} (ha : a ∈ R.inner (1/1000/10)) (hb : b ∈ R.inner (1/1000/10))
    (eq : L.total (R.rep x) a = L.total (R.rep y) b) (i : R.I) :
    |10*x.val i - 10*y.val i| ≤ 1/200 := by
  have est (z : R.Class) (hz : R.size z ≤ 1/5) (c : G) (hc : c ∈ R.inner (1/1000/10)) :
      |R.v (L.total (R.rep z) c) i - z.val i| ≤ 1/5000 := by
    have m := total_mul h (R.rep_mem z).1.1 hc.1.1 (by decide)
    have t := R.error (R.four (R.rep_mem z)) (R.four hc) m i
    rw [R.rep_vec] at t
    have u := (R.coord (R.near h hc) i).trans hc.2
    have d := mul_le_mul (by unfold size at hz; linarith : R.t (R.rep z) ≤ 1/50)
      hc.2 (R.nn (R.near h hc)) (by norm_num)
    rw [abs_le] at u t ⊢
    constructor <;> linarith only [d,t.1,t.2,u.1,u.2]
  have p := est x hx a ha
  have q := est y hy b hb
  rw [eq] at p
  rw [abs_le] at p q ⊢
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

theorem packing (_hK : 1 ≤ K.base) : (R.chart h).HalfPacking (packingCount K) := by
  intro a pos le α inst f hf
  obtain ⟨g,bound,sep⟩ := (R.chart h).amplify_family pos le hf
  let B := (R.inner_finite h (1/1000/10)).toFinset
  have sub : (B : Set G) = R.inner (1/1000/10) := Set.Finite.coe_toFinset _
  have size := R.small_density h (a := 1/1000) (by norm_num) (B := B) sub.ge
  obtain ⟨W,large,limit⟩ := growth h 23 (by decide)
  have mem (x : ↥B) : x.val ∈ R.inner (1/1000/10) := sub ▸ x.property
  have into (x : α × ↥B) : L.total (R.rep (g x.1)) x.2.val ∈ W := by
    have p := (R.rep_mem (g x.1)).1.1
    have q := (mem x.2).1.1
    exact large (pad h (joined h p q (by decide) (total_mul h p q (by decide)))
      (by decide) (by decide))
  let F : α × ↥B → ↥W := fun x => ⟨_,into x⟩
  have inj : Function.Injective F := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have e : L.total (R.rep (g i)) u.val = L.total (R.rep (g j)) v.val := congrArg Subtype.val eq
    have ij := sep i j (R.packing_shift h (bound i) (bound j) (mem u) (mem v) e)
    subst j
    have p := (R.rep_mem (g i)).1.1
    have m := total_mul h p (mem u).1.1 (by decide)
    have n := total_mul h p (mem v).1.1 (by decide)
    rw [e] at m
    have r := pad h (joined h p (mem v).1.1 (by decide) n) (n := 72) (by decide) (by decide)
    have s := pad h p (n := 12) (by decide) (by decide)
    exact Prod.ext rfl (Subtype.ext (L.unique (cancel_shift h s r m) (cancel_shift h s r n)))
  have count := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at count
  have w : W.card ≤ H K * A.card := by
    exact_mod_cast limit
  have p : 0 < A.card := Finset.card_pos.mpr ⟨_,h.1.1⟩
  apply Nat.le_of_mul_le_mul_right _ p
  exact (Nat.mul_le_mul_left _ size).trans (by
    unfold packingCount
    rw [← mul_assoc,mul_right_comm,mul_right_comm (H K)]
    exact Nat.mul_le_mul_right _ (count.trans w))

end Regular
end Paths
end BGT.Local
end

-- EffectiveBGT/Dyadic
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} (C : Chart L)

/-- Uniform packing at dyadic scales. Central removal consumes one
unit of D and can increase the leading coefficient P. -/
def Packing (D P : ℕ) : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1/10 → ∀ {α : Type} [Fintype α] (f : α → G),
    C.Packed a (a/2^n) f → Fintype.card α ≤ P * (2^n)^D

theorem inv_total {x y : G} (le : C.d x + C.d y ≤ 1) :
    L.inv (L.total x y) = L.total (L.inv y) (L.inv x) := by
  have p := C.binary (x := x) (y := y) (by linarith)
  have q := C.binary (x := L.inv y) (y := L.inv x) (by rw [C.inv,C.inv]; linarith)
  exact C.cancel.2.2 _ trivial _ trivial _ trivial _ trivial p q

theorem dist_symm {x y : G} (le : C.d x + C.d y ≤ 1) : C.dist x y = C.dist y x := by
  unfold dist
  rw [← C.inv (L.total _ _),C.inv_total (by rw [C.inv]; exact le),
    inverse_of_left (L.rightInv _)]

theorem left_undo {x y : G} (le : 2*C.d x + C.d y ≤ 1) :
    L.total (L.inv x) (L.total x y) = y := by
  rw [← C.assoc (by rw [C.inv]; linarith),L.total_eq (L.leftInv _),L.total_eq (L.left _)]

theorem left_isometry {x y z : G} (le : 3*C.d x + 2*C.d y + 2*C.d z ≤ 1) :
    C.dist (L.total x y) (L.total x z) = C.dist y z := by
  have p := C.nn x
  have q := C.nn y
  have r := C.nn z
  have b := C.total_le (x := x) (y := z) (by linarith)
  unfold dist
  rw [C.inv_total (by linarith),C.assoc (by rw [C.inv,C.inv]; linarith),
    C.left_undo (by linarith)]

theorem cover_at {a s : ℝ} (pos : 0 < s) (le : a ≤ 1/10) {α : Type} [Fintype α]
    (f : α → G) (small : ∀ i, C.d (f i) ≤ a) :
    ∃ B : Finset α, C.Packed a s (fun i : ↥B => f i.val) ∧
      ∀ i, ∃ j ∈ B, C.dist (f j) (f i) < s := by
  let ok := fun B : Finset α => ∀ i ∈ B, ∀ j ∈ B, C.dist (f i) (f j) < s → i = j
  let S := univ.filter ok
  have emp : ∅ ∈ S := mem_filter.mpr ⟨mem_univ _,by simp [ok]⟩
  obtain ⟨B,hB,maximal⟩ := exists_max_image S Finset.card ⟨_,emp⟩
  have sep := (mem_filter.mp hB).2
  refine ⟨B,⟨fun i => small _,fun i j d => Subtype.ext (sep i i.property j j.property d)⟩,?_⟩
  intro i
  by_contra! away
  have out : i ∉ B := by
    intro hi
    have d := away i hi
    rw [dist,L.total_eq (L.leftInv _),C.unit] at d
    linarith
  have add : insert i B ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj k hk near
    rcases mem_insert.mp hj with rfl|u <;> rcases mem_insert.mp hk with rfl|v
    · rfl
    · rw [C.dist_symm (by linarith [small j,small k])] at near
      exact False.elim (not_lt_of_ge (away k v) near)
    · exact False.elim (not_lt_of_ge (away j u) near)
    exact sep j u k v near
  have b := maximal _ add
  rw [card_insert_of_notMem out] at b
  omega

theorem cover {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {α : Type} [Fintype α]
    (f : α → G) (small : ∀ i, C.d (f i) ≤ a) :
    ∃ B : Finset α, C.Packed a (a/2) (fun i : ↥B => f i.val) ∧
      ∀ i, ∃ j ∈ B, C.dist (f j) (f i) < a/2 := by
  exact C.cover_at (by positivity) le f small

theorem dyadic_of_le_pow {P D : ℕ} (p : C.HalfPacking P) (hD : P ≤ 2^D) :
    C.Packing D P := by
  intro n
  induction n with
  | zero =>
    intro a pos le α inst f hf
    simp only [pow_zero,one_pow,mul_one]
    exact p a pos le f ⟨hf.1,fun i j lt => hf.2 i j (by simp; linarith)⟩
  | succ n ih =>
    intro a pos le α inst f hf
    obtain ⟨B,pk,cover⟩ := C.cover pos le f hf.1
    have card : B.card ≤ P := by simpa using p a pos le _ pk
    have sub (j : α) : (univ.filter (fun i => C.dist (f j) (f i) < a/2)).card ≤ P*(2^n)^D := by
      let S := univ.filter (fun i => C.dist (f j) (f i) < a/2)
      let g := fun i : ↥S => L.total (L.inv (f j)) (f i)
      have pack : C.Packed (a/2) (a/2/2^n) g := by
        refine ⟨fun i => (mem_filter.mp i.property).2.le,?_⟩
        intro u v near
        have e : C.dist (g u) (g v) = C.dist (f u.val) (f v.val) := by
          apply C.left_isometry
          rw [C.inv]
          linarith [hf.1 j,hf.1 u,hf.1 v]
        rw [e,div_div] at near
        exact Subtype.ext (hf.2 _ _ (by rw [pow_succ']; exact near))
      simpa only [Fintype.card_coe] using ih (a/2) (by positivity) (by linarith) g pack
    have bound : Fintype.card α ≤ ∑ j ∈ B, (univ.filter (fun i => C.dist (f j) (f i) < a/2)).card := by
      simp only [card_filter]
      rw [sum_comm]
      have e : Fintype.card α = ∑ _ : α, (1:ℕ) := by simp
      rw [e]
      apply sum_le_sum
      intro i _
      obtain ⟨j,hj,b⟩ := cover i
      exact le_trans (by simp [b]) (single_le_sum (f := fun k => if C.dist (f k) (f i) < a/2 then (1:ℕ) else 0) (by intros; omega) hj)
    calc
      _ ≤ _ := bound
      _ ≤ ∑ _ ∈ B, P * (2^n)^D := sum_le_sum fun j _ => sub j
      _ = B.card * (P*(2^n)^D) := by rw [sum_const,smul_eq_mul]
      _ ≤ 2^D * (P*(2^n)^D) := Nat.mul_le_mul_right _ (card.trans hD)
      _ = _ := by rw [pow_succ,mul_pow]; ring

/-- A half-scale cover costs at most one factor of P per halving. -/
theorem dyadic_clog {P : ℕ} (p : C.HalfPacking P) :
    C.Packing (Nat.clog 2 P) P :=
  C.dyadic_of_le_pow p (Nat.le_pow_clog (by decide) P)

theorem dyadic {P : ℕ} (p : C.HalfPacking P) : C.Packing P P :=
  C.dyadic_of_le_pow p Nat.lt_two_pow_self.le

end BGT.Local.Chart
end

-- EffectiveBGT/Powers
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} (L : Local G)

def block (u : G) (k : ℤ) := List.replicate k.natAbs (if 0 ≤ k then u else L.inv u)
def zpower (u : G) (k : ℤ) := L.val (L.block u k)

@[simp] theorem block_nat (x : G) (n : ℕ) :
    L.block x n = List.replicate n x := by simp [block]
@[simp] theorem block_neg_nat (x : G) (n : ℕ) :
    L.block x (-(n:ℤ)) = List.replicate n (L.inv x) := by
  cases n with
  | zero => simp [block]
  | succ n => rw [block,Int.natAbs_neg,Int.natAbs_natCast,if_neg (by omega)]
@[simp] theorem zpower_zero (x : G) : L.zpower x 0 = L.e := rfl
@[simp] theorem zpower_one (x : G) : L.zpower x 1 = x := L.total_eq (L.right _)

theorem zpower_nat_step (x : G) (n : ℕ) :
    L.zpower x (n+1) = L.total x (L.zpower x n) := by
  rw [← Int.natCast_succ,zpower,zpower,block_nat,block_nat,List.replicate_succ]
  rfl

theorem zpower_neg_step (x : G) (n : ℕ) :
    L.zpower x (-↑n-1) = L.total (L.inv x) (L.zpower x (-↑n)) := by
  rw [show -(n:ℤ)-1 = -↑(n+1:ℕ) by omega,zpower,zpower,block_neg_nat,block_neg_nat,
    List.replicate_succ]
  rfl

namespace Chart
variable {L} (C : Chart L)

def bill (u : G) (k : ℤ) := |(k:ℝ)| * C.d u

theorem bill_nn (u : G) (k : ℤ) : 0 ≤ C.bill u k := mul_nonneg (abs_nonneg _) (C.nn _)
@[simp] theorem bill_nat (u : G) (n : ℕ) : C.bill u n = n*C.d u := by simp [bill]
@[simp] theorem bill_neg (u : G) (k : ℤ) : C.bill u (-k) = C.bill u k := by simp [bill]
@[simp] theorem bill_zero (u : G) : C.bill u 0 = 0 := by simp [bill]
@[simp] theorem bill_one (u : G) : C.bill u 1 = C.d u := by simp [bill]

theorem bill_add (u : G) (k l : ℤ) : C.bill u (k+l) ≤ C.bill u k + C.bill u l := by
  simp only [bill,Int.cast_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (C.nn _)

theorem bill_ge {k : ℤ} (ne : k ≠ 0) (u : G) : C.d u ≤ C.bill u k := by
  have b : (1:ℝ) ≤ k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ne
  rw [Nat.cast_natAbs,Int.cast_abs] at b
  exact le_mul_of_one_le_left (C.nn _) b

@[simp] theorem cost_block (u : G) (k : ℤ) : weightSum C.d (L.block u k) = C.bill u k := by
  rw [block,weightSum_replicate,Nat.cast_natAbs,Int.cast_abs,bill]
  split <;> simp [C.inv]

theorem power_le {u : G} {k : ℤ} (le : C.bill u k ≤ 1) :
    C.d (L.zpower u k) ≤ 2*C.bill u k := by
  have hs := C.short (L.block u k) (by rwa [cost_block])
  rw [cost_block] at hs
  exact hs

theorem power_ge {u : G} {k : ℤ} (le : C.bill u k ≤ 1) :
    99/100*C.bill u k ≤ C.d (L.zpower u k) := by
  have e : (k.natAbs:ℝ)*C.d (if 0 ≤ k then u else L.inv u) = C.bill u k := by
    rw [Nat.cast_natAbs,Int.cast_abs,bill]
    split <;> simp [C.inv]
  rw [← e,← mul_assoc]
  exact C.power_lower _ _ (e.le.trans le)

theorem power_succ (u : G) (k : ℤ) (le : C.d u + C.bill u k ≤ 1/5) :
    L.zpower u (1+k) = L.total u (L.zpower u k) := by
  cases k with
  | ofNat n => rw [add_comm]; exact L.zpower_nat_step u n
  | negSucc n =>
    have e : (Int.negSucc n) = -(n:ℤ)-1 := by omega
    rw [e,show 1+(-(n:ℤ)-1) = -(n:ℤ) by omega,L.zpower_neg_step]
    rw [Int.negSucc_eq,← Int.natCast_succ,C.bill_neg,C.bill_nat,Nat.cast_succ] at le
    have d := C.nn u
    have b := C.power_le (u := u) (k := -(n:ℤ)) (by rw [bill_neg,bill_nat]; nlinarith)
    rw [bill_neg,bill_nat] at b
    rw [← C.assoc (by rw [C.inv]; nlinarith),L.total_eq (L.rightInv _),L.total_eq (L.left _)]

theorem power_pred (u : G) (k : ℤ) (le : C.d u + C.bill u k ≤ 1/5) :
    L.zpower u (-1+k) = L.total (L.inv u) (L.zpower u k) := by
  by_cases a : k ≤ 0
  · obtain ⟨n,e⟩ : ∃ n : ℕ, k = -(n:ℤ) := ⟨(-k).toNat,by omega⟩
    rw [e,show -1+ -(n:ℤ) = -↑n-1 by omega,L.zpower_neg_step]
  obtain ⟨n,e⟩ : ∃ n : ℕ, k = n+1 := ⟨(k-1).toNat,by omega⟩
  rw [e,show -1+((n:ℤ)+1) = (n:ℤ) by omega,L.zpower_nat_step]
  rw [e,← Int.natCast_succ,bill_nat,Nat.cast_succ] at le
  have d := C.nn u
  have b := C.power_le (u := u) (k := n) (by rw [bill_nat]; nlinarith)
  rw [bill_nat] at b
  rw [C.left_undo (by nlinarith)]

theorem power_add {u : G} {k l : ℤ} (le : C.bill u k + C.bill u l ≤ 1/5) :
    L.total (L.zpower u k) (L.zpower u l) = L.zpower u (k+l) := by
  have d := C.nn u
  have a := C.bill_nn u l
  have b := C.power_le (u := u) (k := l) (by linarith [C.bill_nn u k])
  induction k using Int.induction_on with
  | zero => rw [zpower_zero,L.total_eq (L.left _),zero_add]
  | succ n ih =>
    have e : C.bill u (↑n+1) = C.bill u n + C.d u := by
      rw [← Int.natCast_succ,bill_nat,bill_nat,Nat.cast_succ]; ring
    rw [e] at le
    have r := C.power_le (u := u) (k := n) (by linarith)
    rw [zpower_nat_step,C.assoc (by linarith [C.bill_nn u n]),ih (by linarith),
      show (n:ℤ)+1+l = 1+(n+l) by omega,C.power_succ u _ (by linarith [C.bill_add u n l])]
  | pred n ih =>
    have e : C.bill u (-↑n-1) = C.bill u (-↑n) + C.d u := by
      rw [show -(n:ℤ)-1 = -↑(n+1:ℕ) by omega,bill_neg,bill_neg,bill_nat,bill_nat,Nat.cast_succ]; ring
    rw [e] at le
    have r := C.power_le (u := u) (k := -(n:ℤ)) (by linarith)
    rw [zpower_neg_step,C.assoc (by rw [C.inv]; linarith [C.bill_nn u (-↑n)]),ih (by linarith),
      show -(n:ℤ)-1+l = -1+(-↑n+l) by omega,C.power_pred u _ (by linarith [C.bill_add u (-↑n) l])]

theorem power_neg {u : G} {k : ℤ} (le : C.bill u k ≤ 1/10) :
    L.inv (L.zpower u k) = L.zpower u (-k) := by
  have p := C.power_le (le.trans (by norm_num))
  have b := C.power_le (u := u) (k := -k) (by rw [bill_neg]; linarith)
  rw [bill_neg] at b
  have m := C.binary (x := L.zpower u (-k)) (y := L.zpower u k) (by linarith)
  rw [C.power_add (by rw [bill_neg]; linarith),neg_add_cancel,zpower_zero] at m
  exact inverse_of_left m

end Chart
end BGT.Local
end

-- EffectiveBGT/Central
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

structure Direction (C : Chart L) where
  u : G
  ne : u ≠ L.e
  minimal : ∀ x, x ≠ L.e → C.d u ≤ C.d x
  small : C.d u ≤ 1/10000

theorem direction_of_small (C : Chart L) {x : G} (ne : x ≠ L.e) (hx : C.d x ≤ 1/10000) :
    ∃ U : C.Direction, C.d U.u ≤ C.d x := by
  have := C.finite
  have : Fintype G := Fintype.ofFinite G
  let B := Finset.univ.filter (fun y => y ≠ L.e)
  obtain ⟨u,hu,min⟩ := Finset.exists_min_image B C.d
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  have b := min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
  exact ⟨⟨u,(Finset.mem_filter.mp hu).2,
    fun y hy => min y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩),b.trans hx⟩,b⟩

namespace Direction
variable (U : C.Direction)

theorem pos : 0 < C.d U.u := (C.nn _).lt_of_ne (Ne.symm (mt (C.zero _).mp U.ne))

theorem central {u x : G} (e : C.d u = C.d U.u) (hx : C.d x ≤ 1/1000) :
    L.total u x = L.total x u := by
  obtain ⟨z,m,b⟩ := C.bracket u x (by linarith [U.small])
  have ez : z = L.e := by
    by_contra ne
    have ub := mul_le_mul_of_nonneg_left hx U.pos.le
    rw [e] at b
    linarith only [ub,b,U.minimal z ne,U.pos]
  rw [ez] at m
  exact L.unique m (L.right _)

theorem power_central {k : ℤ} {x : G} (le : C.bill U.u k ≤ 1/100)
    (hx : C.d x ≤ 1/1000) : L.total (L.zpower U.u k) x = L.total x (L.zpower U.u k) := by
  have aux (u : G) (e : C.d u = C.d U.u) (n : ℕ) (b : (n:ℝ)*C.d u ≤ 1/100) :
      L.total (L.val (List.replicate n u)) x = L.total x (L.val (List.replicate n u)) := by
    induction n with
    | zero => exact (L.total_eq (L.left _)).trans (L.total_eq (L.right _)).symm
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at b
      have p := C.nn u
      have f := C.short (List.replicate n u) (by rw [weightSum_replicate]; linarith)
      rw [weightSum_replicate] at f
      have d := U.small
      rw [List.replicate_succ]
      change L.total (L.total u (L.val (List.replicate n u))) x = L.total x (L.total u (L.val (List.replicate n u)))
      rw [C.assoc (by linarith),ih (by linarith),← C.assoc (by linarith),
        U.central e hx,C.assoc (by linarith)]
  unfold zpower block
  apply aux
  · split <;> simp [C.inv]
  · rw [Nat.cast_natAbs,Int.cast_abs]
    split <;> simpa only [C.inv, bill] using le

/-- Equality in the central quotient, also used to compare products
that temporarily leave the ball of chosen representatives. -/
def Related (x y : G) : Prop :=
  ∃ k : ℤ, C.bill U.u k ≤ 1/100 ∧ L.total x (L.zpower U.u k) = y

theorem refl (x : G) : U.Related x x :=
  ⟨0,by simp,by rw [zpower_zero,L.total_eq (L.right _)]⟩

theorem symm {x y : G} (hx : C.d x ≤ 1/1000) (r : U.Related x y) : U.Related y x := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  have p' := C.power_le (u := U.u) (k := -k) (by rw [bill_neg]; linarith)
  rw [bill_neg] at p'
  refine ⟨-k,by rwa [bill_neg],?_⟩
  rw [C.assoc (by linarith),C.power_add (by rw [bill_neg]; linarith),add_neg_cancel,
    zpower_zero,L.total_eq (L.right _)]

theorem related_cost {x y : G} {k : ℤ} (hx : C.d x ≤ 1/1000) (hy : C.d y ≤ 1/1000)
    (le : C.bill U.u k ≤ 1/10) (e : L.total x (L.zpower U.u k) = y) :
    C.bill U.u k ≤ 3*(C.d x + C.d y) := by
  have p := C.power_le (le.trans (by norm_num))
  have b := C.total_le (x := L.inv x) (y := y) (by rw [C.inv]; linarith)
  rw [C.inv] at b
  have q : L.total (L.inv x) y = L.zpower U.u k := by
    rw [← e,C.left_undo (by linarith)]
  rw [q] at b
  linarith only [C.power_ge (le.trans (by norm_num)),b,C.nn x,C.nn y]

theorem trans {x y z : G} (hx : C.d x ≤ 1/1000) (_hy : C.d y ≤ 1/1000)
    (hz : C.d z ≤ 1/1000) (a : U.Related x y) (b : U.Related y z) : U.Related x z := by
  obtain ⟨k,bk,ek⟩ := a
  obtain ⟨l,bl,el⟩ := b
  have p := C.power_le (bk.trans (by norm_num))
  have q := C.power_le (bl.trans (by norm_num))
  have e : L.total x (L.zpower U.u (k+l)) = z := by
    rw [← C.power_add (by linarith),← C.assoc (by linarith),ek,el]
  have s := U.related_cost hx hz (by linarith [C.bill_add U.u k l]) e
  exact ⟨k+l,by linarith,e⟩

theorem inv_related {x y : G} (hx : C.d x ≤ 1/1000) (r : U.Related x y) :
    U.Related (L.inv x) (L.inv y) := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  refine ⟨-k,by rwa [bill_neg],?_⟩
  rw [C.inv_total (by linarith),C.power_neg (by linarith),
    U.power_central (by rw [bill_neg]; exact b) (by rw [C.inv]; exact hx)]

theorem mul_right {x y z : G} (hx : C.d x ≤ 1/1000) (hz : C.d z ≤ 1/1000)
    (r : U.Related x y) : U.Related (L.total x z) (L.total y z) := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  refine ⟨k,b,?_⟩
  rw [C.assoc (by linarith),← U.power_central b hz,← C.assoc (by linarith)]

theorem mul_left {x y z : G} (hx : C.d x ≤ 1/1000) (hz : C.d z ≤ 1/1000)
    (r : U.Related x y) : U.Related (L.total z x) (L.total z y) := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  exact ⟨k,b,C.assoc (by linarith)⟩

theorem mul_small {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000) :
    C.d (L.total x y) ≤ 1/1000 :=
  (C.total_le (by linarith)).trans (by linarith)

theorem mul_related {x y a b : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (ha : C.d a ≤ 1/10000) (hb : C.d b ≤ 1/10000) (r : U.Related x a) (s : U.Related y b) :
    U.Related (L.total x y) (L.total a b) :=
  U.trans (mul_small hx hy) (mul_small ha hy) (mul_small ha hb)
    (U.mul_right (by linarith) (by linarith) r) (U.mul_left (by linarith) (by linarith) s)

end Direction
end BGT.Local.Chart
end

-- EffectiveBGT/Removal
noncomputable section
namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

def relation : Setoid {x // C.d x ≤ 1/10000} where
  r x y := U.Related x.val y.val
  iseqv := ⟨fun x => U.refl x.val,fun {x _} => U.symm (x.property.trans (by norm_num)),
    fun {x y z} => U.trans (x.property.trans (by norm_num)) (y.property.trans (by norm_num))
      (z.property.trans (by norm_num))⟩

abbrev Q := Quotient U.relation

def pi (x : G) : U.Q :=
  Quotient.mk U.relation (if p : C.d x ≤ 1/10000 then ⟨x,p⟩ else ⟨L.e,by rw [C.unit]; norm_num⟩)

theorem pi_eq {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000) :
    U.pi x = U.pi y ↔ U.Related x y := by
  rw [pi,pi,dif_pos hx,dif_pos hy]
  exact ⟨Quotient.exact,fun r => Quotient.sound (s := U.relation) (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) r⟩

theorem representative (a : U.Q) :
    ∃ x, C.d x ≤ 1/10000 ∧ U.pi x = a ∧
      ∀ y, C.d y ≤ 1/10000 → U.pi y = a → C.d x ≤ C.d y := by
  have := C.finite
  have : Fintype G := Fintype.ofFinite G
  let B := Finset.univ.filter (fun x => C.d x ≤ 1/10000 ∧ U.pi x = a)
  have ex : B.Nonempty := by
    obtain ⟨x,e⟩ := Quotient.exists_rep a
    refine ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property,?_⟩⟩
    rwa [pi,dif_pos x.property]
  obtain ⟨x,hx,b⟩ := Finset.exists_min_image B C.d ex
  exact ⟨x,(Finset.mem_filter.mp hx).2.1,(Finset.mem_filter.mp hx).2.2,
    fun y hy e => b y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,e⟩)⟩

def rep (a : U.Q) := (U.representative a).choose

theorem small_rep (a : U.Q) : C.d (U.rep a) ≤ 1/10000 :=
  (U.representative a).choose_spec.1
theorem wide_rep (a : U.Q) : C.d (U.rep a) ≤ 1/1000 :=
  (U.small_rep a).trans (by norm_num)
theorem pi_rep (a : U.Q) : U.pi (U.rep a) = a := (U.representative a).choose_spec.2.1
theorem shortest_rep {x : G} (hx : C.d x ≤ 1/10000) : C.d (U.rep (U.pi x)) ≤ C.d x :=
  (U.representative _).choose_spec.2.2 x hx rfl
theorem rep_related {x : G} (hx : C.d x ≤ 1/10000) : U.Related (U.rep (U.pi x)) x :=
  (U.pi_eq (U.small_rep _) hx).mp (U.pi_rep _)

theorem finiteQ : Finite U.Q := by
  have := C.finite
  exact Finite.of_injective U.rep (Function.LeftInverse.injective U.pi_rep)

theorem rep_e : U.rep (U.pi L.e) = L.e := by
  apply (C.zero _).mp
  exact le_antisymm ((U.shortest_rep (by rw [C.unit]; norm_num : C.d L.e ≤ 1/10000)).trans_eq
    C.unit) (C.nn _)

def flip (a : U.Q) := U.pi (L.inv (U.rep a))

theorem inv_small (a : U.Q) : C.d (L.inv (U.rep a)) ≤ 1/10000 := by
  rw [C.inv]
  exact U.small_rep a

theorem flip_pi {x : G} (hx : C.d x ≤ 1/10000) : U.flip (U.pi x) = U.pi (L.inv x) :=
  (U.pi_eq (U.inv_small _) (by rwa [C.inv])).mpr
    (U.inv_related (U.wide_rep _) (U.rep_related hx))

theorem flip_flip (a : U.Q) : U.flip (U.flip a) = a := by
  unfold flip
  change U.flip (U.pi (L.inv (U.rep a))) = a
  rw [U.flip_pi (U.inv_small a),inverse_of_left (L.rightInv _),U.pi_rep]

theorem flip_size (a : U.Q) : C.d (U.rep (U.flip a)) = C.d (U.rep a) := by
  have b (x : U.Q) : C.d (U.rep (U.flip x)) ≤ C.d (U.rep x) :=
    (U.shortest_rep (U.inv_small x)).trans_eq (C.inv _)
  have e := b (U.flip a)
  rw [U.flip_flip] at e
  exact le_antisymm (b _) e

def mult (a b c : U.Q) := U.Related (L.total (U.rep a) (U.rep b)) (U.rep c)

theorem mult_iff {x y z : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (hz : C.d z ≤ 1/10000) :
    U.mult (U.pi x) (U.pi y) (U.pi z) ↔ U.Related (L.total x y) z := by
  have hxy := mul_small hx hy
  have hu := mul_small (U.small_rep (U.pi x)) (U.small_rep (U.pi y))
  have p := U.mul_related (U.small_rep _) (U.small_rep _) hx hy
    (U.rep_related hx) (U.rep_related hy)
  have q := U.rep_related hz
  have wz : C.d z ≤ 1/1000 := hz.trans (by norm_num)
  exact ⟨fun r => U.trans hxy (U.wide_rep _) wz
    (U.trans hxy hu (U.wide_rep _) (U.symm hu p) r) q,
    fun r => U.trans hu wz (U.wide_rep _) (U.trans hu hxy wz p r) (U.symm (U.wide_rep _) q)⟩

theorem same {a b : U.Q} (r : U.Related (U.rep a) (U.rep b)) : a = b := by
  have e := (U.pi_eq (U.small_rep a) (U.small_rep b)).mpr r
  rwa [U.pi_rep,U.pi_rep] at e

theorem triple (a b c : U.Q) :
    C.d (L.total (L.total (U.rep a) (U.rep b)) (U.rep c)) ≤ 1/1000 := by
  have t := C.total_le (x := U.rep a) (y := U.rep b)
    (by linarith [U.small_rep a,U.small_rep b])
  exact (C.total_le (by linarith [U.small_rep a,U.small_rep b,U.small_rep c])).trans
    (by linarith [U.small_rep a,U.small_rep b,U.small_rep c])

def quotient : Local U.Q where
  e := U.pi L.e
  inv := U.flip
  mul := U.mult
  unique := by
    intro a b x y p q
    have d := mul_small (U.small_rep a) (U.small_rep b)
    exact U.same (U.trans (U.wide_rep x) d (U.wide_rep y) (U.symm d p) q)
  assoc := by
    intro a b c ab bc x y p q r s
    have d := mul_small (U.small_rep ab) (U.small_rep c)
    have e := mul_small (U.small_rep a) (U.small_rep bc)
    have t := U.triple a b c
    have i := U.mul_right (mul_small (U.small_rep a) (U.small_rep b)) (U.wide_rep c) p
    have j := U.mul_left (mul_small (U.small_rep b) (U.small_rep c)) (U.wide_rep a) q
    rw [← C.assoc (by linarith [U.small_rep a,U.small_rep b,U.small_rep c])] at j
    exact U.same (U.trans (U.wide_rep x) t (U.wide_rep y)
      (U.symm t (U.trans t d (U.wide_rep x) i r)) (U.trans t e (U.wide_rep y) j s))
  left := by
    intro a
    rw [mult,U.rep_e,L.total_eq (L.left _)]
    exact U.refl _
  right := by
    intro a
    rw [mult,U.rep_e,L.total_eq (L.right _)]
    exact U.refl _
  leftInv := by
    intro a
    have p := (U.mult_iff (U.inv_small a) (U.small_rep a)
      (by rw [C.unit]; norm_num : C.d L.e ≤ 1/10000)).mpr
      (by rw [L.total_eq (L.leftInv _)]; exact U.refl _)
    rw [U.pi_rep] at p
    exact p
  rightInv := by
    intro a
    have p := (U.mult_iff (U.small_rep a) (U.inv_small a)
      (by rw [C.unit]; norm_num : C.d L.e ≤ 1/10000)).mpr
      (by rw [L.total_eq (L.rightInv _)]; exact U.refl _)
    rw [U.pi_rep] at p
    exact p

theorem descend {x y z : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (hz : C.d z ≤ 1/10000) (m : L.mul x y z) :
    U.quotient.mul (U.pi x) (U.pi y) (U.pi z) :=
  (U.mult_iff hx hy hz).mpr (by rw [L.total_eq m]; exact U.refl z)

theorem cancel : U.quotient.Cancellative Set.univ := by
  have undo {a b c : U.Q} (p : U.mult a b c) :
      U.mult (U.flip a) c b ∧ U.mult c (U.flip b) a ∧ U.mult (U.flip b) (U.flip a) (U.flip c) := by
    have ha := U.small_rep a
    have hb := U.small_rep b
    have hc := U.small_rep c
    have d := mul_small ha hb
    have u := U.mul_left d (U.inv_small a |>.trans (by norm_num : (1:ℝ)/10000 ≤ 1/1000)) p
    have v := U.mul_right d (U.inv_small b |>.trans (by norm_num : (1:ℝ)/10000 ≤ 1/1000)) p
    have w := U.inv_related d p
    rw [C.left_undo (by linarith)] at u
    rw [C.assoc (by rw [C.inv]; linarith),L.total_eq (L.rightInv _),L.total_eq (L.right _)] at v
    rw [C.inv_total (by linarith)] at w
    have m := (U.mult_iff (U.inv_small a) hc hb).mpr (U.symm (U.wide_rep b) u)
    have n := (U.mult_iff hc (U.inv_small b) ha).mpr (U.symm (U.wide_rep a) v)
    rw [U.pi_rep,U.pi_rep] at m n
    exact ⟨m,n,(U.mult_iff (U.inv_small _) (U.inv_small _) (U.inv_small _)).mpr w⟩
  refine ⟨?_,?_,?_⟩
  · intro a _ b _ c _ z _ p q
    exact U.quotient.unique (undo p).1 (undo q).1
  · intro a _ b _ c _ z _ p q
    exact U.quotient.unique (undo p).2.1 (undo q).2.1
  intro a _ b _ x _ y _ p q
  exact U.quotient.unique (undo p).2.2 q

end BGT.Local.Chart.Direction
end

-- EffectiveBGT/Project
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

theorem zpower_error (C : Chart L) (u : G) (k : ℤ)
    (sm : 2*C.d u ≤ 1) (le : C.bill u k ≤ 1) (i : C.I) :
    |C.v (L.zpower u k) i - k*C.v u i| ≤ (C.bill u k)^2 / 100 := by
  have b := C.estimate (L.block u k) (by rwa [cost_block]) i
  rw [cost_block] at b
  unfold zpower block at *
  rw [weightSum_replicate,Nat.cast_natAbs,Int.cast_abs] at b
  by_cases hk : 0 ≤ k
  · rw [if_pos hk,abs_of_nonneg (by exact_mod_cast hk : (0:ℝ) ≤ k)] at b
    rw [if_pos hk]
    exact b.trans (by nlinarith [sq_nonneg (C.bill u k)])
  rw [if_neg hk] at b ⊢
  have hi : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  rw [abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)] at b
  have err := mul_le_mul_of_nonneg_left (C.inv_error u sm i) (by linarith : 0 ≤ -(k:ℝ))
  have d : -(k:ℝ)*(C.d u)^2 ≤ (C.bill u k)^2 := by
    rw [bill,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (C.v (L.inv u) i + C.v u i))
    (by linarith : 0 ≤ -(k:ℝ))
  have a2 := mul_le_mul_of_nonneg_left (neg_le_abs (C.v (L.inv u) i + C.v u i))
    (by linarith : 0 ≤ -(k:ℝ))
  rw [abs_le] at b ⊢
  constructor <;> linarith only [b.1,b.2,a1,a2,err,d,sq_nonneg (C.bill u k)]

namespace Direction
variable (U : C.Direction)

/-- A coordinate that sees at least half the length of the direction
defines a linear projection of norm at most three. -/
theorem pivot_exists : ∃ i, C.d U.u / 2 < |C.v U.u i| := by
  by_contra! no
  linarith [C.sup U.u _ (half_pos U.pos).le no,U.pos]

def pivot := U.pivot_exists.choose
def ratio (i : C.I) := C.v U.u i / C.v U.u U.pivot
def proj (x : G) (i : C.I) := C.v x i - U.ratio i * C.v x U.pivot

theorem pivot_bound : C.d U.u / 2 < |C.v U.u U.pivot| := U.pivot_exists.choose_spec

theorem pivot_pos : 0 < |C.v U.u U.pivot| := (half_pos U.pos).trans U.pivot_bound

theorem ratio_le (i : C.I) : |U.ratio i| ≤ 2 := by
  rw [ratio,abs_div,div_le_iff₀ U.pivot_pos]
  linarith [U.pivot_bound,C.coord U.u i]

theorem proj_bound (x : G) (i : C.I) : |U.proj x i| ≤ 3*C.d x := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have e := mul_le_mul (U.ratio_le i) (C.coord x U.pivot) (abs_nonneg _) (by norm_num)
  linarith only [e,C.coord x i]

theorem proj_sub (x y : G) (k : ℤ) {b : ℝ}
    (bd : ∀ i, |C.v x i - C.v y i - k*C.v U.u i| ≤ b) (i : C.I) :
    |U.proj x i - U.proj y i| ≤ 3*b := by
  have e : U.ratio i * C.v U.u U.pivot = C.v U.u i :=
    div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)
  have eq : U.proj x i - U.proj y i =
      (C.v x i - C.v y i - k*C.v U.u i) -
      U.ratio i * (C.v x U.pivot - C.v y U.pivot - k*C.v U.u U.pivot) := by
    unfold proj
    linarith only [congrArg (fun z : ℝ => k*z) e]
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have p := mul_le_mul (U.ratio_le i) (bd U.pivot) (abs_nonneg _) (by norm_num)
  linarith only [bd i,p]

theorem rounded (x : G) (hx : x ≠ L.e) :
    ∃ k : ℤ, C.bill U.u k ≤ 3*C.d x ∧
      ∀ i, |C.v x i - k*C.v U.u i| ≤ |U.proj x i| + C.d x/2 := by
  let a := C.v x U.pivot / C.v U.u U.pivot
  let k := ⌊a+1/2⌋
  have round : |a - k| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [show (k:ℝ) ≤ a+1/2 from Int.floor_le _],
      by linarith [show a+1/2 < (k:ℝ)+1 from Int.lt_floor_add_one _]⟩
  have b : |a| * C.d U.u ≤ 2*C.d x := by
    have p : |a| * |C.v U.u U.pivot| ≤ C.d x := by
      rw [← abs_mul,show a * C.v U.u U.pivot = C.v x U.pivot from
        div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)]
      exact C.coord x _
    linarith only [p,mul_le_mul_of_nonneg_left U.pivot_bound.le (abs_nonneg a)]
  refine ⟨k,?_,?_⟩
  · have e := abs_sub_abs_le_abs_sub (k:ℝ) a
    rw [abs_sub_comm] at e
    unfold bill
    linarith only [mul_le_mul_of_nonneg_right (e.trans round) U.pos.le,b,U.minimal x hx,U.pos]
  intro i
  have eq : C.v x i - k*C.v U.u i = U.proj x i + (a-k)*C.v U.u i := by
    unfold proj ratio a
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact (mul_le_mul round ((C.coord _ _).trans (U.minimal x hx)) (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

end Direction
end BGT.Local.Chart

namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

/-- If projection nearly erased a shortest lift, rounding the component
in the removed direction would give a strictly shorter lift. -/
theorem proj_lower (a : U.Q) (c : ℝ) (hc : 0 ≤ c)
    (b : ∀ i, |U.proj (U.rep a) i| ≤ c) : C.d (U.rep a) ≤ 4*c := by
  let x := U.rep a
  have hx : C.d x ≤ 1/10000 := U.small_rep _
  have nx := C.nn x
  by_contra! fail
  change 4*c < C.d x at fail
  have ne : x ≠ L.e := mt (C.zero x).mpr (by linarith)
  obtain ⟨k,bk,round⟩ := U.rounded x ne
  let y := L.zpower U.u (-k)
  let z := L.total x y
  have ny := C.nn y
  have by' : C.d y ≤ 6*C.d x := (C.power_le (by rw [bill_neg]; linarith)).trans
    (by rw [bill_neg]; linarith)
  have short : C.d z ≤ 9*C.d x/10 := by
    apply C.sup _ _ (by positivity)
    intro i
    have e := C.pair_error (x := x) (y := y) (by linarith) i
    have p := C.zpower_error U.u (-k) (by linarith [U.small])
      (by rw [bill_neg]; linarith) i
    rw [Int.cast_neg,bill_neg] at p
    have l := (round i).trans (add_le_add (b i) le_rfl)
    have t := pow_le_pow_left₀ (C.bill_nn U.u k) bk 2
    have u := pow_le_pow_left₀ (add_nonneg nx ny)
      (by linarith : C.d x + C.d y ≤ 7*C.d x) 2
    have d := mul_le_mul_of_nonneg_left hx nx
    change |C.v y i - _| ≤ _ at p
    change |C.v (L.total x y) i| ≤ _
    rw [abs_le] at e p l ⊢
    constructor <;> linarith only [e.1,e.2,p.1,p.2,l.1,l.2,t,u,d,nx,fail]
  have hz : C.d z ≤ 1/10000 := by linarith
  have same := (U.pi_eq hx hz).mpr ⟨-k,by rw [bill_neg]; linarith,rfl⟩
  have m := U.shortest_rep hz
  rw [← same,show U.pi x = a from U.pi_rep a] at m
  change C.d x ≤ C.d z at m
  linarith

def size (a : U.Q) := sSup (Set.range (fun i => |U.proj (U.rep a) i|) ∪ {0})
theorem size_bdd (a : U.Q) :
    BddAbove (Set.range (fun i => |U.proj (U.rep a) i|) ∪ {0}) := by
  refine ⟨3*C.d (U.rep a),?_⟩
  rintro _ (⟨i,rfl⟩|rfl)
  · exact U.proj_bound _ _
  exact mul_nonneg (by norm_num) (C.nn _)

theorem size_nn (a : U.Q) : 0 ≤ U.size a := le_csSup (U.size_bdd a) (.inr rfl)
theorem proj_size (a : U.Q) (i : C.I) : |U.proj (U.rep a) i| ≤ U.size a :=
  le_csSup (U.size_bdd a) (.inl ⟨i,rfl⟩)
theorem size_le {a : U.Q} {c : ℝ} (hc : 0 ≤ c) (bd : ∀ i, |U.proj (U.rep a) i| ≤ c) :
    U.size a ≤ c := by
  refine csSup_le ⟨0,Or.inr rfl⟩ ?_
  rintro _ (⟨i,rfl⟩|rfl)
  · exact bd i
  exact hc

def norm (a : U.Q) := 100000000 * max (U.size a) (U.size (U.flip a))

theorem norm_nn (a : U.Q) : 0 ≤ U.norm a :=
  mul_nonneg (by norm_num) ((U.size_nn a).trans (le_max_left _ _))
theorem norm_flip (a : U.Q) : U.norm (U.flip a) = U.norm a := by
  rw [norm,norm,U.flip_flip,max_comm]

theorem norm_lower (a : U.Q) : 25000000*C.d (U.rep a) ≤ U.norm a := by
  have l := U.proj_lower a _ (U.size_nn a) (U.proj_size a)
  unfold norm
  linarith only [l,le_max_left (U.size a) (U.size (U.flip a))]

theorem norm_upper (a : U.Q) : U.norm a ≤ 300000000*C.d (U.rep a) := by
  have b (x : U.Q) : U.size x ≤ 3*C.d (U.rep x) :=
    U.size_le (mul_nonneg (by norm_num) (C.nn _)) (U.proj_bound _)
  have c := b (U.flip a)
  rw [U.flip_size] at c
  unfold norm
  linarith only [max_le (b a) c]

theorem norm_zero (a : U.Q) : U.norm a = 0 ↔ a = U.quotient.e := by
  constructor
  · intro e
    have z := (C.zero _).mp (show C.d (U.rep a) = 0 by
      linarith [U.norm_lower a,C.nn (U.rep a)])
    exact (U.pi_rep a).symm.trans (congrArg U.pi z)
  rintro rfl
  change U.norm (U.pi L.e) = 0
  have b := U.norm_upper (U.pi L.e)
  rw [U.rep_e,C.unit,mul_zero] at b
  exact le_antisymm b (U.norm_nn _)

end BGT.Local.Chart.Direction
end

-- EffectiveBGT/Rescale
noncomputable section
namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

theorem norm_pi {x : G} (hx : C.d x ≤ 1/10000) : U.norm (U.pi x) ≤ 300000000*C.d x :=
  (U.norm_upper _).trans (mul_le_mul_of_nonneg_left (U.shortest_rep hx) (by norm_num))

theorem pi_mul {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (hz : C.d (L.total x y) ≤ 1/10000) :
    U.quotient.total (U.pi x) (U.pi y) = U.pi (L.total x y) :=
  U.quotient.total_eq (U.descend hx hy hz (C.binary (by linarith)))

theorem pi_word (w : List G) (le : weightSum C.d w ≤ 1/20000) :
    U.quotient.val (w.map U.pi) = U.pi (L.val w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [weightSum_cons] at le
    have nx := C.nn x
    have ny := weightSum_nn C.nn w
    have p := C.short w (by linarith)
    have q := C.short (x::w) (by rw [weightSum_cons]; linarith)
    rw [weightSum_cons] at q
    change U.quotient.total (U.pi x) (U.quotient.val (w.map U.pi)) =
      U.pi (L.total x (L.val w))
    rw [ih (by linarith)]
    exact U.pi_mul (by linarith) (by linarith) (q.trans (by linarith))

theorem quotient_binary {x y : U.Q} (le : U.norm x + U.norm y ≤ 5) :
    U.quotient.mul x y (U.quotient.total x y) := by
  have b : C.d (U.rep x) + C.d (U.rep y) ≤ 1/20000 :=
    by linarith [U.norm_lower x,U.norm_lower y]
  have z := (C.total_le (b.trans (by norm_num))).trans (by linarith : 2*_ ≤ (1:ℝ)/10000)
  have m := U.descend (U.small_rep x) (U.small_rep y) z (C.binary (by linarith))
  rw [U.pi_rep,U.pi_rep] at m
  rwa [U.quotient.total_eq m]

theorem proj_word (w : List G) (le : weightSum C.d w ≤ 1) (i : C.I) :
    |U.proj (L.val w) i - weightSum (fun x => U.proj x i) w| ≤ (weightSum C.d w)^2/100 := by
  have e : weightSum (fun x => U.proj x i) w =
      weightSum (fun x => C.v x i) w - U.ratio i * weightSum (fun x => C.v x U.pivot) w := by
    clear le
    induction w with
    | nil => simp
    | cons x w ih => rw [weightSum_cons,weightSum_cons,weightSum_cons,ih,proj]; ring
  have a := C.estimate w le i
  have b := C.estimate w le U.pivot
  rw [e,proj,show ∀ x y z t r : ℝ, x-r*y-(z-r*t) = x-z-r*(y-t) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have p := mul_le_mul (U.ratio_le i) b (abs_nonneg _) (by norm_num)
  linarith only [a,p,sq_nonneg (weightSum C.d w)]

theorem rep_error {x : G} (hx : C.d x ≤ 1/10000) (i : C.I) :
    |U.proj (U.rep (U.pi x)) i - U.proj x i| ≤ 10*(C.d x)^2 := by
  let y := U.rep (U.pi x)
  have hy : C.d y ≤ C.d x := U.shortest_rep hx
  have nx := C.nn x
  have ny := C.nn y
  obtain ⟨k,bk,e⟩ := U.rep_related hx
  have kx : C.bill U.u k ≤ 6*C.d x :=
    (U.related_cost (U.wide_rep _) (hx.trans (by norm_num)) (bk.trans (by norm_num)) e).trans
      (by change 3*(C.d y+C.d x) ≤ _; linarith)
  have p := C.power_le (bk.trans (by norm_num))
  have a := pow_le_pow_left₀ (C.bill_nn U.u k) kx 2
  have b := pow_le_pow_left₀ (add_nonneg ny (C.nn (L.zpower U.u k)))
    (by linarith : C.d y+C.d (L.zpower U.u k) ≤ 13*C.d x) 2
  have est (j : C.I) : |C.v x j - C.v y j - k*C.v U.u j| ≤ 3*(C.d x)^2 := by
    have m := C.pair_error (x := y) (y := L.zpower U.u k) (by linarith) j
    rw [show L.total y (L.zpower U.u k) = x from e] at m
    have n := C.zpower_error U.u k (by linarith [U.small]) (bk.trans (by norm_num)) j
    rw [abs_le] at m n ⊢
    constructor <;> linarith only [a,b,m.1,m.2,n.1,n.2,sq_nonneg (C.d x)]
  rw [abs_sub_comm]
  exact (U.proj_sub x y k est i).trans (by nlinarith [sq_nonneg (C.d x)])

theorem signed_error (x : U.Q) (i : C.I) :
    |U.proj (U.rep (U.flip x)) i + U.proj (U.rep x) i| ≤ 12*(C.d (U.rep x))^2 := by
  let z := U.rep x
  have a := U.rep_error (U.inv_small x) i
  rw [C.inv] at a
  have h := U.small_rep x
  have e := U.proj_word [L.inv z,z] (by simp [C.inv,z]; linarith) i
  have pe : U.proj L.e i = 0 := by simp [proj,C.zero_v]
  rw [show L.val [L.inv z,z] = L.e by
    change L.total _ (L.total z L.e) = _
    rw [L.total_eq (L.right _),L.total_eq (L.leftInv _)]] at e
  simp only [pe,weightSum_cons,weightSum_nil,C.inv,add_zero,zero_sub,abs_neg,z] at e
  unfold flip
  rw [abs_le] at a e ⊢
  constructor <;> linarith only [a.1,a.2,e.1,e.2,sq_nonneg (C.d (U.rep x))]

def raw (i : C.I) (x : U.Q) : ℝ := U.proj (U.rep x) i
def opposite (i : C.I) (x : U.Q) : ℝ := U.raw i (U.flip x)

theorem lift_cost (w : List U.Q) :
    weightSum C.d (w.map U.rep) ≤ weightSum U.norm w / 25000000 := by
  rw [div_eq_inv_mul]
  apply weightSum_map_le
  intro x _
  linarith only [U.norm_lower x]

theorem raw_error (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : C.I) :
    |U.raw i (U.quotient.val w) - weightSum (U.raw i) w| ≤
      41*(weightSum C.d (w.map U.rep))^2 := by
  let v := w.map U.rep
  have b := U.lift_cost w
  have c : weightSum C.d v ≤ 1/20000 := by unfold v; linarith
  have d := C.short v (c.trans (by norm_num))
  have p := U.rep_error (d.trans (by linarith)) i
  have q := U.proj_word v (c.trans (by norm_num)) i
  have eq : U.quotient.val w = U.pi (L.val v) := by
    rw [← U.pi_word v c]
    simp [v,Function.comp_def,U.pi_rep]
  rw [eq]
  change |U.proj _ i - _| ≤ 41*(weightSum C.d v)^2
  have e : weightSum (fun x => U.proj x i) v = weightSum (U.raw i) w := by
    simp [weightSum,v,Function.comp_def]
    rfl
  rw [e] at q
  exact (abs_sub_le _ (U.proj (L.val v) i) _).trans
    ((add_le_add p q).trans (by nlinarith [pow_le_pow_left₀ (C.nn _) d 2]))

theorem opposite_error (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : C.I) :
    |U.opposite i (U.quotient.val w) - weightSum (U.opposite i) w| ≤
      110*(weightSum C.d (w.map U.rep))^2 := by
  have total (u : List U.Q) :
      |weightSum (U.opposite i) u + weightSum (U.raw i) u| ≤
        12*(weightSum C.d (u.map U.rep))^2 := by
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [weightSum_cons,weightSum_cons,List.map_cons,weightSum_cons,add_add_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add (U.signed_error x i) ih).trans ?_)
      nlinarith [mul_nonneg (C.nn (U.rep x)) (weightSum_nn C.nn (u.map U.rep))]
  have c : weightSum C.d (w.map U.rep) ≤ 1/20000 := by linarith [U.lift_cost w]
  have d := C.short _ (c.trans (by norm_num))
  have eq := U.pi_word _ c
  simp [Function.comp_def,U.pi_rep] at eq
  have e : C.d (U.rep (U.quotient.val w)) ≤ 2*weightSum C.d (w.map U.rep) := by
    rw [eq]
    exact (U.shortest_rep (d.trans (by linarith))).trans d
  have p : |U.opposite i (U.quotient.val w) + U.raw i (U.quotient.val w)| ≤
      12*(C.d (U.rep (U.quotient.val w)))^2 := U.signed_error _ _
  have q := total w
  have r := U.raw_error w le i
  have b := pow_le_pow_left₀ (C.nn _) e 2
  rw [abs_le] at p q r ⊢
  constructor <;> linarith only [p.1,p.2,q.1,q.2,r.1,r.2,b,sq_nonneg (weightSum C.d (w.map U.rep))]

end BGT.Local.Chart.Direction

namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

def vector (a : U.Q) (i : Bool × C.I) :=
  100000000 * (if i.1 then U.raw i.2 a else U.opposite i.2 a)

theorem estimate (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : Bool × C.I) :
    |U.vector (U.quotient.val w) i - weightSum (fun x => U.vector x i) w| ≤
      (weightSum U.norm w)^2 / 1000 := by
  let f := fun a => if i.1 then U.raw i.2 a else U.opposite i.2 a
  have b : |f (U.quotient.val w) - weightSum f w| ≤
      110*(weightSum C.d (w.map U.rep))^2 := by
    unfold f
    cases i.1
    · exact U.opposite_error w le i.2
    exact (U.raw_error w le i.2).trans (by nlinarith [sq_nonneg (weightSum C.d (w.map U.rep))])
  have e : weightSum (fun x => U.vector x i) w = 100000000 * weightSum f w :=
    List.sum_map_mul_left w f _
  rw [e,vector,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100000000)]
  refine (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 100000000)).trans ?_
  have p := pow_le_pow_left₀ (weightSum_nn C.nn _) (U.lift_cost w) 2
  linarith only [p,sq_nonneg (weightSum U.norm w)]

theorem bracket (a b : U.Q) (le : U.norm a + U.norm b ≤ 1/10) :
    ∃ z, U.quotient.mul (U.quotient.total b a) z (U.quotient.total a b) ∧
      U.norm z ≤ U.norm a * U.norm b := by
  have na := C.nn (U.rep a)
  have nb := C.nn (U.rep b)
  have ax := U.norm_lower a
  have bx := U.norm_lower b
  have tiny : C.d (U.rep a) + C.d (U.rep b) ≤ 1/20000 := by linarith
  obtain ⟨z,m,d⟩ := C.bracket (U.rep a) (U.rep b) (by linarith)
  have hz : C.d z ≤ 1/10000 := by nlinarith
  have ab := C.total_le (x := U.rep a) (y := U.rep b) (by linarith)
  have ba := C.total_le (x := U.rep b) (y := U.rep a) (by linarith)
  have p : C.d (L.total (U.rep a) (U.rep b)) ≤ 1/10000 := by linarith
  have q : C.d (L.total (U.rep b) (U.rep a)) ≤ 1/10000 := by linarith
  refine ⟨U.pi z,?_,(U.norm_pi hz).trans ?_⟩
  · have s := U.descend q hz p m
    rw [← U.pi_mul (U.small_rep _) (U.small_rep _) p,
      ← U.pi_mul (U.small_rep _) (U.small_rep _) q,U.pi_rep,U.pi_rep] at s
    exact s
  · have e := mul_le_mul ax bx (by positivity) (U.norm_nn _)
    linarith only [e,d,mul_nonneg na nb]

/-- The rescaled quotient is again a chart with exactly the same
word-error, bracket and power constants. -/
def nextChart : Chart U.quotient where
  finite := U.finiteQ
  cancel := U.cancel
  I := Bool × C.I
  v := U.vector
  d := U.norm
  nn := U.norm_nn
  zero := U.norm_zero
  inv := U.norm_flip
  binary := U.quotient_binary
  estimate := U.estimate
  bracket := U.bracket
  coord := by
    intro x i
    rw [vector,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100000000),norm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    split
    · exact (U.proj_size x _).trans (le_max_left _ _)
    exact (U.proj_size (U.flip x) _).trans (le_max_right _ _)
  sup := by
    intro x c hc b
    rw [norm,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 100000000)]
    apply max_le
    · apply U.size_le (by positivity)
      intro i
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100000000),mul_comm]
      simpa [vector,raw,abs_mul] using b (true,i)
    apply U.size_le (by positivity)
    intro i
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100000000),mul_comm]
    simpa [vector,opposite,raw,abs_mul] using b (false,i)

end BGT.Local.Chart.Direction
end

-- EffectiveBGT/Words
noncomputable section
namespace BGT.Local
open Classical Finset
variable {G : Type} {L : Local G} {r : ℕ}

def expCost (m : Fin r → ℝ) (n : Fin r → ℤ) := ∑ i, |(n i:ℝ)| * m i

def sequence (L : Local G) (g : Fin r → G) (n : Fin r → ℤ) :=
  (ordered n).map (L.readLetter g)

abbrev initVec {X : Type} (f : Fin (r+1) → X) : Fin r → X := fun i => f i.castSucc
abbrev snoc {X : Type} (f : Fin r → X) (x : X) : Fin (r+1) → X :=
  Fin.snoc (α := fun _ => X) f x

@[simp] theorem initVec_snoc {X : Type} (f : Fin r → X) (x : X) : initVec (snoc f x) = f := by
  funext i
  simp [initVec,snoc]

theorem expCost_succ (m : Fin (r+1) → ℝ) (n : Fin (r+1) → ℤ) :
    expCost m n = expCost (initVec m) (initVec n) +
      |(n (Fin.last r):ℝ)| * m (Fin.last r) := Fin.sum_univ_castSucc _

theorem expCost_nn {m : Fin r → ℝ} (pos : ∀ i, 0 < m i) (n : Fin r → ℤ) :
    0 ≤ expCost m n := sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (pos i).le)

theorem expCost_entry {m : Fin r → ℝ} (pos : ∀ i, 0 < m i) (n : Fin r → ℤ) (i : Fin r) :
    |(n i:ℝ)| * m i ≤ expCost m n :=
  single_le_sum (f := fun j => |(n j:ℝ)| * m j)
    (fun j _ => mul_nonneg (abs_nonneg _) (pos j).le) (mem_univ i)

theorem ordered_count (n : Fin r → ℤ) (i : Fin r) :
    ((ordered n).filter (fun a => a.1 == i)).length = (n i).natAbs := by
  rw [← List.countP_eq_length_filter,ordered,List.countP_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
  simp [List.countP_replicate]

theorem ordered_fits {N : Fin r → ℝ} {n : Fin r → ℤ} :
    Fits N (ordered n) ↔ ∀ i, |(n i:ℝ)| ≤ N i := by
  simp only [Fits,ordered_count,Nat.cast_natAbs,Int.cast_abs]

theorem sequence_eq (L : Local G) (g : Fin r → G) (n : Fin r → ℤ) :
    L.sequence g n = (List.finRange r).flatMap (fun i => L.block (g i) (n i)) := by
  simp [sequence,ordered,List.map_flatMap,List.map_replicate,readLetter,block]

theorem sequence_succ (L : Local G) (g : Fin (r+1) → G) (n : Fin (r+1) → ℤ) :
    L.sequence g n = L.sequence (initVec g) (initVec n) ++
      L.block (g (Fin.last r)) (n (Fin.last r)) := by
  rw [sequence_eq,sequence_eq,List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem weight_letters (d : Fin r → ℝ) (w : Word r) :
    weightSum (fun a : Letter r => d a.1) w =
      ∑ i, (((w.filter (fun a => a.1 == i)).length:ℝ) * d i) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [weightSum_cons,ih]
    simp only [← List.countP_eq_length_filter,List.countP_cons,Nat.cast_add,add_mul,
      sum_add_distrib,beq_iff_eq]
    simp [ite_mul,add_comm]

namespace Chart
variable {C : Chart L} {g : Fin r → G} {m : Fin r → ℝ}

theorem read_cost (C : Chart L) (g : Fin r → G) (a : Letter r) :
    C.d (L.readLetter g a) = C.d (g a.1) := by unfold readLetter; split <;> simp [C.inv]

theorem word_cost (C : Chart L) (g : Fin r → G) (w : Word r) :
    weightSum C.d (w.map (L.readLetter g)) =
      ∑ i, ((w.filter (fun a => a.1 == i)).length:ℝ) * C.d (g i) := by
  rw [← weight_letters (fun i => C.d (g i)),weightSum,List.map_map]
  simp [weightSum,Function.comp_def,C.read_cost]

theorem fits_cost (C : Chart L) {N : Fin r → ℝ} {w : Word r}
    (fit : Fits N w) {c : ℝ} (le : ∀ i, N i * C.d (g i) ≤ c) :
    weightSum C.d (w.map (L.readLetter g)) ≤ r*c := by
  rw [word_cost]
  simpa using sum_le_sum (s := univ) (fun i _ =>
    (mul_le_mul_of_nonneg_right (fit i) (C.nn (g i))).trans (le i))

theorem sequence_cost (C : Chart L) (b : ∀ i, C.d (g i) ≤ m i) (n : Fin r → ℤ) :
    weightSum C.d (L.sequence g n) ≤ expCost m n := by
  simp only [sequence,word_cost,ordered_count,Nat.cast_natAbs,Int.cast_abs,expCost]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)

namespace Direction
variable (U : C.Direction)

def liftGen (g : Fin r → U.Q) : Fin (r+1) → G :=
  snoc (fun i => U.rep (g i)) U.u

@[simp] theorem lift_cast (g : Fin r → U.Q) (i : Fin r) :
    U.liftGen g (Fin.castSucc i) = U.rep (g i) := by simp [liftGen,snoc]

@[simp] theorem lift_last (g : Fin r → U.Q) :
    U.liftGen g (Fin.last r) = U.u := by simp [liftGen,snoc]

theorem lift_length (g : Fin r → U.Q) (i : Fin r) :
    C.d (U.rep (g i)) ≤ U.nextChart.d (g i) := by
  change _ ≤ U.norm _
  linarith [C.nn (U.rep (g i)),U.norm_lower (g i)]

theorem pi_read (g : Fin r → U.Q) (a : Letter r) :
    U.pi (L.readLetter (fun i => U.rep (g i)) a) = U.quotient.readLetter g a := by
  unfold readLetter
  split
  · exact U.pi_rep _
  exact (U.flip_pi (U.small_rep _)).symm.trans (congrArg U.flip (U.pi_rep _))

/-- The inverse letter is always the inverse of the fixed lift of the
positive generator. No shortest lift is selected for a negative letter. -/
theorem pi_sequence (g : Fin r → U.Q) (n : Fin r → ℤ)
    (le : weightSum C.d (L.sequence (fun i => U.rep (g i)) n) ≤ 1/20000) :
    U.pi (L.val (L.sequence (fun i => U.rep (g i)) n)) =
      U.quotient.val (U.quotient.sequence g n) := by
  rw [← U.pi_word _ le]
  simp only [sequence,List.map_map,Function.comp_def,U.pi_read]

theorem sequence_snoc (g : Fin r → U.Q) (n : Fin (r+1) → ℤ) :
    L.sequence (U.liftGen g) n =
      L.sequence (fun i => U.rep (g i)) (initVec n) ++ L.block U.u (n (Fin.last r)) := by
  rw [sequence_succ,lift_last]
  simp only [liftGen,initVec_snoc]

end Direction
end Chart
end BGT.Local
end

-- EffectiveBGT/Drop
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

theorem dist_zero (C : Chart L) {x y : G} (hx : C.d x ≤ 1) (hy : C.d y ≤ 1) :
    C.dist x y = 0 ↔ x = y := by
  constructor
  · intro p
    have m := C.binary (x := L.inv x) (y := y) (by rw [C.inv]; linarith)
    rw [(C.zero _).mp p] at m
    exact C.cancel.1 _ trivial _ trivial _ trivial _ trivial (L.leftInv _) m
  rintro rfl
  rw [dist,L.total_eq (L.leftInv _),C.unit]

theorem power_dist (C : Chart L) {u : G} {k l : ℤ}
    (hk : C.bill u k ≤ 1/10) (hl : C.bill u l ≤ 1/10) :
    99/100*C.bill u (-k+l) ≤ C.dist (L.zpower u k) (L.zpower u l) := by
  have b := C.bill_add u (-k) l
  rw [bill_neg] at b
  rw [dist,C.power_neg hk,C.power_add (by rw [bill_neg]; linarith)]
  exact C.power_ge (by linarith)

theorem nat_power_dist (C : Chart L) {u : G} {s : ℝ} {M k l : ℕ}
    (step : 2*s ≤ (M:ℝ)*C.d u)
    (hk : C.bill u (↑(k*M:ℕ)) ≤ 1/10) (hl : C.bill u (↑(l*M:ℕ)) ≤ 1/10)
    (ne : k ≠ l) : s ≤ C.dist (L.zpower u (k*M:ℕ)) (L.zpower u (l*M:ℕ)) := by
  have lo : (M:ℝ) ≤ |((-(↑(k*M:ℕ):ℤ)+↑(l*M:ℕ):ℤ):ℝ)| := by
    push_cast
    rcases lt_or_gt_of_ne ne with a|a
    · have b : (k:ℝ)+1 ≤ l := by exact_mod_cast a
      linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) M),
        le_abs_self (-(k*M:ℝ)+l*M)]
    have b : (l:ℝ)+1 ≤ k := by exact_mod_cast a
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) M),
      neg_le_abs (-(k*M:ℝ)+l*M)]
  refine le_trans ?_ (C.power_dist hk hl)
  unfold bill
  linarith only [step,mul_le_mul_of_nonneg_right lo (C.nn u),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (C.nn u)]

theorem dyadic_index {t m : ℝ} (hm : m ≤ t) (n : ℕ) :
    ∃ k ≤ n, m ≤ t/2^k ∧ (k = n ∨ t/2^k ≤ 2*m) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,l,p,e|e⟩ := ih
    · subst k
      by_cases b : m ≤ t/2^(n+1)
      · exact ⟨_,le_rfl,b,Or.inl rfl⟩
      rw [pow_succ,← div_div] at b
      exact ⟨n,by omega,p,Or.inr (by linarith)⟩
    exact ⟨k,by omega,p,.inr e⟩

namespace Direction
variable (U : C.Direction)

theorem lift_pi {x : U.Q} {k : ℤ} (le : C.d (U.rep x) + 2*C.bill U.u k ≤ 1/20000) :
    U.pi (L.total (U.rep x) (L.zpower U.u k)) = x := by
  have a := C.nn (U.rep x)
  have p := C.power_le (u := U.u) (k := k) (by linarith)
  have z := C.total_le (x := U.rep x) (y := L.zpower U.u k) (by linarith)
  exact ((U.pi_eq (U.small_rep x) (by linarith : C.d (L.total (U.rep x)
    (L.zpower U.u k)) ≤ 1/10000)).mpr ⟨k,by linarith,rfl⟩).symm.trans (U.pi_rep x)

theorem dist_pi {x y : G} (hx : C.d x ≤ 1/100000) (hy : C.d y ≤ 1/100000) :
    U.nextChart.dist (U.pi x) (U.pi y) ≤ 300000000*C.dist x y := by
  have a : C.d (L.inv x) ≤ 1/10000 := by rw [C.inv]; linarith
  have p : C.d (L.total (L.inv x) y) ≤ 1/10000 :=
    (C.total_le (by rw [C.inv]; linarith)).trans (by rw [C.inv]; linarith)
  change U.norm (U.quotient.total (U.flip (U.pi x)) (U.pi y)) ≤ _
  rw [U.flip_pi (by linarith),U.pi_mul a (by linarith) p]
  exact U.norm_pi p

theorem enlarge {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {n : ℕ}
    {α : Type} {f : α → U.Q} (p : U.nextChart.Packed a (a/2^n) f)
    {k : ℕ} (hm : C.d U.u ≤ (a/25000000)/2^k)
    (cut : k = n ∨ (a/25000000)/2^k ≤ 2*C.d U.u) :
    ∃ g : α × Fin (2^k) → G,
      C.Packed (16*(a/25000000)) ((16*(a/25000000))/2^(k+8)) g := by
  let t := a/25000000
  let s := t/2^k
  let m := C.d U.u
  let M := ⌈2*s/m⌉₊
  have hp : 0 < s := by unfold s t; positivity
  have mp : 0 < m := U.pos
  have tm : m ≤ s := hm
  have low : 2*s ≤ (M:ℝ)*m := (div_le_iff₀ mp).mp (Nat.le_ceil _)
  have hi : (M:ℝ)*m ≤ 3*s := by
    have b : (M:ℝ) < 2*s/m + 1 := Nat.ceil_lt_add_one (by positivity)
    have c := (lt_div_iff₀ mp).mp (by linarith : (M:ℝ)-1 < 2*s/m)
    linarith
  have nt : 0 < t := by unfold t; positivity
  have tiny : t ≤ 1/250000000 := by unfold t; linarith
  let j := fun i : Fin (2^k) => (↑(i.val*M:ℕ):ℤ)
  let g := fun x : α × Fin (2^k) => L.total (U.rep (f x.1)) (L.zpower U.u (j x.2))
  have bill (i : Fin (2^k)) : C.bill U.u (j i) ≤ 3*t := by
    unfold j
    rw [C.bill_nat,Nat.cast_mul,mul_assoc]
    have b : (i.val:ℝ) ≤ 2^k := by exact_mod_cast i.isLt.le
    refine (mul_le_mul b hi (mul_nonneg (by positivity) mp.le) (by positivity)).trans_eq ?_
    unfold s
    field_simp
  have bd (i : α) : C.d (U.rep (f i)) ≤ t := by
    have b : U.norm (f i) ≤ a := p.1 i
    unfold t
    linarith [U.norm_lower (f i)]
  have gp (i : α × Fin (2^k)) : U.pi (g i) = f i.1 :=
    U.lift_pi (by linarith [bd i.1,bill i.2])
  have size (i : α × Fin (2^k)) : C.d (g i) ≤ 16*t := by
    have b := C.power_le (u := U.u) (k := j i.2) (by linarith [bill i.2])
    have u := bd i.1
    have v := bill i.2
    exact (C.total_le (by linarith)).trans (by linarith)
  refine ⟨g,size,?_⟩
  intro x y close
  have hx : C.d (g x) ≤ 1/100000 := by linarith [size x]
  have hy : C.d (g y) ≤ 1/100000 := by linarith [size y]
  have eq : 16*(a/25000000)/2^(k+8) = s/16 := by unfold s t; rw [pow_add]; ring
  rw [eq] at close
  have first : x.1 = y.1 := by
    rcases cut with e | e
    · have b := U.dist_pi hx hy
      rw [gp,gp] at b
      apply p.2
      have u : a/2^n = 25000000*s := by unfold s t; rw [e]; ring
      rw [u]
      linarith
    have z : C.dist (g x) (g y) = 0 := by
      by_contra ne
      have low := U.minimal _ (mt (C.zero (L.total (L.inv (g x)) (g y))).mpr ne)
      change C.d U.u ≤ C.dist (g x) (g y) at low
      change s ≤ 2*C.d U.u at e
      linarith [U.pos]
    have d := (C.dist_zero (hx.trans (by norm_num)) (hy.trans (by norm_num))).mp z
    apply p.2
    rw [← gp x,← gp y,d,dist,U.quotient.total_eq (U.quotient.leftInv _),U.nextChart.unit]
    positivity
  refine Prod.ext first (Fin.ext ?_)
  by_contra ne
  have b := bill x.2
  have c := bill y.2
  have l := C.power_le (b.trans (by linarith))
  have r := C.power_le (c.trans (by linarith))
  change C.dist (L.total (U.rep (f x.1)) (L.zpower U.u (j x.2)))
    (L.total (U.rep (f y.1)) (L.zpower U.u (j y.2))) < _ at close
  rw [first,C.left_isometry (by linarith [bd y.1])] at close
  have lower := C.nat_power_dist low (b.trans (by linarith)) (c.trans (by linarith)) ne
  exact (not_lt_of_ge lower) (lt_of_lt_of_le close (by linarith))

end Direction
end BGT.Local.Chart

namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

theorem Direction.drop (U : C.Direction) {D P : ℕ} (hP : 0 < P) (pack : C.Packing (D+1) P) :
    U.nextChart.Packing D (P*(2^8)^(D+1)) := by
  intro n a pos le α inst f hf
  by_cases b : C.d U.u ≤ a/25000000
  · obtain ⟨k,kn,hm,cut⟩ := dyadic_index b n
    obtain ⟨g,pg⟩ := U.enlarge pos le hf hm cut
    have size := pack (k+8) (16*(a/25000000)) (by positivity) (by linarith) g pg
    rw [Fintype.card_prod,Fintype.card_fin,pow_add (2:ℕ) k 8,mul_pow (2^k),pow_succ (2^k)] at size
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^k)
    refine size.trans ?_
    have e : (2^k:ℕ)^D ≤ (2^n)^D :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) kn) _
    calc
      _ = P*(2^8)^(D+1)*(2^k)^D*2^k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
  have zero (i : α) : f i = U.quotient.e := by
    have h : U.norm (f i) ≤ a := hf.1 i
    have z : U.rep (f i) = L.e := by
      by_contra ne
      linarith [U.minimal _ ne,U.norm_lower (f i)]
    exact (U.pi_rep _).symm.trans (congrArg U.pi z)
  have : Subsingleton α := ⟨fun i j => hf.2 i j (by
    rw [zero,zero,dist,U.quotient.total_eq (U.quotient.leftInv _),U.nextChart.unit]
    positivity)⟩
  exact (Fintype.card_le_one_iff_subsingleton.mpr inferInstance).trans
    (Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem Direction.base (U : C.Direction) {P : ℕ} (pack : C.Packing 0 P) :
    1/100 < (P:ℝ) * C.d U.u := by
  by_contra! le
  have hp := U.pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1:ℝ)/2 < 1)
  let f := fun i : Fin (P+1) => L.zpower U.u i.val
  have b (i : Fin (P+1)) : C.bill U.u i.val ≤ 1/100 := by
    rw [bill_nat]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hp.le).trans le
  have p : C.Packed (1/50) ((1/50)/2^n) f := by
    refine ⟨fun i => (C.power_le ((b i).trans (by norm_num))).trans (by linarith [b i]),?_⟩
    intro i j close
    apply Fin.ext
    by_contra ne
    have step : 2*((1/50:ℝ)/2^n) ≤ (↑(1:ℕ):ℝ)*C.d U.u := by
      rw [one_div,inv_pow] at hn
      rw [div_eq_mul_inv,Nat.cast_one]
      linarith
    have r := C.nat_power_dist (u := U.u) step
      (k := i.val) (l := j.val) (by rw [mul_one]; exact (b i).trans (by norm_num))
      (by rw [mul_one]; exact (b j).trans (by norm_num)) ne
    rw [mul_one,mul_one] at r
    exact (not_lt_of_ge r) close
  have q := pack n _ (by norm_num) (by norm_num) f p
  simp at q

end BGT.Local.Chart
end

-- EffectiveBGT/Tower
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

def Direction.pull (U : C.Direction) (r : ℕ) (S : ℕ → U.Q → Prop) (k : ℕ) (x : G) :=
  if k ≤ r then S k (U.pi x) else x = L.e

/-- Directions are numbered in the order used in the progression,
with the central direction last. S k consists of elements killed
after removing the directions with indices at least k. -/
inductive Tower (δ : ℝ) :
    {G : Type} → {L : Local G} → (C : Chart L) → {r : ℕ} →
      (Fin r → G) → (Fin r → ℝ) → (ℕ → G → Prop) → Prop
  | stop {G : Type} {L : Local G} (C : Chart L) (done : ∀ x, C.d x ≤ δ → x = L.e) :
    Tower δ C (Fin.elim0 : Fin 0 → G) Fin.elim0 (fun _ x => x = L.e)
  | step {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)
      (small : C.d U.u ≤ δ) {r : ℕ} {g : Fin r → U.Q} {m : Fin r → ℝ}
      {S : ℕ → U.Q → Prop} (prev : Tower δ U.nextChart g m S) :
    Tower δ C (U.liftGen g) (snoc m (C.d U.u)) (U.pull r S)

def limit : ℕ → ℕ → ℝ
  | 0, P => min (1/10000) (1/(100*((P:ℝ)+1)))
  | D+1, P => min (1/10000) (limit D (P*(2^8)^(D+1)))

theorem limit_pos (D P : ℕ) : 0 < limit D P := by
  induction D generalizing P with
  | zero => rw [limit]; positivity
  | succ D ih => rw [limit]; exact lt_min (by norm_num) (ih _)

theorem limit_small (D P : ℕ) : limit D P ≤ 1/10000 := by
  cases D <;> rw [limit] <;> exact min_le_left _ _

def growth (r : ℕ) : ℝ := 10000000000^r

theorem growth_succ (n : ℕ) : growth (n+1) = 10000000000 * growth n := pow_succ' _ _
theorem growth_one (n : ℕ) : 1 ≤ growth n := one_le_pow₀ (by norm_num)
theorem growth_pos (n : ℕ) : 0 < growth n := zero_lt_one.trans_le (growth_one _)
theorem growth_mono {n k : ℕ} (le : k ≤ n) : growth k ≤ growth n :=
  pow_le_pow_right₀ (by norm_num) le

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem construct {D P : ℕ} (hp : 0 < P) (pack : C.Packing D P) (le : δ ≤ limit D P) :
    ∃ r ≤ D, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S := by
  induction D generalizing G P with
  | zero =>
    refine ⟨0,le_rfl,_,_,_,Tower.stop C ?_⟩
    intro x hx
    by_contra ne
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit,le_min_iff] at le
    have e := (le_div_iff₀ (by positivity)).mp le.2
    have b := mul_le_mul_of_nonneg_left (hu.trans hx) (Nat.cast_nonneg (α := ℝ) P)
    linarith only [e,b,U.base pack,U.pos,hu,hx]
  | succ D ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact ⟨0,by omega,_,_,_,Tower.stop C done⟩
    push Not at done
    obtain ⟨x,hx,ne⟩ := done
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit,le_min_iff] at le
    obtain ⟨r,hr,g,m,S,t⟩ := ih (by positivity) (U.drop hp pack) le.2
    exact ⟨r+1,by omega,_,_,_,Tower.step U (hu.trans hx) t⟩

theorem weights (T : Tower δ C g m S) :
    ∀ i, 0 < m i ∧ m i ≤ δ ∧ C.d (g i) ≤ m i := by
  induction T with
  | stop => exact fun i => Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snoc,U.pos,small]
    simp only [snoc,Fin.snoc_castSucc,U.lift_cast]
    exact ⟨(ih j).1,(ih j).2.1,(U.lift_length g j).trans (ih j).2.2⟩

theorem pos (T : Tower δ C g m S) (i : Fin r) : 0 < m i := (T.weights i).1
theorem le (T : Tower δ C g m S) (i : Fin r) : m i ≤ δ := (T.weights i).2.1
theorem gen (T : Tower δ C g m S) (i : Fin r) : C.d (g i) ≤ m i := (T.weights i).2.2

theorem unit (T : Tower δ C g m S) : ∀ k, S k L.e := by
  induction T with
  | stop => exact fun _ => rfl
  | step U _ _ ih =>
    intro k
    unfold Direction.pull
    split
    · exact ih k
    rfl

theorem tiny (T : Tower δ C g m S) (cut : δ ≤ 1/10000) :
    ∀ x, growth r * C.d x ≤ δ → S 0 x := by
  induction T with
  | stop C done =>
    intro x hx
    exact done x (by simpa [growth] using hx)
  | @step G L C U small r g m S prev ih =>
    intro x hx
    rw [Direction.pull,if_pos (Nat.zero_le _)]
    have nx := C.nn x
    have b := le_mul_of_one_le_left nx (growth_one (r+1))
    have p : C.d x ≤ 1/10000 := b.trans (hx.trans cut)
    apply ih
    rw [growth_succ] at hx
    change growth r * U.norm (U.pi x) ≤ _
    exact (mul_le_mul_of_nonneg_left (U.norm_pi p) (growth_pos _).le).trans
      (by linarith only [hx,mul_nonneg (growth_pos r).le nx])

end Tower
end BGT.Local.Chart

namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L} {δ : ℝ}

/-- The slack of a second block of E directions pays for the packing losses. -/
def linearRadius (D : ℕ) := 1 / (2:ℝ)^(128*(D+1))

theorem linearRadius_pos (D : ℕ) : 0 < linearRadius D := by unfold linearRadius; positivity

theorem linearRadius_small (D : ℕ) : linearRadius D ≤ 1/10000 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (by norm_num : (10000:ℝ) ≤ 2^14).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

namespace Tower

/-- Fail to stop m times and one can stack full strings all the way back.
The scale at which the packed family is produced depends only on m. -/
theorem stack_or_stop (m n : ℕ) (sm : δ ≤ 1/10000)
    (room : δ ≤ 1 / (2:ℝ)^(4+33*m+n)) :
    (∃ r < m, ∃ g : Fin r → G, ∃ b S, Tower δ C g b S) ∨
    (∃ a : ℝ, 1/(2:ℝ)^(4+25*m) ≤ a ∧ a ≤ 1/10 ∧
      ∃ (α : Type) (_ : Fintype α) (f : α → G),
        C.Packed a (a/2^(n+8*m)) f ∧ 2^(n*m) ≤ Fintype.card α) := by
  induction m generalizing G with
  | zero =>
    right
    refine ⟨1/10,by norm_num,le_rfl,Unit,inferInstance,fun _ => L.e,
      ⟨fun _ => by rw [C.unit]; norm_num,fun _ _ _ => Subsingleton.elim _ _⟩,by simp⟩
  | succ m ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact .inl ⟨0,by omega,_,_,_,Tower.stop C done⟩
    push Not at done
    obtain ⟨x,hx,ne⟩ := done
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans sm)
    have cut := hu.trans hx
    have old := room.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show 4+33*m+n ≤ 4+33*(m+1)+n by omega)))
    rcases ih (C := U.nextChart) old with ⟨r,lt,g,b,S,T⟩ | ⟨a,lo,hi,α,inst,f,p,large⟩
    · exact .inl ⟨r+1,by omega,_,_,_,Tower.step U cut T⟩
    have pos : 0 < a := lt_of_lt_of_le (by positivity) lo
    have next : 1 / (2:ℝ)^(4+25*(m+1)) ≤ a/25000000 := by
      apply le_trans _ (div_le_div_of_nonneg_right lo (by norm_num : (0:ℝ) ≤ 25000000))
      rw [div_div,show 4+25*(m+1) = 4+25*m+25 by omega,pow_add]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
    have step : C.d U.u ≤ (a/25000000)/2^(n+8*m) := by
      apply (cut.trans room).trans
      apply le_trans _ (div_le_div_of_nonneg_right next (show (0:ℝ) ≤ 2^(n+8*m) by positivity))
      rw [div_div,← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    obtain ⟨g,pg⟩ := U.enlarge pos hi p step (.inl rfl)
    rw [show n+8*m+8 = n+8*(m+1) by omega] at pg
    right
    refine ⟨_,next.trans (by linarith),by linarith,_,inferInstance,g,pg,?_⟩
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_succ n m,pow_add]
    exact Nat.mul_le_mul large (Nat.pow_le_pow_right (by decide) (by omega))

theorem construct_at {E P : ℕ} (sm : δ ≤ linearRadius (2*E)) (p : P ≤ 2^E) (pack : C.Packing E P) :
    ∃ r ≤ 2*E, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S := by
  let d := 2*E+1
  have room : linearRadius (2*E) ≤ 1/(2:ℝ)^(4+33*d+16*d) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold d; omega))
  rcases stack_or_stop (C := C) d (16*d) (sm.trans (linearRadius_small _)) (sm.trans room) with
    ⟨r,lt,g,m,S,T⟩ | ⟨a,lo,hi,α,inst,f,q,large⟩
  · exact ⟨r,Nat.le_of_lt_succ lt,g,m,S,T⟩
  have b := large.trans ((pack _ a (lt_of_lt_of_le (by positivity) lo) hi f q).trans
    (Nat.mul_le_mul_right _ p))
  rw [← pow_mul,← pow_add] at b
  have e : E + (16*d+8*d)*E < 16*d*d := by unfold d; nlinarith
  exact False.elim ((Nat.not_lt_of_ge b) (Nat.pow_lt_pow_right (by decide) e))

theorem construct_linear {E P : ℕ} (p : P ≤ 2^E) (pack : C.Packing E P) :
    ∃ r ≤ 2*E, ∃ g : Fin r → G, ∃ m S, Tower (linearRadius (2*E)) C g m S := by
  exact construct_at le_rfl p pack

end Tower
end BGT.Local.Chart
end

-- EffectiveBGT/Expansion
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

theorem split_val (C : Chart L) (x y : List G) (le : weightSum C.d x + weightSum C.d y ≤ 1) :
    L.val (x++y) = L.total (L.val x) (L.val y) := (L.total_eq (C.split x y le)).symm

namespace Direction
variable (U : C.Direction)

theorem kernel_lift {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (e : U.pi x = U.pi y) :
    ∃ k : ℤ, C.bill U.u k ≤ 3*(C.d x + C.d y) ∧ L.total x (L.zpower U.u k) = y := by
  obtain ⟨k,bk,m⟩ := (U.pi_eq hx hy).mp e
  exact ⟨k,U.related_cost (hx.trans (by norm_num)) (hy.trans (by norm_num))
    (bk.trans (by norm_num)) m,m⟩

theorem unique_power {k l : ℤ} (hk : C.bill U.u k ≤ 1/10) (hl : C.bill U.u l ≤ 1/10)
    (e : L.zpower U.u k = L.zpower U.u l) : k = l := by
  have b := C.power_dist hk hl
  rw [e,dist,L.total_eq (L.leftInv _),C.unit] at b
  by_contra ne
  linarith only [b,C.bill_ge (show -k+l ≠ 0 by omega) U.u,U.pos]

theorem split_ordered {g : Fin r → U.Q} {m : Fin r → ℝ}
    (gen : ∀ i, U.nextChart.d (g i) ≤ m i) (n : Fin (r+1) → ℤ)
    (le : expCost (snoc m (C.d U.u)) n ≤ 1/1000000) :
    let x := L.val (L.sequence (fun i => U.rep (g i)) (initVec n))
    let z := L.val (L.sequence (U.liftGen g) n)
    L.mul x (L.zpower U.u (n (Fin.last r))) z ∧ U.pi z =
      U.quotient.val (U.quotient.sequence g (initVec n)) ∧
    expCost m (initVec n) ≤ 1/1000000 ∧ C.bill U.u (n (Fin.last r)) ≤ 1/10 := by
  let w := L.sequence (fun i => U.rep (g i)) (initVec n)
  let k := n (Fin.last r)
  have sw : weightSum C.d w ≤ expCost m (initVec n) :=
    C.sequence_cost (fun i => (U.lift_length g i).trans (gen i)) _
  rw [expCost_succ,initVec_snoc] at le
  simp only [snoc,Fin.snoc_last] at le
  change expCost m (initVec n) + C.bill U.u k ≤ _ at le
  have p := weightSum_nn C.nn w
  have q := C.bill_nn U.u k
  have b : weightSum C.d w + weightSum C.d (L.block U.u k) ≤ 1 := by
    rw [cost_block]; linarith
  have h := C.split w _ b
  dsimp only
  rw [U.sequence_snoc]
  refine ⟨h,?_,by linarith,by linarith⟩
  have x := C.short w (by linarith)
  change U.pi (L.val (w ++ L.block U.u k)) = _
  rw [C.split_val w _ b]
  have same : U.pi (L.total (L.val w) (L.zpower U.u k)) = U.pi (L.val w) := by
    have d := C.power_le (by linarith : C.bill U.u k ≤ 1)
    have f := C.total_le (x := L.val w) (y := L.zpower U.u k) (by linarith)
    exact ((U.pi_eq (by linarith : C.d (L.val w) ≤ 1/10000)
      (by linarith : C.d (L.total (L.val w) (L.zpower U.u k)) ≤ 1/10000)).mpr
      ⟨k,by linarith,rfl⟩).symm
  exact same.trans (U.pi_sequence g _ (by change weightSum C.d w ≤ _; linarith))

end Direction

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem empty_blocks {α β : Type} (l : List α) : (l.flatMap (fun _ => ([] : List β))) = [] := by
  induction l <;> simp_all

theorem expand (T : Tower δ C g m S) (k : ℕ) (x : G)
    (mem : S k x) (le : growth r * C.d x ≤ 1/1000000) :
    ∃ n : Fin r → ℤ, expCost m n ≤ growth r * C.d x ∧
      (∀ i, i.val < k → n i = 0) ∧ L.val (L.sequence g n) = x := by
  by_cases z : x = L.e
  · subst x
    refine ⟨0,?_,fun _ _ => rfl,?_⟩
    · simp [expCost,C.unit]
    rw [sequence_eq]
    simp [block,val,empty_blocks]
  induction T with
  | stop => exact (z mem).elim
  | @step G L C U small r g m S prev ih =>
    rw [Direction.pull] at mem
    have kr : k ≤ r := by split at mem <;> first | assumption | contradiction
    rw [if_pos kr] at mem
    let B := growth (r+1)*C.d x
    have nx := C.nn x
    have base := mul_nonneg (growth_pos r).le nx
    have xle : C.d x ≤ B/10000000000 := by
      unfold B
      rw [growth_succ]
      linarith only [le_mul_of_one_le_left nx (growth_one r)]
    have xb : B ≤ 1/1000000 := le
    have hx : C.d x ≤ 1/10000 := by linarith
    have b : growth r * U.nextChart.d (U.pi x) ≤ B/30 := by
      unfold B
      rw [growth_succ]
      change growth r * U.norm (U.pi x) ≤ _
      linarith only [mul_le_mul_of_nonneg_left (U.norm_pi hx) (growth_pos r).le,base]
    have aux : ∃ n : Fin r → ℤ, expCost m n ≤ B/30 ∧
        (∀ i, i.val < k → n i = 0) ∧ U.quotient.val (U.quotient.sequence g n) = U.pi x := by
      by_cases ze : U.pi x = U.quotient.e
      · refine ⟨0,?_,fun _ _ => rfl,?_⟩
        · simp [expCost]; linarith
        rw [ze,sequence_eq]
        simp [block,val,empty_blocks]
      obtain ⟨n,bn,p,q⟩ := ih (U.pi x) mem (by linarith) ze
      exact ⟨n,bn.trans b,p,q⟩
    obtain ⟨n,bn,p,q⟩ := aux
    let w := L.sequence (fun i => U.rep (g i)) n
    have sw : weightSum C.d w ≤ expCost m n :=
      C.sequence_cost (fun i => (U.lift_length g i).trans (prev.gen i)) _
    have wy := C.short w (by linarith)
    have e : U.pi (L.val w) = U.pi x :=
      (U.pi_sequence g n (show weightSum C.d w ≤ _ by linarith)).trans q
    obtain ⟨j,bj,mj⟩ := U.kernel_lift (by linarith) hx e
    refine ⟨snoc n j,?_,?_,?_⟩
    · rw [expCost_succ,initVec_snoc,initVec_snoc]
      simp only [snoc,Fin.snoc_last]
      change expCost m n + C.bill U.u j ≤ B
      linarith
    · intro i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · intro h
        rw [Fin.val_last] at h
        omega
      intro hi
      simp only [snoc,Fin.snoc_castSucc]
      exact p u hi
    rw [U.sequence_snoc,initVec_snoc]
    simp only [snoc,Fin.snoc_last]
    exact (C.split_val w (L.block U.u j) (by rw [cost_block]; linarith)).trans mj

theorem proper (T : Tower δ C g m S) (n l : Fin r → ℤ)
    (hn : expCost m n ≤ 1/1000000) (hl : expCost m l ≤ 1/1000000)
    (e : L.val (L.sequence g n) = L.val (L.sequence g l)) : n = l := by
  induction T with
  | stop => exact Subsingleton.elim _ _
  | @step G L C U small r g m S prev ih =>
    obtain ⟨p,a,b,c⟩ := U.split_ordered prev.gen n hn
    obtain ⟨q,d,f,h⟩ := U.split_ordered prev.gen l hl
    have eq := ih (initVec n) (initVec l) b f (a.symm.trans ((congrArg U.pi e).trans d))
    rw [eq,e] at p
    have last := U.unique_power c h (C.cancel.1 _ trivial _ trivial _ trivial _ trivial p q)
    funext i
    exact Fin.lastCases last (fun j => congrFun eq j) i

end Tower
end BGT.Local.Chart
end

-- EffectiveBGT/Commutators
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

def commWord (L : Local G) (x y : G) := [L.inv x,L.inv y,x,y]
def comm (L : Local G) (x y : G) := L.val (L.commWord x y)
def Commutes (L : Local G) (x y : G) := L.total x y = L.total y x

namespace Chart
variable (C : Chart L)

theorem inv_inv (x : G) : L.inv (L.inv x) = x := inverse_of_left (L.rightInv _)

theorem comm_eq {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.comm x y = L.total (L.inv (L.total y x)) (L.total x y) := by
  have p := C.split_val [L.inv x,L.inv y] [x,y] (by simp [C.inv]; linarith)
  rw [C.inv_total (by linarith)]
  simpa [comm,commWord,val,L.total_eq (L.right _)] using p

theorem comm_spec {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.mul (L.total y x) (L.comm x y) (L.total x y) ∧ C.d (L.comm x y) ≤ C.d x * C.d y := by
  obtain ⟨z,m,d⟩ := C.bracket x y le
  have a := C.total_le (x := y) (y := x) (by linarith)
  have nx := C.nn x
  have ny := C.nn y
  have b := C.left_undo (x := L.total y x) (y := z) (by nlinarith)
  rw [L.total_eq m] at b
  rw [C.comm_eq le,b]
  exact ⟨m,d⟩

theorem comm_inv {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.inv (L.comm x y) = L.comm y x := by
  have a := C.total_le (x := x) (y := y) (by linarith)
  have b := C.total_le (x := y) (y := x) (by linarith)
  rw [C.comm_eq le,C.comm_eq (x := y) (by linarith),
    C.inv_total (by rw [C.inv]; linarith),inv_inv]

theorem comm_one {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.comm x y = L.e ↔ L.Commutes x y := by
  have m := (C.comm_spec le).1
  constructor
  · intro e
    rw [e] at m
    exact L.unique m (L.right _)
  intro e
  unfold Commutes at e
  rw [e] at m
  exact C.cancel.1 _ trivial _ trivial _ trivial _ trivial m (L.right _)

theorem val_inv (w : List G) (le : weightSum C.d w ≤ 1/10) :
    L.val (w.reverse.map L.inv) = L.inv (L.val w) := by
  have cost : ∀ l : List G, weightSum C.d (l.reverse.map L.inv) = weightSum C.d l := by
    intro l
    simp [weightSum,List.map_map,Function.comp_def,C.inv,List.map_reverse]
  induction w with
  | nil => exact (inverse_of_left (L.left L.e)).symm
  | cons x w ih =>
    rw [weightSum_cons] at le
    have d := C.nn x
    have b := C.short w (by linarith)
    rw [List.reverse_cons,List.map_append,List.map_singleton,C.split_val _ _
      (by rw [cost]; simp [C.inv]; linarith),ih (by linarith)]
    change L.total _ (L.total _ L.e) = L.inv (L.total x (L.val w))
    rw [L.total_eq (L.right _),C.inv_total (by linarith)]

variable {r : ℕ} (g : Fin r → G)
theorem reverse_read (w : Word r) :
    (reverseSigns w).map (L.readLetter g) = (w.map (L.readLetter g)).reverse.map L.inv := by
  rw [reverseSigns,List.map_map,← List.map_reverse,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  cases b <;> simp [readLetter,inv_inv]

theorem reverse_cost (w : Word r) :
    weightSum C.d ((reverseSigns w).map (L.readLetter g)) =
      weightSum C.d (w.map (L.readLetter g)) := by
  rw [reverse_read]
  simp [weightSum,List.map_map,Function.comp_def,C.inv,List.map_reverse]

theorem bracket_eval (u v : Word r)
    (le : weightSum C.d (u.map (L.readLetter g)) + weightSum C.d (v.map (L.readLetter g)) ≤ 1/20) :
    L.val ((Local.bracket u v).map (L.readLetter g)) =
      L.comm (L.val (u.map (L.readLetter g))) (L.val (v.map (L.readLetter g))) := by
  let a := u.map (L.readLetter g)
  let b := v.map (L.readLetter g)
  change weightSum C.d a + weightSum C.d b ≤ _ at le
  have na := weightSum_nn C.nn a
  have nb := weightSum_nn C.nn b
  have ax := C.short a (by linarith)
  have bx := C.short b (by linarith)
  rw [show Local.bracket u v = (reverseSigns u ++ reverseSigns v) ++ (u++v) by
    simp [Local.bracket,List.append_assoc],List.map_append,List.map_append,List.map_append]
  rw [C.split_val _ _ (by simp only [weightSum_append,C.reverse_cost]; unfold a b at le; linarith),
    C.split_val _ _ (by rw [C.reverse_cost,C.reverse_cost]; unfold a b at le; linarith),
    C.split_val a b (by linarith),reverse_read,reverse_read]
  change L.total (L.total (L.val (a.reverse.map L.inv)) (L.val (b.reverse.map L.inv))) _ = _
  rw [C.val_inv a (by linarith),C.val_inv b (by linarith),
    C.comm_eq (x := L.val a) (y := L.val b) (by linarith),C.inv_total (by linarith)]

theorem bracket_letters (i j : Letter r)
    (le : C.d (L.readLetter g i) + C.d (L.readLetter g j) ≤ 1/20) :
    L.val ((Local.bracket [i] [j]).map (L.readLetter g)) =
      L.comm (L.readLetter g i) (L.readLetter g j) := by
  rw [C.bracket_eval g [i] [j] (by simpa using le)]
  simp [val,L.total_eq (L.right _)]

end Chart
end BGT.Local
end

-- EffectiveBGT/HallWitt
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} (C : Chart L) {r : ℕ}

namespace Free
def reduceStep (a : Letter r) (s : Word r) : Word r :=
  match s with
  | [] => [a]
  | b::w => if b = (a.1,!a.2) then w else a::b::w

def reduce (w : Word r) := w.foldr reduceStep []

def term (x y z : Fin 3) : Word 3 :=
  [(y,false)] ++ Local.bracket (Local.bracket [(x,true)] [(y,false)]) [(z,true)] ++ [(y,true)]

theorem hall_witt : reduce (term 0 1 2 ++ (term 1 2 0 ++ term 2 0 1)) = [] := by decide
theorem term_length (x y z : Fin 3) : (term x y z).length = 12 := rfl
end Free

theorem word_length_bound (g : Fin r → G) {b : ℝ} (small : ∀ i, C.d (g i) ≤ b)
    (w : Word r) : weightSum C.d (w.map (L.readLetter g)) ≤ w.length*b := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,weightSum_cons,C.read_cost,List.length_cons,Nat.cast_succ]
    linarith only [ih,small a.1]

theorem reduce_word (g : Fin r → G) (small : ∀ i, C.d (g i) ≤ 1/1000000)
    (w : Word r) (le : w.length ≤ 100) :
    (Free.reduce w).length ≤ w.length ∧
    L.val (w.map (L.readLetter g)) = L.val ((Free.reduce w).map (L.readLetter g)) := by
  induction w with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons a w ih =>
    rw [List.length_cons] at le
    obtain ⟨l,e⟩ := ih (by omega)
    rw [show Free.reduce (a::w) = Free.reduceStep a (Free.reduce w) from rfl]
    rw [show L.val ((a::w).map (L.readLetter g)) =
      L.total (L.readLetter g a) (L.val (w.map (L.readLetter g))) from rfl,e]
    cases eq : Free.reduce w with
    | nil => exact ⟨by simp [Free.reduceStep],rfl⟩
    | cons b v =>
      rw [eq,List.length_cons] at l
      rw [Free.reduceStep]
      split
      · rename_i h
        subst b
        refine ⟨by simp; omega,?_⟩
        have rev : L.readLetter g (a.1,!a.2) = L.inv (L.readLetter g a) := by
          cases a with
          | mk i t => cases t <;> simp [readLetter,inv_inv]
        let x := L.readLetter g a
        let z := L.val (v.map (L.readLetter g))
        have hx : C.d x ≤ 1/1000000 := (C.read_cost _ _).le.trans (small _)
        have b := C.word_length_bound g small v
        have u : (v.length:ℝ) ≤ 100 := by exact_mod_cast (show v.length ≤ 100 by omega)
        have hz : C.d z ≤ 1/100 := (C.short _ (by linarith)).trans (by linarith)
        rw [List.map_cons,rev]
        change L.total x (L.total (L.inv x) z) = z
        rw [← C.assoc (by rw [C.inv]; linarith),L.total_eq (L.rightInv _),L.total_eq (L.left _)]
      exact ⟨by simp; omega,rfl⟩

theorem term_eval (g : Fin 3 → G) (small : ∀ i, C.d (g i) ≤ 1/1000000) (x y z : Fin 3) :
    L.val ((Free.term x y z).map (L.readLetter g)) = L.e ↔
      L.Commutes (L.comm (g x) (L.inv (g y))) (g z) := by
  let a := Local.bracket [(x,true)] [(y,false)]
  let b := Local.bracket a [(z,true)]
  let c := L.comm (g x) (L.inv (g y))
  have ha := C.word_length_bound g small a
  have hb := C.word_length_bound g small b
  rw [show a.length = 4 from rfl] at ha
  rw [show b.length = 10 from rfl] at hb
  norm_num only [Nat.cast_ofNat] at ha hb
  have ac : L.val (a.map (L.readLetter g)) = c := by
    have d := C.bracket_letters g (x,true) (y,false)
      (by simp only [C.read_cost]; linarith [small x,small y])
    exact d
  have sz : L.readLetter g (z,true) = g z := rfl
  have bc : L.val (b.map (L.readLetter g)) = L.comm c (g z) := by
    have d := C.bracket_eval g a [(z,true)]
      (by simp only [List.map_singleton,weightSum_cons,weightSum_nil,sz]; linarith [small z])
    rw [ac,List.map_singleton,sz,show L.val [g z] = g z from L.total_eq (L.right _)] at d
    exact d
  have sc := C.short (a.map (L.readLetter g)) (by linarith)
  rw [ac] at sc
  let t := L.comm c (g z)
  have sy := small y
  have st : C.d t ≤ 1/1000 := by
    have e := C.short (b.map (L.readLetter g)) (by linarith)
    rw [bc] at e
    unfold t
    linarith
  have m := C.binary (x := L.inv (g y)) (y := L.total t (g y))
    (by rw [C.inv]; linarith [C.total_le (x := t) (y := g y) (by linarith)])
  have eq : L.val ((Free.term x y z).map (L.readLetter g)) =
      L.total (L.inv (g y)) (L.total t (g y)) := by
    change L.val (([(y,false)] ++ b ++ [(y,true)]).map (L.readLetter g)) = _
    rw [List.append_assoc,List.map_append,List.map_append,List.map_singleton,List.map_singleton]
    change L.total (L.inv (g y)) (L.val (b.map (L.readLetter g) ++ [g y])) = _
    rw [C.split_val _ _ (by rw [weightSum_cons,weightSum_nil]; linarith),bc,
      show L.val [g y] = g y from L.total_eq (L.right _)]
  rw [eq,← C.comm_one (x := c) (y := g z) (by linarith [small z])]
  change _ ↔ t = L.e
  constructor
  · intro e
    rw [e] at m
    have k := C.cancel.1 _ trivial _ trivial _ trivial _ trivial m (L.leftInv _)
    have p := C.binary (x := t) (y := g y) (by linarith)
    rw [k] at p
    exact C.cancel.2.1 _ trivial _ trivial _ trivial _ trivial p (L.left _)
  intro e
  rw [e,L.total_eq (L.left _),L.total_eq (L.leftInv _)]

theorem hall_witt {x y z : G} (hx : C.d x ≤ 1/1000000)
    (hy : C.d y ≤ 1/1000000) (hz : C.d z ≤ 1/1000000)
    (p : L.Commutes (L.comm y (L.inv z)) x)
    (q : L.Commutes (L.comm z (L.inv x)) y) :
    L.Commutes (L.comm x (L.inv y)) z := by
  let g : Fin 3 → G := fun i => if i = 0 then x else if i = 1 then y else z
  have small (i : Fin 3) : C.d (g i) ≤ 1/1000000 := by
    unfold g
    split
    · exact hx
    split <;> assumption
  let f := L.readLetter g
  let w := Free.term 0 1 2
  let v := Free.term 1 2 0
  let u := Free.term 2 0 1
  have van : L.val ((w ++ (v ++ u)).map f) = L.e := by
    have e := (C.reduce_word g small (w ++ (v ++ u)) (by unfold w v u; decide)).2
    rw [Free.hall_witt] at e
    exact e
  have b (a b c : Fin 3) : weightSum C.d ((Free.term a b c).map f) ≤ 1/100 :=
    (C.word_length_bound g small _).trans (by rw [Free.term_length]; norm_num)
  have ew : weightSum C.d (w.map f) ≤ 1/100 := b 0 1 2
  have ev : weightSum C.d (v.map f) ≤ 1/100 := b 1 2 0
  have eu : weightSum C.d (u.map f) ≤ 1/100 := b 2 0 1
  have a : L.val (v.map f) = L.e := (C.term_eval g small 1 2 0).mpr p
  have d : L.val (u.map f) = L.e := (C.term_eval g small 2 0 1).mpr q
  rw [List.map_append,List.map_append,C.split_val _ _ (by rw [weightSum_append]; linarith),
    C.split_val _ _ (by linarith),a,d,L.total_eq (L.right _),L.total_eq (L.right _)] at van
  exact (C.term_eval g small 0 1 2).mp van

end BGT.Local.Chart
end

-- EffectiveBGT/Tails
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

namespace Direction
variable (U : C.Direction)

theorem pi_unit : U.pi U.u = U.quotient.e := by
  apply Eq.symm
  apply (U.pi_eq (by rw [C.unit]; norm_num) U.small).mpr
  exact ⟨1,by rw [C.bill_one]; linarith [U.small],by rw [zpower_one,L.total_eq (L.left _)]⟩

theorem pi_read_cast (g : Fin r → U.Q) (i : Fin r) (s : Bool) :
    U.pi (L.readLetter (U.liftGen g) (i.castSucc,s)) =
      U.quotient.readLetter g (i,s) := by
  simpa only [readLetter,lift_cast] using U.pi_read g (i,s)

theorem pi_read_last (g : Fin r → U.Q) (s : Bool) :
    U.pi (L.readLetter (U.liftGen g) (Fin.last r,s)) = U.quotient.e := by
  simp only [readLetter,lift_last]
  split
  · exact U.pi_unit
  rw [← U.flip_pi U.small,U.pi_unit]
  exact (inverse_of_left (U.quotient.left U.quotient.e))

theorem small_pi {x : G} (hx : growth (r+1)*C.d x ≤ 1/10000) :
    growth r * U.nextChart.d (U.pi x) ≤ growth (r+1)*C.d x := by
  have b := (le_mul_of_one_le_left (C.nn x) (growth_one _)).trans hx
  change growth r * U.norm (U.pi x) ≤ _
  rw [growth_succ]
  linarith only [mul_le_mul_of_nonneg_left (U.norm_pi b) (growth_pos r).le,
    mul_nonneg (growth_pos r).le (C.nn x)]

theorem quotient_comm {x y z : G} (hx : C.d x ≤ 1/1000000) (hy : C.d y ≤ 1/1000000)
    (hz : C.d z ≤ 1/1000000) (m : L.mul (L.total y x) z (L.total x y)) :
    U.quotient.mul (U.quotient.total (U.pi y) (U.pi x)) (U.pi z)
      (U.quotient.total (U.pi x) (U.pi y)) := by
  have a : C.d (L.total x y) ≤ 1/10000 := (C.total_le (by linarith)).trans (by linarith)
  have b : C.d (L.total y x) ≤ 1/10000 := (C.total_le (by linarith)).trans (by linarith)
  rw [U.pi_mul (by linarith) (by linarith) b,U.pi_mul (by linarith) (by linarith) a]
  exact U.descend b (by linarith) a m

end Direction

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem signed (T : Tower δ C g m S) (a : Letter r) : S 0 (L.readLetter g a) := by
  induction T with
  | stop => exact Fin.elim0 a.1
  | @step G L C U small r g m S prev ih =>
    rw [Direction.pull,if_pos (Nat.zero_le _)]
    obtain ⟨i,s⟩ := a
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [U.pi_read_last]
      exact prev.unit _
    rw [U.pi_read_cast]
    exact ih _

theorem multiply (T : Tower δ C g m S) {x y : G} (hx : S 0 x) (hy : S 0 y)
    (le : growth r * (C.d x + C.d y) ≤ 1/100000) : S 0 (L.total x y) := by
  induction T with
  | @stop G L C done =>
    change x = L.e at hx
    change y = L.e at hy
    subst x y
    exact L.total_eq (L.left _)
  | @step G L C U small r g m S prev ih =>
    simp only [Direction.pull,if_pos (Nat.zero_le _)] at hx hy ⊢
    have nx := C.nn x
    have ny := C.nn y
    have a := (le_mul_of_one_le_left (add_nonneg nx ny) (growth_one _)).trans le
    have b := C.total_le (x := x) (y := y) (by linarith)
    rw [← U.pi_mul (by linarith) (by linarith) (by linarith)]
    apply ih hx hy
    have px := mul_nonneg (growth_pos (r+1)).le nx
    have py := mul_nonneg (growth_pos (r+1)).le ny
    have u := U.small_pi (r := r) (x := x) (by linarith)
    have v := U.small_pi (r := r) (x := y) (by linarith)
    linarith only [u,v,le]

theorem word (T : Tower δ C g m S) (w : List G) (mem : ∀ x ∈ w, S 0 x)
    (le : growth r * weightSum C.d w ≤ 1/1000000) : S 0 (L.val w) := by
  induction w with
  | nil => exact T.unit _
  | cons x w ih =>
    rw [weightSum_cons] at le
    have nx := mul_nonneg (growth_pos r).le (C.nn x)
    have b : growth r * weightSum C.d w ≤ 1/1000000 := by linarith
    have sw := C.short w (by
      linarith [(le_mul_of_one_le_left (weightSum_nn C.nn w) (growth_one _)).trans b])
    change S 0 (L.total x (L.val w))
    exact T.multiply (mem x (by simp)) (ih (fun a ha => mem a (by simp [ha])) b)
      (by linarith only [mul_le_mul_of_nonneg_left sw (growth_pos r).le,le,nx])

theorem read_le (T : Tower δ C g m S) (i : Fin r) (s : Bool) :
    C.d (L.readLetter g (i,s)) ≤ m i := (C.read_cost _ _).le.trans (T.gen i)

theorem bracket_tail (T : Tower δ C g m S) (cut : δ ≤ 1/1000000)
    (i j : Fin r) (lt : i < j) (s t : Bool) (z : G)
    (comm : L.mul (L.total (L.readLetter g (j,t)) (L.readLetter g (i,s))) z
      (L.total (L.readLetter g (i,s)) (L.readLetter g (j,t)))) :
    S (j.val+1) z := by
  induction T with
  | stop => exact Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    have T := Tower.step U small prev
    have bound (a : Fin (r+1)) (b : Bool) :
        C.d (L.readLetter (U.liftGen g) (a,b)) ≤ 1/1000000 :=
      (T.read_le a b).trans ((T.le a).trans cut)
    induction j using Fin.lastCases with
    | last =>
      have e : C.d (L.readLetter (U.liftGen g) (Fin.last r,t)) = C.d U.u := by
        rw [C.read_cost]; simp
      have q := U.central e ((bound i s).trans (by norm_num))
      rw [q] at comm
      have ez := C.cancel.1 _ trivial _ trivial _ trivial _ trivial comm (L.right _)
      rw [ez]
      exact T.unit _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last _) lt)
      | cast i =>
        have hx := bound i.castSucc s
        have hy := bound j.castSucc t
        obtain ⟨v,p,b⟩ := C.bracket _ _ (by linarith : C.d (L.readLetter (U.liftGen g)
          (i.castSucc,s)) + C.d (L.readLetter (U.liftGen g) (j.castSucc,t)) ≤ 1/10)
        rw [C.cancel.1 _ trivial _ trivial _ trivial _ trivial p comm] at b
        have hz : C.d z ≤ 1/1000000 := b.trans
          ((mul_le_mul hx hy (C.nn _) (by norm_num)).trans (by norm_num))
        have q := U.quotient_comm hx hy hz comm
        rw [U.pi_read_cast,U.pi_read_cast] at q
        rw [Direction.pull,if_pos (show j.castSucc.val + 1 ≤ r from j.isLt)]
        exact ih i j (Fin.castSucc_lt_castSucc_iff.mp lt) (U.pi z) q

end Tower
end BGT.Local.Chart
end

-- EffectiveBGT/Boxes
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r D P : ℕ} {δ : ℝ}

/-- The enlargement used to count ordered coordinate vectors for arbitrary words. -/
def factor (_ : ℕ) : ℕ := 4
def normalC (D : ℕ) : ℝ := ((factor D ^ D : ℕ) : ℝ)

theorem factor_one (D : ℕ) : 1 ≤ factor D := by unfold factor; decide
theorem normalC_one (D : ℕ) : 1 ≤ normalC D := by
  unfold normalC
  exact_mod_cast one_le_pow₀ (factor_one D)

def cutoff (D P : ℕ) := min (limit D P) (linearRadius D)

theorem cutoff_pos (D P : ℕ) : 0 < cutoff D P :=
  lt_min (limit_pos D P) (linearRadius_pos D)

theorem normalC_eq (D : ℕ) : normalC D = (2:ℝ)^(2*D) := by
  rw [normalC,factor,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  norm_num

/-- All the local product domains are fixed before the choice of chart. -/
structure Budget (r D : ℕ) (δ : ℝ) : Prop where
  rank : r ≤ D
  pos : 0 < δ
  tiny : growth r * δ ≤ 1/1000000
  boxes : growth r * (r*δ) ≤ 1/10000000
  aux : (r:ℝ)*(normalC D * δ) ≤ 1
  tree : (4:ℝ)^(r+1)*δ ≤ 1/10

  slack : (growth r)^3 * ((r:ℝ)+1)^2 * δ ≤ 1/10000000

theorem growth_le_pow (D : ℕ) : growth D ≤ (2:ℝ)^(34*D) := by
  rw [growth,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem succ_le_pow (D : ℕ) : (D:ℝ)+1 ≤ 2^D := by
  exact_mod_cast (show D+1 ≤ 2^D from Nat.lt_two_pow_self)

theorem radius_budget (h : r ≤ D) (pos : 0 < δ) (le : δ ≤ linearRadius D) :
    Budget r D δ := by
  have g := growth_pos r
  have sub {b : ℝ} {n : ℕ} (_p : 0 ≤ b) (bnd : b ≤ 2^n) (hn : n+24 ≤ 128*(D+1)) :
      b*δ ≤ 1/10000000 := by
    apply (mul_le_mul bnd le pos.le (by positivity)).trans
    rw [linearRadius,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (mul_le_mul_of_nonneg_left (by norm_num : (10000000:ℝ) ≤ 2^24) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hn)
  have gr := growth_le_pow r
  have z := succ_le_pow r
  have v : (r:ℝ) ≤ 2^r := by linarith
  refine ⟨h,pos,?_,?_,?_,?_,?_⟩
  · exact (sub g.le gr (by omega)).trans (by norm_num)
  · rw [← mul_assoc]
    exact sub (by positivity) ((mul_le_mul gr v (by positivity) (by positivity)).trans_eq
      (pow_add _ _ _).symm) (by omega)
  · rw [← mul_assoc,normalC_eq]
    exact (sub (by positivity) ((mul_le_mul_of_nonneg_right v (by positivity)).trans_eq
      (pow_add _ _ _).symm) (by omega)).trans (by norm_num)
  · rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact (sub (by positivity) le_rfl (by omega)).trans (by norm_num)
  · have u := mul_le_mul (pow_le_pow_left₀ g.le gr 3)
      (pow_le_pow_left₀ (by positivity) z 2) (by positivity) (by positivity)
    rw [← pow_mul,← pow_mul,← pow_add] at u
    exact sub (by positivity) u (by omega)

theorem cutoff_budget (P : ℕ) (h : r ≤ D) : Budget r D (cutoff D P) :=
  radius_budget h (cutoff_pos _ _) (min_le_right _ _)

theorem Budget.small (b : Budget r D δ) : δ ≤ 1/1000000 :=
  (le_mul_of_one_le_left b.pos.le (growth_one r)).trans b.tiny

theorem Budget.cost (b : Budget r D δ) : (r:ℝ)*δ ≤ 1/1000000 :=
  (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) b.pos.le)
    (growth_one r)).trans (b.boxes.trans (by norm_num))

def sides (δ : ℝ) (m : Fin r → ℝ) := fun i => δ / m i

def values (L : Local G) (g : Fin r → G) (N : Fin r → ℝ) : Set G :=
  {z | ∃ w, Fits N w ∧ L.Product (w.map (L.readLetter g)) z}

def progression (C : Chart L) (g : Fin r → G) (N : Fin r → ℝ) : Finset G :=
  letI := C.finite
  (Set.toFinite (values L g N)).toFinset

variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop} {N : Fin r → ℝ}

theorem mem_progression {x : G} : x ∈ C.progression g N ↔ x ∈ values L g N := by
  unfold progression
  exact Set.Finite.mem_toFinset _

theorem values_box (C : Chart L) {c : ℝ} (le : ∀ i, N i * C.d (g i) ≤ c)
    (small : (r:ℝ)*c ≤ 1) : L.Box g N (values L g N) :=
  ⟨fun _ fit => ⟨_,C.product _ ((C.fits_cost fit le).trans small)⟩,fun _ => Iff.rfl⟩

namespace Tower
variable (T : Tower δ C g m S)
include T

theorem side_one (i : Fin r) : 1 ≤ sides δ m i := (one_le_div (T.pos i)).mpr (T.le i)

theorem side_pos (i : Fin r) : 0 < sides δ m i := zero_lt_one.trans_le (T.side_one i)

theorem side_cost (i : Fin r) : sides δ m i * C.d (g i) ≤ δ :=
  (mul_le_mul_of_nonneg_left (T.gen i) (T.side_pos i).le).trans_eq
    (div_mul_cancel₀ _ (T.pos i).ne')

theorem main_box (b : Budget r D δ) :
    L.Box g (sides δ m) (C.progression g (sides δ m)) :=
  ⟨(C.values_box T.side_cost (b.cost.trans (by norm_num))).1,fun _ => mem_progression⟩

theorem exponent_bound (b : Budget r D δ) {n : Fin r → ℤ}
    (hn : ∀ i, |(n i:ℝ)| ≤ sides δ m i) : expCost m n ≤ 1/1000000 := by
  apply le_trans _ b.cost
  simpa [expCost] using sum_le_sum (s := univ)
    (fun i _ => (le_div_iff₀ (T.pos i)).mp (hn i))

theorem realization {n : Fin r → ℤ} (le : expCost m n ≤ 1/1000000) :
    L.Product (L.sequence g n) (L.val (L.sequence g n)) :=
  C.product _ ((C.sequence_cost T.gen n).trans (le.trans (by norm_num)))

theorem contains_ball (b : Budget r D δ) {x : G} (hx : C.d x ≤ δ/growth D) :
    x ∈ C.progression g (sides δ m) := by
  have h : growth r * C.d x ≤ δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (growth_mono b.rank) (C.nn x)).trans
      ((le_div_iff₀ (growth_pos D)).mp hx)
  obtain ⟨n,cost,_,eq⟩ := T.expand 0 x (T.tiny (b.small.trans (by norm_num)) x h)
    (h.trans b.small)
  refine mem_progression.mpr ⟨ordered n,ordered_fits.mpr ?_,?_⟩
  · intro i
    exact (le_div_iff₀ (T.pos i)).mpr ((expCost_entry T.pos n i).trans (cost.trans h))
  exact eq ▸ T.realization (cost.trans (h.trans b.small))

theorem proper_box (b : Budget r D δ) : L.Proper g (sides δ m) (normalC D) := by
  have aux (n : Fin r → ℤ) (hn : ∀ i, |(n i:ℝ)| ≤ sides δ m i / normalC D) :=
    T.exponent_bound b (n := n) (fun i =>
      (hn i).trans (div_le_self (T.side_pos i).le (normalC_one D)))
  intro n hn
  refine ⟨_,T.realization (aux n hn),?_⟩
  intro l hl p
  exact T.proper l n (aux l hl) (aux n hn) (Paths.product_val p)

theorem aux_box (b : Budget r D δ) (i j : Fin r) :
    let M := fun k => if j < k then normalC D * sides δ m k / (sides δ m i * sides δ m j) else 0
    L.Box g M (values L g M) := by
  apply C.values_box _ b.aux
  intro k
  have nc := zero_lt_one.trans_le (normalC_one D)
  have pd := b.pos
  split
  · have den := one_le_mul_of_one_le_of_one_le (T.side_one i) (T.side_one j)
    have pk := T.side_pos k
    exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity) den) (C.nn _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.side_cost k) nc.le)
  rw [zero_mul]
  positivity

theorem aux_coord (b : Budget r D δ) (i j k : Fin r) :
    growth r * (m i * m j) / m k ≤
      normalC D * sides δ m k / (sides δ m i * sides δ m j) := by
  have pi := T.pos i
  have pj := T.pos j
  have pk := T.pos k
  have pd := b.pos
  have l : growth r ≤ normalC D / δ :=
    (le_div_iff₀ pd).mpr (b.tiny.trans ((by norm_num : (1:ℝ)/1000000 ≤ 1).trans
      (normalC_one D)))
  calc
    _ ≤ (normalC D / δ) * (m i * m j) / m k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (by positivity)) pk.le
    _ = _ := by unfold sides; field_simp

theorem triangular (b : Budget r D δ) : L.Triangular g (sides δ m) (normalC D) := by
  intro i j lt a d
  let x := L.readLetter g (i,a)
  let y := L.readLetter g (j,d)
  have ux : C.d x ≤ m i := T.read_le _ _
  have uy : C.d y ≤ m j := T.read_le _ _
  have p := T.pos i
  have q := T.pos j
  have sm : C.d x + C.d y ≤ 1/20 := by linarith [T.le i,T.le j,b.small]
  obtain ⟨prod,bound⟩ := C.comm_spec (sm.trans (by norm_num))
  have hz := bound.trans (mul_le_mul ux uy (C.nn _) p.le)
  have h : m i * m j ≤ δ :=
    (mul_le_of_le_one_right p.le ((T.le j).trans (b.small.trans (by norm_num)))).trans (T.le i)
  have len := mul_le_mul_of_nonneg_left hz (growth_pos r).le
  have cost := len.trans ((mul_le_mul_of_nonneg_left h (growth_pos r).le).trans b.tiny)
  obtain ⟨n,cn,pre,eq⟩ := T.expand _ _ (T.bracket_tail b.small i j lt a d _ prod) cost
  refine ⟨_,T.aux_box b i j,L.comm x y,⟨ordered n,ordered_fits.mpr ?_,?_⟩,?_⟩
  · intro k
    split
    · exact ((le_div_iff₀ (T.pos k)).mpr
        ((expCost_entry T.pos n k).trans (cn.trans len))).trans (T.aux_coord b i j k)
    next h =>
      rw [pre k (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (le_of_not_gt h)))]
      simp
  · exact eq ▸ T.realization (cn.trans cost)
  rw [← C.bracket_letters g (i,a) (j,d) sm]
  apply C.product
  apply (C.word_length_bound g (fun k => (T.gen k).trans (T.le k)) _).trans
  rw [show (Local.bracket [(i,a)] [(j,d)]).length = 4 from rfl]
  norm_num
  linarith [b.small]

end Tower
end BGT.Local.Chart
end

-- EffectiveBGT/TotalGroup
noncomputable section
namespace BGT.Global
open scoped Pointwise
open Classical
variable {G : Type} [Group G] {Q M : Type} [Group M]

def total (G : Type) [Group G] : Local G where
  e := 1
  inv := Inv.inv
  mul a b c := a * b = c
  unique p q := p.symm.trans q
  assoc := by
    rintro a b c _ _ _ _ rfl rfl rfl rfl
    exact mul_assoc _ _ _
  left := one_mul
  right := mul_one
  leftInv := inv_mul_cancel
  rightInv := mul_inv_cancel

@[simp] theorem total_inv (x : G) : (total G).inv x = x⁻¹ := rfl

theorem product (l : List G) : (total G).Product l l.prod :=
  ⟨List.prod,rfl,by simp,rfl,fun _ _ _ _ _ => (List.prod_append).symm⟩

section
variable [DecidableEq G] {A : Finset G}

theorem power (A : Finset G) (n : ℕ) : (total G).power A n = ↑(A^n) := by
  ext x
  constructor
  · rintro ⟨w,⟨rfl,mem⟩,p⟩
    rw [p.unique _ (product w)]
    clear p
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact Finset.mem_mul.mpr ⟨a,mem a (by simp),_,ih (by intro y hy; exact mem y (by simp [hy])),rfl⟩
  · change x ∈ A^n → _
    induction n generalizing x with
    | zero =>
      simp only [pow_zero,Finset.mem_one]
      rintro rfl
      exact ⟨[],⟨rfl,by simp⟩,product []⟩
    | succ n ih =>
      rw [pow_succ',Finset.mem_mul]
      rintro ⟨y,hy,z,hz,rfl⟩
      obtain ⟨w,⟨hw,mw⟩,p⟩ := ih z hz
      rw [p.unique _ (product w)]
      refine ⟨y::w,⟨by simp [hw],?_⟩,product (y::w)⟩
      simpa using And.intro hy mw

theorem approx {K : ℝ} (one : (1:G) ∈ A) (inv : ∀ x ∈ A, x⁻¹ ∈ A)
    (cover : ∃ X : Finset G, (1:G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ X ⊆ A^3 ∧
      (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) : (total G).Approximate K A := by
  obtain ⟨X,e,i,s,c,b⟩ := cover
  rw [sq] at b
  refine ⟨⟨one,inv⟩,fun w _ => ⟨_,product w⟩,X,⟨e,i⟩,?_,c,?_⟩
  · rw [power]; exact s
  intro x hx
  exact Finset.mem_mul.mp (b (Finset.mem_mul.mpr hx))

end

namespace Window
variable (D : (total G).QuotientData Q)

def kernel : Subgroup G where
  carrier := D.H
  one_mem' := D.groupH.1.1
  inv_mem' := D.groupH.1.2 _
  mul_mem' := by
    intro x y hx hy
    obtain ⟨z,hz,m⟩ := D.groupH.2 x hx y hy
    exact (show x*y = z from m).symm ▸ hz

theorem conjugate {x y : G} (hx : x ∈ D.W) (hy : y ∈ kernel D) :
    x*y*x⁻¹ ∈ kernel D := by
  have inv : x⁻¹ ∈ D.W := D.symW.2 _ hx
  have e : (1:G) ∈ D.W := D.symW.1
  have b := D.inW hy
  have v : x*y*x⁻¹ ∈ D.V := by
    apply D.six.2
    refine ⟨[x,y,x⁻¹,1,1,1],⟨rfl,by simp [hx,b,inv,e]⟩,?_⟩
    simpa [mul_assoc] using product [x,y,x⁻¹,1,1,1]
  apply D.normal x (D.inV hx) y hy _ v
  simpa [mul_assoc] using product [x,y,x⁻¹]

theorem normalizes {x : G} (hx : x ∈ D.W) : x ∈ Subgroup.normalizer (kernel D) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨conjugate D hx,fun h => ?_⟩
  have b := conjugate D (show x⁻¹ ∈ D.W from D.symW.2 x hx) h
  simpa [mul_assoc] using b

theorem fiber {x y : G} (hx : x ∈ D.W) (hy : y ∈ D.W) (e : D.π x = D.π y) :
    x*y⁻¹ ∈ kernel D := by
  obtain ⟨z,h,m⟩ := (D.fibers x hx y hy).mp e
  exact (show x*y⁻¹ = z from m).symm ▸ h

theorem kernel_pi {x : G} (hx : x ∈ kernel D) : D.π x = D.quotient.e := by
  rw [← D.identity]
  exact (D.fibers x (D.inW hx) _ D.symW.1).mpr ⟨x,hx,show x * (1:G)⁻¹ = x by simp⟩

variable {U : Subgroup G} (f : U →* M)

/-- Relate a local class to the image of one of its representatives. -/
def Represents (q : Q) (m : M) : Prop :=
  ∃ x : U, x.val ∈ D.W ∧ D.π x.val = q ∧ f x = m

variable (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
include sub kill

theorem transfer {q : Q} {m : M} (h : Represents D f q m)
    {y : G} (hy : y ∈ D.W) (ey : D.π y = q) :
    ∃ b : y ∈ U, f ⟨y,b⟩ = m := by
  obtain ⟨x,hx,ex,rfl⟩ := h
  have k := fiber D hy hx (ey.trans ex.symm)
  have b : y ∈ U := by simpa using U.mul_mem (sub k) x.property
  refine ⟨b,?_⟩
  have t : f ((⟨y,b⟩ : U) * x⁻¹) = 1 := kill k
  rwa [map_mul,map_inv,mul_inv_eq_one] at t

theorem multiply {a b c : Q} {u v : M} (ha : Represents D f a u)
    (hb : Represents D f b v) (m : D.quotient.mul a b c) : Represents D f c (u*v) := by
  obtain ⟨x,hx,y,hy,z,hz,ex,ey,ez,p⟩ := (D.graph _ _ _).mp m
  obtain ⟨bx,fx⟩ := transfer D f sub kill ha hx ex
  obtain ⟨by',fy⟩ := transfer D f sub kill hb hy ey
  change x*y = z at p
  subst z
  exact ⟨(⟨x,bx⟩ : U) * ⟨y,by'⟩,hz,ez,by rw [map_mul,fx,fy]⟩

omit sub kill in
theorem inverse {q : Q} {m : M} (h : Represents D f q m) :
    Represents D f (D.quotient.inv q) m⁻¹ := by
  obtain ⟨x,hx,rfl,rfl⟩ := h
  exact ⟨x⁻¹,D.symW.2 _ hx,D.inverse _ hx,map_inv _ _⟩

variable {r : ℕ} {u : Fin r → Q} {g : Fin r → M}

def signed (g : Fin r → M) (l : Local.Letter r) : M :=
  if l.2 then g l.1 else (g l.1)⁻¹

def eval (g : Fin r → M) (w : Local.Word r) : M := (w.map (signed g)).prod

theorem word (lift : ∀ i, Represents D f (u i) (g i)) (w : Local.Word r) {q : Q}
    (prod : D.quotient.Product (w.map (D.quotient.readLetter u)) q) :
    Represents D f q (eval g w) := by
  induction w generalizing q with
  | nil =>
    rw [prod.nil _]
    exact ⟨1,D.symW.1,D.identity,map_one f⟩
  | cons a w ih =>
    obtain ⟨x,y,hx,hy,m⟩ := prod.cut _ [D.quotient.readLetter u a] (w.map _) rfl
    rw [hx.single _] at m
    have h : Represents D f (D.quotient.readLetter u a) (signed g a) := by
      unfold Local.readLetter signed
      split
      · exact lift _
      exact inverse D f (lift _)
    exact multiply D f sub kill h (ih hy) m

theorem same {q : Q} {x y : M} (hx : Represents D f q x) (hy : Represents D f q y) : x = y := by
  obtain ⟨z,hz,ez,rfl⟩ := hx
  obtain ⟨_,e⟩ := transfer D f sub kill hy hz ez
  exact e

end Window
end BGT.Global
end

-- EffectiveBGT/GlobalSeries
noncomputable section
namespace BGT.Global
open Classical Subgroup
variable {M G Q : Type} [Group M] [Group G] {r : ℕ}

theorem comm_mem {N : Subgroup M} [N.Normal] {x y : M} :
    x*y*x⁻¹*y⁻¹ ∈ N ↔ (QuotientGroup.mk' N) x * (QuotientGroup.mk' N) y =
      (QuotientGroup.mk' N) y * (QuotientGroup.mk' N) x := by
  rw [← QuotientGroup.eq_one_iff]
  change (QuotientGroup.mk' N) _ = 1 ↔ _
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]

theorem central_step {g : Fin r → M} (gen : Subgroup.closure (Set.range g) = ⊤)
    {x : M} {n : ℕ} (comm : ∀ i, x*g i*x⁻¹*(g i)⁻¹ ∈ Subgroup.upperCentralSeries M n) :
    x ∈ Subgroup.upperCentralSeries M (n+1) := by
  let f := QuotientGroup.mk' (Subgroup.upperCentralSeries M n)
  have h : Subgroup.closure (Set.range g) ≤ (centralizer {f x}).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact mem_centralizer_singleton_iff.mpr (comm_mem.mp (comm i)).symm
  rw [gen] at h
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  exact comm_mem.mpr (mem_centralizer_singleton_iff.mp (mem_comap.mp (h (mem_top y)))).symm

namespace Window
variable {D : (total G).QuotientData Q} {U : Subgroup G} {f : U →* M}
variable {g : Fin r → M} {u : Fin r → Q} {N : Fin r → ℝ} {C : ℝ}

theorem eval_mem (H : Subgroup M) (w : Local.Word r)
    (h : ∀ a ∈ w, g a.1 ∈ H) : eval g w ∈ H := by
  apply H.list_prod_mem
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  unfold signed
  split
  · exact h a ha
  exact H.inv_mem (h a ha)

theorem tail_comm (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (tri : D.quotient.Triangular u N C)
    (i j : Fin r) (lt : i < j) (H : Subgroup M) (tail : ∀ k, j < k → g k ∈ H) :
    g i * g j * (g i)⁻¹ * (g j)⁻¹ ∈ H := by
  obtain ⟨T,box,z,hz,p⟩ := tri i j lt false false
  obtain ⟨w,fit,b⟩ := (box.2 z).mp hz
  have eq := same D f sub kill (word D f sub kill lift _ p) (word D f sub kill lift w b)
  have h : eval g w ∈ H := by
    apply eval_mem
    intro a ha
    apply tail
    by_contra ng
    have d := fit a.1
    simp only [if_neg ng] at d
    have m : a ∈ w.filter (fun t => t.1 == a.1) := List.mem_filter.mpr ⟨ha,by simp⟩
    exact not_lt_of_ge d (Nat.cast_pos.mpr (List.length_pos_of_mem m))
  rw [← eq] at h
  simpa [eval,signed,Local.bracket,Local.reverseSigns,mul_assoc] using h

/-- Each final segment lies in the corresponding term of the upper central series. -/
theorem series (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (tri : D.quotient.Triangular u N C)
    (gen : Subgroup.closure (Set.range g) = ⊤) : Subgroup.upperCentralSeries M r = ⊤ := by
  have inc (n : ℕ) (i : Fin r) (le : r ≤ i.val+n) : g i ∈ Subgroup.upperCentralSeries M n := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      apply central_step gen
      intro j
      rcases lt_trichotomy i j with lt | eq | gt
      · exact tail_comm sub kill lift tri i j lt _ (fun k hk => ih k (by omega))
      · subst j; simp
      exact comm_mem.mpr (comm_mem.mp
        (tail_comm sub kill lift tri j i gt _ (fun k hk => ih k (by omega)))).symm
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact inc r i (by omega)

theorem quotient_generated {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P:Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (onto : Function.Surjective f) :
    Subgroup.closure (Set.range g) = ⊤ := by
  let H := Subgroup.closure (Set.range g)
  have all : U ≤ (H.comap f).map U.subtype := by
    apply le_trans eq.ge
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨wx,bx⟩ := (mem x).mp hx
    obtain ⟨w,_,prod⟩ := (box.2 _).mp bx
    obtain ⟨b,e⟩ := transfer D f sub kill (word D f sub kill lift w prod) wx rfl
    refine ⟨⟨x,b⟩,mem_comap.mpr ?_,rfl⟩
    rw [e]
    exact eval_mem H w (fun a _ => Subgroup.subset_closure ⟨a.1,rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := onto x
  obtain ⟨z,hz,ez⟩ := all y.property
  have e : z = y := Subtype.ext ez
  exact e ▸ mem_comap.mp hz

theorem generators {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P:Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (wide : ∀ i, 1 ≤ N i) (f : U →* M) :
    ∃ g : Fin r → M, ∀ i, Represents D f (u i) (g i) := by
  have rep (i : Fin r) : ∃ y : U, y.val ∈ D.W ∧ D.π y.val = u i := by
    have fit : Local.Fits N [(i,true)] := by
      intro k
      exact (Nat.cast_le.mpr (List.length_filter_le _ _)).trans (by simpa using wide k)
    obtain ⟨z,p⟩ := box.1 _ fit
    have bz := (box.2 z).mpr ⟨_,fit,p⟩
    have ez : z = u i := p.single _
    obtain ⟨x,hx,ex⟩ := D.onto z
    have h : x ∈ P := (mem x).mpr ⟨hx,ex.symm ▸ bz⟩
    exact ⟨⟨x,eq.le (Subgroup.subset_closure h)⟩,hx,ex.trans ez⟩
  choose v hv ev using rep
  exact ⟨fun i => f (v i),fun i => ⟨v i,hv i,ev i,rfl⟩⟩

theorem structure_of_box {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P:Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (wide : ∀ i, 1 ≤ N i) (tri : D.quotient.Triangular u N C) :
    ∃ (I : Subgroup U) (_ : I.Normal), Finite I ∧ (I.map U.subtype : Set G) ⊆ P ∧
      Subgroup.upperCentralSeries (U ⧸ I) r = ⊤ ∧
      ∃ g : Fin r → (U ⧸ I), Subgroup.closure (Set.range g) = ⊤ := by
  have fit : Local.Fits N [] := fun i => by simpa using zero_le_one.trans (wide i)
  obtain ⟨z,p⟩ := box.1 _ fit
  have unit : D.quotient.e ∈ B := (p.nil _) ▸ (box.2 z).mpr ⟨_,fit,p⟩
  have sub : (kernel D : Set G) ⊆ P := fun x hx =>
    (mem x).mpr ⟨D.inW hx,by rw [kernel_pi D hx]; exact unit⟩
  have le : kernel D ≤ U := fun _ hx => eq.le (Subgroup.subset_closure (sub hx))
  let I := (kernel D).subgroupOf U
  have norm : U ≤ Subgroup.normalizer (kernel D) := by
    apply le_trans eq.ge
    exact (Subgroup.closure_le _).mpr (fun x hx => normalizes D ((mem x).mp hx).1)
  have : I.Normal := normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' I
  have kill : (kernel D).subgroupOf U ≤ f.ker := (QuotientGroup.ker_mk' I).ge
  obtain ⟨g,lift⟩ := generators eq mem box wide f
  have gen := quotient_generated eq mem box le kill lift QuotientGroup.mk_surjective
  refine ⟨I,inferInstance,?_,?_,series le kill lift tri gen,g,gen⟩
  · exact Finite.of_injective (fun i : I => (⟨i.val.val,i.property⟩ : ↥D.H))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥D.H => z.val) h)))
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

end Window

end BGT.Global
end

-- EffectiveBGT/SubgroupGlobal
section

namespace BGT.Global
open scoped Pointwise
open Classical Local.Paths Local.Chart
variable {G : Type} [Group G] [DecidableEq G] {A X P : Finset G}

theorem growth_bound (cover : A^2 ⊆ X*A) (n : ℕ) :
    (A^(n+1)).card ≤ X.card^n * A.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have sub : A^(n+1+1) ⊆ X*A^(n+1) := by
      rw [show n+1+1 = 2+n by omega,pow_add,pow_succ' A n,← mul_assoc]
      exact Finset.mul_subset_mul cover (Finset.Subset.refl _)
    apply (Finset.card_le_card sub).trans
    apply Finset.card_mul_le.trans
    rw [pow_succ' X.card n,mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem cosets_times_progression (U : Subgroup G) (sub : P ⊆ A^4)
    (inside : (P:Set G) ⊆ U) :
    (A.image (QuotientGroup.mk (s := U))).card * P.card ≤ (A^5).card := by
  let T := A.image (QuotientGroup.mk (s := U))
  have reps (x : ↥T) : ∃ a ∈ A, (QuotientGroup.mk a : G ⧸ U) = x.val :=
    Finset.mem_image.mp x.property
  choose v hv eq using reps
  have into (x : ↥T × ↥P) : v x.1 * x.2.val ∈ A^5 := by
    rw [pow_succ' A 4]
    exact Finset.mem_mul.mpr ⟨_,hv _,_,sub x.2.property,rfl⟩
  let f : ↥T × ↥P → ↥(A^5) := fun x => ⟨_,into x⟩
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,w⟩ h
    have e : v x * u.val = v y * w.val := congrArg Subtype.val h
    have q : x = y := by
      apply Subtype.ext
      rw [← eq,← eq,← QuotientGroup.mk_mul_of_mem (v x) (inside u.property),e,
        QuotientGroup.mk_mul_of_mem _ (inside w.property)]
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

end BGT.Global
end

section
open Classical
open scoped Pointwise

namespace BGT.Global
open Local.Paths Local.Chart

/-- Use the density of a small chart ball directly. All the parameters are
chosen before the group, so there is no need for an explicit estimate on
the cost of the chart in terms of the covering number. -/
theorem bounded_structure (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℕ, 8 ≤ b ∧ ∀ (G : Type) [Group G] [DecidableEq G] (A X : Finset G),
      1 ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) → X ⊆ A^3 → X.card ≤ k → A^2 ⊆ X*A →
      ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal),
        (A.image (QuotientGroup.mk (s := U))).card ≤ b ∧
        U.subtype '' (I : Set U) ⊆ (↑(A^4) : Set G) ∧
        (∃ S : Set (U ⧸ I), S.ncard ≤ b ∧ Subgroup.closure S = ⊤) ∧
        (⊤ : Subgroup (U ⧸ I)).lowerCentralSeries b = ⊥ := by
  let K : Local.Budget := (k : ℝ)
  have hK : 1 ≤ K.base := by
    change (1:ℝ) ≤ (k:ℝ)
    exact_mod_cast hk
  let E := packingCount K
  let a := linearRadius (2*E) / growth (2*E)
  let b := 8 + 2*E + k^4 * densityCount K a
  have bound : 2*E ≤ b :=
    (Nat.le_add_left _ 8).trans (Nat.le_add_right _ _)
  refine ⟨b,(Nat.le_add_right 8 _).trans (Nat.le_add_right _ _),?_⟩
  intro G inst dec A X one inv cube card cover
  have h : (total G).Covered K A := by
    refine ⟨⟨one,inv⟩,fun w _ => ⟨_,product w⟩,
      .inl ⟨Local.branch_real (k:ℝ),X,?_,?_,?_⟩⟩
    · rw [power]
      exact cube
    · change (X.card:ℝ) ≤ (k:ℝ)
      exact_mod_cast card
    rw [sq] at cover
    intro x hx
    exact Finset.mem_mul.mp (cover (Finset.mem_mul.mpr hx))
  have pos : 0 < a := div_pos (linearRadius_pos _) (growth_pos _)
  have le : a ≤ 1 := (div_le_self (linearRadius_pos (2*E)).le (growth_one _)).trans
    ((linearRadius_small _).trans (by norm_num))
  obtain ⟨R⟩ := regular_exists hK h
  have hp : E ≤ 2^E := Nat.lt_two_pow_self.le
  obtain ⟨r,hr,u,m,S,T⟩ := Tower.construct_linear hp
    ((R.chart h).dyadic (R.packing h hK))
  have budget := radius_budget hr (linearRadius_pos _) le_rfl
  let D := R.quotientData h
  let B := (R.chart h).progression u (sides (linearRadius (2*E)) m)
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P,Finset.mem_filter,Set.Finite.mem_toFinset]
  have sub : R.inner (a/10) ⊆ P := by
    intro x hx
    have hx' : x ∈ R.inner 1 := R.mono (by linarith : a/10 ≤ 1) hx
    refine (mem x).mpr ⟨hx',T.contains_ball budget ?_⟩
    change R.size (R.pi h x) ≤ a
    rw [R.size_pi h hx']
    linarith only [hx.2]
  have ne : P.Nonempty := ⟨1,sub (R.unit h (by positivity))⟩
  have large := R.small_density h pos sub
  have inside : P ⊆ A^4 := by
    intro x hx
    have t := ((mem x).mp hx).1.1.1
    rwa [power] at t
  let U := Subgroup.closure (P:Set G)
  have dm (x : G) : x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ (B:Set R.Class) := mem x
  obtain ⟨I,hn,_,sm,series,g,gen⟩ := BGT.Global.Window.structure_of_box
    (show Subgroup.closure (P:Set G) = U from rfl) dm (T.main_box budget)
    T.side_one (T.triangular budget)
  have rb := hr.trans bound
  refine ⟨U,I,hn,?_,fun _ hx => inside (sm hx),⟨Set.range g,?_,gen⟩,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr ne)
    calc
      _ ≤ (A^5).card := cosets_times_progression U inside Subgroup.subset_closure
      _ ≤ X.card^4 * A.card := growth_bound cover 4
      _ ≤ k^4 * (densityCount K a * P.card) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left card 4) large
      _ = (k^4 * densityCount K a) * P.card := (mul_assoc _ _ _).symm
      _ ≤ b * P.card := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le (f := g) (Set.finite_univ : (Set.univ : Set (Fin r)).Finite)).trans ?_
    rw [Set.ncard_univ,Nat.card_fin]
    exact rb
  · apply Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr
    exact top_unique (series.ge.trans (Subgroup.upperCentralSeries_mono _ rb))

/-- Cover the cube by translates of the square, then apply the cover twice. -/
theorem cover_square {G : Type} [Group G] [DecidableEq G] {A : Finset G}
    {K : ℕ} (one : 1 ∈ A) (sym : A⁻¹ = A) (small : (A^4).card ≤ K * A.card) :
    ∃ X : Finset G, X ⊆ (A^2)^3 ∧ X.card ≤ K*K + 1 ∧ (A^2)^2 ⊆ X * A^2 := by
  have size : ((A^3 * A).card : ℝ) ≤ (K:ℝ) * A.card := by
    rw [← pow_succ]
    exact_mod_cast small
  obtain ⟨F,sub,cost,cov⟩ := Finset.ruzsa_covering_mul
    (show A.Nonempty from ⟨1,one⟩) size
  have hF : F.card ≤ K := by exact_mod_cast cost
  rw [div_eq_mul_inv,sym,← sq] at cov
  refine ⟨F*F,?_,?_,?_⟩
  · rw [← pow_mul,show 2*3 = 3+3 by decide,pow_add]
    exact Finset.mul_subset_mul sub sub
  · exact Finset.card_mul_le.trans ((Nat.mul_le_mul hF hF).trans (Nat.le_succ _))
  · calc
      (A^2)^2 = A^3 * A := by rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ]
      _ ⊆ (F * A^2) * A := Finset.mul_subset_mul cov (Finset.Subset.refl _)
      _ = F * A^3 := by rw [mul_assoc,← pow_succ]
      _ ⊆ F * (F * A^2) := Finset.mul_subset_mul (Finset.Subset.refl _) cov
      _ = (F * F) * A^2 := (mul_assoc _ _ _).symm

theorem fourth_power_structure :
    OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R1.H1 := by
  intro K
  obtain ⟨b,hb,structureB⟩ := bounded_structure (K*K + 1) (Nat.succ_pos _)
  refine ⟨b,?_⟩
  intro Q inst fin A one sym small
  lift A to Finset Q using Set.toFinite A
  change 1 ∈ A at one
  have hs : A⁻¹ = A := Finset.coe_injective (by rw [Finset.coe_inv,sym])
  rw [← Finset.coe_pow,Set.ncard_coe_finset,Set.ncard_coe_finset] at small
  obtain ⟨X,sub,cost,cov⟩ := cover_square one hs small
  have inv : ∀ x ∈ A^2, x⁻¹ ∈ A^2 := by
    intro x hx
    apply Finset.mem_inv'.mp
    rw [sq,mul_inv_rev,hs]
    rwa [sq] at hx
  obtain ⟨U,I,hn,cosets,ker,gen,nil⟩ :=
    structureB Q (A^2) X (Finset.one_mem_pow one) inv sub cost cov
  refine ⟨U,I,hn,?_,?_,gen,nil⟩
  · have incl : (A : Set Q) ⊆ (↑(A^2) : Set Q) :=
      Finset.coe_subset.mpr (Finset.subset_pow one (by decide))
    refine (Set.ncard_le_ncard (Set.image_mono incl)).trans ?_
    rw [← Finset.coe_image,Set.ncard_coe_finset]
    exact cosets
  · rw [← pow_mul,Finset.coe_pow] at ker
    exact ker.trans (Set.pow_subset_pow_right one hb)

end BGT.Global
end

theorem OMA.solution : OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R1.H1 := by
  exact BGT.Global.fourth_power_structure
