import OMAReductions.R_mo_292721_R1
import Mathlib

/-!
# Simultaneous derangements for Palcoux's maximal overgroups

Reduction mo-292721.R1.H2.R1 of step mo-292721.R1.H2
Credit: @Aranduil. Source: Sebastien Palcoux, https://mathoverflow.net/questions/292721.
Parent reduction by Michael Bisbjerg.

Let S be the maximal overgroups and A the nonnormal ones. Put M in F
if the kernel of the action on all coordinates in A except M acts
transitively on G/M. Call the members of A outside F linked.

* The average number of fixed points on a coset of a transitive subgroup
  is one. Two fixed points on one element therefore force a derangement.
* Compress a generator into the intersection J of F. The double-coset
  hypothesis allows replacing an element of J by one fixing J and gJ.
  This makes every coordinate in F independently correctable. If at most
  one linked coordinate remains, this solves the problem (one_link).
* The normal coordinates can also be handled independently when passing
  to the faithful image on the union of the nonnormal actions. We use
  cyclicity modulo the normal closure of H for this part (cut_normal).
* For just two nonnormal coordinates the remaining case has two faithful
  actions. A comparison of the stabilizers in any nontrivial normal
  subgroup gives a simultaneous derangement (two_comparable).
* For larger families with no kernel containment at a linked coordinate
  we construct two transitive normal subgroups commuting modulo its
  kernel. Their induced actions are regular (linked_pair).

For context on derangements on two orbits see Ellis and Harper,
arXiv:2408.16064, and Lee, Popiel and Verret, arXiv:2506.11396.
No classification theorem or computed list of groups is used.
-/

open OMA.S_mo_292721 Finset
open scoped Pointwise Classical

noncomputable section
namespace OMA.R_mo_292721_R1_H2_R1

lemma action_average {X A : Type} [Group A] [Finite A] [Finite X] [MulAction A X]
    (trans : ∀ u v : X, ∃ a : A, a • u = v) (F : X → X) {u v : X}
    (hne : u ≠ v) (hu : F u = u) (hv : F v = v) : ∃ a : A, ∀ z, a • F z ≠ z := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite X
  let c (a : A) (z : X) : ℕ := if a • F z = z then 1 else 0
  have total : ∑ a : A, ∑ z : X, c a z = Fintype.card A := by
    rw [sum_comm]
    have shift (z : X) : ∑ a : A, c a z = ∑ a : A, if a • u = z then 1 else (0 : ℕ) := by
      obtain ⟨b, hb⟩ := trans u (F z)
      simpa only [Equiv.coe_mulRight, mul_smul, hb, c] using
        Equiv.sum_comp (Equiv.mulRight b) (fun a : A => if a • u = z then 1 else (0 : ℕ))
    simp_rw [shift]
    rw [sum_comm]
    simp
  by_contra! h
  have all (a : A) : 1 ≤ ∑ z : X, c a z := by
    obtain ⟨z, hz⟩ := h a
    simpa [c, hz] using (single_le_sum (f := c a) (fun _ _ => Nat.zero_le _) (mem_univ z))
  have extra : 1 < ∑ z : X, c 1 z := by
    have le := sum_le_sum_of_subset_of_nonneg (f := c 1)
      (subset_univ ({u,v} : Finset X)) (fun _ _ _ => Nat.zero_le _)
    have left : ∑ z ∈ ({u,v} : Finset X), c 1 z = 2 := by
      rw [sum_pair hne]
      simp [c, hu, hv]
    rw [left] at le
    exact le
  have strict := sum_lt_sum (s := (univ : Finset A)) (fun a _ => all a) ⟨1, mem_univ _, extra⟩
  rw [total] at strict
  simp at strict

variable {G : Type} [Group G]

lemma derange [Finite G] {A M : Subgroup G} (trans : ∀ x : G, ∃ a : A, (a : G)⁻¹ * x ∈ M) {x g : G}
    (hx : x ∈ M) (hg : g ∉ M) (hxg : g⁻¹ * x * g ∈ M) : ∃ a : A, ∀ z : G, z⁻¹ * ((a : G) * x) * z ∉ M := by
  let f (z : G) : G ⧸ M := QuotientGroup.mk z
  have act (a z : G) : a • f z = f (a * z) := rfl
  have base (w : G ⧸ M) : ∃ a : A, a • f 1 = w := by
    refine QuotientGroup.induction_on w fun z => ?_
    obtain ⟨a, ha⟩ := trans z
    refine ⟨a, ?_⟩
    change (a : G) • f 1 = f z
    rw [act, mul_one]
    exact QuotientGroup.eq.mpr ha
  have tr (u v : G ⧸ M) : ∃ a : A, a • u = v := by
    obtain ⟨a,rfl⟩ := base u
    obtain ⟨b,rfl⟩ := base v
    exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  have ne : f 1 ≠ f g := fun e => hg (by simpa using QuotientGroup.eq.mp e)
  have f1 : x • f 1 = f 1 := by
    rw [act, mul_one]
    exact (QuotientGroup.eq.mpr (by simpa using hx : (1 : G)⁻¹ * x ∈ M)).symm
  have fg : x • f g = f g := by
    rw [act]
    exact (QuotientGroup.eq.mpr (by rwa [← mul_assoc] : g⁻¹ * (x * g) ∈ M)).symm
  obtain ⟨a, ha⟩ := action_average tr (x • ·) ne f1 fg
  refine ⟨a, fun z hz => ha (f z) ?_⟩
  change (a : G) • x • f z = f z
  rw [← mul_smul, act]
  exact (QuotientGroup.eq.mpr (by rwa [← mul_assoc] : z⁻¹ * ((a : G) * x * z) ∈ M)).symm

lemma exchange {H K : Subgroup G} (cond : DoubleCosetCond H) (hK : H ≤ K)
    {k : G} (hk : k ∈ K) (g : G) : ∃ h ∈ H, ∃ l ∈ K, k * g = h * g * l := by
  have hh : k * g ∈ (K : Set G) * {g} * (H : Set G) :=
    Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨k,hk,g,rfl,rfl⟩, 1, H.one_mem, mul_one _⟩
  rw [cond K hK g] at hh
  obtain ⟨w, hw, l, hl, rfl'⟩ := Set.mem_mul.mp hh
  obtain ⟨h,hh,y,hy,rfl⟩ := Set.mem_mul.mp hw
  change y = g at hy
  subst y
  exact ⟨h,hh,l,hl,rfl'.symm⟩

lemma covers_of_max {H J K : Subgroup G} (cond : DoubleCosetCond H)
    (hj : H ≤ J) (hk : H ≤ K) (mk : IsCoatom K) (hn : ¬ J ≤ K) : ∀ x : G, ∃ a : J, (a : G)⁻¹ * x ∈ K := by
  let P : Subgroup G := {
    carrier := {x | ∃ j ∈ J, ∃ k ∈ K, j * k = x}
    one_mem' := ⟨1, J.one_mem, 1, K.one_mem, one_mul 1⟩
    mul_mem' := by
      rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
      obtain ⟨u,hu,v,hv,e⟩ := exchange cond hk hb c
      refine ⟨a * (u * c), J.mul_mem ha (J.mul_mem (hj hu) hc), v*d, K.mul_mem hv hd, ?_⟩
      rw [mul_assoc a b, ← mul_assoc b, e]
      simp only [mul_assoc]
    inv_mem' := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨u,hu,v,hv,e⟩ := exchange cond hk (K.inv_mem hb) a⁻¹
      exact ⟨u * a⁻¹,J.mul_mem (hj hu) (J.inv_mem ha),v,hv, by rw [mul_inv_rev,e]⟩ }
  have le : K ≤ P := fun k h => ⟨1,J.one_mem,k,h,one_mul _⟩
  have lj : J ≤ P := fun j h => ⟨j,h,1,K.one_mem,mul_one _⟩
  have top := mk.2 P (lt_of_le_not_ge le fun he => hn (lj.trans he))
  intro x
  have mem : x ∈ P := by rw [top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := mem
  exact ⟨⟨a,ha⟩, by change a⁻¹ * (a * b) ∈ K; rwa [inv_mul_cancel_left]⟩

lemma mem_stab {J : Subgroup G} {g a : G} :
    a ∈ (J ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom) ↔ a ∈ J ∧ g⁻¹ * a * g ∈ J := by
  change a ∈ J ∧ g⁻¹ * a * (g⁻¹)⁻¹ ∈ J ↔ _
  rw [inv_inv]

lemma adjust {H J : Subgroup G} (cond : DoubleCosetCond H) (hj : H ≤ J)
    {m : G} (hm : m ∈ J) (g : G) : ∃ h ∈ H, m * h ∈ (J ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom) := by
  obtain ⟨h,hh,l,hl,e⟩ := exchange cond hj (J.inv_mem hm) g
  refine ⟨h, hh, mem_stab.mpr ⟨J.mul_mem hm (hj hh), ?_⟩⟩
  have eq : g⁻¹ * (m * h) * g = l⁻¹ := by
    calc
      _ = g⁻¹ * m * (h * g * l) * l⁻¹ := by group
      _ = _ := by rw [← e]; group
  rw [eq]
  exact J.inv_mem hl

lemma stab_covers {H J K : Subgroup G} (cond : DoubleCosetCond H)
    (hj : H ≤ J) (hk : H ≤ K) (mk : IsCoatom K) (hn : ¬ J ≤ K) (g : G) :
    ∀ x : G, ∃ a : (J ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom : Subgroup G), (a : G)⁻¹ * x ∈ K := by
  intro x
  obtain ⟨m, hm⟩ := covers_of_max cond hj hk mk hn x
  obtain ⟨h,hh,mem⟩ := adjust cond hj m.property g
  refine ⟨⟨_,mem⟩, ?_⟩
  change ((m : G) * h)⁻¹ * x ∈ K
  rw [mul_inv_rev, mul_assoc]
  exact K.mul_mem (K.inv_mem (hk hh)) hm

lemma normal_orbit {N M : Subgroup G} (mk : IsCoatom M)
    (nn : N.Normal) (out : ¬ N ≤ M) :
    ∀ x : G, ∃ a : N, (a : G)⁻¹ * x ∈ M := by
  have top : N ⊔ M = ⊤ := mk.2 _ (lt_of_le_not_ge le_sup_right fun he =>
    out (le_sup_left.trans he))
  intro x
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
    (show x ∈ N ⊔ M by rw [top]; trivial)
  exact ⟨⟨a,ha⟩,by change a⁻¹ * (a*b) ∈ M; rwa [inv_mul_cancel_left]⟩

lemma trans_free {S : Set (Subgroup G)} {M : Subgroup G}
    (hm : IsCoatom M) (fr : ¬ (sInf (S \ ({M} : Set (Subgroup G)))).normalCore ≤ M) :
    ∀ x : G, ∃ a : (sInf (S \ ({M} : Set (Subgroup G)))).normalCore, (a : G)⁻¹ * x ∈ M := by
  exact normal_orbit hm (Subgroup.normalCore_normal _) fr

lemma off {S : Set (Subgroup G)} {M K : Subgroup G} (hk : K ∈ S) (hne : K ≠ M) :
    (sInf (S \ ({M} : Set (Subgroup G)))).normalCore ≤ K.normalCore := by
  exact Subgroup.normal_le_normalCore.mpr
    ((Subgroup.normalCore_le _).trans (sInf_le (show K ∈ S \ {M} from ⟨hk,hne⟩)))

/-- Independent coordinate corrections may be applied in any order. -/
lemma patch [Finite G] {S : Set (Subgroup G)} (x : G) (P : Subgroup G → G → Prop)
    (inv : ∀ M ∈ S, ∀ a b, a * b⁻¹ ∈ M.normalCore → P M b → P M a)
    (localSol : ∀ M ∈ S, ∃ n ∈ (sInf (S \ ({M} : Set (Subgroup G)))).normalCore, P M (n * x)) :
    ∃ z, ∀ M ∈ S, P M z := by
  suffices aux : ∀ T : Set (Subgroup G), T ⊆ S → ∃ z : G,
      (∀ K ∈ T, P K z) ∧ ∀ K ∈ S, K ∉ T → z * x⁻¹ ∈ K.normalCore by
    obtain ⟨z,hz,_⟩ := aux S Set.Subset.rfl
    exact ⟨z,hz⟩
  intro T
  induction T, T.toFinite using Set.Finite.induction_on with
  | empty =>
    exact fun _ => ⟨x, by simp, fun K _ _ => by rw [mul_inv_cancel]; exact K.normalCore.one_mem⟩
  | @insert M T notin _ ih =>
    intro sub
    have hm : M ∈ S := sub (Set.mem_insert _ _)
    have st : T ⊆ S := Set.Subset.trans (Set.subset_insert _ _) sub
    obtain ⟨z,good,fixed⟩ := ih st
    obtain ⟨n,hn,sol⟩ := localSol M hm
    refine ⟨n*z, ?_, ?_⟩
    · intro K hk
      rcases Set.mem_insert_iff.mp hk with rfl | kt
      · refine inv K hm _ _ ?_ sol
        rw [mul_inv_rev, mul_assoc n z, ← mul_assoc z, ← mul_assoc n]
        exact (Subgroup.normalCore_normal K).conj_mem _ (fixed K hm notin) n
      · refine inv K (st kt) _ _ ?_ (good K kt)
        rw [mul_inv_cancel_right]
        exact off (st kt) (by rintro rfl; exact notin kt) hn
    · intro K hk kt
      rw [mul_assoc]
      exact K.normalCore.mul_mem (off hk (fun e => kt (Or.inl e)) hn)
        (fixed K hk (fun e => kt (Or.inr e)))

lemma avoids_congr {M : Subgroup G} {a b : G}
    (hab : a * b⁻¹ ∈ M.normalCore) (hb : ∀ z : G, z⁻¹ * b * z ∉ M) : ∀ z : G, z⁻¹ * a * z ∉ M := by
  intro z hz
  have ht := (Subgroup.normalCore_normal M).conj_mem _ hab z⁻¹
  apply hb z
  have h := M.mul_mem (M.inv_mem (M.normalCore_le ht)) hz
  convert h using 1
  group

lemma inside_congr {M : Subgroup G} {a b : G}
    (hab : a * b⁻¹ ∈ M.normalCore) : a ∈ M ↔ b ∈ M := by
  simpa only [inv_mul_cancel_right] using (M.mul_mem_cancel_left (M.normalCore_le hab) (y := b))

lemma normal_if_fixes {H K A : Subgroup G} (cond : DoubleCosetCond H) (hk : H ≤ K)
    (tr : ∀ x : G, ∃ a : A, (a : G)⁻¹ * x ∈ K) (fix : ∀ a : A, ∀ h ∈ H, (a : G)⁻¹ * h * a ∈ K) : K.Normal := by
  have move (g : G) {h : G} (hh : h ∈ H) : g⁻¹ * h * g ∈ K := by
    obtain ⟨j,hj'⟩ := tr g
    convert K.mul_mem (K.mul_mem (K.inv_mem hj') (fix j h hh)) hj' using 1
    group
  constructor
  intro k hk' g
  obtain ⟨h,hh,l,hl,e⟩ := exchange cond hk hk' g⁻¹
  have hm := K.mul_mem (move g⁻¹ hh) hl
  rw [inv_inv, mul_assoc (g * h), mul_assoc, ← mul_assoc h, ← e, ← mul_assoc] at hm
  exact hm

lemma not_normal {H K J T : Subgroup G}
    (cond : DoubleCosetCond H) (hj : H ≤ J) (hk : H ≤ K) (mk : IsCoatom K)
    (nk : ¬ K.Normal) (ht : H ≤ T) (nt : T.Normal) (hn : ¬ J ≤ K) : ¬ J ⊓ T ≤ K := by
  intro le
  apply nk
  apply normal_if_fixes cond hk (covers_of_max cond hj hk mk hn)
  intro j h hh
  exact le ⟨J.mul_mem (J.mul_mem (J.inv_mem j.property) (hj hh)) j.property,
    by simpa using nt.conj_mem h (ht hh) (j : G)⁻¹⟩

lemma avoids_normal {M : Subgroup G} (nm : M.Normal) {x : G} (hx : x ∉ M) :
    ∀ z : G, z⁻¹ * x * z ∉ M := by
  intro z hz
  apply hx
  convert nm.conj_mem _ hz z using 1
  group

lemma gen_out {H : Subgroup G} {g : G} (gen : H ⊔ Subgroup.zpowers g = ⊤)
    (M : Subgroup G) (hm : M ∈ {D : Subgroup G | H ≤ D ∧ IsCoatom D}) : g ∉ M := by
  intro mem
  exact hm.2.1 (top_unique (gen ▸ sup_le hm.1 (Subgroup.zpowers_le.mpr mem) :
    (⊤ : Subgroup G) ≤ M))

lemma gen_all [Finite G] {H : Subgroup G} {g : G}
    (h : ∀ M ∈ {D : Subgroup G | H ≤ D ∧ IsCoatom D}, ∀ z : G, z⁻¹ * g * z ∉ M) :
    ∀ x : G, H ⊔ Subgroup.zpowers (x * g * x⁻¹) = ⊤ := by
  intro x
  rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers (x * g * x⁻¹)) with r | ⟨M,hm,l⟩
  · exact r
  · exact (h M ⟨le_sup_left.trans l,hm⟩ x⁻¹
      (by rw [inv_inv]; exact Subgroup.zpowers_le.mp (le_sup_right.trans l))).elim

lemma restrict_trans {H M N T : Subgroup G} (cond : DoubleCosetCond H)
    (hm : H ≤ M) (mk : IsCoatom M) (nm : ¬ M.Normal)
    (nn : N.Normal) (out : ¬ N ≤ M) (nt : T.Normal) (ht : H ≤ T) :
    ¬ N ⊓ T ≤ M := by
  intro le
  apply nm
  apply normal_if_fixes cond hm (normal_orbit mk nn out)
  intro a b hb
  have c : (a : G)⁻¹ * b * a * b⁻¹ ∈ N ⊓ T :=
    ⟨by rw [mul_assoc, mul_assoc, ← mul_assoc b]
        exact N.mul_mem (N.inv_mem a.property) (nn.conj_mem _ a.property b),
      T.mul_mem (by simpa using nt.conj_mem b (ht hb) (a : G)⁻¹) (T.inv_mem (ht hb))⟩
  exact (M.mul_mem_cancel_right (M.inv_mem (hm hb))).mp (le c)

lemma free_all {H M : Subgroup G} (cond : DoubleCosetCond H) :
    let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
    let A := {M ∈ S | ¬ M.Normal}
    let F := {M ∈ A | ¬ (sInf (A \ {M})).normalCore ≤ M}
    M ∈ F → ¬ (sInf (S \ ({M} : Set (Subgroup G)))).normalCore ≤ M := by
  intro S A F hm
  let N := (sInf (A \ ({M} : Set (Subgroup G)))).normalCore
  let T := Subgroup.normalClosure (H : Set G)
  have nn : N.Normal := Subgroup.normalCore_normal _
  have nt : T.Normal := Subgroup.normalClosure_normal
  have ht : H ≤ T := Subgroup.le_normalClosure
  have cut : N ⊓ T ≤ (sInf (S \ ({M} : Set (Subgroup G)))).normalCore := by
    refine Subgroup.normal_le_normalCore.mpr (le_sInf ?_)
    rintro K ⟨hk, hne⟩
    by_cases nk : K.Normal
    · exact inf_le_right.trans (Subgroup.normalClosure_le_normal hk.1)
    · exact inf_le_left.trans ((off (S := A) (M := M)
        ⟨hk,nk⟩ hne).trans K.normalCore_le)
  intro h
  exact restrict_trans cond hm.1.1.1 hm.1.1.2 hm.1.2 nn hm.2 nt ht (fun _ x => h (cut x))

lemma compress [Finite G] {H : Subgroup G} (cond : DoubleCosetCond H) {g : G}
    (gen : H ⊔ Subgroup.zpowers g = ⊤) :
    let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
    let A := {M ∈ S | ¬ M.Normal}
    let F := {M ∈ A | ¬ (sInf (A \ {M})).normalCore ≤ M}
    ∃ z ∈ sInf F, ∀ M ∈ S, M ∉ F → z ∉ M := by
  intro S A F
  let P (M : Subgroup G) (z : G) := (z ∈ M ↔ M ∈ F)
  have inv : ∀ M ∈ S, ∀ a b, a * b⁻¹ ∈ M.normalCore → P M b → P M a :=
    fun _ _ _ _ h h' => (inside_congr h).trans h'
  have localSol : ∀ M ∈ S, ∃ n ∈ (sInf (S \ ({M} : Set (Subgroup G)))).normalCore, P M (n * g) := by
    intro M hm
    by_cases e : M ∈ F
    · obtain ⟨a, ha⟩ := trans_free hm.2 (free_all cond e) g
      exact ⟨(a : G)⁻¹, ((sInf (S \ ({M} : Set (Subgroup G)))).normalCore).inv_mem a.property, iff_of_true ha e⟩
    · exact ⟨1, ((sInf (S \ ({M} : Set (Subgroup G)))).normalCore).one_mem,
        iff_of_false (by rw [one_mul]; exact gen_out gen M hm) e⟩
  obtain ⟨z,hz⟩ := patch g P inv localSol
  exact ⟨z, Subgroup.mem_sInf.mpr fun M hm => (hz M hm.1.1).mpr hm,
    fun M h h' mem => h' ((hz M h).mp mem)⟩

lemma lift [Finite G] {H : Subgroup G} (cond : DoubleCosetCond H) {g : G}
    (gen : H ⊔ Subgroup.zpowers g = ⊤) {y : G} :
    let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
    let A := {M ∈ S | ¬ M.Normal}
    let F := {M ∈ A | ¬ (sInf (A \ {M})).normalCore ≤ M}
    y ∈ (sInf F ⊓ (sInf F).comap (MulAut.conj g⁻¹).toMonoidHom) →
    (∀ M ∈ S, M.Normal → y ∉ M) →
    (∀ M ∈ (A \ F), ∀ z : G, z⁻¹ * y * z ∉ M) →
    ∃ z : G, ∀ x : G, H ⊔ Subgroup.zpowers (x * z * x⁻¹) = ⊤ := by
  intro S A F hy normal linked
  have sol : ∀ M ∈ S, ∃ n ∈ (sInf (S \ ({M} : Set (Subgroup G)))).normalCore, ∀ z : G, z⁻¹ * (n * y) * z ∉ M := by
    intro M hm
    by_cases sep : M ∈ F
    · obtain ⟨h,h'⟩ := mem_stab.mp hy
      obtain ⟨a,ha⟩ := derange (trans_free hm.2 (free_all cond sep))
        (Subgroup.mem_sInf.mp h M sep) (gen_out gen M hm) (Subgroup.mem_sInf.mp h' M sep)
      exact ⟨a,a.property,ha⟩
    · refine ⟨1,((sInf (S \ ({M} : Set (Subgroup G)))).normalCore).one_mem, ?_⟩
      rw [one_mul]
      by_cases norm : M.Normal
      · exact avoids_normal norm (normal M hm norm)
      · exact linked M ⟨⟨hm,norm⟩,sep⟩
  obtain ⟨z,hz⟩ := patch y (fun M w => ∀ z : G, z⁻¹ * w * z ∉ M)
    (fun _ _ _ _ h => avoids_congr h) sol
  exact ⟨z,gen_all hz⟩

/-- Only coordinates whose kernels are constrained by all the other
nonnormal coordinates can obstruct simultaneous derangements. -/
theorem one_link [Finite G] {H : Subgroup G} (cond : DoubleCosetCond H) {g : G}
    (gen : H ⊔ Subgroup.zpowers g = ⊤) :
    let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
    let A := {M ∈ S | ¬ M.Normal}
    let F := {M ∈ A | ¬ (sInf (A \ {M})).normalCore ≤ M}
    (A \ F).Subsingleton →
    ∃ z : G, ∀ x : G, H ⊔ Subgroup.zpowers (x * z * x⁻¹) = ⊤ := by
  intro S A F small
  let J := sInf F
  let T := Subgroup.normalClosure (H : Set G)
  have hj : H ≤ J := le_sInf fun _ hm => hm.1.1.1
  have ht : H ≤ T := Subgroup.le_normalClosure
  have nt : T.Normal := Subgroup.normalClosure_normal
  obtain ⟨z,hz,hout⟩ := compress cond gen
  have safe (M : Subgroup G) (hm : M ∈ S) (nm : M.Normal) :
      z ∉ M ∧ T ≤ M :=
    ⟨hout M hm (fun h => h.1.2 nm), Subgroup.normalClosure_le_normal hm.1⟩
  by_cases ne : (A \ F).Nonempty
  · obtain ⟨K,hk⟩ := ne
    obtain ⟨⟨hK,mK⟩,nK⟩ := hk.1
    have out : ¬ J ≤ K := fun e => hout K hk.1.1 hk.2 (e hz)
    have hjt : H ≤ J ⊓ T := le_inf hj ht
    have n : ¬ J ⊓ T ≤ K := not_normal cond hj hK mK nK ht nt out
    obtain ⟨a, ha⟩ := covers_of_max cond hjt hK mK n z
    have za : (a : G)⁻¹ * z ∈ J ⊓ K := ⟨J.mul_mem (J.inv_mem a.property.1) hz, ha⟩
    obtain ⟨h,hh,mem⟩ := adjust cond (le_inf hj hK) za g
    obtain ⟨h1,h2⟩ := mem_stab.mp mem
    obtain ⟨b,hb⟩ := derange (stab_covers cond hjt hK mK n g)
      h1.2 (gen_out gen K hk.1.1) h2.2
    have bs := mem_stab.mp b.property
    have bl : (b : G) ∈ (J ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom) := mem_stab.mpr ⟨bs.1.1, bs.2.1⟩
    have yl : (a : G)⁻¹ * z * h ∈ (J ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom) := mem_stab.mpr ⟨h1.1, h2.1⟩
    apply lift cond gen (((J ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom)).mul_mem bl yl)
    · intro M hm nm
      obtain ⟨e,tm⟩ := safe M hm nm
      rw [M.mul_mem_cancel_left (tm bs.1.2), M.mul_mem_cancel_right (hm.1 hh),
        M.mul_mem_cancel_left (M.inv_mem (tm a.property.2))]
      exact e
    · intro M hm
      rw [small hm hk]
      exact hb
  · obtain ⟨h,hh,mem⟩ := adjust cond hj hz g
    apply lift cond gen mem
    · intro M hm nm
      rw [M.mul_mem_cancel_right (hm.1 hh)]
      exact (safe M hm nm).1
    · exact fun M hm => (ne ⟨M,hm⟩).elim

lemma cond_build {H : Subgroup G} (step : ∀ K : Subgroup G, H ≤ K → ∀ g k : G,
    k ∈ K → ∃ h ∈ H, ∃ l ∈ K, k * g = h * g * l) : DoubleCosetCond H := by
  intro K hk g
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,b,hb,rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨k, h, z, hz, rfl⟩ := Set.mem_mul.mp hy
    change z = g at hz
    subst z
    obtain ⟨a,ha,l,hl,e⟩ := step K hk g k h
    exact Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨a,ha,g,rfl,rfl⟩,l*b,K.mul_mem hl (hk hb),
      by rw [e,mul_assoc (a * g)]⟩
  · intro x hx
    obtain ⟨y,hy,k,h,rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨b,hb,z,hz,rfl⟩ := Set.mem_mul.mp hy
    change z = g at hz
    subst z
    obtain ⟨a,ha,l,hl,e⟩ := step K hk g⁻¹ k⁻¹ (K.inv_mem h)
    refine Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨b*l⁻¹,K.mul_mem (hk hb) (K.inv_mem hl),g,rfl,rfl⟩,
      a⁻¹,H.inv_mem ha,?_⟩
    have eq := congrArg Inv.inv e
    simp only [mul_inv_rev, inv_inv] at eq
    rw [mul_assoc b g,eq]
    group

lemma cond_up {H J : Subgroup G} (cond : DoubleCosetCond H) (le : H ≤ J) :
    DoubleCosetCond J := by
  apply cond_build
  intro K hk g k h
  obtain ⟨a,ha,l,hl,e⟩ := exchange cond (le.trans hk) h g
  exact ⟨a,le ha,l,hl,e⟩

lemma cond_down {B : Type} [Group B] {H : Subgroup G} (cond : DoubleCosetCond H)
    (f : G →* B) (hf : Function.Surjective f) : DoubleCosetCond (H.map f) := by
  apply cond_build
  intro K hk g k h
  obtain ⟨x,rfl⟩ := hf g
  obtain ⟨y,rfl⟩ := hf k
  obtain ⟨a,ha,l,hl,e⟩ := exchange cond (Subgroup.map_le_iff_le_comap.mp hk)
    (show y ∈ K.comap f from h) x
  exact ⟨f a,Subgroup.mem_map.mpr ⟨a,ha,rfl⟩,f l,hl,by simpa only [map_mul] using congrArg f e⟩

/-- Multiplication by a normal subgroup can repair one missing normal
coordinate, even if arbitrary other normal coordinates have to be fixed.
This uses cyclicity modulo the normal closure of H. -/
lemma cut_normal {H K C D : Subgroup G} {g : G}
    (gen : H ⊔ Subgroup.zpowers g = ⊤)
    (hk : K ∈ {M : Subgroup G | H ≤ M ∧ IsCoatom M}) (nk : K.Normal)
    (nc : C.Normal) (oc : ¬ C ≤ K)
    (hd : H ≤ D) (nd : D.Normal) (od : ¬ D ≤ K) :
    ¬ C ⊓ D ≤ K := by
  let T := Subgroup.normalClosure (H : Set G)
  have nt : T.Normal := Subgroup.normalClosure_normal
  have ht : H ≤ T := Subgroup.le_normalClosure
  have tk : T ≤ K := Subgroup.normalClosure_le_normal hk.1
  have td : T ≤ D := Subgroup.normalClosure_le_normal hd
  have all : T ⊔ Subgroup.zpowers g = ⊤ := top_unique
    (gen ▸ sup_le_sup_right ht (Subgroup.zpowers g))
  have top : C ⊔ K = ⊤ := hk.2.2 _ (lt_of_le_not_ge le_sup_right fun he =>
    oc (le_sup_left.trans he))
  obtain ⟨c,hc,k,hk',e⟩ := Subgroup.mem_sup_of_normal_left.mp
    (show g ∈ C ⊔ K by rw [top]; trivial)
  obtain ⟨d,hd',dk⟩ := Set.not_subset.mp (show ¬ (D : Set G) ⊆ K from od)
  obtain ⟨u,hu,w,hw,e'⟩ := Subgroup.mem_sup_of_normal_left.mp
    (show d ∈ T ⊔ Subgroup.zpowers g by rw [all]; trivial)
  obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have ad : g^a ∈ D := (D.mul_mem_cancel_left (td hu)).mp (e'.symm ▸ hd')
  have ak : g^a ∉ K := fun h => dk (e' ▸ K.mul_mem (tk hu) h)
  obtain ⟨v,hv,w,hw,ec⟩ := Subgroup.mem_sup_of_normal_left.mp
    (show c ∈ T ⊔ Subgroup.zpowers g by rw [all]; trivial)
  obtain ⟨b,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have ca : c^a ∈ D := by
    let f := QuotientGroup.mk' D
    have ker : f.ker = D := QuotientGroup.ker_mk' _
    have fd : f v = 1 := show v ∈ f.ker from ker.symm ▸ td hv
    have fa : f (g^a) = 1 := show g^a ∈ f.ker from ker.symm ▸ ad
    rw [← ker]
    change f (c^a) = 1
    rw [← ec,map_zpow,map_mul,fd,one_mul,map_zpow,← zpow_mul,mul_comm,
      zpow_mul,← map_zpow,fa,one_zpow]
  intro le
  apply ak
  have ck : c^a ∈ K := le ⟨C.zpow_mem hc a,ca⟩
  let f := QuotientGroup.mk' K
  have ker : f.ker = K := QuotientGroup.ker_mk' _
  have fk : f k = 1 := show k ∈ f.ker from ker.symm ▸ hk'
  rw [← ker]
  change f (g^a) = 1
  rw [← e,map_zpow,map_mul,fk,mul_one,← map_zpow]
  exact show c^a ∈ f.ker from ker.symm ▸ ck

lemma normals_free [Finite G] {H M C : Subgroup G} {g : G}
    (gen : H ⊔ Subgroup.zpowers g = ⊤)
    (hm : M ∈ {M : Subgroup G | H ≤ M ∧ IsCoatom M}) (nm : M.Normal)
    (nc : C.Normal) (oc : ¬ C ≤ M)
    (control : ∀ K : Subgroup G, H ≤ K → IsCoatom K → ¬ K.Normal → C ≤ K) :
    ¬ (sInf ({K : Subgroup G | H ≤ K ∧ IsCoatom K} \ {M})).normalCore ≤ M := by
  let S := {K : Subgroup G | H ≤ K ∧ IsCoatom K}
  let R := {D ∈ S | D.Normal ∧ D ≠ M}
  have good : ∀ U : Set (Subgroup G), U ⊆ R → ¬ C ⊓ sInf U ≤ M := by
    intro U
    induction U, U.toFinite using Set.Finite.induction_on with
    | empty => intro _; simpa using oc
    | @insert D U ne _ ih =>
      intro sub
      have hd := sub (Set.mem_insert _ _)
      have nd := hd.2.1
      have od : ¬ D ≤ M := fun l =>
        hm.2.1 (hd.1.2.2 _ (lt_of_le_of_ne l hd.2.2))
      have nu : (sInf U).Normal := by
        constructor
        intro a ha x
        exact Subgroup.mem_sInf.mpr fun K h => (sub (Or.inr h)).2.1.conj_mem _
          (Subgroup.mem_sInf.mp ha K h) x
      rw [sInf_insert,inf_comm D, ← inf_assoc]
      exact cut_normal gen hm nm (by infer_instance) (ih (fun _ h => sub (Or.inr h)))
        hd.1.1 nd od
  have nr : (sInf R).Normal := by
    constructor
    intro a ha x
    exact Subgroup.mem_sInf.mpr fun K h => h.2.1.conj_mem _ (Subgroup.mem_sInf.mp ha K h) x
  intro le
  apply good R Set.Subset.rfl
  refine le_trans (Subgroup.normal_le_normalCore.mpr (le_sInf ?_)) le
  rintro K ⟨hk,ne⟩
  by_cases nk : K.Normal
  · exact inf_le_right.trans (sInf_le (show K ∈ R from ⟨hk,nk,ne⟩))
  · exact inf_le_left.trans (control K hk.1 hk.2 nk)
lemma map_max {B : Type} [Group B] {f : G →* B} (hf : Function.Surjective f)
    {M : Subgroup G} (hm : IsCoatom M) (hker : f.ker ≤ M) :
    IsCoatom (M.map f) := by
  have eq := Subgroup.comap_map_eq_self hker
  constructor
  · intro h
    rw [h, Subgroup.comap_top] at eq
    exact hm.1 eq.symm
  · intro L hl
    have le := Subgroup.map_le_iff_le_comap.mp hl.le
    have lt : M < L.comap f := lt_of_le_not_ge le (by
      intro r
      apply hl.not_ge
      exact (Subgroup.comap_le_comap_of_surjective hf).mp (eq.symm ▸ r :
        L.comap f ≤ (M.map f).comap f))
    apply Subgroup.comap_injective hf
    rw [Subgroup.comap_top]
    exact hm.2 _ lt

lemma reduce_faithful [Finite G] {H : Subgroup G} (cond : DoubleCosetCond H) {g : G}
    (gen : H ⊔ Subgroup.zpowers g = ⊤)
    (weak : (sInf {M : Subgroup G | (H ≤ M ∧ IsCoatom M) ∧ ¬ M.Normal}).normalCore ≤ H)
    (solve : ∀ (B : Type) [Group B] [Finite B] (L : Subgroup B),
      (sInf {M : Subgroup B | (L ≤ M ∧ IsCoatom M) ∧ ¬ M.Normal}).normalCore = ⊥ →
      L = sInf {M : Subgroup B | L ≤ M ∧ IsCoatom M} →
      DoubleCosetCond L → ∀ u : B, L ⊔ Subgroup.zpowers u = ⊤ →
      ∃ z : B, ∀ b : B, L ⊔ Subgroup.zpowers (b * z * b⁻¹) = ⊤) :
    ∃ z : G, ∀ x : G, H ⊔ Subgroup.zpowers (x * z * x⁻¹) = ⊤ := by
  let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
  let J := sInf S
  let f := QuotientGroup.mk' J.normalCore
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have ker : f.ker = J.normalCore := QuotientGroup.ker_mk' _
  have hj : H ≤ J := le_sInf fun _ hm => hm.1
  have hjf : f.ker ≤ J := ker.symm ▸ J.normalCore_le
  have back : (J.map f).comap f = J := Subgroup.comap_map_eq_self hjf
  let E := {M : Subgroup (G ⧸ J.normalCore) | (J.map f ≤ M ∧ IsCoatom M) ∧ ¬ M.Normal}
  have faith : (sInf E).normalCore = ⊥ := by
    apply Subgroup.comap_injective hf
    change (sInf E).normalCore.comap f = f.ker
    refine le_antisymm ?_ (fun a h => ?_)
    · rw [ker]
      apply Subgroup.normal_le_normalCore.mpr
      refine le_trans (Subgroup.normal_le_normalCore.mpr (le_sInf ?_)) (weak.trans hj)
      rintro M ⟨hm,nm⟩
      have jm : J ≤ M := sInf_le (show M ∈ S from hm)
      have mx := map_max hf hm.2 (hjf.trans jm)
      have cm := Subgroup.comap_map_eq_self (hjf.trans jm)
      have h : M.map f ∈ E := by
        refine ⟨⟨Subgroup.map_mono jm,mx⟩,fun e => nm ?_⟩
        exact cm ▸ e.comap f
      exact (Subgroup.comap_mono ((sInf E).normalCore_le.trans (sInf_le h))).trans cm.le
    · rw [Subgroup.mem_comap, show f a = 1 from h]
      exact Subgroup.one_mem _
  have meet : J.map f = sInf {M | J.map f ≤ M ∧ IsCoatom M} := by
    apply le_antisymm (le_sInf fun _ hm => hm.1)
    apply (Subgroup.comap_le_comap_of_surjective hf).mp
    rw [back]
    refine le_sInf ?_
    intro M hm
    have jm : J ≤ M := sInf_le hm
    have mx := map_max hf hm.2 (hjf.trans jm)
    have h : M.map f ∈ {D | J.map f ≤ D ∧ IsCoatom D} :=
      ⟨Subgroup.map_mono jm, mx⟩
    exact (Subgroup.comap_mono (sInf_le h)).trans
      (Subgroup.comap_map_eq_self (hjf.trans jm)).le
  have full : J ⊔ Subgroup.zpowers g = ⊤ := top_unique
    (gen ▸ sup_le_sup_right hj (Subgroup.zpowers g))
  have top := congrArg (Subgroup.map f) full
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_top_of_surjective f hf] at top
  obtain ⟨z,hz⟩ := solve _ (J.map f) faith meet (cond_down (cond_up cond hj) f hf) (f g) top
  obtain ⟨a,rfl⟩ := hf z
  refine ⟨a,gen_all ?_⟩
  intro M hm b mem
  have jm : J ≤ M := sInf_le hm
  have mx := map_max hf hm.2 (hjf.trans jm)
  have gen' := hz (f (b⁻¹))
  have mem' : f (b⁻¹) * f a * (f (b⁻¹))⁻¹ ∈ M.map f := by
    rw [← map_inv, inv_inv, ← map_mul, ← map_mul]
    exact Subgroup.mem_map.mpr ⟨_,mem,rfl⟩
  exact mx.1 (top_unique (gen' ▸ sup_le (Subgroup.map_mono jm) (Subgroup.zpowers_le.mpr mem')))

/-- Kill the common kernel of the nonnormal actions. Normal coordinates
lost in this process have independent corrections by cyclicity. -/
lemma reduce_active [Finite G] {H : Subgroup G} (cond : DoubleCosetCond H) {g : G}
    (gen : H ⊔ Subgroup.zpowers g = ⊤)
    (solve : ∀ (B : Type) [Group B] [Finite B] (L : Subgroup B),
      (sInf {M : Subgroup B | (L ≤ M ∧ IsCoatom M) ∧ ¬ M.Normal}).normalCore = ⊥ →
      L = sInf {M : Subgroup B | L ≤ M ∧ IsCoatom M} →
      DoubleCosetCond L → ∀ u : B, L ⊔ Subgroup.zpowers u = ⊤ →
      ∃ z : B, ∀ b : B, L ⊔ Subgroup.zpowers (b * z * b⁻¹) = ⊤) :
    ∃ z : G, ∀ x : G, H ⊔ Subgroup.zpowers (x * z * x⁻¹) = ⊤ := by
  let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
  let A := {M ∈ S | ¬ M.Normal}
  let C := (sInf A).normalCore
  let J := H ⊔ C
  have nc : C.Normal := Subgroup.normalCore_normal _
  have ctrl : ∀ K : Subgroup G, H ≤ K → IsCoatom K → ¬ K.Normal → C ≤ K :=
    fun K h m n => (sInf A).normalCore_le.trans (sInf_le (show K ∈ A from ⟨⟨h,m⟩,n⟩))
  have hj : H ≤ J := le_sup_left
  have full : J ⊔ Subgroup.zpowers g = ⊤ := top_unique
    (gen ▸ sup_le_sup_right hj (Subgroup.zpowers g))
  have weak : (sInf {M : Subgroup G | (J ≤ M ∧ IsCoatom M) ∧ ¬ M.Normal}).normalCore ≤ J := by
    refine le_trans ?_ (show C ≤ J from le_sup_right)
    apply Subgroup.normal_le_normalCore.mpr
    refine le_trans (Subgroup.normalCore_le _) (le_sInf ?_)
    rintro K ⟨⟨h,m⟩,n⟩
    exact sInf_le (show K ∈ {M : Subgroup G | (J ≤ M ∧ IsCoatom M) ∧ ¬ M.Normal}
      from ⟨⟨sup_le h (ctrl K h m n),m⟩,n⟩)
  obtain ⟨y,hy⟩ := reduce_faithful (cond_up cond hj) full weak solve
  let P (M : Subgroup G) (a : G) := ∀ b : G, b⁻¹ * a * b ∉ M
  have sol : ∀ M ∈ S, ∃ n ∈ (sInf (S \ {M})).normalCore, P M (n * y) := by
    intro M hm
    by_cases cm : C ≤ M
    · refine ⟨1,Subgroup.one_mem _,?_⟩
      rw [one_mul]
      intro b hb
      exact gen_out (hy b⁻¹) M ⟨sup_le hm.1 cm,hm.2⟩ (by rwa [inv_inv])
    · have nm : M.Normal := Classical.byContradiction fun e => cm (ctrl M hm.1 hm.2 e)
      by_cases inside : y ∈ M
      · obtain ⟨n,hn,out⟩ := Set.not_subset.mp (normals_free gen hm nm nc cm ctrl)
        exact ⟨n,hn,avoids_normal nm (by rwa [M.mul_mem_cancel_right inside])⟩
      · exact ⟨1,Subgroup.one_mem _,by rw [one_mul]; exact avoids_normal nm inside⟩
  obtain ⟨a,ha⟩ := patch (S := S) y P (fun _ _ _ _ h => avoids_congr h) sol
  exact ⟨a,gen_all ha⟩

/-- If two transitive normal subgroups have intersection in the kernel,
each acts regularly after factoring out its kernel. -/
lemma regular {M N B : Subgroup G} (mk : IsCoatom M)
    (nn : N.Normal) (nb : B.Normal) (out : ¬ B ≤ M) (small : N ⊓ B ≤ M) :
    N ⊓ M ≤ M.normalCore := by
  have top : B ⊔ M = ⊤ := mk.2 _ (lt_of_le_not_ge le_sup_right fun he =>
    out (le_sup_left.trans he))
  intro a ha g
  have h : g⁻¹ ∈ B ⊔ M := by rw [top]; trivial
  obtain ⟨b,hb,m,hm,e⟩ := Subgroup.mem_sup_of_normal_left.mp h
  have c : b⁻¹ * a * b * a⁻¹ ∈ N ⊓ B :=
    ⟨N.mul_mem (by simpa using nn.conj_mem a ha.1 b⁻¹) (N.inv_mem ha.1),
      by rw [mul_assoc, mul_assoc, ← mul_assoc a]
         exact B.mul_mem (B.inv_mem hb) (nb.conj_mem b hb a)⟩
  have mem := (M.mul_mem_cancel_right (M.inv_mem ha.2)).mp (small c)
  have eg : g = (b*m)⁻¹ := by rw [e, inv_inv]
  rw [eg]
  convert M.mul_mem (M.mul_mem (M.inv_mem hm) mem) hm using 1
  group

/-- A linked coordinate either contains another kernel, or the action on
it admits commuting transitive normal subgroups in its faithful quotient. -/
lemma linked_pair [Finite G] {M : Subgroup G} (mk : IsCoatom M)
    (T : Set (Subgroup G)) (dep : (sInf T).normalCore ≤ M)
    (nnest : ∀ K ∈ T, ¬ K.normalCore ≤ M.normalCore) :
    ∃ N B : Subgroup G, N.Normal ∧ B.Normal ∧ ¬ N ≤ M ∧ ¬ B ≤ M ∧
      N ⊓ B ≤ M.normalCore ∧ N ⊓ M ≤ M.normalCore ∧ B ⊓ M ≤ M.normalCore := by
  have ex : ∃ N B : Subgroup G, N.Normal ∧ B.Normal ∧ ¬ N ≤ M ∧ ¬ B ≤ M ∧
      N ⊓ B ≤ M.normalCore := by
    induction T, T.toFinite using Set.Finite.induction_on with
    | empty =>
      have h : (⊤ : Subgroup G) ≤ M :=
        (Subgroup.normal_le_normalCore.mpr (le_sInf (by simp))).trans dep
      exact (mk.1 (top_unique h)).elim
    | @insert K T ne _ ih =>
      by_cases inside : (sInf T).normalCore ≤ M
      · exact ih inside (fun L h => nnest L (Or.inr h))
      have kn : ¬ K.normalCore ≤ M := fun e => nnest K (Or.inl rfl)
        (Subgroup.normal_le_normalCore.mpr e)
      refine ⟨(sInf T).normalCore, K.normalCore, Subgroup.normalCore_normal _,
        Subgroup.normalCore_normal _, inside, kn, ?_⟩
      apply Subgroup.normal_le_normalCore.mpr
      refine le_trans (Subgroup.normal_le_normalCore.mpr ?_) dep
      rw [sInf_insert]
      exact le_inf (inf_le_right.trans K.normalCore_le)
        (inf_le_left.trans (sInf T).normalCore_le)
  obtain ⟨N,B,n,b,no,bo,h⟩ := ex
  have le := h.trans M.normalCore_le
  exact ⟨N,B,n,b,no,bo,h,regular mk n b bo le,regular mk b n no (by rwa [inf_comm])⟩

/-- In particular, two different linked coordinates cannot be the only
nonnormal ones unless they have exactly the same core. -/
lemma same_core {M K : Subgroup G} {A : Set (Subgroup G)}
    (cover : ∀ L ∈ A, L = M ∨ L = K) (hm : (sInf (A \ {M})).normalCore ≤ M)
    (hk : (sInf (A \ {K})).normalCore ≤ K) : M.normalCore = K.normalCore := by
  apply le_antisymm
  · apply Subgroup.normal_le_normalCore.mpr
    refine le_trans (Subgroup.normal_le_normalCore.mpr (le_sInf ?_)) hk
    rintro L ⟨h,n⟩
    rw [(cover L h).resolve_right n]
    exact M.normalCore_le
  · apply Subgroup.normal_le_normalCore.mpr
    refine le_trans (Subgroup.normal_le_normalCore.mpr (le_sInf ?_)) hm
    rintro L ⟨h,n⟩
    rw [(cover L h).resolve_left n]
    exact K.normalCore_le

/-- The derangements on the larger coset space can be read on the smaller
one on a whole coset of N if the two N-stabilizers are comparable. -/
lemma transfer {N M K : Subgroup G} (nn : N.Normal) (out : ¬ N ≤ K) (mk : IsCoatom K)
    (le : N ⊓ K ≤ M) {a y : G} (ha : a ∈ N) (hm : y ∈ M) (hk : y ∈ K)
    (avoid : ∀ b : G, b⁻¹ * (a*y) * b ∉ M) :
    ∀ b : G, b⁻¹ * (a*y) * b ∉ K := by
  intro b mem
  obtain ⟨n,h⟩ := normal_orbit mk nn out b
  have m : (n : G)⁻¹ * (a*y) * n ∈ K := by
    convert K.mul_mem (K.mul_mem h mem) (K.inv_mem h) using 1
    group
  have j : (n : G)⁻¹ * (a*y) * n * y⁻¹ ∈ N := by
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc y]
    exact N.mul_mem (N.inv_mem n.property) (N.mul_mem ha (nn.conj_mem _ n.property y))
  exact avoid n ((M.mul_mem_cancel_right (M.inv_mem hm)).mp (le ⟨j,K.mul_mem m (K.inv_mem hk)⟩))

lemma two_comparable [Finite G] {H M K N : Subgroup G} {g : G}
    (cond : DoubleCosetCond H) (gen : H ⊔ Subgroup.zpowers g = ⊤)
    (hm : H ≤ M) (mk : IsCoatom M) (nm : ¬ M.Normal)
    (hk : H ≤ K) (kk : IsCoatom K) (nk : ¬ K.Normal)
    (ne : M ≠ K) (all : ∀ L : Subgroup G, H ≤ L → IsCoatom L → ¬ L.Normal → L = M ∨ L = K)
    (nn : N.Normal) (om : ¬ N ≤ M) (ok : ¬ N ≤ K) (le : N ⊓ K ≤ M) :
    ∃ z : G, ∀ b : G, H ⊔ Subgroup.zpowers (b * z * b⁻¹) = ⊤ := by
  let T := Subgroup.normalClosure (H : Set G)
  have nt : T.Normal := Subgroup.normalClosure_normal
  have ht : H ≤ T := Subgroup.le_normalClosure
  have o : ¬ T ≤ M := fun e => nm (normal_if_fixes cond hm
    (A := ⊤) (fun x => ⟨⟨x,trivial⟩,by simp⟩)
    (fun a h h' => e (by simpa using nt.conj_mem h (ht h') (a : G)⁻¹)))
  have o' : ¬ M ⊓ T ≤ K := not_normal cond hm hk kk nk ht nt
    (fun l => kk.1 (mk.2 _ (lt_of_le_of_ne l ne)))
  obtain ⟨a,ha⟩ := normal_orbit mk nt o g
  obtain ⟨b,hb⟩ := covers_of_max cond (le_inf hm ht) hk kk o' ((a : G)⁻¹ * g)
  have p : (b : G)⁻¹ * ((a : G)⁻¹ * g) ∈ M ⊓ K := ⟨M.mul_mem (M.inv_mem b.property.1) ha,hb⟩
  obtain ⟨h,hh,mem⟩ := adjust cond (le_inf hm hk) p g
  obtain ⟨h1,h2⟩ := mem_stab.mp mem
  have cut := restrict_trans cond hm mk nm nn om nt ht
  obtain ⟨d,hd⟩ := derange (normal_orbit mk (by infer_instance) cut)
    h1.1 (gen_out gen M ⟨hm,mk⟩) h2.1
  have both := transfer nn ok kk le d.property.1 h1.1 h1.2 hd
  refine ⟨(d : G) * ((b : G)⁻¹ * ((a : G)⁻¹ * g) * h),gen_all ?_⟩
  intro L hl
  by_cases norm : L.Normal
  · have tl : T ≤ L := Subgroup.normalClosure_le_normal hl.1
    apply avoids_normal norm
    rw [L.mul_mem_cancel_left (tl d.property.2), L.mul_mem_cancel_right (hl.1 hh),
      L.mul_mem_cancel_left (L.inv_mem (tl b.property.2)), L.mul_mem_cancel_left (L.inv_mem (tl a.property))]
    exact gen_out gen L hl
  · rcases all L hl.1 hl.2 norm with rfl | rfl
    · exact hd
    · exact both

lemma noncommuting {M N B : Subgroup G} (mk : IsCoatom M)
    (mc : M.normalCore = ⊥) (nb : B.Normal) (out : ¬ B ≤ M)
    (incomp : ¬ N ⊓ M ≤ (⊥ : Subgroup G)) :
    ∃ a ∈ N, ∃ b ∈ B, a * b ≠ b * a := by
  by_contra! h
  apply incomp
  rw [← mc]
  intro a ha g
  obtain ⟨b,hb⟩ := normal_orbit mk nb out g⁻¹
  have move : (b : G)⁻¹ * a * b = a := by
    rw [mul_assoc, h a ha.1 b b.property, inv_mul_cancel_left]
  convert M.mul_mem (M.mul_mem (M.inv_mem hb) ha.2) hb using 1
  calc
    _ = ((b : G)⁻¹ * g⁻¹)⁻¹ * ((b : G)⁻¹ * a * b) * ((b : G)⁻¹ * g⁻¹) := by group
    _ = _ := by rw [move]

/-- Two faithful primitive actions. No nonidentity normal subgroup is
regular on either orbit. Every two nonidentity normal subgroups have
nontrivial commutator (in particular the socle is nonabelian and minimal). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H M K : Subgroup G),
    M ≠ K → H ≤ M → H ≤ K → IsCoatom M → IsCoatom K →
    ¬ M.Normal → ¬ K.Normal → M.normalCore = ⊥ → K.normalCore = ⊥ →
    (∀ L : Subgroup G, H ≤ L → IsCoatom L → ¬ L.Normal → L = M ∨ L = K) →
    H = sInf {L : Subgroup G | H ≤ L ∧ IsCoatom L} →
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ¬ N ⊓ M ≤ K ∧ ¬ N ⊓ K ≤ M) →
    (∀ N B : Subgroup G, N.Normal → B.Normal → N ≠ ⊥ → B ≠ ⊥ →
      ∃ a ∈ N, ∃ b ∈ B, a * b ≠ b * a) →
    DoubleCosetCond H → ∀ g : G, H ⊔ Subgroup.zpowers g = ⊤ →
    ∃ z : G, ∀ b : G, H ⊔ Subgroup.zpowers (b * z * b⁻¹) = ⊤

lemma two_left [Finite G] (solve : H1) {H M K : Subgroup G} {g : G}
    (cond : DoubleCosetCond H) (gen : H ⊔ Subgroup.zpowers g = ⊤)
    (meet : H = sInf {L : Subgroup G | H ≤ L ∧ IsCoatom L})
    (hm : H ≤ M) (mk : IsCoatom M) (nm : ¬ M.Normal)
    (hk : H ≤ K) (kk : IsCoatom K) (nk : ¬ K.Normal)
    (ne : M ≠ K) (all : ∀ L : Subgroup G, H ≤ L → IsCoatom L → ¬ L.Normal → L = M ∨ L = K)
    (mc : M.normalCore = ⊥) (kc : K.normalCore = ⊥) :
    ∃ z : G, ∀ b : G, H ⊔ Subgroup.zpowers (b * z * b⁻¹) = ⊤ := by
  have out (N : Subgroup G) (nn : N.Normal) (nt : N ≠ ⊥) :
      ¬ N ≤ M ∧ ¬ N ≤ K := by
    constructor
    · exact fun h => nt (bot_unique ((Subgroup.normal_le_normalCore.mpr h).trans mc.le))
    · exact fun h => nt (bot_unique ((Subgroup.normal_le_normalCore.mpr h).trans kc.le))
  by_cases inc : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ¬ N ⊓ M ≤ K ∧ ¬ N ⊓ K ≤ M
  · have comm : ∀ N B : Subgroup G, N.Normal → B.Normal → N ≠ ⊥ → B ≠ ⊥ →
        ∃ a ∈ N, ∃ b ∈ B, a * b ≠ b * a := fun N B nn nb nt bt =>
      noncommuting mk mc nb (out B nb bt).1 (fun h => (inc N nn nt).1 (h.trans bot_le))
    exact solve G H M K ne hm hk mk kk nm nk mc kc all meet inc comm cond g gen
  · push Not at inc
    obtain ⟨N,nn,nt,h⟩ := inc
    obtain ⟨om,ok⟩ := out N nn nt
    by_cases test : N ⊓ M ≤ K
    · exact two_comparable cond gen hk kk nk hm mk nm ne.symm
        (fun L p q r => (all L p q r).symm) nn ok om test
    · exact two_comparable cond gen hm mk nm hk kk nk ne all nn om ok (h test)

/-- Three or more nonnormal coordinates, with a containment of kernels. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
    let A := {M ∈ S | ¬ M.Normal}
    let F := {M ∈ A | ¬ (sInf (A \ {M})).normalCore ≤ M}
    (sInf A).normalCore = ⊥ → H = sInf S →
    (∃ M ∈ A, ∃ K ∈ A, ∃ L ∈ A, M ≠ K ∧ L ≠ M ∧ L ≠ K) →
    ¬ (A \ F).Subsingleton →
    (∃ M ∈ A \ F, ∃ K ∈ A, K ≠ M ∧ K.normalCore ≤ M.normalCore) →
    DoubleCosetCond H → ∀ g : G, H ⊔ Subgroup.zpowers g = ⊤ →
    ∃ z : G, ∀ b : G, H ⊔ Subgroup.zpowers (b * z * b⁻¹) = ⊤

/-- At each remaining linked coordinate the permutation group has two
commuting regular normal actions, possibly with the same image. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    let S := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
    let A := {M ∈ S | ¬ M.Normal}
    let F := {M ∈ A | ¬ (sInf (A \ {M})).normalCore ≤ M}
    (sInf A).normalCore = ⊥ → H = sInf S →
    (∃ M ∈ A, ∃ K ∈ A, ∃ L ∈ A, M ≠ K ∧ L ≠ M ∧ L ≠ K) →
    ¬ (A \ F).Subsingleton →
    (∀ M ∈ A \ F, ∀ K ∈ A, K ≠ M → ¬ K.normalCore ≤ M.normalCore) →
    (∀ M ∈ A \ F, ∃ N B : Subgroup G, N.Normal ∧ B.Normal ∧ ¬ N ≤ M ∧ ¬ B ≤ M ∧
      N ⊓ B ≤ M.normalCore ∧ N ⊓ M ≤ M.normalCore ∧ B ⊓ M ≤ M.normalCore) →
    DoubleCosetCond H → ∀ g : G, H ⊔ Subgroup.zpowers g = ⊤ →
    ∃ z : G, ∀ b : G, H ⊔ Subgroup.zpowers (b * z * b⁻¹) = ⊤

theorem main : H1 → H2 → H3 → OMA.R_mo_292721_R1.H2 := by
  intro s1 s2 s3 G _ _ H _ _ hg cond
  obtain ⟨g,gen⟩ := hg
  apply reduce_active cond gen
  intro B _ _ J faith meet dc y full
  let S := {M : Subgroup B | J ≤ M ∧ IsCoatom M}
  let A := {M ∈ S | ¬ M.Normal}
  let F := {M ∈ A | ¬ (sInf (A \ {M})).normalCore ≤ M}
  by_cases sm : (A \ F).Subsingleton
  · exact one_link dc full sm
  have dep (M : Subgroup B) (h : M ∈ A \ F) : (sInf (A \ {M})).normalCore ≤ M :=
    Classical.byContradiction fun e => h.2 ⟨h.1,e⟩
  have pair : ∃ M ∈ A \ F, ∃ K ∈ A \ F, M ≠ K := by
    by_contra! h
    exact sm (fun _ hm _ hk => h _ hm _ hk)
  obtain ⟨M,hm,K,hk,ne⟩ := pair
  by_cases two : ∀ L ∈ A, L = M ∨ L = K
  · have eq := same_core two (dep M hm) (dep K hk)
    have mc : M.normalCore = ⊥ := by
      apply bot_unique
      refine le_trans ?_ faith.le
      apply Subgroup.normal_le_normalCore.mpr
      refine le_sInf ?_
      intro L hl
      rcases two L hl with rfl | rfl
      · exact L.normalCore_le
      · exact eq.le.trans L.normalCore_le
    exact two_left s1 dc full meet hm.1.1.1 hm.1.1.2 hm.1.2 hk.1.1.1 hk.1.1.2 hk.1.2
      ne (fun L h m n => two L ⟨⟨h,m⟩,n⟩) mc (eq.symm.trans mc)
  have many : ∃ U ∈ A, ∃ V ∈ A, ∃ W ∈ A, U ≠ V ∧ W ≠ U ∧ W ≠ V := by
    push Not at two
    obtain ⟨L,hl,lm,lk⟩ := two
    exact ⟨M,hm.1,K,hk.1,L,hl,ne,lm,lk⟩
  by_cases nested : ∃ U ∈ A \ F, ∃ V ∈ A, V ≠ U ∧ V.normalCore ≤ U.normalCore
  · exact s2 B J faith meet many sm nested dc y full
  have incomparable : ∀ U ∈ A \ F, ∀ V ∈ A, V ≠ U → ¬ V.normalCore ≤ U.normalCore :=
    fun U h V k q e => nested ⟨U,h,V,k,q,e⟩
  refine s3 B J faith meet many sm incomparable ?_ dc y full
  intro U hu
  exact linked_pair hu.1.1.2 (A \ {U}) (dep U hu) (fun L hl => incomparable U hu L hl.1 hl.2)

end OMA.R_mo_292721_R1_H2_R1

