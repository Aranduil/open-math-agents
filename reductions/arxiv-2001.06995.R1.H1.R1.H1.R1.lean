import OMAReductions.R_arxiv_2001_06995_R1_H1_R1
import Mathlib

-- Reduction arxiv-2001.06995.R1.H1.R1.H1.R1 of step arxiv-2001.06995.R1.H1.R1.H1
-- Credit: @dywsy21
-- Source: reductions/arxiv-2001.06995.R1.H1.R1.lean (orbit and family definitions)
-- Context: Feng, Horsley and Wang, arXiv:2001.06995, Conjecture 4.

namespace OMA.R_arxiv_2001_06995_R1_H1_R1_H1_R1

/-
A transversal of the translation orbits partitions the nonzero directed
differences. With one orbit omitted, a separated placement leaves precisely
six residues, in three sign classes. Consider all ways of placing the same
old orbits. Their leaves define a family of triples on the sign classes.

The key bound is Transversal.obstruction below. Failure forces at least
12 * (p - 9) ordered pairs of residues from distinct nonzero sign classes
for which two different third classes are unavailable. We count pairs
absent from the family in H1 and pairs present with these gaps in H2.
Both statements concern the old orbits alone when measuring the leaves.

The proof also deals directly with all admissible orders below 61 and
two general constructions, by centring and by multiplicative dilations.
The hypotheses at the end spell out their data for independent use.
-/

namespace Novak

open OMA.S_arxiv_2001_06995

private abbrev Block (p : ℕ) := Finset (ZMod p)

variable {p : ℕ} {blocks R T : Finset (Block p)} {B C : Block p}

private def Orbit (A B : Block p) : Prop := ∃ a, translate a A = B

private def PartialFamily (blocks R : Finset (Block p)) : Prop :=
  R ⊆ blocks ∧
  (∀ B ∈ R, ∀ C ∈ R, Orbit B C → B = C) ∧
  (∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C) ∧
  (∀ B ∈ R, (0 : ZMod p) ∉ B) ∧
  ∀ B ∈ R, ∀ C ∈ R, ∀ x ∈ B, -x ∉ C

private def Missing (R : Finset (Block p)) (B : Block p) : Prop := ∀ C ∈ R, ¬ Orbit C B

private def Transversal (blocks T : Finset (Block p)) : Prop :=
  T ⊆ blocks ∧ (∀ A ∈ T, ∀ C ∈ T, Orbit A C → A = C) ∧
    ∀ C ∈ blocks, ∃ A ∈ T, Orbit A C

private lemma mem_shift (a x : ZMod p) (A : Block p) :
    x ∈ translate a A ↔ ∃ y ∈ A, y + a = x := by
  exact Finset.mem_map (f := (Equiv.addRight a).toEmbedding) (s := A) (b := x)

private lemma shift_add (a b : ZMod p) (A : Block p) :
    translate b (translate a A) = translate (a+b) A := by
  ext x
  simp only [mem_shift]
  constructor
  · rintro ⟨y, ⟨z,hz,rfl⟩, rfl⟩
    exact ⟨z,hz,(add_assoc z a b).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z+a,⟨z,hz,rfl⟩,add_assoc z a b⟩

private lemma orbit_refl (A : Block p) : Orbit A A := by
  refine ⟨0, ?_⟩
  ext x
  simp [mem_shift]

private lemma Orbit.symm (h : Orbit B C) : Orbit C B := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨-a, ?_⟩
  rw [shift_add, add_neg_cancel]
  ext x
  simp [mem_shift]

private lemma Orbit.trans {A : Block p} (h : Orbit A B) (g : Orbit B C) : Orbit A C := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,(shift_add a b A).symm⟩

private lemma add_last (good : PartialFamily blocks R) (hb : B ∈ blocks) (miss : Missing R B)
    (last : ∀ C ∈ blocks, Missing R C → Orbit B C) :
    Transversal blocks (insert B R) ∧ (insert B R).card = R.card + 1 := by
  have hBR : B ∉ R := fun h => miss B h (orbit_refl B)
  refine ⟨⟨Finset.insert_subset hb good.1, ?_, ?_⟩, Finset.card_insert_of_notMem hBR⟩
  · intro X hx Y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hX <;>
      rcases Finset.mem_insert.mp hy with rfl | hY
    · rfl
    · exact (miss Y hY hxy.symm).elim
    · exact (miss X hX hxy).elim
    · exact good.2.1 X hX Y hY hxy
  · intro C hc
    by_cases h : ∃ A ∈ R, Orbit A C
    · obtain ⟨A,ha,ho⟩ := h
      exact ⟨A,Finset.mem_insert_of_mem ha,ho⟩
    · exact ⟨B,Finset.mem_insert_self _ _,last C hc (fun A ha ho => h ⟨A,ha,ho⟩)⟩

private def diffs (A : Block p) : Block p := A.offDiag.image (fun xy => xy.1 - xy.2)

private lemma mem_diffs {x : ZMod p} :
    x ∈ diffs B ↔ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a - b = x := by
  simp only [diffs, Finset.mem_image, Prod.exists, Finset.mem_offDiag]
  constructor
  · rintro ⟨a,b,⟨ha,hb,hn⟩,he⟩
    exact ⟨a,ha,b,hb,hn,he⟩
  · rintro ⟨a,ha,b,hb,hn,he⟩
    exact ⟨a,b,⟨ha,hb,hn⟩,he⟩

private lemma zero_not_diff (A : Block p) : 0 ∉ diffs A := by
  intro h
  obtain ⟨_,_,_,_,hne,he⟩ := mem_diffs.mp h
  exact hne (sub_eq_zero.mp he)

private lemma pair_shift (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) (hc : C ∈ blocks) {x y u v : ZMod p}
    (hx : x ∈ B) (hy : y ∈ B) (hu : u ∈ C) (hv : v ∈ C) (hn : u ≠ v)
    (he : x - y = u - v) : translate (u - x) B = C := by
  obtain ⟨A,_,hA⟩ := sts.2.1 u v hn
  have h1 : u ∈ translate (u-x) B := (mem_shift _ _ _).mpr ⟨x,hx,by abel⟩
  have h2 : v ∈ translate (u-x) B := (mem_shift _ _ _).mpr ⟨y,hy,by linear_combination -he⟩
  exact (hA _ ⟨sts.2.2 B hb _,h1,h2⟩).trans (hA C ⟨hc,hu,hv⟩).symm

private lemma Transversal.disjoint (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) : (T : Set (Block p)).PairwiseDisjoint diffs := by
  intro A ha C hc hne
  apply Finset.disjoint_left.mpr
  intro d hd he
  obtain ⟨x,hx,y,hy,_,hd⟩ := mem_diffs.mp hd
  obtain ⟨u,hu,v,hv,hn,he⟩ := mem_diffs.mp he
  exact hne (trv.2.1 _ ha _ hc ⟨_,pair_shift sts (trv.1 ha) (trv.1 hc) hx hy hu hv hn
    (hd.trans he.symm)⟩)

private lemma small_cast {k : ℕ} (hk : 0 < k) (h : k < p) : (k : ZMod p) ≠ 0 := by
  intro hz
  exact Nat.not_le.mpr h (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp hz))

private lemma sum_shift (a : ZMod p) (A : Block p) :
    ∑ x ∈ translate a A, x = (∑ x ∈ A, x) + A.card * a := by
  unfold OMA.S_arxiv_2001_06995.translate
  rw [Finset.sum_map]
  change (∑ x ∈ A, (x + a)) = _
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

variable [Fact p.Prime]

private lemma diff_injective (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) : Set.InjOn (fun xy => xy.1 - xy.2) (B.offDiag : Set (ZMod p × ZMod p)) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv h
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hxy
  obtain ⟨hu,hv,hn⟩ := Finset.mem_offDiag.mp huv
  change x-y = u-v at h
  have ht := pair_shift sts hb hb hx hy hu hv hn h
  have hs := sum_shift (u - x) B
  rw [ht] at hs
  have hnz : (B.card : ZMod p) ≠ 0 := small_cast (by rw [sts.1 B hb]; decide)
    (by rw [sts.1 B hb]; omega)
  have hux : u = x := sub_eq_zero.mp ((mul_eq_zero.mp
    (add_left_cancel (show (∑ z ∈ B, z) + B.card * (u-x) = (∑ z ∈ B, z) + 0 by
      rw [add_zero]; exact hs.symm))).resolve_left hnz)
  subst u
  exact Prod.ext rfl (sub_right_inj.mp h)

private lemma card_diffs (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) : (diffs B).card = 6 := by
  rw [diffs, Finset.card_image_of_injOn (diff_injective hp sts hb), Finset.offDiag_card, sts.1 B hb]

private lemma Transversal.cover (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) :
    T.biUnion diffs = Finset.univ.erase 0 := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨A,_,h⟩ rfl
    exact zero_not_diff A h
  · intro hd
    obtain ⟨C,⟨hc,h1,h2⟩,_⟩ := sts.2.1 d 0 hd
    obtain ⟨A,ha,a,rfl⟩ := trv.2.2 C hc
    obtain ⟨x,hx,rfl⟩ := (mem_shift _ _ _).mp h1
    obtain ⟨y,hy,hy0⟩ := (mem_shift _ _ _).mp h2
    refine ⟨A,ha,mem_diffs.mpr ⟨x,hx,y,hy,?_,?_⟩⟩
    · exact fun e => hd (by rw [e,hy0])
    · linear_combination -hy0

private lemma Transversal.size (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) : p = 6*T.card + 1 := by
  have hc := Finset.card_biUnion (trv.disjoint sts)
  rw [trv.cover sts, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hc
  have h6 : ∑ A ∈ T, (diffs A).card = ∑ _A ∈ T, 6 :=
    Finset.sum_congr rfl fun _ h => card_diffs hp sts (trv.1 h)
  rw [h6, Finset.sum_const, smul_eq_mul] at hc
  omega

end Novak

-- The squared distances from the centre, multiplied by nine, are the
-- energy minus three times the squared opposite edge. Summing second
-- and fourth powers over the difference partition gives two moments.
namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks R T : Finset (Block p)} {B C : Block p}

private def energy (A : Block p) : ZMod p := ∑ d ∈ diffs A, d^2

private def mark (A : Block p) (x : ZMod p) : ZMod p := 3*x - ∑ y ∈ A, y

private def exceptional (T : Finset (Block p)) : Finset (Block p) :=
  T.filter (fun A => energy A ≠ 0)

private lemma triple_at (hb : B.card = 3) {x : ZMod p} (hx : x ∈ B) :
    ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ B = {x,y,z} := by
  obtain ⟨y,z,hyz,he⟩ := Finset.card_eq_two.mp
    (show (B.erase x).card = 2 by rw [Finset.card_erase_of_mem hx,hb])
  have hn : x ∉ ({y,z} : Block p) := he ▸ Finset.notMem_erase x B
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨y,z,hn.1,hn.2,hyz,by rw [← he, Finset.insert_erase hx]⟩

private lemma sum_off_diag (A : Block p) (k : ℕ) (hk : 0 < k) :
    ∑ xy ∈ A.offDiag, (xy.1-xy.2)^k = ∑ x ∈ A, ∑ y ∈ A, (x-y)^k := by
  rw [← Finset.sum_product']
  refine Finset.sum_subset ?_ ?_
  · intro xy hxy
    obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hxy
    exact Finset.mem_product.mpr ⟨hx,hy⟩
  · rintro ⟨x,y⟩ hxy hn
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have h : x = y := by
      by_contra he
      exact hn (Finset.mem_offDiag.mpr ⟨hx,hy,he⟩)
    simp [h,zero_pow hk.ne']

private lemma sum_squares_triple {x y z : ZMod p} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : B = {x,y,z}) : ∑ a ∈ B, ∑ b ∈ B, (a-b)^2 =
      (mark B x)^2 + 3*(y-z)^2 := by
  rw [he]
  simp [mark,hxy,hxz,hyz]
  ring

private lemma fourth_triple (h : B.card = 3) :
    (∑ a ∈ B, ∑ b ∈ B, (a-b)^2)^2 = 4 * ∑ a ∈ B, ∑ b ∈ B, (a-b)^4 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp h
  simp [hxy,hxz,hyz]
  ring

variable [Fact p.Prime]

private lemma sum_diffs (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) (k : ℕ) (hk : 0 < k) :
    ∑ d ∈ diffs B, d^k = ∑ x ∈ B, ∑ y ∈ B, (x-y)^k := by
  rw [diffs, Finset.sum_image (diff_injective hp sts hb)]
  exact sum_off_diag _ k hk

private lemma mark_sq (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) {x : ZMod p} (hx : x ∈ B) :
    ∃ d ∈ diffs B, (mark B x)^2 + 3*d^2 = energy B := by
  obtain ⟨y,z,hxy,hxz,hyz,he⟩ := triple_at (sts.1 B hb) hx
  refine ⟨y-z, mem_diffs.mpr ⟨y,by simp [he],z,by simp [he],hyz,rfl⟩,?_⟩
  rw [energy, sum_diffs hp sts hb 2 (by decide)]
  exact (sum_squares_triple hxy hxz hyz he).symm

private lemma Transversal.moment (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) (k : ℕ) (hk : 0 < k) (hs : k < p-1) :
    ∑ A ∈ T, ∑ d ∈ diffs A, d^k = 0 := by
  rw [← Finset.sum_biUnion (f := fun d => d^k) (trv.disjoint sts), trv.cover sts,
    Finset.sum_erase_eq_sub (Finset.mem_univ 0), FiniteField.sum_pow_lt_card_sub_one _ k
      (by rw [ZMod.card]; exact hs), zero_pow hk.ne', sub_zero]

private lemma Transversal.energies (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) :
    (∑ A ∈ exceptional T, energy A) = 0 ∧ (∑ A ∈ exceptional T, (energy A)^2) = 0 := by
  have he : (∑ A ∈ T, energy A) = 0 := trv.moment sts 2 (by decide) (by omega)
  have hf : (∑ A ∈ T, (energy A)^2) = 0 := by
    calc
      _ = ∑ A ∈ T, (4 * ∑ d ∈ diffs A, d^4) := by
        refine Finset.sum_congr rfl fun A ha => ?_
        rw [energy, sum_diffs hp sts (trv.1 ha) 2 (by decide),
          sum_diffs hp sts (trv.1 ha) 4 (by decide)]
        exact fourth_triple (sts.1 _ (trv.1 ha))
      _ = 0 := by rw [← Finset.mul_sum, trv.moment sts 4 (by decide) (by omega), mul_zero]
  constructor
  · refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans he
    intro A ha hn
    exact Classical.byContradiction fun he' => hn (Finset.mem_filter.mpr ⟨ha,he'⟩)
  · refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans hf
    intro A ha hn
    have hz : energy A = 0 := Classical.byContradiction fun he' => hn (Finset.mem_filter.mpr ⟨ha,he'⟩)
    simp [hz]

private lemma Transversal.few (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (few : (exceptional T).card < 3) :
    ∀ A ∈ T, energy A = 0 := by
  obtain ⟨he,hf⟩ := trv.energies hp sts
  intro A ha
  by_contra hn
  have hm : A ∈ exceptional T := Finset.mem_filter.mpr ⟨ha,hn⟩
  have he' := Finset.sum_erase_add (exceptional T) energy hm
  have hf' := Finset.sum_erase_add (exceptional T) (fun B => energy B ^ 2) hm
  rw [he] at he'
  rw [hf] at hf'
  have card : ((exceptional T).erase A).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hm]; omega
  by_cases h : (exceptional T).erase A = ∅
  · simp [h,hn] at he'
  obtain ⟨D,hd⟩ := Finset.card_eq_one.mp (by
    have hpos := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty h)
    omega : ((exceptional T).erase A).card = 1)
  rw [hd, Finset.sum_singleton] at he' hf'
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_cast (p := p) (k := 2) (by decide) (by omega)
  apply mul_ne_zero h2 (pow_ne_zero 2 hn)
  linear_combination hf' - (energy D - energy A) * he'

end Novak

-- Separated shifts give the desired family. Equal energies cannot
-- cause a collision between different blocks in the centred placement.
namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks R T : Finset (Block p)} {B C : Block p}

private def Separates (T : Finset (Block p)) (f : Block p → ZMod p) : Prop :=
  ∀ A ∈ T, ∀ C ∈ T, ∀ x ∈ A, ∀ y ∈ C,
    (x + f A = y + f C → A = C) ∧ -(x + f A) ≠ y + f C

private lemma Transversal.pack (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) {f : Block p → ZMod p}
    (h : Separates T f) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  let g := fun A => translate (f A) A
  have rel (A : Block p) : Orbit A (g A) := ⟨f A,rfl⟩
  have back (A) (ha : A ∈ T) (C) (hc : C ∈ T) (ho : Orbit (g A) (g C)) :
      A = C := trv.2.1 _ ha _ hc ((rel A).trans (ho.trans (rel C).symm))
  have inj : Set.InjOn g (T : Set (Block p)) := by
    intro A ha C hc he
    exact back _ ha _ hc (he ▸ orbit_refl (g A))
  refine ⟨T.image g, ⟨?_,?_,?_,?_,?_⟩, Finset.card_image_of_injOn inj⟩
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    exact sts.2.2 _ (trv.1 ha) _
  · intro X hx Y hy ho
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg g (back _ ha _ hc ho)
  · intro X hx Y hy hne
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hy
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨x,hx,h1⟩ := (mem_shift _ _ _).mp hd
    obtain ⟨y,hy,h2⟩ := (mem_shift _ _ _).mp hd'
    exact hne (congrArg g ((h A ha C hc x hx y hy).1 (h1.trans h2.symm)))
  · intro X hx hx0
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x,hx,h0⟩ := (mem_shift _ _ _).mp hx0
    exact (h A ha A ha x hx x hx).2 (by rw [h0, neg_zero])
  · intro X hx Y hy d hd hd'
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,h1⟩ := (mem_shift _ _ _).mp hd
    obtain ⟨y,hy,h2⟩ := (mem_shift _ _ _).mp hd'
    exact (h A ha C hc x hx y hy).2 (by rw [h1, h2])

private lemma neg_diff {d : ZMod p} (hd : d ∈ diffs B) : -d ∈ diffs B := by
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_diffs.mp hd
  exact mem_diffs.mpr ⟨y,hy,x,hx,hn.symm,by abel⟩

variable [Fact p.Prime]

private lemma two_ne (hp : 13 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using small_cast (p := p) (k := 2) (by decide) (by omega)

private lemma three_ne (hp : 13 ≤ p) : (3 : ZMod p) ≠ 0 := by
  simpa using small_cast (p := p) (k := 3) (by decide) (by omega)

private lemma mark_ne (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) {x : ZMod p} (hx : x ∈ B) : mark B x ≠ 0 := by
  obtain ⟨y,z,hxy,hxz,hyz,he⟩ := triple_at (sts.1 B hb) hx
  intro hz
  simp [mark,he,hxy,hxz,hyz] at hz
  have h1 : (x,y) ∈ B.offDiag := Finset.mem_offDiag.mpr ⟨hx,by simp [he],hxy⟩
  have h2 : (z,x) ∈ B.offDiag := Finset.mem_offDiag.mpr ⟨by simp [he],hx,hxz.symm⟩
  have heq : (x,y) = (z,x) := diff_injective hp sts hb h1 h2
    (show x-y = z-x by linear_combination hz)
  exact hxz (congrArg Prod.fst heq)

private lemma mark_anti (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) {x y : ZMod p} (hx : x ∈ B) (hy : y ∈ B) :
    -mark B x ≠ mark B y := by
  intro h
  by_cases he : x = y
  · subst y
    exact mul_ne_zero (two_ne hp) (mark_ne hp sts hb hx) (by linear_combination -h)
  obtain ⟨u,v,hxu,hxv,huv,hB⟩ := triple_at (sts.1 B hb) hx
  rw [hB, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | rfl | rfl
  · exact he hy.symm
  · apply mark_ne hp sts hb (show v ∈ B by simp [hB])
    simp [mark,hB,hxu,hxv,huv] at h ⊢
    linear_combination h
  · apply mark_ne hp sts hb (show u ∈ B by simp [hB])
    simp [mark,hB,hxu,hxv,huv] at h ⊢
    linear_combination h

private lemma Transversal.mark_collision (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (hb : B ∈ T) (hc : C ∈ T)
    {x y : ZMod p} (hx : x ∈ B) (hy : y ∈ C) (he : energy B = energy C)
    (hm : (mark B x)^2 = (mark C y)^2) : B = C := by
  obtain ⟨d,hd,hdm⟩ := mark_sq hp sts (trv.1 hb) hx
  obtain ⟨e,he',hem⟩ := mark_sq hp sts (trv.1 hc) hy
  have hde : d^2 = e^2 := mul_left_cancel₀ (three_ne hp) (by
    linear_combination hdm - hem + he - hm)
  by_contra hn
  apply Finset.disjoint_left.mp (trv.disjoint sts hb hc hn) hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hde with rfl | h
  · exact he'
  · rw [h]
    exact neg_diff he'

private def centreShift (A : Block p) : ZMod p := -(∑ x ∈ A, x) / 3

private lemma mark_eq (hp : 13 ≤ p) (A : Block p) (x : ZMod p) :
    mark A x = 3 * (x + centreShift A) := by
  unfold mark centreShift
  rw [mul_add, mul_div_cancel₀ _ (three_ne hp), sub_eq_add_neg]

private lemma Transversal.centre (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks)
    (h : ∀ A ∈ T, ∀ C ∈ T, energy A ≠ energy C →
      ∀ x ∈ A, ∀ y ∈ C, (mark A x)^2 ≠ (mark C y)^2) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  apply trv.pack sts (f := centreShift)
  intro A ha C hc x hx y hy
  have unique (he : (mark A x)^2 = (mark C y)^2) : A = C := by
    by_cases eq : energy A = energy C
    · exact trv.mark_collision hp sts ha hc hx hy eq he
    · exact (h A ha C hc eq x hx y hy he).elim
  constructor
  · intro he
    apply unique
    rw [mark_eq hp, mark_eq hp C, he]
  · intro he
    have hneg : -mark A x = mark C y := by
      rw [mark_eq hp, mark_eq hp C, ← mul_neg, he]
    have hAC := unique (by rw [← hneg, neg_sq])
    subst C
    exact mark_anti hp sts (trv.1 ha) hx hy hneg

private lemma Transversal.centre_few (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (few : (exceptional T).card < 3) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  apply trv.centre hp sts
  intro A ha C hc he
  exact (he ((trv.few hp sts few A ha).trans (trv.few hp sts few C hc).symm)).elim

end Novak

namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks T : Finset (Block p)}

private def Hits (A : Block p) (a u : ZMod p) : Prop :=
  ∃ x ∈ A, x+a = u ∨ -(x+a) = u

private def Covers (T : Finset (Block p)) (f : Block p → ZMod p) : Prop :=
  ∀ u : ZMod p, u ≠ 0 → ∃ A ∈ T, Hits A (f A) u

variable [Fact p.Prime]

private lemma Transversal.pack_cover (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) {f : Block p → ZMod p}
    (cov : Covers T f) : ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  let J := T.sigma fun A => A ×ˢ (Finset.univ : Finset Bool)
  let g : (Σ _ : Block p, ZMod p × Bool) → ZMod p :=
    fun i => if i.2.2 then -(i.2.1 + f i.1) else i.2.1 + f i.1
  have place (A) (ha : A ∈ T) (x) (hx : x ∈ A) (s : Bool) :
      (⟨A,x,s⟩ : Σ _ : Block p, ZMod p × Bool) ∈ J :=
    Finset.mem_sigma.mpr ⟨ha,Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩⟩
  have sub : Finset.univ.erase (0 : ZMod p) ⊆ J.image g := by
    intro u hu
    obtain ⟨A,ha,x,hx,he|he⟩ := cov u (Finset.mem_erase.mp hu).1
    · exact Finset.mem_image.mpr ⟨_,place A ha x hx false,he⟩
    · exact Finset.mem_image.mpr ⟨_,place A ha x hx true,he⟩
  have hcount : J.card = T.card * 6 := by
    unfold J
    rw [Finset.card_sigma]
    calc
      _ = ∑ _A ∈ T, 6 := by
        refine Finset.sum_congr rfl fun A ha => ?_
        rw [Finset.card_product, sts.1 _ (trv.1 ha)]
        decide
      _ = _ := by rw [Finset.sum_const,smul_eq_mul]
  have hinj : Set.InjOn g (J : Set (Σ _ : Block p, ZMod p × Bool)) := by
    apply Finset.card_image_iff.mp
    refine le_antisymm Finset.card_image_le (le_trans ?_ (Finset.card_le_card sub))
    rw [hcount, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have := trv.size hp sts
    omega
  apply trv.pack sts (f := f)
  intro A ha C hc x hx y hy
  constructor
  · intro h
    have e := hinj (place A ha x hx false) (place C hc y hy false) h
    exact congrArg Sigma.fst e
  · intro h
    have e := hinj (place A ha x hx true) (place C hc y hy false) h
    have he : true = false := congrArg (fun i => i.2.2) e
    contradiction

end Novak

/-
A certificate for small orders uses one bit per directed difference.
A row (d,y) represents {0,d,y} up to translation and reflection. At each
node d is the largest remaining difference. The other two differences
split d into y and d-y with 2*y < d. Each successful leaf consumes one
natural number, whose base-p digits give the shifts in reverse row order.
The search checks the full signed support of these placements. Its
soundness proof below covers every possible input difference partition.
-/
namespace Novak.Enum

private abbrev Row := ℕ × ℕ

private def pair (p x : ℕ) : ℕ := (1 <<< x) ||| (1 <<< (p-x))

private def full (p : ℕ) : ℕ := (2^p - 1) ^^^ 1

private def mask (p d y : ℕ) : ℕ := pair p d ||| pair p y ||| pair p (d-y)

private def fill (p : ℕ) : List Row → ℕ → ℕ
  | [], _ => 0
  | (d,y)::rs, w =>
    let a := w % p
    pair p a ||| pair p ((d+a)%p) ||| pair p ((y+a)%p) ||| fill p rs (w/p)

private def ones : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, m => if m = 0 then [] else m.log2 :: ones n (m ^^^ (1 <<< m.log2))

private def choices (p m d : ℕ) : List ℕ :=
  let r := p-d
  let bits := m &&& (m >>> r) &&& ((1 <<< ((d+1)/2))-1)
  (ones p bits).filter fun y => y != r && d-y != r

private def checkAll (f : ℕ → List ℕ → Option (List ℕ)) : List ℕ → List ℕ → Option (List ℕ)
  | [], ws => some ws
  | y::ys, ws => match f y ws with
    | none => none
    | some rest => checkAll f ys rest

private def search (p : ℕ) : ℕ → ℕ → List Row → List ℕ → Option (List ℕ)
  | 0, _, rs, ws => match ws with
    | [] => none
    | w::tail => if fill p rs w = full p then some tail else none
  | n+1, m, rs, ws =>
    let d := m.log2
    checkAll (fun y => search p n (m ^^^ mask p d y) ((d,y)::rs)) (choices p m d) ws

end Novak.Enum

namespace Novak.Enum

open OMA.S_arxiv_2001_06995

variable {p n m d i y : ℕ}

private lemma le_top (h : m.testBit i = true) : i ≤ m.log2 := by
  have hn : m ≠ 0 := by intro e; simp [e] at h
  apply (Nat.le_log2 hn).mpr
  exact le_of_not_gt fun he => Bool.noConfusion (h.symm.trans (Nat.testBit_lt_two_pow he))

private lemma mem_ones (h : m.testBit i = true) (bound : ∀ j, m.testBit j = true → j < n) :
    i ∈ ones n m := by
  induction n generalizing m with
  | zero => exact (Nat.not_lt_zero _ (bound i h)).elim
  | succ n ih =>
    have hn : m ≠ 0 := by intro e; simp [e] at h
    rw [ones, if_neg hn, List.mem_cons]
    by_cases he : i = m.log2
    · exact Or.inl he
    right
    apply ih
    · simp [Nat.shiftLeft_eq,Ne.symm he,h]
    · intro j hj
      have htop := Nat.testBit_log2 hn
      have hb := bound _ htop
      by_cases hje : j = m.log2
      · subst j
        simp [Nat.shiftLeft_eq,htop] at hj
      have hj' : m.testBit j = true := by
        simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow,Ne.symm hje] using hj
      have := le_top hj'
      omega

private lemma mem_choices (hd : d < p) (hy : 2*y < d) (h1 : m.testBit y = true)
    (h2 : m.testBit (p-(d-y)) = true) (h3 : y ≠ p-d) (h4 : d-y ≠ p-d) :
    y ∈ choices p m d := by
  apply List.mem_filter.mpr
  refine ⟨mem_ones ?_ ?_,by simp [h3,h4]⟩
  · have h : (p-d) + y = p-(d-y) := by omega
    have hlt : y < (d+1)/2 := by omega
    simp [Nat.testBit_shiftRight,Nat.shiftLeft_eq,h,h1,h2,hlt]
  · intro j hj
    simp [Nat.shiftLeft_eq] at hj
    omega

private lemma checkAll_mem {f : ℕ → List ℕ → Option (List ℕ)} {ys ws tail : List ℕ}
    (h : checkAll f ys ws = some tail) (hy : y ∈ ys) :
    ∃ us vs, f y us = some vs := by
  induction ys generalizing ws with
  | nil => simp at hy
  | cons z zs ih =>
    rw [checkAll] at h
    cases he : f z ws with
    | none => simp [he] at h
    | some v =>
      rcases List.mem_cons.mp hy with rfl | hz
      · exact ⟨_,_,he⟩
      · exact ih (by simpa [he] using h) hz

private lemma pair_spec (p a i : ℕ) : (pair p a).testBit i = true ↔ a = i ∨ p-a = i := by
  simp [pair,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private lemma full_spec (hp : 0 < p) (i : ℕ) : (full p).testBit i = true ↔ i < p ∧ i ≠ 0 := by
  by_cases hi : i = 0
  · subst i
    rw [full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    simp [hp]
  · have h : Nat.testBit 1 i = false := by
      simpa using Nat.testBit_two_pow_of_ne (show (0:ℕ) ≠ i from Ne.symm hi)
    simp [full,h,hi]

end Novak.Enum

-- Rescaling preserves a partition of directed differences. This lets
-- the finite check fix the first difference to be minus one.
namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks T : Finset (Block p)} {B : Block p} [Fact p.Prime]

private structure Complete (T : Finset (Block p)) : Prop where
  three : ∀ A ∈ T, A.card = 3
  unique : ∀ A ∈ T, Set.InjOn (fun xy => xy.1 - xy.2) (A.offDiag : Set (ZMod p × ZMod p))
  disjoint : (T : Set (Block p)).PairwiseDisjoint diffs
  cover : T.biUnion diffs = Finset.univ.erase 0

private lemma Transversal.complete (trv : Transversal blocks T)
    (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks) : Complete T :=
  ⟨fun A ha => sts.1 A (trv.1 ha), fun _ ha => diff_injective hp sts (trv.1 ha),
   trv.disjoint sts,trv.cover sts⟩

private lemma Complete.six (sys : Complete T) (hb : B ∈ T) : (diffs B).card = 6 := by
  rw [diffs,Finset.card_image_of_injOn (sys.unique _ hb), Finset.offDiag_card,sys.three _ hb]

private def scale (r : ZMod p) (B : Block p) : Block p := B.image (fun x => r*x)

private lemma scale_inj {r : ZMod p} (hr : r ≠ 0) : Function.Injective (scale r) := by
  have undo (A : Block p) : scale r⁻¹ (scale r A) = A := by
    rw [scale,scale,Finset.image_image]
    simp [Function.comp_def,hr]
  intro A C he
  exact (undo A).symm.trans ((congrArg (scale r⁻¹) he).trans (undo C))

private lemma scale_diff {r : ZMod p} (hr : r ≠ 0) (A : Block p) :
    diffs (scale r A) = scale r (diffs A) := by
  ext d
  constructor
  · intro hd
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_diffs.mp hd
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    have hne : u ≠ v := by rintro rfl; contradiction
    exact Finset.mem_image.mpr ⟨_,mem_diffs.mpr ⟨_,hu,_,hv,hne,rfl⟩,mul_sub _ _ _⟩
  · intro hd
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨u,hu,v,hv,hn,rfl⟩ := mem_diffs.mp hz
    exact mem_diffs.mpr ⟨r*u,Finset.mem_image.mpr ⟨_,hu,rfl⟩,
      r*v,Finset.mem_image.mpr ⟨_,hv,rfl⟩,fun e => hn (mul_left_cancel₀ hr e),(mul_sub _ _ _).symm⟩

private lemma Complete.scale {r : ZMod p} (hr : r ≠ 0) (sys : Complete T) :
    Complete (T.image (Novak.scale r)) := by
  have size (A : Block p) : (Novak.scale r A).card = A.card :=
    Finset.card_image_of_injOn fun _ _ _ _ he => mul_left_cancel₀ hr he
  constructor
  · intro A ha
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp ha
    exact (size C).trans (sys.three _ hc)
  · intro A ha
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.card_image_iff.mp
    change (diffs (Novak.scale r C)).card = _
    rw [scale_diff hr, size, Finset.offDiag_card, size, sys.three _ hc, sys.six hc]
  · intro A ha B hb hn
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hb
    change Disjoint (diffs (Novak.scale r C)) (diffs (Novak.scale r D))
    rw [scale_diff hr,scale_diff hr]
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hx'
    have hvu := mul_left_cancel₀ hr he
    subst v
    exact Finset.disjoint_left.mp (sys.disjoint hc hd (fun e => hn (congrArg _ e))) hu hv
  · ext d
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hd he
      obtain ⟨A,_,ha⟩ := Finset.mem_biUnion.mp hd
      exact zero_not_diff A (he ▸ ha)
    · intro hn
      have h : d / r ∈ T.biUnion diffs := by
        rw [sys.cover]
        exact Finset.mem_erase.mpr ⟨div_ne_zero hn hr,Finset.mem_univ _⟩
      obtain ⟨A,ha,hd⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨_,ha,rfl⟩,
        by rw [scale_diff hr]; exact Finset.mem_image.mpr ⟨_,hd,mul_div_cancel₀ _ hr⟩⟩

private lemma unscale_cover {r : ZMod p} (hr : r ≠ 0) {g : Block p → ZMod p}
    (cov : Covers (T.image (scale r)) g) : ∃ f, Covers T f := by
  refine ⟨fun A => g (scale r A) / r,?_⟩
  intro u hu
  obtain ⟨C,hc,x,hx,he⟩ := cov (r*u) (mul_ne_zero hr hu)
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨A,ha,y,hy,?_⟩
  rcases he with he|he
  · left
    apply mul_left_cancel₀ hr
    rw [mul_add,mul_div_cancel₀ _ hr]
    exact he
  · right
    apply mul_left_cancel₀ hr
    rw [mul_neg,mul_add,mul_div_cancel₀ _ hr]
    exact he

end Novak

namespace Novak.Enum

open OMA.S_arxiv_2001_06995

variable {p m : ℕ} {blocks T U : Finset (Block p)} {B : Block p}

private def Encodes (D : Block p) (w : ℕ) : Prop :=
  ∀ i, w.testBit i = true ↔ ∃ x ∈ D, x.val = i

private def Represents (B : Block p) (r : Row) : Prop :=
  ∃ a : ZMod p, B = {a,a+r.1,a+r.2} ∨ B = {a,a-r.1,a-r.2}

variable [Fact p.Prime]

private lemma enc_full (sys : Complete T) :
    Encodes (T.biUnion diffs) (full p) := by
  intro i
  rw [sys.cover,full_spec (NeZero.pos _)]
  constructor
  · rintro ⟨hi,hne⟩
    have hv : (i : ZMod p).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi]
    refine ⟨i,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,hv⟩
    exact fun h => hne (by rw [← hv,h,ZMod.val_zero])
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val_lt,(ZMod.val_pos.mpr (Finset.mem_erase.mp hx).1).ne'⟩

private lemma enc_erase (sys : Complete T)
    (sub : U ⊆ T) (h : Encodes (U.biUnion diffs) m)
    (hb : B ∈ U) {w : ℕ} (hw : Encodes (diffs B) w) :
    Encodes ((U.erase B).biUnion diffs) (m ^^^ w) := by
  intro i
  rw [Nat.testBit_xor]
  have hwm : w.testBit i = true → m.testBit i = true := by
    intro he
    obtain ⟨x,hx,hv⟩ := (hw i).mp he
    exact (h i).mpr ⟨x,Finset.mem_biUnion.mpr ⟨B,hb,hx⟩,hv⟩
  have hxor : (m.testBit i ^^ w.testBit i) = true ↔
      m.testBit i = true ∧ ¬ w.testBit i = true := by
    cases hm : m.testBit i <;> cases he : w.testBit i <;> simp [hm,he] at hwm ⊢
  rw [hxor,h i,hw i]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    obtain ⟨A,ha,hd⟩ := Finset.mem_biUnion.mp hx
    have hne : A ≠ B := by rintro rfl; exact hn ⟨x,hd,rfl⟩
    exact ⟨x,Finset.mem_biUnion.mpr ⟨A,Finset.mem_erase.mpr ⟨hne,ha⟩,hd⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨A,ha,hd⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne,ha'⟩ := Finset.mem_erase.mp ha
    refine ⟨⟨x,Finset.mem_biUnion.mpr ⟨A,ha',hd⟩,rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    have := ZMod.val_injective p he
    subst y
    exact Finset.disjoint_left.mp (sys.disjoint (sub ha') (sub hb) hne) hd hy

private lemma pair_val {x y : ZMod p} (h : x ≠ y) (i : ℕ) :
    (pair p (x-y).val).testBit i = true ↔ (x-y).val = i ∨ (y-x).val = i := by
  have he := ZMod.neg_val (x-y)
  rw [if_neg (sub_ne_zero.mpr h),neg_sub] at he
  rw [pair_spec,he]

private lemma enc_three {x y z : ZMod p}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : B = {x,y,z}) :
    Encodes (diffs B) (pair p (x-y).val ||| pair p (z-y).val ||| pair p (x-z).val) := by
  intro i
  simp only [Nat.testBit_or,Bool.or_eq_true,pair_val hxy,pair_val hyz.symm,pair_val hxz]
  have get (u v : ZMod p) (hu : u ∈ B) (hv : v ∈ B) (hn : u ≠ v) (e : (u-v).val = i) :
      ∃ a ∈ diffs B, a.val = i := ⟨_,mem_diffs.mpr ⟨_,hu,_,hv,hn,rfl⟩,e⟩
  have hx : x ∈ B := by simp [he]
  have hy : y ∈ B := by simp [he]
  have hz : z ∈ B := by simp [he]
  constructor
  · intro h
    exact h.elim (fun h => h.elim
      (fun k => k.elim (get _ _ hx hy hxy) (get _ _ hy hx hxy.symm))
      (fun k => k.elim (get _ _ hz hy hyz.symm) (get _ _ hy hz hyz)))
      (fun k => k.elim (get _ _ hx hz hxz) (get _ _ hz hx hxz.symm))
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨u,hu,v,hv,hn,rfl⟩ := mem_diffs.mp hd
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first | contradiction | simp

end Novak.Enum

namespace Novak.Enum

open OMA.S_arxiv_2001_06995

variable {p m : ℕ} {blocks T U : Finset (Block p)} {B : Block p}

private lemma triple_pair (hb : B.card = 3) {x y : ZMod p} (hx : x ∈ B) (hy : y ∈ B) (hn : x ≠ y) :
    ∃ z, x ≠ z ∧ y ≠ z ∧ B = {x,y,z} := by
  obtain ⟨u,v,hxu,hxv,huv,h⟩ := triple_at hb hx
  rw [h, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with he|he|he
  · exact (hn he.symm).elim
  · subst u; exact ⟨v,hxv,huv,h⟩
  · subst v; exact ⟨u,hxu,huv.symm,by rw [h,Finset.pair_comm u y]⟩

variable [Fact p.Prime]

private lemma choose_row (sys : Complete T)
    (hb : B ∈ T) (h : Encodes (U.biUnion diffs) m) (hu : B ∈ U)
    {x y : ZMod p} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
    (high : (x-y).val = m.log2) :
    ∃ i ∈ choices p m m.log2, Represents B (m.log2,i) ∧
      Encodes (diffs B) (mask p m.log2 i) := by
  obtain ⟨z,hxz,hyz,hB⟩ := triple_pair (sys.three _ hb) hx hy hxy
  have hz : z ∈ B := by simp [hB]
  let d := x-y
  let u := z-y
  let v := x-z
  have hd : d.val = m.log2 := high
  have hu' : u ∈ diffs B := mem_diffs.mpr ⟨_,hz,_,hy,hyz.symm,rfl⟩
  have hv' : v ∈ diffs B := mem_diffs.mpr ⟨_,hx,_,hz,hxz,rfl⟩
  have bit {a} (ha : a ∈ diffs B) : m.testBit a.val = true :=
    (h _).mpr ⟨a,Finset.mem_biUnion.mpr ⟨B,hu,ha⟩,rfl⟩
  have neg {a} (ha : a ∈ diffs B) : m.testBit (p-a.val) = true := by
    have hn : a ≠ 0 := fun e => zero_not_diff _ (e ▸ ha)
    simpa only [ZMod.neg_val, if_neg hn] using bit (neg_diff ha)
  have subu : d.val-u.val = v.val := by
    rw [← ZMod.val_sub (show u.val ≤ d.val by rw [hd]; exact le_top (bit hu'))]
    exact congrArg ZMod.val (show d - u = v by unfold d u v; abel)
  have subv : d.val-v.val = u.val := by
    rw [← ZMod.val_sub (show v.val ≤ d.val by rw [hd]; exact le_top (bit hv'))]
    exact congrArg ZMod.val (show d - v = u by unfold d u v; abel)
  have dy : (y,x) ∈ B.offDiag := Finset.mem_offDiag.mpr ⟨hy,hx,hxy.symm⟩
  have uz : (z,y) ∈ B.offDiag := Finset.mem_offDiag.mpr ⟨hz,hy,hyz.symm⟩
  have vz : (x,z) ∈ B.offDiag := Finset.mem_offDiag.mpr ⟨hx,hz,hxz⟩
  have huv : u.val ≠ v.val := fun e => hxz.symm (congrArg Prod.fst
    (sys.unique B hb uz vz (ZMod.val_injective p e)))
  have un : u.val ≠ p - d.val := by
    rw [← show (-d).val = p-d.val by rw [ZMod.neg_val,if_neg (sub_ne_zero.mpr hxy)]]
    intro he
    have e := ZMod.val_injective p he
    change u = -(x-y) at e
    rw [neg_sub] at e
    exact hyz.symm (congrArg Prod.fst (sys.unique B hb uz dy e))
  have vn : v.val ≠ p - d.val := by
    rw [← show (-d).val = p-d.val by rw [ZMod.neg_val,if_neg (sub_ne_zero.mpr hxy)]]
    intro he
    have e := ZMod.val_injective p he
    change v = -(x-y) at e
    rw [neg_sub] at e
    exact hxy (congrArg Prod.fst (sys.unique B hb vz dy e))
  rw [← hd]
  rcases lt_or_gt_of_ne huv with hlt|hlt
  · refine ⟨u.val,mem_choices d.val_lt (by omega) (bit hu') (by rw [subu]; exact neg hv')
      un (by rw [subu]; exact vn),⟨y,Or.inl ?_⟩,?_⟩
    · simp only [ZMod.natCast_zmod_val,d,u]
      rw [add_sub_cancel,add_sub_cancel,hB,Finset.insert_comm x y]
    · rw [mask,subu]
      exact enc_three hxy hxz hyz hB
  · refine ⟨v.val,mem_choices d.val_lt (by omega) (bit hv') (by rw [subv]; exact neg hu')
      vn (by rw [subv]; exact un),⟨x,Or.inr ?_⟩,?_⟩
    · simp only [ZMod.natCast_zmod_val,d,v]
      rw [sub_sub_cancel,sub_sub_cancel,hB]
    · rw [mask,subv,Nat.or_assoc,Nat.or_comm (pair p v.val),← Nat.or_assoc]
      exact enc_three hxy hxz hyz hB

private lemma pick (sys : Complete T)
    (sub : U ⊆ T) (h : Encodes (U.biUnion diffs) m) (hne : 0 < U.card) :
    ∃ A ∈ U, ∃ i ∈ choices p m m.log2, Represents A (m.log2,i) ∧
      Encodes ((U.erase A).biUnion diffs) (m ^^^ mask p m.log2 i) := by
  obtain ⟨C,hc⟩ := Finset.card_pos.mp hne
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (diffs C).card by
    rw [sys.six (sub hc)]; decide)
  have hm : m ≠ 0 := by
    have hh := (h _).mpr ⟨a,Finset.mem_biUnion.mpr ⟨C,hc,ha⟩,rfl⟩
    intro he
    simp [he] at hh
  obtain ⟨d,hd,top⟩ := (h _).mp (Nat.testBit_log2 hm)
  obtain ⟨A,ha,hA⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_diffs.mp hA
  obtain ⟨i,hi,rep,hw⟩ := choose_row sys (sub ha) h ha hx hy hn top
  exact ⟨A,ha,i,hi,rep,enc_erase sys sub h ha hw⟩

end Novak.Enum

namespace Novak.Enum

open OMA.S_arxiv_2001_06995

variable {p m d y : ℕ} {T U blocks : Finset (Block p)} {B : Block p} {rs : List Row}

private def Extends (T U : Finset (Block p)) (rs : List Row) : Prop :=
  ∀ w, ∃ f : Block p → ZMod p, ∀ u : ZMod p, (fill p rs w).testBit u.val = true →
    ∃ A ∈ T, A ∉ U ∧ Hits A (f A) u

private lemma empty_extends (T : Finset (Block p)) : Extends T T [] := by
  intro w
  exact ⟨fun _ => 0,fun u h => by simp [fill] at h⟩

variable [Fact p.Prime]

private lemma pair_hit {u : ZMod p} {a : ℕ} (ha : a < p) (h : (pair p a).testBit u.val = true) :
    (a : ZMod p) = u ∨ -(a : ZMod p) = u := by
  rcases (pair_spec _ _ _).mp h with e|e
  · exact Or.inl (by rw [e,ZMod.natCast_zmod_val])
  · right
    have hun := congrArg (Nat.cast : ℕ → ZMod p) e
    rw [Nat.cast_sub ha.le,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val] at hun
    exact hun

private lemma row_hit (rep : Represents B (d,y)) (a : ℕ) (ha : a < p) :
    ∃ b, ∀ u : ZMod p,
      (pair p a ||| pair p ((d+a)%p) ||| pair p ((y+a)%p)).testBit u.val = true → Hits B b u := by
  have hp := NeZero.pos p
  have ha' (z : ℕ) (u : ZMod p) (h : (pair p ((z+a)%p)).testBit u.val = true) :
      (z : ZMod p) + a = u ∨ -((z : ZMod p) + a) = u := by
    have h' := pair_hit (Nat.mod_lt _ hp) h
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val,Nat.cast_add] at h'
    exact h'
  obtain ⟨c,hc|hc⟩ := rep
  · refine ⟨(a : ZMod p)-c,?_⟩
    intro u hu
    simp only [Nat.testBit_or,Bool.or_eq_true] at hu
    simp only at hc
    rcases hu with (h|h)|h
    · refine ⟨c,by simp [hc],?_⟩
      rw [add_sub_cancel]
      exact pair_hit ha h
    · refine ⟨c+d,by simp [hc],?_⟩
      rw [show c+d+((a : ZMod p)-c) = d+a by abel]
      exact ha' d _ h
    · refine ⟨c+y,by simp [hc],?_⟩
      rw [show c+y+((a : ZMod p)-c) = y+a by abel]
      exact ha' y _ h
  · refine ⟨-(a : ZMod p)-c,?_⟩
    intro u hu
    simp only [Nat.testBit_or,Bool.or_eq_true] at hu
    simp only at hc
    rcases hu with (h|h)|h
    · refine ⟨c,by simp [hc],?_⟩
      rw [add_sub_cancel,neg_neg,or_comm]
      exact pair_hit ha h
    · refine ⟨c-d,by simp [hc],?_⟩
      rw [show c-d+(-(a : ZMod p)-c) = -((d : ZMod p)+a) by abel,neg_neg,or_comm]
      exact ha' d _ h
    · refine ⟨c-y,by simp [hc],?_⟩
      rw [show c-y+(-(a : ZMod p)-c) = -((y : ZMod p)+a) by abel,neg_neg,or_comm]
      exact ha' y _ h

private lemma Extends.step (ex : Extends T U rs) (sub : U ⊆ T) (hb : B ∈ U)
    (rep : Represents B (d,y)) : Extends T (U.erase B) ((d,y)::rs) := by
  intro w
  obtain ⟨f,hf⟩ := ex (w/p)
  obtain ⟨b,hb'⟩ := row_hit rep (w%p) (Nat.mod_lt _ (NeZero.pos p))
  refine ⟨fun C => if C = B then b else f C,?_⟩
  intro u hu
  rw [fill,Nat.testBit_or,Bool.or_eq_true] at hu
  rcases hu with h|h
  · exact ⟨B,sub hb,Finset.notMem_erase _ _,by simpa using hb' u h⟩
  · obtain ⟨C,hc,hout,hit⟩ := hf u h
    have hne : C ≠ B := by rintro rfl; contradiction
    exact ⟨C,hc,fun he => hout (Finset.mem_erase.mp he).2,by simpa only [if_neg hne] using hit⟩

private lemma sound (sys : Complete T) {n : ℕ} {ws vs : List ℕ}
    (sub : U ⊆ T) (sz : U.card = n) (h : Encodes (U.biUnion diffs) m)
    (ex : Extends T U rs) (ok : search p n m rs ws = some vs) :
    ∃ f, Covers T f := by
  induction n generalizing U m rs ws vs with
  | zero =>
    cases ws with
    | nil => simp [search] at ok
    | cons w ws =>
      have hw : fill p rs w = full p := by
        by_contra hn
        simp [search,hn] at ok
      obtain ⟨f,hf⟩ := ex w
      refine ⟨f,?_⟩
      intro u hu
      obtain ⟨A,ha,_,hit⟩ := hf u (by rw [hw,full_spec (NeZero.pos p)]
                                      exact ⟨u.val_lt,(ZMod.val_pos.mpr hu).ne'⟩)
      exact ⟨A,ha,hit⟩
  | succ n ih =>
    obtain ⟨A,ha,i,hi,rep,hw⟩ := pick sys sub h (by omega)
    rw [search] at ok
    obtain ⟨us,vs',e⟩ := checkAll_mem ok hi
    exact ih (Finset.Subset.trans (Finset.erase_subset _ _) sub)
      (by rw [Finset.card_erase_of_mem ha,sz,Nat.add_sub_cancel]) hw (ex.step sub ha rep) e

end Novak.Enum

-- For the multiplicative construction the exponent is (p-1)/3.
-- At most three shifts meet zero. Each pair rules out at most k-1
-- further shifts by equality of kth powers. Since 3*k < p, a shift
-- with three distinct nonzero kth powers exists.
namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks T : Finset (Block p)} {B C : Block p}

private def affine (A : Block p) (r a : ZMod p) := A.image fun x => r*x + a

private def Cubic (T : Finset (Block p)) : Prop :=
  ∃ A : Block p, A.card = 3 ∧ ∀ B ∈ T, ∃ r a : ZMod p,
    r^(2*T.card) = 1 ∧ B = affine A r a

private def Rainbow (A : Block p) (k : ℕ) (t : ZMod p) : Prop :=
  (∀ x ∈ A, x+t ≠ 0) ∧ Set.InjOn (fun x => (x+t)^k) (A : Set (ZMod p))

variable [Fact p.Prime]

private lemma rainbow_translate {k : ℕ} (hk : 0 < k) (hs : 3*k < p)
    (hb : B.card = 3) : ∃ t, Rainbow B k t := by
  let roots := Polynomial.nthRootsFinset k (1 : ZMod p)
  have h1 : (1 : ZMod p) ∈ roots := Polynomial.one_mem_nthRootsFinset hk
  have hroot : roots.card ≤ k := by
    unfold roots
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  let bad (x y : ZMod p) := (roots.erase 1).image (fun r => (r*y-x)/(1-r))
  have cost (x y : ZMod p) : (bad x y).card ≤ k - 1 := by
    calc
      _ ≤ (roots.erase 1).card := Finset.card_image_le
      _ ≤ k-1 := by rw [Finset.card_erase_of_mem h1]; omega
  let zero := B.image fun x => -x
  obtain ⟨x,y,z,hxy,hxz,hyz,hB⟩ := Finset.card_eq_three.mp hb
  let avoid := zero ∪ (bad x y ∪ (bad y z ∪ bad z x))
  have hcard : avoid.card < (Finset.univ : Block p).card := by
    rw [Finset.card_univ, ZMod.card]
    have hz : zero.card ≤ 3 := Finset.card_image_le.trans_eq hb
    have h := Finset.card_union_le zero (bad x y ∪ (bad y z ∪ bad z x))
    have h' := Finset.card_union_le (bad x y) (bad y z ∪ bad z x)
    have h'' := Finset.card_union_le (bad y z) (bad z x)
    unfold avoid
    have := cost x y
    have := cost y z
    have := cost z x
    omega
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have nz (u) (hu : u ∈ B) : u+t ≠ 0 := by
    intro e
    exact ht (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hu,by linear_combination -e⟩))
  have sep (u v) (hv : v ∈ B) (hne : u ≠ v) (out : t ∉ bad u v) :
      (u+t)^k ≠ (v+t)^k := by
    intro eq
    let r := (u+t)/(v+t)
    have hr : r ∈ roots := (Polynomial.mem_nthRootsFinset hk _).mpr (by
      rw [div_pow, eq, div_self (pow_ne_zero k (nz v hv))])
    have hr1 : r ≠ 1 := fun h => hne (add_right_cancel ((div_eq_one_iff_eq (nz v hv)).mp h))
    have e : r*(v+t) = u+t := div_mul_cancel₀ _ (nz v hv)
    apply out
    refine Finset.mem_image.mpr ⟨r,Finset.mem_erase.mpr ⟨hr1,hr⟩,?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr hr1.symm)]
    linear_combination e
  have hxy' := sep x y (by simp [hB]) hxy (fun h => ht (Finset.mem_union_right _
    (Finset.mem_union_left _ h)))
  have hyz' := sep y z (by simp [hB]) hyz (fun h => ht (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_union_left _ h))))
  have hzx' := sep z x (by simp [hB]) hxz.symm (fun h => ht (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_union_right _ h))))
  refine ⟨t,nz,?_⟩
  intro u hu v hv he
  simp only [Finset.mem_coe, hB, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first
    | rfl
    | contradiction
    | exact (hxy' he.symm).elim
    | exact (hyz' he.symm).elim
    | exact (hzx' he.symm).elim

private lemma affine_diff {x y r a : ZMod p} (hx : x ∈ B) (hy : y ∈ B) (hn : x ≠ y)
    (hr : r ≠ 0) : r*(x-y) ∈ diffs (affine B r a) := by
  refine mem_diffs.mpr ⟨r*x+a, Finset.mem_image.mpr ⟨x,hx,rfl⟩,
    r*y+a,Finset.mem_image.mpr ⟨y,hy,rfl⟩,?_,by ring⟩
  exact fun h => hn (mul_left_cancel₀ hr (add_right_cancel h))

private lemma Transversal.dilates (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (hc : Cubic T) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  obtain ⟨A,ha,hA⟩ := hc
  have size := trv.size hp sts
  have pos : 0 < 2*T.card := by omega
  obtain ⟨t,nz,sep⟩ := rainbow_translate pos (by omega : 3*(2*T.card) < p) ha
  choose! r a hr eq using hA
  have nr (B) (hb : B ∈ T) : r B ≠ 0 := by
    intro h
    have e := hr B hb
    rw [h,zero_pow pos.ne'] at e
    exact zero_ne_one e
  obtain ⟨u,v,w,huv,_,_,hu⟩ := Finset.card_eq_three.mp ha
  have diff (B) (hb : B ∈ T) : r B * (u-v) ∈ diffs B := by
    have h := affine_diff (a := a B) (B := A) (by simp [hu]) (by simp [hu]) huv (nr _ hb)
    rw [← eq _ hb] at h
    exact h
  let f := fun B => r B * t - a B
  have lift (B) (hb : B ∈ T) (x) (hx : x ∈ B) :
      ∃ u ∈ A, x + f B = r B * (u+t) := by
    rw [eq _ hb] at hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨s,hs,by unfold f; ring⟩
  apply trv.pack sts (f := f)
  intro B hb C hc x hx y hy
  obtain ⟨i,hi,ex⟩ := lift _ hb _ hx
  obtain ⟨j,hj,ey⟩ := lift _ hc _ hy
  rw [ex,ey]
  constructor
  · intro he
    have e := congrArg (fun z : ZMod p => z^(2*T.card)) he
    simp only [mul_pow,hr B hb,hr C hc,one_mul] at e
    have hij := sep hi hj e
    subst j
    have er := mul_right_cancel₀ (nz i hi) he
    by_contra hn
    exact Finset.disjoint_left.mp (trv.disjoint sts hb hc hn) (diff B hb)
      (by rw [er]; exact diff C hc)
  · intro he
    have e : (r B * (i+t))^(2*T.card) = (r C * (j+t))^(2*T.card) := by
      simp only [← he,pow_mul,neg_sq]
    rw [mul_pow,mul_pow,hr B hb,hr C hc,one_mul,one_mul] at e
    have hij := sep hi hj e
    subst j
    rw [← neg_mul] at he
    have er := mul_right_cancel₀ (nz i hi) he
    by_cases hn : B = C
    · subst C
      exact mul_ne_zero (two_ne hp) (nr B hb) (by linear_combination -er)
    · exact Finset.disjoint_left.mp (trv.disjoint sts hb hc hn) (neg_diff (diff B hb))
        (by rw [← neg_mul,er]; exact diff C hc)

end Novak

-- For order 19 the two moment identities force either vanishing
-- energies or three nonzero energies with the same cube. In the
-- latter case the classification of one field parameter suffices.
namespace Novak

variable {p : ℕ}
private def normEnergy (t : ZMod p) : ZMod p := 2*(1+t^2+(1-t)^2)

private def shape (k : ZMod p) (A : Finset (ZMod p)) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ u + (v-u)*k ∈ A

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma classify19 : ∀ t : ZMod 19, t ≠ 0 → t ≠ 1 → t ≠ -1 → t ≠ 2 → 2*t ≠ 1 →
    normEnergy t ≠ 0 →
    shape (if (normEnergy t)^9 = 1 then 3 else 4) {0,1,t} := by
  unfold shape normEnergy
  decide

open OMA.S_arxiv_2001_06995

variable {blocks T : Finset (Block p)} {B : Block p} {k : ZMod p}

private lemma shape_affine (hs : shape k B) {r : ZMod p} [Fact p.Prime] (hr : r ≠ 0)
    (a : ZMod p) : shape k (affine B r a) := by
  obtain ⟨u,hu,v,hv,hne,hk⟩ := hs
  refine ⟨r*u+a,Finset.mem_image.mpr ⟨u,hu,rfl⟩,r*v+a,Finset.mem_image.mpr ⟨v,hv,rfl⟩,
      fun h => hne (mul_left_cancel₀ hr (add_right_cancel h)),?_⟩
  exact Finset.mem_image.mpr ⟨_,hk,by ring⟩

private lemma affine_tuple (t r a : ZMod p) :
    affine ({0,1,t} : Block p) r a = {a,r+a,r*t+a} := by
  simp [affine]

private lemma realize_shape [Fact p.Prime] (hs : shape k B) (h : B.card = 3)
    (h0 : k ≠ 0) (h1 : k ≠ 1) :
    ∃ r a : ZMod p, r ≠ 0 ∧ B = affine {0,1,k} r a := by
  obtain ⟨u,hu,v,hv,hne,hw⟩ := hs
  let r := v-u
  have hr : r ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨r,u,hr,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · rw [affine_tuple]
    have hru : r+u = v := sub_add_cancel _ _
    rw [hru,add_comm (r*k)]
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> assumption
  · rw [affine, Finset.card_image_of_injOn, h]
    · simp [h0.symm,h1.symm]
    · intro x _ y _ he
      exact mul_left_cancel₀ hr (add_right_cancel he)

variable [Fact p.Prime]

private lemma energy_affine (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) {r a t : ZMod p} (hr : r ≠ 0) (ht : t ≠ 0) (ht' : t ≠ 1)
    (he : B = affine {0,1,t} r a) :
    energy B = r^2 * normEnergy t := by
  have e1 : a ≠ r + a := by
    intro h
    exact hr (by linear_combination -h)
  have e2 : a ≠ r*t + a := by
    intro h
    exact mul_ne_zero hr ht (by linear_combination -h)
  have e3 : r+a ≠ r*t + a := by
    intro h
    exact ht' (mul_left_cancel₀ hr (by linear_combination -h))
  rw [energy, sum_diffs hp sts hb 2 (by decide), he, affine_tuple]
  simp [e1,e2,e3,normEnergy]
  ring

private lemma cube_eq_of_three {a b c : ZMod p} (h : a+b+c=0) (g : a^2+b^2+c^2=0)
    (h2 : (2 : ZMod p) ≠ 0) : a^3 = b^3 ∧ a^3 = c^3 := by
  constructor
  · apply mul_left_cancel₀ h2
    linear_combination (a-b)*g + (a-b)*(a+b-c)*h
  · apply mul_left_cancel₀ h2
    linear_combination (a-c)*g + (a-c)*(a+c-b)*h

private lemma Transversal.three_energies (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (h3 : (exceptional T).card = 3) :
    ∃ q : ZMod p, q ≠ 0 ∧ ∀ A ∈ exceptional T, (energy A)^3 = q := by
  obtain ⟨a,b,c,hab,hac,hbc,e⟩ := Finset.card_eq_three.mp h3
  have h0 : energy a ≠ 0 := (Finset.mem_filter.mp (show a ∈ exceptional T by simp [e])).2
  obtain ⟨h,g⟩ := trv.energies hp sts
  simp only [e,Finset.sum_insert (show a ∉ ({b,c} : Finset (Block p)) by simp [hab,hac]),
    Finset.sum_insert (show b ∉ ({c} : Finset (Block p)) by simp [hbc]),
    Finset.sum_singleton,← add_assoc] at h g
  obtain ⟨h1,h2⟩ := cube_eq_of_three h g (two_ne hp)
  refine ⟨energy a ^ 3, pow_ne_zero _ h0,?_⟩
  intro A hA
  simp only [e, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl|rfl|rfl
  · rfl
  · exact h1.symm
  · exact h2.symm

private lemma one_shape (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    {q : ZMod p} (hq : q ≠ 0) (h0 : k ≠ 0) (h1 : k ≠ 1) (ht : T.card = 3)
    (all : ∀ A ∈ T, A ∈ blocks ∧ shape k A ∧ (energy A)^3 = q) : Cubic T := by
  have every (A) (ha : A ∈ T) :
      ∃ r a, r ≠ 0 ∧ A = affine {0,1,k} r a ∧ r^6 * (normEnergy k)^3 = q := by
    obtain ⟨hA,hs,he⟩ := all A ha
    obtain ⟨r,a,hr,eq⟩ := realize_shape hs (sts.1 A hA) h0 h1
    refine ⟨r,a,hr,eq,?_⟩
    rw [energy_affine hp sts hA hr h0 h1 eq, mul_pow, ← pow_mul] at he
    exact he
  obtain ⟨A,ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨r,a,hr,hA,er⟩ := every _ ha
  have hk : (normEnergy k)^3 ≠ 0 := by
    intro h
    rw [h,mul_zero] at er
    exact hq er.symm
  refine ⟨A,sts.1 _ (all _ ha).1,?_⟩
  intro B hb
  obtain ⟨s,b,_,hB,es⟩ := every _ hb
  have he := mul_right_cancel₀ hk (es.trans er.symm)
  refine ⟨s/r,b - (s/r)*a,?_,?_⟩
  · rw [ht,show 2*3 = 6 by decide,div_pow,he,div_self (pow_ne_zero _ hr)]
  · rw [hA,hB,affine,affine,affine,Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp only [Function.comp_apply]
    field_simp
    ring

end Novak

namespace Novak

open OMA.S_arxiv_2001_06995

private lemma parameter {p : ℕ} [Fact p.Prime] {blocks : Finset (Block p)} {B : Block p}
    (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks) (hb : B ∈ blocks)
    (hen : energy B ≠ 0) :
    ∃ r a t : ZMod p, r ≠ 0 ∧ B = affine {0,1,t} r a ∧
      t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ t ≠ 2 ∧ 2*t ≠ 1 ∧ normEnergy t ≠ 0 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hB⟩ := Finset.card_eq_three.mp (sts.1 B hb)
  let r := y-x
  let t := (z-x)/r
  have hr : r ≠ 0 := sub_ne_zero.mpr hxy.symm
  have rt : r*t = z-x := mul_div_cancel₀ _ hr
  have r0 : r+x = y := sub_add_cancel y x
  have ht : t ≠ 0 := by
    intro e
    rw [e,mul_zero] at rt
    exact hxz (sub_eq_zero.mp rt.symm).symm
  have ht' : t ≠ 1 := by
    intro e
    rw [e,mul_one] at rt
    exact hyz (sub_left_inj.mp rt)
  have eq : B = affine {0,1,t} r x := by
    rw [affine_tuple,rt,r0,sub_add_cancel,hB]
  have en := energy_affine hp sts hb hr ht ht' eq
  have hn : normEnergy t ≠ 0 := by
    intro e
    exact hen (by rw [en,e,mul_zero])
  have hneg : t ≠ -1 := by
    intro e
    apply mark_ne hp sts hb (show x ∈ B by simp [hB])
    rw [e] at rt
    simp [mark,hB,hxy,hxz,hyz]
    linear_combination rt + r0
  have ht2 : t ≠ 2 := by
    intro e
    apply mark_ne hp sts hb (show y ∈ B by simp [hB])
    rw [e] at rt
    simp [mark,hB,hxy,hxz,hyz]
    linear_combination rt - 2*r0
  have hhalf : 2*t ≠ 1 := by
    intro e
    apply mark_ne hp sts hb (show z ∈ B by simp [hB])
    simp [mark,hB,hxy,hxz,hyz]
    linear_combination r*e - 2*rt + r0
  exact ⟨r,x,t,hr,eq,ht,ht',hneg,ht2,hhalf,hn⟩

end Novak

namespace Novak

open OMA.S_arxiv_2001_06995

private lemma shape19 {blocks : Finset (Block 19)} {B : Block 19}
    (sts : IsCyclicSteinerTripleSystem blocks) (hb : B ∈ blocks) (hen : energy B ≠ 0) :
    shape (if energy B ^ 9 = 1 then 3 else 4) B := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨r,x,t,hr,eq,ht,ht',hneg,ht2,hhalf,hn⟩ := parameter (by decide) sts hb hen
  have en := energy_affine (by decide) sts hb hr ht ht' eq
  have e9 : energy B ^ 9 = normEnergy t ^ 9 := by
    have h18 : r^18 = 1 := ZMod.pow_card_sub_one_eq_one hr
    rw [en,mul_pow,← pow_mul,show 2*9 = 18 by decide,h18,one_mul]
  rw [e9,eq]
  exact shape_affine (classify19 t ht ht' hneg ht2 hhalf hn) hr x

private lemma order19 {blocks T : Finset (Block 19)} (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hp : 13 ≤ 19 := by decide
  have ht : T.card = 3 := by have := trv.size hp sts; omega
  by_cases h : (exceptional T).card < 3
  · exact trv.centre_few hp sts h
  have he : exceptional T = T :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  obtain ⟨q,hq,hall⟩ := trv.three_energies hp sts (by rw [he,ht])
  let k : ZMod 19 := if q^3 = 1 then 3 else 4
  apply trv.dilates hp sts
  apply one_shape (q := q) (k := k) hp sts hq (by unfold k; split <;> decide)
    (by unfold k; split <;> decide) ht
  intro A ha
  have hA : A ∈ exceptional T := by rw [he]; exact ha
  have ea := hall A hA
  have e9 : energy A ^ 9 = q ^ 3 := by rw [← ea,← pow_mul]
  have hs := shape19 sts (trv.1 ha) (Finset.mem_filter.mp hA).2
  rw [e9] at hs
  exact ⟨trv.1 ha,hs,ea⟩

end Novak

-- For each nonzero-energy affine shape, start with one normalized
-- block and check every remaining partition by the preceding search.
namespace Novak.Enum

open OMA.S_arxiv_2001_06995

variable {p n i : ℕ} {T blocks : Finset (Block p)} {B : Block p} [Fact p.Prime]

private lemma start_mask (hi : 0 < i) (hi' : i < p-1)
    (a : ZMod p) (he : B = {a,a+(↑(p-1) : ZMod p),a+i}) :
    Encodes (diffs B) (mask p (p-1) i) := by
  let d : ZMod p := ↑(p-1)
  have hd : d.val = p-1 := by
    unfold d
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hei : (i : ZMod p).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hne : d ≠ 0 := fun h => by rw [h,ZMod.val_zero] at hd; omega
  have hie : (i : ZMod p) ≠ 0 := fun h => by rw [h,ZMod.val_zero] at hei; omega
  have hdi : d ≠ (i : ZMod p) := fun h => by rw [h,hei] at hd; omega
  have e : B = {a+d,a,a+i} := by rw [he,Finset.insert_comm]
  have hx : a+d ≠ a := fun h => hne (add_left_cancel (h.trans (add_zero a).symm))
  have hxz : a+d ≠ a+i := fun h => hdi (add_left_cancel h)
  have hyz : a ≠ a+i := fun h => hie (add_left_cancel (h.symm.trans (add_zero a).symm))
  have h := enc_three hx hxz hyz e
  rw [add_sub_cancel_left,add_sub_cancel_left,add_sub_add_left_eq_sub,
    ZMod.val_sub (by omega : (i : ZMod p).val ≤ d.val), hd, hei] at h
  exact h

private lemma start_search (sys : Complete T) (hcard : T.card = n+1)
    (hb : B ∈ T) (hi : 0 < i) (hi' : i < p-1) (a : ZMod p)
    (he : B = {a,a+(↑(p-1) : ZMod p),a+i}) {ws vs : List ℕ}
    (ok : search p n (full p ^^^ mask p (p-1) i) [(p-1,i)] ws = some vs) :
    ∃ f, Covers T f := by
  have step := enc_erase sys (Finset.Subset.refl _) (enc_full sys) hb (start_mask hi hi' a he)
  have rep : Represents B (p-1,i) := ⟨a,Or.inl he⟩
  exact sound sys (Finset.erase_subset B T) (by rw [Finset.card_erase_of_mem hb,hcard,Nat.add_sub_cancel])
      step ((empty_extends T).step (Finset.Subset.refl _) hb rep) ok

private lemma normalized (trv : Transversal blocks T) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (hcard : T.card = n+1)
    (hb : B ∈ T) (hi : 0 < i) (hi' : i < p-1) (sh : shape (-(i : ZMod p)) B)
    {ws vs : List ℕ}
    (ok : search p n (full p ^^^ mask p (p-1) i) [(p-1,i)] ws = some vs) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  have hi0 : (i : ZMod p).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have h0 : -(i : ZMod p) ≠ 0 := by
    intro h
    rw [neg_eq_zero.mp h,ZMod.val_zero] at hi0
    omega
  have hp1 : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,Nat.cast_one,zero_sub]
  have h1 : -(i : ZMod p) ≠ 1 := by
    intro h
    have e : (i : ZMod p) = ((p-1 : ℕ) : ZMod p) := by rw [hp1,← h,neg_neg]
    rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at hi0
    omega
  obtain ⟨r,a,hr,he⟩ := realize_shape sh (sts.1 _ (trv.1 hb)) h0 h1
  let s := -r⁻¹
  have hs : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hr)
  have hsr : s*r = -1 := by rw [show s = -r⁻¹ from rfl,neg_mul,inv_mul_cancel₀ hr]
  have hB : scale s B = {s*a,s*a+(↑(p-1) : ZMod p),s*a+i} := by
    rw [he,affine_tuple,scale,Finset.image_insert,Finset.image_insert,Finset.image_singleton,
      mul_add,hsr,mul_add,← mul_assoc,hsr,hp1]
    ring_nf
  have sz : (T.image (scale s)).card = n+1 := by
    rw [Finset.card_image_of_injective _ (scale_inj hs),hcard]
  obtain ⟨g,hg⟩ := start_search ((trv.complete hp sts).scale hs) sz
      (Finset.mem_image.mpr ⟨_,hb,rfl⟩) hi hi' _ hB ok
  obtain ⟨f,hf⟩ := unscale_cover hs hg
  exact trv.pack_cover hp sts hf

end Novak.Enum

namespace Novak.Enum

open OMA.S_arxiv_2001_06995

private def word31x2 : List ℕ := [
  5115807,10393929,13820452,11954345]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch31x2 : search 31 4 (full 31 ^^^ mask 31 30 2)
    [(30,2)] word31x2 = some [] := by
  decide +kernel

private def word31x3 : List ℕ := [
  14660428,21758064,21704310,8539509,16858886]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch31x3 : search 31 4 (full 31 ^^^ mask 31 30 3)
    [(30,3)] word31x3 = some [] := by
  decide +kernel

private def word31x4 : List ℕ := [
  5973639,14534073,12791035,6038987]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch31x4 : search 31 4 (full 31 ^^^ mask 31 30 4)
    [(30,4)] word31x4 = some [] := by
  decide +kernel

private def word31x11 : List ℕ := [
  7528134,3224466,26131947,13815833,25424310]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch31x11 : search 31 4 (full 31 ^^^ mask 31 30 11)
    [(30,11)] word31x11 = some [] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma types31 : ∀ t : ZMod 31, t ≠ 0 → t ≠ 1 → t ≠ -1 → t ≠ 2 → 2*t ≠ 1 →
    normEnergy t ≠ 0 → ∃ i ∈ ([2,3,4,11] : List ℕ), shape (-(i : ZMod 31)) {0,1,t} := by
  unfold shape normEnergy
  decide +kernel

private lemma order31 {blocks T : Finset (Block 31)} (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hp : 13 ≤ 31 := by decide
  have hc : T.card = 4+1 := by have := trv.size hp sts; omega
  by_cases hz : ∀ B ∈ T, energy B = 0
  · exact trv.centre hp sts (fun A ha C hc hne =>
      (hne ((hz A ha).trans (hz C hc).symm)).elim)
  push Not at hz
  obtain ⟨B,hb,hne⟩ := hz
  obtain ⟨r,a,t,hr,e,ht,ht1,htn,ht2,hh,hn⟩ := parameter hp sts (trv.1 hb) hne
  obtain ⟨i,hi,sh⟩ := types31 t ht ht1 htn ht2 hh hn
  have hv : shape (-(i : ZMod 31)) B := by rw [e]; exact shape_affine sh hr a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch31x2
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch31x3
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch31x4
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch31x11

end Novak.Enum

namespace Novak.Enum

open OMA.S_arxiv_2001_06995

private def word37x2 : List ℕ := [
  459791379,375525285,1884779076,1884172609,2240756298,2187930399,1814724608,1142974068,
  1661760762,516523849,778903577,1106376628,1236442987,1235544479,2042089460,1446312981,
  2121673870,671925810,1680882399,1884472457,313717377,1231976902,383153205,661822701,
  1919370968,595024973,590923449]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch37x2 : search 37 5 (full 37 ^^^ mask 37 36 2)
    [(36,2)] word37x2 = some [] := by
  decide +kernel

private def word37x3 : List ℕ := [
  1098428251,1880458512,1266640056,390982960,1302076510,1978090153,1765971743,444355904,
  1033203800,2056939040,669660189,829303682,1699747737,1974985261,848332412,1260968178,
  2253620532,370051727,2115211857,1606532564,242395326,578257498]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch37x3 : search 37 5 (full 37 ^^^ mask 37 36 3)
    [(36,3)] word37x3 = some [] := by
  decide +kernel

private def word37x4 : List ℕ := [
  1064973924,2110928256,565264282,1917632671,1810917493,1835296571,1937128896,770767647,
  495466076,1906640637,521713654,1300303766,1518660524,1796389554,1904758262,1176600926,
  1612085561,1588813819,1777183927,1404064272,516318425,1125928760,981741462,843083111,
  1515044995,1519457541,1818809667,390773207,1822599096,2047299911,1394800286]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch37x4 : search 37 5 (full 37 ^^^ mask 37 36 4)
    [(36,4)] word37x4 = some [] := by
  decide +kernel

private def word37x5 : List ℕ := [
  324762469,1573026289,1197951776,1240252507,270720380,2112933989,1448354197,778954267,
  463903559,1701456249,1561931876,1103015696,1244759847,1513840275,2034405263,1741969362,
  1981885058,2043912968,1307088419,923897179,1189730154,1634562839,1821208266,918605957,
  1300384463,1229896133,1772559482]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch37x5 : search 37 5 (full 37 ^^^ mask 37 36 5)
    [(36,5)] word37x5 = some [] := by
  decide +kernel

private def word37x7 : List ℕ := [
  672692524,775830394,307035510,438935737,2306413575,890609907,400177941,220406781,
  1439726722,2319004675,1717114871,524195947,1240572816,454074102,1511313138,1721463037,
  1312635607,1027991758,1861580631,1818623520,580865665,958859145,1245064727,1452952853,
  523689121,293655274,2324456995,778640803,1858332734,308869933]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch37x7 : search 37 5 (full 37 ^^^ mask 37 36 7)
    [(36,7)] word37x7 = some [] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma types37 : ∀ t : ZMod 37, t ≠ 0 → t ≠ 1 → t ≠ -1 → t ≠ 2 → 2*t ≠ 1 →
    normEnergy t ≠ 0 → ∃ i ∈ ([2,3,4,5,7] : List ℕ), shape (-(i : ZMod 37)) {0,1,t} := by
  unfold shape normEnergy
  decide +kernel

private lemma order37 {blocks T : Finset (Block 37)} (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hp : 13 ≤ 37 := by decide
  have hc : T.card = 5+1 := by have := trv.size hp sts; omega
  by_cases hz : ∀ B ∈ T, energy B = 0
  · exact trv.centre hp sts (fun A ha C hc hne =>
      (hne ((hz A ha).trans (hz C hc).symm)).elim)
  push Not at hz
  obtain ⟨B,hb,hne⟩ := hz
  obtain ⟨r,a,t,hr,e,ht,ht1,htn,ht2,hh,hn⟩ := parameter hp sts (trv.1 hb) hne
  obtain ⟨i,hi,sh⟩ := types37 t ht ht1 htn ht2 hh hn
  have hv : shape (-(i : ZMod 37)) B := by rw [e]; exact shape_affine sh hr a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch37x2
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch37x3
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch37x4
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch37x5
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch37x7

end Novak.Enum

namespace Novak.Enum

open OMA.S_arxiv_2001_06995

private def word43x2 : List ℕ := [
  115146256905,119108730512,197226035055,54791555762,27884967360,119715895844,29908584641,238968356392,
  169970085026,224401118983,119064918414,36233213024,227205586422,35666080391,251741714383,127780821517,
  163712414480,167867733197,108769910143,146840154503,130963642043,112704552602,128963382749,156960772533,
  47542665900,157484847503,131032006969,59922843243,56692422190,208251616637,66183109785,186584202587,
  224693116761,125798863668,112858999529,125876726907,131462541115,159323702040,147192845706,156908105574,
  199824055710,28722491819,85153990309,72810408417,165566722959,132371923734,147624692599,122355154789,
  60186948899,182821346891,119396351707,161244513545,193055090396,73279544050,54302702350,128098426096,
  180951432852,113006738370,162873292055,96268368138,186940826441,150604629751,40213692150,40359800130,
  121686504574,77057652104,197208615626,98617959045,34490484299,172407375852,172407686484,167918950497,
  126165311431,102236690523,165416402957,153814885739,90212678654,119482683323,230266857042,242360415305,
  53149612372,150742971931,125175173737,156914939521,243697334755,83419637597,159771026955,169328543086,
  157078250554,184434882288,93871694338,157079520817,34596326649,74745686455,40219625591,29301071654,
  223820640225,27102632842,40970075523,199704495629,172288270668,112869908629,148315782235,33433858457,
  150712298870,176462854116,71399993109,40946681975,39916511625,102875481237,131782366300,157570805793,
  27557740155,73870771045,35045213883,67402700940,61086189667,102790329240,33742164415,237317317771,
  119359464114,208387730643,206479148467,29071690261,83720255413,35034959329,59875693743,237813106782,
  229878369586,151182595718,218527458045,35468592356,127565353849,34951153404,28729089051,22395326694,
  130971509581,131272883681,156537458732,41669703841,248828635222,242195846909,35036542116,54062264023,
  218319199671,47131296682,121607870302,92154581659,224552659325,159536052294,80346046703,40049924371,
  225316978606,121423121963,224077383120,28742847460,230611523585,112201210383,40699496561,128017184777,
  125232514925,54284010809,236027937960,125175600899,169482069254,60657325254,242952914412,128461053868,
  205987297869,231298048083]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch43x2 : search 43 6 (full 43 ^^^ mask 43 42 2)
    [(42,2)] word43x2 = some [] := by
  decide +kernel

private def word43x3 : List ℕ := [
  41966873272,67211214802,215707442709,150084592954,176301502937,44001594271,227061197625,201943904583,
  232340462468,125433332966,218985595826,134116943327,126120713508,122741194513,138373339435,118737908015,
  215721755818,48398508832,91481064919,78681329137,97751190329,208391885346,66092919349,203116398010,
  157721804249,134177226231,148173882579,125737012769,34606869647,124919301764,230305020359,186453291366,
  180658370050,96091879239,153073741867,66326190995,114861803090,38589482519,151182259243,165284658009,
  205585641405,87704737581,108390558252,157508703301,47833892774,92155058701,147282292973,192513564521,
  172096497892,95881845782,106774171654,33584729461,34479582595,217941988793,137637777651,102142583819,
  180121364980,163680681942,147122304507,65793560616,161315746227,72570380568,150489834586,102406373253,
  125004170821,119563283082,182222977209,46241090128,109183690457,165430618069,151321559162,104217894023,
  52665091124,151180042378,180273068034,150647981405,119710228659,180485148334,150712535542,54759767754,
  150678795033,98185586993,211184513208,135070938532,212620522460,102794526427,180643426475,85741469381,
  178507452387,135387679628,60668434046,52699802401,85550637789,163826198371,76767068682,187169915692,
  218656612544,184226818059,199737503977,190466274063,229550375218,163956846733,52710382422,136749808344,
  61376164639,85918675692,223225530330,160069133829,167863317828,197064704215,150787127900,59190583773,
  121030640280,115389611234,146829702106,59720656942,125737874360,205897475255,218820543121,60077800537,
  218077196961,134262441137,47349715483,41372029633,34719150172,34780209656,146577150980,224537554844,
  40989789561,83680246751,41277592001,146449342467,217239450149,41854574300,243933222822,35054170482,
  138541014151,236922626490,224696406175,39759487192,237453731401,146338550430,174194362198,137293175823,
  29481872421,136991125032,217321421866,189139879164,41227589451,48023605635,133743767010,121415566906,
  67064322889,199165125688,59477430280,124778690818,137138135324]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch43x3 : search 43 6 (full 43 ^^^ mask 43 42 3)
    [(42,3)] word43x3 = some [] := by
  decide +kernel

private def word43x4 : List ℕ := [
  62865907637,199762798340,160270776481,200251355998,201875051521,81383215561,118362120996,63988450329,
  215589071621,45030910340,104361873804,61086200804,150871873246,119105705505,236873165869,79078764291,
  24166114037,151019353098,125591807058,168947545542,230746596690,147624786898,74177218887,118764744401,
  147037775623,118232776007,112894191546,138301875585,157474763057,178100138026,138088974372,116017196965,
  186832010942,205013656910,95740841042,163516252264,60050781100,138224038232,211717964500,64465093160,
  53870239783,102058716920,28421788949,72207166577,218404641875,159181632276,165467827345,154091982426,
  118686555738,224873490409,190904263334,53261952108,232337221214,167480404720,125751074371,94155534328,
  203526328749,106811538095,70476214176,118673616436,137738196841,77110346626,165355617082,147142739655,
  85186125972,60374600168,138589520817,121192448076,121184097992,111264675242,180704820671,134980766500,
  133508977292,133515258345,82999894215,28310719519,113293747503,205907811122,173942639338,111259080168,
  164022563891,109045048739,27413895351,34597121676,170008963949,108408426988,173701892142,150596202009,
  186876438714,26973424722,28476567423,70493393192,157492692853,112795125824,106387148219,99703547709,
  237328267549,116252770659,135231712780,192470394069,159471329898,186394824180,48265475174,72459873105,
  22014956004,108606170099,183061567165,180758216050,193693527908,77077053575,94272276533,53262382839,
  60187041349,161398363288,146460556695,53620841116,47254865395,47231081708,134126008931,133460962503,
  190411983725,133978606694,66624088889,94161602746,138595533765,85878606013,126254682846,28340155599,
  35659716090,54921150323,125745323981,206220926329,189430394044,229396320064,91864540123,230612619999,
  211898005414,137363865114,120819183093,78926796873,172179253585,33584775686,41698600013,218480071873,
  133748274872,211569820771,60438385164,204713675150,112003692850,109356080123,102786596109,41041703934,
  137730935818,118818052877,53863429959,124835383007,59867044207,177963920347]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch43x4 : search 43 6 (full 43 ^^^ mask 43 42 4)
    [(42,4)] word43x4 = some [] := by
  decide +kernel

private def word43x5 : List ℕ := [
  26377902500,138181770135,131980131642,112784024428,109653038768,34764739116,152572566676,138462733038,
  219229227505,190411972631,224152306449,208357183314,95643772240,160571547764,232517944280,94508020292,
  93492641985,209851815025,186227988953,29920105760,151256006565,97734305261,103331757075,115920893606,
  110443894897,61389904558,198589776185,220588878561,58008089105,72424538758,73034679131,149987019375,
  111901726047,169088180439,211860979103,205547568603,159925597808,64171858186,192919013284,115426522821,
  151307379181,32832545167,163132344394,177660821302,159033283351,130962283028,157395733099,111172278906,
  159826408160,224405906044,95797607191,57826693003,87635816149,199817251390,134331181410,167500275923,
  97945951046,182774552442,180618550029,173862823598,138005810136,74036190024,178250167735,118373261135,
  103957079630,153357657666,97637974210,95586926584,129032087891,193118548076,132069957911,116985109593,
  69184641408,79194692936,211891886987,97597100216,41681130661,188978936614,83190895915,156638678539,
  119879820831,159105838068,172107695436,119014451808,113442044699,98731175121,83291379820,225157010522,
  206036671630,134546600961,200107610911,115217546992,96642528123,169611974404,149421576728,110534771398,
  104069036580,160413182763,151474342075,152495359832,98782238954,146231798372,217601778340,155942544831,
  192751107400,127279675953,116997261221,32832458264,108850415603,35084645657,135518812557,134784090219,
  104206093705,192615745851,53905513113,27383214894,132496531499,77167364368,223536496999,109780658640,
  54162241216,132349757836,92309318922,67091048335,198536221620,92739048753,136838231222,28192429744,
  91764677525,192909762737,166691362417,133520988396,119887919451,33759018050,53903445931,217209492694,
  225872029916,219704046964,146158136061,127713464296,131116840938,230720827220,40652173255,79225310527,
  177765761168,229963985338,146011131359,112285595045,174348319226,138664209323,195741580197,109104997017,
  138670887911,131105543591]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch43x5 : search 43 6 (full 43 ^^^ mask 43 42 5)
    [(42,5)] word43x5 = some [] := by
  decide +kernel

private def word43x8 : List ℕ := [
  153082315637,172376540122,109559472058,27710752559,190891647607,67505644015,109557451015,72532925332,
  197376042533,96419115259,39906306994,163675802431,131885117122,26664068532,152961993811,241895959448,
  91415839638,99542627347,51338418832,244951958999,112840165615,152630238835,102729053337,45023336836,
  28165216420,203673418505,80327765726,157560608472,40494289080,121897926630,121900578182,71940472450,
  62845309777,151009568233,151079963318,158959234556,198940614561,205105598435,190860064881,138291238288,
  47428423586,110719451367,170140860558,112041839784,54206143872,98482956245,121255785571,83373786095,
  201486841028,204868981905,132045797028,254271691795,124862025506,87565310038,156624112160,124690081191,
  100767876442,61475230361,66652402626,93527932042,62528237710,176644501682,28190040836,46086177167,
  152952802432,51499123205,161455355015,130520540373,70617734744,121182008622,54435305320,85145815966,
  255879707927,98026414022,121262580646,90142586762,88158813410,182917822164,88127343258,203526010678,
  96099970463,121333027546,161469647828,172049588762,243539195332,167923456596,237751718176,95988030240,
  28699836022,133756240364,243778910786,186130731811,161401388209,47207941516,28734009240,113378925472,
  93522910330,134532715272,185019293869,36672563159,255872629955,152551288556,192604463210,97734046401,
  174020177153,158890150369,242192263633,125419851907,162325586822,168646936928,75174290159,165166845276,
  191323559301,107067491467,184438524818,138696883002,97938174152,122156583240,167869763399,92354551095,
  64292157824,124646971756,88148407238,100189333587,180206052878,36236709483,149565316139,243792329065,
  112245691819,127222478987,243912637862,131413956748,120865953505,165406869513,242822203055,34338230243,
  127427976847,244069821352,90111200073,41129135748,162767849132,39768543637,35166759747,121330548252,
  34821882418,112497163172,131269975118,89744245641,242992349884,34464474416,127999449169,158959354784,
  121253045353,159006151125,131156897760,133673214760,184726822747,147734351328,83131450608,133969352449]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch43x8 : search 43 6 (full 43 ^^^ mask 43 42 8)
    [(42,8)] word43x8 = some [] := by
  decide +kernel

private def word43x9 : List ℕ := [
  122202229503,26677728944,153005609958,95922666155,115340000715,186525372782,180156875025,146782221635,
  188193035805,188193013617,124987746154,80360045482,86206012141,83519744349,257779450034,30637083374,
  115981331869,89843644140,172378756987,70623220727,166552188187,121794586106,122198934585,30798096014,
  74083480091,133877812114,197525547126,138252673695,156299050521,232188620739,157681372252,83278320333,
  146670556870,188542445119,74159265054,127722161992,60093557715,77242576012,156260702261,198793765132,
  26995988327,55212957740,83404719865,83566960327,153798718384,65697392277,160267407689,65410216691,
  184565989331,169092971198,107133417562,186304746404,46824638269,131512430790,159821258781,201327882498,
  84955720276,254264303191,57703538466,205403418843,161514996402,147295337625,119700040669,165132640625,
  160077228708,58678421867,66655423892,122488365951,64295338190,60474435074,104255876181,47380325592,
  229542455908,161547599733,132056654442,91709129824,39591479613,165427789099,189109672266,151332057784,
  173667879873,133520345202,146186802957,167993786923,198887992107,135522399617,87424416324,62838777346,
  83007968798,62848724880,170285252623,174028066836,115079422951,68744035845,106169550503,153843565664,
  70660759125,146194165675,148004044533,96567980442,28710648974,67000667581,159609326358,199409217725,
  28583820517,39917156926,127854167649,96165036773,230293558451,86257874742,90145774438,89649120095,
  133601039088,53561181239,157650321995,117291403925,157652226379,199705007802,26683290736,255879506386,
  199525403338,34944234446,255331586669,256067105926,67902920198,192561436980,121595801922,200150942226,
  180700026171,182083773395,192320689784,78631404288,236576856094,172704824439,237170033784,133915964380,
  153359210783,34729151370,133915117538,89567832680,27909638137,166645867772,119047937198,59182311390,
  163269175898,161455904125,159639583351,54140935189,51539972818,134394027028,129206197127,159969775922,
  98916746437,159529863691,100332527500,171348037527,34884635629,149344602815,29929805786,119271194832,
  150636887405,53841668992,28798576320,128366507059,194719293983,46483386872,169285692511,61802026362]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma branch43x9 : search 43 6 (full 43 ^^^ mask 43 42 9)
    [(42,9)] word43x9 = some [] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma types43 : ∀ t : ZMod 43, t ≠ 0 → t ≠ 1 → t ≠ -1 → t ≠ 2 → 2*t ≠ 1 →
    normEnergy t ≠ 0 → ∃ i ∈ ([2,3,4,5,8,9] : List ℕ), shape (-(i : ZMod 43)) {0,1,t} := by
  unfold shape normEnergy
  decide +kernel

private lemma order43 {blocks T : Finset (Block 43)} (trv : Transversal blocks T)
    (sts : IsCyclicSteinerTripleSystem blocks) :
    ∃ S, PartialFamily blocks S ∧ S.card = T.card := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hp : 13 ≤ 43 := by decide
  have hc : T.card = 6+1 := by have := trv.size hp sts; omega
  by_cases hz : ∀ B ∈ T, energy B = 0
  · exact trv.centre hp sts (fun A ha C hc hne =>
      (hne ((hz A ha).trans (hz C hc).symm)).elim)
  push Not at hz
  obtain ⟨B,hb,hne⟩ := hz
  obtain ⟨r,a,t,hr,e,ht,ht1,htn,ht2,hh,hn⟩ := parameter hp sts (trv.1 hb) hne
  obtain ⟨i,hi,sh⟩ := types43 t ht ht1 htn ht2 hh hn
  have hv : shape (-(i : ZMod 43)) B := by rw [e]; exact shape_affine sh hr a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch43x2
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch43x3
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch43x4
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch43x5
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch43x8
  · exact normalized trv hp sts hc hb (by decide) (by decide) hv branch43x9

end Novak.Enum

-- The leave consists of the nonzero residues avoided up to sign.
-- Its size is six precisely at full separation of the old orbits.
namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks R T : Finset (Block p)} {B U V : Block p}

private def signs (U : Block p) : Block p := U ∪ U.image Neg.neg

private lemma mem_signs (x : ZMod p) (U : Block p) :
    x ∈ signs U ↔ x ∈ U ∨ -x ∈ U := by
  simp [signs, neg_eq_iff_eq_neg]

private lemma neg_signs (x : ZMod p) (U : Block p) : -x ∈ signs U ↔ x ∈ signs U := by
  rw [mem_signs,mem_signs,neg_neg,or_comm]

private lemma signs_subset (h : U ⊆ V) : signs U ⊆ signs V :=
  Finset.union_subset_union h (Finset.image_mono Neg.neg h)

variable [Fact p.Prime]

private def used (R : Finset (Block p)) (f : Block p → ZMod p) : Block p :=
  R.biUnion fun A => translate (f A) A

private def leave (R : Finset (Block p)) (f : Block p → ZMod p) : Block p :=
  (Finset.univ.erase 0) \ signs (used R f)

private lemma mem_leave (f : Block p → ZMod p) (x : ZMod p) :
    x ∈ leave R f ↔ x ≠ 0 ∧ x ∉ signs (used R f) := by
  simp [leave]

private lemma neg_leave (f : Block p → ZMod p) (x : ZMod p) :
    -x ∈ leave R f ↔ x ∈ leave R f := by
  rw [mem_leave,mem_leave,neg_ne_zero,neg_signs]

private lemma six_free (sts : IsCyclicSteinerTripleSystem blocks)
    (good : PartialFamily blocks R) (size : p = 6*R.card+7) :
    (leave R 0).card = 6 := by
  have hu : used R 0 = R.biUnion id := by
    ext x
    simp [used,mem_shift]
  have hd : (R : Set (Block p)).PairwiseDisjoint id := by
    intro A ha C hc h
    exact good.2.2.1 A ha C hc h
  have hcard : (used R 0).card = 3*R.card := by
    rw [hu,Finset.card_biUnion hd]
    calc
      _ = ∑ _A ∈ R, 3 := Finset.sum_congr rfl fun A ha => sts.1 _ (good.1 ha)
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have hz : 0 ∉ used R 0 := by
    rw [hu]
    intro h
    obtain ⟨A,ha,h0⟩ := Finset.mem_biUnion.mp h
    exact good.2.2.2.1 _ ha h0
  have sub : signs (used R 0) ⊆ Finset.univ.erase 0 := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact hz (by simpa [mem_signs] using hx)
  have hd' : Disjoint (used R 0) ((used R 0).image Neg.neg) := by
    rw [hu]
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨A,ha,h1⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨C,hc,h2⟩ := Finset.mem_biUnion.mp hx
    exact good.2.2.2.2 _ ha _ hc _ h1 h2
  rw [leave, Finset.card_sdiff_of_subset sub,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,ZMod.card,signs, Finset.card_union_of_disjoint hd',
    Finset.card_image_of_injective _ neg_injective,hcard]
  omega

private lemma mem_support (A : Block p) (a u : ZMod p) :
    u ∈ signs (translate a A) ↔ Hits A a u := by
  simp only [mem_signs,mem_shift,Hits,neg_eq_iff_eq_neg]
  grind

private lemma Transversal.finish (trv : Transversal blocks (insert B R)) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (hb : B ∉ R)
    (f : Block p → ZMod p) (a : ZMod p)
    (h : leave R f ⊆ signs (translate a B)) :
    ∃ S, PartialFamily blocks S ∧ S.card = (insert B R).card := by
  let g := Function.update f B a
  apply trv.pack_cover hp sts (f := g)
  intro u hu
  by_cases hin : u ∈ signs (used R f)
  · obtain ⟨A,ha,hh⟩ : ∃ A ∈ R, u ∈ signs (translate (f A) A) := by
      simp only [mem_signs,used,Finset.mem_biUnion] at hin ⊢
      grind
    have hne : A ≠ B := by rintro rfl; contradiction
    refine ⟨A,Finset.mem_insert_of_mem ha,?_⟩
    rw [show g A = f A from Function.update_of_ne hne _ _]
    exact (mem_support _ _ _).mp hh
  · refine ⟨B,Finset.mem_insert_self _ _,?_⟩
    rw [show g B = a from Function.update_self _ _ _]
    exact (mem_support _ _ _).mp (h ((mem_leave _ _).mpr ⟨hu,hin⟩))

end Novak

-- Joint records which two positions can be left free together.
-- Thin records a deficit of at least two possible third sign classes.
namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks R : Finset (Block p)} {B : Block p} [Fact p.Prime]
    {x y z w : ZMod p}

private def Apart (x y : ZMod p) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ -x ≠ y

private lemma Apart.neg_left (h : Apart x y) : Apart (-x) y :=
  ⟨neg_ne_zero.mpr h.1, h.2.1, h.2.2.2, by rw [neg_neg]; exact h.2.2.1⟩

private lemma Apart.neg_right (h : Apart x y) : Apart x (-y) :=
  ⟨h.1,neg_ne_zero.mpr h.2.1,fun e => h.2.2.2 (neg_eq_iff_eq_neg.mpr e),
    fun e => h.2.2.1 (neg_injective e)⟩

private def Joint (R : Finset (Block p)) (x y : ZMod p) : Prop :=
  ∃ f, (leave R f).card = 6 ∧ x ∈ leave R f ∧ y ∈ leave R f

private def Attain (R : Finset (Block p)) (x y z : ZMod p) : Prop :=
  ∃ f, (leave R f).card = 6 ∧ x ∈ leave R f ∧ y ∈ leave R f ∧ z ∈ leave R f

private def Thin (R : Finset (Block p)) (x y : ZMod p) : Prop :=
  ∃ z w, Apart x z ∧ Apart y z ∧ Apart x w ∧ Apart y w ∧ Apart z w ∧
    ¬ Attain R x y z ∧ ¬ Attain R x y w

private lemma Thin.flip (h : Thin R x y) : Thin R x (-y) := by
  obtain ⟨z,w,hxz,hyz,hxw,hyw,hzw,hz,hw⟩ := h
  refine ⟨z,w,hxz,hyz.neg_left,hxw,hyw.neg_left,hzw,?_,?_⟩
  · rintro ⟨f,hf,hx,hy,hz'⟩
    exact hz ⟨f,hf,hx,(neg_leave _ _).mp hy,hz'⟩
  · rintro ⟨f,hf,hx,hy,hw'⟩
    exact hw ⟨f,hf,hx,(neg_leave _ _).mp hy,hw'⟩

private lemma not_self_neg (hp : 13 ≤ p) (hx : x ≠ 0) : -x ≠ x := by
  intro he
  exact mul_ne_zero (two_ne hp) hx (by linear_combination -he)

private lemma signs_six (hp : 13 ≤ p) (hxy : Apart x y) (hxz : Apart x z) (hyz : Apart y z) :
    (signs {x,y,z}).card = 6 := by
  have nx := not_self_neg hp hxy.1
  have ny := not_self_neg hp hxy.2.1
  have nz := not_self_neg hp hxz.2.1
  have nxy : -y ≠ x := fun e => hxy.2.2.2 (neg_eq_iff_eq_neg.mpr e.symm)
  have nxz : -z ≠ x := fun e => hxz.2.2.2 (neg_eq_iff_eq_neg.mpr e.symm)
  have nyz : -z ≠ y := fun e => hyz.2.2.2 (neg_eq_iff_eq_neg.mpr e.symm)
  have hd : Disjoint ({x,y,z} : Block p) (({x,y,z} : Block p).image Neg.neg) := by
    simp only [Finset.disjoint_left,Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
    unfold Apart at *
    grind
  rw [signs, Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ neg_injective]
  simp [hxy.2.2.1,hxz.2.2.1,hyz.2.2.1]

private lemma Transversal.close_three (trv : Transversal blocks (insert B R)) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (hb : B ∉ R)
    (t : ZMod p) (hx : x ∈ translate t B) (hy : y ∈ translate t B) (hz : z ∈ translate t B)
    (hxy : Apart x y) (hxz : Apart x z) (hyz : Apart y z) (h : Attain R x y z) :
    ∃ S, PartialFamily blocks S ∧ S.card = (insert B R).card := by
  obtain ⟨f,hf,h1,h2,h3⟩ := h
  apply trv.finish hp sts hb f t
  have sub : signs {x,y,z} ⊆ leave R f := by
    intro u hu
    simp only [mem_signs,Finset.mem_insert,Finset.mem_singleton] at hu
    have hn : -u ∈ leave R f ↔ u ∈ leave R f := neg_leave f _
    grind
  have he := Finset.eq_of_subset_of_card_le sub (by rw [hf,signs_six hp hxy hxz hyz])
  rw [← he]
  exact signs_subset (Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz)))

private lemma third_choice {a b c t : ZMod p}
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hac : a ≠ c) (hbc : b ≠ c) (hx : a+t ≠ 0) (hy : b+t ≠ 0)
    (hz : c+t ≠ 0) (hout : (a+t)+(b+t) ∉ diffs B) :
    Apart (a+t) (c+t) ∧ Apart (b+t) (c+t) := by
  refine ⟨⟨hx,hz,fun e => hac (add_right_cancel e),?_⟩,
    ⟨hy,hz,fun e => hbc (add_right_cancel e),?_⟩⟩
  · intro e
    exact hout (mem_diffs.mpr ⟨b,hb,c,hc,hbc,by linear_combination e⟩)
  · intro e
    exact hout (mem_diffs.mpr ⟨a,ha,c,hc,hac,by linear_combination e⟩)

end Novak

namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks R : Finset (Block p)} {B : Block p} [Fact p.Prime]
  {a b c s x y : ZMod p}

private lemma Apart.symm (h : Apart x y) : Apart y x :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun e => h.2.2.2 (neg_eq_iff_eq_neg.mpr e.symm)⟩

private lemma pair_from_sum (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b)
    (hs : s ≠ 0) (out : s ∉ diffs B)
    {t : ZMod p} (sum : (a+t)+(b+t) = s) : Apart (a+t) (b+t) := by
  refine ⟨?_,?_,fun e => hab (add_right_cancel e),?_⟩
  · intro e
    exact out (mem_diffs.mpr ⟨b,hb,a,ha,hab.symm,by linear_combination sum - 2*e⟩)
  · intro e
    exact out (mem_diffs.mpr ⟨a,ha,b,hb,hab,by linear_combination sum - 2*e⟩)
  · intro e
    exact hs (by linear_combination -sum - e)

-- Two translations of B have a+t, b+t and their negatives in reverse order.
-- The third points differ even up to sign because the block has no midpoint.
private lemma Transversal.window (trv : Transversal blocks (insert B R)) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (fresh : B ∉ R)
    (fail : ¬ ∃ S, PartialFamily blocks S ∧ S.card = (insert B R).card)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hm : 2*c-a-b ≠ 0)
    (hs : s ≠ 0) (out : s ∉ diffs B) (hm₁ : s ≠ 2*c-a-b) (hm₂ : s ≠ -(2*c-a-b)) :
    ∃ e : ZMod p × ZMod p, e.1-e.2 = a-b ∧ e.1+e.2 = s ∧
      Apart e.1 e.2 ∧ Thin R e.1 e.2 := by
  let t := (s-a-b)/2
  let t' := -a-b-t
  have eq : 2*t = s-a-b := mul_div_cancel₀ _ (two_ne hp)
  have sum : (a+t)+(b+t) = s := by linear_combination eq
  have hxy := pair_from_sum ha hb hab hs out sum
  have hz : c+t ≠ 0 := fun e => hm₂ (by linear_combination -sum+2*e)
  have hw : c+t' ≠ 0 := by
    intro e
    unfold t' at e
    exact hm₁ (by linear_combination -sum-2*e)
  have hzw : Apart (c+t) (c+t') := by
    refine ⟨hz,hw,?_,?_⟩
    · intro e
      unfold t' at e
      exact hs (by linear_combination -sum+e)
    · intro e
      unfold t' at e
      exact hm (by linear_combination -e)
  have h1 : a+t' = -(b+t) := by unfold t'; abel
  have h2 : b+t' = -(a+t) := by unfold t'; abel
  have hxy' : Apart (a+t') (b+t') := by
    rw [h1,h2]
    exact hxy.symm.neg_left.neg_right
  have out' : (a+t')+(b+t') ∉ diffs B := by
    intro he
    apply out
    rw [← sum,show (a+t)+(b+t) = -((a+t')+(b+t')) by rw [h1,h2]; abel]
    exact neg_diff he
  obtain ⟨hxz,hyz⟩ := third_choice ha hb hc hac hbc hxy.1 hxy.2.1 hz (by rw [sum]; exact out)
  obtain ⟨hyw,hxw⟩ := third_choice ha hb hc hac hbc hxy'.1 hxy'.2.1 hw out'
  have placed (u t : ZMod p) (hu : u ∈ B) : u+t ∈ translate t B :=
    (mem_shift _ _ _).mpr ⟨u,hu,rfl⟩
  refine ⟨(a+t,b+t),add_sub_add_right_eq_sub _ _ _,sum,hxy,
    c+t,c+t',hxz,hyz,?_,?_,hzw,?_,?_⟩
  · rw [h2] at hxw
    simpa only [neg_neg] using hxw.neg_left
  · rw [h1] at hyw
    simpa only [neg_neg] using hyw.neg_left
  · intro ready
    exact fail (trv.close_three hp sts fresh t (placed _ _ ha) (placed _ _ hb)
      (placed _ _ hc) hxy hxz hyz ready)
  · rintro ⟨f,hf,hx,hy,hw'⟩
    apply fail
    apply trv.close_three hp sts fresh t' (placed _ _ ha) (placed _ _ hb)
      (placed _ _ hc) hxy' hyw hxw
    exact ⟨f,hf,by rw [h1,neg_leave]; exact hy,by rw [h2,neg_leave]; exact hx,hw'⟩

end Novak

-- For each directed difference there are at most nine unusable sums.
-- They are zero, the six differences, and the two signs of one mark.
namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks R : Finset (Block p)} {B : Block p} [Fact p.Prime]

private abbrev Pairs (p : ℕ) := Finset (ZMod p × ZMod p)

private lemma pick_third (hp : 13 ≤ p) (sts : IsCyclicSteinerTripleSystem blocks)
    (hb : B ∈ blocks) {a b : ZMod p} (ha : a ∈ B) (hb' : b ∈ B) (hab : a ≠ b) :
    ∃ c ∈ B, a ≠ c ∧ b ≠ c ∧ 2*c-a-b ≠ 0 := by
  obtain ⟨u,v,hu,hv,huv,h⟩ := triple_at (sts.1 _ hb) ha
  have hu' : u ∈ B := by simp [h]
  have hv' : v ∈ B := by simp [h]
  have n1 := mark_ne hp sts hb hu'
  have n2 := mark_ne hp sts hb hv'
  simp only [h,Finset.mem_insert,Finset.mem_singleton] at hb'
  simp [mark,h,hu,hv,huv] at n1 n2
  rcases hb' with he|rfl|rfl
  · exact (hab he.symm).elim
  · exact ⟨v,hv',hv,huv,fun e => n2 (by linear_combination e)⟩
  · exact ⟨u,hu',hu,huv.symm,fun e => n1 (by linear_combination e)⟩

private lemma Transversal.bad_row (trv : Transversal blocks (insert B R)) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (fresh : B ∉ R)
    (fail : ¬ ∃ S, PartialFamily blocks S ∧ S.card = (insert B R).card)
    (d : ZMod p) (hd : d ∈ diffs B) :
    ∃ E : Pairs p, p-9 ≤ E.card ∧ ∀ e ∈ E, e.1-e.2 = d ∧ e.1+e.2 ∉ diffs B ∧
      Apart e.1 e.2 ∧ Thin R e.1 e.2 := by
  have hB : B ∈ blocks := trv.1 (Finset.mem_insert_self _ _)
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_diffs.mp hd
  obtain ⟨c,hc,hac,hbc,hm⟩ := pick_third hp sts hB ha hb hab
  let m := 2*c-a-b
  let bad := insert 0 (insert m (insert (-m) (diffs B)))
  let good := Finset.univ \ bad
  have cost : p-9 ≤ good.card := by
    rw [show good = Finset.univ \ bad from rfl,Finset.card_sdiff_of_subset
      (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    have h1 := Finset.card_insert_le 0 (insert m (insert (-m) (diffs B)))
    have h2 := Finset.card_insert_le m (insert (-m) (diffs B))
    have h3 := Finset.card_insert_le (-m) (diffs B)
    have h6 := card_diffs hp sts hB
    unfold bad
    omega
  have get (s) (hs : s ∈ good) :
      ∃ e : ZMod p × ZMod p, e.1-e.2 = a-b ∧ e.1+e.2 = s ∧
        e.1+e.2 ∉ diffs B ∧ Apart e.1 e.2 ∧ Thin R e.1 e.2 := by
    simp only [good,bad,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,not_or] at hs
    obtain ⟨e,hd,he,hu⟩ := trv.window hp sts fresh fail ha hb hc hab hac hbc hm hs.1
      hs.2.2.2 hs.2.1 hs.2.2.1
    exact ⟨e,hd,he,by rw [he]; exact hs.2.2.2,hu⟩
  choose! g hg using get
  have hinj : Set.InjOn g (good : Set (ZMod p)) := by
    intro s hs t ht he
    have eq := (hg _ hs).2.1
    rw [he,(hg _ ht).2.1] at eq
    exact eq.symm
  refine ⟨good.image g,by rw [Finset.card_image_of_injOn hinj]; exact cost,?_⟩
  intro e he
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  exact ⟨(hg s hs).1,(hg s hs).2.2⟩

private def flipSign (e : ZMod p × ZMod p) := (e.1,-e.2)

-- There are six directed differences. Each has at least p-9 usable pair sums.
-- Reversing one sign exchanges sum and difference, doubling the count.
private lemma Transversal.obstruction (trv : Transversal blocks (insert B R)) (hp : 13 ≤ p)
    (sts : IsCyclicSteinerTripleSystem blocks) (fresh : B ∉ R)
    (fail : ¬ ∃ S, PartialFamily blocks S ∧ S.card = (insert B R).card) :
    ∃ E : Pairs p, 12*(p-9) ≤ E.card ∧ ∀ e ∈ E, Apart e.1 e.2 ∧ Thin R e.1 e.2 := by
  choose! row cost spec using trv.bad_row hp sts fresh fail
  have hd : (diffs B : Set (ZMod p)).PairwiseDisjoint row := by
    intro d h1 c h2 hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hne (((spec d h1 e he).1).symm.trans (spec c h2 e he').1)
  let U := (diffs B).biUnion row
  have size : 6*(p-9) ≤ U.card := by
    rw [show U = (diffs B).biUnion row from rfl,Finset.card_biUnion hd]
    calc
      _ = ∑ _d ∈ diffs B, (p-9) := by
          rw [Finset.sum_const,smul_eq_mul,card_diffs hp sts (trv.1 (Finset.mem_insert_self _ _))]
      _ ≤ _ := Finset.sum_le_sum cost
  have props (e) (he : e ∈ U) :
      e.1-e.2 ∈ diffs B ∧ e.1+e.2 ∉ diffs B ∧ Apart e.1 e.2 ∧ Thin R e.1 e.2 := by
    obtain ⟨d,hd',h⟩ := Finset.mem_biUnion.mp he
    obtain ⟨eq,rest⟩ := spec d hd' e h
    exact ⟨eq.symm ▸ hd',rest⟩
  have inj : Function.Injective (flipSign (p := p)) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    simp [flipSign] at he
    exact Prod.ext he.1 he.2
  have dis : Disjoint U (U.image flipSign) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he'
    exact (props a ha).2.1 (by simpa [flipSign] using (props _ he).1)
  refine ⟨U ∪ U.image flipSign,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj]
    omega
  · intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact (props _ he).2.2
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      exact ⟨(props a ha).2.2.1.neg_right,(props a ha).2.2.2.flip⟩

end Novak

namespace Novak

open OMA.S_arxiv_2001_06995

variable {p : ℕ} {blocks R : Finset (Block p)} {B : Block p} [Fact p.Prime]

private def SeparateCentres (T : Finset (Block p)) : Prop :=
  ∀ A ∈ T, ∀ C ∈ T, energy A ≠ energy C →
    ∀ x ∈ A, ∀ y ∈ C, (mark A x)^2 ≠ (mark C y)^2

private def Hard (R : Finset (Block p)) (B : Block p) : Prop :=
  61 ≤ p ∧ B ∉ R ∧ p = 6*R.card+7 ∧
  (∀ A ∈ insert B R, A.card = 3) ∧ (insert B R).biUnion diffs = Finset.univ.erase 0 ∧
  3 ≤ (exceptional (insert B R)).card ∧ ¬ SeparateCentres (insert B R) ∧
  ¬ Cubic (insert B R) ∧ (leave R 0).card = 6

private lemma large_prime (hp : 13 ≤ p) (h : p%6 = 1) (h1 : p ≠ 13) (h2 : p ≠ 19)
    (h3 : p ≠ 31) (h4 : p ≠ 37) (h5 : p ≠ 43) : 61 ≤ p := by
  have prime : p.Prime := Fact.out
  have hx : p ≠ 25 := fun e => (by decide : ¬ Nat.Prime 25) (e ▸ prime)
  have hy : p ≠ 49 := fun e => (by decide : ¬ Nat.Prime 49) (e ▸ prime)
  have hz : p ≠ 55 := fun e => (by decide : ¬ Nat.Prime 55) (e ▸ prime)
  omega

private lemma Transversal.hard (trv : Transversal blocks (insert B R)) (hp : 13 ≤ p)
    (mod6 : p%6 = 1) (sts : IsCyclicSteinerTripleSystem blocks) (fresh : B ∉ R)
    (good : PartialFamily blocks R)
    (fail : ¬ ∃ S, PartialFamily blocks S ∧ S.card = (insert B R).card) : Hard R B := by
  have sz : p = 6*R.card+7 := by
    have e := trv.size hp sts
    rw [Finset.card_insert_of_notMem fresh] at e
    omega
  have bad : 3 ≤ (exceptional (insert B R)).card := by
    exact le_of_not_gt fun h => fail (trv.centre_few hp sts h)
  have bound : 3 ≤ (insert B R).card :=
    le_trans bad (Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨large_prime hp mod6 ?_ ?_ ?_ ?_ ?_,fresh,sz,
    fun A ha => sts.1 A (trv.1 ha),trv.cover sts,bad,fun h => fail (trv.centre hp sts h),
    fun h => fail (trv.dilates hp sts h),six_free sts good sz⟩
  · have := trv.size hp sts
    omega
  · rintro rfl
    exact fail (order19 trv sts)
  · rintro rfl
    exact fail (Enum.order31 trv sts)
  · rintro rfl
    exact fail (Enum.order37 trv sts)
  · rintro rfl
    exact fail (Enum.order43 trv sts)

end Novak

/-- Bound the ordered pairs of distinct sign classes that never occur together in a leave. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 61 ≤ p →
  ∀ (R : Finset (Finset (ZMod p))) (B : Finset (ZMod p)), B ∉ R → p = 6*R.card+7 →
    let T := insert B R
    let D := fun A : Finset (ZMod p) => A.offDiag.image (fun q => q.1-q.2)
    let energy := fun A => ∑ d ∈ D A, d^2
    let mark := fun (A : Finset (ZMod p)) (x : ZMod p) => 3*x - ∑ a ∈ A, a
    let L := fun f : Finset (ZMod p) → ZMod p =>
      let U := R.biUnion fun A => OMA.S_arxiv_2001_06995.translate (f A) A
      (Finset.univ.erase 0) \ (U ∪ U.image Neg.neg)
    let apart := fun x y : ZMod p => x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ -x ≠ y
    let joint := fun x y => ∃ f, (L f).card = 6 ∧ x ∈ L f ∧ y ∈ L f
    (∀ A ∈ T, A.card = 3) → T.biUnion D = Finset.univ.erase 0 →
    3 ≤ (T.filter (fun A => energy A ≠ 0)).card →
    ¬ (∀ A ∈ T, ∀ C ∈ T, energy A ≠ energy C →
       ∀ x ∈ A, ∀ y ∈ C, (mark A x)^2 ≠ (mark C y)^2) →
    ¬ (∃ A : Finset (ZMod p), A.card = 3 ∧ ∀ C ∈ T, ∃ r a : ZMod p,
       r^(2*T.card) = 1 ∧ C = A.image (fun x => r*x+a)) →
    (L 0).card = 6 → ∀ E : Finset (ZMod p × ZMod p),
      (∀ e ∈ E, apart e.1 e.2 ∧ ¬ joint e.1 e.2) → E.card ≤ 6*(p-9)

/-- Among reachable pairs, bound those missing at least two further sign classes as third holes. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 61 ≤ p →
  ∀ (R : Finset (Finset (ZMod p))) (B : Finset (ZMod p)), B ∉ R → p = 6*R.card+7 →
    let T := insert B R
    let D := fun A : Finset (ZMod p) => A.offDiag.image (fun q => q.1-q.2)
    let energy := fun A => ∑ d ∈ D A, d^2
    let mark := fun (A : Finset (ZMod p)) (x : ZMod p) => 3*x - ∑ a ∈ A, a
    let L := fun f : Finset (ZMod p) → ZMod p =>
      let U := R.biUnion fun A => OMA.S_arxiv_2001_06995.translate (f A) A
      (Finset.univ.erase 0) \ (U ∪ U.image Neg.neg)
    let apart := fun x y : ZMod p => x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ -x ≠ y
    let joint := fun x y => ∃ f, (L f).card = 6 ∧ x ∈ L f ∧ y ∈ L f
    let can := fun x y z => ∃ f, (L f).card = 6 ∧ x ∈ L f ∧ y ∈ L f ∧ z ∈ L f
    (∀ A ∈ T, A.card = 3) → T.biUnion D = Finset.univ.erase 0 →
    3 ≤ (T.filter (fun A => energy A ≠ 0)).card →
    ¬ (∀ A ∈ T, ∀ C ∈ T, energy A ≠ energy C →
       ∀ x ∈ A, ∀ y ∈ C, (mark A x)^2 ≠ (mark C y)^2) →
    ¬ (∃ A : Finset (ZMod p), A.card = 3 ∧ ∀ C ∈ T, ∃ r a : ZMod p,
       r^(2*T.card) = 1 ∧ C = A.image (fun x => r*x+a)) →
    (L 0).card = 6 → ∀ E : Finset (ZMod p × ZMod p),
      (∀ e ∈ E, apart e.1 e.2 ∧ joint e.1 e.2 ∧
        ∃ z w, apart e.1 z ∧ apart e.2 z ∧ apart e.1 w ∧ apart e.2 w ∧ apart z w ∧
          ¬ can e.1 e.2 z ∧ ¬ can e.1 e.2 w) → E.card < 6*(p-9)

open Novak

theorem main : H1 → H2 → OMA.R_arxiv_2001_06995_R1_H1_R1.H1 := by
  classical
  intro sparse thin p hp mod6 prime blocks R sts good _ B hb miss last
  let : Fact p.Prime := ⟨prime⟩
  change PartialFamily blocks R at good
  change Missing R B at miss
  change ∀ C ∈ blocks, Missing R C → Orbit B C at last
  change ∃ S, PartialFamily blocks S ∧ R.card < S.card
  have fresh : B ∉ R := fun h => miss B h (orbit_refl B)
  obtain ⟨trv,size⟩ := add_last good hb miss last
  suffices h : ∃ S, PartialFamily blocks S ∧ S.card = (insert B R).card by
    obtain ⟨S,hs,hsz⟩ := h
    exact ⟨S,hs,by omega⟩
  by_contra fail
  obtain ⟨h61,hb',sz,card,cov,exc,cent,cubic,ready⟩ := trv.hard hp mod6 sts fresh good fail
  obtain ⟨E,big,pair⟩ := trv.obstruction hp sts fresh fail
  let P := fun e : ZMod p × ZMod p => Joint R e.1 e.2
  have h1 := sparse p h61 R B hb' sz card cov exc cent cubic ready (E.filter fun e => ¬ P e)
    (by
      intro e he
      obtain ⟨he,hne⟩ := Finset.mem_filter.mp he
      exact ⟨(pair _ he).1,hne⟩)
  have h2 := thin p h61 R B hb' sz card cov exc cent cubic ready (E.filter P)
    (by
      intro e he
      obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
      exact ⟨(pair _ he).1,hy,(pair _ he).2⟩)
  have total := Finset.card_filter_add_card_filter_not (s := E) P
  omega

end OMA.R_arxiv_2001_06995_R1_H1_R1_H1_R1
