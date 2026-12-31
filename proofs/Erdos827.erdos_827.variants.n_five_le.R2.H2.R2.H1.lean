import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R2
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R2.H2.R2.H1: hypothesis H1 of reduction Erdos827.erdos_827.variants.n_five_le.R2.H2.R2
-- Credit: @minimumnz

/-!
# The second moment of apex-radius counts on 37 points

Credit: @minimumnz

Write R for the number of rainbow fives. Let E count ordered pairs
of distinct equal-radius triangles once for each vertex they share,
and let H count unordered such pairs sharing an edge. We prove
  70 E + 140 R ≥ 21215430 + 2600 (11322 - H).
The argument works without a six-point classification or an external
finite check. It uses only the fixed-chord bound, general position and
the geometry of a monochromatic link cycle of length four.

Guide
* FiveCount and SixShadow handle incidences on triples, fours and fives.
* SixPivot and the geometric lemmas identify link squares with marked
  parallelograms. No two marked parallelograms contain the same triple.
* CircumCount.walk_bound counts unavailable equal-radius partners on
  the line graph of each link, correcting short cycles.
* CircumCount.Slice.johnson_cut is independent of the geometric setting.
  It bounds the number of one-point exchanges leaving a family.
* CircumCount.Completion.nine_shadow charges such exchanges to partly
  covered fives. Only a local cap on sets of size nine is needed.
* CircumCount.energy_core combines both counts. Each link square costs
  twice, paid for by two kinds of overlap in the upper shadow.

Attribution
* @PanPapag, @ivillar and Ian Qvist (@Genbox), the radius coloring in
  the ancestor R2. The original problem is https://www.erdosproblems.com/827
  and the shared-edge issue is https://github.com/google-deepmind/formal-conjectures/issues/8736.
* Marcus Buffett, @lettucrisp, @Alex-Bouchet, the shadow count and the
  obstruction on nine points. Our earlier proof of the 58-point bound
  supplies the basic double counts below.
* The induced-pair argument of @AI-Simulations, the work on isolated
  completions by @dchaplinsky, and the circumcenter identity in §§4–5 of
  https://computoergosum.com/en/principia/erdos-827-n4.html.
* @MonMothma1ABY, the subset operators from Erdős 835. Sources below.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4390d32b497cad817b083ee38ec44f4572f70b83/reductions/Erdos827.erdos_827.variants.n_five_le.R5.lean (via LTS Wiki)

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R5

namespace FiveCount

open Finset
open scoped Classical

/-- Count a finite relation by either coordinate. -/
theorem count_flip {α β : Type} (S : Finset α) (D : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    (∑ a ∈ S, (D.filter fun b => r a b).card) =
    ∑ b ∈ D, (S.filter fun a => r a b).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Two ordered, different neighbors of a common vertex. -/
theorem double_fibers {α β : Type} (S : Finset α) (D : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    (∑ a ∈ S, (D.filter (r a)).card * ((D.filter (r a)).card - 1)) =
    ∑ v ∈ D.offDiag, (S.filter fun a => r a v.1 ∧ r a v.2).card := by
  rw [← count_flip S D.offDiag (fun a v => r a v.1 ∧ r a v.2)]
  refine sum_congr rfl fun i _ => ?_
  have h : D.offDiag.filter (fun v => r i v.1 ∧ r i v.2) = (D.filter (r i)).offDiag := by
    ext v
    simp only [mem_filter, mem_offDiag]
    tauto
  rw [h, offDiag_card, Nat.mul_sub, mul_one]

theorem above_one {α : Type} [DecidableEq α] (X Q : Finset α) (k : ℕ)
    (h : Q ⊆ X) (hq : Q.card = k) :
    ((X.powersetCard (k + 1)).filter fun Y => Q ⊆ Y) =
      (X \ Q).image (fun x => insert x Q) := by
  ext Y
  simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
  constructor
  · rintro ⟨⟨hy,cy⟩,hqy⟩
    have pos := card_sdiff_add_card_eq_card hqy
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Y \ Q).card by omega)
    obtain ⟨xi,xo⟩ := mem_sdiff.mp hx
    exact ⟨x,⟨hy xi,xo⟩,eq_of_subset_of_card_le (insert_subset xi hqy)
      (by rw [card_insert_of_notMem xo]; omega)⟩
  · rintro ⟨x,⟨xi,xo⟩,rfl⟩
    exact ⟨⟨insert_subset xi h,by rw [card_insert_of_notMem xo,hq]⟩, subset_insert ..⟩

theorem size_above {α : Type} [DecidableEq α] (X Q : Finset α) (k : ℕ)
    (h : Q ⊆ X) (hq : Q.card = k) :
    ((X.powersetCard (k + 1)).filter fun Y => Q ⊆ Y).card = X.card - k := by
  rw [above_one X Q k h hq, card_image_of_injOn]
  · have := card_sdiff_add_card_eq_card h
    omega
  · intro u hu v hv he
    change insert u Q = insert v Q at he
    have hi : u ∈ insert v Q := he ▸ mem_insert_self u Q
    exact (mem_insert.mp hi).resolve_right (mem_sdiff.mp hu).2

theorem below_inside {α : Type} [DecidableEq α] (X D : Finset α) (k : ℕ)
    (h : D ⊆ X) :
    (X.powersetCard k).filter (fun Y => Y ⊆ D) = D.powersetCard k := by
  ext y
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun hh => ⟨hh.2,hh.1.2⟩, fun hh => ⟨⟨hh.1.trans h,hh.2⟩,hh.1⟩⟩

/-- An ordered pair of different four-sets containing a common triple
has a unique five-set union. Both multiplicities are zero otherwise. -/
theorem same_overlap {α : Type} [DecidableEq α] (X U V : Finset α)
    (hu : U ∈ X.powersetCard 4) (hv : V ∈ X.powersetCard 4) (ne : U ≠ V) :
    ((X.powersetCard 3).filter fun T => T ⊆ U ∧ T ⊆ V).card =
    ((X.powersetCard 5).filter fun Y => U ⊆ Y ∧ V ⊆ Y).card := by
  obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
  obtain ⟨vs,cv⟩ := mem_powersetCard.mp hv
  have s := card_inter_add_card_union U V
  have h4 : 4 < (U ∪ V).card := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le subset_union_left (by omega : (U ∪ V).card ≤ U.card)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega : (U ∪ V).card ≤ V.card)).symm)
  have e : (X.powersetCard 3).filter (fun T => T ⊆ U ∧ T ⊆ V) = (U ∩ V).powersetCard 3 := by
    rw [← below_inside X (U ∩ V) 3 (inter_subset_left.trans us)]
    exact filter_congr fun _ _ => subset_inter_iff.symm
  rw [e,card_powersetCard]
  by_cases h : (U ∪ V).card = 5
  · rw [show (U ∩ V).card = 3 by omega, Nat.choose_self,eq_comm,card_eq_one]
    refine ⟨U ∪ V, ?_⟩
    ext Y
    simp only [mem_filter,mem_powersetCard,mem_singleton]
    constructor
    · rintro ⟨⟨_,cy⟩,uy,vy⟩
      exact (eq_of_subset_of_card_le (union_subset uy vy) (by omega)).symm
    · rintro rfl
      exact ⟨⟨union_subset us vs,h⟩,subset_union_left,subset_union_right⟩
  · rw [Nat.choose_eq_zero_of_lt (by omega : (U ∩ V).card < 3),eq_comm, card_eq_zero]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨hy,uy,vy⟩ := mem_filter.mp hy
    have cy := (mem_powersetCard.mp hy).2
    have := card_le_card (union_subset uy vy)
    omega

/-- The first and second incidence sums of any family of four-sets. -/
theorem shadows {α : Type} [DecidableEq α] (X : Finset α) (D : Finset (Finset α))
    (hd : D ⊆ X.powersetCard 4) :
    let d := fun T => (D.filter fun Q => T ⊆ Q).card
    let k := fun Y => (D.filter fun Q => Q ⊆ Y).card
    (∑ T ∈ X.powersetCard 3, d T) = 4 * D.card ∧
    (∑ Y ∈ X.powersetCard 5, k Y) = (X.card - 4) * D.card ∧
    (∑ T ∈ X.powersetCard 3, d T * (d T - 1)) =
      ∑ Y ∈ X.powersetCard 5, k Y * (k Y - 1) := by
  intro d k
  refine ⟨?_,?_,?_⟩
  · unfold d
    rw [count_flip _ D (fun T Q => T ⊆ Q)]
    calc
      _ = ∑ _Q ∈ D, 4 := by
        refine sum_congr rfl fun Q hQ => ?_
        obtain ⟨h,c⟩ := mem_powersetCard.mp (hd hQ)
        rw [below_inside _ _ _ h, card_powersetCard, c]
        decide
      _ = _ := by simp [mul_comm]
  · unfold k
    rw [count_flip _ D (fun Y Q => Q ⊆ Y)]
    calc
      _ = ∑ _Q ∈ D, (X.card - 4) := by
        refine sum_congr rfl fun Q hQ => ?_
        obtain ⟨h,c⟩ := mem_powersetCard.mp (hd hQ)
        exact size_above X Q 4 h c
      _ = _ := by simp [mul_comm]
  · unfold d k
    rw [double_fibers _ D (fun T Q => T ⊆ Q),double_fibers _ D (fun Y Q => Q ⊆ Y)]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨a,b,h⟩ := mem_offDiag.mp hv
    exact same_overlap X v.1 v.2 (hd a) (hd b) h

theorem shadow_k {α : Type} [DecidableEq α] (X : Finset α) (D : Finset (Finset α))
    (hd : D ⊆ X.powersetCard 4) (Y : Finset α) (hy : Y ∈ X.powersetCard 5) :
    (D.filter fun Q => Q ⊆ Y).card ≤ 5 := by
  have hs : D.filter (fun Q => Q ⊆ Y) ⊆ Y.powersetCard 4 := by
    intro Q hQ
    obtain ⟨hq,h⟩ := mem_filter.mp hQ
    exact mem_powersetCard.mpr ⟨h,(mem_powersetCard.mp (hd hq)).2⟩
  have := card_le_card hs
  rw [card_powersetCard, (mem_powersetCard.mp hy).2] at this
  exact this

/-- Every three-subset of a four-set misses one point. -/
private theorem chord_erase {α : Type} [DecidableEq α] {Q T : Finset α}
    (hQ : Q.card = 4) (hT : T ∈ Q.powersetCard 3) :
    ∃ a ∈ Q, T = Q.erase a := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
  have strict : T ⊂ Q := ⟨sub,fun h => by have := card_le_card h; omega⟩
  obtain ⟨a,ha,sub'⟩ := ssubset_iff_exists_subset_erase.mp strict
  exact ⟨a,ha,eq_of_subset_of_card_le sub' (by rw [card_erase_of_mem ha]; omega)⟩

/-- For each base pair the double fibers of the completion color are
disjoint. Each bad four-set is the union of some base and a double fiber. -/
theorem chord_count {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    ((X.powersetCard 4).filter fun Q =>
      ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))).card ≤
      X.card.choose 2 * ((X.card - 2) / 2) := by
  let F (B : Finset α) (r : ℝ) := (X \ B).filter fun z => c (insert z B) = r
  let M (B : Finset α) := ((X \ B).image fun z => c (insert z B)).filter
    fun r => (F B r).card = 2
  let L (B : Finset α) := (M B).image fun r => B ∪ F B r
  have bound (B : Finset α) (hB : B ∈ X.powersetCard 2) :
      (L B).card ≤ (X.card - 2) / 2 := by
    obtain ⟨sub,hb⟩ := mem_powersetCard.mp hB
    have dis : (↑(M B) : Set ℝ).PairwiseDisjoint (F B) := by
      intro r _ s _ ne
      exact disjoint_left.mpr fun z hz hz' =>
        ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
    have small : (M B).biUnion (F B) ⊆ X \ B :=
      biUnion_subset.mpr (fun r _ => filter_subset _ _)
    apply le_trans (show (L B).card ≤ (M B).card from card_image_le)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have h := card_le_card small
    rw [card_biUnion dis, sum_congr rfl (fun r hr => (mem_filter.mp hr).2),
      sum_const, smul_eq_mul, card_sdiff_of_subset sub, hb] at h
    exact h
  have cover : ((X.powersetCard 4).filter fun Q =>
        ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) ⊆
      (X.powersetCard 2).biUnion L := by
    intro Q hQ
    obtain ⟨hQ,fail⟩ := mem_filter.mp hQ
    obtain ⟨sub,hq⟩ := mem_powersetCard.mp hQ
    by_contra no
    apply fail
    intro T ht U hu col
    by_contra ne
    obtain ⟨a,ha,rfl⟩ := chord_erase hq ht
    obtain ⟨b,hb,rfl⟩ := chord_erase hq hu
    have d : a ≠ b := fun e => ne (e ▸ rfl)
    let B := (Q.erase a).erase b
    have ma : a ∈ Q.erase b := mem_erase.mpr ⟨d,ha⟩
    have mb : b ∈ Q.erase a := mem_erase.mpr ⟨d.symm,hb⟩
    have sz : B.card = 2 := by
      unfold B
      rw [card_erase_of_mem mb,card_erase_of_mem ha,hq]
    have sb : B ⊆ X := (erase_subset _ _).trans ((erase_subset _ _).trans sub)
    have ia : insert a B = Q.erase b := by
      unfold B
      rw [erase_right_comm,insert_erase ma]
    have ib : insert b B = Q.erase a := insert_erase mb
    let r := c (Q.erase a)
    have fa : a ∈ F B r := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub ha,by simp [B]⟩,by rw [ia]; exact col.symm⟩
    have fb : b ∈ F B r := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub hb,by simp [B]⟩,by rw [ib]⟩
    have pair : ({a,b} : Finset α) ⊆ F B r := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    have eq : ({a,b} : Finset α) = F B r :=
      eq_of_subset_of_card_le pair (by rw [card_pair d]; exact lim B sb sz r)
    have mr : r ∈ M B := mem_filter.mpr
      ⟨mem_image.mpr ⟨a,(mem_filter.mp fa).1,(mem_filter.mp fa).2⟩,by rw [← eq,card_pair d]⟩
    apply no
    refine mem_biUnion.mpr ⟨B,mem_powersetCard.mpr ⟨sb,sz⟩,
      mem_image.mpr ⟨r,mr,?_⟩⟩
    rw [← eq, union_comm]
    simpa [ib] using (show insert a (insert b B) = Q by rw [ib,insert_erase ha])
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  simpa only [card_powersetCard,smul_eq_mul] using
    sum_le_card_nsmul (X.powersetCard 2) (fun B => (L B).card) ((X.card-2)/2) bound

end FiveCount

open Erdos827 EuclideanGeometry Finset
open scoped Classical

theorem distinct_of_inj {X Y : Finset ℝ²} {c : Finset ℝ² → ℝ}
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r)
    (yx : Y ⊆ X) (inj : Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) :
    HasDistinctCircumradii Y := by
  intro T ty U uy st su ne r hr hs
  apply ne
  exact inj (mem_powersetCard.mpr ⟨ty,st⟩) (mem_powersetCard.mpr ⟨uy,su⟩)
    (((track T (Subset.trans ty yx) st r).mpr hr).trans
      ((track U (Subset.trans uy yx) su r).mpr hs).symm)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R5
namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R5_H2_R1

open Finset OMA.R_Erdos827_erdos_827_variants_n_five_le_R5.FiveCount
open scoped Classical

namespace SixShadow

variable {α : Type} [DecidableEq α]

/-- Sum a weight over inclusions in either order. -/
theorem transpose (S F : Finset (Finset α)) (f : Finset α → Finset α → ℕ) :
    (∑ Q ∈ S, ∑ Y ∈ F with Q ⊆ Y, f Q Y) =
    ∑ Y ∈ F, ∑ Q ∈ S with Q ⊆ Y, f Q Y := by
  simp_rw [sum_filter]
  exact sum_comm

/-- Generalizes the four-set overlap equality in R5 by one free rank. -/
theorem same_multiplicity (j : ℕ) (X U V : Finset α)
    (hu : U ∈ X.powersetCard (j+1)) (hv : V ∈ X.powersetCard (j+1)) (ne : U ≠ V) :
    ((X.powersetCard j).filter fun T => T ⊆ U ∧ T ⊆ V).card =
    ((X.powersetCard (j+2)).filter fun Y => U ⊆ Y ∧ V ⊆ Y).card := by
  obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
  obtain ⟨vs,cv⟩ := mem_powersetCard.mp hv
  have s := card_inter_add_card_union U V
  have h4 : j+1 < (U ∪ V).card := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le subset_union_left (by omega : (U ∪ V).card ≤ U.card)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega : (U ∪ V).card ≤ V.card)).symm)
  have e : (X.powersetCard j).filter (fun T => T ⊆ U ∧ T ⊆ V) = (U ∩ V).powersetCard j := by
    rw [← below_inside X (U ∩ V) j (inter_subset_left.trans us)]
    exact filter_congr fun _ _ => subset_inter_iff.symm
  rw [e,card_powersetCard]
  by_cases h : (U ∪ V).card = j+2
  · rw [show (U ∩ V).card = j by omega, Nat.choose_self,eq_comm,card_eq_one]
    refine ⟨U ∪ V, ?_⟩
    ext Y
    simp only [mem_filter,mem_powersetCard,mem_singleton]
    constructor
    · rintro ⟨⟨_,cy⟩,uy,vy⟩
      exact (eq_of_subset_of_card_le (union_subset uy vy) (by omega)).symm
    · rintro rfl
      exact ⟨⟨union_subset us vs,h⟩,subset_union_left,subset_union_right⟩
  · rw [Nat.choose_eq_zero_of_lt (by omega : (U ∩ V).card < j),eq_comm, card_eq_zero]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨hy,uy,vy⟩ := mem_filter.mp hy
    have cy := (mem_powersetCard.mp hy).2
    have := card_le_card (union_subset uy vy)
    omega

/-- At any rank, move a weighted sum over neighbors from intersections
to unions. The diagonal contributes j+1 copies of the weight. -/
theorem adjacent_sum (j : ℕ) (X U : Finset α) (F : Finset (Finset α))
    (g : Finset α → ℕ) (hF : F ⊆ X.powersetCard (j+1)) (hu : U ∈ F) :
    (∑ T ∈ U.powersetCard j, ∑ V ∈ F with T ⊆ V, g V) =
    (∑ Z ∈ X.powersetCard (j+2) with U ⊆ Z, ∑ V ∈ F.erase U with V ⊆ Z, g V) +
      (j+1) * g U := by
  obtain ⟨us,cu⟩ := mem_powersetCard.mp (hF hu)
  rw [transpose _ _ (fun _ V => g V), ← sum_erase_add F _ hu]
  congr 1
  · rw [← transpose (F.erase U) _ (fun V _ => g V)]
    refine sum_congr rfl fun V hv => ?_
    obtain ⟨ne,vm⟩ := mem_erase.mp hv
    rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      ← below_inside X U j us, filter_filter,filter_filter,
      same_multiplicity j X U V (hF hu) (hF vm) (Ne.symm ne)]
  · rw [sum_const,smul_eq_mul,filter_true_of_mem (fun _ h => (mem_powersetCard.mp h).1),
      card_powersetCard,cu,Nat.choose_succ_self_right]

/-- Total degrees of the four triples of Q, expressed through the five-sets. -/
theorem degree_sum (X Q : Finset α) (S : Finset (Finset α))
    (hs : S ⊆ X.powersetCard 4) (hq : Q ∈ S) :
    (∑ T ∈ Q.powersetCard 3, (S.filter fun P => T ⊆ P).card) =
    (∑ Y ∈ X.powersetCard 5 with Q ⊆ Y, ((S.filter fun P => P ⊆ Y).card - 1)) + 4 := by
  have h := adjacent_sum 3 X Q S (fun _ => 1) hs hq
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [h]
  congr 1
  refine sum_congr rfl fun Y hy => ?_
  rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hq,(mem_filter.mp hy).2⟩)]

/-- A failed injectivity test supplies an unordered pair of equal-color
triangles. Each pair is counted once by taking the image into two-sets. -/
theorem positive_pair {C : Type} [DecidableEq C] (c : Finset α → C) (Q : Finset α)
    (bad : ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) :
    0 < (((Q.powersetCard 3).offDiag.filter fun p => c p.1 = c p.2).image
      fun p => ({p.1,p.2} : Finset (Finset α))).card := by
  unfold Set.InjOn at bad
  push Not at bad
  obtain ⟨T,hT,U,hU,eq,ne⟩ := bad
  apply card_pos.mpr
  exact ⟨_,mem_image.mpr ⟨(T,U),mem_filter.mpr
    ⟨mem_offDiag.mpr ⟨hT,hU,ne⟩,eq⟩,rfl⟩⟩

/-- Multiplicity version of the double-fiber argument of R5. -/
private theorem mass_erase {α : Type} [DecidableEq α] {Q T : Finset α}
    (hQ : Q.card = 4) (hT : T ∈ Q.powersetCard 3) :
    ∃ a ∈ Q, T = Q.erase a := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
  have strict : T ⊂ Q := ⟨sub,fun h => by have := card_le_card h; omega⟩
  obtain ⟨a,ha,sub'⟩ := ssubset_iff_exists_subset_erase.mp strict
  exact ⟨a,ha,eq_of_subset_of_card_le sub' (by rw [card_erase_of_mem ha]; omega)⟩

theorem chord_mass {C : Type} [DecidableEq C] (X : Finset α) (c : Finset α → C)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : C,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let U := fun Q : Finset α =>
      ((Q.powersetCard 3).offDiag.filter fun p => c p.1 = c p.2).image
        fun p => ({p.1,p.2} : Finset (Finset α))
    (∑ Q ∈ X.powersetCard 4, (U Q).card) ≤ X.card.choose 2 * ((X.card-2)/2) := by
  intro U
  let F (B : Finset α) (r : C) := (X \ B).filter fun z => c (insert z B) = r
  let M (B : Finset α) := ((X \ B).image fun z => c (insert z B)).filter
    fun r => (F B r).card = 2
  let L (B : Finset α) : Finset ((Q : Finset α) × Finset (Finset α)) :=
    (M B).image fun r => ⟨B ∪ F B r, (F B r).image fun z => insert z B⟩
  have bound (B : Finset α) (hB : B ∈ X.powersetCard 2) :
      (L B).card ≤ (X.card - 2) / 2 := by
    obtain ⟨sub,hb⟩ := mem_powersetCard.mp hB
    have dis : (↑(M B) : Set C).PairwiseDisjoint (F B) := by
      intro r _ s _ ne
      exact disjoint_left.mpr fun z hz hz' =>
        ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
    have small : (M B).biUnion (F B) ⊆ X \ B :=
      biUnion_subset.mpr (fun r _ => filter_subset _ _)
    apply le_trans (show (L B).card ≤ (M B).card from card_image_le)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have h := card_le_card small
    rw [card_biUnion dis, sum_congr rfl (fun r hr => (mem_filter.mp hr).2),
      sum_const, smul_eq_mul, card_sdiff_of_subset sub, hb] at h
    exact h
  have cover : (X.powersetCard 4).sigma U ⊆ (X.powersetCard 2).biUnion L := by
    rintro ⟨Q,A⟩ hQ
    obtain ⟨hm,hpair⟩ := mem_sigma.mp hQ
    change Q ∈ X.powersetCard 4 at hm
    change A ∈ U Q at hpair
    obtain ⟨⟨T,V⟩,hp,rfl⟩ := mem_image.mp hpair
    obtain ⟨hv,col⟩ := mem_filter.mp hp
    obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp hv
    change T ∈ Q.powersetCard 3 at ht
    change V ∈ Q.powersetCard 3 at hu
    change T ≠ V at ne
    change c T = c V at col
    obtain ⟨sub,hq⟩ := mem_powersetCard.mp hm
    obtain ⟨a,ha,rfl⟩ := mass_erase hq ht
    obtain ⟨b,hb,rfl⟩ := mass_erase hq hu
    have d : a ≠ b := fun e => ne (e ▸ rfl)
    let B := (Q.erase a).erase b
    have ma : a ∈ Q.erase b := mem_erase.mpr ⟨d,ha⟩
    have mb : b ∈ Q.erase a := mem_erase.mpr ⟨d.symm,hb⟩
    have sz : B.card = 2 := by
      unfold B
      rw [card_erase_of_mem mb,card_erase_of_mem ha,hq]
    have sb : B ⊆ X := (erase_subset _ _).trans ((erase_subset _ _).trans sub)
    have ia : insert a B = Q.erase b := by
      unfold B
      rw [erase_right_comm,insert_erase ma]
    have ib : insert b B = Q.erase a := insert_erase mb
    let r := c (Q.erase a)
    have fa : a ∈ F B r := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub ha,by simp [B]⟩,by rw [ia]; exact col.symm⟩
    have fb : b ∈ F B r := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub hb,by simp [B]⟩,by rw [ib]⟩
    have pair : ({a,b} : Finset α) ⊆ F B r := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    have eq : ({a,b} : Finset α) = F B r :=
      eq_of_subset_of_card_le pair (by rw [card_pair d]; exact lim B sb sz r)
    have mr : r ∈ M B := mem_filter.mpr
      ⟨mem_image.mpr ⟨a,(mem_filter.mp fa).1,(mem_filter.mp fa).2⟩,by rw [← eq,card_pair d]⟩
    refine mem_biUnion.mpr ⟨B,mem_powersetCard.mpr ⟨sb,sz⟩,
      mem_image.mpr ⟨r,mr,?_⟩⟩
    have eqQ : B ∪ F B r = Q := by
      rw [← eq, union_comm]
      simpa [ib] using (show insert a (insert b B) = Q by rw [ib,insert_erase ha])
    have eqA : (F B r).image (fun z => insert z B) = {Q.erase a,Q.erase b} := by
      rw [← eq,image_insert,image_singleton,ia,ib,pair_comm]
    dsimp only
    rw [eqQ,eqA]
  rw [← card_sigma]
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  simpa only [card_powersetCard,smul_eq_mul] using
    sum_le_card_nsmul (X.powersetCard 2) (fun B => (L B).card) ((X.card-2)/2) bound

end SixShadow

open Erdos827 EuclideanGeometry
theorem four_ne {b d u v : ℝ²} (size : ({b,d,u,v} : Finset ℝ²).card = 4) :
    b ≠ d ∧ b ≠ u ∧ b ≠ v ∧ d ≠ u ∧ d ≠ v ∧ u ≠ v := by
  have a : b ∉ ({d,u,v} : Finset ℝ²) := by
    intro m
    rw [insert_eq_of_mem m] at size
    have c := card_insert_le d ({u,v} : Finset ℝ²)
    have e := card_insert_le u ({v} : Finset ℝ²)
    rw [card_singleton] at e
    omega
  rw [card_insert_of_notMem a] at size
  have f : d ∉ ({u,v} : Finset ℝ²) := by
    intro m
    rw [insert_eq_of_mem m] at size
    have e := card_insert_le u ({v} : Finset ℝ²)
    rw [card_singleton] at e
    omega
  rw [card_insert_of_notMem f] at size
  have h : u ≠ v := by rintro rfl; simp at size
  simp only [mem_insert,mem_singleton,not_or] at a f
  exact ⟨a.1,a.2.1,a.2.2,f.1,f.2,h⟩

/-- Central inversion maps opposite triangles to one another. -/
theorem reflected_radius {X Q : Finset ℝ²} {s a b : ℝ²}
    (qs : Q ⊆ X) (cq : Q.card = 4) (ha : a ∈ Q) (hb : b ∈ Q) (ab : a+b = s)
    (symm : ∀ x ∈ Q, s - x ∈ Q)
    (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) :
    c (Q.erase a) = c (Q.erase b) := by
  have ca : (Q.erase a).card = 3 := by rw [card_erase_of_mem ha,cq]
  have cb : (Q.erase b).card = 3 := by rw [card_erase_of_mem hb,cq]
  apply (track _ ((erase_subset _ _).trans qs) ca _).mpr
  obtain ⟨o,ho⟩ := (track _ ((erase_subset _ _).trans qs) cb _).mp rfl
  refine ⟨s - o,?_⟩
  intro x hx
  obtain ⟨ne,xq⟩ := mem_erase.mp hx
  have xb : s - x ≠ b := by
    intro h
    apply ne
    rw [← ab] at h
    exact add_right_cancel (show x + b = a + b by
      calc
        _ = x + (a + b - x) := congrArg (x + ·) h.symm
        _ = _ := by abel)
  have eq := ho (s - x) (mem_erase.mpr ⟨xb,symm x xq⟩)
  rw [dist_eq_norm_sub,show s - x - o = s - o - x by abel,← dist_eq_norm_sub,dist_comm] at eq
  exact eq

/-- If there is a parallelogram in Q, at least two unordered pairs are
witnesses. This accounts for multiplicity even if all radii agree. -/
theorem parallelogram_mass {X : Finset ℝ²} {b d u v : ℝ²}
    (hQ : ({b,d,u,v} : Finset ℝ²) ∈ X.powersetCard 4)
    (bd : b ≠ d) (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v)
    (eq : b+d = u+v)
    (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) :
    let Q : Finset ℝ² := {b,d,u,v}
    1 < (((Q.powersetCard 3).offDiag.filter fun p => c p.1 = c p.2).image
        fun p => ({p.1,p.2} : Finset (Finset ℝ²))).card := by
  intro Q
  obtain ⟨qs,cq⟩ := mem_powersetCard.mp hQ
  have symm : ∀ x ∈ Q, b + d - x ∈ Q := by
    intro x hx
    simp only [Q,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · simpa only [add_sub_cancel_left] using (show d ∈ Q by simp [Q])
    · simpa only [add_sub_cancel_right] using (show b ∈ Q by simp [Q])
    · rw [eq,add_sub_cancel_left]
      simp [Q]
    · rw [eq,add_sub_cancel_right]
      simp [Q]
  let W := ((Q.powersetCard 3).offDiag.filter fun p => c p.1 = c p.2).image
      fun p => ({p.1,p.2} : Finset (Finset ℝ²))
  have pair : ∀ a ∈ Q, ∀ y ∈ Q, a ≠ y → a+y = b+d →
      ({Q.erase a,Q.erase y} : Finset (Finset ℝ²)) ∈ W := by
    intro a ha y hy ne e
    have m : ∀ x ∈ Q, Q.erase x ∈ Q.powersetCard 3 :=
      fun x hx => mem_powersetCard.mpr ⟨erase_subset ..,by rw [card_erase_of_mem hx,cq]⟩
    exact mem_image.mpr ⟨(Q.erase a,Q.erase y),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨m _ ha,m _ hy,fun h => ne ((erase_inj Q ha).mp h)⟩,
        reflected_radius qs cq ha hy e symm c track⟩,rfl⟩
  have hb : b ∈ Q := by simp [Q]
  have hu : u ∈ Q := by simp [Q]
  have hv : v ∈ Q := by simp [Q]
  apply one_lt_card.mpr
  refine ⟨_,pair b hb d (by simp [Q]) bd rfl,_,pair u hu v hv uv eq.symm,?_⟩
  intro same
  have hit : Q.erase b ∈ ({Q.erase u,Q.erase v} : Finset (Finset ℝ²)) :=
    same ▸ mem_insert_self ..
  rcases mem_insert.mp hit with i|i
  · exact bu ((erase_inj Q hb).mp i)
  · exact bv ((erase_inj Q hb).mp (mem_singleton.mp i))

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R5_H2_R1
open Finset Erdos827 EuclideanGeometry OMA.R_Erdos827_erdos_827_variants_n_five_le_R5_H2_R1
open scoped Classical

namespace SixPivot
/-- Reflect one center in the midpoint of a common chord. -/
theorem reflected_center {a b o p : ℝ²} {r : ℝ}
    (ab : a ≠ b) (op : o ≠ p)
    (ao : dist a o = r) (bo : dist b o = r)
    (ap : dist a p = r) (bp : dist b p = r) : o+p = a+b := by
  have one : ∀ x : ℝ², dist a x = r → dist b x = r → a+b-x = o ∨ a+b-x = p := by
    intro x ax bx
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) ab op
      ((dist_comm ..).trans ao) ((dist_comm ..).trans ap) _
      ((dist_comm ..).trans bo) ((dist_comm ..).trans bp)
    · rw [dist_eq_norm_sub,show a+b-x-b = a-x by abel,← dist_eq_norm_sub,ax]
    · rw [dist_eq_norm_sub,show a+b-x-a = b-x by abel,← dist_eq_norm_sub,bx]
  rcases one o ao bo with h|h
  · rcases one p ap bp with g|g
    · rw [← g]
      abel
    · exfalso
      apply op
      have hh : (2 : ℝ) • o = (2 : ℝ) • p := by
        rw [two_smul,two_smul,(sub_eq_iff_eq_add.mp h).symm,(sub_eq_iff_eq_add.mp g).symm]
      simpa [smul_smul] using congrArg (fun t : ℝ² => (2 : ℝ)⁻¹ • t) hh
  · rw [← h]
    abel

theorem center_pair {X : Set ℝ²} (gen : InGeneralPosition X)
    {a b u v o p : ℝ²} {r : ℝ}
    (ia : a ∈ X) (ib : b ∈ X) (iu : u ∈ X) (iv : v ∈ X)
    (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v)
    (ao : dist a o = r) (bo : dist b o = r) (uo : dist u o = r)
    (ap : dist a p = r) (bp : dist b p = r) (vp : dist v p = r) : o+p = a+b := by
  apply reflected_center ab _ ao bo ap bp
  rintro rfl
  let Q : Finset ℝ² := {a,b,u,v}
  have sub : (Q : Set ℝ²) ⊆ X := by
    intro x hx
    change x ∈ Q at hx
    simp only [Q,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have size : Q.card = 4 := card_eq_four.mpr ⟨_,_,_,_,ab,au,av,bu,bv,uv,rfl⟩
  apply gen.2 (Q : Set ℝ²) sub ((Set.ncard_coe_finset Q).trans size)
  refine ⟨o,r,?_⟩
  intro x hx
  change x ∈ Q at hx
  simp only [Q,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

theorem pivot_cycle :
    ∀ a b d u v : ℝ², InGeneralPosition {a,b,d,u,v} →
    ({b,d,u,v} : Finset ℝ²).card = 4 → a ∉ ({b,d,u,v} : Finset ℝ²) →
    ∀ r : ℝ, OnCircleOfRadius {a,b,u} r → OnCircleOfRadius {a,b,v} r →
    OnCircleOfRadius {a,d,u} r → OnCircleOfRadius {a,d,v} r → b + d = u + v := by
  intro a b d u v h size out r bu bv du dv
  obtain ⟨bd,b1,b2,d1,d2,uv⟩ := four_ne size
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨ab,ad,au,av⟩ := out
  obtain ⟨o,h₁⟩ := bu
  obtain ⟨p,h₂⟩ := bv
  obtain ⟨q,h₃⟩ := du
  obtain ⟨s,h₄⟩ := dv
  have op : o+p = a+b := center_pair h (by simp) (by simp) (by simp) (by simp) ab au av b1 b2 uv
    (h₁ a (by simp)) (h₁ b (by simp)) (h₁ u (by simp))
    (h₂ a (by simp)) (h₂ b (by simp)) (h₂ v (by simp))
  have qs : q+s = a+d := center_pair h (by simp) (by simp) (by simp) (by simp) ad au av d1 d2 uv
    (h₃ a (by simp)) (h₃ d (by simp)) (h₃ u (by simp))
    (h₄ a (by simp)) (h₄ d (by simp)) (h₄ v (by simp))
  have oq : o+q = a+u := center_pair h (by simp) (by simp) (by simp) (by simp) au ab ad b1.symm d1.symm bd
    (h₁ a (by simp)) (h₁ u (by simp)) (h₁ b (by simp))
    (h₃ a (by simp)) (h₃ u (by simp)) (h₃ d (by simp))
  have ps : p+s = a+v := center_pair h (by simp) (by simp) (by simp) (by simp) av ab ad b2.symm d2.symm bd
    (h₂ a (by simp)) (h₂ v (by simp)) (h₂ b (by simp))
    (h₄ a (by simp)) (h₄ v (by simp)) (h₄ d (by simp))
  apply add_left_cancel (a := a+a)
  calc
    _ = (a+b)+(a+d) := by abel
    _ = (a+u)+(a+v) := by rw [← op,← qs,← oq,← ps]; abel
    _ = _ := by abel

end SixPivot
open Finset
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5.FiveCount
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5_H2_R1
open scoped Classical

namespace CircumCount

variable {α : Type} [DecidableEq α] {C : Type} [DecidableEq C]
open SixShadow

/-- Triples extending a given pair with a specified color. -/
def extensions (X : Finset α) (c : Finset α → C) (B : Finset α) (r : C) :=
  (X.powersetCard 3).filter fun U => B ⊆ U ∧ c U = r

/-- A good four-set or a rainbow five-set, according to the size of Q. -/
def rainbow (c : Finset α → C) (Q : Finset α) :=
  Set.InjOn c (Q.powersetCard 3 : Set (Finset α))

def clean (c : Finset α → C) (Y : Finset α) := ∀ Q ∈ Y.powersetCard 4, rainbow c Q

/-- A clean repetition meeting at the indicated pivot. -/
def mates (c : Finset α → C) (a : α) (T U : Finset α) :=
  T ∩ U = {a} ∧ c T = c U ∧ clean c (T ∪ U)

noncomputable def partners (X : Finset α) (c : Finset α → C) (T : Finset α) (a : α) :=
  (X.powersetCard 3).filter fun U => mates c a T U

def mass (c : Finset α → C) (Q : Finset α) :=
  (((Q.powersetCard 3).offDiag.filter fun p => c p.1 = c p.2).image
    fun p => ({p.1,p.2} : Finset (Finset α))).card

def limit (X : Finset α) (c : Finset α → C) :=
  ∀ B ⊆ X, B.card = 2 → ∀ r : C, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2

theorem two_choices {X : Finset α} {c : Finset α → C} (lim : limit X c)
    (B : Finset α) (bs : B ⊆ X) (cb : B.card = 2) (r : C) :
    (extensions X c B r).card ≤ 2 := by
  let Z := (X \ B).filter fun z => c (insert z B) = r
  have sub : extensions X c B r ⊆ Z.image fun z => insert z B := by
    intro U hu
    obtain ⟨um,bu,col⟩ := mem_filter.mp hu
    have h : U ∈ ((X.powersetCard (2+1)).filter fun Y => B ⊆ Y) := mem_filter.mpr ⟨um,bu⟩
    rw [above_one X B 2 bs cb] at h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,col⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (lim B bs cb r))

theorem through {T : Finset α} (ct : T.card = 3) {a : α} (ha : a ∈ T) :
    ((T.powersetCard 2).filter fun B => a ∈ B).card = 2 := by
  have e : (T.powersetCard 2).filter (fun B => a ∈ B) =
      (T.powersetCard (1+1)).filter (fun B => ({a} : Finset α) ⊆ B) := by
    simp
  rw [e,size_above T {a} 1 (singleton_subset_iff.mpr ha) (card_singleton _),ct]

omit [DecidableEq C] in
theorem mates_symm {c : Finset α → C} {a : α} {T U : Finset α}
    (h : mates c a T U) : mates c a U T :=
  ⟨by rw [inter_comm,h.1],h.2.1.symm,by rw [union_comm]; exact h.2.2⟩

omit [DecidableEq C] in
theorem meets {a : α} {T U : Finset α} {c : Finset α → C} (h : mates c a T U) :
    a ∈ T ∧ a ∈ U := by
  have hi : a ∈ T ∩ U := by rw [h.1]; exact mem_singleton_self _
  exact mem_inter.mp hi

noncomputable def witnessCount (X : Finset α) (c : Finset α → C) :=
  ∑ T ∈ X.powersetCard 3, ∑ a ∈ T, (partners X c T a).card

noncomputable def cleanSets (X : Finset α) (c : Finset α → C) :=
  (X.powersetCard 5).filter fun Y => clean c Y

noncomputable def winners (X : Finset α) (c : Finset α → C) :=
  (X.powersetCard 5).filter fun Y => rainbow c Y

noncomputable def fourBad (X : Finset α) (c : Finset α → C) :=
  (X.powersetCard 4).filter fun Q => ¬ rainbow c Q

noncomputable def produced (X : Finset α) (c : Finset α → C) (T : Finset α) :=
  T.biUnion fun a => (partners X c T a).image fun U => T ∪ U

omit [DecidableEq C] in
theorem two_orders {X Y : Finset α} {c : Finset α → C}
    (h : Y ∈ cleanSets X c \ winners X c) :
    2 ≤ ((X.powersetCard 3).filter fun T => Y ∈ produced X c T).card := by
  obtain ⟨hY,neg⟩ := mem_sdiff.mp h
  obtain ⟨ym,cl⟩ := mem_filter.mp hY
  obtain ⟨ys,cy⟩ := mem_powersetCard.mp ym
  have bad : ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) :=
    fun f => neg (mem_filter.mpr ⟨ym,f⟩)
  unfold Set.InjOn at bad
  push Not at bad
  obtain ⟨T,ht,U,hu,eq,ne⟩ := bad
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
  obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
  have full : T ∪ U = Y := by
    apply eq_of_subset_of_card_le (union_subset ts us)
    by_contra! h
    obtain ⟨Q,tq,qs,cq⟩ := exists_subsuperset_card_eq (union_subset ts us)
      (show (T ∪ U).card ≤ 4 by omega) (show 4 ≤ Y.card by omega)
    exact ne (cl Q (mem_powersetCard.mpr ⟨qs,cq⟩)
      (mem_powersetCard.mpr ⟨subset_union_left.trans tq,ct⟩)
      (mem_powersetCard.mpr ⟨subset_union_right.trans tq,cu⟩) eq)
  have sum := card_inter_add_card_union T U
  rw [full] at sum
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (T ∩ U).card = 1 by omega)
  have ma : mates c a T U := ⟨ha,eq,by rw [full];exact cl⟩
  obtain ⟨at',au⟩ := meets ma
  have tm : T ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨ts.trans ys,ct⟩
  have um : U ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨us.trans ys,cu⟩
  have lo : ({T,U} : Finset (Finset α)) ⊆
      (X.powersetCard 3).filter fun V => Y ∈ produced X c V := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_filter.mpr ⟨tm,mem_biUnion.mpr
        ⟨a,at',mem_image.mpr ⟨U,mem_filter.mpr ⟨um,ma⟩,full⟩⟩⟩
    · exact mem_filter.mpr ⟨um,mem_biUnion.mpr
        ⟨a,au,mem_image.mpr ⟨T,mem_filter.mpr ⟨tm,mates_symm ma⟩,
          (union_comm U T).trans full⟩⟩⟩
  simpa [ne] using card_le_card lo

omit [DecidableEq C] in
theorem count_partners (X : Finset α) (c : Finset α → C) :
    2 * (cleanSets X c).card ≤ witnessCount X c + 2 * (winners X c).card := by
  let V := cleanSets X c \ winners X c
  have b : 2 * V.card ≤ witnessCount X c := calc
    _ = ∑ _Y ∈ V, 2 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ Y ∈ V, ((X.powersetCard 3).filter fun T => Y ∈ produced X c T).card :=
      sum_le_sum fun Y hY => two_orders hY
    _ = ∑ T ∈ X.powersetCard 3, (V.filter fun Y => Y ∈ produced X c T).card :=
      count_flip V _ (fun Y T => Y ∈ produced X c T)
    _ ≤ witnessCount X c := by
      refine sum_le_sum fun T _ => ?_
      have h : V.filter (fun Y => Y ∈ produced X c T) ⊆ produced X c T :=
        fun _ hy => (mem_filter.mp hy).2
      exact (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have := card_le_card_sdiff_add_card (s := cleanSets X c) (t := winners X c)
  unfold V at b
  omega

def clashes (c : Finset α → C) (Q : Finset α) :=
  (Q.powersetCard 3).offDiag.filter fun p => c p.1 = c p.2

def bill (S : Finset (Finset α)) (w : Finset α → ℕ) (X : Finset α) :=
  ∑ T ∈ X.powersetCard 3, w T * (S.filter fun Q => T ⊆ Q).card

def upperShadow (X : Finset α) (S : Finset (Finset α)) :=
  (X.powersetCard 5).filter fun Y => (S.filter fun Q => Q ⊆ Y).card ≠ 0

omit [DecidableEq C] in
/-- Count fives with no bad four and charge the rest to either group of bad fours. -/
theorem cover_fives (X : Finset α) (c : Finset α → C) (S : Finset (Finset α)) :
    X.card.choose 5 ≤ (cleanSets X c).card +
      ((X.powersetCard 5).filter fun Y => (S.filter fun Q => Q ⊆ Y).card ≠ 0).card +
      (X.card-4) * (fourBad X c \ S).card := by
  let R := fourBad X c \ S
  have hd : fourBad X c ⊆ X.powersetCard 4 := filter_subset _ _
  have hs : R ⊆ fourBad X c := sdiff_subset
  have size : (∑ Y ∈ X.powersetCard 5, (R.filter fun Q => Q ⊆ Y).card) =
      (X.card-4) * R.card := (shadows X R (hs.trans hd)).2.1
  unfold cleanSets
  rw [← size,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,
    ← card_powersetCard,card_eq_sum_ones (X.powersetCard 5)]
  refine sum_le_sum fun Y hy => ?_
  by_cases h : clean c Y
  · rw [if_pos h]; omega
  by_cases k : (S.filter fun Q => Q ⊆ Y).card ≠ 0
  · rw [if_pos k]; omega
  unfold clean at h
  push Not at h
  obtain ⟨Q,hQ,bad⟩ := h
  obtain ⟨qy,cq⟩ := mem_powersetCard.mp hQ
  have qd : Q ∈ fourBad X c := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨qy.trans (mem_powersetCard.mp hy).1,cq⟩,bad⟩
  have qr : Q ∈ R := mem_sdiff.mpr ⟨qd,fun qs => k (ne_of_gt
    (card_pos.mpr ⟨Q,mem_filter.mpr ⟨qs,qy⟩⟩))⟩
  have lower : 0 < (R.filter fun P => P ⊆ Y).card :=
    card_pos.mpr ⟨Q,mem_filter.mpr ⟨qr,qy⟩⟩
  omega

end CircumCount
open Finset Erdos827 EuclideanGeometry
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5_H2_R1
open scoped Classical

namespace CircumCount

noncomputable def sharedPairs (X : Finset ℝ²) : ℕ :=
  ∑ Q ∈ X.powersetCard 4,
    (((Q.powersetCard 3).offDiag.filter fun p =>
      ∃ r, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r).image
        fun p => ({p.1,p.2} : Finset (Finset ℝ²))).card

noncomputable def rainbowFives (X : Finset ℝ²) :=
  (X.powersetCard 5).filter HasDistinctCircumradii

/-- Translate the unordered pair count, committing to no particular radius function. -/
theorem shared_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) :
    sharedPairs X = ∑ Q ∈ X.powersetCard 4, mass c Q := by
  refine sum_congr rfl fun Q hQ => ?_
  have qs := (mem_powersetCard.mp hQ).1
  have h : ((Q.powersetCard 3).offDiag.filter fun p =>
          ∃ r, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r) =
      ((Q.powersetCard 3).offDiag.filter fun p => c p.1 = c p.2) := by
    refine filter_congr fun p hp => ?_
    obtain ⟨u,v,_⟩ := mem_offDiag.mp hp
    obtain ⟨us,cu⟩ := mem_powersetCard.mp u
    obtain ⟨vs,cv⟩ := mem_powersetCard.mp v
    simp only [← track _ (us.trans qs) cu,← track _ (vs.trans qs) cv]
    exact ⟨fun ⟨_,e,f⟩ => e.trans f.symm,fun h => ⟨_,h,rfl⟩⟩
  rw [h]
  rfl

end CircumCount
open Finset
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5.FiveCount
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5_H2_R1
open scoped Classical

namespace CircumCount
variable {α : Type} [DecidableEq α] {C : Type} [DecidableEq C]
open SixShadow

/- An undirected graph of degree at most two. Count paths of
length one or two, retaining their ordered endpoints. -/
section paths
variable {β : Type} [DecidableEq β]
def midpoints (F : Finset β) (g : β → Finset β) (p : β × β) :=
  F.filter fun z => p ∈ (g z).offDiag

theorem path_count (F : Finset β) (g : β → Finset β) (inside : ∀ t ∈ F, g t ⊆ F) :
    3 * (∑ t ∈ F, (g t).card) ≤ 2 * F.card + (∑ t ∈ F, (g t).card) +
      ∑ p ∈ F.offDiag, (midpoints F g p).card := by
  have cnt : (∑ p ∈ F.offDiag, (midpoints F g p).card) =
      ∑ t ∈ F, (g t).card * ((g t).card - 1) := by
    unfold midpoints
    rw [count_flip F.offDiag F (fun p t => p ∈ (g t).offDiag)]
    refine sum_congr rfl fun t ht => ?_
    have eq : F.offDiag.filter (fun p => p ∈ (g t).offDiag) = (g t).offDiag := by
      ext p
      rw [mem_filter,and_iff_right_iff_imp]
      intro h
      obtain ⟨u,v,ne⟩ := mem_offDiag.mp h
      exact mem_offDiag.mpr ⟨inside _ ht u,inside _ ht v,ne⟩
    rw [eq,offDiag_card]
    rw [Nat.mul_sub,Nat.mul_one]
  rw [cnt,show 2 * F.card = ∑ _t ∈ F, 2 by rw [sum_const,smul_eq_mul,mul_comm],mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  change 3 * (g t).card ≤ 2 + (g t).card + (g t).card * ((g t).card - 1)
  generalize (g t).card = d
  by_cases l : d ≤ 2
  · interval_cases d <;> decide
  have : 2*d ≤ d*(d-1) := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  omega
end paths

abbrev Flag (α : Type) := Finset α × α
def flags (X : Finset α) :=
  ((X.powersetCard 3) ×ˢ X).filter fun t => t.2 ∈ t.1

theorem in_flags {X : Finset α} {t : Flag α} :
    t ∈ flags X ↔ t.1 ∈ X.powersetCard 3 ∧ t.2 ∈ t.1 := by
  unfold flags
  rw [mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,(mem_powersetCard.mp h.1).1 h.2⟩,h.2⟩⟩

theorem flag_sum (X : Finset α) (f : Flag α → ℕ) :
    (∑ t ∈ flags X, f t) = ∑ T ∈ X.powersetCard 3, ∑ a ∈ T, f (T,a) := by
  unfold flags
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter]
  have E : X.filter (fun a => (T,a).2 ∈ (T,a).1) = T := by
    ext a
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => (mem_powersetCard.mp hT).1 h
  rw [E]

theorem flag_size (X : Finset α) :
    (flags X).card = 3 * X.card.choose 3 := by
  rw [card_eq_sum_ones,flag_sum]
  have g : (∑ T ∈ X.powersetCard 3, ∑ _a ∈ T, 1) =
      ∑ _T ∈ X.powersetCard 3, 3 := by
    refine sum_congr rfl fun T h => ?_
    rw [sum_const,smul_eq_mul,mul_one,(mem_powersetCard.mp h).2]
  rw [g,sum_const,smul_eq_mul,card_powersetCard,mul_comm]

/- The flags are triples with a chosen pivot. In a single fan,
two flags are adjacent if their triangles share a side. -/
def peers (c : Finset α → C) (t u : Flag α) :=
  t.2 = u.2 ∧ c t.1 = c u.1
def stepFan (c : Finset α → C) (t u : Flag α) :=
  peers c t u ∧ (t.1 ∩ u.1).card = 2
noncomputable def neighbors (X : Finset α) (c : Finset α → C) (t : Flag α) :=
  (flags X).filter fun u => stepFan c t u

omit [DecidableEq C] in
theorem step_symm {c : Finset α → C} {t u : Flag α} (h : stepFan c t u) :
    stepFan c u t :=
  ⟨⟨h.1.1.symm,h.1.2.symm⟩,by rw [inter_comm]; exact h.2⟩

omit [DecidableEq C] in
theorem step_ne {X : Finset α} {c : Finset α → C} {t u : Flag α}
    (ht : t ∈ flags X) (h : stepFan c t u) : t.1 ≠ u.1 := by
  intro e
  have f := h.2
  rw [← e,inter_self,(mem_powersetCard.mp (in_flags.mp ht).1).2] at f
  omega

omit [DecidableEq C] in
theorem step_chord {X : Finset α} {c : Finset α → C} {t u : Flag α}
    (ht : t ∈ flags X) (hu : u ∈ flags X) (h : stepFan c t u) :
    t.1 ∩ u.1 ∈ (t.1.powersetCard 2).filter fun B => t.2 ∈ B :=
  mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,h.2⟩,
    mem_inter.mpr ⟨(in_flags.mp ht).2,by rw [h.1.1]; exact (in_flags.mp hu).2⟩⟩

theorem fan_separate {X : Finset α} {c : Finset α → C} (lim : limit X c)
    {t u v : Flag α} (ht : t ∈ flags X) (hu : u ∈ neighbors X c t)
    (hv : v ∈ neighbors X c t) (eq : t.1 ∩ u.1 = t.1 ∩ v.1) : u = v := by
  obtain ⟨uq,su⟩ := mem_filter.mp hu
  obtain ⟨vq,sv⟩ := mem_filter.mp hv
  let B := t.1 ∩ u.1
  have sx := (mem_powersetCard.mp (in_flags.mp ht).1).1
  have small := two_choices lim B (inter_subset_left.trans sx) su.2 (c t.1)
  have t0 : t.1 ∈ extensions X c B (c t.1) :=
    mem_filter.mpr ⟨(in_flags.mp ht).1,inter_subset_left,rfl⟩
  have u0 : u.1 ∈ extensions X c B (c t.1) :=
    mem_filter.mpr ⟨(in_flags.mp uq).1,inter_subset_right,su.1.2.symm⟩
  have v0 : v.1 ∈ extensions X c B (c t.1) :=
    mem_filter.mpr ⟨(in_flags.mp vq).1,by unfold B; rw [eq]; exact inter_subset_right,sv.1.2.symm⟩
  refine Prod.ext ?_ (su.1.1.symm.trans sv.1.1)
  by_contra ne
  have big : ({t.1,u.1,v.1} : Finset (Finset α)) ⊆ extensions X c B (c t.1) := by
    simp only [insert_subset_iff,singleton_subset_iff,t0,u0,v0,and_self]
  have lt := (card_le_card big).trans small
  simp [step_ne ht su,step_ne ht sv,ne] at lt

theorem at_most_two {X : Finset α} {c : Finset α → C} (lim : limit X c)
    {t : Flag α} (ht : t ∈ flags X) : (neighbors X c t).card ≤ 2 := by
  rw [← through (mem_powersetCard.mp (in_flags.mp ht).1).2 (in_flags.mp ht).2]
  apply card_le_card_of_injOn (fun u : Flag α => t.1 ∩ u.1)
  · exact fun u hu => step_chord ht (mem_filter.mp hu).1 (mem_filter.mp hu).2
  exact fun _ hu _ hv eq => fan_separate lim ht hu hv eq

noncomputable def fanEnergy (X : Finset α) (c : Finset α → C) :=
  ((flags X).offDiag.filter fun p => peers c p.1 p.2).card

noncomputable def fanEdges (X : Finset α) (c : Finset α → C) :=
  (flags X).offDiag.filter fun p => stepFan c p.1 p.2

noncomputable def fanPartners (X : Finset α) (c : Finset α → C) :=
  (flags X).offDiag.filter fun p =>
    p.1.2 = p.2.2 ∧ mates c p.1.2 p.1.1 p.2.1

theorem ordered_count {β : Type} [DecidableEq β] (F : Finset β)
    (p : β → β → Prop) [DecidableRel p] :
    (F.offDiag.filter fun e => p e.1 e.2).card =
      ∑ t ∈ F, (F.filter fun u => t ≠ u ∧ p t u).card := by
  have h : F.offDiag.filter (fun e => p e.1 e.2) =
      (F ×ˢ F).filter fun e => e.1 ≠ e.2 ∧ p e.1 e.2 := by
    ext e
    simp only [mem_filter,mem_offDiag,mem_product]
    tauto
  rw [h,card_filter,sum_product]
  simp_rw [card_filter]

omit [DecidableEq C] in
theorem edge_sum (X : Finset α) (c : Finset α → C) :
    (fanEdges X c).card = ∑ t ∈ flags X, (neighbors X c t).card := by
  unfold fanEdges
  rw [ordered_count (flags X) (stepFan c)]
  refine sum_congr rfl fun t ht => congrArg card ?_
  ext u
  simp only [neighbors,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => step_ne ht h.2 (congrArg Prod.fst e),h.2⟩⟩

omit [DecidableEq C] in
theorem partner_sum (X : Finset α) (c : Finset α → C) :
    (fanPartners X c).card = witnessCount X c := by
  unfold fanPartners
  rw [ordered_count (flags X) (fun t u => t.2 = u.2 ∧ mates c t.2 t.1 u.1),flag_sum]
  refine sum_congr rfl fun T ht => sum_congr rfl fun a ha => ?_
  change ((flags X).filter fun u => (T,a) ≠ u ∧ a = u.2 ∧ mates c a T u.1).card =
    (partners X c T a).card
  have id : ((flags X).filter fun u => (T,a) ≠ u ∧ a = u.2 ∧ mates c a T u.1) =
      (partners X c T a).image (fun U => (U,a)) := by
    ext ⟨U,b⟩
    constructor
    · intro h
      obtain ⟨hu,_,e,m⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨U,mem_filter.mpr ⟨(in_flags.mp hu).1,m⟩,Prod.ext rfl e⟩
    intro h
    obtain ⟨V,hV,e⟩ := mem_image.mp h
    cases e
    obtain ⟨hv,m⟩ := mem_filter.mp hV
    refine mem_filter.mpr ⟨in_flags.mpr ⟨hv,(meets m).2⟩,?_,rfl,m⟩
    intro r
    have i : T = U := congrArg Prod.fst r
    have j := m.1
    rw [← i,inter_self] at j
    have x := (mem_powersetCard.mp ht).2
    rw [j,card_singleton] at x
    omega
  rw [id,card_image_of_injective]
  exact fun U V h => congrArg Prod.fst h

theorem directions_lower (c : Finset α → C) (Q : Finset α) :
    2 * mass c Q ≤ (clashes c Q).card := by
  let e := fun p : Finset α × Finset α => ({p.1,p.2} : Finset (Finset α))
  let A := clashes c Q
  let B := A.image e
  change 2 * B.card ≤ A.card
  calc
    _ = ∑ _b ∈ B, 2 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ b ∈ B, (A.filter fun p => e p = b).card := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨⟨T,U⟩,h,rfl⟩ := mem_image.mp hb
      obtain ⟨ofD,ec⟩ := mem_filter.mp h
      obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp ofD
      change T ≠ U at ne
      have sub : ({(T,U),(U,T)} : Finset (Finset α × Finset α)) ⊆
          A.filter (fun p => e p = e (T,U)) := by
        rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨h,rfl⟩,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu,ht,ne.symm⟩,ec.symm⟩,pair_comm _ _⟩⟩
      have j := card_le_card sub
      simpa [ne] using j
    _ = A.card := by
      rw [count_flip B A (fun b p => e p = b)]
      have one : ∀ p ∈ A, (B.filter fun b => e p = b).card = 1 := by
        intro p hp
        have h : e p ∈ B := mem_image_of_mem _ hp
        have eq : B.filter (fun b => e p = b) = {e p} := by
          ext x
          rw [mem_filter,mem_singleton]
          exact ⟨fun z => z.2.symm, by rintro rfl; exact ⟨h,rfl⟩⟩
        rw [eq,card_singleton]
      rw [sum_congr rfl one,sum_const,smul_eq_mul,mul_one]

theorem fours_join {Q T U : Finset α} (cq : Q.card = 4)
    (ht : T ∈ Q.powersetCard 3) (hu : U ∈ Q.powersetCard 3) (ne : T ≠ U) :
    T ∪ U = Q ∧ (T ∩ U).card = 2 := by
  obtain ⟨tq,ct⟩ := mem_powersetCard.mp ht
  obtain ⟨uq,cu⟩ := mem_powersetCard.mp hu
  have lt : 3 < (T ∪ U).card := by
    by_contra! lo
    exact ne ((eq_of_subset_of_card_le (subset_union_left (s₂ := U)) (by omega)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
  have eq := eq_of_subset_of_card_le (union_subset tq uq) (by omega)
  exact ⟨eq,by have := card_union_add_card_inter T U; rw [eq] at this; omega⟩

theorem edge_lower (X : Finset α) (c : Finset α → C) :
    4 * (∑ Q ∈ X.powersetCard 4, mass c Q) ≤ (fanEdges X c).card := by
  let V := fun Q => (clashes c Q).sigma (fun p => p.1 ∩ p.2)
  let S := (X.powersetCard 4).sigma V
  have low : 4 * (∑ Q ∈ X.powersetCard 4, mass c Q) ≤ S.card := by
    unfold S
    rw [card_sigma,mul_sum]
    refine sum_le_sum fun Q hQ => ?_
    have cq := (mem_powersetCard.mp hQ).2
    have two (p) (hp : p ∈ clashes c Q) : (p.1 ∩ p.2).card = 2 := by
      obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp (mem_filter.mp hp).1
      exact (fours_join cq ht hu ne).2
    unfold V
    rw [card_sigma,sum_congr rfl two,sum_const,smul_eq_mul]
    have := directions_lower c Q
    omega
  let f := fun p : (Σ _Q : Finset α, (Σ _t : Finset α × Finset α, α)) =>
    ((p.2.1.1,p.2.2),(p.2.1.2,p.2.2))
  have info : ∀ p ∈ S, p.2.1.1 ∪ p.2.1.2 = p.1 ∧ f p ∈ fanEdges X c := by
    rintro ⟨Q,⟨⟨T,U⟩,a⟩⟩ hp
    obtain ⟨hQ,s⟩ := mem_sigma.mp hp
    obtain ⟨qs,cq⟩ := mem_powersetCard.mp hQ
    obtain ⟨hc,ha⟩ := mem_sigma.mp s
    obtain ⟨ho,col⟩ := mem_filter.mp hc
    obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp ho
    obtain ⟨un,sz⟩ := fours_join cq ht hu ne
    exact ⟨un,mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨in_flags.mpr ⟨powersetCard_mono qs ht,(mem_inter.mp ha).1⟩,
       in_flags.mpr ⟨powersetCard_mono qs hu,(mem_inter.mp ha).2⟩,
       fun h => ne (congrArg Prod.fst h)⟩,⟨⟨rfl,col⟩,sz⟩⟩⟩
  refine low.trans (card_le_card_of_injOn f (fun p hp => (info p hp).2) ?_)
  rintro ⟨Q,⟨⟨T,U⟩,a⟩⟩ hp ⟨W,⟨⟨V,Z⟩,b⟩⟩ hq e
  change ((T,a),(U,a)) = ((V,b),(Z,b)) at e
  cases e
  have l : T ∪ U = Q := (info _ hp).1
  have r : T ∪ U = W := (info _ hq).1
  cases l.symm.trans r
  rfl

noncomputable def across (X : Finset α) (c : Finset α → C) (t u : Flag α) :=
  neighbors X c t ∩ neighbors X c u

omit [DecidableEq C] in
theorem midpoint_eq {X : Finset α} {c : Finset α → C} {t u : Flag α}
    (ht : t ∈ flags X) (hu : u ∈ flags X) (ne : t ≠ u) :
    midpoints (flags X) (neighbors X c) (t,u) = across X c t u := by
  ext v
  simp only [midpoints,neighbors,across,mem_filter,mem_offDiag,mem_inter,ht,hu,ne_eq,ne,
    and_true,true_and,not_false_eq_true]
  exact ⟨fun h => ⟨⟨h.1,step_symm h.2.1⟩,h.1,step_symm h.2.2⟩,
    fun h => ⟨h.1.1,step_symm h.1.2,step_symm h.2.2⟩⟩

theorem triple_union {T U V : Finset α} (cv : V.card = 3)
    (tc : T ⊆ V) (uc : U ⊆ V) (ct : T.card = 2) (cu : U.card = 2)
    (ne : T ≠ U) : T ∪ U = V := by
  apply eq_of_subset_of_card_le (union_subset tc uc)
  by_contra! small
  have p := eq_of_subset_of_card_le (subset_union_left (s₁ := T) (s₂ := U)) (by omega)
  have q := eq_of_subset_of_card_le (subset_union_right (s₁ := T) (s₂ := U)) (by omega)
  exact ne (p.trans q.symm)

theorem walk_inside {X : Finset α} {c : Finset α → C} (lim : limit X c)
    {t u v : Flag α} (ht : t ∈ flags X) (hu : u ∈ flags X) (ne : t ≠ u)
    (hv : v ∈ across X c t u) : v.1 ⊆ t.1 ∪ u.1 := by
  obtain ⟨lt,rt⟩ := mem_inter.mp hv
  obtain ⟨vf,tv⟩ := mem_filter.mp lt
  have uv := (mem_filter.mp rt).2
  have d : t.1 ∩ v.1 ≠ u.1 ∩ v.1 := by
    intro h
    apply ne
    apply fan_separate lim vf (mem_filter.mpr ⟨ht,step_symm tv⟩)
      (mem_filter.mpr ⟨hu,step_symm uv⟩)
    rwa [inter_comm, inter_comm v.1]
  have eq := triple_union (mem_powersetCard.mp (in_flags.mp vf).1).2
    inter_subset_right inter_subset_right tv.2 uv.2 d
  exact eq ▸ union_subset (inter_subset_left.trans subset_union_left)
    (inter_subset_left.trans subset_union_right)

omit [DecidableEq C] in
theorem edge_bad {X : Finset α} {c : Finset α → C} {t u : Flag α}
    (ht : t ∈ flags X) (hu : u ∈ flags X) (h : stepFan c t u) :
    t.1 ∪ u.1 ∈ fourBad X c := by
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp (in_flags.mp ht).1
  obtain ⟨us,cu⟩ := mem_powersetCard.mp (in_flags.mp hu).1
  have cq : (t.1 ∪ u.1).card = 4 := by
    have := card_union_add_card_inter t.1 u.1
    have := h.2
    omega
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset ts us,cq⟩,fun inj => ?_⟩
  exact step_ne ht h (inj (mem_powersetCard.mpr ⟨subset_union_left,ct⟩)
    (mem_powersetCard.mpr ⟨subset_union_right,cu⟩) h.1.2)

theorem walk_cost {X : Finset α} {c : Finset α → C} (lim : limit X c)
    {t u : Flag α} (ht : t ∈ flags X) (hu : u ∈ flags X) (ne : t ≠ u)
    (hv : (across X c t u).Nonempty) :
    peers c t u ∧ ¬ clean c (t.1 ∪ u.1) := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨lt,rt⟩ := mem_inter.mp hv
  obtain ⟨vf,tv⟩ := mem_filter.mp lt
  have uv := (mem_filter.mp rt).2
  refine ⟨⟨tv.1.1.trans uv.1.1.symm,tv.1.2.trans uv.1.2.symm⟩,fun cl => ?_⟩
  obtain ⟨q,neg⟩ := mem_filter.mp (edge_bad ht vf tv)
  have incl := union_subset (subset_union_left (s₁ := t.1) (s₂ := u.1)) (walk_inside lim ht hu ne hv)
  exact neg (cl _ (mem_powersetCard.mpr ⟨incl,(mem_powersetCard.mp q).2⟩))

noncomputable def trianglesAt (X : Finset α) (c : Finset α → C) :=
  (flags X).offDiag.filter fun p =>
    stepFan c p.1 p.2 ∧ (across X c p.1 p.2).Nonempty

noncomputable def squaresAt (X : Finset α) (c : Finset α → C) :=
  (flags X).offDiag.filter fun p =>
    ¬ stepFan c p.1 p.2 ∧ (across X c p.1 p.2).card = 2

theorem walk_bound {X : Finset α} {c : Finset α → C} (lim : limit X c) :
    witnessCount X c + 12 * (∑ Q ∈ X.powersetCard 4, mass c Q) ≤
      fanEnergy X c + 6 * X.card.choose 3 + (trianglesAt X c).card + (squaresAt X c).card := by
  let F := flags X
  let g := neighbors X c
  have cnt := path_count F g (fun t _ => filter_subset _ _)
  rw [← edge_sum] at cnt
  have tot : (fanPartners X c).card + (fanEdges X c).card +
      (∑ p ∈ F.offDiag, (midpoints F g p).card) ≤
      fanEnergy X c + (trianglesAt X c).card + (squaresAt X c).card := by
    unfold fanPartners fanEdges fanEnergy trianglesAt squaresAt
    simp only [card_filter,← sum_add_distrib,F]
    refine sum_le_sum ?_
    rintro ⟨t,u⟩ hp
    obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp hp
    change t ∈ flags X at ht
    change u ∈ flags X at hu
    change t ≠ u at ne
    dsimp only [g]
    rw [midpoint_eq ht hu ne]
    have lo : (across X c t u).card ≤ 2 :=
      (card_le_card inter_subset_left).trans (at_most_two lim ht)
    have comp : t.2 = u.2 ∧ mates c t.2 t.1 u.1 →
        peers c t u ∧ ¬ stepFan c t u ∧ clean c (t.1 ∪ u.1) := by
      rintro ⟨a,b⟩
      refine ⟨⟨a,b.2.1⟩,fun q => ?_,b.2.2⟩
      have := q.2
      rw [b.1,card_singleton] at this
      omega
    by_cases pos : (across X c t u).Nonempty
    · obtain ⟨peer,no⟩ := walk_cost lim ht hu ne pos
      have bad : ¬ (t.2 = u.2 ∧ mates c t.2 t.1 u.1) := fun h => no (comp h).2.2
      rw [if_neg bad,if_pos peer]
      by_cases j : stepFan c t u
      · have s : across X c t u ⊆ (neighbors X c t).erase u := by
          intro v hv
          refine mem_erase.mpr ⟨?_,(mem_inter.mp hv).1⟩
          intro h
          subst v
          exact step_ne hu (mem_filter.mp (mem_inter.mp hv).2).2 rfl
        have l := card_le_card s
        rw [card_erase_of_mem (show u ∈ neighbors X c t from mem_filter.mpr ⟨hu,j⟩)] at l
        have w := at_most_two lim ht
        simp only [j,pos,not_true_eq_false,false_and,and_self,if_true,if_false]
        omega
      rw [if_neg j]
      split_ifs <;> simp_all only [not_false_eq_true,true_and,and_true,false_and]
      all_goals omega
    have ze := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    rw [ze]
    by_cases h : t.2 = u.2 ∧ mates c t.2 t.1 u.1
    · rw [if_pos h,if_pos (comp h).1,if_neg (comp h).2.1]
      omega
    rw [if_neg h]
    by_cases st : stepFan c t u
    · rw [if_pos st,if_pos st.1]
      omega
    rw [if_neg st]
    omega
  rw [partner_sum] at tot
  have a := flag_size X
  have b := edge_lower X c
  change F.card = _ at a
  omega

theorem three_repeats {Q T U V : Finset α} {c : Finset α → C}
    (ht : T ∈ Q.powersetCard 3) (hu : U ∈ Q.powersetCard 3) (hv : V ∈ Q.powersetCard 3)
    (tu : T ≠ U) (tv : T ≠ V) (uv : U ≠ V)
    (one : c T = c U) (two : c T = c V) : 3 ≤ mass c Q := by
  let A : Finset (Finset (Finset α)) := {{T,U},{T,V},{U,V}}
  have inj₁ : ({T,U} : Finset (Finset α)) ≠ {T,V} := by
    intro h
    have e : U ∈ ({T,V} : Finset (Finset α)) := h ▸ (show U ∈ ({T,U} : Finset (Finset α)) by simp)
    simp [tu.symm,uv] at e
  have inj₂ : ({T,U} : Finset (Finset α)) ≠ {U,V} := by
    intro h
    have e : T ∈ ({U,V} : Finset (Finset α)) := h ▸ (show T ∈ ({T,U} : Finset (Finset α)) by simp)
    simp [tu,tv] at e
  have inj₃ : ({T,V} : Finset (Finset α)) ≠ {U,V} := by
    intro h
    have e : T ∈ ({U,V} : Finset (Finset α)) := h ▸ (show T ∈ ({T,V} : Finset (Finset α)) by simp)
    simp [tu,tv] at e
  have sz : A.card = 3 := by simp [A,inj₁,inj₂,inj₃]
  rw [← sz]
  apply card_le_card
  unfold A
  rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_image.mpr ⟨(T,U),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ht,hu,tu⟩,one⟩,rfl⟩,
    mem_image.mpr ⟨(T,V),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ht,hv,tv⟩,two⟩,rfl⟩,
    mem_image.mpr ⟨(U,V),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu,hv,uv⟩,one.symm.trans two⟩,rfl⟩⟩

theorem three_inside {X : Finset α} {c : Finset α → C} (lim : limit X c)
    {t u : Flag α} (h : (t,u) ∈ trianglesAt X c) :
    t.1 ∪ u.1 ∈ X.powersetCard 4 ∧ 3 ≤ mass c (t.1 ∪ u.1) := by
  obtain ⟨f,st,⟨v,hv⟩⟩ := mem_filter.mp h
  obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp f
  obtain ⟨l,r⟩ := mem_inter.mp hv
  obtain ⟨vf,sv⟩ := mem_filter.mp l
  have uv := (mem_filter.mp r).2
  have sub := walk_inside lim ht hu ne hv
  exact ⟨(mem_filter.mp (edge_bad ht hu st)).1,
    three_repeats (mem_powersetCard.mpr ⟨subset_union_left,(mem_powersetCard.mp (in_flags.mp ht).1).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right,(mem_powersetCard.mp (in_flags.mp hu).1).2⟩)
      (mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (in_flags.mp vf).1).2⟩)
      (step_ne ht st) (step_ne ht sv) (step_ne hu uv) st.1.2 sv.1.2⟩

theorem short_triangle_bound {X : Finset α} {c : Finset α → C} (lim : limit X c) :
    (trianglesAt X c).card ≤ 24 *
      ((X.powersetCard 4).filter fun Q => 3 ≤ mass c Q).card := by
  let D := ((X.powersetCard 4).filter fun Q => 3 ≤ mass c Q)
  let A (Q : Finset α) := ((Q.powersetCard 3).offDiag).sigma (fun p => p.1 ∩ p.2)
  let B (Q : Finset α) : Finset (Flag α × Flag α) :=
    (A Q).image fun p => ((p.1.1,p.2),(p.1.2,p.2))
  have sub : trianglesAt X c ⊆ D.biUnion B := by
    rintro ⟨t,u⟩ h
    obtain ⟨hq,cq⟩ := three_inside lim h
    obtain ⟨hd,st,_⟩ := mem_filter.mp h
    obtain ⟨ht,hu,_⟩ := mem_offDiag.mp hd
    refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hq,cq⟩,mem_image.mpr
      ⟨⟨(t.1,u.1),t.2⟩,mem_sigma.mpr ⟨mem_offDiag.mpr ⟨?_,?_,step_ne ht st⟩,
        mem_inter.mpr ⟨(in_flags.mp ht).2,?_⟩⟩,?_⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_union_left,(mem_powersetCard.mp (in_flags.mp ht).1).2⟩
    · exact mem_powersetCard.mpr ⟨subset_union_right,(mem_powersetCard.mp (in_flags.mp hu).1).2⟩
    · change t.2 ∈ u.1
      rw [show t.2 = u.2 from st.1.1]
      exact (in_flags.mp hu).2
    exact Prod.ext rfl (Prod.ext rfl st.1.1)
  have limQ : ∀ Q ∈ D, (B Q).card ≤ 24 := by
    intro Q hQ
    have cq := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
    refine card_image_le.trans ?_
    unfold A
    have each (p) (hp : p ∈ (Q.powersetCard 3).offDiag) : (p.1 ∩ p.2).card = 2 := by
      obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp hp
      exact (fours_join cq ht hu ne).2
    rw [card_sigma,sum_congr rfl each,sum_const,smul_eq_mul,offDiag_card,card_powersetCard,cq]
    decide
  have total := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum limQ))
  rw [sum_const,smul_eq_mul,mul_comm] at total
  exact total

end CircumCount
open Finset
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5.FiveCount
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5_H2_R1
open scoped Classical

namespace CircumCount
variable {α : Type} [DecidableEq α] {C : Type} [DecidableEq C]
open SixShadow

namespace Slice
variable {V : Type} [DecidableEq V]

-- Credit: @MonMothma1ABY for the rise and drop operators and their identities below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/Erdos835.johnson_chromaticNumber.R1.H2.R2.lean#L679-L802 (via LTS Wiki)
-- Operators on the subsets of one half of the ground set.
private def rise (f : Finset V → ℤ) (T : Finset V) := ∑ t ∈ T, f (T.erase t)
private def dropAt (A : Finset V) (g : Finset V → ℤ) (I : Finset V) := ∑ i ∈ A \ I, g (insert i I)

private lemma sum_lower (f : Finset V → ℤ) (T : Finset V) {r : ℕ} (tc : T.card = r + 1) :
    rise f T = ∑ I ∈ T.powersetCard r, f I := by
  apply sum_bij (fun t _ => T.erase t)
  · intro t ht
    exact mem_powersetCard.mpr ⟨erase_subset t T,by rw [card_erase_of_mem ht,tc];omega⟩
  · intro x hx y hy e
    by_contra ne
    have h : x ∈ T.erase y := mem_erase.mpr ⟨ne,hx⟩
    rw [← e] at h
    exact notMem_erase _ _ h
  · intro I hi
    obtain ⟨it,ic⟩ := mem_powersetCard.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ I).card by
      rw [card_sdiff_of_subset it,tc,ic];omega)
    obtain ⟨xt,xi⟩ := mem_sdiff.mp hx
    refine ⟨x,xt,?_⟩
    have b : I ⊆ T.erase x := fun y hy => mem_erase.mpr
      ⟨fun e => xi (e ▸ hy),it hy⟩
    exact (eq_of_subset_of_card_le b (by rw [card_erase_of_mem xt,tc,ic];omega)).symm
  · intro i hi
    rfl

private lemma sum_higher (A I : Finset V) (g : Finset V → ℤ) (ia : I ⊆ A)
    {r : ℕ} (ic : I.card = r) :
    dropAt A g I = ∑ T ∈ (A.powersetCard (r+1)).filter (fun T => I ⊆ T), g T := by
  apply sum_bij (fun i _ => insert i I)
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨a,ia⟩,
      by rw [card_insert_of_notMem b,ic]⟩,subset_insert _ _⟩
  · intro i hi j hj e
    have ij := mem_insert_self i I
    rw [e] at ij
    exact (mem_insert.mp ij).resolve_right (mem_sdiff.mp hi).2
  · intro T ht
    obtain ⟨h,it⟩ := mem_filter.mp ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T \ I).card by
      rw [card_sdiff_of_subset it,tc,ic]; omega)
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact ⟨i,mem_sdiff.mpr ⟨ta a,b⟩,eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨a,it⟩) (by rw [card_insert_of_notMem b,tc,ic])⟩
  · intro i hi
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/Erdos835.johnson_chromaticNumber.R1.H2.R2.lean#L728-L745 (via LTS Wiki)
private lemma adjoint (A : Finset V) (r : ℕ) (f g : Finset V → ℤ) :
    (∑ T ∈ A.powersetCard (r+1), rise f T * g T) =
      ∑ I ∈ A.powersetCard r, f I * dropAt A g I := by
  apply Eq.trans (b := ∑ T ∈ A.powersetCard (r+1), ∑ I ∈ A.powersetCard r,
    if I ⊆ T then f I * g T else 0)
  · apply sum_congr rfl
    intro T ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
    have e : T.powersetCard r = (A.powersetCard r).filter (fun I => I ⊆ T) := by
      ext I
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun x => ⟨⟨x.1.trans ta,x.2⟩,x.1⟩,fun x => ⟨x.2,x.1.2⟩⟩
    rw [sum_lower f T tc,e,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro I hi
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  rw [sum_higher A I g ia ic,mul_sum,sum_filter]

-- Off-diagonal terms in the two compositions agree. Their diagonal
-- multiplicities differ by the ground set size minus twice the level.
private lemma commute (A I : Finset V) (f : Finset V → ℤ) (ia : I ⊆ A) :
    dropAt A (rise f) I = ((A.card : ℤ) - 2*(I.card : ℤ)) * f I + rise (dropAt A f) I := by
  let h (i j : V) := f (insert i (I.erase j))
  have l : dropAt A (rise f) I = ((A \ I).card : ℤ)*f I + ∑ i ∈ A \ I, ∑ j ∈ I, h i j := by
    have eq : ((A \ I).card : ℤ) * f I = ∑ _i ∈ A \ I, f I := by
      rw [sum_const,nsmul_eq_mul]
    rw [eq,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have ni := (mem_sdiff.mp hi).2
    unfold rise
    rw [sum_insert ni,erase_insert ni]
    congr 1
    apply sum_congr rfl
    intro j hj
    have ji : j ≠ i := fun q => ni (q ▸ hj)
    unfold h
    rw [erase_insert_of_ne (Ne.symm ji)]
  have r : rise (dropAt A f) I = (I.card : ℤ)*f I + ∑ j ∈ I, ∑ i ∈ A \ I, h i j := by
    have eq : (I.card : ℤ)*f I = ∑ _j ∈ I, f I := by rw [sum_const,nsmul_eq_mul]
    rw [eq,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have b : A \ I.erase j = insert j (A \ I) := by
      ext i
      have ja := ia hj
      by_cases ij : i = j <;> simp [ij,ja]
    unfold dropAt
    rw [b,sum_insert (by simp [hj]),insert_erase hj]
  rw [l,r,sum_comm (s := A \ I),card_sdiff_of_subset ia,Nat.cast_sub (card_le_card ia)]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/Erdos835.johnson_chromaticNumber.R1.H2.R2.lean#L781-L790 (via LTS Wiki)
private lemma edge_pair (A : Finset V) (r : ℕ) (f g : Finset V → ℤ) :
    (∑ T ∈ A.powersetCard (r+1), rise f T * rise g T) =
      ((A.card : ℤ) - 2*(r : ℤ)) * (∑ I ∈ A.powersetCard r, f I * g I) +
      (∑ I ∈ A.powersetCard r, f I * rise (dropAt A g) I) := by
  rw [adjoint,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro I hi
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  rw [commute A I g ia,ic]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/Erdos835.johnson_chromaticNumber.R1.H2.R2.lean#L792-L802 (via LTS Wiki)
private lemma edge_next (A : Finset V) (r : ℕ) (f g : Finset V → ℤ) :
    (∑ T ∈ A.powersetCard (r+1+1), rise f T * rise g T) =
      ((A.card : ℤ) - 2*((r+1 : ℕ) : ℤ)) * (∑ I ∈ A.powersetCard (r+1), f I * g I) +
      (∑ I ∈ A.powersetCard r, dropAt A f I * dropAt A g I) := by
  rw [edge_pair]
  congr 1
  conv_lhs => arg 2; ext I; rw [mul_comm]
  rw [adjoint]
  apply sum_congr rfl
  intro I _
  rw [mul_comm]

private theorem drop_total (A : Finset V) (r : ℕ) (f : Finset V → ℤ)
    (zero : ∑ S ∈ A.powersetCard (r+1), f S = 0) :
    ∑ I ∈ A.powersetCard r, dropAt A f I = 0 := by
  have adj := adjoint A r (fun _ => 1) f
  simp only [one_mul] at adj
  rw [← adj]
  calc
    _ = ∑ T ∈ A.powersetCard (r+1), (((r+1:ℕ):ℤ) * f T) := by
      refine sum_congr rfl fun T ht => ?_
      simp [rise,(mem_powersetCard.mp ht).2]
    _ = 0 := by rw [← mul_sum,zero,mul_zero]

private theorem drop_norm (A : Finset V) (r : ℕ) (f : Finset V → ℤ)
    (K : ℤ) (pos : 0 < K)
    (bound : (∑ T ∈ A.powersetCard (r+1), rise (dropAt A f) T * rise (dropAt A f) T) ≤
      K * ∑ I ∈ A.powersetCard r, dropAt A f I * dropAt A f I) :
    (∑ I ∈ A.powersetCard r, dropAt A f I * dropAt A f I) ≤
      K * ∑ T ∈ A.powersetCard (r+1), f T * f T := by
  let g := rise (dropAt A f)
  have sq : 2*K*(∑ T ∈ A.powersetCard (r+1), g T * f T) ≤
      (∑ T ∈ A.powersetCard (r+1), g T * g T) +
      K^2 * ∑ T ∈ A.powersetCard (r+1), f T * f T := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    nlinarith only [sq_nonneg (g T - K*f T)]
  unfold g at sq
  rw [adjoint] at sq
  apply le_of_mul_le_mul_left _ pos
  linarith only [sq,bound]

private theorem centered (A : Finset V) (r : ℕ) (hr : 1 ≤ r) (small : r < A.card)
    (f : Finset V → ℤ) (zero : ∑ S ∈ A.powersetCard r, f S = 0) :
    (∑ T ∈ A.powersetCard (r+1), rise f T * rise f T) ≤
      (r:ℤ) * ((A.card:ℤ) - r - 1) * ∑ S ∈ A.powersetCard r, f S * f S := by
  induction r,hr using Nat.le_induction generalizing f with
  | base =>
    have h := drop_total A 0 f zero
    rw [powersetCard_zero,sum_singleton] at h
    rw [edge_next A 0,powersetCard_zero,sum_singleton,h]
    push_cast
    exact le_of_eq (by ring)
  | succ k hk ih =>
    have p : 0 < (k:ℤ)*((A.card:ℤ) - k - 1) := mul_pos (by omega) (by omega)
    have b := drop_norm A k f _ p
      (ih (by omega) _ (drop_total A k f zero))
    rw [edge_next A k]
    push_cast
    linarith only [b]

/-- Upper incidence on the r-subsets of a finite set, for integer functions
of mean zero. Squared operator norm at most r(n-r-1). -/
theorem upper_incidence (A : Finset V) (r : ℕ) (hr : 1 ≤ r) (small : r < A.card)
    (f : Finset V → ℤ) (zero : ∑ S ∈ A.powersetCard r, f S = 0) :
    (∑ T ∈ A.powersetCard (r+1), (∑ S ∈ T.powersetCard r, f S)^2) ≤
      (r:ℤ) * ((A.card:ℤ) - r - 1) * ∑ S ∈ A.powersetCard r, (f S)^2 := by
  simp_rw [sq]
  refine le_trans (le_of_eq ?_) (centered A r hr small f zero)
  exact sum_congr rfl fun T ht => by rw [sum_lower f T (mem_powersetCard.mp ht).2]

theorem count_up (A : Finset V) (r : ℕ) (f : Finset V → ℤ) :
    (∑ Q ∈ A.powersetCard (r+1), ∑ T ∈ Q.powersetCard r, f T) =
      ((A.card - r : ℕ) : ℤ) * ∑ T ∈ A.powersetCard r, f T := by
  have h := adjoint A r f (fun _ => 1)
  simp only [mul_one] at h
  calc
    _ = ∑ Q ∈ A.powersetCard (r+1), rise f Q := by
      exact sum_congr rfl fun Q hQ => (sum_lower _ _ (mem_powersetCard.mp hQ).2).symm
    _ = _ := by
      rw [h,mul_sum]
      refine sum_congr rfl fun I hi => ?_
      simp [dropAt,card_sdiff_of_subset (mem_powersetCard.mp hi).1,
        (mem_powersetCard.mp hi).2,mul_comm]

private theorem on_subset {ι : Type} [DecidableEq ι] (S D : Finset ι)
    (a b : ℤ) :
    (∑ T ∈ S, ((if T ∈ D then a else 0) - b)) =
      ((S.filter fun T => T ∈ D).card : ℤ)*a - S.card*b ∧
    (∑ T ∈ S, ((if T ∈ D then a else 0) - b)^2) =
      ((S.filter fun T => T ∈ D).card : ℤ) * (a^2-2*a*b) + S.card*b^2 := by
  constructor
  · rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  · calc
      _ = ∑ T ∈ S, ((if T ∈ D then a^2-2*a*b else 0) + b^2) := by
        refine sum_congr rfl fun T _ => ?_
        by_cases h : T ∈ D <;> simp only [h, ↓reduceIte] <;> ring
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]

private theorem slice_card {D : Finset (Finset V)} {A : Finset V} {r : ℕ}
    (sub : D ⊆ A.powersetCard r) (Q : Finset V) :
    (Q.powersetCard r).filter (· ∈ D) = D.filter (· ⊆ Q) := by
  ext T
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,(mem_powersetCard.mp (sub h.1)).2⟩,h.1⟩⟩

/-- Edge expansion for a family of r-subsets. For a larger set Q, each of
its faces in D can exchange one point to reach each face outside D.
Every such directed edge occurs at its unique union Q. -/
theorem johnson_cut (A : Finset V) (r : ℕ) (hr : 1 ≤ r) (small : r < A.card)
    (D : Finset (Finset V)) (sub : D ⊆ A.powersetCard r) :
    let c := A.card.choose r
    let h := fun Q => (D.filter fun T => T ⊆ Q).card
    A.card * D.card * (c-D.card) ≤ c * ∑ Q ∈ A.powersetCard (r+1), h Q * (r+1-h Q) := by
  intro c h
  let f := fun T => (if T ∈ D then (c:ℤ) else 0) - D.card
  have ids := on_subset (A.powersetCard r) D c D.card
  have dc : (A.powersetCard r).filter (· ∈ D) = D := by
    ext T
    exact mem_filter.trans ⟨fun t => t.2,fun t => ⟨sub t,t⟩⟩
  rw [dc,card_powersetCard] at ids
  have mean : ∑ T ∈ A.powersetCard r, f T = 0 := ids.1.trans (by unfold c; ring)
  have norm : ∑ T ∈ A.powersetCard r, (f T)^2 =
      (c:ℤ) * D.card * ((c:ℤ)-D.card) := ids.2.trans (by unfold c; ring)
  have edge (Q) (hq : Q ∈ A.powersetCard (r+1)) :
      (∑ T ∈ Q.powersetCard r, f T)^2 + (c:ℤ)^2 * ((h Q * (r+1-h Q) : ℕ):ℤ) =
        ((r:ℤ)+1) * ∑ T ∈ Q.powersetCard r, (f T)^2 := by
    have fq := on_subset (Q.powersetCard r) D c D.card
    have ce : (Q.powersetCard r).card = r+1 := by
      rw [card_powersetCard,(mem_powersetCard.mp hq).2,Nat.choose_succ_self_right]
    have lim : h Q ≤ r+1 := by
      simpa only [ce,slice_card sub Q] using card_filter_le (Q.powersetCard r) (· ∈ D)
    rw [ce,slice_card sub Q] at fq
    unfold f
    rw [fq.1,fq.2,Nat.cast_mul,Nat.cast_sub lim]
    unfold h
    push_cast
    ring
  have e := sum_congr (s₁ := A.powersetCard (r+1)) rfl edge
  rw [sum_add_distrib,← mul_sum,← mul_sum,count_up A r (fun T => (f T)^2),
    norm,Nat.cast_sub small.le] at e
  have u := upper_incidence A r hr small f mean
  rw [norm] at u
  have pc : 0 < (c : ℤ) := by exact_mod_cast (Nat.choose_pos small.le)
  have bd : D.card ≤ c := by simpa only [card_powersetCard] using card_le_card sub
  suffices w : (A.card:ℤ)*D.card*((c:ℤ)-D.card) ≤ (c:ℤ) *
      ∑ Q ∈ A.powersetCard (r+1), ((h Q * (r+1-h Q) : ℕ):ℤ) by
    rw [← Nat.cast_sub bd] at w
    exact_mod_cast w
  apply le_of_mul_le_mul_left _ pc
  linarith only [e,u]

private theorem cut_scalar (a b : ℕ) (size : a ≤ 84)
    (lo : 9*a*(84-a) ≤ 84*b) (hi : b+18*a ≤ 1296) : 15*a ≤ 7*b := by
  have e : a*(84-a) + a*a = 84*a := by
    rw [← mul_add,Nat.sub_add_cancel size,mul_comm]
  rw [mul_assoc] at lo
  have w : a ≤ 64 := by
    by_contra! h
    have p : a*a + 65*84 ≤ (65+84)*a := by
      nlinarith only [h,size]
    omega
  have p := Nat.mul_le_mul_left a (show 20 ≤ 84-a by omega)
  omega

/-- On nine points, suppose the immediate upper shadow of a family
of triples has at most 108 members. At least 15/7 swaps per triple
leave the family, on average. -/
theorem nine_cut (A : Finset V) (ca : A.card = 9)
    (S : Finset (Finset V)) (small : S.card ≤ 108)
    (D : Finset (Finset V)) (sub : D ⊆ A.powersetCard 3)
    (touch : ∀ Q ∈ A.powersetCard 4, ∀ T ∈ D, T ⊆ Q → Q ∈ S) :
    let h := fun Q => (D.filter fun T => T ⊆ Q).card
    15 * D.card ≤ 7 * ∑ Q ∈ A.powersetCard 4, h Q * (4-h Q) := by
  intro h
  have gap := johnson_cut A 3 (by decide) (by omega) D sub
  have size := card_le_card sub
  rw [card_powersetCard,ca,show Nat.choose 9 3 = 84 by decide] at size
  rw [ca,show Nat.choose 9 3 = 84 by decide] at gap
  refine cut_scalar _ _ size gap ?_
  have sumh : (∑ Q ∈ A.powersetCard 4, h Q) = 6*D.card := by
    unfold h
    rw [count_flip (A.powersetCard 4) D (fun Q T => T ⊆ Q)]
    calc
      _ = ∑ _T ∈ D, 6 := by
        refine sum_congr rfl fun T ht => ?_
        obtain ⟨ts,ct⟩ := mem_powersetCard.mp (sub ht)
        rw [size_above A T 3 ts ct,ca]
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have each (Q) (hq : Q ∈ A.powersetCard 4) :
      h Q * (4-h Q) + 3*h Q ≤ if Q ∈ S then 12 else 0 := by
    have lim : h Q ≤ 4 := by
      have q := card_filter_le (Q.powersetCard 3) (· ∈ D)
      rw [slice_card sub Q,card_powersetCard,(mem_powersetCard.mp hq).2] at q
      exact q
    split
    · generalize h Q = x at *
      interval_cases x <;> decide
    · rename_i out
      have emp : h Q = 0 := by
        refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun T ht => ?_)
        exact out (touch Q hq T (mem_filter.mp ht).1 (mem_filter.mp ht).2)
      simp [emp]
  have w := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,sumh,← sum_filter,sum_const,smul_eq_mul] at w
  have incl : (A.powersetCard 4).filter (· ∈ S) ⊆ S := fun _ i => (mem_filter.mp i).2
  have := card_le_card incl
  omega

end Slice

namespace Completion
open Slice

private theorem directed {β γ : Type} (F : Finset β) (Z : Finset γ)
    (P : γ → β → Prop) [∀ z t, Decidable (P z t)] :
    (∑ z ∈ Z, (F.filter (P z)).card * (F.card - (F.filter (P z)).card)) =
      ∑ t ∈ F, ∑ u ∈ F, (Z.filter fun z => P z t ∧ ¬ P z u).card := by
  simp_rw [show ∀ t u, (Z.filter fun z => P z t ∧ ¬ P z u).card =
      ∑ z ∈ Z, if P z t ∧ ¬ P z u then 1 else 0 from fun t u => card_filter ..]
  rw [sum_comm (s := F)]
  conv_rhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm (s := F)]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_product F F (fun p => if P z p.2 ∧ ¬ P z p.1 then 1 else 0),← card_filter]
  have eq : (F ×ˢ F).filter (fun t => P z t.2 ∧ ¬ P z t.1) =
      (F.filter fun t => ¬ P z t) ×ˢ F.filter (P z) := by
    ext t
    simp only [mem_filter,mem_product]
    tauto
  have h := card_filter_add_card_filter_not (s:=F) (p:=P z)
  rw [eq,card_product,mul_comm]
  congr 1
  omega

private theorem cost_pair (X Q L M : Finset α) (l : L ⊆ X) (m : M ⊆ X)
    (ql : Q ⊆ L) (qm : Q ⊆ M) :
    ((X.powersetCard 9).filter fun Z => L = Z ∧ ¬ M = Z).card +
    ((X.powersetCard 9).filter fun Z => M = Z ∧ ¬ L = Z).card ≤
    ((X \ Q).filter fun x => x ∈ L ∧ x ∉ M).card +
    ((X \ Q).filter fun x => x ∈ M ∧ x ∉ L).card := by
  have charge (U V : Finset α) (su : U ⊆ X) (qv : Q ⊆ V) :
      (X \ Q).filter (fun x => x ∈ U ∧ x ∉ V) = U \ V := by
    ext x
    simp only [mem_filter,mem_sdiff]
    exact ⟨And.right,fun h => ⟨⟨su h.1,fun hq => h.2 (qv hq)⟩,h⟩⟩
  rw [charge L M l qm,charge M L m ql]
  by_cases pair : L = M
  · subst M; simp
  have paid (U V : Finset α) (s : U ⊆ X) (ne : U ≠ V) :
      ((X.powersetCard 9).filter fun Z => U = Z ∧ ¬ V = Z).card =
        if U.card = 9 then 1 else 0 := by
    split
    · rename_i h
      refine card_eq_one.mpr ⟨U,?_⟩
      ext W
      simp only [mem_filter,mem_powersetCard,mem_singleton]
      exact ⟨fun a => a.2.1.symm,by rintro rfl; exact ⟨⟨s,h⟩,rfl,ne.symm⟩⟩
    · rename_i h
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
      intro Z hz
      obtain ⟨w,rfl,_⟩ := mem_filter.mp hz
      exact h (mem_powersetCard.mp w).2
  rw [paid L M l pair,paid M L m (Ne.symm pair)]
  have low (U V : Finset α) (ne : U ≠ V) (c : V.card ≤ U.card) : 0 < (U \ V).card := by
    exact card_pos.mpr (sdiff_nonempty.mpr fun s => ne (eq_of_subset_of_card_le s c))
  have a := low L M pair
  have b := low M L (Ne.symm pair)
  split_ifs <;> omega

/-- Charge cuts of the label classes of size nine to unequal membership
in completion sets. Unequal labels of the same size pay in both directions. -/
theorem label_cost {β : Type} (F : Finset β) (X Q : Finset α) (L : β → Finset α)
    (box : ∀ T ∈ F, Q ⊆ L T ∧ L T ⊆ X) :
    let h := fun Z => (F.filter fun T => L T = Z).card
    let r := fun x => (F.filter fun T => x ∈ L T).card
    (∑ Z ∈ X.powersetCard 9, h Z * (F.card - h Z)) ≤
      ∑ x ∈ X \ Q, r x * (F.card - r x) := by
  intro h r
  unfold h r
  rw [directed F (X.powersetCard 9) (fun Z T => L T = Z),
    directed F (X \ Q) (fun x T => x ∈ L T)]
  let i := fun T U => ((X.powersetCard 9).filter fun Z => L T = Z ∧ ¬ L U = Z).card
  let j := fun T U => ((X \ Q).filter fun x => x ∈ L T ∧ x ∉ L U).card
  have pair : (∑ T ∈ F, ∑ U ∈ F, (i T U + i U T)) ≤ ∑ T ∈ F, ∑ U ∈ F, (j T U + j U T) := by
    refine sum_le_sum fun T ht => sum_le_sum fun U hu => ?_
    exact cost_pair X Q _ _ (box T ht).2 (box U hu).2 (box T ht).1 (box U hu).1
  have twice (u : β → β → ℕ) : (∑ T ∈ F, ∑ U ∈ F, (u T U + u U T)) =
      2 * ∑ T ∈ F, ∑ U ∈ F, u T U := by
    simp_rw [sum_add_distrib]
    rw [two_mul]
    congr 1
    exact sum_comm
  rw [twice,twice] at pair
  exact Nat.le_of_mul_le_mul_left pair (by decide)

def region (X : Finset α) (S : Finset (Finset α)) (T : Finset α) : Finset α :=
  T ∪ ((X \ T).filter fun x => insert x T ∈ S)

theorem boxed {X Q : Finset α} {S : Finset (Finset α)} (hs : S ⊆ X.powersetCard 4)
    (hq : Q ∈ S) (T : Finset α) (ht : T ∈ Q.powersetCard 3) :
    Q ⊆ region X S T ∧ region X S T ⊆ X := by
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
  obtain ⟨qs,cq⟩ := mem_powersetCard.mp (hs hq)
  refine ⟨fun x hx => ?_,union_subset (ts.trans qs) ((filter_subset ..).trans sdiff_subset)⟩
  by_cases xt : x ∈ T
  · exact mem_union_left _ xt
  have eq := eq_of_subset_of_card_le (insert_subset hx ts) (by rw [card_insert_of_notMem xt,ct,cq])
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨qs hx,xt⟩,eq.symm ▸ hq⟩)

theorem outside {X T : Finset α} {S : Finset (Finset α)}
    {x : α} (hx : x ∈ X) (ne : x ∉ T) :
    x ∈ region X S T ↔ insert x T ∈ S := by simp [region,hx,ne]

theorem region_size {X T : Finset α} {S : Finset (Finset α)}
    (hs : S ⊆ X.powersetCard 4) (ht : T ∈ X.powersetCard 3) :
    (region X S T).card = 3 + (S.filter (T ⊆ ·)).card := by
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
  have dis : Disjoint T ((X \ T).filter fun x => insert x T ∈ S) :=
    disjoint_left.mpr fun _ h he => (mem_sdiff.mp (mem_filter.mp he).1).2 h
  unfold region
  rw [card_union_of_disjoint dis,ct]
  congr 1
  apply card_bij (fun x _ => insert x T)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,subset_insert ..⟩
  · intro x hx y hy eq
    have m : x ∈ insert y T := eq ▸ mem_insert_self x T
    exact (mem_insert.mp m).resolve_right (mem_sdiff.mp (mem_filter.mp hx).1).2
  · intro Q hQ
    obtain ⟨hq,tq⟩ := mem_filter.mp hQ
    obtain ⟨qs,cq⟩ := mem_powersetCard.mp (hs hq)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q \ T).card by rw [card_sdiff_of_subset tq,cq,ct]; decide)
    obtain ⟨xq,xt⟩ := mem_sdiff.mp hx
    have eq := eq_of_subset_of_card_le (insert_subset xq tq) (by rw [card_insert_of_notMem xt,ct,cq])
    exact ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨qs xq,xt⟩,eq.symm ▸ hq⟩,eq⟩

theorem across {X Q : Finset α} {S : Finset (Finset α)} (hs : S ⊆ X.powersetCard 4)
    (hq : Q ∈ S) {x : α} (hx : x ∈ X \ Q) :
    ((Q.powersetCard 3).filter (fun T => x ∈ region X S T)).card =
      (S.filter (· ⊆ insert x Q)).card - 1 := by
  obtain ⟨xm,xq⟩ := mem_sdiff.mp hx
  obtain ⟨qs,cq⟩ := mem_powersetCard.mp (hs hq)
  have h : Q ∈ S.filter (· ⊆ insert x Q) := mem_filter.mpr ⟨hq,subset_insert ..⟩
  rw [← card_erase_of_mem h]
  apply card_bij (fun T _ => insert x T)
  · intro T ht
    obtain ⟨m,rx⟩ := mem_filter.mp ht
    obtain ⟨ts,ct⟩ := mem_powersetCard.mp m
    have ne : x ∉ T := fun i => xq (ts i)
    exact mem_erase.mpr ⟨fun e => xq (e ▸ mem_insert_self x T),
      mem_filter.mpr ⟨(outside xm ne).mp rx,insert_subset_insert x ts⟩⟩
  · intro T ht U hu eq
    have arg := congrArg (fun B : Finset α => B.erase x) eq
    have ne (V) (hv : V ∈ (Q.powersetCard 3).filter (fun T => x ∈ region X S T)) : x ∉ V :=
      fun i => xq ((mem_powersetCard.mp (mem_filter.mp hv).1).1 i)
    simpa only [erase_insert (ne T ht),erase_insert (ne U hu)] using arg
  · intro B hb
    obtain ⟨ne,m⟩ := mem_erase.mp hb
    obtain ⟨inS,sub⟩ := mem_filter.mp m
    have cb := (mem_powersetCard.mp (hs inS)).2
    have ins : B.erase x ⊆ Q := by
      intro i hi
      obtain ⟨ix,ib⟩ := mem_erase.mp hi
      exact (mem_insert.mp (sub ib)).resolve_left ix
    have xin : x ∈ B := by
      by_contra n
      rw [erase_eq_of_notMem n] at ins
      exact ne (eq_of_subset_of_card_le ins (by omega))
    refine ⟨B.erase x,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ins,?_⟩,
      (outside xm (notMem_erase x B)).mpr ?_⟩,insert_erase xin⟩
    · rw [card_erase_of_mem xin,cb]
    · rwa [insert_erase xin]

def faces (X : Finset α) (S : Finset (Finset α)) (Z Q : Finset α) :=
  ((Q.powersetCard 3).filter fun T => region X S T = Z).card

theorem charge_one {X Q : Finset α} {S : Finset (Finset α)}
    (hs : S ⊆ X.powersetCard 4) (hq : Q ∈ S) :
    let k := fun Y => (S.filter (· ⊆ Y)).card
    (∑ Z ∈ X.powersetCard 9, faces X S Z Q * (4 - faces X S Z Q)) ≤
      ∑ Y ∈ X.powersetCard 5 with Q ⊆ Y, (k Y-1) * (5-k Y) := by
  intro k
  obtain ⟨qs,cq⟩ := mem_powersetCard.mp (hs hq)
  have b := label_cost _ X Q (region X S) (boxed hs hq)
  rw [card_powersetCard,cq,show Nat.choose 4 3 = 4 by decide] at b
  refine b.trans (le_of_eq ?_)
  apply sum_bij (fun x _ => insert x Q)
  · intro x hx
    obtain ⟨xm,xq⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset xm qs,
      by rw [card_insert_of_notMem xq,cq]⟩,subset_insert ..⟩
  · intro x hx y hy eq
    have m : x ∈ insert y Q := eq ▸ mem_insert_self x Q
    exact (mem_insert.mp m).resolve_right (mem_sdiff.mp hx).2
  · intro Y hY
    rw [above_one X Q 4 qs cq] at hY
    obtain ⟨x,hx,e⟩ := mem_image.mp hY
    exact ⟨x,hx,e⟩
  · intro x hx
    have pos : 0 < k (insert x Q) := card_pos.mpr ⟨Q,mem_filter.mpr ⟨hq,subset_insert ..⟩⟩
    dsimp only
    rw [across hs hq hx]
    change (k (insert x Q) - 1) * (4 - (k (insert x Q) - 1)) = _
    congr 1
    omega

theorem charge_total {X : Finset α} {S : Finset (Finset α)}
    (hs : S ⊆ X.powersetCard 4) :
    let k := fun Y => (S.filter (· ⊆ Y)).card
    (∑ Z ∈ X.powersetCard 9, ∑ Q ∈ S, faces X S Z Q * (4 - faces X S Z Q)) ≤
      ∑ Y ∈ X.powersetCard 5, k Y * (k Y-1) * (5-k Y) := by
  intro k
  rw [sum_comm]
  have h := sum_le_sum (fun Q hq => charge_one hs hq)
  refine h.trans (le_of_eq ?_)
  rw [transpose S _ (fun _ Y => (k Y-1) * (5-k Y))]
  refine sum_congr rfl fun Y hY => ?_
  rw [sum_const,smul_eq_mul,mul_assoc]

def tribe (X : Finset α) (S : Finset (Finset α)) (Z : Finset α) :=
  (X.powersetCard 3).filter fun T => region X S T = Z

theorem covered {X Z T Q : Finset α} {S : Finset (Finset α)}
    (ht : T ∈ tribe X S Z) (hq : Q ∈ Z.powersetCard 4) (tq : T ⊆ Q) : Q ∈ S := by
  obtain ⟨tx,eq⟩ := mem_filter.mp ht
  have ct := (mem_powersetCard.mp tx).2
  obtain ⟨qs,cq⟩ := mem_powersetCard.mp hq
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q \ T).card by rw [card_sdiff_of_subset tq,cq,ct]; decide)
  obtain ⟨xq,xt⟩ := mem_sdiff.mp hx
  have got : x ∈ region X S T := by rw [eq]; exact qs xq
  have v := (mem_filter.mp ((mem_union.mp got).resolve_left xt)).2
  have e := eq_of_subset_of_card_le (insert_subset xq tq) (by rw [card_insert_of_notMem xt,ct,cq])
  rwa [e] at v

theorem one_tribe {X Z : Finset α} {S : Finset (Finset α)}
    (hs : S ⊆ X.powersetCard 4) (hz : Z ∈ X.powersetCard 9)
    (localcap : (S.filter (· ⊆ Z)).card ≤ 108) :
    15 * (tribe X S Z).card ≤ 7 * ∑ Q ∈ S, faces X S Z Q * (4 - faces X S Z Q) := by
  obtain ⟨zs,cz⟩ := mem_powersetCard.mp hz
  have sub : tribe X S Z ⊆ Z.powersetCard 3 := by
    intro T ht
    obtain ⟨tx,eq⟩ := mem_filter.mp ht
    exact mem_powersetCard.mpr ⟨by rw [← eq]; exact subset_union_left,(mem_powersetCard.mp tx).2⟩
  have cov := nine_cut Z cz _ localcap _ sub (fun _ hQ _ ht tq =>
      mem_filter.mpr ⟨covered ht hQ tq,(mem_powersetCard.mp hQ).1⟩)
  refine cov.trans (Nat.mul_le_mul_left 7 ?_)
  let g := fun Q => ((tribe X S Z).filter (· ⊆ Q)).card
  calc
    _ = ∑ Q ∈ Z.powersetCard 4 ∩ S, g Q * (4-g Q) := by
      symm
      refine sum_subset inter_subset_left fun Q hq miss => ?_
      have z : g Q = 0 := by
        refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun T ht => ?_)
        exact miss (mem_inter.mpr ⟨hq,covered (mem_filter.mp ht).1 hq (mem_filter.mp ht).2⟩)
      change g Q * _ = _
      rw [z,zero_mul]
    _ ≤ ∑ Q ∈ S, g Q * (4-g Q) := sum_le_sum_of_subset inter_subset_right
    _ = _ := by
      refine sum_congr rfl fun Q hq => ?_
      have eq : g Q = faces X S Z Q := by
        have qs := (mem_powersetCard.mp (hs hq)).1
        unfold g tribe faces
        rw [← below_inside X Q 3 qs,filter_filter,filter_filter]
        exact congrArg card (filter_congr fun _ _ => and_comm)
      rw [eq]

theorem class_size {X : Finset α} {S : Finset (Finset α)} (hs : S ⊆ X.powersetCard 4) :
    (∑ Z ∈ X.powersetCard 9, (tribe X S Z).card) =
      ((X.powersetCard 3).filter (fun T => (S.filter (T ⊆ ·)).card = 6)).card := by
  unfold tribe
  rw [count_flip (X.powersetCard 9) (X.powersetCard 3) (fun Z T => region X S T = Z),card_filter]
  refine sum_congr rfl fun T ht => ?_
  have sub : region X S T ⊆ X := union_subset (mem_powersetCard.mp ht).1
    ((filter_subset ..).trans sdiff_subset)
  have sz := region_size hs ht
  split
  · rename_i h
    have fit : region X S T ∈ X.powersetCard 9 := mem_powersetCard.mpr ⟨sub,by omega⟩
    refine card_eq_one.mpr ⟨region X S T,?_⟩
    ext Z
    simp only [mem_filter,mem_singleton]
    exact ⟨fun a => a.2.symm,by rintro rfl; exact ⟨fit,rfl⟩⟩
  · refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro Z hz
    obtain ⟨b,rfl⟩ := mem_filter.mp hz
    have := (mem_powersetCard.mp b).2
    omega

/-- A local obstruction on nine points forces defects on many five-sets. -/
theorem cut_defect {X : Finset α} {S : Finset (Finset α)}
    (hs : S ⊆ X.powersetCard 4)
    (localcap : ∀ Z ∈ X.powersetCard 9, (S.filter (· ⊆ Z)).card ≤ 108) :
    let k := fun Y => (S.filter (· ⊆ Y)).card
    15 * ((X.powersetCard 3).filter (fun T => (S.filter (T ⊆ ·)).card = 6)).card ≤
      7 * ∑ Y ∈ X.powersetCard 5, k Y * (k Y-1) * (5-k Y) := by
  intro k
  have h := sum_le_sum fun Z hz => one_tribe hs hz (localcap Z hz)
  rw [← mul_sum,← mul_sum,class_size hs] at h
  exact h.trans (Nat.mul_le_mul_left 7 (charge_total hs))

theorem triple_price (d b : ℕ) (hb : b ≤ 1) :
    295*d + 35*(b*d) ≤ 28*(d*(d-1)) + 915 + (if d=6 then 15 else 0) + 224*b := by
  by_cases h : d ≤ 8
  · interval_cases b <;> interval_cases d <;> decide
  rw [if_neg (by omega : d ≠ 6)]
  have p : 16*d ≤ d*(d-1)+72 := by
    have : d*(d-1) + d = d*d := by
      calc
        _ = d*(d-1) + d*1 := by simp
        _ = _ := by rw [← mul_add,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    nlinarith
  interval_cases b <;> omega

theorem five_price (k : ℕ) (hk : k ≤ 5) :
    (if k = 0 then 0 else 140) + 28*(k*(k-1)) + 7*(k*(k-1)*(5-k)) ≤ 140*k := by
  interval_cases k <;> decide

/-- A quantitative upper-shadow bound using only the cap on each nine-set.
The triple weights are arbitrary integers in {0,1}. -/
theorem nine_shadow (X : Finset α) (S : Finset (Finset α)) (b : Finset α → ℕ)
    (small : ∀ T ∈ X.powersetCard 3, b T ≤ 1)
    (hs : S ⊆ X.powersetCard 4)
    (localcap : ∀ Z ∈ X.powersetCard 9, (S.filter (· ⊆ Z)).card ≤ 108) :
    140*(upperShadow X S).card + 1180*S.card + 35*bill S b X ≤
      140*((X.card-4)*S.card) + 915*X.card.choose 3 + 224*∑ T ∈ X.powersetCard 3, b T := by
  let k := fun Y => (S.filter (· ⊆ Y)).card
  let d := fun T => (S.filter (T ⊆ ·)).card
  obtain ⟨h3,h5,hp⟩ := shadows X S hs
  have cut := cut_defect hs localcap
  have price := sum_le_sum fun T ht => triple_price (d T) (b T) (small T ht)
  have size : (∑ T ∈ X.powersetCard 3, if d T = 6 then 15 else 0) =
      15 * ((X.powersetCard 3).filter (fun T => d T = 6)).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_powersetCard,size] at price
  unfold d at price
  rw [h3,hp] at price
  have upper := sum_le_sum fun Y hy => five_price (k Y) (shadow_k X S hs Y hy)
  have e : (∑ Y ∈ X.powersetCard 5, if k Y = 0 then 0 else 140) =
      140 * (upperShadow X S).card := by
    have u : (∑ _Y ∈ (X.powersetCard 5).filter (fun Y => k Y ≠ 0), 140) =
        140 * (upperShadow X S).card := by
      rw [sum_const,smul_eq_mul,mul_comm]
      rfl
    rw [← u,sum_filter]
    exact sum_congr rfl fun Y _ => by by_cases h : k Y = 0 <;> simp [h]
  simp only [sum_add_distrib,← mul_sum,e] at upper
  unfold k at upper
  rw [h5] at upper
  unfold bill
  dsimp only at cut price
  omega

end Completion

open Erdos827 EuclideanGeometry

def parallelogram (Q : Finset ℝ²) : Prop :=
  ∃ b d u v : ℝ², Q = {b,d,u,v} ∧ b+d = u+v

noncomputable def parallelFours (X : Finset ℝ²) :=
  (X.powersetCard 4).filter parallelogram

theorem para_sum {b d u v : ℝ²} (size : ({b,d,u,v} : Finset ℝ²).card = 4)
    (eq : b+d = u+v) :
    (∑ x ∈ ({b,d,u,v} : Finset ℝ²), x) = b+d+(b+d) := by
  obtain ⟨bd,bu,bv,du,dv,uv⟩ := four_ne size
  simp only [sum_insert,mem_insert,mem_singleton,bd,bu,bv,du,dv,uv,or_self,
    not_false_eq_true,sum_singleton]
  rw [← eq,add_assoc]

theorem opposite {Q : Finset ℝ²} (cq : Q.card = 4) (p : parallelogram Q)
    {x : ℝ²} (hx : x ∈ Q) :
    ∃ y ∈ Q, x ≠ y ∧ (∑ z ∈ Q, z) = x + y + (x + y) := by
  obtain ⟨b,d,u,v,rfl,e⟩ := p
  obtain ⟨bd,bu,bv,du,dv,uv⟩ := four_ne cq
  rw [para_sum cq e]
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨d,by simp,bd,rfl⟩
  · exact ⟨b,by simp,bd.symm,by rw [add_comm b]⟩
  · exact ⟨v,by simp,uv,by rw [e]⟩
  · exact ⟨u,by simp,uv.symm,by rw [e,add_comm u]⟩

theorem fourth_point {T Q : Finset α} (ht : T ⊆ Q) (ct : T.card = 3)
    (cq : Q.card = 4) : ∃ x ∈ Q, x ∉ T ∧ Q = insert x T := by
  have strict : T ⊂ Q := ⟨ht,fun h => by have := card_le_card h; omega⟩
  obtain ⟨a,ha,sub⟩ := ssubset_iff_exists_subset_erase.mp strict
  have e := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem ha]; omega)
  exact ⟨a,ha,by rw [e]; simp,by rw [e,insert_erase ha]⟩

theorem para_extension {T Q : Finset ℝ²} (ht : T ⊆ Q) (ct : T.card = 3)
    (cq : Q.card = 4) (p : parallelogram Q) :
    ∃ x ∈ Q, x ∉ T ∧ Q = insert x T ∧ ∃ y ∈ T, x + y + y = ∑ z ∈ T, z := by
  obtain ⟨x,hx,xt,e⟩ := fourth_point ht ct cq
  obtain ⟨y,hy,ne,eq⟩ := opposite cq p hx
  refine ⟨x,hx,xt,e,y,?_,?_⟩
  · rw [e,mem_insert] at hy
    exact hy.resolve_left ne.symm
  rw [e,sum_insert xt] at eq
  apply add_left_cancel (a := x)
  rw [eq]
  abel

theorem midpoint_collinear {x y z : ℝ²} (eq : x+y=z+z) :
    Collinear ℝ ({x,y,z} : Set ℝ²) := by
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨z,x-z,?_⟩
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨1,by simp⟩
  · refine ⟨-1,?_⟩
    simp only [neg_smul,one_smul,vadd_eq_add]
    apply add_left_cancel (a := x)
    rw [eq]
    abel
  exact ⟨0,by simp⟩

/-- A triple in general position cannot belong to two parallelograms.
The two different completions would put the third point at the midpoint. -/
theorem para_packing {X : Finset ℝ²} (gen : InGeneralPosition (X : Set ℝ²))
    (T : Finset ℝ²) (ht : T ∈ X.powersetCard 3) :
    ((parallelFours X).filter fun Q => T ⊆ Q).card ≤ 1 := by
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
  apply card_le_one.mpr
  intro Q hQ Z hZ
  obtain ⟨h,q⟩ := mem_filter.mp hQ
  obtain ⟨qh,qp⟩ := mem_filter.mp h
  obtain ⟨qs,cq⟩ := mem_powersetCard.mp qh
  obtain ⟨h,z⟩ := mem_filter.mp hZ
  obtain ⟨zh,zp⟩ := mem_filter.mp h
  obtain ⟨zs,cz⟩ := mem_powersetCard.mp zh
  obtain ⟨x,hx,xt,ie,p,hp,eq⟩ := para_extension q ct cq qp
  obtain ⟨y,hy,yt,je,r,hr,ez⟩ := para_extension z ct cz zp
  by_cases t : p = r
  · rw [← t,← eq] at ez
    have same : y = x := add_right_cancel (add_right_cancel ez)
    rw [je,same,← ie]
  have s : ({p,r} : Finset ℝ²) ⊆ T := insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hr⟩
  have left : (T \ {p,r}).card = 1 := by
    rw [card_sdiff_of_subset s,ct,show ({p,r} : Finset ℝ²).card = 2 by simp [t]]
  obtain ⟨b,hb⟩ := card_eq_one.mp left
  have bt : b ∈ T := (mem_sdiff.mp (show b ∈ T \ {p,r} by rw [hb];simp)).1
  have st : (∑ u ∈ T, u) = b + (p+r) := by
    have f := sum_sdiff s (f := fun i => i)
    rw [hb,sum_singleton,sum_insert (by simpa using t),sum_singleton] at f
    exact f.symm
  have k : x + y = b + b := by
    suffices x + y + (p + p + r + r) = b + b + (p + p + r + r) from add_right_cancel this
    calc
      _ = (x + p + p) + (y + r + r) := by abel
      _ = _ := by rw [eq,ez,st]; abel
  by_cases xy : x = y
  · rw [ie,je,xy]
  have xb : x ≠ b := fun e => xt (e.symm ▸ bt)
  have yb : y ≠ b := fun e => yt (e.symm ▸ bt)
  exact (gen.1 (qs hx) (zs hy) (ts bt) xy yb xb (midpoint_collinear k)).elim

theorem paired_vertex {A : Finset α} (ca : A.card = 2) {x : α} (hx : x ∈ A) :
    ∃ y ∈ A, x ≠ y ∧ A = {x,y} := by
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < A.card by omega) x
  have sm : ({x,y} : Finset α) ⊆ A := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  exact ⟨y,hy,ne.symm,(eq_of_subset_of_card_le sm (by simp [ca,ne.symm])).symm⟩

theorem split_at {X : Finset α} {c : Finset α → C} (lim : limit X c)
    {t v w : Flag α} (ht : t ∈ flags X)
    (hv : v ∈ neighbors X c t) (hw : w ∈ neighbors X c t) (ne : v ≠ w) :
    ∃ b u : α, t.1 = {t.2,b,u} ∧ b ∈ v.1 ∧ u ∈ w.1 ∧ t.2 ≠ b ∧ t.2 ≠ u ∧ b ≠ u := by
  obtain ⟨vf,tv⟩ := mem_filter.mp hv
  obtain ⟨wf,tw⟩ := mem_filter.mp hw
  obtain ⟨b,hb,ab,e⟩ := paired_vertex tv.2 (mem_filter.mp (step_chord ht vf tv)).2
  obtain ⟨u,hu,au,f⟩ := paired_vertex tw.2 (mem_filter.mp (step_chord ht wf tw)).2
  have diff : t.1 ∩ v.1 ≠ t.1 ∩ w.1 := fun eq => ne (fan_separate lim ht hv hw eq)
  have bu : b ≠ u := by
    intro r
    exact diff (e.trans ((by rw [r] : ({t.2,b} : Finset α) = {t.2,u}).trans f.symm))
  have h := triple_union (mem_powersetCard.mp (in_flags.mp ht).1).2
    inter_subset_left inter_subset_left tv.2 tw.2 diff
  refine ⟨b,u,?_,(mem_inter.mp hb).2,(mem_inter.mp hu).2,ab,au,bu⟩
  rw [e,f] at h
  rw [← h]
  ext x
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem square_vertices {X : Finset α} {c : Finset α → C} (lim : limit X c)
    {t z : Flag α} (sq : (t,z) ∈ squaresAt X c) :
    let a := t.2
    ∃ b d u v : α, t.1 = {a,b,u} ∧ z.1 = {a,d,v} ∧ z.2 = a ∧
      ({b,d,u,v} : Finset α).card = 4 ∧ a ∉ ({b,d,u,v} : Finset α) ∧
      c {a,b,u} = c {a,b,v} ∧ c {a,b,u} = c {a,d,u} ∧ c {a,b,u} = c {a,d,v} := by
  intro a
  obtain ⟨hd,neg,sz⟩ := mem_filter.mp sq
  obtain ⟨ht,hz,ne⟩ := mem_offDiag.mp hd
  change ¬ stepFan c t z at neg
  change (across X c t z).card = 2 at sz
  change t ∈ flags X at ht
  change z ∈ flags X at hz
  change t ≠ z at ne
  obtain ⟨p,q,pq,eq⟩ := card_eq_two.mp sz
  have hp : p ∈ across X c t z := by rw [eq]; simp
  have hq : q ∈ across X c t z := by rw [eq]; simp
  obtain ⟨pt,pz⟩ := mem_inter.mp hp
  obtain ⟨qt,qz⟩ := mem_inter.mp hq
  have peer := (walk_cost lim ht hz ne ⟨p,hp⟩).1
  have za : z.2 = a := peer.1.symm
  have ct := (mem_powersetCard.mp (in_flags.mp ht).1).2
  have cz := (mem_powersetCard.mp (in_flags.mp hz).1).2
  have sm : (t.1 ∩ z.1).card ≤ 1 := by
    have hi : (t.1 ∩ z.1).card ≤ t.1.card := card_le_card inter_subset_left
    have dif : t.1 ≠ z.1 := fun e => ne (Prod.ext e peer.1)
    have no : (t.1 ∩ z.1).card ≠ 2 := fun e => neg ⟨peer,e⟩
    by_contra! hi'
    exact dif ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  obtain ⟨b,u,et,bp,uq,ab,au,bu⟩ := split_at lim ht pt qt pq
  obtain ⟨v,d,ez,vp,dq,av,ad,vd⟩ := split_at lim hz pz qz pq
  rw [za] at ez av ad
  change t.1 = {a,b,u} at et
  change a ≠ b at ab
  change a ≠ u at au
  have sep : ∀ x ∈ t.1, a ≠ x → ∀ y ∈ z.1, x ≠ y := by
    intro x hx ax y hy e
    subst y
    exact ax (card_le_one.mp sm a (mem_inter.mpr
      ⟨(in_flags.mp ht).2,by rw [← za]; exact (in_flags.mp hz).2⟩) x (mem_inter.mpr ⟨hx,hy⟩))
  have b' := sep b (by simp [et]) ab
  have u' := sep u (by simp [et]) au
  have bv := b' v (by simp [ez])
  have bd := b' d (by simp [ez])
  have uv := u' v (by simp [ez])
  have ud := u' d (by simp [ez])
  have zfix : z.1 = {a,d,v} := by rw [ez,pair_comm v d]
  have ps : p.1 = {a,b,v} := by
    have sub : ({a,b,v} : Finset α) ⊆ p.1 :=
      insert_subset_iff.mpr ⟨(mem_inter.mp (mem_filter.mp
        (step_chord ht (mem_filter.mp pt).1 (mem_filter.mp pt).2)).2).2,
        insert_subset_iff.mpr ⟨bp,singleton_subset_iff.mpr vp⟩⟩
    exact (eq_of_subset_of_card_le sub (by
      rw [(mem_powersetCard.mp (in_flags.mp (mem_filter.mp pt).1).1).2]
      simp [ab,av,bv])).symm
  have qs : q.1 = {a,d,u} := by
    have sub : ({a,d,u} : Finset α) ⊆ q.1 :=
      insert_subset_iff.mpr ⟨(mem_inter.mp (mem_filter.mp
        (step_chord ht (mem_filter.mp qt).1 (mem_filter.mp qt).2)).2).2,
        insert_subset_iff.mpr ⟨dq,singleton_subset_iff.mpr uq⟩⟩
    exact (eq_of_subset_of_card_le sub (by
      rw [(mem_powersetCard.mp (in_flags.mp (mem_filter.mp qt).1).1).2]
      simp [ad,au,ud.symm])).symm
  refine ⟨b,d,u,v,et,zfix,za,?_,?_,?_,?_,?_⟩
  · simp [bd,bu,bv,ud.symm,vd.symm,uv]
  · simp [ab,ad,au,av]
  · rw [← et,← ps]; exact (mem_filter.mp pt).2.1.2
  · rw [← et,← qs]; exact (mem_filter.mp qt).2.1.2
  · rw [← et,← zfix]; exact peer.2

/-- Nonzero mass implies a repeated color. -/
theorem bad_of_mass {X Q : Finset α} {c : Finset α → C}
    (hq : Q ∈ X.powersetCard 4) (p : 0 < mass c Q) : Q ∈ fourBad X c := by
  obtain ⟨A,hA⟩ := card_pos.mp p
  obtain ⟨⟨T,U⟩,h,_⟩ := mem_image.mp hA
  obtain ⟨hd,col⟩ := mem_filter.mp h
  obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp hd
  exact mem_filter.mpr ⟨hq,fun inj => ne (inj ht hu col)⟩

theorem parallel_multi {X : Finset ℝ²} {c : Finset ℝ² → ℝ}
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) :
    parallelFours X ⊆ fourBad X c \ (fourBad X c).filter fun Q => mass c Q = 1 := by
  intro Q hQ
  obtain ⟨q,⟨b,d,u,v,rfl,e⟩⟩ := mem_filter.mp hQ
  obtain ⟨bd,bu,bv,_,_,uv⟩ := four_ne (mem_powersetCard.mp q).2
  have big : 1 < mass c {b,d,u,v} := parallelogram_mass q bd bu bv uv e c track
  exact mem_sdiff.mpr ⟨bad_of_mass q (by omega),fun h => (ne_of_gt big) (mem_filter.mp h).2⟩

omit [DecidableEq C] in
theorem bad_from_two {X Q : Finset α} {c : Finset α → C}
    (hq : Q ∈ X.powersetCard 4) {a b u v : α} (ab : a ≠ b)
    (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v)
    (eq : c {a,b,u} = c {a,b,v}) (ha : a ∈ Q) (hb : b ∈ Q) (hu : u ∈ Q) (hv : v ∈ Q) :
    Q ∈ fourBad X c := by
  refine mem_filter.mpr ⟨hq,fun inj => ?_⟩
  have eq' : ({a,b,u} : Finset α) = {a,b,v} := inj
    (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,ha,hb,hu],by simp [ab,au,bu]⟩)
    (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,ha,hb,hv],by simp [ab,av,bv]⟩) eq
  have h : u ∈ ({a,b,v} : Finset α) := eq' ▸ (show u ∈ ({a,b,u} : Finset α) by simp)
  simp [au.symm,bu.symm,uv] at h

theorem cycle_full {X : Finset ℝ²} {a b d u v : ℝ²}
    {c : Finset ℝ² → ℝ} (yt : ({a,b,d,u,v} : Finset ℝ²) ⊆ X)
    (out : a ∉ ({b,d,u,v} : Finset ℝ²)) (cq : ({b,d,u,v} : Finset ℝ²).card = 4)
    (lo : {b,d,u,v} ∈ fourBad X c)
    (e₁ : c {a,b,u} = c {a,b,v}) (e₂ : c {a,b,u} = c {a,d,u})
    (e₃ : c {a,b,u} = c {a,d,v}) :
    ({a,b,d,u,v} : Finset ℝ²).powersetCard 4 ⊆ fourBad X c := by
  obtain ⟨bd,bu,bv,du,dv,uv⟩ := four_ne cq
  have cy : ({a,b,d,u,v} : Finset ℝ²).card = 5 := by rw [card_insert_of_notMem out,cq]
  have out' := out
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨ab,ad,au,av⟩ := out
  intro Z hZ
  have z := powersetCard_mono yt hZ
  obtain ⟨zs,cz⟩ := mem_powersetCard.mp hZ
  have lt : Z ⊂ ({a,b,d,u,v} : Finset ℝ²) :=
    ⟨zs,fun h => by have := card_le_card h; omega⟩
  obtain ⟨x,hx,su⟩ := ssubset_iff_exists_subset_erase.mp lt
  have eq := eq_of_subset_of_card_le su (by rw [card_erase_of_mem hx]; omega)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · rw [eq,erase_insert out']; exact lo
  · apply bad_from_two z ad au av du dv uv (e₂.symm.trans e₃) <;>
      simp [eq,ad,au,av,bd.symm,bu.symm,bv.symm,ab]
  · apply bad_from_two z ab au av bu bv uv e₁ <;>
      simp [eq,ad,au,av,bd,du.symm,dv.symm,ab]
  · have h : c {a,v,b} = c {a,v,d} := by
      rw [pair_comm v b,pair_comm v d]; exact e₁.symm.trans e₃
    apply bad_from_two z av ab ad bv.symm dv.symm bd h <;>
      simp [eq,au,bu,du,uv.symm,ab,ad,av]
  · have h : c {a,u,b} = c {a,u,d} := by
      rw [pair_comm u b,pair_comm u d]; exact e₂
    apply bad_from_two z au ab ad bu.symm du.symm bd h <;>
      simp [eq,av,bv,dv,uv,ab,ad,au]

noncomputable def sidePairs (Q : Finset ℝ²) :=
  (Q.powersetCard 2).filter fun E =>
    (∑ x ∈ E, x) + (∑ x ∈ E, x) ≠ ∑ x ∈ Q, x

theorem four_sides {Q : Finset ℝ²} (cq : Q.card = 4) (p : parallelogram Q) :
    (sidePairs Q).card ≤ 4 := by
  obtain ⟨b,d,u,v,rfl,e⟩ := p
  let Q : Finset ℝ² := {b,d,u,v}
  obtain ⟨bd,bu,bv,du,dv,uv⟩ := four_ne cq
  let A := ({({b,d} : Finset ℝ²),{u,v}} : Finset (Finset ℝ²))
  have ne : ({b,d} : Finset ℝ²) ≠ {u,v} := by
    intro h
    have hb : b ∈ ({u,v} : Finset ℝ²) := h ▸ (show b ∈ ({b,d} : Finset ℝ²) by simp)
    simp [bu,bv] at hb
  have sa : A.card = 2 := by simp [A,ne]
  have sub : A ⊆ Q.powersetCard 2 := by
    unfold A
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_powersetCard.mpr ⟨by simp [Q,insert_subset_iff],by simp [bd]⟩,
      mem_powersetCard.mpr ⟨by simp [Q,insert_subset_iff],by simp [uv]⟩⟩
  have inc : sidePairs Q ⊆ Q.powersetCard 2 \ A := by
    intro W h
    obtain ⟨m,notdia⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨m,fun t => notdia ?_⟩
    have sq : (∑ x ∈ Q, x) = b+d+(b+d) := para_sum cq e
    rw [sq]
    rcases mem_insert.mp t with rfl|s
    · simp [bd]
    rw [mem_singleton.mp s,e]
    simp [uv]
  refine (card_le_card inc).trans ?_
  rw [card_sdiff_of_subset sub,sa,card_powersetCard]
  change Q.card = 4 at cq
  rw [cq]
  decide

theorem side_pair {b d u v : ℝ²} (size : ({b,d,u,v} : Finset ℝ²).card = 4)
    (e : b+d = u+v) : ({b,u} : Finset ℝ²) ∈ sidePairs {b,d,u,v} := by
  obtain ⟨bd,bu,bv,du,dv,uv⟩ := four_ne size
  refine mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨by simp [insert_subset_iff],by simp [bu]⟩,?_⟩
  rw [para_sum size e]
  simp only [sum_pair bu]
  intro h
  have q : (2 : ℝ) • (b+u) = (2 : ℝ) • (b+d) := by rwa [two_smul,two_smul]
  have t : b+u = b+d := by
    simpa [smul_smul] using congrArg (fun p : ℝ² => (2 : ℝ)⁻¹ • p) q
  exact du (add_left_cancel t.symm)

noncomputable def squareModel (Y Q : Finset ℝ²) (a : ℝ²) :=
  (sidePairs Q).image fun E => ((insert a E,a),(Y \ E,a))
noncomputable def squareChoices (Y Q : Finset ℝ²) :=
  (Y \ Q).biUnion (squareModel Y Q)
theorem square_four {Y Q : Finset ℝ²} (cy : Y.card = 5) (cq : Q.card = 4)
    (qs : Q ⊆ Y) (p : parallelogram Q) : (squareChoices Y Q).card ≤ 4 := by
  have each (a : ℝ²) (_ : a ∈ Y \ Q) : (squareModel Y Q a).card ≤ 4 :=
    card_image_le.trans (four_sides cq p)
  refine card_biUnion_le.trans ((sum_le_sum each).trans ?_)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset qs,cy,cq]

/-- Each ordered pair coming from a link square maps to a marked
four in a full five, with the first link edge a side of that four. -/
theorem square_location {X : Finset ℝ²} {c : Finset ℝ² → ℝ}
    (gen : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r)
    (lim : limit X c) {t z : Flag ℝ²} (sq : (t,z) ∈ squaresAt X c) :
    ∃ Y ∈ X.powersetCard 5, Y.powersetCard 4 ⊆ fourBad X c ∧
      ∃ Q ∈ parallelFours X, Q ⊆ Y ∧ (t,z) ∈ squareChoices Y Q := by
  let a := t.2
  obtain ⟨b,d,u,v,et,ez,za,cq,oa,e₁,e₂,e₃⟩ := square_vertices lim sq
  obtain ⟨ht,hz,_⟩ := mem_offDiag.mp (mem_filter.mp sq).1
  have ts := (mem_powersetCard.mp (in_flags.mp ht).1).1
  have zs := (mem_powersetCard.mp (in_flags.mp hz).1).1
  change t.1 ⊆ X at ts
  change z.1 ⊆ X at zs
  rw [et] at ts
  rw [ez] at zs
  let Q : Finset ℝ² := {b,d,u,v}
  let Y := insert a Q
  have qs : Q ⊆ Y := subset_insert _ _
  have ys : Y ⊆ X := by
    simp only [Y,Q,insert_subset_iff,singleton_subset_iff]
    exact ⟨ts (by simp [a]),ts (by simp),zs (by simp),ts (by simp),zs (by simp)⟩
  change a ∉ Q at oa
  have cy : Y.card = 5 := by unfold Y; rw [card_insert_of_notMem oa,cq]
  have qx := qs.trans ys
  have sz : ({b,d,u,v} : Finset ℝ²).card = 4 := cq
  obtain ⟨bd,bu,bv,du,dv,uv⟩ := four_ne sz
  have out := oa
  simp only [Q,mem_insert,mem_singleton,not_or] at out
  obtain ⟨ab,ad,au,av⟩ := out
  have gy : InGeneralPosition ({a,b,d,u,v} : Set ℝ²) := by
    have sub : ({a,b,d,u,v} : Set ℝ²) ⊆ (X : Set ℝ²) := by simpa [Y,Q] using coe_subset.mpr ys
    exact ⟨Set.Triplewise.mono sub gen.1,fun T h => gen.2 T (h.trans sub)⟩
  have par : b+d = u+v := by
    refine SixPivot.pivot_cycle a b d u v gy cq oa (c {a,b,u})
      ((track {a,b,u} ts ?_ _).mp rfl) ((track _ ?_ ?_ _).mp e₁.symm)
      ((track _ ?_ ?_ _).mp e₂.symm) ((track {a,d,v} zs ?_ _).mp e₃.symm)
    · simp [ab,au,bu]
    · exact Subset.trans (by simp [Y,Q,insert_subset_iff]) ys
    · simp [ab,av,bv]
    · exact Subset.trans (by simp [Y,Q,insert_subset_iff]) ys
    · simp [ad,au,du]
    · simp [ad,av,dv]
  have inP : Q ∈ parallelFours X :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨qx,cq⟩,b,d,u,v,rfl,par⟩
  have lo := (mem_sdiff.mp (parallel_multi track inP)).1
  refine ⟨Y,mem_powersetCard.mpr ⟨ys,cy⟩,cycle_full ys oa cq lo e₁ e₂ e₃,
    Q,inP,qs,mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_insert_self ..,oa⟩,
      mem_image.mpr ⟨{b,u},side_pair sz par,?_⟩⟩⟩
  refine Prod.ext (Prod.ext et.symm rfl) (Prod.ext ?_ za.symm)
  change Y \ {b,u} = z.1
  rw [ez]
  ext x
  simp only [Y,Q,a,mem_sdiff,mem_insert,mem_singleton]
  change t.2 ≠ b at ab
  change t.2 ≠ u at au
  grind

/-- A bill counting full five-subsets through distinguished fours. -/
def fullAbove (X : Finset α) (D P : Finset (Finset α)) :=
  ∑ Y ∈ X.powersetCard 5, if Y.powersetCard 4 ⊆ D then
    (P.filter fun Q => Q ⊆ Y).card else 0

def markDegree (P : Finset (Finset α)) (T : Finset α) :=
  (P.filter fun Q => T ⊆ Q).card

/-- Every full extension of a marked four gives four further
incidences with triples of that four. -/
theorem marked_incidence {X : Finset α} {D P : Finset (Finset α)}
    (hd : D ⊆ X.powersetCard 4) (hp : P ⊆ D) :
    4 * fullAbove X D P + 4 * P.card ≤ bill D (markDegree P) X := by
  let k := fun Y : Finset α => (D.filter fun Q => Q ⊆ Y).card
  have eq : bill D (markDegree P) X =
      (∑ Y ∈ X.powersetCard 5, (P.filter fun Q => Q ⊆ Y).card * (k Y - 1)) +
        4 * P.card := by
    let d := markDegree D
    have R := transpose (X.powersetCard 3) P (fun T _ => d T)
    have F := transpose P (X.powersetCard 5) (fun _ Y => k Y - 1)
    simp only [sum_const,smul_eq_mul] at R F
    change (∑ T ∈ X.powersetCard 3, (P.filter fun Q => T ⊆ Q).card * d T) = _
    rw [R,← F, mul_comm 4,← smul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_congr rfl fun Q hQ => ?_
    obtain ⟨qs,_⟩ := mem_powersetCard.mp (hd (hp hQ))
    have id : (X.powersetCard 3).filter (fun T => T ⊆ Q) = Q.powersetCard 3 := by
      ext T
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans qs,h.2⟩,h.1⟩⟩
    rw [id]
    exact degree_sum X Q D hd (hp hQ)
  rw [eq]
  refine Nat.add_le_add_right ?_ _
  unfold fullAbove
  rw [mul_sum]
  refine sum_le_sum fun Y hY => ?_
  by_cases h : Y.powersetCard 4 ⊆ D
  · have a : Y.powersetCard 4 ⊆ D.filter (fun Q => Q ⊆ Y) :=
      fun Q hQ => mem_filter.mpr ⟨h hQ,(mem_powersetCard.mp hQ).1⟩
    have l : 5 ≤ k Y := calc
      _ = (Y.powersetCard 4).card := by rw [card_powersetCard,(mem_powersetCard.mp hY).2]; decide
      _ ≤ _ := card_le_card a
    rw [if_pos h, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [if_neg h, mul_zero]
  exact Nat.zero_le _

theorem unit_bill_split {X : Finset α} {D S : Finset (Finset α)} (hd : D ⊆ X.powersetCard 4)
    (hs : S ⊆ D) (w : Finset α → ℕ) (hw : ∀ T ∈ X.powersetCard 3, w T ≤ 1) :
    bill D w X ≤ bill S w X + 4*(D \ S).card := by
  let V := D \ S
  have d : (∑ T ∈ X.powersetCard 3, (V.filter fun Q => T ⊆ Q).card) = 4*V.card :=
    (shadows X V (sdiff_subset.trans hd)).1
  have h : bill D w X ≤ bill S w X +
      1 * (∑ T ∈ X.powersetCard 3, (V.filter fun Q => T ⊆ Q).card) := by
    unfold bill
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun T ht => ?_
    have sub : S.filter (fun Q => T ⊆ Q) ⊆ D.filter (fun Q => T ⊆ Q) :=
      filter_subset_filter _ hs
    have part : V.filter (fun Q => T ⊆ Q) =
        D.filter (fun Q => T ⊆ Q) \ S.filter (fun Q => T ⊆ Q) := by
      ext Q
      simp only [V,mem_filter,mem_sdiff]
      tauto
    rw [part,← card_sdiff_add_card_eq_card sub,mul_add,add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hw T ht)) _
  rw [d] at h
  change bill D w X ≤ bill S w X + 4 * V.card
  omega

/-- A full five above a distinguished multiple four has already
been paid for by another four. The hypothesis on triples makes
the distinguished four unique inside the five. -/
theorem cover_credit {X : Finset α} {D S P : Finset (Finset α)}
    (hd : D ⊆ X.powersetCard 4) (hs : S ⊆ D) (hp : P ⊆ D \ S)
    (unique : ∀ T ∈ X.powersetCard 3, markDegree P T ≤ 1) :
    (upperShadow X D).card + fullAbove X D P ≤
      (upperShadow X S).card + (X.card-4) * (D \ S).card := by
  have size := (shadows X (D \ S) (sdiff_subset.trans hd)).2.1
  dsimp only at size
  unfold upperShadow fullAbove
  rw [← size,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun Y hy => ?_
  obtain ⟨ys,cy⟩ := mem_powersetCard.mp hy
  have one : (P.filter fun Q => Q ⊆ Y).card ≤ 1 := by
    apply card_le_one.mpr
    intro Q hQ Z hZ
    obtain ⟨qp,qy⟩ := mem_filter.mp hQ
    obtain ⟨zp,zy⟩ := mem_filter.mp hZ
    have cq := (mem_powersetCard.mp (hd (mem_sdiff.mp (hp qp)).1)).2
    have cz := (mem_powersetCard.mp (hd (mem_sdiff.mp (hp zp)).1)).2
    have sm := card_le_card (union_subset qy zy)
    have big : 3 ≤ (Q ∩ Z).card := by
      have := card_union_add_card_inter Q Z
      omega
    obtain ⟨T,hT,ct⟩ := exists_subset_card_eq big
    obtain ⟨tq,tz⟩ := subset_inter_iff.mp hT
    have lo := unique T (mem_powersetCard.mpr ⟨tq.trans (qy.trans ys),ct⟩)
    exact card_le_one.mp lo Q (mem_filter.mpr ⟨qp,tq⟩) Z (mem_filter.mpr ⟨zp,tz⟩)
  have sub : S.filter (fun Q => Q ⊆ Y) ⊆ D.filter (fun Q => Q ⊆ Y) :=
    filter_subset_filter _ hs
  have part : (D \ S).filter (fun Q => Q ⊆ Y) =
      D.filter (fun Q => Q ⊆ Y) \ S.filter (fun Q => Q ⊆ Y) := by
    ext Q
    simp only [mem_sdiff,mem_filter]
    tauto
  have cnt := card_sdiff_add_card_eq_card sub
  have inc := card_le_card (filter_subset_filter (fun Q => Q ⊆ Y) hp)
  rw [part] at inc ⊢
  by_cases h : Y.powersetCard 4 ⊆ D
  · have a : Y.powersetCard 4 ⊆ D.filter (fun Q => Q ⊆ Y) :=
      fun Q hQ => mem_filter.mpr ⟨h hQ,(mem_powersetCard.mp hQ).1⟩
    have lo := card_le_card a
    rw [card_powersetCard,cy,show Nat.choose 5 4 = 5 by decide] at lo
    rw [if_pos h]
    split_ifs <;> omega
  rw [if_neg h]
  split_ifs <;> omega

/-- Weighted shadow bound with two credits for every distinguished
four in a full five. The marked fours form a triple packing. -/
theorem shadow_with_squares {X : Finset α} {D S P : Finset (Finset α)}
    (cx : X.card = 37) (hd : D ⊆ X.powersetCard 4) (hs : S ⊆ D)
    (hp : P ⊆ D \ S)
    (unique : ∀ T ∈ X.powersetCard 3, markDegree P T ≤ 1)
    (localcap : ∀ Z ∈ X.powersetCard 9, (S.filter (· ⊆ Z)).card ≤ 108) :
    140 * (upperShadow X D).card + 280 * fullAbove X D P ≤
    3440 * S.card + 7109550 + 4760 * (D \ S).card + 756 * P.card := by
  have pd : P ⊆ D := hp.trans sdiff_subset
  have ht : (∑ T ∈ X.powersetCard 3, markDegree P T) = 4 * P.card :=
    (shadows X P (pd.trans hd)).1
  have hi := marked_incidence hd pd
  have hb := unit_bill_split hd hs _ unique
  have hu := cover_credit hd hs hp unique
  have hw := Completion.nine_shadow X S (markDegree P) unique (hs.trans hd) localcap
  rw [ht,cx,show Nat.choose 37 3 = 7770 by decide] at hw
  rw [cx] at hu
  omega

/-- Charge ordered square pairs to full extensions of marked fours. -/
theorem square_count {X : Finset ℝ²} {c : Finset ℝ² → ℝ}
    (gen : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r)
    (lim : limit X c) :
    (squaresAt X c).card ≤ 4 * fullAbove X (fourBad X c) (parallelFours X) := by
  let F := (X.powersetCard 5).filter fun Y => Y.powersetCard 4 ⊆ fourBad X c
  let P := fun Y => (parallelFours X).filter fun Q => Q ⊆ Y
  let V := fun Y => (P Y).biUnion (squareChoices Y)
  have sub : squaresAt X c ⊆ F.biUnion V := by
    rintro ⟨t,z⟩ h
    obtain ⟨Y,hy,full,Q,par,qy,inc⟩ := square_location gen track lim h
    exact mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨hy,full⟩,
      mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨par,qy⟩,inc⟩⟩
  have each : ∀ Y ∈ F, (V Y).card ≤ 4 * (P Y).card := by
    intro Y hY
    have cy := (mem_powersetCard.mp (mem_filter.mp hY).1).2
    have b : ∀ Q ∈ P Y, (squareChoices Y Q).card ≤ 4 := by
      intro Q hQ
      obtain ⟨par,qy⟩ := mem_filter.mp hQ
      obtain ⟨q,pr⟩ := mem_filter.mp par
      exact square_four cy (mem_powersetCard.mp q).2 qy pr
    exact card_biUnion_le.trans ((sum_le_sum b).trans (by rw [sum_const,smul_eq_mul,mul_comm]))
  have cost := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
  rw [← mul_sum] at cost
  unfold fullAbove
  rw [← sum_filter]
  exact cost

/-- Global elimination for 37 points. E is the sum of e(e-1) over
apex-radius links, R the number of rainbow fives, A the chord deficit.
There are m multiple bad fours and u collisions beyond the first two
on each of these. -/
theorem link_elimination {s m H R A u N J t l P : ℕ}
    (split : s + 2 * m + u = H)
    (cap : H + A = 11322)
    (cover : 2 * 435897 ≤ 2 * R + 2 * N + J)
    (multiple : P ≤ m)
    (shadow : 140*N + 280*l ≤ 3440*s + 7109550 + 4760*m + 756*P)
    (small : t ≤ 4 * u) :
    ∀ E : ℕ, J + 12*H ≤ E + 46620 + 6*t + 4*l →
      21215430 + 2600*A + 1364*m + 1760*u ≤ 70*E + 140*R := by
  intro E pairs
  omega

theorem strong_mass (X : Finset α) (c : Finset α → C) :
    let D := fourBad X c
    let S := D.filter fun Q => mass c Q = 1
    S.card + 2*(D \ S).card +
      ((X.powersetCard 4).filter fun Q => 3 ≤ mass c Q).card ≤
    ∑ Q ∈ X.powersetCard 4, mass c Q := by
  intro D S
  have hd : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eq : (X.powersetCard 4).filter (fun Q => 3 ≤ mass c Q) =
      D.filter (fun Q => 3 ≤ mass c Q) := by
    ext Q
    rw [mem_filter,mem_filter]
    exact ⟨fun h => ⟨bad_of_mass h.1 (by have := h.2; omega),h.2⟩,
      fun h => ⟨hd h.1,h.2⟩⟩
  have part : D \ S = D.filter (fun Q => mass c Q ≠ 1) := by
    ext Q
    simp only [S,mem_sdiff,mem_filter,ne_eq]
    tauto
  refine le_trans ?_ (sum_le_sum_of_subset hd)
  rw [eq,part]
  unfold S
  simp only [card_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun Q hQ => ?_
  have : 0 < mass c Q := positive_pair c Q (mem_filter.mp hQ).2
  split_ifs <;> omega

open OMA.R_Erdos827_erdos_827_variants_n_five_le_R5

theorem energy_core {X : Finset ℝ²} (cx : X.card = 37)
    (gen : InGeneralPosition (X : Set ℝ²)) {c : Finset ℝ² → ℝ}
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r)
    (lim : limit X c) :
    let D := fourBad X c
    let S := D.filter fun Q => mass c Q = 1
    let m := (D \ S).card
    let u := sharedPairs X - (S.card + 2*m)
    21215430 + 2600*(11322 - sharedPairs X) + 1364*m + 1760*u ≤
      70*fanEnergy X c + 140*(rainbowFives X).card := by
  intro D S m u
  let A := 11322 - sharedPairs X
  let R := (rainbowFives X).card
  let N := (upperShadow X D).card
  let J := witnessCount X c
  let P := parallelFours X
  let L := fullAbove X D P
  have he := shared_eq X c track
  have cap : sharedPairs X ≤ 11322 := by
    have cp : sharedPairs X ≤ X.card.choose 2 * ((X.card-2)/2) := by
      rw [he]
      exact chord_mass X c lim
    rw [cx,show Nat.choose 37 2 = 666 by decide] at cp
    omega
  have cost := strong_mass X c
  dsimp only at cost
  rw [← he] at cost
  change S.card + 2*m + _ ≤ _ at cost
  have part : S.card + 2*m + u = sharedPairs X := by unfold u; omega
  have t := short_triangle_bound lim
  have low : (trianglesAt X c).card ≤ 24*u := by omega
  have links := walk_bound lim
  rw [← he,cx,show Nat.choose 37 3 = 7770 by decide] at links
  have sq : (squaresAt X c).card ≤ 4*L := square_count gen track lim
  have pp : P ⊆ D \ S := parallel_multi track
  have hd : D ⊆ X.powersetCard 4 := filter_subset _ _
  have ss : S ⊆ D := filter_subset _ _
  have localcap : ∀ Z ∈ X.powersetCard 9, (S.filter (· ⊆ Z)).card ≤ 108 := by
    intro Z hZ
    obtain ⟨zs,cz⟩ := mem_powersetCard.mp hZ
    have bound : limit Z c := by
      intro B bs cb r
      refine le_trans (card_le_card ?_) (lim B (bs.trans zs) cb r)
      intro z h
      obtain ⟨m,col⟩ := mem_filter.mp h
      obtain ⟨zm,ne⟩ := mem_sdiff.mp m
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zs zm,ne⟩,col⟩
    have cut := chord_count Z c bound
    rw [cz,show Nat.choose 9 2 = 36 by decide] at cut
    refine (card_le_card ?_).trans cut
    intro Q hq
    obtain ⟨inS,sub⟩ := mem_filter.mp hq
    obtain ⟨q,fail⟩ := mem_filter.mp (ss inS)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp q).2⟩,fail⟩
  have sh := shadow_with_squares cx hd ss pp (para_packing gen) localcap
  have win : winners X c ⊆ rainbowFives X := by
    intro Y hY
    obtain ⟨mem,inj⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨mem,distinct_of_inj track (mem_powersetCard.mp mem).1 inj⟩
  have cov : 2*435897 ≤ 2*R + 2*N + J := by
    have a := cover_fives X c D
    change _ ≤ _ + N + (X.card-4)*(D \ D).card at a
    rw [sdiff_self,bot_eq_empty,card_empty,mul_zero,cx,show Nat.choose 37 5 = 435897 by decide] at a
    have b := count_partners X c
    have e : (winners X c).card ≤ R := card_le_card win
    unfold J
    omega
  refine link_elimination part (by omega) cov (card_le_card pp) sh
      (t := 4*u) (by omega) _ ?_
  change J + _ ≤ _ + 4*L
  unfold J
  omega

/-- The same quantity as E1 on the LTS branch. Each pair of distinct
equal-radius triangles is counted for every common pivot and in both orders. -/
noncomputable def fanMoment (X : Finset ℝ²) :=
  ∑ a ∈ X, ∑ T ∈ X.powersetCard 3 with a ∈ T,
    ((X.powersetCard 3).filter fun U => a ∈ U ∧ U ≠ T ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card

noncomputable def radiusFan (X : Finset ℝ²) (a : ℝ²) (r : ℝ) :=
  (X.powersetCard 3).filter fun T => a ∈ T ∧ OnCircleOfRadius T r

theorem fiber_eq {X : Finset ℝ²} {c : Finset ℝ² → ℝ}
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r)
    {T : Finset ℝ²} (ht : T ∈ X.powersetCard 3) (a : ℝ²) :
    ((X.powersetCard 3).filter fun U => a ∈ U ∧ U ≠ T ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) =
    (radiusFan X a (c T)).erase T := by
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
  ext U
  simp only [mem_filter,mem_erase,radiusFan]
  constructor
  · rintro ⟨hu,ha,ne,r,rt,ru⟩
    rw [← track _ ts ct] at rt
    exact ⟨ne,hu,ha,rt.symm ▸ ru⟩
  rintro ⟨ne,hu,ha,ru⟩
  exact ⟨hu,ha,ne,c T,(track _ ts ct _).mp rfl,ru⟩

theorem energy_eq {X : Finset ℝ²} {c : Finset ℝ² → ℝ}
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) :
    fanEnergy X c = fanMoment X := by
  unfold fanEnergy fanMoment
  rw [ordered_count (flags X) (peers c),flag_sum]
  simp_rw [sum_filter]
  rw [sum_comm (s := X)]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_filter]
  have dom : X.filter (fun a => a ∈ T) = T := by
    ext a
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => (mem_powersetCard.mp ht).1 h
  rw [dom]
  refine sum_congr rfl fun a ha => ?_
  rw [fiber_eq track ht]
  have eq : (flags X).filter (fun u => (T,a) ≠ u ∧ peers c (T,a) u) =
      ((radiusFan X a (c T)).erase T).image (fun U => (U,a)) := by
    ext ⟨U,b⟩
    constructor
    · intro h
      obtain ⟨fl,ne,ab,col⟩ := mem_filter.mp h
      change a = b at ab
      change c T = c U at col
      obtain ⟨hu,hb⟩ := in_flags.mp fl
      obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
      refine mem_image.mpr ⟨U,mem_erase.mpr ⟨fun k => ne (Prod.ext k.symm ab),
        mem_filter.mpr ⟨hu,?_,(track _ us cu _).mp col.symm⟩⟩,Prod.ext rfl ab⟩
      rw [ab]; exact hb
    intro h
    obtain ⟨V,hV,e⟩ := mem_image.mp h
    cases e
    obtain ⟨ne,h⟩ := mem_erase.mp hV
    obtain ⟨hu,ha,ru⟩ := mem_filter.mp h
    obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
    exact mem_filter.mpr ⟨in_flags.mpr ⟨hu,ha⟩,fun e => ne (congrArg Prod.fst e.symm),
      rfl,((track _ us cu _).mpr ru).symm⟩
  rw [eq,card_image_of_injective]
  exact fun U V h => congrArg Prod.fst h

theorem radius_link_bound (X : Finset ℝ²) (cx : X.card = 37)
    (gen : InGeneralPosition (X : Set ℝ²)) :
    21215430 + 2600*(11322 - sharedPairs X) ≤
      70 * fanMoment X + 140 * (rainbowFives X).card := by
  obtain ⟨c,track,lim⟩ := OMA.CircumradiusOverlap.radius_coloring X gen
  have h := energy_core cx gen track lim
  dsimp only at h
  rw [energy_eq track] at h
  omega

end CircumCount

open Erdos827 EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R2.H1 := by
  intro X cx gp
  exact CircumCount.radius_link_bound X cx gp
