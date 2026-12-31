import OMAReductions.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R4
import Mathlib
-- Credit: @Qwert-ly

/-! Exclusion of the index-four and index-six branch by two coset restrictions. -/

open scoped Pointwise BigOperators
open Finset
namespace Rows274
variable {G ι : Type} [Group G] [Fintype G] [Fintype ι]

-- Counting and the coprime-index obstruction, adapted from the parent reduction.
private lemma core_ncard_smul_coset {G : Type*} [Group G] [Finite G] (g : G) (H : Subgroup G) :
    (g • (H : Set G)).ncard = Nat.card H := by
  have h1 : (g • (H : Set G)).ncard = (H : Set G).ncard := by simp
  rw [h1, ← Nat.card_coe_set_eq]
  rfl

private lemma core_sum_inv_index_eq_one {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] (P : Erdos274.Group.ExactCovering G ι) :
    ∑ i : ι, ((P.parts i).index : ℚ)⁻¹ = 1 := by
  classical
  have hsum_card : ∑ i : ι, (Nat.card (P.parts i) : ℚ) = (Fintype.card G : ℚ) := by
    have hdisj : (Set.univ : Set ι).PairwiseDisjoint (fun i => P.reps i • (P.parts i : Set G)) :=
      P.disjoint
    have hncard : (⋃ i, P.reps i • (P.parts i : Set G)).ncard =
        ∑ i : ι, (P.reps i • (P.parts i : Set G)).ncard := by
      rw [Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) (Set.pairwise_univ.mp hdisj),
        finsum_eq_sum_of_fintype]
    rw [P.covers, Set.ncard_univ, Nat.card_eq_fintype_card] at hncard
    have hnat : Fintype.card G = ∑ i : ι, Nat.card (P.parts i) := by
      rw [hncard]
      exact Finset.sum_congr rfl fun i _ => core_ncard_smul_coset (P.reps i) (P.parts i)
    exact_mod_cast hnat.symm
  have hGpos : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ i : ι, ((P.parts i).index : ℚ)⁻¹ = (Nat.card (P.parts i) : ℚ) / (Fintype.card G : ℚ) := by
    intro i
    have hmul : (Nat.card (P.parts i) : ℚ) * ((P.parts i).index : ℚ) = (Fintype.card G : ℚ) := by
      have hnat := Subgroup.card_mul_index (P.parts i)
      rw [Nat.card_eq_fintype_card (α := G)] at hnat
      exact_mod_cast hnat
    have hidx : ((P.parts i).index : ℚ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hGpos hmul.symm
    field_simp [hidx, hGpos]
    linarith
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div, hsum_card, div_self hGpos]

/-- Two disjoint left cosets have noncoprime subgroup indices. -/
private theorem core_not_coprime_of_disjoint (H K : Subgroup G) {a b : G}
    (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    ¬ H.index.Coprime K.index := by
  classical
  intro hcop
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : Fintype (G ⧸ (H ⊓ K)) := Fintype.ofFinite _
  let f (q : G ⧸ (H ⊓ K)) : (G ⧸ H) × (G ⧸ K) :=
    (Subgroup.quotientMapOfLE inf_le_left q, Subgroup.quotientMapOfLE inf_le_right q)
  have hinj : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro x y he
    have hH := congrArg Prod.fst he
    have hK := congrArg Prod.snd he
    simp only [f, Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq] at hH hK
    exact QuotientGroup.eq.mpr ⟨hH, hK⟩
  have hmiss : ((QuotientGroup.mk a : G ⧸ H), (QuotientGroup.mk b : G ⧸ K)) ∉
      Set.range f := by
    rintro ⟨q, he⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    have hH := (congrArg Prod.fst he).symm
    have hK := (congrArg Prod.snd he).symm
    simp only [f, Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq] at hH hK
    exact Set.disjoint_left.mp hd ((mem_leftCoset_iff a).mpr hH) ((mem_leftCoset_iff b).mpr hK)
  have hlt : (H ⊓ K).index < H.index * K.index := by
    simpa only [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_prod] using
      Fintype.card_lt_of_injective_of_notMem f hinj hmiss
  have hdiv : H.index * K.index ∣ (H ⊓ K).index := by
    rw [← hcop.lcm_eq_mul]
    exact Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdiv)) hlt


private abbrev Cover (X : Type) [Group X] (I : Type) [Fintype I] := Erdos274.Group.ExactCovering X I

private def rows (H : Subgroup G) (b : G) (K : Subgroup G) : Set (G ⧸ H) :=
  {q | ∃ x ∈ b • (K : Set G), (QuotientGroup.mk x : G ⧸ H) = q}

omit [Fintype G] [Fintype ι] in
private theorem row_card (H : Subgroup G) (b : G) (K : Subgroup G) :
    (rows H b K).ncard = H.relIndex K := by
  let f : (K ⧸ H.subgroupOf K) → G ⧸ H := fun q =>
    Quotient.liftOn' q (fun k : K => (QuotientGroup.mk (b * (k : G)) : G ⧸ H)) (by
      intro x y h
      apply QuotientGroup.eq.mpr
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at h
      exact h)
  have hf (k : K) : f (QuotientGroup.mk k) = QuotientGroup.mk (b * (k : G)) := rfl
  have hin : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro x y he
    change (QuotientGroup.mk (b * (x : G)) : G ⧸ H) = QuotientGroup.mk (b * (y : G)) at he
    rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at he
    exact QuotientGroup.eq.mpr he
  have hr : rows H b K = Set.range f := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨QuotientGroup.mk (⟨b⁻¹ * x,(mem_leftCoset_iff b).mp hx⟩ : K), ?_⟩
      rw [hf]
      simp
    · rintro ⟨q,rfl⟩
      obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨_, mem_leftCoset b k.property, rfl⟩
  rw [hr, Set.ncard_range_of_injective hin]
  rfl

omit [Fintype G] in
private theorem misses (P : Cover G ι) {a i : ι} (hi : i ≠ a) :
    (QuotientGroup.mk (P.reps a) : G ⧸ P.parts a) ∉
      rows (P.parts a) (P.reps i) (P.parts i) := by
  rintro ⟨x,hx,he⟩
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ _) (Set.mem_univ _) hi)
    hx ((mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp he.symm))


private theorem outside (P : Cover G ι) (a : ι) (ha : (P.parts a).index = 4) :
    ({(QuotientGroup.mk (P.reps a) : G ⧸ P.parts a)}ᶜ : Set (G ⧸ P.parts a)).ncard = 3 := by
  rw [Set.ncard_compl, Set.ncard_singleton, ← Subgroup.index_eq_card, ha]

private theorem profile (P : Cover G ι) {a i : ι} (ha : (P.parts a).index = 4)
    (hi : i ≠ a) :
    let t := (P.parts a).relIndex (P.parts i)
    let e := (P.parts i).relIndex (P.parts a)
    0 < t ∧ t ≤ 3 ∧ t * (P.parts i).index = 4 * e := by
  have hs : rows (P.parts a) (P.reps i) (P.parts i) ⊆
      {(QuotientGroup.mk (P.reps a) : G ⧸ P.parts a)}ᶜ := by
    rintro x hx (rfl : x = _)
    exact misses P hi hx
  have ht := Set.ncard_le_ncard hs
  rw [row_card, outside P a ha] at ht
  refine ⟨Nat.card_pos, ht, ?_⟩
  have h := Subgroup.relIndex_mul_index (inf_le_left : P.parts a ⊓ P.parts i ≤ P.parts a)
  have g := Subgroup.relIndex_mul_index (inf_le_right : P.parts a ⊓ P.parts i ≤ P.parts i)
  rw [Subgroup.inf_relIndex_left, ha, mul_comm] at h
  rw [Subgroup.inf_relIndex_right] at g
  exact g.trans h.symm

private theorem together (P : Cover G ι) {a b c : ι} (ha : (P.parts a).index = 4)
    (hb : b ≠ a) (hc : c ≠ a)
    (tb : 2 ≤ (P.parts a).relIndex (P.parts b))
    (tc : 2 ≤ (P.parts a).relIndex (P.parts c)) :
    ∃ q, q ∈ rows (P.parts a) (P.reps b) (P.parts b) ∧
      q ∈ rows (P.parts a) (P.reps c) (P.parts c) := by
  by_contra! hn
  let S := fun i => rows (P.parts a) (P.reps i) (P.parts i)
  have hd : Disjoint (S b) (S c) := Set.disjoint_left.mpr fun _ h => hn _ h
  have hs : S b ∪ S c ⊆ {(QuotientGroup.mk (P.reps a) : G ⧸ P.parts a)}ᶜ := by
    rintro x hx (rfl : x = _)
    exact hx.elim (misses P hb) (misses P hc)
  have ht := Set.ncard_le_ncard hs
  rw [Set.ncard_union_eq hd, outside P a ha] at ht
  unfold S at ht
  rw [row_card, row_card] at ht
  omega


-- Passing to the inverse cells interchanges the two directions of the cover.
private theorem orient (P : Cover G ι) {a i : ι} (ha : (P.parts a).index = 4)
    (hi : i ≠ a) :
    ∃ Q : Cover G ι, (∀ j, (Q.parts j).index = (P.parts j).index) ∧
      (Q.parts a).relIndex (Q.parts i) < 3 := by
  by_cases h : (P.parts a).relIndex (P.parts i) < 3
  · exact ⟨P, fun _ => rfl,h⟩
  let L (j : ι) := (P.parts j).map (MulAut.conj (P.reps j)).toMonoidHom
  have hm (j : ι) (x : G) :
      x ∈ (P.reps j)⁻¹ • (L j : Set G) ↔ x⁻¹ ∈ P.reps j • (P.parts j : Set G) := by
    rw [mem_leftCoset_iff, mem_leftCoset_iff, inv_inv]
    constructor
    · rintro ⟨k,hk,he⟩
      change P.reps j * k * (P.reps j)⁻¹ = _ at he
      have he' : k⁻¹ = (P.reps j)⁻¹ * x⁻¹ := by
        have hx : k * (P.reps j)⁻¹ = x := mul_left_cancel ((mul_assoc _ _ _).symm.trans he)
        rw [← hx]; group
      exact he' ▸ (P.parts j).inv_mem hk
    · intro hx
      refine ⟨_, (P.parts j).inv_mem hx, ?_⟩
      change P.reps j * ((P.reps j)⁻¹ * x⁻¹)⁻¹ * (P.reps j)⁻¹ = _
      group
  let Q : Cover G ι :=
    { parts := L
      reps := fun j => (P.reps j)⁻¹
      nonempty j := ⟨1,(L j).one_mem⟩
      disjoint := by
        intro j _ k _ hjk
        exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp
          (P.disjoint (Set.mem_univ _) (Set.mem_univ _) hjk) ((hm j x).mp hx) ((hm k x).mp hy)
      covers := by
        apply Set.eq_univ_of_forall
        intro x
        have hx : x⁻¹ ∈ ⋃ j, P.reps j • (P.parts j : Set G) := P.covers ▸ Set.mem_univ _
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨j,(hm j x).mpr hj⟩ }
  refine ⟨Q,fun j => (P.parts j).index_map_equiv (MulAut.conj _),?_⟩
  suffices L i ≤ L a by
    change (L a).relIndex (L i) < 3
    rw [Subgroup.relIndex_eq_one.mpr this]; decide
  have he : rows (P.parts a) (P.reps i) (P.parts i) =
      {(QuotientGroup.mk (P.reps a) : G ⧸ P.parts a)}ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro x hx (rfl : x = _)
      exact misses P hi hx
    rw [outside P a ha, row_card]
    exact le_of_not_gt h
  rintro _ ⟨k,hk,rfl⟩
  let z := P.reps i * k * (P.reps i)⁻¹
  have hz : (QuotientGroup.mk (z * P.reps a) : G ⧸ P.parts a) = QuotientGroup.mk (P.reps a) := by
    by_contra hn
    have hm' : QuotientGroup.mk (z * P.reps a) ∈ rows (P.parts a) (P.reps i) (P.parts i) := by
      rw [he]; exact hn
    obtain ⟨x,hx,hq⟩ := hm'
    apply misses P hi
    refine ⟨z⁻¹ * x, (mem_leftCoset_iff _).mpr ?_, QuotientGroup.eq.mpr ?_⟩
    · rw [show (P.reps i)⁻¹ * (z⁻¹ * x) = k⁻¹ * ((P.reps i)⁻¹ * x) by unfold z; group]
      exact (P.parts i).mul_mem ((P.parts i).inv_mem hk) ((mem_leftCoset_iff _).mp hx)
    · rw [show (z⁻¹ * x)⁻¹ * P.reps a = x⁻¹ * (z * P.reps a) by group]
      exact QuotientGroup.eq.mp hq
  refine ⟨_, QuotientGroup.eq.mp hz.symm, ?_⟩
  change P.reps a * ((P.reps a)⁻¹ * (z * P.reps a)) * (P.reps a)⁻¹ = z
  group

omit [Fintype G] in
private theorem slice (P : Cover G ι) (H : Subgroup G) (q : G ⧸ H) :
    ∃ (F : Finset ι) (Q : Cover H F),
      (∀ i, i ∈ F ↔ q ∈ rows H (P.reps i) (P.parts i)) ∧
      (∀ i : F, (Q.parts i).index = (P.parts i.val).relIndex H) := by
  classical
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  let N := H
  let cell (j : ι) : Set G := P.reps j • (P.parts j : Set G)
  let F : Finset ι := Finset.univ.filter fun j => ((a • (N : Set G)) ∩ cell j).Nonempty
  have hF (j : ι) : j ∈ F ↔ ((a • (N : Set G)) ∩ cell j).Nonempty := by
    simp [F]
  let g (j : F) : G := Classical.choose ((hF j.val).mp j.property)
  have hg (j : F) : g j ∈ a • (N : Set G) ∧ g j ∈ cell j.val :=
    Classical.choose_spec ((hF j.val).mp j.property)
  let reps (j : F) : N := ⟨a⁻¹ * g j, (mem_leftCoset_iff a).mp (hg j).1⟩
  let parts (j : F) := (P.parts j.val).subgroupOf N
  have hpull (j : F) (n : N) :
      n ∈ reps j • (parts j : Set N) ↔ a * (n : G) ∈ cell j.val := by
    have hc : cell j.val = g j • (P.parts j.val : Set G) :=
      (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp (hg j).2)
    rw [hc]
    simp only [mem_leftCoset_iff]
    change (a⁻¹ * g j)⁻¹ * (n : G) ∈ P.parts j.val ↔
      (g j)⁻¹ * (a * (n : G)) ∈ P.parts j.val
    simp [mul_assoc]
  let Q : Erdos274.Group.ExactCovering N F :=
    { parts := parts
      reps := reps
      nonempty j := ⟨1, (parts j).one_mem⟩
      disjoint := by
        intro i _ j _ hij
        have hd := P.disjoint (Set.mem_univ i.val) (Set.mem_univ j.val)
          (fun h => hij (Subtype.ext h))
        exact Set.disjoint_left.mpr fun n hi hj => Set.disjoint_left.mp hd
          ((hpull i n).mp hi) ((hpull j n).mp hj)
      covers := by
        apply Set.eq_univ_of_forall
        intro n
        have hn : a * (n : G) ∈ ⋃ j, cell j := P.covers ▸ Set.mem_univ _
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
        let k : F := ⟨j, (hF j).mpr ⟨a * (n : G), mem_leftCoset a n.property, hj⟩⟩
        exact Set.mem_iUnion.mpr ⟨k, (hpull k n).mpr hj⟩ }
  refine ⟨F, Q, ?_, fun _ => rfl⟩
  intro i
  rw [hF]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,hy,(QuotientGroup.eq.mpr ((mem_leftCoset_iff a).mp hx)).symm⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,(mem_leftCoset_iff a).mpr (QuotientGroup.eq.mp hy.symm),hx⟩

private theorem sixRows (P : Cover G ι) {a i : ι} (ha : (P.parts a).index = 4)
    {m : ℕ} (hm : ¬ 2 ∣ m) (hi : (P.parts i).index = 6 * m) :
    (P.parts a).relIndex (P.parts i) = 2 ∧ (P.parts i).relIndex (P.parts a) = 3 * m := by
  have hn : i ≠ a := by rintro rfl; omega
  obtain ⟨hl,hu,he⟩ := profile P ha hn
  rw [hi] at he
  have ht : (P.parts a).relIndex (P.parts i) = 1 ∨
      (P.parts a).relIndex (P.parts i) = 2 ∨ (P.parts a).relIndex (P.parts i) = 3 := by omega
  rcases ht with ht | ht | ht <;> rw [ht] at he <;> omega

private theorem sliceSix (P : Cover G ι) {a b c : ι} (ha : (P.parts a).index = 4)
    (hb : (P.parts b).index = 6) (hc : c ≠ a)
    (tc : 2 ≤ (P.parts a).relIndex (P.parts c)) :
    ∃ (F : Finset ι) (Q : Cover (P.parts a) F),
      b ∈ F ∧ c ∈ F ∧ a ∉ F ∧
      (∀ i : F, (Q.parts i).index = (P.parts i.val).relIndex (P.parts a)) ∧
      (∀ i : F, 3 ∣ (Q.parts i).index) := by
  classical
  let : Fintype (P.parts a) := Fintype.ofFinite _
  have hn : b ≠ a := by rintro rfl; omega
  obtain ⟨tb,eb⟩ := sixRows P ha (m := 1) (by decide) hb
  obtain ⟨q,hq,hc'⟩ := together P ha hn hc tb.ge tc
  obtain ⟨F,Q,hF,he⟩ := slice P (P.parts a) q
  let j : F := ⟨b,(hF b).mpr hq⟩
  have hj : (Q.parts j).index = 3 := (he j).trans eb
  refine ⟨F,Q,j.property,(hF c).mpr hc',?_,he,?_⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := (hF a).mp h
    rw [← QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hx)] at hq
    exact misses P hn hq
  intro i
  by_cases h : j = i
  · rw [← h,hj]
  have hh := core_not_coprime_of_disjoint _ _
    (Q.disjoint (Set.mem_univ _) (Set.mem_univ _) h)
  rw [hj] at hh
  exact Classical.byContradiction fun hd => hh ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hd)

private theorem cap (A : Finset ℕ) (m : ℕ) (w : ℕ → ℚ) (c : ℚ) (B : List ℕ)
    (hm : A.card ≤ m) (hc : 0 ≤ c) (hn : B.Nodup)
    (hout : ∀ x ∈ A, x ∉ B → w x ≤ c) :
    ∑ x ∈ A, w x ≤ m * c + (B.map fun x => max (w x - c) 0).sum := by
  let f (x : ℕ) := max (w x - c) 0
  have hsub : ∑ x ∈ A, f x ≤ ∑ x ∈ B.toFinset, f x := by
    calc
      _ = ∑ x ∈ A ∩ B.toFinset, f x := by
        symm
        apply sum_subset inter_subset_left
        intro x hx h
        have h' : x ∉ B := fun he => h (mem_inter.mpr ⟨hx,List.mem_toFinset.mpr he⟩)
        exact max_eq_right (sub_nonpos.mpr (hout x hx h'))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => le_max_right _ _)
  rw [List.sum_toFinset f hn] at hsub
  calc
    _ ≤ ∑ x ∈ A, (c + f x) := sum_le_sum fun x _ => by
      have h : w x - c ≤ f x := le_max_left _ _
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc) hsub


private def bonus (p x : ℕ) : ℕ :=
  if p = 0 ∨ ¬ p ∣ x ∨ x = 8 * p then 0
  else if ¬ 4 ∣ x then 6 else if ¬ 3 ∣ x then 8 else if ¬ 8 ∣ x then 12 else 24

private def cost (p x : ℕ) : ℚ := ((12 + bonus p x : ℕ) : ℚ) / x

private abbrev basic (x : ℕ) := 0 < x ∧ (4 ∣ x ∨ 6 ∣ x)
private abbrev clean (x : ℕ) :=
  basic x ∧ x ≠ 20 ∧ x ≠ 28 ∧ x ≠ 44 ∧ x ≠ 52 ∧ x ≠ 68 ∧ x ≠ 76
private abbrev clean' (x : ℕ) := clean x ∧ x ≠ 42 ∧ x ≠ 66

private theorem budget (A : Finset ℕ) (hm : A.card ≤ 18)
    (p D : ℕ) (R : ℕ → Prop) (B : List ℕ) (L : ℚ)
    (hr : ∀ x ∈ A, R x) (hp : ∀ x ∈ A, 0 < x) (hd : 0 < D)
    (hn : B.Nodup)
    (hb : ∀ i : Fin (3 * D), R i.val → (12 + bonus p i.val) * D > 12 * i.val → i.val ∈ B)
    (hc : (18 : ℚ) * (12 / D) + (B.map fun x => max (cost p x - 12 / D) 0).sum < L) :
    ∑ x ∈ A, cost p x < L := by
  refine (cap A 18 (cost p) (12 / D) B hm (by positivity) hn ?_).trans_lt ?_
  · intro x hx hn'
    have hx' := hp x hx
    have h : (12 + bonus p x) * D ≤ 12 * x := by
      by_contra! he
      have hle : bonus p x ≤ 24 := by unfold bonus; split_ifs <;> decide
      have ht : x < 3 * D := by
        have := Nat.mul_le_mul_right D hle
        rw [add_mul] at he
        omega
      exact hn' (hb ⟨x,ht⟩ (hr x hx) he)
    unfold cost
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast h
  · exact_mod_cast hc

private theorem cap_small (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, basic x) :
    ∑ x ∈ A, cost 0 x < 15 := by
  exact budget A hm 0 54 basic
    [4,6,8,12,16,18,20,24,28,30,32,36,40,42,44,48,52] 15 hr (fun x hx => (hr x hx).1) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem cap_last (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, clean' x ∧ x ≠ 30) :
    ∑ x ∈ A, cost 0 x < 12 := by
  exact budget A hm 0 80 (fun x => clean' x ∧ x ≠ 30)
    [4,6,8,12,16,18,24,32,36,40,48,54,56,60,64,72,78] 12 hr (fun x hx => (hr x hx).1.1.1.1) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem cap_seven (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, clean x) :
    ∑ x ∈ A, cost 7 x < 13 := by
  exact budget A hm 7 60 clean
    [4,6,8,12,16,18,24,30,32,36,40,42,48,54,56,84,168] 13 hr (fun x hx => (hr x hx).1.1) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem cap_eleven (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, clean x) :
    ∑ x ∈ A, cost 11 x < 13 := by
  exact budget A hm 11 64 clean
    [4,6,8,12,16,18,24,30,32,36,40,42,48,54,56,60,66] 13 hr (fun x hx => (hr x hx).1.1) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem cap_five (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, clean' x) :
    ∑ x ∈ A, cost 5 x < 13 := by
  exact budget A hm 5 54 clean'
    [4,6,8,12,16,18,24,30,32,36,40,48,60,80,120] 13 hr (fun x hx => (hr x hx).1.1.1) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)


private theorem primeFacts {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ 2 ∣ p ∧ ¬ 3 ∣ p ∧ p.Coprime 4 ∧ p.Coprime 6 := by
  have h2 : ¬ 2 ∣ p := fun h => absurd
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h) (by omega)
  have h3 : ¬ 3 ∣ p := fun h => absurd
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h) (by omega)
  have h := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  exact ⟨h2,h3,h.mul_right h,h.mul_right
    (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm)⟩

private theorem transfer {p t x e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ht : 0 < t) (hu : t ≤ 3) (he : t * x = 4 * e) (h : p ∣ e) : p ∣ x := by
  have hd : p ∣ t * x := he.symm ▸ dvd_mul_of_dvd_right h 4
  exact (hp.dvd_mul.mp hd).resolve_left (fun h' => by have := Nat.le_of_dvd ht h'; omega)

private theorem primeRow (P : Cover G ι) (hk : Fintype.card ι ≤ 18)
    (hi : Function.Injective fun j => (P.parts j).index)
    (hr : ∀ j, basic (P.parts j).index) {a i : ι} (ha : (P.parts a).index = 4)
    (hne : i ≠ a) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hei : (P.parts i).relIndex (P.parts a) = p) : False := by
  classical
  let H := P.parts a
  let : Fintype H := Fintype.ofFinite _
  obtain ⟨F,Q,hF,he⟩ := slice P H (QuotientGroup.mk (P.reps i))
  let j : F := ⟨i,(hF i).mpr ⟨_,mem_own_leftCoset (P.parts i).toSubmonoid _,rfl⟩⟩
  have hj : (Q.parts j).index = p := (he j).trans hei
  have hnot : a ∉ F := by
    intro h
    obtain ⟨x,hx,hq⟩ := (hF a).mp h
    apply misses P hne
    exact ⟨_,mem_own_leftCoset (P.parts i).toSubmonoid _,
      hq.symm.trans (QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hx)).symm⟩
  let n (l : F) := (P.parts l.val).index
  let e (l : F) := (Q.parts l).index
  have link (l : F) : p ∣ n l ∧ n l ≤ 4 * e l := by
    have hd : p ∣ e l := by
      by_cases h : j = l
      · rw [← h]; exact dvd_of_eq hj.symm
      have hh := core_not_coprime_of_disjoint _ _
        (Q.disjoint (Set.mem_univ _) (Set.mem_univ _) h)
      rw [hj] at hh
      exact Classical.byContradiction fun h' => hh (hp.coprime_iff_not_dvd.mpr h')
    obtain ⟨ht,hu,hx⟩ := profile P ha (show l.val ≠ a from fun h => hnot (h ▸ l.property))
    unfold e at hd ⊢
    rw [he] at hd ⊢
    exact ⟨transfer hp h5 ht hu hx hd, hx ▸ Nat.le_mul_of_pos_left _ ht⟩
  let u (l : F) := n l / p
  have hu (l : F) : p * u l = n l := Nat.mul_div_cancel' (link l).1
  have hin : Function.Injective u := by
    intro x y h
    exact Subtype.ext (hi ((hu x).symm.trans (by rw [h,hu])))
  have hb (l : F) : basic (u l) := by
    have h : basic (n l) := hr _
    rw [← hu] at h
    refine ⟨Nat.pos_of_ne_zero fun hz => h.1.ne' (by rw [hz,mul_zero]), ?_⟩
    obtain ⟨_,_,h4,h6⟩ := primeFacts hp h5
    exact h.2.imp h4.symm.dvd_of_dvd_mul_left h6.symm.dvd_of_dvd_mul_left
  have hm : (univ.image u).card ≤ 18 :=
    card_image_le.trans (by rw [card_univ,Fintype.card_coe]; exact (card_le_univ F).trans hk)
  have hc := cap_small _ hm (by
    intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    exact hb l)
  rw [sum_image hin.injOn] at hc
  have hh (l : F) (_ : l ∈ univ) : (15 : ℚ) * (e l : ℚ)⁻¹ ≤ cost 0 (u l) := by
    have he' : 0 < e l := Nat.card_pos
    have hu' := (hb l).1
    have hle : 5 * u l ≤ 4 * e l := (Nat.mul_le_mul_right _ h5).trans ((hu l).le.trans (link l).2)
    have hq : (5 : ℚ) * u l ≤ 4 * e l := by exact_mod_cast hle
    rw [cost, show bonus 0 (u l) = 0 by simp [bonus], ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    linarith
  have hs := (sum_le_sum hh).trans_lt hc
  rw [← mul_sum, show ∑ l, (e l : ℚ)⁻¹ = 1 from core_sum_inv_index_eq_one Q, mul_one] at hs
  exact (lt_irrefl _) hs


private theorem excludeFour (P : Cover G ι) (hk : Fintype.card ι ≤ 18)
    (hi : Function.Injective fun j => (P.parts j).index)
    (hr : ∀ j, basic (P.parts j).index) {a b : ι} (ha : (P.parts a).index = 4)
    (hb : (P.parts b).index = 6) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (i : ι) (hi' : (P.parts i).index = 4 * p) : False := by
  have hn : i ≠ a := by rintro rfl; omega
  obtain ⟨Q,hQ,ht⟩ := orient P ha hn
  have ha' := (hQ a).trans ha
  obtain ⟨hl,_,he⟩ := profile Q ha' hn
  rw [hQ,hi'] at he
  by_cases h : (Q.parts a).relIndex (Q.parts i) = 1
  · rw [h] at he
    have hin : Function.Injective fun j => (Q.parts j).index :=
      fun j k heq => hi ((hQ j).symm.trans (heq.trans (hQ k)))
    exact primeRow Q hk hin (fun j => by rw [hQ]; exact hr j) ha' hn hp h5 (by omega)
  obtain ⟨F,R,_,hF,_,hR,hd⟩ := sliceSix Q ha' ((hQ b).trans hb) hn (by omega)
  have h3 := hd ⟨i,hF⟩
  rw [hR] at h3
  change 3 ∣ (Q.parts i).relIndex (Q.parts a) at h3
  rw [show (Q.parts a).relIndex (Q.parts i) = 2 by omega] at he
  have := (primeFacts hp h5).2.1
  omega

-- Relative denominators in the second restriction give a lower bound on the
-- mass of indices divisible by p. The 8p cell is oriented away from this row.
private theorem bonusBound {p t x e f : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ht : 0 < t) (hu : t ≤ 3) (he : t * x = 4 * e)
    (hf : e = 3 * f ∨ e = 6 * f) (hd : p ∣ f) (hor : x = 8 * p → t < 3) :
    x ≤ bonus p x * f := by
  have hx := transfer hp h5 ht hu he (show p ∣ e by
    rcases hf with h|h <;> rw [h] <;> exact dvd_mul_of_dvd_right hd _)
  have hn : x ≠ 8 * p := by
    intro h
    have := hor h
    have h3 := (primeFacts hp h5).2.1
    rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl <;> omega
  rw [bonus, if_neg (show ¬ (p = 0 ∨ ¬ p ∣ x ∨ x = 8 * p) by omega)]
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl|rfl|rfl <;>
    split_ifs <;> omega

private theorem bonusTerm {p t x e f : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ht : 0 < t) (hu : t ≤ 3) (he : t * x = 4 * e)
    (hf : e = 3 * f ∨ e = 6 * f) (hd : p ∣ f) (hor : x = 8 * p → t < 3)
    (hx : 0 < x) (hf' : 0 < f) :
    (f : ℚ)⁻¹ ≤ (bonus p x : ℚ) / x := by
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast bonusBound hp h5 ht hu he hf hd hor


private theorem sixMass (P : Cover G ι)
    {a b c : ι} (ha : (P.parts a).index = 4) (hb : (P.parts b).index = 6)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hc : (P.parts c).index = 6 * p)
    (hor : ∀ j, (P.parts j).index = 8 * p → (P.parts a).relIndex (P.parts j) < 3) :
    1 ≤ ∑ j, (bonus p (P.parts j).index : ℚ) / (P.parts j).index := by
  classical
  let : Fintype (P.parts a) := Fintype.ofFinite _
  have hn : c ≠ a := by rintro rfl; omega
  obtain ⟨tc,ec⟩ := sixRows P ha (primeFacts hp h5).1 hc
  obtain ⟨F,Q,hbF,hcF,haF,he,_⟩ := sliceSix P ha hb hn tc.ge
  let u : F := ⟨b,hbF⟩
  let v : F := ⟨c,hcF⟩
  have hu : (Q.parts u).index = 3 := (he u).trans (sixRows P ha (m := 1) (by decide) hb).2
  have hv : (Q.parts v).index = 3 * p := (he v).trans ec
  have hne : v ≠ u := by intro h; rw [h,hu] at hv; omega
  obtain ⟨T,f,hvT,_,hfac,hpos,hcop,hs⟩ :=
    OMA.R_Erdos274_herzog_schonheim_R1_H2_R1.core_fiber_cert_of_ne Q u v hu hne
  have hfv : f v = p := by
    have := hfac v hvT
    have := (primeFacts hp h5).1
    omega
  have hd (j) (h : j ∈ T) : p ∣ f j := by
    by_cases hh : v = j
    · rw [← hh,hfv]
    by_contra hh'
    have hnc := hcop v hvT j h hh
    rw [hfv] at hnc
    exact hnc (hp.coprime_iff_not_dvd.mpr hh')
  let w (j : ι) : ℚ := (bonus p (P.parts j).index : ℚ) / (P.parts j).index
  have hle (j : F) (h : j ∈ T) : (f j : ℚ)⁻¹ ≤ w j.val := by
    have hja : j.val ≠ a := fun hh => haF (hh ▸ j.property)
    obtain ⟨ht,hl,hx⟩ := profile P ha hja
    have hf := hfac j h
    rw [he] at hf
    exact bonusTerm hp h5 ht hl hx hf (hd j h) (hor j.val)
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (hpos j h)
  have hw (j : ι) : 0 ≤ w j := by unfold w; positivity
  calc
    1 = ∑ j ∈ T, (f j : ℚ)⁻¹ := hs.symm
    _ ≤ ∑ j ∈ T, w j.val := sum_le_sum hle
    _ = ∑ j ∈ T.image Subtype.val, w j := (sum_image Subtype.val_injective.injOn).symm
    _ ≤ ∑ j, w j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hw j)

private theorem excludeSix (P : Cover G ι)
    (hi : Function.Injective fun j => (P.parts j).index)
    (hs : ∑ j, ((P.parts j).index : ℚ)⁻¹ = 1)
    {a b : ι} (ha : (P.parts a).index = 4) (hb : (P.parts b).index = 6)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hcap : ∑ x ∈ univ.image (fun j => (P.parts j).index), cost p x < 13)
    (c : ι) (hc : (P.parts c).index = 6 * p) : False := by
  classical
  have hex : ∃ Q : Cover G ι, (∀ j, (Q.parts j).index = (P.parts j).index) ∧
      (∀ j, (Q.parts j).index = 8 * p → (Q.parts a).relIndex (Q.parts j) < 3) := by
    by_cases h : ∃ j, (P.parts j).index = 8 * p
    · obtain ⟨i,hi'⟩ := h
      have hn : i ≠ a := by rintro rfl; omega
      obtain ⟨Q,hQ,ht⟩ := orient P ha hn
      refine ⟨Q,hQ,fun j hj => ?_⟩
      have : j = i := hi ((hQ j).symm.trans (hj.trans hi'.symm))
      exact this.symm ▸ ht
    exact ⟨P,fun _ => rfl,fun j hj => (h ⟨j,hj⟩).elim⟩
  obtain ⟨Q,hQ,ho⟩ := hex
  have h := sixMass Q ((hQ a).trans ha) ((hQ b).trans hb) hp h5 ((hQ c).trans hc) ho
  simp only [hQ] at h
  rw [sum_image hi.injOn] at hcap
  simp only [cost, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv, add_mul, sum_add_distrib,
    ← mul_sum, hs] at hcap
  simp only [div_eq_mul_inv] at h
  linarith


end Rows274

open Rows274 in
theorem OMA.solution : OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R4.H2 := by
  intro G _ _ _ k _ hk P _ n hi h4 h6 hr hs
  classical
  obtain ⟨a,ha⟩ := h4
  obtain ⟨b,hb⟩ := h6
  let A := univ.image n
  have hm : A.card ≤ 18 := card_image_le.trans (by simpa using hk)
  have hbasic (j) : basic (n j) :=
    ⟨Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,hr j⟩
  have ex (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (j) : n j ≠ 4 * p :=
    excludeFour P (by simpa using hk) hi hbasic ha hb hp h5 j
  have hclean (x) (hx : x ∈ A) : clean x := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨hbasic j,ex 5 (by decide) (by decide) j,ex 7 (by decide) (by decide) j,
      ex 11 (by decide) (by decide) j,ex 13 (by decide) (by decide) j,
      ex 17 (by decide) (by decide) j,ex 19 (by decide) (by decide) j⟩
  have hclean' (x) (hx : x ∈ A) : clean' x := by
    refine ⟨hclean x hx,?_⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨excludeSix P hi hs ha hb (p := 7) (by decide) (by decide) (cap_seven A hm hclean) j,
      excludeSix P hi hs ha hb (p := 11) (by decide) (by decide) (cap_eleven A hm hclean) j⟩
  have h := cap_last A hm (by
    intro x hx
    refine ⟨hclean' x hx,?_⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact excludeSix P hi hs ha hb (p := 5) (by decide) (by decide) (cap_five A hm hclean') j)
  unfold A at h
  rw [sum_image hi.injOn] at h
  simp only [cost, bonus, true_or, if_true, add_zero, Nat.cast_ofNat, div_eq_mul_inv,
    ← mul_sum, hs, mul_one] at h
  exact (lt_irrefl _) h
