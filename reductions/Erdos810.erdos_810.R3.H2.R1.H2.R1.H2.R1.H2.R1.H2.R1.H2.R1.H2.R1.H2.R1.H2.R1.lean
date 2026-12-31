import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Finite

-- Credit: @surjray
/-
# Erdős 810 via orientations and Hall deficiency

The available labels at an edge depend only on the neighborhoods of
its row and the directions at its column. Each column has a separate
copy of the label pairs. The hypothesis asks for a lower bound on
the number of cells admitting a slot shared with few other cells.

The partial form of Hall's theorem is H1, proved below. The application
pays a factor K for slot congestion, then a factor of three for the
two deletions. The converse uses the parent extraction and the fact
that there are at most n squared eligibilities. H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph

/-- Buy any subset of the left vertices, then pay for all the neighbors
of the remaining left vertices. Lower bounds on all such costs give a partial matching. -/
def H1 : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β] [Nonempty β]
    (T : Finset α) (L : α → Finset β) (K w : ℕ),
    (∀ D : Finset α, D ⊆ T → w ≤ K * (D.card + ((T \ D).biUnion L).card)) →
    ∃ S : Finset α, S ⊆ T ∧ w ≤ K * S.card ∧
      ∃ f : α → β, Set.InjOn f (↑S) ∧ ∀ e ∈ S, f e ∈ L e

/-- An arrow from y to v allows y to be chosen in a row meeting v.
Different secondary labels may use opposite arrows only inside a group.
There is no simultaneous choice of slots in the last condition. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ b m : ℕ, k ≤ b → k ≤ m →
    let n := b * m
    ∃ (T : Finset (Fin n × Fin n)) (C : Fin n → Fin b) (J : Fin n → Fin m)
      (A : Fin b → Fin m → Fin n → Fin n → Prop)
      (L : Fin n × Fin n → Finset (Fin n × Fin b × Fin m)),
      (∀ i j, C i = C j → J i = J j → i = j) ∧
      (∀ a z t u v, u ≠ v → A a z u v → A a t v u → C u = C v ∧ z ≠ t) ∧
      (∀ e ∈ T, ∀ u a z, (u,a,z) ∈ L e ↔
        e.2 = u ∧ ∀ v, u ≠ v → (e.1,v) ∈ T → A a z u v) ∧
      ∃ Y : Finset (Fin n × Fin n), Y ⊆ T ∧ (4 * n) ^ 2 ≤ K * Y.card ∧
        ∀ e ∈ Y, ∃ t ∈ L e, (T.filter (fun f => t ∈ L f)).card ≤ K

/-- Supply every index with the same dummy values and count how many
indices a system of distinct representatives can send to a dummy. -/
theorem partial_hall : H1 := by
  classical
  intro α β _ _ _ ne T L K w cut
  obtain ⟨b₀⟩ := ne
  have total : w ≤ K * T.card := by simpa using cut T (Subset.refl T)
  have ex : ∃ r : ℕ, w ≤ K * r := ⟨T.card, total⟩
  let r := Nat.find ex
  have enough : w ≤ K * r := Nat.find_spec ex
  have small : r ≤ Fintype.card α := (Nat.find_min' ex total).trans T.card_le_univ
  let d := Fintype.card α - r
  let B (e : α) := if e ∈ T then L e else ∅
  let U (e : α) := (B e).disjSum (univ : Finset (Fin d))
  have hall (I : Finset α) : I.card ≤ (I.biUnion U).card := by
    by_cases h : I.Nonempty
    · have inc : (T \ (T \ I)).biUnion L ⊆ I.biUnion B := by
        intro z hz
        obtain ⟨e, he, hz⟩ := mem_biUnion.mp hz
        obtain ⟨het, hne⟩ := mem_sdiff.mp he
        have hi : e ∈ I := by
          by_contra hn
          exact hne (mem_sdiff.mpr ⟨het, hn⟩)
        exact mem_biUnion.mpr ⟨e, hi, by simpa [B, het] using hz⟩
      have sub : T \ I ⊆ univ \ I :=
        fun e he => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp he).2⟩
      have hr : r ≤ (univ \ I).card + (I.biUnion B).card :=
        (Nat.find_min' ex (cut (T \ I) sdiff_subset)).trans
          (Nat.add_le_add (card_le_card sub) (card_le_card inc))
      have pad : (I.biUnion B).disjSum (univ : Finset (Fin d)) ⊆ I.biUnion U := by
        rintro (z|z) hz
        · obtain ⟨e, he, hz⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hz)
          exact mem_biUnion.mpr ⟨e, he, inl_mem_disjSum.mpr hz⟩
        · obtain ⟨e, he⟩ := h
          exact mem_biUnion.mpr ⟨e, he, inr_mem_disjSum.mpr (mem_univ z)⟩
      apply le_trans _ (card_le_card pad)
      rw [card_disjSum, card_univ, Fintype.card_fin]
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at hr
      have := I.card_le_univ
      unfold d
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨g, inj, hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' U).mp hall
  let f := fun e => Sum.elim id (fun _ => b₀) (g e)
  let S := univ.filter (fun e => g e = Sum.inl (f e))
  have left (e) (he : e ∈ S) : g e = Sum.inl (f e) := (mem_filter.mp he).2
  have real (e) (he : e ∈ S) : e ∈ T ∧ f e ∈ L e := by
    have hh := hg e
    rw [left e he] at hh
    have hb : f e ∈ B e := inl_mem_disjSum.mp hh
    by_cases ht : e ∈ T
    · exact ⟨ht, by simpa [B, ht] using hb⟩
    · simp [B, ht] at hb
  have miss : (univ \ S).card ≤ d := by
    let R := (univ : Finset (Fin d)).image (Sum.inr : Fin d → β ⊕ Fin d)
    have sub : (univ \ S).image g ⊆ R := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hz
      cases hh : g e with
      | inl a => exact ((mem_sdiff.mp he).2 (mem_filter.mpr
          ⟨mem_univ e, by simp [f, hh]⟩)).elim
      | inr i => exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    have le := (card_le_card sub).trans card_image_le
    rwa [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at le
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at miss
  have big : r ≤ S.card := by unfold d at miss; omega
  refine ⟨S, fun e he => (real _ he).1, enough.trans (Nat.mul_le_mul_left K big),
    f, ?_, fun e he => (real _ he).2⟩
  intro e he w hw eq
  exact inj ((left _ he).trans ((congrArg Sum.inl eq).trans (left _ hw).symm))

/-- Distinct representatives exclude collisions at the same column.
At different columns, the two crosses demand opposite arrows. -/
theorem assign (hall : H1) {n b m K w : ℕ} (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (T : Finset (Fin n × Fin n)) (C : Fin n → Fin b)
    (A : Fin b → Fin m → Fin n → Fin n → Prop)
    (L : Fin n × Fin n → Finset (Fin n × Fin b × Fin m))
    (dir : ∀ a z t u v, u ≠ v → A a z u v → A a t v u → C u = C v ∧ z ≠ t)
    (opts : ∀ e ∈ T, ∀ u a z, (u,a,z) ∈ L e ↔
        e.2 = u ∧ ∀ v, u ≠ v → (e.1,v) ∈ T → A a z u v)
    (cut : ∀ D : Finset (Fin n × Fin n), D ⊆ T →
      w ≤ K * (D.card + ((T \ D).biUnion L).card)) :
    ∃ S : Finset (Fin n × Fin n), S ⊆ T ∧ w ≤ K * S.card ∧
      ∃ (h : Fin n × Fin n → Fin b) (z : Fin n × Fin n → Fin m),
        ∀ e ∈ S, ∀ f ∈ S, h e = h f → e ≠ f →
          (e.1, f.2) ∈ T → (f.1, e.2) ∈ T → C e.2 = C f.2 ∧ z e ≠ z f := by
  classical
  let _ : Nonempty (Fin n × Fin b × Fin m) := ⟨⟨⟨0,hn⟩, ⟨0,hb⟩, ⟨0,hm⟩⟩⟩
  obtain ⟨S,sub,big,g,inj,mem⟩ := hall _ _ T L K w cut
  refine ⟨S,sub,big,fun e => (g e).2.1,fun e => (g e).2.2,?_⟩
  intro e he f hf eq ne ef fe
  obtain ⟨ue,oe⟩ := (opts _ (sub he) (g e).1 (g e).2.1 (g e).2.2).mp (mem e he)
  obtain ⟨uf,of'⟩ := (opts _ (sub hf) (g f).1 (g f).2.1 (g f).2.2).mp (mem f hf)
  by_cases same : e.2 = f.2
  · exact ⟨congrArg C same,fun hz => ne (inj he hf
      (Prod.ext (ue.symm.trans (same.trans uf)) (Prod.ext eq hz)))⟩
  change (g e).2.1 = (g f).2.1 at eq
  rw [← ue] at oe
  rw [← uf, ← eq] at of'
  exact dir _ _ _ _ _ same (oe _ same ef) (of' _ (Ne.symm same) fe)

/-- Conversely a labeling forces directions to all other columns in the row.
The realized slots already certify every cut, with no loss. -/
theorem direct {n b m K w : ℕ} (T : Finset (Fin n × Fin n)) (C : Fin n → Fin b)
    (h : Fin n × Fin n → Fin b) (z : Fin n × Fin n → Fin m) (big : w ≤ K * T.card)
    (rule : ∀ e ∈ T, ∀ f ∈ T, h e = h f → e ≠ f →
      (e.1, f.2) ∈ T → (f.1, e.2) ∈ T → C e.2 = C f.2 ∧ z e ≠ z f) :
    ∃ (A : Fin b → Fin m → Fin n → Fin n → Prop)
      (L : Fin n × Fin n → Finset (Fin n × Fin b × Fin m)),
      (∀ a z t u v, u ≠ v → A a z u v → A a t v u → C u = C v ∧ z ≠ t) ∧
      (∀ e ∈ T, ∀ u a t, (u,a,t) ∈ L e ↔
        e.2 = u ∧ ∀ v, u ≠ v → (e.1,v) ∈ T → A a t u v) ∧
      ∀ D : Finset (Fin n × Fin n), D ⊆ T →
        w ≤ K * (D.card + ((T \ D).biUnion L).card) := by
  classical
  let A (a : Fin b) (t : Fin m) (u v : Fin n) :=
    ∃ i, (i,u) ∈ T ∧ (i,v) ∈ T ∧ h (i,u) = a ∧ z (i,u) = t
  let L (e : Fin n × Fin n) := univ.filter (fun d : Fin n × Fin b × Fin m =>
    e.2 = d.1 ∧ ∀ v, d.1 ≠ v → (e.1,v) ∈ T → A d.2.1 d.2.2 d.1 v)
  refine ⟨A,L,?_,?_,?_⟩
  · rintro a t t' u v ne ⟨i,iu,iv,hi,zi⟩ ⟨j,jv,ju,hj,zj⟩
    rw [← zi, ← zj]
    exact rule _ iu _ jv (hi.trans hj.symm) (fun eq => ne (congrArg Prod.snd eq)) iv ju
  · intro e _ u a t
    simp only [L, mem_filter, mem_univ, true_and]
  intro D sub
  let g (e : Fin n × Fin n) := (e.2,h e,z e)
  have cap : (T \ D).card ≤ ((T \ D).biUnion L).card := by
    apply card_le_card_of_injOn g
    · intro e he
      exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, rfl,
        fun v _ hv => ⟨e.1,(mem_sdiff.mp he).1,hv,rfl,rfl⟩⟩⟩
    intro e he f hf eq
    obtain ⟨same,rest⟩ := Prod.mk.inj eq
    obtain ⟨pr,sec⟩ := Prod.mk.inj rest
    have et := (mem_sdiff.mp he).1
    have ft := (mem_sdiff.mp hf).1
    by_contra ne
    exact (rule _ et _ ft pr ne (by rw [← same]; exact et)
      (by rw [same]; exact ft)).2 sec
  apply big.trans
  apply Nat.mul_le_mul_left
  have := card_sdiff_add_card_eq_card sub
  omega

/-- A cheap slot covers at most K cells, even before any deletion. -/
theorem light_cut {α β : Type} [DecidableEq α] [DecidableEq β]
    (T Y : Finset α) (L : α → Finset β) {K w : ℕ} (hk : 0 < K)
    (sub : Y ⊆ T) (big : w ≤ K * Y.card)
    (light : ∀ e ∈ Y, ∃ t ∈ L e, (T.filter (fun f => t ∈ L f)).card ≤ K)
    (D : Finset α) (_ : D ⊆ T) :
    w ≤ K * K * (D.card + ((T \ D).biUnion L).card) := by
  classical
  let B := (T \ D).biUnion L
  let M (t : β) := T.filter (fun f => t ∈ L f)
  let V := B.filter (fun t => (M t).card ≤ K)
  have inc : Y ⊆ D ∪ V.biUnion M := by
    intro e he
    by_cases hd : e ∈ D
    · exact mem_union_left _ hd
    obtain ⟨t,ht,small⟩ := light e he
    have hv : t ∈ V := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨sub he,hd⟩,ht⟩,small⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,hv,mem_filter.mpr ⟨sub he,ht⟩⟩)
  have bound : (V.biUnion M).card ≤ K * B.card := by
    calc
      _ ≤ ∑ t ∈ V, (M t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ V, K := sum_le_sum (fun _ ht => (mem_filter.mp ht).2)
      _ = K * V.card := by simp [Nat.mul_comm]
      _ ≤ K * B.card := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
  rw [Nat.mul_assoc]
  apply big.trans
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add]
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (Nat.le_mul_of_pos_left _ hk) bound))

/-- Charge each eligibility to (row, primary, secondary). The same
triple cannot choose two distinct winners in one row. -/
theorem slot_sum {b m : ℕ} (T : Finset (Fin (b*m) × Fin (b*m)))
    (C : Fin (b*m) → Fin b) (A : Fin b → Fin m → Fin (b*m) → Fin (b*m) → Prop)
    (L : Fin (b*m) × Fin (b*m) → Finset (Fin (b*m) × Fin b × Fin m))
    (dir : ∀ a z t u v, u ≠ v → A a z u v → A a t v u → C u = C v ∧ z ≠ t)
    (opts : ∀ e ∈ T, ∀ u a z, (u,a,z) ∈ L e ↔
        e.2 = u ∧ ∀ v, u ≠ v → (e.1,v) ∈ T → A a z u v) :
    (∑ e ∈ T, (L e).card) ≤ (b*m)^2 := by
  classical
  let V := T.sigma L
  let g (d : (e : Fin (b*m) × Fin (b*m)) × (Fin (b*m) × Fin b × Fin m)) :=
    (d.1.1,d.2.2)
  have inj : Set.InjOn g (↑V) := by
    rintro ⟨⟨i,u⟩,y,a,z⟩ he ⟨⟨j,v⟩,w,c,t⟩ hf eq
    change (i,a,z) = (j,c,t) at eq
    obtain ⟨rfl,rest⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
    obtain ⟨e,le⟩ := mem_sigma.mp he
    obtain ⟨f,lf⟩ := mem_sigma.mp hf
    obtain ⟨rfl,oe⟩ := (opts (i,u) e y a z).mp le
    obtain ⟨rfl,of'⟩ := (opts (i,v) f w a z).mp lf
    by_cases same : u = v
    · cases same; rfl
    exact ((dir a z z _ _ same (oe _ same f) (of' _ (Ne.symm same) e)).2 rfl).elim
  have h := (V.image g).card_le_univ
  rw [card_image_of_injOn inj] at h
  simpa only [V, card_sigma, Fintype.card_prod, Fintype.card_fin, sq] using h

/-- Apply the cut test once, to the cells admitting a light slot.
Every remaining slot costs at least K incidences. -/
theorem many_light {α β : Type} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (L : α → Finset β) {K n : ℕ}
    (bound : (∑ e ∈ T, (L e).card) ≤ n ^ 2)
    (cut : ∀ D : Finset α, D ⊆ T →
      (4 * n)^2 ≤ K * (D.card + ((T \ D).biUnion L).card)) :
    ∃ Y : Finset α, Y ⊆ T ∧ (4 * n)^2 ≤ 2 * K * Y.card ∧
      ∀ e ∈ Y, ∃ t ∈ L e, (T.filter (fun f => t ∈ L f)).card ≤ 2 * K := by
  classical
  let M (t : β) := T.filter (fun f => t ∈ L f)
  let Y := T.filter (fun e => ∃ t ∈ L e, (M t).card ≤ K)
  let B := (T \ Y).biUnion L
  have heavy (t) (ht : t ∈ B) : K ≤ (M t).card := by
    obtain ⟨e,he,ht⟩ := mem_biUnion.mp ht
    obtain ⟨et,en⟩ := mem_sdiff.mp he
    exact le_of_not_ge (fun h => en (mem_filter.mpr ⟨et,t,ht,h⟩))
  have pay : K * B.card ≤ n^2 := by
    calc
      _ = ∑ _t ∈ B, K := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ B, (M t).card := sum_le_sum heavy
      _ = ∑ e ∈ T, (B.filter (fun t => t ∈ L e)).card := by
        simp only [M, card_filter]
        rw [sum_comm]
      _ ≤ ∑ e ∈ T, (L e).card := sum_le_sum (fun _ _ => card_le_card
        (fun _ ht => (mem_filter.mp ht).2))
      _ ≤ _ := bound
  have sub : Y ⊆ T := filter_subset _ _
  refine ⟨Y,sub,?_,?_⟩
  · have tot : (4*n)^2 ≤ K * (Y.card + B.card) := cut Y sub
    rw [Nat.mul_add, mul_pow] at tot
    rw [Nat.mul_assoc, mul_pow]
    omega
  intro e he
  obtain ⟨t,ht,small⟩ := (mem_filter.mp he).2
  exact ⟨t,ht,small.trans (by omega)⟩

/-- Turn an occupied cell into an unordered edge on two disjoint shores.
Testing both orientations of the cycle introduces no additional conflicts. -/
theorem crossed {n N : ℕ} (l r : Fin n → Fin N) (dis : ∀ i j, l i ≠ r j)
    (G : SimpleGraph (Fin N)) (S : Finset (Fin n × Fin n))
    (cross : ∀ i j, G.Adj (l i) (r j) ↔ (i,j) ∈ S)
    (left : ∀ i j, ¬G.Adj (l i) (l j))
    (e f : Fin n × Fin n) (he : e ∈ S) (hf : f ∈ S)
    (bad : ∃ i j u v, s(l e.1,r e.2) = s(i,j) ∧ s(l f.1,r f.2) = s(u,v) ∧
      (i = u ∧ j ≠ v ∨ Erdos810.IsC4 G i j u v)) :
    e ≠ f ∧ (e.1,f.2) ∈ S ∧ (f.1,e.2) ∈ S := by
  obtain ⟨i,j,u,v,eq,eq',why⟩ := bad
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp eq' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases why with ⟨same,ne⟩ | ⟨dist,_,p,_,q⟩
    · refine ⟨fun h => ne (by rw [h]),(cross _ _).mp ?_,(cross _ _).mp ?_⟩
      · rw [same]; exact (cross _ _).mpr hf
      · rw [← same]; exact (cross _ _).mpr he
    · exact ⟨fun h => dist.2.1 (by rw [h]),(cross _ _).mp q.symm,(cross _ _).mp p.symm⟩
  · rcases why with ⟨same,_⟩ | ⟨_,_,_,_,q⟩
    · exact (dis _ _ same).elim
    · exact (left _ _ q).elim
  · rcases why with ⟨same,_⟩ | ⟨_,_,p,_,_⟩
    · exact (dis _ _ same.symm).elim
    · exact (left _ _ p).elim
  · rcases why with ⟨same,ne⟩ | ⟨dist,_,p,_,q⟩
    · refine ⟨fun h => ne (by rw [h]),(cross _ _).mp ?_,(cross _ _).mp ?_⟩
      · rw [← same]; exact (cross _ _).mpr he
      · rw [same]; exact (cross _ _).mpr hf
    · exact ⟨fun h => dist.2.1 (by rw [h]),(cross _ _).mp p,(cross _ _).mp q⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro hall ⟨K,k,hK,hk,boards⟩
  refine ⟨3 * (K * K),k,Nat.mul_pos (by decide) (Nat.mul_pos hK hK),hk,?_⟩
  intro N b m hb hm lo hi
  let n := b * m
  have bn := hk.trans_le hb
  have mn := hk.trans_le hm
  have hn : 0 < n := Nat.mul_pos bn mn
  let _ : Nonempty (Fin n × Fin n) := ⟨⟨⟨0,hn⟩,⟨0,hn⟩⟩⟩
  obtain ⟨T,C,J,A,L,codes,dir,opts,Y,ys,yb,light⟩ := boards b m hb hm
  have cut := light_cut T Y L hK ys yb light
  obtain ⟨S,sub,big,h,z,rule⟩ := assign hall bn mn hn T C A L dir opts cut
  change 2 * n ≤ N at lo
  let l : Fin n → Fin N := fun i => ⟨i.val,by omega⟩
  let r : Fin n → Fin N := fun j => ⟨n + j.val,by omega⟩
  have il : Function.Injective l := fun i j e => Fin.ext (congrArg (fun u : Fin N => u.val) e)
  have ir : Function.Injective r := fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have dis (i j) : l i ≠ r j := by
    intro h
    have eq : i.val = n + j.val := congrArg Fin.val h
    omega
  let E (e : Fin n × Fin n) := s(l e.1,r e.2)
  have inj : Function.Injective E := by
    intro e f eq
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,_⟩
    · exact Prod.ext (il a) (ir b)
    · exact (dis _ _ a).elim
  let d := Function.invFun E
  have inv : ∀ e, d (E e) = e := Function.leftInverse_invFun inj
  let R (u v : Fin N) := ∃ i j, (i,j) ∈ S ∧ l i = u ∧ r j = v
  let G := SimpleGraph.fromRel R
  have cross (i j) : G.Adj (l i) (r j) ↔ (i,j) ∈ S := by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_,⟨a,c,mem,eq,eq'⟩|⟨a,c,_,eq,_⟩⟩
      · rwa [← il eq, ← ir eq']
      · exact (dis _ _ eq).elim
    · exact fun mem => ⟨dis _ _, Or.inl ⟨i,j,mem,rfl,rfl⟩⟩
  have left (i j) : ¬G.Adj (l i) (l j) := by
    rw [SimpleGraph.fromRel_adj]
    rintro ⟨_,⟨a,c,_,_,eq⟩|⟨a,c,_,_,eq⟩⟩ <;> exact dis _ _ eq.symm
  refine ⟨G,S.image E,l,r,fun e => (d e).1,fun e => (d e).2,
    il,ir,dis,?_,?_,C,J,codes,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    change E a = E (d (E a))
    rw [inv]
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (G.mem_edgeSet).mpr ((cross _ _).mpr ha)
  have den : N ^ 2 ≤ K * K * (S.image E).card := by
    rw [card_image_of_injective _ inj]
    exact (Nat.pow_le_pow_left hi 2).trans big
  apply OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.labels_to_layers
    (S.image E) b m (K * K) (N ^ 2) bn mn den (fun e => h (d e)) (fun e => z (d e))
  intro e he f hf eq bad
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hf
  obtain ⟨ne,p,q⟩ := crossed l r dis G S cross left a c ha hc bad
  simp only [inv] at eq ⊢
  exact rule _ ha _ hc eq ne (sub p) (sub q)

set_option maxHeartbeats 1200000 in
/-- In the other direction use the largest allowed ambient order.
Only edges between the designated shores are needed for the four-cycle
witness. Extra edges of the parent graph cause no difficulty. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  classical
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨2 * K,k,by omega,hk,?_⟩
  intro b m hb hm
  let n := b * m
  let N := 4 * n
  obtain ⟨G,W,l,r,x,y,il,ir,dis,coord,sub,C,J,codes,game⟩ :=
    boards N b m hb hm (by change 2 * n ≤ 4 * n; omega) (le_refl _)
  obtain ⟨S,inW,big,h,z,rule⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.extract
    W b m K (N ^ 2) (hk.trans_le hb) (hk.trans_le hm) (fun e => C (y e)) _ game
  let d (a : Sym2 (Fin N)) := (x a,y a)
  let E (e : Fin n × Fin n) := s(l e.1, r e.2)
  let T := S.image d
  have inv (a) (ha : a ∈ S) : E (d a) = a := (coord a (inW ha)).symm
  have inj : Set.InjOn d (↑S) := by
    intro a ha c hc eq
    exact (inv _ ha).symm.trans ((congrArg E eq).trans (inv _ hc))
  have back (e) (he : e ∈ T) : E e ∈ S ∧ d (E e) = e := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    rw [inv _ ha]
    exact ⟨ha,rfl⟩
  have edge (i j) (he : (i,j) ∈ T) : G.Adj (l i) (r j) :=
    (G.mem_edgeSet).mp (sub (inW (back _ he).1))
  have size : N ^ 2 ≤ K * T.card := by
    unfold T
    rwa [card_image_of_injOn inj]
  have good : ∀ e ∈ T, ∀ f ∈ T, h (E e) = h (E f) → e ≠ f →
      (e.1,f.2) ∈ T → (f.1,e.2) ∈ T → C e.2 = C f.2 ∧ z (E e) ≠ z (E f) := by
    intro e he f hf eq ne ef fe
    obtain ⟨se,de⟩ := back e he
    obtain ⟨sf,df⟩ := back f hf
    have ye : y (E e) = e.2 := congrArg Prod.snd de
    have yf : y (E f) = f.2 := congrArg Prod.snd df
    rw [← ye, ← yf]
    apply rule _ se _ sf eq
    by_cases row : e.1 = f.1
    · have col : r e.2 ≠ r f.2 := fun h => ne (Prod.ext row (ir h))
      exact ⟨l e.1,r e.2,l f.1,r f.2,rfl,rfl,Or.inl ⟨congrArg l row,col⟩⟩
    by_cases col : e.2 = f.2
    · exact ⟨r e.2,l e.1,r f.2,l f.1,Sym2.eq_swap,Sym2.eq_swap,
        Or.inl ⟨congrArg r col,fun h => row (il h)⟩⟩
    exact ⟨l e.1,r e.2,l f.1,r f.2,rfl,rfl,Or.inr
      ⟨⟨dis _ _, fun h => row (il h), dis _ _, Ne.symm (dis _ _),
          fun h => col (ir h), dis _ _⟩,
        edge _ _ he, (edge _ _ fe).symm, edge _ _ hf, (edge _ _ ef).symm⟩⟩
  obtain ⟨A,L,dir,opts,cut⟩ := direct T C (fun e => h (E e)) (fun e => z (E e)) size good
  exact ⟨T,C,J,A,L,codes,dir,opts,many_light T L (slot_sum T C A L dir opts) cut⟩

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
