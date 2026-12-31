import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Permutation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
Original degree-seven problem by @thatoneguy006.
The target reduction PR 417169 is due to @drdedge.
This proof reuses our four-row certificate from merged PR 418103, whose
source reduction PR 417213 is due to @drdedge. The two H3 statements
share all assumptions used to extract the four rows. The exact first-pair
agreement count, sorting rule and cross-collision condition are unused.
The size-four class yields four rows on five tail slots. We normalize one row,
exclude extensions by explicit integer combinations or relabel to representatives,
then check that forms on the final representatives cannot have the required
incidences. All finite tests reduce in the kernel.
-/
namespace Tail5
open Finset Function
open scoped Classical

def slot (i : Fin 5) : Fin 7 := ⟨i.val + 2, by omega⟩

lemma slot_inj : Injective slot := by
  intro i j hij
  simp [slot, Fin.ext_iff] at hij
  exact Fin.ext hij

lemma slot_exists (i : Fin 7) (hi : ¬ i.val < 2) : ∃ j, slot j = i := by
  refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_⟩
  simp only [slot]
  omega

lemma tail_perm (f : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, i.val < 2 → f i = i) :
    ∃ p : Equiv.Perm (Fin 5), ∀ i, slot (p i) = f (slot i) := by
  have hn (i : Fin 5) : ¬ (f (slot i)).val < 2 := by
    intro he
    have q := f.injective (h _ he)
    have hi : 2 ≤ (slot i).val := by simp [slot]
    have := congrArg Fin.val q
    change (f (slot i)).val = (slot i).val at this
    omega
  choose q hq using fun i => slot_exists _ (hn i)
  have hqinj : Injective q := by
    intro i j e
    apply slot_inj
    apply f.injective
    rw [← hq, ← hq, e]
  exact ⟨Equiv.ofBijective q (Injective.bijective_of_finite hqinj), hq⟩

lemma adjust (f : Equiv.Perm (Fin 7)) (u : Fin 7 → ℚ × ℚ)
    (h : ∀ i : Fin 7, i.val < 2 → u (f i) = u i) :
    ∃ g : Equiv.Perm (Fin 7), (∀ i : Fin 7, i.val < 2 → g i = i) ∧
      ∀ i, u (g i) = u (f i) := by
  have swapEq (a b : Fin 7) (he : u a = u b) (i : Fin 7) :
      u (Equiv.swap a b i) = u i := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> grind
  let q := f.trans (Equiv.swap (f 0) 0)
  have eq0 : q 0 = 0 := by simp [q]
  have eq1 : q 1 ≠ 0 := by rw [← eq0]; exact q.injective.ne (by decide)
  have hu (i : Fin 7) : u (q i) = u (f i) := swapEq _ _ (h 0 (by decide)) _
  let g := q.trans (Equiv.swap (q 1) 1)
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [g, eq0, Equiv.swap_apply_def, Ne.symm eq1]
    · simp [g]
  · intro i
    exact (swapEq _ _ ((hu 1).trans (h 1 (by decide))) (q i)).trans (hu i)

def Tail (distinct : Bool) : Prop :=
  ∃ (x y z w : Fin 5 → ℚ) (c : Fin 4 → ℚ)
    (p s : Fin 4 → Equiv.Perm (Fin 5)),
    Injective x ∧ Injective y ∧ Injective z ∧ Injective w ∧
    Injective (fun i => x i - z i) ∧ Injective c ∧
    (4 ≤ (univ.image fun i => x i + y i).card) ∧
    (distinct = true → Injective fun i => x i + y i) ∧
    (∀ i, p 0 i = i) ∧ (∀ i, s 0 i = i) ∧
    (∀ h i, x i + y (p h i) = x (s h i) + y (s h i)) ∧
    (∀ h i, z i + w (p h i) = z (s h i) + w (s h i)) ∧
    (∀ h j, (∃ i, z i + y (p h i) = c j) ↔ j ≠ h) ∧
    (∀ h g, h ≠ g → (univ.filter fun i => p h i = p g i).card ≤ 2) ∧
    (∀ h g, h ≠ g → ∀ i, p h i = p g i → ∃ j, z i + y (p h i) = c j)


lemma majority (A : Finset (Fin 6)) (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (d : Bool)
    (hX : Injective X) (hY : Injective Y) (hZ : Injective Z) (hW : Injective W)
    (hD : Injective (fun i => X i - Z i)) (hc : Injective c)
    (h1 : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (h2 : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (hU : 6 ≤ (univ.image fun i => X i + Y i).card)
    (hT : d = true → Injective fun i => X i + Y i)
    (hu : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h)
    (hf : ∀ h g, h ≠ g →
      (univ.filter (fun i => P h i = P g i)).card ≤ 4 ∧
      (∀ i, P h i = P g i → ∃ k, c k = Z i + Y (P h i)) ∧
      ∀ i j, P h i = P g i → P h j = P g j → Z i + Y (P h i) = Z j + Y (P h j) → i = j)
    (ha : A.card = 4) (r t : Fin 6) (hr : r ∉ A) (ht : t ∉ A) (hrt : r ≠ t)
    (heads : ∀ h ∈ A, Z 0 + Y (P h 0) = c r ∧ Z 1 + Y (P h 1) = c t) :
    Tail d := by
  let e := (Finset.equivFinOfCardEq ha).symm
  let m : Fin 4 → Fin 6 := fun k => e k
  have hm : Injective m := fun _ _ h => e.injective (Subtype.ext h)
  have hmem (k) : m k ∈ A := (e k).property
  have hhead (k : Fin 4) (i : Fin 7) (hi : i.val < 2) : P (m k) i = P (m 0) i := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact hY (add_left_cancel ((heads _ (hmem k)).1.trans (heads _ (hmem 0)).1.symm))
    · exact hY (add_left_cancel ((heads _ (hmem k)).2.trans (heads _ (hmem 0)).2.symm))
  let b := m 0
  let G := fun i => (X i + Y (P b i), Z i + W (P b i))
  have hpp (k) : ∃ p : Equiv.Perm (Fin 5), ∀ i, P b (slot (p i)) = P (m k) (slot i) := by
    let a := (P (m k)).trans (P b).symm
    obtain ⟨p,hp⟩ := tail_perm a (by
      intro i hi
      change (P b).symm (P (m k) i) = i
      rw [hhead k i hi]
      exact (P b).symm_apply_apply _)
    exact ⟨p, fun i => by rw [hp]; exact (P b).apply_symm_apply _⟩
  choose p hp using hpp
  have hss (k) : ∃ s : Equiv.Perm (Fin 5), (k = 0 → ∀ i, s i = i) ∧ ∀ i, G (slot (s i)) =
      (X (slot i) + Y (P (m k) (slot i)), Z (slot i) + W (P (m k) (slot i))) := by
    by_cases hk : k = 0
    · subst k
      exact ⟨Equiv.refl _, fun _ i => rfl, fun i => rfl⟩
    let a := (S (m k)).trans (S b).symm
    have hG (i) : G (a i) = (X i + Y (P (m k) i), Z i + W (P (m k) i)) := by
      unfold G
      rw [h1 b, h2 b, h1 (m k), h2 (m k)]
      simp [a]
    obtain ⟨q, hq, he⟩ := adjust a G (fun i hi => by
      rw [hG, hhead k i hi])
    obtain ⟨s,hs⟩ := tail_perm q hq
    exact ⟨s,fun h => (hk h).elim, fun i => by rw [hs,he,hG]⟩
  choose s hsid hs using hss
  let x := fun i => X (slot i)
  let y := fun i => Y (P b (slot i))
  let z := fun i => Z (slot i)
  let w := fun i => W (P b (slot i))
  let T := fun i => x i + y i
  let H := fun i => X i + Y (P b i)
  have hx : Injective x := hX.comp slot_inj
  have hy : Injective y := hY.comp ((P b).injective.comp slot_inj)
  have hperm (k i) : x i + y (p k i) = T (s k i) := by
    have he := congrArg Prod.fst (hs k i)
    change X (slot i) + Y (P b (slot (p k i))) = _
    rw [hp]
    exact he.symm
  refine ⟨x,y,z,w,c ∘ m,p,s,hx,hy,hZ.comp slot_inj,
    hW.comp ((P b).injective.comp slot_inj),hD.comp slot_inj,hc.comp hm,
    ?_,?_,?_,?_,hperm,?_,?_,?_,?_⟩
  · have hsub : (univ.image fun i => X i + Y i) ⊆ insert (H 0) (insert (H 1) (univ.image T)) := by
      intro a ha'
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha'
      obtain ⟨j,rfl⟩ := (S b).surjective i
      rw [← h1 b]
      by_cases h : j.val < 2
      · have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_insert_self ..)
      · obtain ⟨j,rfl⟩ := slot_exists _ h
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
    have hsix := hU.trans (card_le_card hsub)
    have one := card_insert_le (H 0) (insert (H 1) (univ.image T))
    have two := card_insert_le (H 1) (univ.image T)
    change 4 ≤ (univ.image T).card
    omega
  · intro hd i j hij
    apply slot_inj
    apply (S b).injective
    apply hT hd
    simp only [← h1]
    exact hij
  · intro i
    apply slot_inj
    apply (P b).injective
    exact hp 0 i
  · exact hsid 0 rfl
  · intro k i
    have he := congrArg Prod.snd (hs k i)
    change Z (slot i) + W (P b (slot (p k i))) = _
    rw [hp]
    exact he.symm
  · intro k j
    simp only [z,y,comp_apply,hp,← hm.ne_iff]
    constructor
    · rintro ⟨i,hi⟩
      exact (hu _ _).mp ⟨slot i,hi⟩
    · intro hj
      obtain ⟨a,he⟩ := (hu _ _).mpr hj
      by_cases ha' : a.val < 2
      · have he' : a = 0 ∨ a = 1 := by omega
        rcases he' with rfl | rfl
        · exact (hr ((hc (he.symm.trans (heads _ (hmem k)).1)) ▸ hmem j)).elim
        · exact (ht ((hc (he.symm.trans (heads _ (hmem k)).2)) ▸ hmem j)).elim
      · obtain ⟨i,rfl⟩ := slot_exists _ ha'
        exact ⟨i,he⟩
  · intro k l hkl
    let F := univ.filter fun i => p k i = p l i
    have hi : insert 0 (insert 1 (F.image slot)) ⊆
        univ.filter fun i => P (m k) i = P (m l) i := by
      intro i him
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert,mem_image,F,mem_filter,mem_univ,true_and] at him
      rcases him with rfl | rfl | ⟨j,he,rfl⟩
      · exact (hhead k 0 (by decide)).trans (hhead l 0 (by decide)).symm
      · exact (hhead k 1 (by decide)).trans (hhead l 1 (by decide)).symm
      · rw [← hp k, ← hp l, he]
    have hcard := (card_le_card hi).trans (hf _ _ (hm.ne hkl)).1
    have hn : (1 : Fin 7) ∉ F.image slot := by simp [mem_image,slot,Fin.ext_iff]
    have hz : (0 : Fin 7) ∉ insert 1 (F.image slot) := by
      intro h0
      rcases mem_insert.mp h0 with h0 | h0
      · exact (by decide : (0 : Fin 7) ≠ 1) h0
      · obtain ⟨a,_,he⟩ := mem_image.mp h0
        have := congrArg Fin.val he
        simp [slot] at this
    rw [card_insert_of_notMem hz, card_insert_of_notMem hn, card_image_of_injective _ slot_inj] at hcard
    change F.card ≤ 2
    omega
  · intro k l hkl i he
    have hp' : P (m k) (slot i) = P (m l) (slot i) := by rw [← hp k, ← hp l, he]
    obtain ⟨j,he'⟩ := (hf _ _ (hm.ne hkl)).2.1 _ hp'
    have hj : j ∈ A := by
      by_contra hja
      have hsmall : ({r,t} : Finset (Fin 6)) = Aᶜ := by
        apply eq_of_subset_of_card_le
        · intro i hi
          simp only [mem_insert,mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact mem_compl.mpr hr
          · exact mem_compl.mpr ht
        · simp [card_compl,ha,hrt]
      have hrt' : j = r ∨ j = t := by simpa [← hsmall] using (show j ∈ Aᶜ from mem_compl.mpr hja)
      have hihead (a : Fin 7) (ha : a.val < 2) : P (m k) a = P (m l) a :=
        (hhead k a ha).trans (hhead l a ha).symm
      rcases hrt' with rfl | rfl
      · have hbad := (heads _ (hmem k)).1.trans he'
        have ht0 := (hf _ _ (hm.ne hkl)).2.2 _ _ (hihead _ (by decide : (0 : Fin 7).val < 2)) hp' hbad
        have := congrArg Fin.val ht0
        simp [slot] at this
      · have hbad := (heads _ (hmem k)).2.trans he'
        have ht1 := (hf _ _ (hm.ne hkl)).2.2 _ _ (hihead _ (by decide : (1 : Fin 7).val < 2)) hp' hbad
        have := congrArg Fin.val ht1
        simp [slot] at this
    obtain ⟨a,ha⟩ := e.surjective ⟨j,hj⟩
    refine ⟨a,?_⟩
    simp only [z,y,hp,comp_apply]
    rw [show m a = j from congrArg Subtype.val ha]
    exact he'.symm


lemma partition (A : Finset (Fin 6)) (P : Fin 6 → Equiv.Perm (Fin 7))
    (Y Z : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (hne : A.card ≠ 3) (hlo : 2 ≤ A.card) (hhi : A.card ≤ 4)
    (r s t v : Fin 6) (hr : r ∉ A) (hs : s ∉ A) (hrs : r ≠ s)
    (ht : t ∈ A) (hv : v ∈ A) (htv : t ≠ v)
    (hA : ∀ h ∈ A, Z 0 + Y (P h 0) = c r ∧ Z 1 + Y (P h 1) = c s)
    (hB : ∀ h ∉ A, Z 0 + Y (P h 0) = c t ∧ Z 1 + Y (P h 1) = c v) :
    ∃ (B : Finset (Fin 6)) (a b : Fin 6), B.card = 4 ∧ a ∉ B ∧ b ∉ B ∧ a ≠ b ∧
    ∀ h ∈ B, Z 0 + Y (P h 0) = c a ∧ Z 1 + Y (P h 1) = c b := by
  by_cases h : A.card = 4
  · exact ⟨A,r,s,h,hr,hs,hrs,hA⟩
  · have he : A.card = 2 := by omega
    exact ⟨Aᶜ,t,v,by simp [card_compl,he],by simpa using ht,by simpa using hv,htv,
      fun i hi => hB _ (mem_compl.mp hi)⟩

end Tail5

/-! Kernel-only four-coefficient terminal eliminator. -/
namespace Tail5.Cert
open Function
abbrev Pattern := (Fin 4 → Fin 5 → Fin 5) × (Fin 4 → Fin 5 → Fin 5)
def Exact (g : Pattern) : Prop :=
  ∃ X Y Z W : Fin 5 → ℚ, Injective X ∧ Injective Y ∧ Injective Z ∧
    (Injective fun i => X i + Y i) ∧
    (∀ h i, X i + Y (g.1 h i) = X (g.2 h i) + Y (g.2 h i)) ∧
    (∀ h i, Z i + W (g.1 h i) = Z (g.2 h i) + W (g.2 h i)) ∧
    (∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (g.1 h i) = k) ↔ h ≠ j)
def p00 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![0,2,1,4,3],![1,3,0,4,2]]
def s00 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![0,4,3,2,1],![4,0,1,2,3]]
def p01 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![0,2,1,4,3],![1,4,3,0,2]]
def s01 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![0,4,3,2,1],![2,0,4,1,3]]
def p02 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,0,4,2,3],![1,2,0,3,4]]
def s02 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,3,0,4,1],![2,0,1,3,4]]
def p03 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,0,4,2,3],![1,4,3,0,2]]
def s03 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,3,1,4,0],![2,0,4,1,3]]
def p04 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4],![1,2,4,0,3]]
def s04 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4],![2,0,3,4,1]]
def p05 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4],![1,4,0,2,3]]
def s05 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4],![2,3,1,4,0]]
def p06 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4],![2,4,0,1,3]]
def s06 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4],![4,3,1,0,2]]
def p07 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4],![2,4,3,1,0]]
def s07 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4],![1,3,4,0,2]]
def p08 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4],![3,0,4,1,2]]
def s08 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4],![1,2,0,4,3]]
def p09 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4],![3,2,4,1,0]]
def s09 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4],![1,0,3,4,2]]
def p10 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4],![4,0,3,1,2]]
def s10 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4],![1,2,4,0,3]]
def p11 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,4,3],![1,4,3,2,0]]
def s11 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![3,4,1,2,0],![3,0,4,1,2]]
def p12 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,4,3],![3,4,0,1,2]]
def s12 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![3,4,1,2,0],![2,0,1,4,3]]
def p13 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,4,3],![4,2,3,0,1]]
def s13 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![4,0,3,2,1],![3,0,4,1,2]]
def p14 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,3,2,4],![1,4,2,0,3]]
def s14 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![3,2,0,1,4],![3,0,2,4,1]]
def p15 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,3,2,4],![2,1,3,4,0]]
def s15 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![3,2,0,1,4],![4,1,0,2,3]]
def p16 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,3,2,4],![3,4,1,2,0]]
def s16 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![3,2,0,1,4],![2,0,4,1,3]]
def p17 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,4,3,2],![1,2,3,0,4]]
def s17 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,4,1,3,0],![2,3,0,1,4]]
def p18 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,4,3,2],![4,0,2,1,3]]
def s18 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,4,1,3,0],![3,4,2,0,1]]
def p19 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,2,3,0,4],![2,4,1,3,0]]
def s19 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,3,0,1,4],![1,0,4,3,2]]
def p20 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,2,3,0,4],![3,1,0,4,2]]
def s20 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,3,0,1,4],![4,1,3,2,0]]
def p21 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,2,4,0,3],![2,3,1,0,4]]
def s21 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![4,3,0,2,1],![1,0,3,2,4]]
def p22 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,2,4,0,3],![1,4,0,3,2]]
def s22 : Fin 4 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,4,1,2,3],![2,4,3,1,0],![2,0,4,3,1]]
def table : Fin 23 → Pattern := ![
  (p00,s00),
  (p01,s01),
  (p02,s02),
  (p03,s03),
  (p04,s04),
  (p05,s05),
  (p06,s06),
  (p07,s07),
  (p08,s08),
  (p09,s09),
  (p10,s10),
  (p11,s11),
  (p12,s12),
  (p13,s13),
  (p14,s14),
  (p15,s15),
  (p16,s16),
  (p17,s17),
  (p18,s18),
  (p19,s19),
  (p20,s20),
  (p21,s21),
  (p22,s22)]
end Tail5.Cert

namespace Tail5.Orb
open Function
abbrev Row := (Fin 5 → Fin 5) × (Fin 5 → Fin 5)
abbrev Block := List Row
def Realizes (X Y : Fin 5 → ℚ) (g : Block) : Prop :=
  ∀ a ∈ g, ∀ i, X i + Y (a.1 i) = X (a.2 i) + Y (a.2 i)
end Tail5.Orb

namespace Tail5.Orb
open Function Finset
abbrev I := Fin 5
abbrev H := Fin 4
abbrev Perm := Equiv.Perm I
def slots : List I := [0,1,2,3,4]
lemma slots_mem (i : I) : i ∈ slots := by
  fin_cases i <;> simp [slots]

def anchor : Row := (id,id)

def atSlot (p : I → I) (a : I) : I :=
  if p 0 = a then 0 else if p 1 = a then 1 else if p 2 = a then 2 else
  if p 3 = a then 3 else 4

lemma slot_right (p : I → I) (hp : Surjective p) (a : I) : p (atSlot p a) = a := by
  obtain ⟨i,rfl⟩ := hp a
  unfold atSlot
  split_ifs <;> first | assumption | (fin_cases i <;> simp_all)

def fitsPair (r q : Row) : Bool :=
  slots.all (fun i =>
    ((r.1 i == q.1 i) == (r.2 i == q.2 i)) &&
    let k := atSlot r.1 (q.1 i)
    ((k == i) == (r.2 k == q.2 i))) &&
    slots.any (fun i => r.1 i != q.1 i)

lemma slot_bool (a b c d : I) : ((a == b) == (c == d)) = true ↔ (a=b ↔ c=d) := by
  rw [beq_iff_eq,Bool.eq_iff_iff]
  simp

lemma fitsPair_of (x y : I → ℚ) (hx : Injective x) (hy : Injective y)
    (hu : Injective fun i => x i + y i) (r q : Row) (hr : Surjective r.1)
    (er : ∀ i, x i + y (r.1 i) = x (r.2 i) + y (r.2 i))
    (eq : ∀ i, x i + y (q.1 i) = x (q.2 i) + y (q.2 i))
    (hn : r.1 ≠ q.1) : fitsPair r q = true := by
  rw [fitsPair,Bool.and_eq_true_iff,List.all_eq_true,List.any_eq_true]
  constructor
  · intro i _
    rw [Bool.and_eq_true_iff]
    constructor <;> rw [slot_bool]
    · constructor
      · intro e
        apply hu
        change x (r.2 i) + y (r.2 i) = x (q.2 i) + y (q.2 i)
        rw [← er, ← eq,e]
      · intro e
        have he := (er i).trans ((by rw [e] : x (r.2 i) + y (r.2 i) = x (q.2 i) + y (q.2 i)).trans (eq i).symm)
        exact hy (add_left_cancel he)
    · let k := atSlot r.1 (q.1 i)
      have hk : r.1 k = q.1 i := slot_right _ hr _
      constructor
      · intro e
        apply hu
        change x (r.2 k) + y (r.2 k) = x (q.2 i) + y (q.2 i)
        rw [← er, ← eq,hk,show k=i from e]
      · intro e
        apply hx
        have he := er k
        rw [hk, show r.2 k = q.2 i from e, ← eq] at he
        exact add_right_cancel he
  · by_contra! h
    exact hn (funext fun i => by simpa using h i (slots_mem i))

def maps5 : List (I → I) := slots.permutations.map fun a i => a.getD i.val 0

lemma maps5_mem (p : Perm) : (⇑p) ∈ maps5 := by
  apply List.mem_map.mpr
  refine ⟨List.ofFn p, List.mem_permutations.mpr ?_, ?_⟩
  · have h := p.ofFn_comp_perm (id : I → I)
    rw [List.ofFn_id] at h
    exact h
  · funext i
    fin_cases i <;> rfl

def allRows : List Row := maps5.flatMap fun p => maps5.map fun s => (p,s)
def source : List Row := allRows.filter (fitsPair anchor)

lemma source_intro (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ source := by
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,maps5_mem p,List.mem_map.mpr ⟨_,maps5_mem s,rfl⟩⟩,ok⟩
end Tail5.Orb

namespace Tail5.Orb
abbrev LinCert := Nat × Fin 5 × Fin 5 × Int × List (Nat × Fin 5 × Int)

private def deltaL (i k : Fin 5) : ℤ := if k = i then 1 else 0

private def combL (g : Block) (b : Bool) (k : Fin 5) :
    List (Nat × Fin 5 × Int) → ℤ
  | [] => 0
  | (r,s,z)::l =>
    match g[r]? with
    | none => 0
    | some a => z * (deltaL (if b then a.1 s else s) k - deltaL (a.2 s) k) +
        combL g b k l

private def goalL (c : LinCert) (b : Bool) (k : Fin 5) : ℤ :=
  if c.1 == 2 || c.1 == b.toNat then
    c.2.2.2.1 * (deltaL c.2.1 k - deltaL c.2.2.1 k)
  else 0

def blocked (g : Block) (c : LinCert) : Bool :=
  decide (c.1 < 3) && decide (c.2.1 ≠ c.2.2.1) && decide (0 < c.2.2.2.1) &&
  c.2.2.2.2.all (fun t => decide (t.1 < g.length)) &&
  (List.finRange 5).all (fun k =>
    combL g false k c.2.2.2.2 == goalL c false k &&
    combL g true k c.2.2.2.2 == goalL c true k)

private def evalL (v : Fin 5 → ℚ) (f : Fin 5 → ℤ) : ℚ :=
  ∑ k, (f k : ℚ) * v k

private lemma stepL (v : Fin 5 → ℚ) (i j : Fin 5) (z : ℤ) (f : Fin 5 → ℤ) :
    evalL v (fun k => z * (deltaL i k - deltaL j k) + f k) =
    z * (v i - v j) + evalL v f := by
  simp [evalL, deltaL, add_mul, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, ite_mul]

private lemma pureL (v : Fin 5 → ℚ) (i j : Fin 5) (z : ℤ) :
    evalL v (fun k => z * (deltaL i k - deltaL j k)) =
    z * (v i - v j) := by
  simpa [evalL] using stepL v i j z (fun _ => 0)

private lemma zeroL {g : Block} {x y : Fin 5 → ℚ} (he : Realizes x y g)
    (l : List (Nat × Fin 5 × Int)) :
    evalL x (fun k => combL g false k l) + evalL y (fun k => combL g true k l) = 0 := by
  induction l with
  | nil => simp [combL,evalL]
  | cons t l ih =>
    rcases t with ⟨r,s,z⟩
    cases ha : g[r]? with
    | none => simp [combL, ha, evalL]
    | some a =>
      have heq := he a (List.mem_of_getElem? ha) s
      simp only [combL,ha,Bool.false_eq_true,if_false,if_true,stepL]
      linear_combination (z : ℚ) * heq + ih

theorem blocked_sound {g : Block} {c : LinCert} (ht : blocked g c = true)
    (x y : Fin 5 → ℚ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hu : Function.Injective fun i => x i + y i) (he : Realizes x y g) : False := by
  obtain ⟨t,i,j,z,l⟩ := c
  simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨ht,hij⟩,hz⟩,_⟩, hc⟩ := ht
  have H := zeroL he l
  have eqx : (fun k => combL g false k l) = (fun k => goalL (t,i,j,z,l) false k) :=
    funext fun k => (hc k (by simp)).1
  have eqy : (fun k => combL g true k l) = (fun k => goalL (t,i,j,z,l) true k) :=
    funext fun k => (hc k (by simp)).2
  rw [eqx,eqy] at H
  have hn : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht' with rfl|rfl|rfl
  · simp [goalL, pureL, show evalL y (fun _ => 0) = 0 by simp [evalL]] at H
    exact hij (hx (sub_eq_zero.mp (H.resolve_left hz.ne')))
  · simp [goalL, pureL, show evalL x (fun _ => 0) = 0 by simp [evalL]] at H
    exact hij (hy (sub_eq_zero.mp (H.resolve_left hz.ne')))
  · simp only [goalL,beq_self_eq_true,Bool.true_or,if_true,pureL] at H
    rw [← mul_add] at H
    apply hij
    apply hu
    dsimp
    have := (mul_eq_zero.mp H).resolve_left hn
    linear_combination this

end Tail5.Orb

namespace Tail5.Orb
open Function
def rowMaps : List (I → I) := slots.permutations'.map fun a i => a.getD i.val 0
lemma rowMaps_mem (p : Perm) : (⇑p) ∈ rowMaps := by
  apply List.mem_map.mpr
  refine ⟨List.ofFn p, List.mem_permutations'.mpr ?_, ?_⟩
  · have h := p.ofFn_comp_perm (id : I → I)
    rw [List.ofFn_id] at h
    exact h
  · funext i
    fin_cases i <;> rfl

def candidates : List Row := rowMaps.flatMap fun p =>
  (rowMaps.filter (fun s => fitsPair anchor (p,s))).map fun s => (p,s)

lemma candidates_mem (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ candidates := by
  exact List.mem_flatMap.mpr ⟨_,rowMaps_mem p,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨rowMaps_mem s,ok⟩,rfl⟩⟩


private def eqSlot (f g : I → I) := slots.all (fun i => f i == g i)

private def matchPool : Block → Block → Bool
  | [], [] => true
  | a::l,b::r => eqSlot a.1 b.1 && eqSlot a.2 b.2 && matchPool l r
  | _,_ => false

private lemma matchPool_sound (l r : Block) (h : matchPool l r = true) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [matchPool]
  | cons a l ih =>
    cases r with
    | nil => simp [matchPool] at h
    | cons b r =>
      simp only [matchPool, Bool.and_eq_true,eqSlot,List.all_eq_true,beq_iff_eq] at h
      have he : a = b := Prod.ext (funext fun i => h.1.1 i (slots_mem i))
        (funext fun i => h.1.2 i (slots_mem i))
      rw [he,ih r h.2]


set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def pool : Block := [
  (![1,2,0,3,4],![2,0,1,3,4]),
  (![1,2,3,0,4],![2,3,0,1,4]),
  (![1,2,3,0,4],![3,0,1,2,4]),
  (![1,2,3,4,0],![2,3,4,0,1]),
  (![1,2,3,4,0],![3,0,4,1,2]),
  (![1,2,3,4,0],![3,4,0,1,2]),
  (![1,2,3,4,0],![3,4,1,0,2]),
  (![1,2,3,4,0],![3,0,4,2,1]),
  (![1,2,3,4,0],![3,4,0,2,1]),
  (![1,2,3,4,0],![2,0,4,1,3]),
  (![1,2,3,4,0],![2,4,0,1,3]),
  (![1,2,3,4,0],![2,4,1,0,3]),
  (![1,2,3,4,0],![4,0,1,2,3]),
  (![1,2,3,4,0],![4,3,0,1,2]),
  (![1,2,3,4,0],![4,3,1,0,2]),
  (![1,2,3,4,0],![4,3,0,2,1]),
  (![2,0,1,3,4],![1,2,0,3,4]),
  (![2,1,3,0,4],![3,1,0,2,4]),
  (![2,1,3,4,0],![3,1,4,0,2]),
  (![2,1,3,4,0],![4,1,0,2,3]),
  (![0,2,3,1,4],![0,3,1,2,4]),
  (![2,0,3,1,4],![1,3,0,2,4]),
  (![2,0,3,1,4],![3,2,1,0,4]),
  (![2,3,0,1,4],![1,2,3,0,4]),
  (![2,3,0,1,4],![1,0,3,2,4]),
  (![2,3,0,1,4],![3,0,1,2,4]),
  (![2,3,0,1,4],![3,2,1,0,4]),
  (![2,3,1,0,4],![1,0,3,2,4]),
  (![2,3,1,0,4],![3,2,0,1,4]),
  (![2,3,1,4,0],![3,2,4,0,1]),
  (![2,3,1,4,0],![3,0,4,1,2]),
  (![2,3,1,4,0],![3,4,0,1,2]),
  (![2,3,1,4,0],![3,0,4,2,1]),
  (![2,3,1,4,0],![3,4,0,2,1]),
  (![2,3,1,4,0],![1,2,4,0,3]),
  (![2,3,1,4,0],![1,0,4,2,3]),
  (![2,3,1,4,0],![1,4,0,2,3]),
  (![2,3,1,4,0],![4,2,0,1,3]),
  (![2,3,1,4,0],![4,2,3,0,1]),
  (![2,3,1,4,0],![1,4,3,0,2]),
  (![2,3,1,4,0],![4,0,3,1,2]),
  (![2,3,1,4,0],![4,0,3,2,1]),
  (![0,2,3,4,1],![0,3,4,1,2]),
  (![0,2,3,4,1],![0,4,1,2,3]),
  (![2,0,3,4,1],![3,2,4,1,0]),
  (![2,0,3,4,1],![1,3,4,0,2]),
  (![2,0,3,4,1],![1,3,4,2,0]),
  (![2,0,3,4,1],![3,4,0,1,2]),
  (![2,0,3,4,1],![3,4,1,0,2]),
  (![2,0,3,4,1],![3,4,1,2,0]),
  (![2,0,3,4,1],![1,2,4,0,3]),
  (![2,0,3,4,1],![1,4,0,2,3]),
  (![2,0,3,4,1],![4,2,0,1,3]),
  (![2,0,3,4,1],![4,2,1,0,3]),
  (![2,0,3,4,1],![4,3,0,1,2]),
  (![2,0,3,4,1],![4,3,1,0,2]),
  (![2,0,3,4,1],![4,3,1,2,0]),
  (![2,3,0,4,1],![3,2,4,1,0]),
  (![2,3,0,4,1],![3,0,4,1,2]),
  (![2,3,0,4,1],![3,4,1,0,2]),
  (![2,3,0,4,1],![3,4,1,2,0]),
  (![2,3,0,4,1],![1,2,4,0,3]),
  (![2,3,0,4,1],![1,0,4,2,3]),
  (![2,3,0,4,1],![4,0,1,2,3]),
  (![2,3,0,4,1],![4,2,1,0,3]),
  (![2,3,0,4,1],![4,2,3,1,0]),
  (![2,3,0,4,1],![1,4,3,0,2]),
  (![2,3,0,4,1],![1,4,3,2,0]),
  (![2,3,0,4,1],![4,0,3,1,2]),
  (![2,3,4,0,1],![1,2,3,4,0]),
  (![2,3,4,0,1],![3,2,1,4,0]),
  (![2,3,4,0,1],![1,0,3,4,2]),
  (![2,3,4,0,1],![3,0,1,4,2]),
  (![2,3,4,0,1],![3,4,0,1,2]),
  (![2,3,4,0,1],![3,4,1,2,0]),
  (![2,3,4,0,1],![1,2,0,4,3]),
  (![2,3,4,0,1],![1,4,0,2,3]),
  (![2,3,4,0,1],![4,0,1,2,3]),
  (![2,3,4,0,1],![4,2,0,1,3]),
  (![2,3,4,0,1],![4,2,3,1,0]),
  (![2,3,4,0,1],![1,4,3,2,0]),
  (![2,3,4,0,1],![4,0,3,1,2]),
  (![2,3,4,1,0],![3,2,0,4,1]),
  (![2,3,4,1,0],![1,0,3,4,2]),
  (![2,3,4,1,0],![3,0,1,4,2]),
  (![2,3,4,1,0],![3,4,1,0,2]),
  (![2,3,4,1,0],![3,4,0,2,1]),
  (![2,3,4,1,0],![1,2,0,4,3]),
  (![2,3,4,1,0],![1,4,0,2,3]),
  (![2,3,4,1,0],![4,0,1,2,3]),
  (![2,3,4,1,0],![4,2,1,0,3]),
  (![2,3,4,1,0],![4,2,3,0,1]),
  (![2,3,4,1,0],![1,4,3,0,2]),
  (![2,3,4,1,0],![4,0,3,2,1]),
  (![1,0,3,2,4],![2,3,0,1,4]),
  (![1,0,3,2,4],![2,3,1,0,4]),
  (![1,0,3,2,4],![3,2,0,1,4]),
  (![1,0,3,2,4],![3,2,1,0,4]),
  (![1,3,0,2,4],![2,0,3,1,4]),
  (![1,3,0,2,4],![3,2,1,0,4]),
  (![1,3,2,0,4],![3,0,2,1,4]),
  (![1,3,2,4,0],![3,4,2,0,1]),
  (![1,3,2,4,0],![4,0,2,1,3]),
  (![0,3,1,2,4],![0,2,3,1,4]),
  (![3,0,1,2,4],![1,2,3,0,4]),
  (![3,0,1,2,4],![2,3,0,1,4]),
  (![3,1,0,2,4],![2,1,3,0,4]),
  (![3,1,2,4,0],![4,1,2,0,3]),
  (![3,0,2,1,4],![1,3,2,0,4]),
  (![3,2,0,1,4],![2,3,1,0,4]),
  (![3,2,0,1,4],![1,0,3,2,4]),
  (![3,2,1,0,4],![2,0,3,1,4]),
  (![3,2,1,0,4],![2,3,0,1,4]),
  (![3,2,1,0,4],![1,0,3,2,4]),
  (![3,2,1,0,4],![1,3,0,2,4]),
  (![3,2,1,4,0],![2,3,4,0,1]),
  (![3,2,1,4,0],![1,3,4,0,2]),
  (![3,2,1,4,0],![2,0,4,1,3]),
  (![3,2,1,4,0],![2,4,0,1,3]),
  (![3,2,1,4,0],![2,4,3,0,1]),
  (![3,2,1,4,0],![1,0,4,2,3]),
  (![3,2,1,4,0],![1,4,0,2,3]),
  (![3,2,1,4,0],![1,4,3,0,2]),
  (![3,2,1,4,0],![4,0,3,1,2]),
  (![3,2,1,4,0],![4,3,0,1,2]),
  (![3,2,1,4,0],![4,0,3,2,1]),
  (![3,2,1,4,0],![4,3,0,2,1]),
  (![0,3,2,4,1],![0,4,2,1,3]),
  (![3,0,2,4,1],![1,4,2,0,3]),
  (![3,0,2,4,1],![4,3,2,1,0]),
  (![3,2,0,4,1],![2,3,4,1,0]),
  (![3,2,0,4,1],![1,3,4,0,2]),
  (![3,2,0,4,1],![1,3,4,2,0]),
  (![3,2,0,4,1],![2,0,4,1,3]),
  (![3,2,0,4,1],![2,4,1,0,3]),
  (![3,2,0,4,1],![2,4,3,1,0]),
  (![3,2,0,4,1],![1,0,4,2,3]),
  (![3,2,0,4,1],![4,0,1,2,3]),
  (![3,2,0,4,1],![1,4,3,0,2]),
  (![3,2,0,4,1],![1,4,3,2,0]),
  (![3,2,0,4,1],![4,0,3,1,2]),
  (![3,2,0,4,1],![4,3,1,0,2]),
  (![3,2,0,4,1],![4,3,1,2,0]),
  (![3,2,4,0,1],![2,3,1,4,0]),
  (![3,2,4,0,1],![1,0,3,4,2]),
  (![3,2,4,0,1],![1,3,0,4,2]),
  (![3,2,4,0,1],![2,0,1,4,3]),
  (![3,2,4,0,1],![2,4,0,1,3]),
  (![3,2,4,0,1],![2,4,3,1,0]),
  (![3,2,4,0,1],![1,4,0,2,3]),
  (![3,2,4,0,1],![4,0,1,2,3]),
  (![3,2,4,0,1],![1,4,3,2,0]),
  (![3,2,4,0,1],![4,0,3,1,2]),
  (![3,2,4,0,1],![4,3,0,1,2]),
  (![3,2,4,0,1],![4,3,1,2,0]),
  (![3,2,4,1,0],![2,0,3,4,1]),
  (![3,2,4,1,0],![2,3,0,4,1]),
  (![3,2,4,1,0],![1,0,3,4,2]),
  (![3,2,4,1,0],![1,3,0,4,2]),
  (![3,2,4,1,0],![2,0,1,4,3]),
  (![3,2,4,1,0],![2,4,1,0,3]),
  (![3,2,4,1,0],![2,4,3,0,1]),
  (![3,2,4,1,0],![1,4,0,2,3]),
  (![3,2,4,1,0],![4,0,1,2,3]),
  (![3,2,4,1,0],![1,4,3,0,2]),
  (![3,2,4,1,0],![4,3,1,0,2]),
  (![3,2,4,1,0],![4,0,3,2,1]),
  (![3,2,4,1,0],![4,3,0,2,1]),
  (![0,1,3,4,2],![0,1,4,2,3]),
  (![1,0,3,4,2],![2,3,4,0,1]),
  (![1,0,3,4,2],![2,3,4,1,0]),
  (![1,0,3,4,2],![3,2,4,0,1]),
  (![1,0,3,4,2],![3,2,4,1,0]),
  (![1,0,3,4,2],![3,4,1,2,0]),
  (![1,0,3,4,2],![3,4,0,2,1]),
  (![1,0,3,4,2],![2,4,0,1,3]),
  (![1,0,3,4,2],![2,4,1,0,3]),
  (![1,0,3,4,2],![4,2,0,1,3]),
  (![1,0,3,4,2],![4,2,1,0,3]),
  (![1,0,3,4,2],![4,3,1,2,0]),
  (![1,0,3,4,2],![4,3,0,2,1]),
  (![1,3,0,4,2],![3,2,4,0,1]),
  (![1,3,0,4,2],![3,2,4,1,0]),
  (![1,3,0,4,2],![3,4,1,2,0]),
  (![1,3,0,4,2],![3,0,4,2,1]),
  (![1,3,0,4,2],![2,0,4,1,3]),
  (![1,3,0,4,2],![2,4,1,0,3]),
  (![1,3,0,4,2],![2,4,3,0,1]),
  (![1,3,0,4,2],![2,4,3,1,0]),
  (![1,3,0,4,2],![4,0,1,2,3]),
  (![1,3,0,4,2],![4,2,1,0,3]),
  (![1,3,0,4,2],![4,2,3,0,1]),
  (![1,3,0,4,2],![4,2,3,1,0]),
  (![1,3,0,4,2],![4,0,3,2,1]),
  (![1,3,4,0,2],![2,0,3,4,1]),
  (![1,3,4,0,2],![3,2,1,4,0]),
  (![1,3,4,0,2],![3,2,0,4,1]),
  (![1,3,4,0,2],![3,4,1,2,0]),
  (![1,3,4,0,2],![3,4,0,2,1]),
  (![1,3,4,0,2],![2,0,1,4,3]),
  (![1,3,4,0,2],![2,4,0,1,3]),
  (![1,3,4,0,2],![2,4,3,1,0]),
  (![1,3,4,0,2],![4,0,1,2,3]),
  (![1,3,4,0,2],![4,2,0,1,3]),
  (![1,3,4,0,2],![4,2,3,1,0]),
  (![1,3,4,0,2],![4,0,3,2,1]),
  (![1,3,4,2,0],![2,0,3,4,1]),
  (![1,3,4,2,0],![3,2,0,4,1]),
  (![1,3,4,2,0],![3,0,1,4,2]),
  (![1,3,4,2,0],![3,4,0,1,2]),
  (![1,3,4,2,0],![3,4,1,0,2]),
  (![1,3,4,2,0],![2,0,1,4,3]),
  (![1,3,4,2,0],![2,4,0,1,3]),
  (![1,3,4,2,0],![2,4,1,0,3]),
  (![1,3,4,2,0],![2,4,3,0,1]),
  (![1,3,4,2,0],![4,2,0,1,3]),
  (![1,3,4,2,0],![4,2,1,0,3]),
  (![1,3,4,2,0],![4,2,3,0,1]),
  (![1,3,4,2,0],![4,0,3,1,2]),
  (![0,3,1,4,2],![0,2,4,1,3]),
  (![0,3,1,4,2],![0,4,3,2,1]),
  (![3,0,1,4,2],![2,3,4,0,1]),
  (![3,0,1,4,2],![2,3,4,1,0]),
  (![3,0,1,4,2],![1,3,4,2,0]),
  (![3,0,1,4,2],![1,2,4,0,3]),
  (![3,0,1,4,2],![2,4,0,1,3]),
  (![3,0,1,4,2],![2,4,3,0,1]),
  (![3,0,1,4,2],![2,4,3,1,0]),
  (![3,0,1,4,2],![1,4,0,2,3]),
  (![3,0,1,4,2],![4,2,0,1,3]),
  (![3,0,1,4,2],![4,2,3,0,1]),
  (![3,0,1,4,2],![4,2,3,1,0]),
  (![3,0,1,4,2],![1,4,3,2,0]),
  (![3,0,1,4,2],![4,3,0,2,1]),
  (![3,1,0,4,2],![2,1,4,0,3]),
  (![3,1,0,4,2],![4,1,3,2,0]),
  (![3,1,4,0,2],![2,1,3,4,0]),
  (![3,1,4,0,2],![2,1,0,4,3]),
  (![3,1,4,0,2],![4,1,0,2,3]),
  (![3,1,4,0,2],![4,1,3,2,0]),
  (![3,1,4,2,0],![2,1,0,4,3]),
  (![3,1,4,2,0],![4,1,3,0,2]),
  (![0,3,4,1,2],![0,2,3,4,1]),
  (![0,3,4,1,2],![0,2,1,4,3]),
  (![0,3,4,1,2],![0,4,1,2,3]),
  (![0,3,4,1,2],![0,4,3,2,1]),
  (![3,0,4,1,2],![1,2,3,4,0]),
  (![3,0,4,1,2],![2,3,1,4,0]),
  (![3,0,4,1,2],![2,3,0,4,1]),
  (![3,0,4,1,2],![1,2,0,4,3]),
  (![3,0,4,1,2],![2,4,1,0,3]),
  (![3,0,4,1,2],![2,4,3,0,1]),
  (![3,0,4,1,2],![1,4,0,2,3]),
  (![3,0,4,1,2],![4,2,1,0,3]),
  (![3,0,4,1,2],![4,2,3,0,1]),
  (![3,0,4,1,2],![1,4,3,2,0]),
  (![3,0,4,1,2],![4,3,1,2,0]),
  (![3,0,4,1,2],![4,3,0,2,1]),
  (![3,4,0,1,2],![1,2,3,4,0]),
  (![3,4,0,1,2],![2,3,1,4,0]),
  (![3,4,0,1,2],![2,0,3,4,1]),
  (![3,4,0,1,2],![2,3,4,0,1]),
  (![3,4,0,1,2],![1,3,4,2,0]),
  (![3,4,0,1,2],![1,2,4,0,3]),
  (![3,4,0,1,2],![2,0,1,4,3]),
  (![3,4,0,1,2],![1,0,4,2,3]),
  (![3,4,0,1,2],![4,0,1,2,3]),
  (![3,4,0,1,2],![4,2,1,0,3]),
  (![3,4,0,1,2],![4,2,3,0,1]),
  (![3,4,0,1,2],![4,3,1,2,0]),
  (![3,4,0,1,2],![4,0,3,2,1]),
  (![3,4,1,0,2],![1,2,3,4,0]),
  (![3,4,1,0,2],![2,0,3,4,1]),
  (![3,4,1,0,2],![2,3,0,4,1]),
  (![3,4,1,0,2],![2,3,4,1,0]),
  (![3,4,1,0,2],![1,3,4,2,0]),
  (![3,4,1,0,2],![1,2,0,4,3]),
  (![3,4,1,0,2],![2,0,4,1,3]),
  (![3,4,1,0,2],![1,0,4,2,3]),
  (![3,4,1,0,2],![4,2,0,1,3]),
  (![3,4,1,0,2],![4,2,3,1,0]),
  (![3,4,1,0,2],![4,0,3,2,1]),
  (![3,4,1,0,2],![4,3,0,2,1]),
  (![3,4,1,2,0],![2,0,3,4,1]),
  (![3,4,1,2,0],![2,3,0,4,1]),
  (![3,4,1,2,0],![2,3,4,0,1]),
  (![3,4,1,2,0],![1,0,3,4,2]),
  (![3,4,1,2,0],![1,3,0,4,2]),
  (![3,4,1,2,0],![1,3,4,0,2]),
  (![3,4,1,2,0],![1,2,0,4,3]),
  (![3,4,1,2,0],![1,2,4,0,3]),
  (![3,4,1,2,0],![2,0,4,1,3]),
  (![3,4,1,2,0],![4,2,0,1,3]),
  (![3,4,1,2,0],![4,2,3,0,1]),
  (![3,4,1,2,0],![4,0,3,1,2]),
  (![3,4,1,2,0],![4,3,0,1,2]),
  (![0,3,4,2,1],![0,2,1,4,3]),
  (![0,3,4,2,1],![0,4,3,1,2]),
  (![3,0,4,2,1],![1,2,3,4,0]),
  (![3,0,4,2,1],![2,3,1,4,0]),
  (![3,0,4,2,1],![1,3,0,4,2]),
  (![3,0,4,2,1],![1,2,0,4,3]),
  (![3,0,4,2,1],![2,4,0,1,3]),
  (![3,0,4,2,1],![2,4,1,0,3]),
  (![3,0,4,2,1],![2,4,3,1,0]),
  (![3,0,4,2,1],![4,2,0,1,3]),
  (![3,0,4,2,1],![4,2,1,0,3]),
  (![3,0,4,2,1],![4,2,3,1,0]),
  (![3,0,4,2,1],![1,4,3,0,2]),
  (![3,0,4,2,1],![4,3,0,1,2]),
  (![3,0,4,2,1],![4,3,1,0,2]),
  (![3,4,0,2,1],![1,2,3,4,0]),
  (![3,4,0,2,1],![2,3,1,4,0]),
  (![3,4,0,2,1],![2,3,4,1,0]),
  (![3,4,0,2,1],![1,0,3,4,2]),
  (![3,4,0,2,1],![1,3,4,0,2]),
  (![3,4,0,2,1],![1,2,4,0,3]),
  (![3,4,0,2,1],![2,0,1,4,3]),
  (![3,4,0,2,1],![2,0,4,1,3]),
  (![3,4,0,2,1],![4,2,1,0,3]),
  (![3,4,0,2,1],![4,2,3,1,0]),
  (![3,4,0,2,1],![4,0,3,1,2]),
  (![3,4,0,2,1],![4,3,1,0,2]),
  (![3,4,2,0,1],![1,3,2,4,0]),
  (![3,4,2,0,1],![1,0,2,4,3]),
  (![3,4,2,0,1],![4,0,2,1,3]),
  (![3,4,2,0,1],![4,3,2,1,0]),
  (![3,4,2,1,0],![1,0,2,4,3]),
  (![3,4,2,1,0],![4,3,2,0,1]),
  (![1,0,2,4,3],![3,4,2,0,1]),
  (![1,0,2,4,3],![3,4,2,1,0]),
  (![1,0,2,4,3],![4,3,2,0,1]),
  (![1,0,2,4,3],![4,3,2,1,0]),
  (![1,2,0,4,3],![2,3,4,0,1]),
  (![1,2,0,4,3],![2,3,4,1,0]),
  (![1,2,0,4,3],![3,0,4,1,2]),
  (![1,2,0,4,3],![3,4,1,0,2]),
  (![1,2,0,4,3],![3,4,1,2,0]),
  (![1,2,0,4,3],![3,0,4,2,1]),
  (![1,2,0,4,3],![2,4,3,0,1]),
  (![1,2,0,4,3],![2,4,3,1,0]),
  (![1,2,0,4,3],![4,0,3,1,2]),
  (![1,2,0,4,3],![4,3,1,0,2]),
  (![1,2,0,4,3],![4,3,1,2,0]),
  (![1,2,0,4,3],![4,0,3,2,1]),
  (![1,2,4,0,3],![2,3,1,4,0]),
  (![1,2,4,0,3],![2,0,3,4,1]),
  (![1,2,4,0,3],![2,3,0,4,1]),
  (![1,2,4,0,3],![3,0,1,4,2]),
  (![1,2,4,0,3],![3,4,0,1,2]),
  (![1,2,4,0,3],![3,4,1,2,0]),
  (![1,2,4,0,3],![3,4,0,2,1]),
  (![1,2,4,0,3],![2,4,3,1,0]),
  (![1,2,4,0,3],![4,0,3,1,2]),
  (![1,2,4,0,3],![4,3,0,1,2]),
  (![1,2,4,0,3],![4,3,1,2,0]),
  (![1,2,4,0,3],![4,0,3,2,1]),
  (![1,2,4,0,3],![4,3,0,2,1]),
  (![1,2,4,3,0],![2,4,0,3,1]),
  (![1,2,4,3,0],![4,0,1,3,2]),
  (![0,2,1,4,3],![0,3,4,1,2]),
  (![0,2,1,4,3],![0,3,4,2,1]),
  (![0,2,1,4,3],![0,4,3,1,2]),
  (![0,2,1,4,3],![0,4,3,2,1]),
  (![2,0,1,4,3],![3,2,4,0,1]),
  (![2,0,1,4,3],![3,2,4,1,0]),
  (![2,0,1,4,3],![1,3,4,0,2]),
  (![2,0,1,4,3],![1,3,4,2,0]),
  (![2,0,1,4,3],![3,4,0,1,2]),
  (![2,0,1,4,3],![3,4,0,2,1]),
  (![2,0,1,4,3],![4,2,3,0,1]),
  (![2,0,1,4,3],![4,2,3,1,0]),
  (![2,0,1,4,3],![1,4,3,0,2]),
  (![2,0,1,4,3],![1,4,3,2,0]),
  (![2,0,1,4,3],![4,3,0,1,2]),
  (![2,0,1,4,3],![4,3,0,2,1]),
  (![2,1,0,4,3],![3,1,4,0,2]),
  (![2,1,0,4,3],![3,1,4,2,0]),
  (![2,1,0,4,3],![4,1,3,0,2]),
  (![2,1,0,4,3],![4,1,3,2,0]),
  (![2,1,4,0,3],![3,1,0,4,2]),
  (![2,1,4,0,3],![4,1,3,2,0]),
  (![2,1,4,3,0],![4,1,0,3,2]),
  (![0,2,4,1,3],![0,3,1,4,2]),
  (![0,2,4,1,3],![0,4,3,2,1]),
  (![2,0,4,1,3],![1,2,3,4,0]),
  (![2,0,4,1,3],![3,2,1,4,0]),
  (![2,0,4,1,3],![3,2,0,4,1]),
  (![2,0,4,1,3],![1,3,0,4,2]),
  (![2,0,4,1,3],![3,4,1,0,2]),
  (![2,0,4,1,3],![3,4,1,2,0]),
  (![2,0,4,1,3],![3,4,0,2,1]),
  (![2,0,4,1,3],![4,2,3,0,1]),
  (![2,0,4,1,3],![1,4,3,0,2]),
  (![2,0,4,1,3],![1,4,3,2,0]),
  (![2,0,4,1,3],![4,3,1,0,2]),
  (![2,0,4,1,3],![4,3,1,2,0]),
  (![2,0,4,1,3],![4,3,0,2,1]),
  (![2,4,0,1,3],![1,2,3,4,0]),
  (![2,4,0,1,3],![3,2,1,4,0]),
  (![2,4,0,1,3],![3,2,4,0,1]),
  (![2,4,0,1,3],![1,0,3,4,2]),
  (![2,4,0,1,3],![1,3,4,0,2]),
  (![2,4,0,1,3],![1,3,4,2,0]),
  (![2,4,0,1,3],![3,0,1,4,2]),
  (![2,4,0,1,3],![3,0,4,2,1]),
  (![2,4,0,1,3],![4,2,3,0,1]),
  (![2,4,0,1,3],![4,3,1,0,2]),
  (![2,4,0,1,3],![4,3,1,2,0]),
  (![2,4,0,1,3],![4,0,3,2,1]),
  (![2,4,1,0,3],![1,2,3,4,0]),
  (![2,4,1,0,3],![3,2,0,4,1]),
  (![2,4,1,0,3],![3,2,4,1,0]),
  (![2,4,1,0,3],![1,0,3,4,2]),
  (![2,4,1,0,3],![1,3,0,4,2]),
  (![2,4,1,0,3],![1,3,4,2,0]),
  (![2,4,1,0,3],![3,0,4,1,2]),
  (![2,4,1,0,3],![3,0,4,2,1]),
  (![2,4,1,0,3],![4,2,3,1,0]),
  (![2,4,1,0,3],![4,0,3,1,2]),
  (![2,4,1,0,3],![4,3,0,1,2]),
  (![2,4,1,0,3],![4,0,3,2,1]),
  (![2,4,1,0,3],![4,3,0,2,1]),
  (![2,4,1,3,0],![4,2,0,3,1]),
  (![2,4,1,3,0],![1,0,4,3,2]),
  (![0,2,4,3,1],![0,4,1,3,2]),
  (![2,0,4,3,1],![4,2,1,3,0]),
  (![2,0,4,3,1],![1,4,0,3,2]),
  (![2,4,0,3,1],![1,2,4,3,0]),
  (![2,4,0,3,1],![4,2,1,3,0]),
  (![2,4,0,3,1],![1,0,4,3,2]),
  (![2,4,0,3,1],![4,0,1,3,2]),
  (![2,4,3,0,1],![3,2,1,4,0]),
  (![2,4,3,0,1],![3,2,4,1,0]),
  (![2,4,3,0,1],![1,3,0,4,2]),
  (![2,4,3,0,1],![1,3,4,2,0]),
  (![2,4,3,0,1],![3,0,1,4,2]),
  (![2,4,3,0,1],![3,0,4,1,2]),
  (![2,4,3,0,1],![1,2,0,4,3]),
  (![2,4,3,0,1],![1,0,4,2,3]),
  (![2,4,3,0,1],![4,0,1,2,3]),
  (![2,4,3,0,1],![4,2,0,1,3]),
  (![2,4,3,0,1],![4,3,0,1,2]),
  (![2,4,3,0,1],![4,3,1,2,0]),
  (![2,4,3,1,0],![3,2,0,4,1]),
  (![2,4,3,1,0],![3,2,4,0,1]),
  (![2,4,3,1,0],![1,3,0,4,2]),
  (![2,4,3,1,0],![1,3,4,0,2]),
  (![2,4,3,1,0],![3,0,1,4,2]),
  (![2,4,3,1,0],![3,0,4,2,1]),
  (![2,4,3,1,0],![1,2,0,4,3]),
  (![2,4,3,1,0],![1,2,4,0,3]),
  (![2,4,3,1,0],![1,0,4,2,3]),
  (![2,4,3,1,0],![4,0,1,2,3]),
  (![2,4,3,1,0],![4,2,1,0,3]),
  (![2,4,3,1,0],![4,3,1,0,2]),
  (![2,4,3,1,0],![4,3,0,2,1]),
  (![0,1,4,2,3],![0,1,3,4,2]),
  (![1,0,4,2,3],![2,3,1,4,0]),
  (![1,0,4,2,3],![2,3,0,4,1]),
  (![1,0,4,2,3],![3,2,1,4,0]),
  (![1,0,4,2,3],![3,2,0,4,1]),
  (![1,0,4,2,3],![3,4,0,1,2]),
  (![1,0,4,2,3],![3,4,1,0,2]),
  (![1,0,4,2,3],![2,4,3,0,1]),
  (![1,0,4,2,3],![2,4,3,1,0]),
  (![1,0,4,2,3],![4,2,3,0,1]),
  (![1,0,4,2,3],![4,2,3,1,0]),
  (![1,0,4,2,3],![4,3,0,1,2]),
  (![1,0,4,2,3],![4,3,1,0,2]),
  (![1,4,0,2,3],![2,3,1,4,0]),
  (![1,4,0,2,3],![2,0,3,4,1]),
  (![1,4,0,2,3],![2,3,4,0,1]),
  (![1,4,0,2,3],![2,3,4,1,0]),
  (![1,4,0,2,3],![3,2,1,4,0]),
  (![1,4,0,2,3],![3,2,4,0,1]),
  (![1,4,0,2,3],![3,2,4,1,0]),
  (![1,4,0,2,3],![3,0,1,4,2]),
  (![1,4,0,2,3],![3,0,4,1,2]),
  (![1,4,0,2,3],![4,2,3,0,1]),
  (![1,4,0,2,3],![4,2,3,1,0]),
  (![1,4,0,2,3],![4,0,3,1,2]),
  (![1,4,0,2,3],![4,3,1,0,2]),
  (![1,4,2,0,3],![3,0,2,4,1]),
  (![1,4,2,0,3],![4,3,2,1,0]),
  (![1,4,2,3,0],![4,0,2,3,1]),
  (![0,4,1,2,3],![0,2,3,4,1]),
  (![0,4,1,2,3],![0,3,4,1,2]),
  (![4,0,1,2,3],![1,2,3,4,0]),
  (![4,0,1,2,3],![2,3,0,4,1]),
  (![4,0,1,2,3],![2,3,4,0,1]),
  (![4,0,1,2,3],![2,3,4,1,0]),
  (![4,0,1,2,3],![3,2,0,4,1]),
  (![4,0,1,2,3],![3,2,4,0,1]),
  (![4,0,1,2,3],![3,2,4,1,0]),
  (![4,0,1,2,3],![1,3,0,4,2]),
  (![4,0,1,2,3],![1,3,4,0,2]),
  (![4,0,1,2,3],![3,4,0,1,2]),
  (![4,0,1,2,3],![2,4,3,0,1]),
  (![4,0,1,2,3],![2,4,3,1,0]),
  (![4,0,1,2,3],![1,4,3,0,2]),
  (![4,1,0,2,3],![2,1,3,4,0]),
  (![4,1,0,2,3],![3,1,4,0,2]),
  (![4,1,2,0,3],![3,1,2,4,0]),
  (![0,4,2,1,3],![0,3,2,4,1]),
  (![4,0,2,1,3],![1,3,2,4,0]),
  (![4,0,2,1,3],![3,4,2,0,1]),
  (![4,2,0,1,3],![2,3,1,4,0]),
  (![4,2,0,1,3],![2,0,3,4,1]),
  (![4,2,0,1,3],![2,3,4,0,1]),
  (![4,2,0,1,3],![1,0,3,4,2]),
  (![4,2,0,1,3],![1,3,4,0,2]),
  (![4,2,0,1,3],![1,3,4,2,0]),
  (![4,2,0,1,3],![3,0,1,4,2]),
  (![4,2,0,1,3],![3,4,1,0,2]),
  (![4,2,0,1,3],![3,4,1,2,0]),
  (![4,2,0,1,3],![3,0,4,2,1]),
  (![4,2,0,1,3],![2,4,3,0,1]),
  (![4,2,0,1,3],![1,4,3,0,2]),
  (![4,2,0,1,3],![1,4,3,2,0]),
  (![4,2,1,0,3],![2,0,3,4,1]),
  (![4,2,1,0,3],![2,3,0,4,1]),
  (![4,2,1,0,3],![2,3,4,1,0]),
  (![4,2,1,0,3],![1,0,3,4,2]),
  (![4,2,1,0,3],![1,3,0,4,2]),
  (![4,2,1,0,3],![1,3,4,2,0]),
  (![4,2,1,0,3],![3,0,4,1,2]),
  (![4,2,1,0,3],![3,4,0,1,2]),
  (![4,2,1,0,3],![3,0,4,2,1]),
  (![4,2,1,0,3],![3,4,0,2,1]),
  (![4,2,1,0,3],![2,4,3,1,0]),
  (![4,2,1,0,3],![1,4,3,2,0]),
  (![4,2,1,3,0],![2,0,4,3,1]),
  (![4,2,1,3,0],![2,4,0,3,1]),
  (![4,2,1,3,0],![1,0,4,3,2]),
  (![4,2,1,3,0],![1,4,0,3,2]),
  (![4,0,2,3,1],![1,4,2,3,0]),
  (![4,2,0,3,1],![2,4,1,3,0]),
  (![4,2,0,3,1],![1,0,4,3,2]),
  (![4,2,3,0,1],![2,3,1,4,0]),
  (![4,2,3,0,1],![2,3,4,1,0]),
  (![4,2,3,0,1],![1,3,0,4,2]),
  (![4,2,3,0,1],![1,3,4,2,0]),
  (![4,2,3,0,1],![3,0,1,4,2]),
  (![4,2,3,0,1],![3,0,4,1,2]),
  (![4,2,3,0,1],![3,4,0,1,2]),
  (![4,2,3,0,1],![3,4,1,2,0]),
  (![4,2,3,0,1],![2,0,1,4,3]),
  (![4,2,3,0,1],![2,0,4,1,3]),
  (![4,2,3,0,1],![2,4,0,1,3]),
  (![4,2,3,0,1],![1,0,4,2,3]),
  (![4,2,3,0,1],![1,4,0,2,3]),
  (![4,2,3,1,0],![2,3,0,4,1]),
  (![4,2,3,1,0],![2,3,4,0,1]),
  (![4,2,3,1,0],![1,3,0,4,2]),
  (![4,2,3,1,0],![1,3,4,0,2]),
  (![4,2,3,1,0],![3,0,1,4,2]),
  (![4,2,3,1,0],![3,4,1,0,2]),
  (![4,2,3,1,0],![3,0,4,2,1]),
  (![4,2,3,1,0],![3,4,0,2,1]),
  (![4,2,3,1,0],![2,0,1,4,3]),
  (![4,2,3,1,0],![2,4,1,0,3]),
  (![4,2,3,1,0],![1,0,4,2,3]),
  (![4,2,3,1,0],![1,4,0,2,3]),
  (![1,0,4,3,2],![2,4,1,3,0]),
  (![1,0,4,3,2],![2,4,0,3,1]),
  (![1,0,4,3,2],![4,2,1,3,0]),
  (![1,0,4,3,2],![4,2,0,3,1]),
  (![1,4,0,3,2],![2,0,4,3,1]),
  (![1,4,0,3,2],![4,2,1,3,0]),
  (![1,4,3,0,2],![2,3,1,4,0]),
  (![1,4,3,0,2],![2,3,0,4,1]),
  (![1,4,3,0,2],![2,3,4,1,0]),
  (![1,4,3,0,2],![3,2,1,4,0]),
  (![1,4,3,0,2],![3,2,0,4,1]),
  (![1,4,3,0,2],![3,2,4,1,0]),
  (![1,4,3,0,2],![3,0,4,2,1]),
  (![1,4,3,0,2],![2,0,1,4,3]),
  (![1,4,3,0,2],![2,0,4,1,3]),
  (![1,4,3,0,2],![4,0,1,2,3]),
  (![1,4,3,0,2],![4,2,0,1,3]),
  (![1,4,3,0,2],![4,3,1,2,0]),
  (![1,4,3,0,2],![4,3,0,2,1]),
  (![1,4,3,2,0],![2,3,0,4,1]),
  (![1,4,3,2,0],![2,3,4,0,1]),
  (![1,4,3,2,0],![3,2,0,4,1]),
  (![1,4,3,2,0],![3,2,4,0,1]),
  (![1,4,3,2,0],![3,0,1,4,2]),
  (![1,4,3,2,0],![3,0,4,1,2]),
  (![1,4,3,2,0],![2,0,1,4,3]),
  (![1,4,3,2,0],![2,0,4,1,3]),
  (![1,4,3,2,0],![4,2,0,1,3]),
  (![1,4,3,2,0],![4,2,1,0,3]),
  (![1,4,3,2,0],![4,3,0,1,2]),
  (![1,4,3,2,0],![4,3,1,0,2]),
  (![0,4,1,3,2],![0,2,4,3,1]),
  (![4,0,1,3,2],![1,2,4,3,0]),
  (![4,0,1,3,2],![2,4,0,3,1]),
  (![4,1,0,3,2],![2,1,4,3,0]),
  (![4,1,3,0,2],![3,1,4,2,0]),
  (![4,1,3,0,2],![2,1,0,4,3]),
  (![4,1,3,2,0],![3,1,0,4,2]),
  (![4,1,3,2,0],![3,1,4,0,2]),
  (![4,1,3,2,0],![2,1,0,4,3]),
  (![4,1,3,2,0],![2,1,4,0,3]),
  (![0,4,3,1,2],![0,3,4,2,1]),
  (![0,4,3,1,2],![0,2,1,4,3]),
  (![4,0,3,1,2],![2,3,1,4,0]),
  (![4,0,3,1,2],![2,3,0,4,1]),
  (![4,0,3,1,2],![2,3,4,0,1]),
  (![4,0,3,1,2],![3,2,1,4,0]),
  (![4,0,3,1,2],![3,2,0,4,1]),
  (![4,0,3,1,2],![3,2,4,0,1]),
  (![4,0,3,1,2],![1,3,4,2,0]),
  (![4,0,3,1,2],![3,4,1,2,0]),
  (![4,0,3,1,2],![3,4,0,2,1]),
  (![4,0,3,1,2],![1,2,0,4,3]),
  (![4,0,3,1,2],![1,2,4,0,3]),
  (![4,0,3,1,2],![2,4,1,0,3]),
  (![4,0,3,1,2],![1,4,0,2,3]),
  (![4,3,0,1,2],![1,2,3,4,0]),
  (![4,3,0,1,2],![2,0,3,4,1]),
  (![4,3,0,1,2],![3,2,1,4,0]),
  (![4,3,0,1,2],![3,2,4,0,1]),
  (![4,3,0,1,2],![3,4,1,2,0]),
  (![4,3,0,1,2],![3,0,4,2,1]),
  (![4,3,0,1,2],![1,2,4,0,3]),
  (![4,3,0,1,2],![2,0,1,4,3]),
  (![4,3,0,1,2],![2,4,1,0,3]),
  (![4,3,0,1,2],![2,4,3,0,1]),
  (![4,3,0,1,2],![1,0,4,2,3]),
  (![4,3,0,1,2],![1,4,3,2,0]),
  (![4,3,1,0,2],![1,2,3,4,0]),
  (![4,3,1,0,2],![2,0,3,4,1]),
  (![4,3,1,0,2],![3,2,0,4,1]),
  (![4,3,1,0,2],![3,2,4,1,0]),
  (![4,3,1,0,2],![3,0,4,2,1]),
  (![4,3,1,0,2],![3,4,0,2,1]),
  (![4,3,1,0,2],![1,2,0,4,3]),
  (![4,3,1,0,2],![2,0,4,1,3]),
  (![4,3,1,0,2],![2,4,0,1,3]),
  (![4,3,1,0,2],![2,4,3,1,0]),
  (![4,3,1,0,2],![1,0,4,2,3]),
  (![4,3,1,0,2],![1,4,0,2,3]),
  (![4,3,1,0,2],![1,4,3,2,0]),
  (![4,3,1,2,0],![2,0,3,4,1]),
  (![4,3,1,2,0],![3,2,0,4,1]),
  (![4,3,1,2,0],![3,2,4,0,1]),
  (![4,3,1,2,0],![1,0,3,4,2]),
  (![4,3,1,2,0],![3,0,4,1,2]),
  (![4,3,1,2,0],![3,4,0,1,2]),
  (![4,3,1,2,0],![1,2,0,4,3]),
  (![4,3,1,2,0],![1,2,4,0,3]),
  (![4,3,1,2,0],![2,0,4,1,3]),
  (![4,3,1,2,0],![2,4,0,1,3]),
  (![4,3,1,2,0],![2,4,3,0,1]),
  (![4,3,1,2,0],![1,4,3,0,2]),
  (![0,4,3,2,1],![0,3,1,4,2]),
  (![0,4,3,2,1],![0,3,4,1,2]),
  (![0,4,3,2,1],![0,2,1,4,3]),
  (![0,4,3,2,1],![0,2,4,1,3]),
  (![4,0,3,2,1],![2,3,1,4,0]),
  (![4,0,3,2,1],![2,3,4,1,0]),
  (![4,0,3,2,1],![3,2,1,4,0]),
  (![4,0,3,2,1],![3,2,4,1,0]),
  (![4,0,3,2,1],![1,3,0,4,2]),
  (![4,0,3,2,1],![1,3,4,0,2]),
  (![4,0,3,2,1],![3,4,0,1,2]),
  (![4,0,3,2,1],![3,4,1,0,2]),
  (![4,0,3,2,1],![1,2,0,4,3]),
  (![4,0,3,2,1],![1,2,4,0,3]),
  (![4,0,3,2,1],![2,4,0,1,3]),
  (![4,0,3,2,1],![2,4,1,0,3]),
  (![4,3,0,2,1],![1,2,3,4,0]),
  (![4,3,0,2,1],![3,2,1,4,0]),
  (![4,3,0,2,1],![3,2,4,1,0]),
  (![4,3,0,2,1],![1,0,3,4,2]),
  (![4,3,0,2,1],![3,0,1,4,2]),
  (![4,3,0,2,1],![3,0,4,1,2]),
  (![4,3,0,2,1],![3,4,1,0,2]),
  (![4,3,0,2,1],![1,2,4,0,3]),
  (![4,3,0,2,1],![2,0,1,4,3]),
  (![4,3,0,2,1],![2,0,4,1,3]),
  (![4,3,0,2,1],![2,4,1,0,3]),
  (![4,3,0,2,1],![2,4,3,1,0]),
  (![4,3,0,2,1],![1,4,3,0,2]),
  (![4,3,2,0,1],![3,4,2,1,0]),
  (![4,3,2,0,1],![1,0,2,4,3]),
  (![4,3,2,1,0],![3,0,2,4,1]),
  (![4,3,2,1,0],![3,4,2,0,1]),
  (![4,3,2,1,0],![1,0,2,4,3]),
  (![4,3,2,1,0],![1,4,2,0,3])]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
lemma pool_mem (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ pool := by
  rw [← matchPool_sound candidates pool (by decide +kernel)]
  exact candidates_mem p s ok
end Tail5.Orb

namespace Tail5.Orb
open Function Finset

structure Scene where
  x : I → ℚ
  y : I → ℚ
  z : I → ℚ
  w : I → ℚ
  p : H → Perm
  s : H → Perm
  hx : Injective x
  hy : Injective y
  hz : Injective z
  hu : Injective fun i => x i + y i
  hp : Injective fun h => ⇑(p h)
  ex : ∀ h i, x i + y (p h i) = x (s h i) + y (s h i)
  ez : ∀ h i, z i + w (p h i) = z (s h i) + w (s h i)
  inc : ∀ j, ∃ k, ∀ h, (∃ i, z i + y (p h i) = k) ↔ h ≠ j

def Scene.row (a : Scene) (h : H) : Row := (a.p h, a.s h)
def Covers (a : Scene) (g : Block) := ∀ r ∈ g, ∃ h, a.row h = r
def Fits (g : Block) := ∃ a : Scene, Covers a g

lemma Covers.real {a : Scene} {g : Block} (hg : Covers a g) : Realizes a.x a.y g := by
  intro r hr
  obtain ⟨h,rfl⟩ := hg r hr
  exact a.ex h

lemma fresh {a : Scene} {g : Block} (hn : g.length < 4) :
    ∃ h, a.row h ∉ g := by
  classical
  by_contra! h
  have inj : Injective a.row := fun i j e => a.hp (congrArg Prod.fst e)
  have sub : univ.image a.row ⊆ g.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact List.mem_toFinset.mpr (h i)
  have he := (card_le_card sub).trans (List.toFinset_card_le g)
  rw [card_image_of_injective univ inj,card_univ] at he
  exact hn.not_ge he

lemma is_fit {a : Scene} {g : Block} (g0 : anchor ∈ g) (hg : Covers a g) (hn : g.length < 4) :
    ∃ h, fitsPair anchor (a.row h) = true ∧
      (∀ b ∈ g, fitsPair b (a.row h) = true) ∧ Covers a (g ++ [a.row h]) := by
  obtain ⟨h,hh⟩ := fresh (a:=a) hn
  have Hf : ∀ b ∈ g, fitsPair b (a.row h) = true := by
    intro b hb
    obtain ⟨k,rfl⟩ := hg b hb
    apply fitsPair_of a.x a.y a.hx a.hy a.hu _ _ (a.p k).surjective (a.ex k) (a.ex h)
    exact fun e => hh ((a.hp e) ▸ hb)
  refine ⟨h,Hf _ g0,Hf,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h0|h0
  · exact hg r h0
  · exact ⟨h, (List.mem_singleton.mp h0).symm⟩

def transport (g u : Block) (d : I → I) (b : Row) : Prop :=
  b ∈ g ∧ Bijective d ∧ ∀ r ∈ u, ∃ t ∈ g,
    (∀ i, t.1 (d i) = b.1 (d (r.1 i))) ∧
    (∀ i, t.2 (d i) = b.2 (d (r.2 i)))

lemma move {g u : Block} {d : I → I} {b : Row} (ht : transport g u d b)
    (hf : Fits g) : Fits u := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨hb,hd,he⟩ := ht
  obtain ⟨j,rfl⟩ := ha b hb
  let D : Perm := Equiv.ofBijective d hd
  let R := D.trans (a.p j)
  let S := D.trans (a.s j)
  let np (h : H) := (D.trans (a.p h)).trans R.symm
  let ns (h : H) := (D.trans (a.s h)).trans S.symm
  have rp (h i) : R (np h i) = a.p h (D i) := R.apply_symm_apply _
  have sp (h i) : S (ns h i) = a.s h (D i) := S.apply_symm_apply _
  have ps (h k) (he : (⇑(np h)) = ⇑(np k)) : h = k := by
    apply a.hp
    funext i
    obtain ⟨i,rfl⟩ := D.surjective i
    change a.p h (D i) = a.p k (D i)
    rw [← rp, ← rp, congrFun he i]
  have hu : Injective (fun i => a.x (D i) + a.y (R i)) := by
    intro i k hi
    change a.x (D i) + a.y (a.p j (D i)) = a.x (D k) + a.y (a.p j (D k)) at hi
    rw [a.ex,a.ex] at hi
    exact D.injective ((a.s j).injective (a.hu hi))
  refine ⟨⟨a.x ∘ D,a.y ∘ R,a.z ∘ D,a.w ∘ R,np,ns,
    a.hx.comp D.injective,a.hy.comp R.injective,a.hz.comp D.injective,hu,ps,?_,?_,?_⟩,?_⟩
  · intro h i
    simp only [comp_apply,rp]
    exact (a.ex h (D i)).trans ((congrArg (fun k => a.x k + a.y k) (sp h i).symm).trans
      (a.ex j (D (ns h i))).symm)
  · intro h i
    simp only [comp_apply,rp]
    exact (a.ez h (D i)).trans ((congrArg (fun k => a.z k + a.w k) (sp h i).symm).trans
      (a.ez j (D (ns h i))).symm)
  · intro k
    obtain ⟨c,hc⟩ := a.inc k
    refine ⟨c,fun h => ?_⟩
    simp only [comp_apply,rp]
    rw [← hc h]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨D i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨i,rfl⟩ := D.surjective i
      exact ⟨i,hi⟩
  · intro r hr
    obtain ⟨t,ht,hp,hs⟩ := he r hr
    obtain ⟨k,rfl⟩ := ha t ht
    refine ⟨k,Prod.ext ?_ ?_⟩
    · funext i
      exact R.injective ((rp k i).trans (hp i))
    · funext i
      exact S.injective ((sp k i).trans (hs i))

def finalBlock (g : Cert.Pattern) : Block := List.ofFn (fun h => (g.1 h,g.2 h))
lemma terminal {g : Cert.Pattern} (hin : Injective fun h => ((g.1 h,g.2 h) : Row))
    (hf : Fits (finalBlock g)) : Cert.Exact g := by
  obtain ⟨a,ha⟩ := hf
  choose f hf using fun h => ha (g.1 h,g.2 h) (List.mem_ofFn.mpr ⟨h,rfl⟩)
  have inj : Injective f := by
    intro i j hij
    apply hin
    change (g.1 i,g.2 i) = (g.1 j,g.2 j)
    rw [← hf, ← hf, hij]
  refine ⟨a.x,a.y,a.z,a.w,a.hx,a.hy,a.hz,a.hu,?_,?_,?_⟩
  · intro h
    have e : (⇑(a.p (f h))) = g.1 h := congrArg Prod.fst (hf h)
    have e' : (⇑(a.s (f h))) = g.2 h := congrArg Prod.snd (hf h)
    rw [← e, ← e']
    exact a.ex _
  · intro h
    have e : (⇑(a.p (f h))) = g.1 h := congrArg Prod.fst (hf h)
    have e' : (⇑(a.s (f h))) = g.2 h := congrArg Prod.snd (hf h)
    rw [← e, ← e']
    exact a.ez _
  · intro j
    obtain ⟨c,hc⟩ := a.inc (f j)
    refine ⟨c,fun h => ?_⟩
    have e : (⇑(a.p (f h))) = g.1 h := congrArg Prod.fst (hf h)
    rw [← e,hc,inj.ne_iff]
def distinctRows (g : Cert.Pattern) : Bool :=
  ([0,1,2,3] : List H).all fun h =>
    ([0,1,2,3] : List H).all fun k =>
      h == k || slots.any (fun i => g.1 h i != g.1 k i)

lemma distinct_sound {g : Cert.Pattern} (hs : distinctRows g = true) :
    Injective fun h => ((g.1 h,g.2 h) : Row) := by
  have mem (h : H) : h ∈ ([0,1,2,3] : List H) := by fin_cases h <;> simp
  intro h k eq
  have pe := congrArg Prod.fst eq
  change g.1 h = g.1 k at pe
  have hb := List.all_eq_true.mp (List.all_eq_true.mp hs h (mem h)) k (mem k)
  simpa [pe] using hb

lemma tail_start (h : Tail true) : Fits [anchor] := by
  obtain ⟨x,y,z,w,c,p,s,hx,hy,hz,_,_,_,_,hu,hp,hs,ex,ez,inc,lim,_⟩ := h
  have inj : Injective (fun h => ⇑(p h)) := by
    intro j k eq
    by_contra hn
    have a := lim j k hn
    change (⇑(p j)) = ⇑(p k) at eq
    simp [eq] at a
  refine ⟨⟨x,y,z,w,p,s,hx,hy,hz,hu rfl,inj,ex,ez,?_⟩,?_⟩
  · exact fun j => ⟨c j, fun a => (inc a j).trans ne_comm⟩
  · intro r hr
    rw [List.mem_singleton.mp hr]
    exact ⟨0,Prod.ext (funext hp) (funext hs)⟩

end Tail5.Orb

namespace Tail5.Orb
open Function

abbrev Witness := Sum LinCert (Nat × Nat × (I → I))

def matched (b : Row) (d : I → I) (r t : Row) : Bool :=
  slots.all fun i =>
    t.1 (d i) == b.1 (d (r.1 i)) && t.2 (d i) == b.2 (d (r.2 i))

def changes (g u : Block) (d : I → I) (j : Nat) : Bool :=
  match g[j]? with
  | none => false
  | some b =>
    slots.all (fun i => d (atSlot d i) == i) &&
    u.all (fun r => g.any (matched b d r))

lemma changes_sound {g u : Block} {d : I → I} {j : Nat}
    (ht : changes g u d j = true) (hf : Fits g) : Fits u := by
  unfold changes at ht
  split at ht
  · contradiction
  next b hb =>
    obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp ht
    apply move (b := b) (d := d) _ hf
    have sur : Surjective d := fun i => ⟨_,beq_iff_eq.mp (List.all_eq_true.mp hd i (slots_mem i))⟩
    refine ⟨List.mem_of_getElem? hb,⟨Finite.injective_iff_surjective.mpr sur,sur⟩,?_⟩
    intro r h
    obtain ⟨t,hg,hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr r h)
    have hm' (i : I) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm i (slots_mem i))
    exact ⟨t,hg,fun i => beq_iff_eq.mp (hm' i).1,fun i => beq_iff_eq.mp (hm' i).2⟩

def tests (g : Block) (out : List Block) : Witness → Bool
  | .inl c => blocked g c
  | .inr (i,j,d) =>
    match out[i]? with
    | some u => changes g u d j
    | none => false

lemma tests_sound {g : Block} {out : List Block} {w : Witness} (ht : tests g out w = true)
    (hf : Fits g) : ∃ u ∈ out, Fits u := by
  rcases w with c | ⟨i,j,d⟩
  · obtain ⟨a,ha⟩ := hf
    exact (blocked_sound ht a.x a.y a.hx a.hy a.hu ha.real).elim
  · simp only [tests] at ht
    split at ht
    next u hu => exact ⟨u,List.mem_of_getElem? hu, changes_sound ht hf⟩
    contradiction

def extensions (g : Block) (pool : Block) : Block :=
  pool.filter (fun a => g.tail.all (fun b => fitsPair b a))

def sweep (g : Block) (out : List Block) : Block → List Witness → Bool
  | [],_ => true
  | _::_,[] => false
  | a::l,w::ws => tests (g ++ [a]) out w && sweep g out l ws

lemma sweep_sound {g : Block} {out : List Block} {cs : Block} {ws : List Witness}
    (ht : sweep g out cs ws = true) (a : Row) (ha : a ∈ cs)
    (hf : Fits (g ++ [a])) : ∃ u ∈ out, Fits u := by
  induction cs generalizing ws with
  | nil => contradiction
  | cons r l ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [sweep,Bool.and_eq_true_iff] at ht
      rcases List.mem_cons.mp ha with rfl|hh
      · exact tests_sound ht.1 hf
      · exact ih ht.2 hh

def advance (g : Block) (out : List Block) :=
  Fits g → ∃ u ∈ out, Fits u

lemma step {g : Block} {pool : Block} {out : List Block} {ws : List Witness}
    (hp : ∀ p s : Perm, fitsPair anchor (p,s) = true → ((⇑p,⇑s) : Row) ∈ pool)
    (g0 : anchor ∈ g) (hn : g.length < 4)
    (ht : sweep g out (extensions g pool) ws = true) : advance g out := by
  rintro ⟨a,ha⟩
  obtain ⟨h,hb,hf,hc⟩ := is_fit g0 ha hn
  apply sweep_sound ht (a.row h) _ ⟨a,hc⟩
  exact List.mem_filter.mpr ⟨hp _ _ hb,List.all_eq_true.mpr fun b he => hf b (List.mem_of_mem_tail he)⟩

lemma glue {g : Block} {us vs : List Block}
    (a : advance g us) (b : ∀ u ∈ us, advance u vs) : advance g vs := by
  intro f
  obtain ⟨u,hu,hf⟩ := a f
  exact b u hu hf
end Tail5.Orb

namespace Tail5.Orb
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def reps0 : List Block := [
  [anchor]]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def reps1 : List Block := [
  [anchor,(![0,1,3,4,2],![0,1,4,2,3])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3])],
  [anchor,(![1,0,3,4,2],![2,3,4,0,1])],
  [anchor,(![1,0,3,4,2],![2,3,4,1,0])],
  [anchor,(![1,2,3,4,0],![2,0,4,1,3])],
  [anchor,(![1,2,3,4,0],![2,3,4,0,1])],
  [anchor,(![1,2,3,4,0],![2,4,0,1,3])],
  [anchor,(![1,2,3,4,0],![3,4,0,1,2])],
  [anchor,(![1,2,3,4,0],![4,0,1,2,3])]]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def reps2 : List Block := [
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,0,4,1])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,1,4,0])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![3,4,1,2,0])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![4,0,3,2,1])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,4,0,3],![2,0,3,4,1])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,4,0,3],![2,4,3,1,0])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,0,1,4],![1,2,3,0,4])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![1,0,3,4,2])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![1,2,3,4,0])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![4,2,3,1,0])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,1,0],![1,0,3,4,2])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,1,0],![4,2,3,0,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![1,0,3,2,4],![3,2,1,0,4])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![1,3,4,2,0],![2,0,3,4,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,3,2,4],![3,2,0,1,4])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![2,4,3,0,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![3,2,0,4,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,3,2],![2,4,1,3,0])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,3,0,4],![2,3,0,1,4])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,0,2],![2,4,3,1,0])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,2,0],![2,0,1,4,3])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,2,0],![2,4,0,1,3])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,0,4,2,3],![3,2,0,4,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,2,4,0,3],![4,3,0,2,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,0,4,2],![4,2,3,1,0])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,4,0,2],![3,2,0,4,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,4,0,2],![4,0,3,2,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,4,0,3,2],![4,2,1,3,0])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,0,4,2,3],![4,3,0,1,2])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,2,4,0,3],![2,4,3,1,0])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,3,4,0,2],![2,0,3,4,1])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,3,4,0,2],![4,2,3,1,0])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,4,0,3,2],![2,0,4,3,1])]]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def reps3 : List Block := [
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1]),(![1,3,0,4,2],![4,0,1,2,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1]),(![1,4,3,0,2],![2,0,4,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,0,4,1]),(![1,2,0,3,4],![2,0,1,3,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,1,4,0]),(![1,4,3,0,2],![2,0,4,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4]),(![1,2,4,0,3],![2,0,3,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4]),(![1,4,0,2,3],![2,3,1,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4]),(![2,4,0,1,3],![4,3,1,0,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4]),(![2,4,3,1,0],![1,3,4,0,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4]),(![3,0,4,1,2],![1,2,0,4,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4]),(![3,2,4,1,0],![1,0,3,4,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4]),(![4,0,3,1,2],![1,2,4,0,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![3,4,1,2,0]),(![1,4,3,2,0],![3,0,4,1,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![3,4,1,2,0]),(![3,4,0,1,2],![2,0,1,4,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![4,0,3,2,1]),(![4,2,3,0,1],![3,0,4,1,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,3,2,4],![3,2,0,1,4]),(![1,4,2,0,3],![3,0,2,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,3,2,4],![3,2,0,1,4]),(![2,1,3,4,0],![4,1,0,2,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,3,2,4],![3,2,0,1,4]),(![3,4,1,2,0],![2,0,4,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,3,2],![2,4,1,3,0]),(![1,2,3,0,4],![2,3,0,1,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,3,2],![2,4,1,3,0]),(![4,0,2,1,3],![3,4,2,0,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,3,0,4],![2,3,0,1,4]),(![2,4,1,3,0],![1,0,4,3,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,3,0,4],![2,3,0,1,4]),(![3,1,0,4,2],![4,1,3,2,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,3,4,1,2]),(![1,2,4,0,3],![4,3,0,2,1]),(![2,3,1,0,4],![1,0,3,2,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,4,1,2,3]),(![1,2,4,0,3],![2,4,3,1,0]),(![1,4,0,3,2],![2,0,4,3,1])]]

end Tail5.Orb

namespace Tail5.Orb

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb000 : Block := [anchor]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb000data : List Witness := [
  .inr (0,0,![3,4,0,1,2]),
  .inr (3,0,![4,0,1,2,3]),
  .inr (4,0,![4,0,1,2,3]),
  .inr (8,0,![0,1,2,3,4]),
  .inr (9,0,![2,3,4,0,1]),
  .inr (10,0,![0,1,2,3,4]),
  .inr (9,0,![3,4,0,1,2]),
  .inr (7,0,![2,3,4,0,1]),
  .inr (9,0,![4,0,1,2,3]),
  .inr (7,0,![0,1,2,3,4]),
  .inr (9,0,![0,1,2,3,4]),
  .inr (7,0,![3,4,0,1,2]),
  .inr (11,0,![0,1,2,3,4]),
  .inr (9,0,![1,2,3,4,0]),
  .inr (7,0,![1,2,3,4,0]),
  .inr (7,0,![4,0,1,2,3]),
  .inr (0,0,![3,4,0,2,1]),
  .inr (0,0,![1,4,0,2,3]),
  .inr (3,0,![1,0,2,3,4]),
  .inr (4,0,![1,0,2,3,4]),
  .inr (0,0,![0,4,1,2,3]),
  .inr (4,0,![4,0,2,3,1]),
  .inr (3,0,![4,0,2,3,1]),
  .inr (2,0,![4,0,2,1,3]),
  .inr (1,0,![4,0,2,1,3]),
  .inr (2,0,![4,0,2,3,1]),
  .inr (1,0,![4,0,2,3,1]),
  .inr (3,0,![4,0,2,1,3]),
  .inr (4,0,![4,0,2,1,3]),
  .inr (9,0,![3,4,0,2,1]),
  .inr (9,0,![4,0,2,1,3]),
  .inr (7,0,![1,3,4,0,2]),
  .inr (10,0,![0,2,1,3,4]),
  .inr (9,0,![1,3,4,0,2]),
  .inr (7,0,![3,4,0,2,1]),
  .inr (9,0,![0,2,1,3,4]),
  .inr (7,0,![0,2,1,3,4]),
  .inr (11,0,![0,2,1,3,4]),
  .inr (7,0,![2,1,3,4,0]),
  .inr (8,0,![0,2,1,3,4]),
  .inr (7,0,![4,0,2,1,3]),
  .inr (9,0,![2,1,3,4,0]),
  .inr (3,0,![0,1,2,3,4]),
  .inr (4,0,![0,1,2,3,4]),
  .inr (8,0,![0,2,3,4,1]),
  .inr (9,0,![2,3,4,1,0]),
  .inr (7,0,![2,3,4,1,0]),
  .inr (7,0,![0,2,3,4,1]),
  .inr (9,0,![0,2,3,4,1]),
  .inr (7,0,![4,1,0,2,3]),
  .inr (7,0,![1,0,2,3,4]),
  .inr (11,0,![0,2,3,4,1]),
  .inr (7,0,![3,4,1,0,2]),
  .inr (9,0,![1,0,2,3,4]),
  .inr (9,0,![3,4,1,0,2]),
  .inr (10,0,![0,2,3,4,1]),
  .inr (9,0,![4,1,0,2,3]),
  .inr (5,0,![0,2,3,4,1]),
  .inr (6,0,![0,2,3,4,1]),
  .inr (6,0,![2,0,1,3,4]),
  .inr (5,0,![2,0,1,3,4]),
  .inr (5,0,![2,0,4,1,3]),
  .inr (6,0,![2,0,4,1,3]),
  .inr (5,0,![0,2,4,1,3]),
  .inr (6,0,![0,2,4,1,3]),
  .inr (6,0,![2,0,3,4,1]),
  .inr (5,0,![0,2,1,3,4]),
  .inr (6,0,![0,2,1,3,4]),
  .inr (5,0,![2,0,3,4,1]),
  .inr (10,0,![0,2,4,1,3]),
  .inr (9,0,![2,4,1,3,0]),
  .inr (9,0,![1,3,0,2,4]),
  .inr (7,0,![2,4,1,3,0]),
  .inr (11,0,![0,2,4,1,3]),
  .inr (7,0,![3,0,2,4,1]),
  .inr (9,0,![4,1,3,0,2]),
  .inr (7,0,![4,1,3,0,2]),
  .inr (8,0,![0,2,4,1,3]),
  .inr (7,0,![0,2,4,1,3]),
  .inr (9,0,![0,2,4,1,3]),
  .inr (9,0,![3,0,2,4,1]),
  .inr (7,0,![1,3,0,2,4]),
  .inr (5,0,![1,3,2,4,0]),
  .inr (6,0,![3,1,4,0,2]),
  .inr (5,0,![3,1,4,0,2]),
  .inr (6,0,![1,3,4,0,2]),
  .inr (6,0,![3,1,2,4,0]),
  .inr (6,0,![1,3,2,4,0]),
  .inr (5,0,![3,1,2,4,0]),
  .inr (5,0,![1,3,0,2,4]),
  .inr (6,0,![3,1,0,2,4]),
  .inr (5,0,![3,1,0,2,4]),
  .inr (5,0,![1,3,4,0,2]),
  .inr (6,0,![1,3,0,2,4]),
  .inr (1,0,![4,0,1,2,3]),
  .inr (2,0,![4,0,1,2,3]),
  .inr (2,0,![4,0,1,3,2]),
  .inr (1,0,![4,0,1,3,2]),
  .inr (4,0,![4,0,1,3,2]),
  .inr (3,0,![4,0,1,3,2]),
  .inr (0,0,![2,4,0,1,3]),
  .inr (3,0,![2,0,1,3,4]),
  .inr (4,0,![2,0,1,3,4]),
  .inr (0,0,![0,4,1,3,2]),
  .inr (4,0,![4,0,3,2,1]),
  .inr (3,0,![4,0,3,2,1]),
  .inr (0,0,![1,4,0,3,2]),
  .inr (0,0,![1,2,0,3,4]),
  .inr (0,0,![2,4,0,3,1]),
  .inr (4,0,![4,0,3,1,2]),
  .inr (3,0,![4,0,3,1,2]),
  .inr (2,0,![4,0,3,2,1]),
  .inr (1,0,![4,0,3,2,1]),
  .inr (1,0,![4,0,3,1,2]),
  .inr (2,0,![4,0,3,1,2]),
  .inr (5,0,![1,2,3,4,0]),
  .inr (6,0,![1,2,3,4,0]),
  .inr (5,0,![2,1,4,0,3]),
  .inr (6,0,![1,2,4,0,3]),
  .inr (6,0,![2,1,3,4,0]),
  .inr (6,0,![2,1,4,0,3]),
  .inr (5,0,![1,2,4,0,3]),
  .inr (5,0,![2,1,3,4,0]),
  .inr (5,0,![1,2,0,3,4]),
  .inr (6,0,![2,1,0,3,4]),
  .inr (6,0,![1,2,0,3,4]),
  .inr (5,0,![2,1,0,3,4]),
  .inr (0,0,![0,2,1,3,4]),
  .inr (4,0,![2,0,3,4,1]),
  .inr (3,0,![2,0,3,4,1]),
  .inr (9,0,![3,4,1,2,0]),
  .inr (9,0,![4,1,2,0,3]),
  .inr (10,0,![0,3,4,1,2]),
  .inr (7,0,![3,4,1,2,0]),
  .inr (11,0,![0,3,4,1,2]),
  .inr (7,0,![2,0,3,4,1]),
  .inr (9,0,![1,2,0,3,4]),
  .inr (7,0,![1,2,0,3,4]),
  .inr (7,0,![4,1,2,0,3]),
  .inr (9,0,![2,0,3,4,1]),
  .inr (8,0,![0,3,4,1,2]),
  .inr (7,0,![0,3,4,1,2]),
  .inr (9,0,![0,3,4,1,2]),
  .inr (5,0,![0,3,2,4,1]),
  .inr (6,0,![3,0,4,1,2]),
  .inr (5,0,![3,0,4,1,2]),
  .inr (6,0,![0,3,2,4,1]),
  .inr (6,0,![3,0,1,2,4]),
  .inr (5,0,![3,0,1,2,4]),
  .inr (5,0,![0,3,1,2,4]),
  .inr (5,0,![3,0,2,4,1]),
  .inr (6,0,![0,3,1,2,4]),
  .inr (5,0,![0,3,4,1,2]),
  .inr (6,0,![0,3,4,1,2]),
  .inr (6,0,![3,0,2,4,1]),
  .inr (10,0,![0,3,1,2,4]),
  .inr (9,0,![2,4,0,3,1]),
  .inr (9,0,![0,3,1,2,4]),
  .inr (7,0,![2,4,0,3,1]),
  .inr (9,0,![4,0,3,1,2]),
  .inr (7,0,![1,2,4,0,3]),
  .inr (9,0,![1,2,4,0,3]),
  .inr (8,0,![0,3,1,2,4]),
  .inr (7,0,![4,0,3,1,2]),
  .inr (7,0,![0,3,1,2,4]),
  .inr (11,0,![0,3,1,2,4]),
  .inr (9,0,![3,1,2,4,0]),
  .inr (7,0,![3,1,2,4,0]),
  .inr (0,0,![0,1,2,3,4]),
  .inr (5,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inr (6,0,![1,0,2,3,4]),
  .inr (5,0,![1,0,2,3,4]),
  .inr (5,0,![0,1,3,4,2]),
  .inr (6,0,![0,1,3,4,2]),
  .inr (6,0,![1,0,4,2,3]),
  .inr (5,0,![1,0,4,2,3]),
  .inr (5,0,![0,1,4,2,3]),
  .inr (6,0,![0,1,4,2,3]),
  .inr (6,0,![1,0,3,4,2]),
  .inr (5,0,![1,0,3,4,2]),
  .inr (9,0,![0,1,3,4,2]),
  .inr (7,0,![4,2,0,1,3]),
  .inr (8,0,![0,1,3,4,2]),
  .inr (7,0,![0,1,3,4,2]),
  .inr (11,0,![0,1,3,4,2]),
  .inr (7,0,![2,0,1,3,4]),
  .inr (9,0,![1,3,4,2,0]),
  .inr (7,0,![1,3,4,2,0]),
  .inr (7,0,![3,4,2,0,1]),
  .inr (9,0,![2,0,1,3,4]),
  .inr (10,0,![0,1,3,4,2]),
  .inr (9,0,![4,2,0,1,3]),
  .inr (9,0,![3,4,2,0,1]),
  .inr (5,0,![4,2,1,3,0]),
  .inr (6,0,![4,2,0,1,3]),
  .inr (5,0,![2,4,0,1,3]),
  .inr (5,0,![4,2,0,1,3]),
  .inr (6,0,![2,4,0,1,3]),
  .inr (6,0,![2,4,1,3,0]),
  .inr (6,0,![4,2,3,0,1]),
  .inr (5,0,![2,4,3,0,1]),
  .inr (5,0,![2,4,1,3,0]),
  .inr (5,0,![4,2,3,0,1]),
  .inr (6,0,![2,4,3,0,1]),
  .inr (6,0,![4,2,1,3,0]),
  .inr (7,0,![3,2,4,0,1]),
  .inr (8,0,![0,1,3,2,4]),
  .inr (7,0,![0,1,3,2,4]),
  .inr (7,0,![2,4,0,1,3]),
  .inr (9,0,![0,1,3,2,4]),
  .inr (9,0,![3,2,4,0,1]),
  .inr (9,0,![2,4,0,1,3]),
  .inr (10,0,![0,1,3,2,4]),
  .inr (9,0,![4,0,1,3,2]),
  .inr (7,0,![1,3,2,4,0]),
  .inr (9,0,![1,3,2,4,0]),
  .inr (7,0,![4,0,1,3,2]),
  .inr (11,0,![0,1,3,2,4]),
  .inr (4,0,![0,1,3,4,2]),
  .inr (3,0,![0,1,3,4,2]),
  .inr (7,0,![4,2,1,0,3]),
  .inr (9,0,![1,0,3,4,2]),
  .inr (7,0,![1,0,3,4,2]),
  .inr (11,0,![0,3,4,2,1]),
  .inr (9,0,![2,1,0,3,4]),
  .inr (9,0,![4,2,1,0,3]),
  .inr (10,0,![0,3,4,2,1]),
  .inr (7,0,![3,4,2,1,0]),
  .inr (7,0,![2,1,0,3,4]),
  .inr (7,0,![0,3,4,2,1]),
  .inr (9,0,![0,3,4,2,1]),
  .inr (9,0,![3,4,2,1,0]),
  .inr (8,0,![0,3,4,2,1]),
  .inr (4,0,![1,0,3,4,2]),
  .inr (3,0,![1,0,3,4,2]),
  .inr (2,0,![1,0,3,2,4]),
  .inr (1,0,![1,0,3,2,4]),
  .inr (2,0,![1,0,3,4,2]),
  .inr (1,0,![1,0,3,4,2]),
  .inr (3,0,![1,0,3,2,4]),
  .inr (4,0,![1,0,3,2,4]),
  .inr (2,0,![0,1,3,2,4]),
  .inr (1,0,![0,1,3,2,4]),
  .inr (2,0,![0,1,3,4,2]),
  .inr (1,0,![0,1,3,4,2]),
  .inr (5,0,![4,2,0,3,1]),
  .inr (5,0,![2,4,1,0,3]),
  .inr (6,0,![4,2,1,0,3]),
  .inr (6,0,![2,4,0,3,1]),
  .inr (5,0,![4,2,3,1,0]),
  .inr (6,0,![2,4,3,1,0]),
  .inr (5,0,![2,4,0,3,1]),
  .inr (6,0,![4,2,3,1,0]),
  .inr (5,0,![2,4,3,1,0]),
  .inr (6,0,![4,2,0,3,1]),
  .inr (6,0,![2,4,1,0,3]),
  .inr (5,0,![4,2,1,0,3]),
  .inr (8,0,![0,3,1,4,2]),
  .inr (7,0,![3,1,4,2,0]),
  .inr (7,0,![2,0,3,1,4]),
  .inr (11,0,![0,3,1,4,2]),
  .inr (7,0,![4,2,0,3,1]),
  .inr (7,0,![0,3,1,4,2]),
  .inr (9,0,![3,1,4,2,0]),
  .inr (9,0,![0,3,1,4,2]),
  .inr (10,0,![0,3,1,4,2]),
  .inr (9,0,![1,4,2,0,3]),
  .inr (7,0,![1,4,2,0,3]),
  .inr (9,0,![4,2,0,3,1]),
  .inr (9,0,![2,0,3,1,4]),
  .inr (5,0,![0,3,1,4,2]),
  .inr (5,0,![3,0,4,2,1]),
  .inr (6,0,![3,0,4,2,1]),
  .inr (6,0,![0,3,2,1,4]),
  .inr (5,0,![3,0,2,1,4]),
  .inr (6,0,![0,3,1,4,2]),
  .inr (5,0,![0,3,2,1,4]),
  .inr (6,0,![3,0,2,1,4]),
  .inr (5,0,![3,0,1,4,2]),
  .inr (6,0,![3,0,1,4,2]),
  .inr (6,0,![0,3,4,2,1]),
  .inr (5,0,![0,3,4,2,1]),
  .inr (7,0,![1,4,0,3,2]),
  .inr (9,0,![0,3,2,1,4]),
  .inr (7,0,![0,3,2,1,4]),
  .inr (9,0,![1,4,0,3,2]),
  .inr (10,0,![0,3,2,1,4]),
  .inr (9,0,![2,1,4,0,3]),
  .inr (9,0,![4,0,3,2,1]),
  .inr (7,0,![2,1,4,0,3]),
  .inr (8,0,![0,3,2,1,4]),
  .inr (7,0,![4,0,3,2,1]),
  .inr (11,0,![0,3,2,1,4]),
  .inr (7,0,![3,2,1,4,0]),
  .inr (9,0,![3,2,1,4,0]),
  .inr (3,0,![0,1,3,2,4]),
  .inr (4,0,![0,1,3,2,4]),
  .inr (7,0,![3,2,4,1,0]),
  .inr (8,0,![0,3,2,4,1]),
  .inr (7,0,![1,0,3,2,4]),
  .inr (9,0,![3,2,4,1,0]),
  .inr (9,0,![0,3,2,4,1]),
  .inr (7,0,![0,3,2,4,1]),
  .inr (7,0,![4,1,0,3,2]),
  .inr (10,0,![0,3,2,4,1]),
  .inr (9,0,![2,4,1,0,3]),
  .inr (9,0,![4,1,0,3,2]),
  .inr (11,0,![0,3,2,4,1]),
  .inr (9,0,![1,0,3,2,4]),
  .inr (7,0,![2,4,1,0,3]),
  .inr (5,0,![1,4,2,0,3]),
  .inr (5,0,![4,1,0,3,2]),
  .inr (6,0,![4,1,0,3,2]),
  .inr (6,0,![4,1,2,0,3]),
  .inr (6,0,![1,4,3,2,0]),
  .inr (5,0,![4,1,3,2,0]),
  .inr (6,0,![1,4,0,3,2]),
  .inr (5,0,![1,4,0,3,2]),
  .inr (6,0,![4,1,3,2,0]),
  .inr (6,0,![1,4,2,0,3]),
  .inr (5,0,![4,1,2,0,3]),
  .inr (5,0,![1,4,3,2,0]),
  .inr (2,0,![2,0,3,1,4]),
  .inr (1,0,![2,0,3,1,4]),
  .inr (2,0,![2,0,3,4,1]),
  .inr (1,0,![2,0,3,4,1]),
  .inr (3,0,![2,0,3,1,4]),
  .inr (4,0,![2,0,3,1,4]),
  .inr (1,0,![2,0,1,3,4]),
  .inr (2,0,![2,0,1,3,4]),
  .inr (2,0,![2,0,1,4,3]),
  .inr (1,0,![2,0,1,4,3]),
  .inr (5,0,![3,4,0,1,2]),
  .inr (6,0,![4,3,0,1,2]),
  .inr (6,0,![3,4,1,2,0]),
  .inr (6,0,![4,3,2,0,1]),
  .inr (5,0,![3,4,2,0,1]),
  .inr (5,0,![4,3,1,2,0]),
  .inr (6,0,![3,4,0,1,2]),
  .inr (5,0,![4,3,0,1,2]),
  .inr (5,0,![3,4,1,2,0]),
  .inr (5,0,![4,3,2,0,1]),
  .inr (6,0,![3,4,2,0,1]),
  .inr (6,0,![4,3,1,2,0]),
  .inr (7,0,![4,3,0,1,2]),
  .inr (7,0,![0,1,2,4,3]),
  .inr (9,0,![0,1,2,4,3]),
  .inr (11,0,![0,1,2,4,3]),
  .inr (7,0,![3,0,1,2,4]),
  .inr (7,0,![1,2,4,3,0]),
  .inr (9,0,![1,2,4,3,0]),
  .inr (8,0,![0,1,2,4,3]),
  .inr (7,0,![2,4,3,0,1]),
  .inr (9,0,![3,0,1,2,4]),
  .inr (9,0,![4,3,0,1,2]),
  .inr (9,0,![2,4,3,0,1]),
  .inr (10,0,![0,1,2,4,3]),
  .inr (3,0,![3,0,1,2,4]),
  .inr (4,0,![3,0,1,2,4]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (2,0,![0,1,2,3,4]),
  .inr (2,0,![0,1,2,4,3]),
  .inr (1,0,![0,1,2,4,3]),
  .inr (6,0,![4,3,1,0,2]),
  .inr (5,0,![3,4,1,0,2]),
  .inr (6,0,![3,4,0,2,1]),
  .inr (5,0,![4,3,0,2,1]),
  .inr (5,0,![4,3,2,1,0]),
  .inr (6,0,![3,4,2,1,0]),
  .inr (5,0,![4,3,1,0,2]),
  .inr (6,0,![3,4,1,0,2]),
  .inr (5,0,![3,4,0,2,1]),
  .inr (6,0,![4,3,0,2,1]),
  .inr (6,0,![4,3,2,1,0]),
  .inr (5,0,![3,4,2,1,0]),
  .inr (1,0,![1,0,2,3,4]),
  .inr (2,0,![1,0,2,3,4]),
  .inr (2,0,![1,0,2,4,3]),
  .inr (1,0,![1,0,2,4,3]),
  .inr (4,0,![1,0,2,4,3]),
  .inr (3,0,![1,0,2,4,3]),
  .inr (0,0,![1,3,0,2,4]),
  .inr (4,0,![0,1,2,4,3]),
  .inr (3,0,![0,1,2,4,3]),
  .inr (7,0,![1,0,2,4,3]),
  .inr (9,0,![1,0,2,4,3]),
  .inr (7,0,![4,3,1,0,2]),
  .inr (11,0,![0,2,4,3,1]),
  .inr (9,0,![3,1,0,2,4]),
  .inr (10,0,![0,2,4,3,1]),
  .inr (9,0,![4,3,1,0,2]),
  .inr (8,0,![0,2,4,3,1]),
  .inr (7,0,![2,4,3,1,0]),
  .inr (9,0,![2,4,3,1,0]),
  .inr (7,0,![3,1,0,2,4]),
  .inr (9,0,![0,2,4,3,1]),
  .inr (7,0,![0,2,4,3,1]),
  .inr (5,0,![2,0,3,1,4]),
  .inr (6,0,![0,2,3,1,4]),
  .inr (6,0,![2,0,4,3,1]),
  .inr (6,0,![2,0,3,1,4]),
  .inr (6,0,![0,2,1,4,3]),
  .inr (5,0,![0,2,1,4,3]),
  .inr (5,0,![0,2,3,1,4]),
  .inr (5,0,![2,0,4,3,1]),
  .inr (5,0,![0,2,4,3,1]),
  .inr (5,0,![2,0,1,4,3]),
  .inr (6,0,![2,0,1,4,3]),
  .inr (6,0,![0,2,4,3,1]),
  .inr (7,0,![4,3,0,2,1]),
  .inr (11,0,![0,2,1,4,3]),
  .inr (7,0,![2,1,4,3,0]),
  .inr (9,0,![0,2,1,4,3]),
  .inr (7,0,![0,2,1,4,3]),
  .inr (8,0,![0,2,1,4,3]),
  .inr (9,0,![2,1,4,3,0]),
  .inr (7,0,![3,0,2,1,4]),
  .inr (9,0,![4,3,0,2,1]),
  .inr (10,0,![0,2,1,4,3]),
  .inr (9,0,![1,4,3,0,2]),
  .inr (9,0,![3,0,2,1,4]),
  .inr (7,0,![1,4,3,0,2]),
  .inr (4,0,![3,0,2,1,4]),
  .inr (3,0,![3,0,2,1,4]),
  .inr (0,0,![0,3,1,2,4]),
  .inr (3,0,![3,0,2,4,1]),
  .inr (4,0,![3,0,2,4,1]),
  .inr (2,0,![3,0,2,1,4]),
  .inr (1,0,![3,0,2,4,1]),
  .inr (1,0,![3,0,2,1,4]),
  .inr (2,0,![3,0,2,4,1]),
  .inr (6,0,![4,1,0,2,3]),
  .inr (5,0,![4,1,0,2,3]),
  .inr (5,0,![4,1,2,3,0]),
  .inr (5,0,![1,4,3,0,2]),
  .inr (5,0,![1,4,0,2,3]),
  .inr (6,0,![1,4,0,2,3]),
  .inr (6,0,![1,4,2,3,0]),
  .inr (6,0,![4,1,3,0,2]),
  .inr (5,0,![4,1,3,0,2]),
  .inr (5,0,![1,4,2,3,0]),
  .inr (6,0,![4,1,2,3,0]),
  .inr (6,0,![1,4,3,0,2]),
  .inr (7,0,![0,2,3,1,4]),
  .inr (9,0,![0,2,3,1,4]),
  .inr (7,0,![3,1,4,0,2]),
  .inr (9,0,![4,0,2,3,1]),
  .inr (8,0,![0,2,3,1,4]),
  .inr (7,0,![1,4,0,2,3]),
  .inr (9,0,![3,1,4,0,2]),
  .inr (10,0,![0,2,3,1,4]),
  .inr (9,0,![1,4,0,2,3]),
  .inr (7,0,![2,3,1,4,0]),
  .inr (9,0,![2,3,1,4,0]),
  .inr (7,0,![4,0,2,3,1]),
  .inr (11,0,![0,2,3,1,4]),
  .inr (0,0,![0,1,2,4,3]),
  .inr (5,0,![1,0,3,2,4]),
  .inr (6,0,![1,0,3,2,4]),
  .inr (6,0,![0,1,3,2,4]),
  .inr (5,0,![0,1,3,2,4]),
  .inr (5,0,![1,0,4,3,2]),
  .inr (6,0,![1,0,4,3,2]),
  .inr (6,0,![0,1,2,4,3]),
  .inr (5,0,![0,1,2,4,3]),
  .inr (5,0,![1,0,2,4,3]),
  .inr (6,0,![1,0,2,4,3]),
  .inr (6,0,![0,1,4,3,2]),
  .inr (5,0,![0,1,4,3,2]),
  .inr (7,0,![2,0,1,4,3]),
  .inr (11,0,![0,1,4,3,2]),
  .inr (7,0,![1,4,3,2,0]),
  .inr (9,0,![1,4,3,2,0]),
  .inr (9,0,![2,0,1,4,3]),
  .inr (9,0,![3,2,0,1,4]),
  .inr (10,0,![0,1,4,3,2]),
  .inr (7,0,![4,3,2,0,1]),
  .inr (9,0,![4,3,2,0,1]),
  .inr (7,0,![3,2,0,1,4]),
  .inr (9,0,![0,1,4,3,2]),
  .inr (7,0,![0,1,4,3,2]),
  .inr (8,0,![0,1,4,3,2]),
  .inr (4,0,![2,0,1,4,3]),
  .inr (3,0,![2,0,1,4,3]),
  .inr (0,0,![2,3,0,1,4]),
  .inr (4,0,![0,1,4,3,2]),
  .inr (3,0,![0,1,4,3,2]),
  .inr (11,0,![0,4,3,2,1]),
  .inr (9,0,![2,1,0,4,3]),
  .inr (10,0,![0,4,3,2,1]),
  .inr (9,0,![3,2,1,0,4]),
  .inr (7,0,![2,1,0,4,3]),
  .inr (9,0,![0,4,3,2,1]),
  .inr (7,0,![0,4,3,2,1]),
  .inr (7,0,![4,3,2,1,0]),
  .inr (9,0,![4,3,2,1,0]),
  .inr (8,0,![0,4,3,2,1]),
  .inr (9,0,![1,0,4,3,2]),
  .inr (7,0,![3,2,1,0,4]),
  .inr (7,0,![1,0,4,3,2]),
  .inr (4,0,![1,0,4,3,2]),
  .inr (3,0,![1,0,4,3,2]),
  .inr (0,0,![1,2,0,4,3]),
  .inr (0,0,![0,2,1,4,3]),
  .inr (4,0,![2,0,4,3,1]),
  .inr (3,0,![2,0,4,3,1]),
  .inr (11,0,![0,4,3,1,2]),
  .inr (7,0,![4,3,1,2,0]),
  .inr (7,0,![2,0,4,3,1]),
  .inr (9,0,![1,2,0,4,3]),
  .inr (9,0,![2,0,4,3,1]),
  .inr (7,0,![3,1,2,0,4]),
  .inr (7,0,![1,2,0,4,3]),
  .inr (9,0,![0,4,3,1,2]),
  .inr (7,0,![0,4,3,1,2]),
  .inr (8,0,![0,4,3,1,2]),
  .inr (9,0,![4,3,1,2,0]),
  .inr (10,0,![0,4,3,1,2]),
  .inr (9,0,![3,1,2,0,4]),
  .inr (5,0,![2,1,3,0,4]),
  .inr (6,0,![1,2,3,0,4]),
  .inr (6,0,![2,1,4,3,0]),
  .inr (6,0,![2,1,3,0,4]),
  .inr (5,0,![1,2,3,0,4]),
  .inr (5,0,![2,1,4,3,0]),
  .inr (6,0,![1,2,0,4,3]),
  .inr (5,0,![2,1,0,4,3]),
  .inr (5,0,![1,2,0,4,3]),
  .inr (6,0,![2,1,0,4,3]),
  .inr (5,0,![1,2,4,3,0]),
  .inr (6,0,![1,2,4,3,0]),
  .inr (2,0,![3,0,4,2,1]),
  .inr (1,0,![3,0,4,2,1]),
  .inr (1,0,![3,0,4,1,2]),
  .inr (2,0,![3,0,4,1,2]),
  .inr (0,0,![2,3,0,4,1]),
  .inr (4,0,![3,0,4,1,2]),
  .inr (3,0,![3,0,4,1,2]),
  .inr (7,0,![1,2,3,0,4]),
  .inr (9,0,![1,2,3,0,4]),
  .inr (8,0,![0,4,1,2,3]),
  .inr (7,0,![0,4,1,2,3]),
  .inr (7,0,![3,0,4,1,2]),
  .inr (9,0,![4,1,2,3,0]),
  .inr (7,0,![4,1,2,3,0]),
  .inr (11,0,![0,4,1,2,3]),
  .inr (9,0,![3,0,4,1,2]),
  .inr (10,0,![0,4,1,2,3]),
  .inr (9,0,![2,3,0,4,1]),
  .inr (9,0,![0,4,1,2,3]),
  .inr (7,0,![2,3,0,4,1]),
  .inr (6,0,![4,0,1,2,3]),
  .inr (5,0,![4,0,1,2,3]),
  .inr (5,0,![0,4,1,2,3]),
  .inr (6,0,![0,4,1,2,3]),
  .inr (5,0,![4,0,2,3,1]),
  .inr (6,0,![4,0,2,3,1]),
  .inr (5,0,![0,4,3,1,2]),
  .inr (6,0,![0,4,3,1,2]),
  .inr (6,0,![0,4,2,3,1]),
  .inr (5,0,![0,4,2,3,1]),
  .inr (6,0,![4,0,3,1,2]),
  .inr (5,0,![4,0,3,1,2]),
  .inr (2,0,![3,0,1,2,4]),
  .inr (1,0,![3,0,1,2,4]),
  .inr (1,0,![3,0,1,4,2]),
  .inr (2,0,![3,0,1,4,2]),
  .inr (4,0,![3,0,1,4,2]),
  .inr (3,0,![3,0,1,4,2]),
  .inr (10,0,![0,1,4,2,3]),
  .inr (9,0,![2,3,0,1,4]),
  .inr (9,0,![3,0,1,4,2]),
  .inr (9,0,![1,4,2,3,0]),
  .inr (7,0,![1,4,2,3,0]),
  .inr (7,0,![3,0,1,4,2]),
  .inr (11,0,![0,1,4,2,3]),
  .inr (9,0,![4,2,3,0,1]),
  .inr (7,0,![4,2,3,0,1]),
  .inr (7,0,![0,1,4,2,3]),
  .inr (8,0,![0,1,4,2,3]),
  .inr (9,0,![0,1,4,2,3]),
  .inr (7,0,![2,3,0,1,4]),
  .inr (6,0,![3,2,4,0,1]),
  .inr (5,0,![2,3,4,0,1]),
  .inr (5,0,![3,2,4,0,1]),
  .inr (6,0,![2,3,4,0,1]),
  .inr (5,0,![2,3,1,4,0]),
  .inr (6,0,![3,2,1,4,0]),
  .inr (6,0,![2,3,1,4,0]),
  .inr (5,0,![3,2,1,4,0]),
  .inr (5,0,![2,3,0,1,4]),
  .inr (6,0,![3,2,0,1,4]),
  .inr (6,0,![2,3,0,1,4]),
  .inr (5,0,![3,2,0,1,4]),
  .inr (0,0,![0,3,1,4,2]),
  .inr (4,0,![3,0,4,2,1]),
  .inr (3,0,![3,0,4,2,1]),
  .inr (0,0,![1,3,0,4,2]),
  .inr (4,0,![1,0,4,2,3]),
  .inr (3,0,![1,0,4,2,3]),
  .inr (2,0,![1,0,4,3,2]),
  .inr (1,0,![1,0,4,3,2]),
  .inr (1,0,![1,0,4,2,3]),
  .inr (2,0,![1,0,4,2,3]),
  .inr (4,0,![0,1,4,2,3]),
  .inr (3,0,![0,1,4,2,3]),
  .inr (7,0,![0,4,2,3,1]),
  .inr (9,0,![0,4,2,3,1]),
  .inr (7,0,![3,1,0,4,2]),
  .inr (9,0,![2,3,1,0,4]),
  .inr (10,0,![0,4,2,3,1]),
  .inr (9,0,![3,1,0,4,2]),
  .inr (11,0,![0,4,2,3,1]),
  .inr (7,0,![2,3,1,0,4]),
  .inr (9,0,![1,0,4,2,3]),
  .inr (9,0,![4,2,3,1,0]),
  .inr (7,0,![4,2,3,1,0]),
  .inr (8,0,![0,4,2,3,1]),
  .inr (7,0,![1,0,4,2,3]),
  .inr (5,0,![3,1,4,2,0]),
  .inr (5,0,![1,3,0,4,2]),
  .inr (6,0,![3,1,4,2,0]),
  .inr (6,0,![1,3,2,0,4]),
  .inr (5,0,![1,3,4,2,0]),
  .inr (5,0,![3,1,2,0,4]),
  .inr (5,0,![1,3,2,0,4]),
  .inr (6,0,![1,3,0,4,2]),
  .inr (5,0,![3,1,0,4,2]),
  .inr (6,0,![3,1,0,4,2]),
  .inr (6,0,![3,1,2,0,4]),
  .inr (6,0,![1,3,4,2,0]),
  .inr (7,0,![2,1,3,0,4]),
  .inr (8,0,![0,4,2,1,3]),
  .inr (7,0,![3,0,4,2,1]),
  .inr (11,0,![0,4,2,1,3]),
  .inr (7,0,![4,2,1,3,0]),
  .inr (9,0,![4,2,1,3,0]),
  .inr (9,0,![3,0,4,2,1]),
  .inr (7,0,![1,3,0,4,2]),
  .inr (9,0,![0,4,2,1,3]),
  .inr (7,0,![0,4,2,1,3]),
  .inr (9,0,![1,3,0,4,2]),
  .inr (10,0,![0,4,2,1,3]),
  .inr (9,0,![2,1,3,0,4]),
  .inr (5,0,![0,4,2,1,3]),
  .inr (5,0,![4,0,1,3,2]),
  .inr (6,0,![4,0,1,3,2]),
  .inr (6,0,![4,0,2,1,3]),
  .inr (6,0,![0,4,3,2,1]),
  .inr (5,0,![0,4,3,2,1]),
  .inr (6,0,![0,4,1,3,2]),
  .inr (5,0,![0,4,1,3,2]),
  .inr (5,0,![4,0,3,2,1]),
  .inr (6,0,![4,0,3,2,1]),
  .inr (6,0,![0,4,2,1,3]),
  .inr (5,0,![4,0,2,1,3]),
  .inr (2,0,![0,1,4,3,2]),
  .inr (1,0,![0,1,4,3,2]),
  .inr (1,0,![0,1,4,2,3]),
  .inr (2,0,![0,1,4,2,3]),
  .inr (5,0,![3,2,4,1,0]),
  .inr (6,0,![2,3,4,1,0]),
  .inr (6,0,![3,2,4,1,0]),
  .inr (5,0,![2,3,4,1,0]),
  .inr (5,0,![2,3,0,4,1]),
  .inr (6,0,![3,2,0,4,1]),
  .inr (5,0,![3,2,1,0,4]),
  .inr (6,0,![2,3,1,0,4]),
  .inr (6,0,![2,3,0,4,1]),
  .inr (5,0,![3,2,0,4,1]),
  .inr (6,0,![3,2,1,0,4]),
  .inr (5,0,![2,3,1,0,4]),
  .inr (7,0,![0,4,1,3,2]),
  .inr (9,0,![1,3,2,0,4]),
  .inr (7,0,![1,3,2,0,4]),
  .inr (9,0,![0,4,1,3,2]),
  .inr (10,0,![0,4,1,3,2]),
  .inr (9,0,![2,0,4,1,3]),
  .inr (9,0,![3,2,0,4,1]),
  .inr (8,0,![0,4,1,3,2]),
  .inr (9,0,![4,1,3,2,0]),
  .inr (7,0,![2,0,4,1,3]),
  .inr (7,0,![4,1,3,2,0]),
  .inr (11,0,![0,4,1,3,2]),
  .inr (7,0,![3,2,0,4,1]),
  .inr (4,0,![2,0,4,1,3]),
  .inr (3,0,![2,0,4,1,3]),
  .inr (2,0,![2,0,4,3,1]),
  .inr (1,0,![2,0,4,3,1]),
  .inr (1,0,![2,0,4,1,3]),
  .inr (2,0,![2,0,4,1,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb000valid : sweep orb000 reps1 (extensions orb000 pool) orb000data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb000step : advance orb000 reps1 :=
  step pool_mem (by simp [orb000]) (by decide +kernel) orb000valid

end Tail5.Orb

namespace Tail5.Orb

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb100 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb100data : List Witness := [
  .inr (3,0,![0,1,2,3,4]),
  .inr (3,1,![0,1,4,3,2]),
  .inr (3,0,![1,0,2,3,4]),
  .inr (8,0,![0,1,2,3,4]),
  .inr (8,1,![1,0,2,4,3]),
  .inr (3,1,![1,0,4,3,2]),
  .inr (10,0,![0,1,2,3,4]),
  .inr (9,0,![0,1,2,3,4]),
  .inr (11,0,![0,1,2,3,4]),
  .inr (10,1,![1,0,2,4,3]),
  .inr (12,0,![0,1,2,3,4]),
  .inr (13,0,![0,1,2,3,4]),
  .inr (5,1,![0,1,2,4,3]),
  .inr (4,1,![0,1,2,4,3]),
  .inr (3,0,![0,1,3,4,2]),
  .inr (0,1,![0,1,2,4,3]),
  .inr (5,1,![1,0,2,4,3]),
  .inr (4,1,![1,0,2,4,3]),
  .inr (0,1,![1,0,2,4,3]),
  .inr (3,0,![1,0,3,4,2]),
  .inr (8,0,![1,0,2,3,4]),
  .inr (8,1,![0,1,2,4,3]),
  .inr (12,0,![1,0,2,3,4]),
  .inr (13,0,![1,0,2,3,4]),
  .inr (10,0,![1,0,2,3,4]),
  .inr (9,0,![1,0,2,3,4]),
  .inr (11,0,![1,0,2,3,4]),
  .inr (10,1,![0,1,2,4,3]),
  .inr (3,1,![0,1,2,4,3]),
  .inr (5,0,![0,1,3,4,2]),
  .inr (4,0,![0,1,3,4,2]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (7,0,![0,1,3,4,2]),
  .inr (6,0,![0,1,3,4,2]),
  .inr (7,1,![0,1,2,4,3]),
  .inr (6,1,![0,1,2,4,3]),
  .inr (3,1,![1,0,2,4,3]),
  .inr (0,0,![1,0,3,4,2]),
  .inr (0,0,![0,1,3,4,2]),
  .inr (5,0,![1,0,3,4,2]),
  .inr (4,0,![1,0,3,4,2]),
  .inr (8,1,![1,0,3,2,4]),
  .inr (10,1,![1,0,3,2,4]),
  .inr (11,0,![0,1,3,4,2]),
  .inr (9,0,![0,1,3,4,2]),
  .inr (10,0,![0,1,3,4,2]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (7,0,![1,0,3,4,2]),
  .inr (6,0,![1,0,3,4,2]),
  .inr (7,1,![1,0,2,4,3]),
  .inr (6,1,![1,0,2,4,3]),
  .inr (13,0,![0,1,3,4,2]),
  .inr (12,0,![0,1,3,4,2]),
  .inr (8,0,![0,1,3,4,2]),
  .inr (4,0,![0,1,2,3,4]),
  .inr (5,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inr (6,1,![0,1,4,3,2]),
  .inr (7,1,![0,1,4,3,2]),
  .inr (7,0,![0,1,2,3,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,-1),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inr (4,1,![0,1,4,3,2]),
  .inr (5,1,![0,1,4,3,2]),
  .inr (0,0,![0,1,2,3,4]),
  .inr (5,0,![1,0,2,3,4]),
  .inr (4,0,![1,0,2,3,4]),
  .inr (0,0,![1,0,2,3,4]),
  .inr (0,1,![1,0,4,3,2]),
  .inr (6,0,![1,0,2,3,4]),
  .inr (6,1,![1,0,4,3,2]),
  .inr (7,0,![1,0,2,3,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,-1),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inr (7,1,![1,0,4,3,2]),
  .inr (12,0,![1,0,4,2,3]),
  .inr (13,0,![1,0,4,2,3]),
  .inr (9,0,![1,0,4,2,3]),
  .inr (10,1,![0,1,4,3,2]),
  .inr (10,0,![1,0,4,2,3]),
  .inr (11,0,![1,0,4,2,3]),
  .inr (0,1,![0,1,4,3,2]),
  .inr (4,1,![1,0,4,3,2]),
  .inr (5,1,![1,0,4,3,2]),
  .inr (8,0,![1,0,4,2,3]),
  .inr (8,1,![0,1,4,3,2]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (2,0,![0,1,2,3,4]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (1,0,![1,0,2,3,4]),
  .inr (2,0,![1,0,2,3,4]),
  .inr (2,0,![0,1,3,4,2]),
  .inr (1,0,![0,1,3,4,2]),
  .inr (1,0,![1,0,4,2,3]),
  .inr (2,0,![1,0,4,2,3]),
  .inr (2,0,![0,1,4,2,3]),
  .inr (1,0,![0,1,4,2,3]),
  .inr (1,0,![1,0,3,4,2]),
  .inr (2,0,![1,0,3,4,2]),
  .inr (7,1,![0,1,3,2,4]),
  .inr (6,1,![0,1,3,2,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,-1)]),
  .inr (6,0,![0,1,4,2,3]),
  .inr (7,0,![0,1,4,2,3]),
  .inr (5,1,![0,1,3,2,4]),
  .inr (4,1,![0,1,3,2,4]),
  .inr (3,0,![0,1,4,2,3]),
  .inr (6,1,![1,0,3,2,4]),
  .inr (7,1,![1,0,3,2,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,-1)]),
  .inr (7,0,![1,0,4,2,3]),
  .inr (6,0,![1,0,4,2,3]),
  .inr (0,1,![1,0,3,2,4]),
  .inr (0,1,![0,1,3,2,4]),
  .inr (5,1,![1,0,3,2,4]),
  .inr (4,1,![1,0,3,2,4]),
  .inr (9,0,![0,1,4,2,3]),
  .inr (10,1,![1,0,4,3,2]),
  .inr (11,0,![0,1,4,2,3]),
  .inr (10,0,![0,1,4,2,3]),
  .inr (12,0,![0,1,4,2,3]),
  .inr (13,0,![0,1,4,2,3]),
  .inr (8,0,![0,1,4,2,3]),
  .inr (3,0,![1,0,4,2,3]),
  .inr (8,1,![1,0,4,3,2]),
  .inr (3,1,![0,1,3,2,4]),
  .inr (4,0,![0,1,4,2,3]),
  .inr (5,0,![0,1,4,2,3]),
  .inr (0,0,![1,0,4,2,3]),
  .inr (3,1,![1,0,3,2,4]),
  .inr (8,1,![0,1,3,2,4]),
  .inr (13,0,![1,0,3,4,2]),
  .inr (12,0,![1,0,3,4,2]),
  .inr (0,0,![0,1,4,2,3]),
  .inr (4,0,![1,0,4,2,3]),
  .inr (5,0,![1,0,4,2,3]),
  .inr (10,1,![0,1,3,2,4]),
  .inr (11,0,![1,0,3,4,2]),
  .inr (9,0,![1,0,3,4,2]),
  .inr (10,0,![1,0,3,4,2]),
  .inr (8,0,![1,0,3,4,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb100valid : sweep orb100 reps2 (extensions orb100 pool) orb100data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb100step : advance orb100 reps2 :=
  step pool_mem (by simp [orb100]) (by decide +kernel) orb100valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb101 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb101data : List Witness := [
  .inr (0,0,![0,4,3,1,2]),
  .inr (14,0,![4,3,1,2,0]),
  .inr (14,1,![3,4,2,1,0]),
  .inr (15,0,![0,2,1,4,3]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inr (14,0,![0,1,2,3,4]),
  .inr (0,0,![0,2,1,3,4]),
  .inr (14,1,![0,4,3,2,1]),
  .inr (14,1,![0,2,1,4,3]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inr (15,0,![0,1,2,3,4]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (14,0,![1,2,4,3,0]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,1,[(1,1,1),(2,0,1),(2,3,1)]),
  .inr (15,0,![0,3,4,1,2]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inr (14,1,![2,1,3,4,0]),
  .inr (15,1,![0,4,3,2,1]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inr (14,0,![0,3,4,1,2]),
  .inr (14,1,![0,1,2,3,4]),
  .inr (14,0,![0,2,1,4,3]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inr (15,1,![0,1,2,3,4]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (0,0,![0,1,2,4,3]),
  .inr (14,1,![4,3,1,2,0]),
  .inr (14,1,![1,2,4,3,0]),
  .inr (14,0,![3,4,2,1,0]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (15,1,![0,2,1,4,3]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,2,[(1,1,1),(1,2,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inr (0,0,![0,3,4,2,1]),
  .inr (14,0,![0,4,3,2,1]),
  .inr (15,0,![0,4,3,2,1]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(1,2,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inr (14,1,![0,3,4,1,2]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,1,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inr (15,1,![0,3,4,1,2]),
  .inr (14,0,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb101valid : sweep orb101 reps2 (extensions orb101 pool) orb101data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb101step : advance orb101 reps2 :=
  step pool_mem (by simp [orb101]) (by decide +kernel) orb101valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb102 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb102data : List Witness := [
  .inr (20,0,![0,1,2,3,4]),
  .inr (20,1,![0,1,2,4,3]),
  .inr (19,0,![0,2,1,4,3]),
  .inr (8,1,![2,3,1,4,0]),
  .inr (16,1,![0,1,2,4,3]),
  .inr (18,0,![0,2,1,4,3]),
  .inr (17,0,![0,2,1,4,3]),
  .inl (0,0,4,3,[(1,1,1),(1,2,3),(1,3,2),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (23,0,![0,2,1,4,3]),
  .inr (22,0,![0,2,1,4,3]),
  .inr (23,1,![0,1,2,4,3]),
  .inl (0,0,4,3,[(1,1,-1),(1,3,1),(2,0,3),(2,1,1),(2,2,2)]),
  .inr (22,1,![0,1,2,4,3]),
  .inr (21,1,![0,1,2,4,3]),
  .inr (21,0,![0,2,1,4,3]),
  .inr (16,0,![0,1,2,3,4]),
  .inr (18,1,![0,2,1,3,4]),
  .inr (17,1,![0,2,1,3,4]),
  .inr (8,0,![2,4,1,3,0]),
  .inr (8,0,![4,1,3,2,0]),
  .inr (20,1,![0,4,3,2,1]),
  .inr (8,1,![3,1,4,2,0]),
  .inr (18,0,![0,3,4,2,1]),
  .inr (17,0,![0,3,4,2,1]),
  .inr (16,1,![0,4,3,2,1]),
  .inr (19,1,![0,2,1,3,4]),
  .inr (21,1,![0,2,1,3,4]),
  .inr (21,0,![0,1,2,3,4]),
  .inr (23,1,![0,2,1,3,4]),
  .inr (22,1,![0,2,1,3,4]),
  .inl (0,0,3,3,[(1,1,-1),(1,2,-2),(1,3,-1),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (22,0,![0,1,2,3,4]),
  .inr (23,0,![0,1,2,3,4]),
  .inl (0,0,3,3,[(1,1,1),(1,2,-1),(1,3,-2),(2,0,3),(2,1,1),(2,2,2)]),
  .inr (20,0,![0,3,4,2,1]),
  .inr (16,0,![0,3,4,2,1]),
  .inr (17,1,![0,4,3,2,1]),
  .inr (18,1,![0,4,3,2,1]),
  .inr (19,1,![0,4,3,2,1]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-1),(1,3,1),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,2,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,-1),(2,3,1)]),
  .inr (23,1,![0,4,3,2,1]),
  .inr (22,1,![0,4,3,2,1]),
  .inl (0,0,2,3,[(1,1,1),(1,2,-1),(1,3,2),(2,0,1),(2,1,-2),(2,2,-2),(2,3,-1)]),
  .inr (22,0,![0,3,4,2,1]),
  .inr (23,0,![0,3,4,2,1]),
  .inr (21,1,![0,4,3,2,1]),
  .inr (21,0,![0,3,4,2,1]),
  .inr (19,0,![0,3,4,2,1]),
  .inr (8,1,![1,4,2,3,0]),
  .inr (8,0,![1,3,2,4,0]),
  .inr (19,1,![0,1,2,4,3]),
  .inr (20,0,![0,2,1,4,3]),
  .inr (17,1,![0,1,2,4,3]),
  .inr (18,1,![0,1,2,4,3]),
  .inr (16,0,![0,2,1,4,3]),
  .inr (18,0,![0,1,2,3,4]),
  .inr (17,0,![0,1,2,3,4]),
  .inr (16,1,![0,2,1,3,4]),
  .inr (20,1,![0,2,1,3,4]),
  .inr (8,1,![4,2,3,1,0]),
  .inr (20,0,![0,4,3,1,2]),
  .inr (8,0,![3,2,4,1,0]),
  .inr (19,1,![0,3,4,1,2]),
  .inr (19,0,![0,1,2,3,4]),
  .inr (20,1,![0,3,4,1,2]),
  .inr (19,0,![0,4,3,1,2]),
  .inr (16,1,![0,3,4,1,2]),
  .inr (17,0,![0,4,3,1,2]),
  .inr (18,0,![0,4,3,1,2]),
  .inr (21,0,![0,4,3,1,2]),
  .inr (21,1,![0,3,4,1,2]),
  .inr (23,1,![0,3,4,1,2]),
  .inr (22,0,![0,4,3,1,2]),
  .inl (0,0,1,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,-2),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-1),(2,2,-1),(2,3,1)]),
  .inr (23,0,![0,4,3,1,2]),
  .inr (22,1,![0,3,4,1,2]),
  .inr (18,1,![0,3,4,1,2]),
  .inr (17,1,![0,3,4,1,2]),
  .inr (16,0,![0,4,3,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb102valid : sweep orb102 reps2 (extensions orb102 pool) orb102data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb102step : advance orb102 reps2 :=
  step pool_mem (by simp [orb102]) (by decide +kernel) orb102valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb103 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb103data : List Witness := [
  .inr (4,2,![3,4,2,0,1]),
  .inr (17,2,![4,3,1,2,0]),
  .inr (29,0,![0,2,3,4,1]),
  .inr (29,1,![0,1,4,3,2]),
  .inr (4,2,![4,3,1,0,2]),
  .inr (26,0,![0,2,3,4,1]),
  .inr (28,0,![0,2,3,4,1]),
  .inr (27,0,![0,2,3,4,1]),
  .inr (25,1,![0,4,3,2,1]),
  .inr (20,1,![3,2,1,4,0]),
  .inr (26,1,![0,2,1,4,3]),
  .inr (4,2,![4,1,3,0,2]),
  .inr (20,1,![1,4,3,2,0]),
  .inr (20,0,![4,1,2,3,0]),
  .inr (4,2,![1,4,2,0,3]),
  .inr (26,0,![0,3,4,1,2]),
  .inr (4,2,![3,2,4,0,1]),
  .inr (26,0,![0,1,2,3,4]),
  .inr (27,0,![0,1,2,3,4]),
  .inr (28,0,![0,1,2,3,4]),
  .inl (0,0,4,3,[(1,1,1),(1,2,2),(1,3,3),(2,0,3),(2,1,2),(2,3,1)]),
  .inr (24,1,![0,4,3,2,1]),
  .inr (25,0,![0,3,4,1,2]),
  .inr (17,2,![1,4,2,3,0]),
  .inr (29,0,![0,3,4,1,2]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,1),(2,1,3),(2,2,-1),(2,3,1)]),
  .inr (27,0,![0,3,4,1,2]),
  .inr (28,0,![0,3,4,1,2]),
  .inl (0,0,2,3,[(1,1,1),(1,2,-2),(1,3,-1),(2,0,3),(2,1,1),(2,3,2)]),
  .inr (24,1,![0,2,1,4,3]),
  .inr (24,0,![0,3,4,1,2]),
  .inl (0,0,3,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inr (27,1,![0,2,1,4,3]),
  .inr (28,1,![0,2,1,4,3]),
  .inr (29,1,![0,2,1,4,3]),
  .inr (17,2,![4,1,3,2,0]),
  .inr (25,1,![0,2,1,4,3]),
  .inr (20,0,![2,3,4,1,0]),
  .inr (25,0,![0,1,2,3,4]),
  .inr (17,2,![3,4,2,1,0]),
  .inr (25,1,![0,1,4,3,2]),
  .inr (24,1,![0,1,4,3,2]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inl (0,0,2,3,[(1,1,-1),(1,2,-1),(1,3,-2),(2,0,3),(2,1,2),(2,3,1)]),
  .inr (24,0,![0,2,3,4,1]),
  .inr (27,1,![0,1,4,3,2]),
  .inr (28,1,![0,1,4,3,2]),
  .inr (26,1,![0,1,4,3,2]),
  .inr (20,1,![4,3,2,1,0]),
  .inr (20,0,![3,4,1,2,0]),
  .inr (25,0,![0,2,3,4,1]),
  .inr (24,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(1,2,-1),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(2,3,-2)]),
  .inr (28,1,![0,4,3,2,1]),
  .inr (27,1,![0,4,3,2,1]),
  .inr (26,1,![0,4,3,2,1]),
  .inr (4,2,![2,3,1,0,4]),
  .inl (0,1,2,5,[(1,1,1),(1,2,-1),(1,3,-2),(2,1,2),(2,2,-2),(2,3,1)]),
  .inr (27,1,![0,3,2,1,4]),
  .inr (28,1,![0,3,2,1,4]),
  .inr (26,1,![0,3,2,1,4]),
  .inr (4,2,![1,2,4,0,3]),
  .inr (29,0,![0,4,1,2,3]),
  .inr (29,1,![0,3,2,1,4]),
  .inr (17,2,![1,2,4,3,0]),
  .inr (4,2,![2,1,3,0,4]),
  .inr (17,2,![3,2,4,1,0]),
  .inr (29,0,![0,1,2,3,4]),
  .inr (29,1,![0,4,3,2,1]),
  .inr (17,2,![2,3,1,4,0]),
  .inr (25,1,![0,3,2,1,4]),
  .inr (20,1,![2,1,4,3,0]),
  .inr (20,0,![1,2,3,4,0]),
  .inr (26,0,![0,4,1,2,3]),
  .inr (27,0,![0,4,1,2,3]),
  .inr (28,0,![0,4,1,2,3]),
  .inl (0,0,3,3,[(1,1,1),(1,2,2),(1,3,-1),(2,0,1),(2,1,-2),(2,2,-1),(2,3,-2)]),
  .inr (24,1,![0,3,2,1,4]),
  .inr (24,0,![0,4,1,2,3]),
  .inl (0,0,4,3,[(1,1,-1),(1,2,1),(2,0,3),(2,1,1),(2,3,2)]),
  .inr (25,0,![0,4,1,2,3]),
  .inr (17,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb103valid : sweep orb103 reps2 (extensions orb103 pool) orb103data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb103step : advance orb103 reps2 :=
  step pool_mem (by simp [orb103]) (by decide +kernel) orb103valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb104 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb104data : List Witness := [
  .inr (5,2,![3,4,2,0,1]),
  .inr (20,2,![2,0,1,3,4]),
  .inr (18,2,![4,3,1,2,0]),
  .inr (34,0,![0,2,3,4,1]),
  .inr (34,1,![0,1,4,3,2]),
  .inr (5,2,![4,3,1,0,2]),
  .inr (26,2,![4,2,1,0,3]),
  .inr (32,0,![0,2,3,4,1]),
  .inr (33,0,![0,2,3,4,1]),
  .inr (20,2,![4,0,1,3,2]),
  .inr (31,1,![0,4,3,2,1]),
  .inr (26,2,![4,2,3,0,1]),
  .inr (5,2,![4,1,3,0,2]),
  .inr (5,2,![1,4,2,0,3]),
  .inr (26,2,![1,3,2,0,4]),
  .inr (5,2,![3,2,4,0,1]),
  .inr (26,2,![3,1,4,0,2]),
  .inr (32,0,![0,1,2,3,4]),
  .inr (33,0,![0,1,2,3,4]),
  .inr (30,1,![0,4,3,2,1]),
  .inl (0,1,4,3,[(1,1,3),(1,2,1),(1,3,2),(2,2,1),(2,3,-1)]),
  .inr (31,0,![0,3,4,1,2]),
  .inr (20,2,![3,0,2,4,1]),
  .inr (18,2,![1,4,2,3,0]),
  .inr (34,0,![0,3,4,1,2]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-2),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inr (33,0,![0,3,4,1,2]),
  .inr (32,0,![0,3,4,1,2]),
  .inr (30,1,![0,2,1,4,3]),
  .inl (0,1,4,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,1),(2,1,2),(2,2,1),(2,3,1)]),
  .inl (0,1,4,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,1),(2,1,2),(2,2,1),(2,3,1)]),
  .inr (30,0,![0,3,4,1,2]),
  .inr (33,1,![0,2,1,4,3]),
  .inr (32,1,![0,2,1,4,3]),
  .inr (34,1,![0,2,1,4,3]),
  .inr (18,2,![4,1,3,2,0]),
  .inr (20,2,![2,0,3,1,4]),
  .inr (31,1,![0,2,1,4,3]),
  .inr (31,0,![0,1,2,3,4]),
  .inr (20,2,![1,0,4,2,3]),
  .inr (18,2,![3,4,2,1,0]),
  .inr (20,2,![1,0,2,4,3]),
  .inr (31,1,![0,1,4,3,2]),
  .inr (30,1,![0,1,4,3,2]),
  .inl (0,1,2,3,[(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inl (0,1,2,3,[(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inr (30,0,![0,2,3,4,1]),
  .inr (33,1,![0,1,4,3,2]),
  .inr (32,1,![0,1,4,3,2]),
  .inr (26,2,![3,1,2,0,4]),
  .inr (31,0,![0,2,3,4,1]),
  .inl (0,1,4,3,[(1,1,3),(1,2,1),(1,3,2),(2,2,1),(2,3,-1)]),
  .inr (30,0,![0,1,2,3,4]),
  .inr (32,1,![0,4,3,2,1]),
  .inr (33,1,![0,4,3,2,1]),
  .inr (26,2,![2,4,1,0,3]),
  .inr (5,2,![2,3,1,0,4]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,1),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inr (33,1,![0,3,2,1,4]),
  .inr (32,1,![0,3,2,1,4]),
  .inr (26,2,![1,3,4,0,2]),
  .inr (5,2,![1,2,4,0,3]),
  .inr (34,0,![0,4,1,2,3]),
  .inr (34,1,![0,3,2,1,4]),
  .inr (18,2,![1,2,4,3,0]),
  .inr (20,2,![3,0,4,2,1]),
  .inr (5,2,![2,1,3,0,4]),
  .inr (18,2,![3,2,4,1,0]),
  .inr (34,0,![0,1,2,3,4]),
  .inr (34,1,![0,4,3,2,1]),
  .inr (18,2,![2,3,1,4,0]),
  .inr (31,1,![0,3,2,1,4]),
  .inr (26,2,![2,4,3,0,1]),
  .inr (32,0,![0,4,1,2,3]),
  .inr (33,0,![0,4,1,2,3]),
  .inr (30,1,![0,3,2,1,4]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inr (30,0,![0,4,1,2,3]),
  .inr (31,0,![0,4,1,2,3]),
  .inr (20,2,![4,0,3,1,2]),
  .inr (18,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb104valid : sweep orb104 reps2 (extensions orb104 pool) orb104data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb104step : advance orb104 reps2 :=
  step pool_mem (by simp [orb104]) (by decide +kernel) orb104valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb105 : Block := [anchor,(![1,0,3,4,2],![2,3,4,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb105data : List Witness := [
  .inr (4,0,![3,4,2,0,1]),
  .inr (4,1,![3,2,4,1,0]),
  .inr (32,0,![4,2,1,3,0]),
  .inr (21,1,![3,2,1,4,0]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-4),(1,2,-1),(1,3,-3),(2,0,2),(2,1,-1),(2,2,3),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,1,-2),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,3,2,[(1,0,1),(1,1,1),(2,0,2),(2,1,1),(2,2,1)]),
  .inl (0,0,2,2,[(1,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(1,1,-3),(1,2,-1),(1,3,-2),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inr (13,1,![4,0,3,1,2]),
  .inr (18,0,![0,1,3,2,4]),
  .inr (24,0,![0,1,3,2,4]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(1,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,1,2),(2,2,2),(2,3,1)]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,2,[(1,0,1),(1,2,2),(1,3,1),(2,0,2),(2,1,1),(2,3,1)]),
  .inr (2,0,![1,0,3,2,4]),
  .inr (2,1,![0,1,3,4,2]),
  .inr (24,1,![1,0,3,4,2]),
  .inr (13,0,![2,1,3,0,4]),
  .inr (18,1,![1,0,3,4,2]),
  .inl (0,0,1,4,[(1,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-1),(2,3,1)]),
  .inl (0,0,1,8,[(1,0,1),(1,1,-5),(1,2,-2),(1,3,-4),(2,0,4),(2,1,1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,7,[(1,0,1),(1,1,-5),(1,2,-1),(1,3,-4),(2,0,4),(2,1,1),(2,2,2),(2,3,3)]),
  .inl (0,0,1,4,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,1),(2,2,2),(2,3,1)]),
  .inr (21,0,![3,4,0,2,1]),
  .inr (32,1,![2,4,0,3,1]),
  .inr (27,1,![4,3,1,2,0]),
  .inl (0,0,1,8,[(1,0,1),(1,1,-4),(1,2,-1),(1,3,-3),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-5),(1,2,-1),(1,3,-3),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inr (27,0,![2,3,0,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb105valid : sweep orb105 reps2 (extensions orb105 pool) orb105data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb105step : advance orb105 reps2 :=
  step pool_mem (by simp [orb105]) (by decide +kernel) orb105valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb106 : Block := [anchor,(![1,0,3,4,2],![2,3,4,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb106data : List Witness := [
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inr (28,0,![4,2,1,3,0]),
  .inr (33,1,![3,2,0,4,1]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,8,[(1,0,5),(1,1,-2),(1,2,3),(1,3,2),(2,0,1),(2,1,-4),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-3),(1,2,1),(1,3,-1),(2,0,2),(2,1,-3),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,1,-1),(2,3,-1)]),
  .inr (5,0,![4,2,3,1,0]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,2),(2,0,-1),(2,1,-1),(2,2,-2),(2,3,-2)]),
  .inl (0,0,2,2,[(1,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inr (30,1,![0,1,2,3,4]),
  .inr (21,2,![4,1,3,2,0]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-1),(1,2,-2),(1,3,1),(2,0,5),(2,1,-1),(2,2,4),(2,3,2)]),
  .inl (0,1,2,1,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inr (17,1,![0,1,4,2,3]),
  .inr (17,0,![0,1,2,4,3]),
  .inr (12,1,![3,1,2,0,4]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,2),(1,3,1),(2,0,1),(2,2,-1),(2,3,-2)]),
  .inr (12,0,![3,1,4,0,2]),
  .inl (0,0,3,3,[(1,0,2),(1,1,1),(1,2,1),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,7,[(1,0,5),(1,1,1),(1,2,2),(1,3,4),(2,0,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-1),(1,2,1),(1,3,2),(2,0,3),(2,1,-2),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inr (33,0,![3,4,0,2,1]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inr (28,1,![2,4,1,3,0]),
  .inr (1,0,![1,0,3,2,4]),
  .inr (1,1,![1,0,3,4,2]),
  .inr (30,0,![0,1,4,3,2]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,2,4,[(1,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,-2)]),
  .inr (5,1,![2,4,3,1,0]),
  .inl (0,1,3,2,[(1,0,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-4),(1,2,2),(1,3,-1),(2,0,1),(2,1,-5),(2,2,-4),(2,3,-2)]),
  .inr (21,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb106valid : sweep orb106 reps2 (extensions orb106 pool) orb106data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb106step : advance orb106 reps2 :=
  step pool_mem (by simp [orb106]) (by decide +kernel) orb106valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb107 : Block := [anchor,(![1,2,3,4,0],![2,0,4,1,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb107data : List Witness := [
  .inr (3,2,![3,4,2,1,0]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inr (15,2,![4,2,0,1,3]),
  .inr (6,1,![4,3,2,0,1]),
  .inr (7,2,![3,2,0,4,1]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inr (33,2,![4,2,1,0,3]),
  .inr (14,2,![4,3,0,2,1]),
  .inr (23,2,![0,3,1,2,4]),
  .inr (23,2,![4,1,3,2,0]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,1,-3),(2,2,1),(2,3,2)]),
  .inr (22,2,![2,0,3,4,1]),
  .inl (0,2,3,3,[(1,0,-1),(1,1,-1),(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (24,2,![3,4,1,0,2]),
  .inr (30,2,![3,4,1,0,2]),
  .inr (30,2,![1,0,3,4,2]),
  .inr (24,2,![1,0,3,4,2]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-2),(1,2,1),(1,3,2),(2,0,1),(2,1,-4),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-5),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-3),(1,2,1),(1,3,-1),(2,0,5),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,4,[(1,0,3),(1,2,1),(1,3,2),(2,0,1),(2,1,-2),(2,3,-1)]),
  .inl (0,0,2,4,[(1,0,3),(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,4),(1,1,-1),(1,2,1),(1,3,2),(2,0,3),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,5),(1,1,-1),(1,2,2),(1,3,4),(2,0,2),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inr (15,0,![3,4,1,0,2]),
  .inr (27,2,![2,0,4,3,1]),
  .inr (10,2,![4,2,1,0,3]),
  .inr (6,0,![0,1,2,4,3]),
  .inr (15,2,![0,2,4,3,1]),
  .inr (33,2,![0,2,3,4,1]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,1,-2),(2,2,-1)]),
  .inr (7,2,![1,2,4,0,3]),
  .inr (10,2,![0,2,3,4,1]),
  .inr (27,2,![2,4,0,1,3]),
  .inr (15,1,![1,0,3,4,2]),
  .inr (14,2,![0,1,4,2,3]),
  .inr (22,2,![2,4,1,0,3]),
  .inl (0,0,1,4,[(1,0,3),(1,2,2),(1,3,1),(2,0,-1),(2,1,-3),(2,2,-2),(2,3,-2)]),
  .inl (0,0,4,4,[(1,0,1),(1,2,2),(1,3,1),(2,0,3),(2,1,1),(2,3,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb107valid : sweep orb107 reps2 (extensions orb107 pool) orb107data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb107step : advance orb107 reps2 :=
  step pool_mem (by simp [orb107]) (by decide +kernel) orb107valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb108 : Block := [anchor,(![1,2,3,4,0],![2,3,4,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb108data : List Witness := [
  .inr (7,0,![3,4,0,2,1]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inr (7,1,![4,3,2,0,1]),
  .inr (7,1,![3,2,1,4,0]),
  .inl (0,0,1,11,[(1,0,5),(1,1,-3),(1,2,1),(1,3,-1),(2,0,5),(2,1,-3),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,5,[(1,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-2)]),
  .inr (31,0,![4,0,1,3,2]),
  .inr (7,0,![4,0,1,3,2]),
  .inr (19,2,![4,3,0,1,2]),
  .inr (31,0,![2,3,4,1,0]),
  .inr (7,1,![0,4,3,1,2]),
  .inl (0,0,1,7,[(1,0,1),(1,1,-1),(1,2,-3),(1,3,-2),(2,0,4),(2,1,-2),(2,2,2),(2,3,3)]),
  .inl (0,0,1,5,[(1,0,3),(1,1,1),(1,2,-1),(1,3,2),(2,0,4),(2,1,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,3),(1,1,1),(1,2,-2),(1,3,2),(2,0,6),(2,1,-2),(2,2,3),(2,3,2)]),
  .inl (0,0,4,3,[(1,0,3),(1,1,2),(1,2,1),(2,1,1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,5),(1,1,1),(1,2,-1),(1,3,3),(2,0,5),(2,1,-3),(2,2,3),(2,3,1)]),
  .inr (7,1,![1,0,4,2,3]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inr (19,2,![1,0,2,3,4]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inr (31,0,![0,1,2,4,3]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,4),(2,1,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,5),(1,1,-1),(1,2,1),(1,3,2),(2,0,4),(2,1,-2),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inr (31,0,![3,4,0,2,1]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inr (7,0,![0,1,2,4,3]),
  .inl (0,0,1,3,[(1,0,2),(1,2,1),(1,3,-1),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,11,[(1,0,3),(1,1,-3),(1,2,-2),(1,3,-4),(2,0,4),(2,1,-4),(2,2,1),(2,3,2)]),
  .inl (0,0,1,5,[(1,0,2),(1,1,-1),(1,2,1),(1,3,-2),(2,0,2),(2,1,-1),(2,2,1),(2,3,3)]),
  .inr (7,0,![1,2,3,0,4]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inr (7,0,![2,3,4,1,0]),
  .inr (7,1,![2,1,0,3,4]),
  .inr (19,2,![3,2,4,0,1]),
  .inr (31,0,![1,2,3,0,4]),
  .inl (0,0,1,7,[(1,0,3),(1,1,-1),(1,2,1),(1,3,-2),(2,0,2),(2,1,-4),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,5),(1,1,-1),(1,2,2),(1,3,-2),(2,0,2),(2,1,-6),(2,2,-3),(2,3,-2)]),
  .inl (0,0,4,3,[(1,0,2),(1,1,1),(1,2,3),(1,3,2),(2,0,1),(2,1,-1),(2,2,-2)]),
  .inr (19,2,![0,4,1,2,3]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,3,1)]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-1),(1,2,1),(1,3,-3),(2,0,3),(2,1,-5),(2,2,-3),(2,3,-1)]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inr (19,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb108valid : sweep orb108 reps2 (extensions orb108 pool) orb108data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb108step : advance orb108 reps2 :=
  step pool_mem (by simp [orb108]) (by decide +kernel) orb108valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb109 : Block := [anchor,(![1,2,3,4,0],![2,4,0,1,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb109data : List Witness := [
  .inr (8,2,![1,4,0,3,2]),
  .inl (0,0,3,2,[(1,0,1),(1,2,1),(2,0,2),(2,1,1),(2,2,1)]),
  .inr (32,2,![3,1,0,4,2]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-2),(1,2,2),(1,3,-1),(2,0,5),(2,1,-1),(2,2,1),(2,3,2)]),
  .inr (32,2,![4,1,2,3,0]),
  .inr (28,2,![1,4,3,2,0]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,4,2,[(1,0,1),(1,1,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,2,3,[(1,0,3),(1,1,2),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,1),(1,1,-2),(1,2,-3),(1,3,-1),(2,0,4),(2,1,-3),(2,2,1),(2,3,2)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,8,[(1,0,4),(1,1,1),(1,2,-1),(1,3,3),(2,0,3),(2,1,-3),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-1),(1,2,-2),(1,3,1),(2,0,1),(2,1,-1),(2,2,1),(2,3,-2)]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inr (22,1,![4,3,1,2,0]),
  .inr (23,0,![2,3,0,4,1]),
  .inr (26,0,![2,3,1,4,0]),
  .inr (8,2,![1,3,2,4,0]),
  .inl (0,0,1,4,[(1,0,3),(1,2,1),(1,3,2),(2,0,1),(2,1,-2),(2,3,-1)]),
  .inl (0,0,1,8,[(1,0,4),(1,1,-3),(1,2,1),(1,3,-1),(2,0,7),(2,1,1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(1,0,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inr (22,0,![3,4,1,0,2]),
  .inr (11,1,![2,4,1,3,0]),
  .inr (23,1,![0,4,2,3,1]),
  .inl (0,0,1,7,[(1,0,3),(1,1,1),(1,2,-2),(1,3,2),(2,0,-2),(2,1,-6),(2,2,-1),(2,3,-4)]),
  .inr (28,2,![1,3,4,0,2]),
  .inr (9,0,![2,0,3,1,4]),
  .inl (0,0,4,2,[(1,0,2),(1,1,2),(1,2,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inr (26,1,![0,4,1,3,2]),
  .inr (9,1,![0,2,4,1,3]),
  .inr (11,0,![0,3,1,4,2]),
  .inl (0,0,2,3,[(1,0,3),(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(1,0,4),(1,1,2),(1,2,1),(1,3,1),(2,0,-1),(2,1,-2),(2,2,1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,9),(1,1,2),(1,2,4),(1,3,3),(2,0,-3),(2,1,-7),(2,2,-2),(2,3,-6)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb109valid : sweep orb109 reps2 (extensions orb109 pool) orb109data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb109step : advance orb109 reps2 :=
  step pool_mem (by simp [orb109]) (by decide +kernel) orb109valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb110 : Block := [anchor,(![1,2,3,4,0],![3,4,0,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb110data : List Witness := [
  .inr (34,2,![4,1,3,2,0]),
  .inl (0,0,2,3,[(1,0,1),(1,2,-1),(2,0,1),(2,1,1),(2,2,-1)]),
  .inl (0,0,1,5,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,3),(2,1,1),(2,2,-1),(2,3,2)]),
  .inr (25,0,![4,0,1,3,2]),
  .inr (10,0,![1,4,2,0,3]),
  .inr (10,0,![4,2,0,3,1]),
  .inr (25,0,![2,3,4,1,0]),
  .inr (10,1,![1,3,0,2,4]),
  .inr (10,1,![4,1,3,0,2]),
  .inr (10,1,![3,0,2,4,1]),
  .inr (34,2,![0,2,4,3,1]),
  .inl (0,0,2,3,[(1,0,1),(1,1,1),(1,2,-1),(2,0,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,2,3,[(1,0,1),(1,1,1),(1,2,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inr (34,2,![1,3,0,4,2]),
  .inl (0,0,2,3,[(1,0,3),(1,1,1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,11,[(1,0,5),(1,1,-2),(1,2,-1),(1,3,2),(2,0,5),(2,1,-2),(2,2,-1),(2,3,2)]),
  .inl (0,0,1,9,[(1,0,8),(1,1,2),(1,2,1),(1,3,5),(2,0,2),(2,1,-5),(2,2,1),(2,3,-2)]),
  .inl (0,0,1,9,[(1,0,6),(1,1,1),(1,2,3),(1,3,5),(2,0,1),(2,1,-5),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,11,[(1,0,9),(1,1,1),(1,2,2),(1,3,6),(2,0,1),(2,1,-6),(2,2,-1),(2,3,-3)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-1),(1,2,-2),(1,3,1),(2,0,6),(2,1,-1),(2,2,1),(2,3,3)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,1),(1,2,3),(1,3,5),(2,0,1),(2,1,-5),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,1),(1,2,2),(1,3,3),(2,0,2),(2,1,-3),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,5,[(1,0,2),(1,1,-1),(1,2,1),(1,3,3),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-3),(1,2,-1),(1,3,3),(2,0,3),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-3),(1,2,-1),(1,3,3),(2,0,3),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-2),(1,2,-1),(1,3,3),(2,0,2),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-1),(1,2,1),(1,3,3),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inr (25,0,![0,1,2,4,3]),
  .inr (25,0,![3,4,0,2,1]),
  .inl (0,0,3,3,[(1,0,1),(1,1,-1),(1,2,1),(1,3,-2),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (10,1,![2,4,1,3,0]),
  .inl (0,0,3,3,[(1,0,1),(1,1,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inr (34,2,![2,4,1,0,3]),
  .inl (0,0,1,5,[(1,0,3),(1,1,1),(1,2,-1),(1,3,2),(2,0,-2),(2,1,-4),(2,2,-1),(2,3,-3)]),
  .inr (10,0,![2,0,3,1,4]),
  .inl (0,0,2,3,[(1,0,1),(1,2,-1),(2,2,-2),(2,3,-1)]),
  .inr (34,2,![3,0,2,1,4]),
  .inr (10,1,![0,2,4,1,3]),
  .inr (10,0,![0,3,1,4,2]),
  .inr (10,0,![3,1,4,2,0]),
  .inr (25,0,![1,2,3,0,4]),
  .inl (0,0,2,3,[(1,1,1),(1,2,-2),(1,3,-1),(2,0,1),(2,1,-2),(2,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb110valid : sweep orb110 reps2 (extensions orb110 pool) orb110data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb110step : advance orb110 reps2 :=
  step pool_mem (by simp [orb110]) (by decide +kernel) orb110valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb111 : Block := [anchor,(![1,2,3,4,0],![4,0,1,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb111data : List Witness := [
  .inr (6,2,![3,4,1,2,0]),
  .inr (29,2,![4,1,3,2,0]),
  .inl (0,0,3,3,[(1,1,-1),(1,2,1),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (6,2,![4,3,1,0,2]),
  .inr (6,2,![3,2,0,4,1]),
  .inl (0,0,1,11,[(1,0,4),(1,1,-4),(1,2,1),(1,3,2),(2,0,3),(2,1,-3),(2,2,-2),(2,3,-4)]),
  .inl (0,0,1,5,[(1,0,3),(1,1,1),(1,2,4),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inr (6,2,![4,0,2,3,1]),
  .inr (16,2,![4,3,0,2,1]),
  .inr (6,2,![0,4,2,1,3]),
  .inr (29,2,![0,2,4,3,1]),
  .inr (29,2,![1,3,0,4,2]),
  .inl (0,0,1,7,[(1,0,5),(1,1,-1),(1,2,1),(1,3,2),(2,0,-3),(2,1,-5),(2,2,-2),(2,3,-4)]),
  .inl (0,0,1,5,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,-3),(2,1,-1),(2,2,-4),(2,3,-2)]),
  .inl (0,0,1,7,[(1,0,6),(1,1,-2),(1,2,2),(1,3,3),(2,0,-5),(2,1,-3),(2,2,-4),(2,3,-6)]),
  .inl (0,1,4,3,[(1,2,-1),(1,3,1),(2,1,3),(2,2,2),(2,3,1)]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-3),(2,2,2),(2,3,4)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-4),(1,2,2),(1,3,-1),(2,0,-1),(2,1,1),(2,2,-4),(2,3,2)]),
  .inr (6,2,![1,0,3,2,4]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inr (16,2,![1,0,2,4,3]),
  .inl (0,0,2,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,2),(2,0,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-4),(1,2,1),(1,3,-1),(2,0,3),(2,1,1),(2,2,-2),(2,3,2)]),
  .inl (0,0,1,9,[(1,0,2),(1,1,-4),(1,2,-1),(1,3,1),(2,0,5),(2,1,-1),(2,2,2),(2,3,-2)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inr (6,2,![0,1,3,4,2]),
  .inl (0,1,4,3,[(1,0,3),(1,1,3),(1,2,2),(1,3,1),(2,1,3),(2,2,2),(2,3,1)]),
  .inr (29,2,![2,4,1,0,3]),
  .inl (0,0,1,5,[(1,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,11,[(1,0,5),(1,1,-3),(1,2,1),(1,3,-1),(2,0,1),(2,1,-5),(2,2,-2),(2,3,2)]),
  .inr (6,2,![1,2,4,0,3]),
  .inl (0,0,2,3,[(1,0,1),(1,1,-1),(1,2,-2),(1,3,-1),(2,0,1),(2,2,-2),(2,3,-1)]),
  .inr (6,2,![2,3,0,1,4]),
  .inr (29,2,![3,0,2,1,4]),
  .inr (6,2,![2,1,4,3,0]),
  .inr (16,2,![3,2,4,1,0]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,-1),(2,1,-3),(2,2,-4),(2,3,-2)]),
  .inl (0,0,1,9,[(1,0,6),(1,1,-2),(1,2,2),(1,3,3),(2,0,-3),(2,1,-5),(2,2,-4),(2,3,-6)]),
  .inl (0,0,3,3,[(1,1,-1),(1,2,-2),(1,3,-3),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (16,2,![0,4,1,3,2]),
  .inl (0,0,4,3,[(1,0,2),(1,1,1),(1,2,2),(1,3,1),(2,0,2),(2,1,1),(2,3,1)]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-4),(1,2,2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-4),(2,3,2)]),
  .inl (0,0,4,3,[(1,0,2),(1,1,1),(1,2,1),(1,3,1),(2,0,2),(2,1,1),(2,3,1)]),
  .inr (16,2,![2,1,3,0,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb111valid : sweep orb111 reps2 (extensions orb111 pool) orb111data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb111step : advance orb111 reps2 :=
  step pool_mem (by simp [orb111]) (by decide +kernel) orb111valid

end Tail5.Orb

namespace Tail5.Orb

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb200 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb200data : List Witness := [
  .inr (0,3,![3,2,4,0,1]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inr (0,0,![0,1,2,3,4]),
  .inl (0,0,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,-1),(3,0,2),(3,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inr (0,3,![1,4,2,0,3]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,4,2,[(1,3,1),(2,1,2),(2,2,1),(3,0,1),(3,1,1),(3,2,1)]),
  .inl (0,2,4,2,[(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (0,2,![0,3,4,1,2]),
  .inr (1,2,![0,3,4,1,2]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,0,2,1,[(1,2,-1),(2,1,1),(3,1,-1),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb200valid : sweep orb200 reps3 (extensions orb200 pool) orb200data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb200step : advance orb200 reps3 :=
  step pool_mem (by simp [orb200]) (by decide +kernel) orb200valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb201 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,0,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb201data : List Witness := [
  .inr (2,0,![0,1,2,3,4]),
  .inr (2,1,![1,0,4,3,2]),
  .inl (0,0,1,3,[(1,3,-1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,7,[(1,2,2),(1,3,1),(2,1,-4),(2,2,-4),(2,3,-2),(3,0,3),(3,1,-3)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb201valid : sweep orb201 reps3 (extensions orb201 pool) orb201data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb201step : advance orb201 reps3 :=
  step pool_mem (by simp [orb201]) (by decide +kernel) orb201valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb202 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,1,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb202data : List Witness := [
  .inr (3,1,![1,0,4,3,2]),
  .inl (0,0,1,7,[(1,2,-2),(1,3,-3),(2,0,5),(2,1,-1),(2,2,4),(2,3,2),(3,0,1),(3,1,-1)]),
  .inr (3,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(1,2,-2),(1,3,-3),(2,0,4),(2,2,4),(2,3,2),(3,0,-1),(3,1,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb202valid : sweep orb202 reps3 (extensions orb202 pool) orb202data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb202step : advance orb202 reps3 :=
  step pool_mem (by simp [orb202]) (by decide +kernel) orb202valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb203 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb203data : List Witness := [
  .inl (0,0,1,3,[(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inr (5,0,![3,4,2,0,1]),
  .inl (0,0,1,8,[(1,2,2),(1,3,1),(2,0,3),(2,1,-2),(3,0,3),(3,1,-3),(3,2,-1),(3,3,-2)]),
  .inr (0,1,![0,1,2,4,3]),
  .inr (1,3,![4,2,1,3,0]),
  .inr (9,0,![0,1,2,3,4]),
  .inr (4,0,![3,4,2,0,1]),
  .inr (8,0,![0,1,2,3,4]),
  .inl (0,0,1,4,[(1,2,-2),(1,3,-1),(2,0,1),(2,1,-2),(3,0,3),(3,1,1),(3,2,2),(3,3,2)]),
  .inl (0,0,1,9,[(1,2,-2),(1,3,-1),(2,0,3),(2,1,-3),(3,0,3),(3,1,-3),(3,2,1),(3,3,2)]),
  .inl (0,0,2,4,[(1,2,-2),(1,3,-1),(2,0,3),(2,1,2),(3,0,3),(3,1,1),(3,3,2)]),
  .inr (4,0,![0,1,2,3,4]),
  .inr (2,0,![3,4,2,0,1]),
  .inr (3,2,![3,4,0,2,1]),
  .inr (0,2,![3,4,2,1,0]),
  .inl (0,0,1,3,[(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,8,[(1,2,-1),(1,3,-2),(2,0,3),(2,1,-3),(3,0,4),(3,1,-1),(3,2,2),(3,3,1)]),
  .inl (0,0,1,8,[(1,2,-1),(1,3,1),(2,0,2),(2,1,-3),(3,0,1),(3,1,-5),(3,2,-1),(3,3,-2)]),
  .inl (0,0,1,9,[(1,2,1),(1,3,-1),(2,0,3),(2,1,-3),(3,0,5),(3,1,-1),(3,2,1),(3,3,2)]),
  .inr (6,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(2,0,1),(2,1,-1),(3,0,2),(3,2,1)]),
  .inr (7,0,![0,1,2,3,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(3,2,1),(3,3,-1)]),
  .inr (2,0,![0,1,2,3,4]),
  .inr (3,1,![0,1,3,2,4]),
  .inr (5,0,![0,1,2,3,4]),
  .inl (0,0,1,8,[(1,2,-1),(1,3,-2),(2,0,3),(2,1,-3),(3,0,2),(3,1,-3),(3,2,-1),(3,3,1)]),
  .inl (0,0,1,3,[(2,0,1),(2,1,-1),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,9,[(1,2,-2),(1,3,-4),(2,0,3),(2,1,-3),(3,0,4),(3,1,-2),(3,2,1),(3,3,2)]),
  .inl (0,0,1,4,[(1,2,1),(1,3,-1),(2,0,2),(2,1,-1),(3,0,1),(3,1,-1),(3,3,2)]),
  .inr (1,3,![1,2,4,0,3]),
  .inr (1,1,![0,1,3,2,4]),
  .inl (0,0,1,4,[(1,2,-1),(1,3,-2),(2,0,1),(2,1,-1),(3,0,2),(3,1,-1),(3,3,1)]),
  .inl (0,0,3,4,[(1,2,1),(1,3,-1),(2,0,2),(2,1,1),(3,0,1),(3,1,-1),(3,3,-2)]),
  .inr (10,0,![3,4,2,0,1]),
  .inr (8,0,![3,4,2,0,1]),
  .inr (1,2,![3,4,0,2,1]),
  .inr (10,0,![0,1,2,3,4]),
  .inr (9,0,![3,4,2,0,1]),
  .inr (6,0,![3,4,2,0,1]),
  .inr (7,0,![3,4,2,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb203valid : sweep orb203 reps3 (extensions orb203 pool) orb203data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb203step : advance orb203 reps3 :=
  step pool_mem (by simp [orb203]) (by decide +kernel) orb203valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb204 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![3,4,1,2,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb204data : List Witness := [
  .inr (3,3,![3,4,1,2,0]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,0,1,3,[(1,2,-1),(2,0,2),(2,1,1),(2,2,2),(3,0,1),(3,1,-2)]),
  .inr (6,0,![4,2,3,1,0]),
  .inl (0,0,1,7,[(1,2,-1),(1,3,1),(2,0,5),(2,1,1),(2,2,3),(3,0,5),(3,2,-1),(3,3,3)]),
  .inl (0,0,3,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,8,[(1,2,1),(1,3,3),(2,0,3),(2,1,-1),(2,2,1),(3,0,2),(3,1,-4),(3,2,-3)]),
  .inr (12,0,![0,1,2,3,4]),
  .inl (0,0,1,7,[(1,2,2),(1,3,2),(2,0,4),(2,1,-2),(2,2,1),(3,0,3),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,4,[(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,4,2,[(1,2,1),(1,3,1),(2,0,1),(2,1,1),(3,0,1)]),
  .inl (0,0,4,2,[(1,2,1),(1,3,1),(2,0,1),(2,1,1),(3,0,1)]),
  .inr (11,0,![0,1,2,3,4]),
  .inl (0,0,3,4,[(1,2,1),(1,3,-3),(2,0,1),(2,1,-1),(2,2,-2),(3,0,3),(3,1,2)]),
  .inl (0,0,1,1,[(1,2,1),(2,1,-1),(2,2,-1),(3,1,-1),(3,2,-1)]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,0,1,2,[(1,2,-1),(2,0,1),(2,1,1),(2,2,1),(3,1,-2),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb204valid : sweep orb204 reps3 (extensions orb204 pool) orb204data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb204step : advance orb204 reps3 :=
  step pool_mem (by simp [orb204]) (by decide +kernel) orb204valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb205 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![4,0,3,2,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb205data : List Witness := [
  .inr (2,0,![3,4,2,1,0]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1),(3,1,1)]),
  .inr (11,0,![0,1,3,4,2]),
  .inl (0,1,2,2,[(1,3,1),(2,1,2),(2,2,1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,2,1)]),
  .inl (0,0,1,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,2,1)]),
  .inl (0,0,1,3,[(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(1,3,-1),(2,1,-2),(2,2,-1),(3,0,1),(3,1,1),(3,3,1)]),
  .inl (0,0,1,7,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,-4),(2,2,-2),(3,0,1),(3,1,-3),(3,2,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(1,3,-1),(2,1,-1),(2,2,-2),(3,0,1),(3,1,1)]),
  .inr (8,0,![1,0,4,2,3]),
  .inr (13,0,![0,1,2,3,4]),
  .inl (0,0,1,4,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,-2),(2,2,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,8,[(1,2,-2),(1,3,-3),(2,0,2),(2,1,-4),(2,2,-3),(3,0,3),(3,1,-1),(3,2,1)]),
  .inl (0,0,3,1,[(1,3,-1),(2,1,-1),(2,2,-1),(3,1,1)]),
  .inl (0,0,1,8,[(1,2,-1),(1,3,-2),(2,0,1),(2,1,-5),(2,2,-3),(3,0,2),(3,1,-2),(3,3,1)]),
  .inl (0,0,1,7,[(1,2,-1),(1,3,-2),(2,0,2),(2,1,-3),(2,2,-3),(3,0,2),(3,1,-2),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb205valid : sweep orb205 reps3 (extensions orb205 pool) orb205data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb205step : advance orb205 reps3 :=
  step pool_mem (by simp [orb205]) (by decide +kernel) orb205valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb206 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,4,0,3],![2,0,3,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb206data : List Witness := [
  .inr (4,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,8,[(1,2,-1),(1,3,-2),(2,0,3),(2,1,-2),(2,2,2),(2,3,1),(3,0,3),(3,1,-3)]),
  .inl (0,0,1,8,[(1,2,2),(1,3,1),(2,0,3),(2,1,-2),(2,2,-1),(2,3,-2),(3,0,3),(3,1,-3)]),
  .inl (0,0,1,7,[(1,2,-2),(1,3,-1),(2,1,-4),(2,2,1),(2,3,-1),(3,0,3),(3,1,-3)]),
  .inl (0,0,1,8,[(1,2,-1),(1,3,1),(2,1,-5),(2,2,-1),(2,3,-2),(3,0,3),(3,1,-3)]),
  .inl (0,0,1,8,[(1,2,-1),(1,3,-2),(2,0,3),(2,1,-2),(2,2,-1),(2,3,1),(3,0,3),(3,1,-3)]),
  .inl (0,0,1,7,[(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,-2),(2,3,-1),(3,0,3),(3,1,-3)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb206valid : sweep orb206 reps3 (extensions orb206 pool) orb206data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb206step : advance orb206 reps3 :=
  step pool_mem (by simp [orb206]) (by decide +kernel) orb206valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb207 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,4,0,3],![2,4,3,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb207data : List Witness := [
  .inl (0,0,1,8,[(1,2,1),(1,3,-1),(2,0,5),(2,1,-1),(2,2,1),(2,3,2),(3,0,3),(3,1,-2)]),
  .inl (0,0,1,4,[(1,2,-1),(1,3,-2),(2,0,3),(2,1,1),(2,2,2),(2,3,2),(3,0,1),(3,1,-2)]),
  .inl (0,0,1,4,[(1,2,-1),(1,3,-2),(2,0,3),(2,1,1),(2,2,2),(2,3,2),(3,0,3),(3,3,2)]),
  .inl (0,0,1,8,[(1,2,1),(1,3,-1),(2,0,5),(2,1,-1),(2,2,1),(2,3,2),(3,0,3),(3,1,-2)]),
  .inl (0,0,1,7,[(1,2,-1),(1,3,-4),(2,0,5),(2,1,1),(2,2,2),(2,3,3),(3,0,2),(3,1,-3)]),
  .inl (0,0,1,7,[(1,2,-1),(1,3,-4),(2,0,5),(2,1,1),(2,2,-1),(2,3,3),(3,0,5),(3,2,3)]),
  .inr (5,1,![0,1,3,2,4]),
  .inl (0,0,1,3,[(1,3,-1),(2,0,2),(2,3,1),(3,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb207valid : sweep orb207 reps3 (extensions orb207 pool) orb207data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb207step : advance orb207 reps3 :=
  step pool_mem (by simp [orb207]) (by decide +kernel) orb207valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb208 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,0,1,4],![1,2,3,0,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb208data : List Witness := [
  .inr (7,1,![0,1,4,3,2]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(2,1,1),(3,0,1)]),
  .inl (0,0,1,7,[(1,2,4),(1,3,3),(2,0,2),(2,1,-5),(2,2,-3),(3,0,2),(3,2,-3),(3,3,-4)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(2,1,1),(3,0,1)]),
  .inl (0,0,1,4,[(1,2,1),(2,0,2),(2,1,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,2,[(1,2,-1),(1,3,-1),(2,2,-1),(3,0,1),(3,1,-1),(3,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inr (13,1,![1,0,4,3,2]),
  .inl (0,1,3,2,[(1,3,-1),(2,1,1),(3,1,1)]),
  .inl (0,0,1,7,[(1,2,2),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(3,0,3),(3,1,-1),(3,3,-2)]),
  .inl (0,0,1,8,[(1,2,3),(1,3,4),(2,0,2),(2,1,-2),(2,2,-1),(3,0,2),(3,1,-4),(3,3,-3)]),
  .inl (0,0,1,1,[(1,3,1),(2,0,1),(2,2,1),(3,1,-1),(3,3,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(2,1,1),(3,0,1)]),
  .inl (0,0,4,2,[(1,2,1),(2,2,-1),(3,0,2),(3,3,1)]),
  .inr (12,1,![1,0,3,2,4]),
  .inl (0,0,1,3,[(1,3,-1),(2,1,-1),(2,2,-2),(3,0,1),(3,1,-2)]),
  .inr (9,1,![2,4,3,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb208valid : sweep orb208 reps3 (extensions orb208 pool) orb208data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb208step : advance orb208 reps3 :=
  step pool_mem (by simp [orb208]) (by decide +kernel) orb208valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb209 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![1,0,3,4,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb209data : List Witness := [
  .inr (9,0,![1,0,2,3,4]),
  .inl (0,0,1,3,[(1,2,3),(1,3,2),(2,1,-4),(2,2,-2),(2,3,-4),(3,0,-1),(3,1,1)]),
  .inr (9,1,![0,1,2,4,3]),
  .inl (0,0,1,7,[(1,2,3),(1,3,2),(2,0,1),(2,1,-5),(2,2,-2),(2,3,-4),(3,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb209valid : sweep orb209 reps3 (extensions orb209 pool) orb209data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb209step : advance orb209 reps3 :=
  step pool_mem (by simp [orb209]) (by decide +kernel) orb209valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb210 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![1,2,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb210data : List Witness := [
  .inl (0,0,1,8,[(1,2,2),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(2,3,-2),(3,0,3),(3,1,-2)]),
  .inl (0,0,1,3,[(1,2,1),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1),(3,1,-1)]),
  .inr (10,1,![3,2,4,1,0]),
  .inl (0,0,1,7,[(1,2,3),(1,3,4),(2,0,2),(2,1,-2),(2,2,-4),(2,3,-3),(3,0,5),(3,2,3)]),
  .inl (0,0,1,4,[(1,2,1),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-2),(3,0,1),(3,3,-2)]),
  .inl (0,0,1,8,[(1,2,2),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(2,3,-2),(3,0,3),(3,1,-2)]),
  .inl (0,0,1,7,[(1,2,3),(1,3,4),(2,0,2),(2,1,-2),(2,2,-1),(2,3,-3),(3,0,2),(3,1,-3)]),
  .inl (0,0,1,4,[(1,2,1),(1,3,2),(2,0,1),(2,1,-1),(2,3,-2),(3,0,1),(3,1,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb210valid : sweep orb210 reps3 (extensions orb210 pool) orb210data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb210step : advance orb210 reps3 :=
  step pool_mem (by simp [orb210]) (by decide +kernel) orb210valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb211 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![4,2,3,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb211data : List Witness := [
  .inl (0,0,1,9,[(1,2,-1),(1,3,2),(2,0,1),(2,1,-5),(2,2,-2),(2,3,-4),(3,0,4),(3,1,-4)]),
  .inl (0,0,1,7,[(1,2,1),(1,3,-2),(2,0,3),(2,1,1),(2,2,2),(2,3,4),(3,0,4),(3,1,-4)]),
  .inr (7,0,![2,3,4,1,0]),
  .inr (7,1,![2,4,3,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb211valid : sweep orb211 reps3 (extensions orb211 pool) orb211data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb211step : advance orb211 reps3 :=
  step pool_mem (by simp [orb211]) (by decide +kernel) orb211valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb212 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,1,0],![1,0,3,4,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb212data : List Witness := [
  .inr (8,1,![3,2,4,1,0]),
  .inr (8,0,![4,2,3,0,1]),
  .inl (0,0,1,7,[(1,2,-1),(1,3,-2),(2,0,4),(2,2,2),(2,3,4),(3,0,3),(3,1,-3)]),
  .inl (0,0,1,3,[(1,2,1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb212valid : sweep orb212 reps3 (extensions orb212 pool) orb212data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb212step : advance orb212 reps3 :=
  step pool_mem (by simp [orb212]) (by decide +kernel) orb212valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb213 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,1,0],![4,2,3,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb213data : List Witness := [
  .inr (6,1,![0,1,4,3,2]),
  .inr (6,0,![1,0,3,4,2]),
  .inl (0,0,1,7,[(1,2,-3),(1,3,-2),(2,0,3),(2,1,1),(2,2,2),(2,3,4),(3,0,4),(3,1,-4)]),
  .inl (0,0,1,9,[(1,2,3),(1,3,2),(2,0,1),(2,1,-5),(2,2,-2),(2,3,-4),(3,0,4),(3,1,-4)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb213valid : sweep orb213 reps3 (extensions orb213 pool) orb213data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb213step : advance orb213 reps3 :=
  step pool_mem (by simp [orb213]) (by decide +kernel) orb213valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb214 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![1,0,3,2,4],![3,2,1,0,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb214data : List Witness := [
  .inr (0,2,![4,2,3,0,1]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,6,[(1,1,-3),(1,2,-2),(2,0,3),(2,1,-1),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,-1),(1,3,2),(2,0,4),(2,1,-2),(2,2,1),(3,0,1),(3,2,-2)]),
  .inl (0,0,1,2,[(1,3,1),(2,0,2),(2,2,1),(3,2,-1)]),
  .inl (0,0,1,4,[(1,1,-1),(1,2,-1),(1,3,1),(2,0,2),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,7,[(1,1,-3),(1,2,-2),(1,3,1),(2,0,4),(2,1,-1),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-2),(2,2,1),(3,0,1),(3,3,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb214valid : sweep orb214 reps3 (extensions orb214 pool) orb214data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb214step : advance orb214 reps3 :=
  step pool_mem (by simp [orb214]) (by decide +kernel) orb214valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb215 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![1,3,4,2,0],![2,0,3,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb215data : List Witness := [
  .inl (0,0,1,7,[(1,1,-2),(1,2,-1),(1,3,1),(2,0,2),(2,1,-4),(2,2,-1),(3,0,1),(3,3,-4)]),
  .inl (0,0,1,3,[(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(3,0,4),(3,1,-1)]),
  .inr (1,0,![0,1,2,4,3]),
  .inl (0,0,1,2,[(1,1,1),(1,3,1),(2,0,2),(3,1,-1),(3,2,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb215valid : sweep orb215 reps3 (extensions orb215 pool) orb215data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb215step : advance orb215 reps3 :=
  step pool_mem (by simp [orb215]) (by decide +kernel) orb215valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb216 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,3,2,4],![3,2,0,1,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb216data : List Witness := [
  .inr (15,0,![0,1,2,3,4]),
  .inl (0,0,1,5,[(1,1,-1),(2,0,1),(2,1,-3),(2,2,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,7,[(1,1,-3),(1,2,-2),(2,0,3),(2,1,-3),(2,2,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-2),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-3),(3,0,2),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-2),(2,0,3),(2,1,-3),(2,2,-2),(3,1,2),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-3),(1,2,-2),(2,0,2),(2,1,-3),(2,2,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,-2),(1,3,-1),(2,1,-3),(2,2,-3),(3,0,2),(3,2,1)]),
  .inr (16,0,![0,1,2,3,4]),
  .inl (0,0,1,5,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-3),(2,2,-3),(3,1,2),(3,2,1)]),
  .inl (0,0,1,7,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-3),(2,2,-3),(3,0,2),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-3),(1,2,-2),(2,0,2),(2,1,-3),(2,2,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-1),(2,2,-1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,1,-1),(2,2,-1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-2),(2,0,3),(2,1,-1),(3,0,2),(3,2,1)]),
  .inr (14,0,![0,1,2,3,4]),
  .inr (16,0,![4,3,2,1,0]),
  .inr (15,0,![4,3,2,1,0]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-1),(1,3,-1),(2,0,2),(2,1,-2),(2,2,-2),(3,0,1),(3,1,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb216valid : sweep orb216 reps3 (extensions orb216 pool) orb216data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb216step : advance orb216 reps3 :=
  step pool_mem (by simp [orb216]) (by decide +kernel) orb216valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb217 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![2,4,3,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb217data : List Witness := [
  .inl (0,1,2,3,[(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,1,1),(2,2,-1),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-1),(1,3,-2),(2,0,1),(2,1,-2),(2,2,2),(3,0,3),(3,2,-2)]),
  .inl (0,0,1,8,[(1,1,-2),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(3,0,4),(3,1,-1)]),
  .inl (0,0,1,6,[(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(3,0,3),(3,2,-1)]),
  .inl (0,0,1,4,[(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-3),(1,3,-2),(2,0,3),(2,2,2),(3,0,3),(3,1,-2)]),
  .inl (0,0,1,2,[(1,1,2),(1,2,1),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(3,0,1),(3,2,2)]),
  .inl (0,0,3,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,1,6,[(1,1,2),(1,2,1),(1,3,3),(2,0,-1),(2,1,-4),(2,2,1),(3,0,3),(3,1,-4)]),
  .inl (0,0,1,6,[(1,1,-1),(1,2,1),(2,0,2),(2,1,-1),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,2,2,[(1,1,1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(1,1,-1),(1,3,-2),(2,0,3),(2,2,-1),(3,0,3),(3,1,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb217valid : sweep orb217 reps3 (extensions orb217 pool) orb217data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb217step : advance orb217 reps3 :=
  step pool_mem (by simp [orb217]) (by decide +kernel) orb217valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb218 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![3,2,0,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb218data : List Witness := [
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,3,1),(2,2,-1),(3,1,1)]),
  .inl (0,0,1,3,[(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,4,[(1,1,-1),(1,2,-1),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(2,0,2),(2,1,-1),(3,0,1),(3,3,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(3,1,1),(3,2,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,2,2,[(1,1,1),(1,3,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb218valid : sweep orb218 reps3 (extensions orb218 pool) orb218data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb218step : advance orb218 reps3 :=
  step pool_mem (by simp [orb218]) (by decide +kernel) orb218valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb219 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,3,2],![2,4,1,3,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb219data : List Witness := [
  .inr (17,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(1,1,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,5,[(1,1,-1),(1,3,-1),(2,0,3),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,1),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(3,0,2),(3,2,-1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,2),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(1,3,-1),(2,0,1),(2,2,1),(3,1,-1),(3,2,-1)]),
  .inr (16,1,![0,4,3,2,1]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,-2),(1,3,-4),(2,0,6),(2,1,-1),(2,2,4),(3,1,-1),(3,3,3)]),
  .inr (17,0,![3,4,2,0,1]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,-2),(1,3,-3),(2,0,5),(2,2,3),(3,1,-1),(3,3,2)]),
  .inl (0,0,1,5,[(1,1,2),(1,2,1),(1,3,2),(2,1,-3),(2,2,1),(3,0,2),(3,1,-3)]),
  .inl (0,0,1,5,[(1,2,1),(2,0,2),(2,1,-1),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,5,[(1,1,2),(1,2,1),(2,0,2),(2,1,-1),(2,2,3),(3,1,-3),(3,2,-2)]),
  .inr (18,0,![0,1,2,3,4]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,-1),(1,3,-3),(2,0,4),(2,1,-1),(2,2,3),(3,2,-1),(3,3,2)]),
  .inr (16,1,![2,1,4,3,0]),
  .inl (0,0,1,2,[(1,3,-1),(2,0,2),(2,2,1),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb219valid : sweep orb219 reps3 (extensions orb219 pool) orb219data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb219step : advance orb219 reps3 :=
  step pool_mem (by simp [orb219]) (by decide +kernel) orb219valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb220 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,3,0,4],![2,3,0,1,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb220data : List Witness := [
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,5,[(1,1,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1),(3,2,1)]),
  .inr (15,1,![0,1,2,4,3]),
  .inl (0,0,1,6,[(1,1,-1),(1,2,1),(2,0,3),(2,2,1),(3,0,4),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-3),(1,3,-2),(2,0,3),(3,0,3),(3,1,-2),(3,2,2)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,1),(1,3,-1),(2,0,3),(3,0,4),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,-2),(1,3,-4),(2,0,3),(2,2,-3),(3,0,2),(3,2,4),(3,3,3)]),
  .inr (11,3,![0,3,1,4,2]),
  .inl (0,0,1,6,[(1,1,-2),(1,2,-1),(1,3,-5),(2,0,6),(2,2,-3),(3,1,1),(3,2,5),(3,3,3)]),
  .inr (20,0,![0,1,2,3,4]),
  .inl (0,0,1,6,[(1,1,-6),(1,2,-3),(1,3,-5),(2,0,3),(2,2,-4),(3,0,3),(3,2,5),(3,3,4)]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,-2),(1,3,-3),(2,0,5),(3,1,-1),(3,2,3),(3,3,2)]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,-1),(1,3,-2),(2,0,3),(2,2,-3),(3,0,1),(3,1,-3),(3,2,2)]),
  .inr (18,0,![0,3,4,2,1]),
  .inl (0,0,1,3,[(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-1),(3,2,1)]),
  .inr (19,0,![0,1,2,3,4]),
  .inl (0,0,1,6,[(1,1,-2),(1,2,-1),(1,3,-2),(2,0,3),(2,2,-2),(3,0,1),(3,1,-2),(3,2,2)]),
  .inl (0,1,2,3,[(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,2,1),(3,1,1),(3,2,-1)]),
  .inr (14,1,![0,2,1,3,4]),
  .inr (13,3,![2,4,0,1,3]),
  .inr (20,0,![0,4,3,1,2]),
  .inr (12,3,![2,3,1,4,0]),
  .inr (17,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(1,1,-1),(1,3,-1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-1)]),
  .inr (17,0,![1,2,3,0,4]),
  .inr (15,1,![2,1,4,3,0]),
  .inl (0,0,1,6,[(1,1,-2),(1,3,-3),(2,0,3),(2,2,-1),(3,0,3),(3,1,-1),(3,3,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,3,-1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,7,[(1,1,-2),(1,3,-3),(2,0,3),(2,2,-1),(3,0,3),(3,1,-2),(3,2,-1)]),
  .inl (0,0,3,3,[(1,1,-1),(1,2,-1),(1,3,-2),(2,0,1),(3,0,2),(3,1,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,3,-2),(2,0,1),(2,2,-1),(3,0,2),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb220valid : sweep orb220 reps3 (extensions orb220 pool) orb220data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb220step : advance orb220 reps3 :=
  step pool_mem (by simp [orb220]) (by decide +kernel) orb220valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb221 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,0,2],![2,4,3,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb221data : List Witness := [
  .inr (11,2,![0,3,1,4,2]),
  .inl (0,0,1,3,[(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1),(3,0,2)]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(3,0,4)]),
  .inl (0,0,1,3,[(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1),(3,0,2)]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(3,0,4)]),
  .inl (0,0,1,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,2)]),
  .inl (0,0,1,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,2)]),
  .inl (0,0,1,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb221valid : sweep orb221 reps3 (extensions orb221 pool) orb221data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb221step : advance orb221 reps3 :=
  step pool_mem (by simp [orb221]) (by decide +kernel) orb221valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb222 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,2,0],![2,0,1,4,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb222data : List Witness := [
  .inr (7,3,![2,3,0,4,1]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,-2),(1,3,-4),(2,0,6),(2,1,-1),(2,2,4),(2,3,3),(3,1,-1)]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,-2),(1,3,-4),(2,0,6),(2,1,-1),(2,2,4),(2,3,3),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb222valid : sweep orb222 reps3 (extensions orb222 pool) orb222data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb222step : advance orb222 reps3 :=
  step pool_mem (by simp [orb222]) (by decide +kernel) orb222valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb223 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,2,0],![2,4,0,1,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb223data : List Witness := [
  .inr (9,3,![2,0,3,1,4]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,1),(1,3,-3),(2,0,4),(2,1,-1),(2,3,2),(3,0,3)]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,1),(1,3,-3),(2,0,4),(2,1,-1),(2,3,2),(3,0,3)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb223valid : sweep orb223 reps3 (extensions orb223 pool) orb223data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb223step : advance orb223 reps3 :=
  step pool_mem (by simp [orb223]) (by decide +kernel) orb223valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb224 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,0,4,2,3],![3,2,0,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb224data : List Witness := [
  .inl (0,0,1,7,[(1,1,-1),(1,2,1),(1,3,3),(2,0,3),(2,1,-3),(2,2,-3),(2,3,-1),(3,0,1)]),
  .inr (3,2,![0,1,2,4,3]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,1),(1,3,3),(2,0,3),(2,1,-3),(2,2,-3),(2,3,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb224valid : sweep orb224 reps3 (extensions orb224 pool) orb224data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb224step : advance orb224 reps3 :=
  step pool_mem (by simp [orb224]) (by decide +kernel) orb224valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb225 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,2,4,0,3],![4,3,0,2,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb225data : List Witness := [
  .inl (0,0,1,6,[(1,1,-4),(1,2,-3),(1,3,3),(2,0,3),(2,2,-3),(2,3,-5),(3,1,1),(3,2,2)]),
  .inr (21,0,![0,1,2,3,4]),
  .inr (20,1,![3,0,4,2,1]),
  .inl (0,0,1,7,[(1,1,-4),(1,2,-3),(1,3,3),(2,0,3),(2,2,-3),(2,3,-5),(3,0,1),(3,2,2)]),
  .inl (0,0,1,5,[(1,1,-2),(1,2,-3),(1,3,1),(2,0,3),(2,2,-1),(2,3,-3),(3,0,1),(3,2,2)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-3),(1,3,3),(2,0,3),(2,2,-3),(2,3,-5),(3,1,1),(3,2,2)]),
  .inl (0,0,1,5,[(1,1,-2),(1,2,-1),(1,3,3),(2,0,1),(2,2,-3),(2,3,-3),(3,0,1),(3,2,2)]),
  .inl (0,0,1,5,[(1,1,-2),(1,2,-1),(1,3,3),(2,0,3),(2,2,-3),(2,3,-3),(3,0,-1),(3,3,-2)]),
  .inr (19,1,![4,3,2,1,0]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-3),(1,3,1),(2,0,3),(2,3,-2),(3,1,-1),(3,3,-2)]),
  .inl (0,0,1,7,[(1,1,-5),(1,2,-3),(1,3,3),(2,0,3),(2,2,-4),(2,3,-6),(3,1,1),(3,2,2)]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-1),(1,3,3),(2,0,1),(2,2,-4),(2,3,-4),(3,1,1),(3,2,2)]),
  .inl (0,0,1,6,[(1,1,-3),(1,2,-1),(1,3,3),(2,0,1),(2,2,-4),(2,3,-4),(3,0,1),(3,2,2)]),
  .inr (21,0,![2,4,3,1,0]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-3),(1,3,1),(2,0,3),(2,2,-2),(2,3,-4),(3,1,1),(3,2,2)]),
  .inr (20,1,![2,1,4,3,0]),
  .inl (0,0,1,6,[(1,1,-3),(1,2,-3),(1,3,3),(2,0,3),(2,2,-2),(2,3,-4),(3,0,-1),(3,3,-2)]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,2,-2),(2,3,-3),(3,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb225valid : sweep orb225 reps3 (extensions orb225 pool) orb225data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb225step : advance orb225 reps3 :=
  step pool_mem (by simp [orb225]) (by decide +kernel) orb225valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb226 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,0,4,2],![4,2,3,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb226data : List Witness := [
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(2,1,1),(3,0,1)]),
  .inl (0,0,1,6,[(1,1,-1),(1,2,-3),(2,0,3),(2,1,-1),(2,2,1),(3,0,4),(3,2,1)]),
  .inl (0,0,1,8,[(1,1,-2),(1,2,-4),(1,3,-1),(2,0,4),(2,1,-2),(2,2,1),(3,0,5),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-2),(1,2,-3),(1,3,-1),(2,0,3),(2,1,-2),(2,2,1),(3,0,4),(3,1,1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-3),(1,3,3),(2,0,3),(2,1,1),(2,2,2),(3,2,-3),(3,3,-5)]),
  .inl (0,0,1,6,[(1,1,-2),(1,2,-1),(2,0,3),(2,1,1),(2,2,2),(3,0,3),(3,1,-2)]),
  .inl (0,2,4,2,[(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,1,1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-1),(1,3,-2),(2,0,1),(2,1,-4),(2,2,-3),(3,0,2),(3,3,-3)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,1),(1,3,-2),(2,0,-1),(2,1,-3),(2,2,-1),(3,0,2),(3,2,-1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,1,-2),(2,2,-1),(3,0,1),(3,3,-1)]),
  .inl (0,0,4,3,[(1,1,1),(1,2,1),(1,3,2),(2,0,2),(2,1,1),(3,0,1)]),
  .inl (0,0,1,6,[(1,1,-5),(1,2,1),(1,3,-4),(2,0,-1),(2,1,-5),(2,2,-3),(3,0,4),(3,2,-3)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb226valid : sweep orb226 reps3 (extensions orb226 pool) orb226data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb226step : advance orb226 reps3 :=
  step pool_mem (by simp [orb226]) (by decide +kernel) orb226valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb227 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,4,0,2],![3,2,0,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb227data : List Witness := [
  .inl (0,0,1,7,[(1,1,-2),(1,2,3),(1,3,4),(2,0,3),(2,1,-2),(2,2,-4),(2,3,-3),(3,2,-1)]),
  .inr (6,3,![3,2,0,4,1]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,3),(1,3,4),(2,0,4),(2,1,-1),(2,2,-4),(2,3,-3),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb227valid : sweep orb227 reps3 (extensions orb227 pool) orb227data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb227step : advance orb227 reps3 :=
  step pool_mem (by simp [orb227]) (by decide +kernel) orb227valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb228 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,4,0,2],![4,0,3,2,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb228data : List Witness := [
  .inr (13,2,![1,0,3,2,4]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(2,3,-4),(3,0,2)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,7,[(1,1,-2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(2,3,-4),(3,0,2)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,1,-2),(2,2,-1),(2,3,-2),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,1,-2),(2,2,-1),(2,3,-2),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb228valid : sweep orb228 reps3 (extensions orb228 pool) orb228data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb228step : advance orb228 reps3 :=
  step pool_mem (by simp [orb228]) (by decide +kernel) orb228valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb229 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,4,0,3,2],![4,2,1,3,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb229data : List Witness := [
  .inl (0,0,1,5,[(1,1,-3),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(3,0,4),(3,2,2)]),
  .inl (0,0,1,3,[(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(3,0,2),(3,2,1)]),
  .inr (14,3,![3,1,2,4,0]),
  .inr (15,3,![1,4,3,0,2]),
  .inl (0,0,1,3,[(1,2,-2),(2,0,2),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,-5),(1,3,-1),(2,0,5),(2,1,-1),(2,2,2),(3,0,4),(3,2,2)]),
  .inl (0,0,1,5,[(1,1,1),(1,2,-1),(1,3,1),(2,0,3),(2,1,-1),(2,2,2),(3,0,2),(3,1,-2)]),
  .inl (0,0,1,3,[(1,2,-1),(1,3,1),(2,0,1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,1),(1,2,-3),(1,3,1),(2,0,3),(2,1,-3),(2,2,2),(3,0,4),(3,2,2)]),
  .inl (0,0,1,7,[(1,1,-1),(1,2,-3),(1,3,1),(2,0,3),(2,1,-1),(3,0,4),(3,2,2)]),
  .inl (0,0,1,3,[(1,2,-2),(2,0,2),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-3),(1,3,1),(2,0,3),(2,1,1),(2,2,2),(3,2,-2),(3,3,-4)]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,3),(2,1,1),(2,2,2),(3,0,2),(3,1,-2)]),
  .inr (21,0,![3,1,4,2,0]),
  .inl (0,0,1,5,[(1,1,1),(1,2,-1),(1,3,3),(2,0,5),(2,1,-3),(3,2,-2),(3,3,-4)]),
  .inl (0,0,1,5,[(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-2),(3,0,2),(3,3,-2)]),
  .inr (15,3,![4,1,0,3,2]),
  .inr (21,0,![0,4,1,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb229valid : sweep orb229 reps3 (extensions orb229 pool) orb229data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb229step : advance orb229 reps3 :=
  step pool_mem (by simp [orb229]) (by decide +kernel) orb229valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb230 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,0,4,2,3],![4,3,0,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb230data : List Witness := [
  .inr (2,3,![0,1,4,2,3]),
  .inl (0,0,1,7,[(1,1,-3),(1,2,2),(1,3,1),(2,0,3),(2,1,-1),(2,2,-1),(2,3,1),(3,0,3)]),
  .inl (0,0,1,7,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-1),(2,2,-1),(2,3,1),(3,0,3)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb230valid : sweep orb230 reps3 (extensions orb230 pool) orb230data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb230step : advance orb230 reps3 :=
  step pool_mem (by simp [orb230]) (by decide +kernel) orb230valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb231 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,2,4,0,3],![2,4,3,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb231data : List Witness := [
  .inl (0,0,1,7,[(1,2,1),(1,3,-1),(2,0,5),(2,2,1),(2,3,2),(3,0,2),(3,1,-2)]),
  .inl (0,0,1,3,[(1,2,1),(2,0,2),(2,3,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,5,[(1,2,3),(1,3,1),(2,0,3),(2,2,-1),(3,0,2),(3,1,-2)]),
  .inr (17,3,![0,1,3,4,2]),
  .inl (0,0,1,5,[(1,2,-1),(1,3,-3),(2,0,3),(2,2,3),(2,3,2),(3,1,-4),(3,2,-2)]),
  .inr (22,0,![1,2,4,0,3]),
  .inl (0,0,1,5,[(1,1,2),(1,2,3),(1,3,1),(2,0,5),(2,2,-1),(3,1,-4),(3,3,-2)]),
  .inl (0,0,1,3,[(2,0,2),(2,3,1),(3,1,-2),(3,3,-1)]),
  .inr (18,3,![2,1,4,3,0]),
  .inl (0,0,1,3,[(1,3,-1),(2,0,2),(2,2,1),(2,3,1),(3,0,1),(3,1,-1)]),
  .inr (17,3,![1,0,2,4,3]),
  .inl (0,0,1,7,[(1,2,1),(1,3,-1),(2,0,5),(2,2,1),(2,3,2),(3,0,2),(3,1,-2)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,-2),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,4),(3,3,2)]),
  .inl (0,0,1,5,[(1,2,-1),(1,3,-3),(2,0,3),(2,2,1),(2,3,2),(3,0,2),(3,1,-2)]),
  .inl (0,0,1,5,[(1,2,-1),(1,3,-3),(2,0,3),(2,2,-1),(2,3,2),(3,0,4),(3,2,2)]),
  .inr (22,0,![0,1,2,3,4]),
  .inl (0,0,1,5,[(1,2,1),(1,3,-1),(2,0,3),(2,2,-1),(3,0,2),(3,1,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb231valid : sweep orb231 reps3 (extensions orb231 pool) orb231data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb231step : advance orb231 reps3 :=
  step pool_mem (by simp [orb231]) (by decide +kernel) orb231valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb232 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,3,4,0,2],![2,0,3,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb232data : List Witness := [
  .inl (0,0,1,7,[(1,1,2),(1,2,3),(1,3,1),(2,0,3),(2,1,-4),(2,2,-1),(2,3,-2),(3,1,-2)]),
  .inl (0,0,1,3,[(1,1,1),(1,2,1),(2,0,1),(2,1,-2),(2,3,-1),(3,1,-1)]),
  .inl (0,0,1,3,[(1,1,1),(1,2,1),(2,0,1),(2,1,-2),(2,3,-1),(3,1,-1)]),
  .inl (0,0,1,3,[(1,1,1),(1,2,2),(2,0,2),(2,1,-2),(2,3,-1),(3,3,1)]),
  .inl (0,0,1,7,[(1,1,2),(1,2,3),(1,3,1),(2,0,3),(2,1,-4),(2,2,-1),(2,3,-2),(3,1,-2)]),
  .inl (0,0,1,3,[(1,1,1),(1,2,1),(2,0,1),(2,1,-2),(2,3,-1),(3,1,-1)]),
  .inl (0,0,1,3,[(1,1,2),(1,2,2),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-2),(3,2,1)]),
  .inr (12,2,![3,1,0,2,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb232valid : sweep orb232 reps3 (extensions orb232 pool) orb232data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb232step : advance orb232 reps3 :=
  step pool_mem (by simp [orb232]) (by decide +kernel) orb232valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb233 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,3,4,0,2],![4,2,3,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb233data : List Witness := [
  .inl (0,0,1,7,[(1,1,-3),(1,2,3),(1,3,2),(2,0,3),(2,1,-1),(2,2,-2),(3,0,4)]),
  .inr (8,3,![2,3,1,4,0]),
  .inl (0,0,1,7,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-1),(2,2,-2),(3,0,4)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb233valid : sweep orb233 reps3 (extensions orb233 pool) orb233data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb233step : advance orb233 reps3 :=
  step pool_mem (by simp [orb233]) (by decide +kernel) orb233valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb234 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,4,0,3,2],![2,0,4,3,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb234data : List Witness := [
  .inl (0,0,1,3,[(1,2,1),(1,3,1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,5,[(1,1,1),(1,2,3),(1,3,1),(2,0,3),(2,1,-1),(2,2,-1),(3,0,1),(3,1,-2)]),
  .inr (20,3,![4,0,1,3,2]),
  .inr (22,0,![3,4,2,0,1]),
  .inl (0,0,1,5,[(1,1,2),(1,2,3),(1,3,1),(2,0,3),(2,1,-4),(2,2,-2),(3,2,3),(3,3,2)]),
  .inl (0,0,1,5,[(1,1,2),(1,2,3),(1,3,1),(2,0,3),(2,1,-2),(2,2,-2),(3,1,-2),(3,2,1)]),
  .inl (0,0,1,3,[(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(3,1,-1),(3,2,1)]),
  .inr (19,3,![2,0,3,1,4]),
  .inr (22,0,![0,1,2,3,4]),
  .inr (20,3,![1,3,4,0,2]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,3),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,3),(3,3,2)]),
  .inl (0,0,1,2,[(1,2,1),(2,0,1),(2,1,-1),(3,0,1),(3,3,1)]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,-2),(1,3,-2),(2,0,1),(2,1,-1),(2,2,1),(3,0,3),(3,1,-2)]),
  .inl (0,0,1,2,[(1,1,1),(1,2,1),(1,3,1),(2,1,-2),(2,2,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,5,[(1,1,1),(2,0,1),(2,1,-3),(2,2,-1),(3,0,3),(3,2,2)]),
  .inl (0,0,1,7,[(1,1,2),(1,2,4),(1,3,1),(2,0,1),(2,1,-5),(2,2,-2),(3,0,4),(3,3,3)]),
  .inl (0,0,1,7,[(1,1,2),(1,2,4),(1,3,1),(2,0,4),(2,1,-2),(2,2,-2),(3,0,1),(3,1,-3)]),
  .inl (0,0,1,5,[(1,1,1),(1,2,2),(2,0,3),(2,1,-1),(2,2,-1),(3,0,1),(3,1,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb234valid : sweep orb234 reps3 (extensions orb234 pool) orb234data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb234step : advance orb234 reps3 :=
  step pool_mem (by simp [orb234]) (by decide +kernel) orb234valid

end Tail5.Orb

namespace Tail5.Orb

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
lemma in_final {g : Block} (h : Fits g) (m : g ∈ reps3) : ∃ n, Cert.Exact (Cert.table n) := by
  have a (n : Fin 23) : distinctRows (Cert.table n) = true := by
    fin_cases n <;> decide +kernel
  simp only [reps3,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨0,terminal (distinct_sound (a 0)) h⟩
  · exact ⟨1,terminal (distinct_sound (a 1)) h⟩
  · exact ⟨2,terminal (distinct_sound (a 2)) h⟩
  · exact ⟨3,terminal (distinct_sound (a 3)) h⟩
  · exact ⟨4,terminal (distinct_sound (a 4)) h⟩
  · exact ⟨5,terminal (distinct_sound (a 5)) h⟩
  · exact ⟨6,terminal (distinct_sound (a 6)) h⟩
  · exact ⟨7,terminal (distinct_sound (a 7)) h⟩
  · exact ⟨8,terminal (distinct_sound (a 8)) h⟩
  · exact ⟨9,terminal (distinct_sound (a 9)) h⟩
  · exact ⟨10,terminal (distinct_sound (a 10)) h⟩
  · exact ⟨11,terminal (distinct_sound (a 11)) h⟩
  · exact ⟨12,terminal (distinct_sound (a 12)) h⟩
  · exact ⟨13,terminal (distinct_sound (a 13)) h⟩
  · exact ⟨14,terminal (distinct_sound (a 14)) h⟩
  · exact ⟨15,terminal (distinct_sound (a 15)) h⟩
  · exact ⟨16,terminal (distinct_sound (a 16)) h⟩
  · exact ⟨17,terminal (distinct_sound (a 17)) h⟩
  · exact ⟨18,terminal (distinct_sound (a 18)) h⟩
  · exact ⟨19,terminal (distinct_sound (a 19)) h⟩
  · exact ⟨20,terminal (distinct_sound (a 20)) h⟩
  · exact ⟨21,terminal (distinct_sound (a 21)) h⟩
  · exact ⟨22,terminal (distinct_sound (a 22)) h⟩

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
lemma advance3 : ∀ g ∈ reps2, advance g reps3 := by
  intro g hg
  simp only [reps2,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact orb200step
  · exact orb201step
  · exact orb202step
  · exact orb203step
  · exact orb204step
  · exact orb205step
  · exact orb206step
  · exact orb207step
  · exact orb208step
  · exact orb209step
  · exact orb210step
  · exact orb211step
  · exact orb212step
  · exact orb213step
  · exact orb214step
  · exact orb215step
  · exact orb216step
  · exact orb217step
  · exact orb218step
  · exact orb219step
  · exact orb220step
  · exact orb221step
  · exact orb222step
  · exact orb223step
  · exact orb224step
  · exact orb225step
  · exact orb226step
  · exact orb227step
  · exact orb228step
  · exact orb229step
  · exact orb230step
  · exact orb231step
  · exact orb232step
  · exact orb233step
  · exact orb234step

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
lemma advance2 : ∀ g ∈ reps1, advance g reps2 := by
  intro g hg
  simp only [reps1,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact orb100step
  · exact orb101step
  · exact orb102step
  · exact orb103step
  · exact orb104step
  · exact orb105step
  · exact orb106step
  · exact orb107step
  · exact orb108step
  · exact orb109step
  · exact orb110step
  · exact orb111step

end Tail5.Orb
namespace Tail5
open Orb
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem cover (h : Tail true) : ∃ n : Fin 23, Cert.Exact (Cert.table n) := by
  obtain ⟨g,hg,hf⟩ := glue (glue orb000step advance2) advance3 (tail_start h)
  exact in_final hf hg
end Tail5

namespace Tail5.Cert
open Function

structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def ev (A B C D : ℚ) (v : V) : ℚ := v.a*A+v.b*B+v.c*C+v.d*D

def sub (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def cmb (a b : ℤ) (x y : V) : V :=
  ⟨a*x.a-b*y.a,a*x.b-b*y.b,a*x.c-b*y.c,a*x.d-b*y.d⟩
def cut (r x : V) : V :=
  if r.a != 0 then cmb r.a x.a x r else
  if r.b != 0 then cmb r.b x.b x r else
  if r.c != 0 then cmb r.c x.c x r else
  if r.d != 0 then cmb r.d x.d x r else x

def zero (x : V) : Bool := x.a == 0 && x.b == 0 && x.c == 0 && x.d == 0

lemma ev_sub (A B C D : ℚ) (x y : V) :
    ev A B C D (sub x y) = ev A B C D x - ev A B C D y := by
  simp [sub,ev]
  ring

lemma ev_cmb (A B C D : ℚ) (a b : ℤ) (x y : V) :
    ev A B C D (cmb a b x y) = a*ev A B C D x-b*ev A B C D y := by
  simp [cmb,ev]
  ring

lemma cut_sound (A B C D : ℚ) (r : V) (h : ev A B C D r = 0) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ x, ev A B C D (cut r x) = k * ev A B C D x := by
  by_cases ha : r.a = 0
  · by_cases hb : r.b = 0
    · by_cases hc : r.c = 0
      · by_cases hd : r.d = 0
        · exact ⟨1, one_ne_zero, fun x => by simp [cut,ha,hb,hc,hd]⟩
        · exact ⟨r.d, by exact_mod_cast hd, fun x => by simp [cut,ha,hb,hc,hd,ev_cmb,h]⟩
      · exact ⟨r.c, by exact_mod_cast hc, fun x => by simp [cut,ha,hb,hc,ev_cmb,h]⟩
    · exact ⟨r.b, by exact_mod_cast hb, fun x => by simp [cut,ha,hb,ev_cmb,h]⟩
  · exact ⟨r.a, by exact_mod_cast ha, fun x => by simp [cut,ha,ev_cmb,h]⟩

def reduce (x y z : V) (u : V) : V :=
  let r := sub x y
  cut (cut r (sub x z)) (cut r u)

lemma reduce_sound (A B C D : ℚ) (x y z : V)
    (h : ev A B C D x = ev A B C D y)
    (h' : ev A B C D x = ev A B C D z) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ u, ev A B C D (reduce x y z u) = k * ev A B C D u := by
  obtain ⟨a,ha,ea⟩ := cut_sound A B C D (sub x y) (by rw [ev_sub,h,sub_self])
  obtain ⟨b,hb,eb⟩ := cut_sound A B C D (cut (sub x y) (sub x z))
    (by rw [ea,ev_sub,h',sub_self,mul_zero])
  exact ⟨b*a,mul_ne_zero hb ha, fun u => by rw [reduce,eb,ea,mul_assoc]⟩

abbrev Rows := Fin 4 → List V

def rotate (h : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if h = 0 then (1,2,3) else if h = 1 then (0,2,3) else if h = 2 then (0,1,3) else (0,1,2)

def avoid (A B C D : ℚ) (xs : List V) : Prop :=
  ∀ x ∈ xs, ev A B C D x ≠ 0

def incident (A B C D : ℚ) (r : Rows) (h : Fin 4) : Prop :=
  ∃ k : ℚ, ∀ i, (∃ x ∈ r i, ev A B C D x = k) ↔ i ≠ h

/- Each obligation chooses one occurrence in each of three rows.
   The three values coincide; the omitted row must avoid their common value. -/
structure Choice where
  x : V
  y : V
  z : V
  other : List V

def Choice.sol (t : V → ℚ) (q : Choice) : Prop :=
  t q.x = t q.y ∧ t q.x = t q.z ∧ ∀ a ∈ q.other, t q.x ≠ t a

def Choice.next (q : Choice) (bad : List V) : List V :=
  (q.other.map (sub q.x) ++ bad).map (reduce q.x q.y q.z)

def Choice.push (q : Choice) (f : V → V) : Choice :=
  ⟨f q.x,f q.y,f q.z,q.other.map f⟩

def choices (r : Rows) (bad : List V) (j : Fin 4) : List Choice :=
  let h := rotate j
  (r h.1).flatMap fun x =>
  (r h.2.1).flatMap fun y =>
  (r h.2.2).filterMap fun z =>
    let q : Choice := ⟨x,y,z,r j⟩
    if (q.next bad).any zero then none else some q

lemma avoid_nonzero {A B C D : ℚ} {bad : List V} (ha : avoid A B C D bad) :
    bad.any zero = false := by
  apply Bool.eq_false_iff.mpr
  intro hn
  obtain ⟨v,hv,hzv⟩ := List.any_eq_true.mp hn
  simp [zero] at hzv
  exact ha v hv (by simp [ev,hzv.1.1.1,hzv.1.1.2,hzv.1.2,hzv.2])

lemma next_sound {A B C D : ℚ} {q : Choice} {bad : List V}
    (ha : avoid A B C D bad) (hq : q.sol (ev A B C D)) :
    avoid A B C D (q.next bad) := by
  obtain ⟨a,ane,e⟩ := reduce_sound A B C D q.x q.y q.z hq.1 hq.2.1
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  rw [e]
  apply mul_ne_zero ane
  rcases List.mem_append.mp hw with hw|hw
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    rw [ev_sub]
    exact sub_ne_zero.mpr (hq.2.2 u hu)
  exact ha w hw

lemma choose_sound {A B C D : ℚ} {bad : List V} {r : Rows} {j : Fin 4}
    (ha : avoid A B C D bad) (hc : incident A B C D r j) :
    ∃ q ∈ choices r bad j, q.sol (ev A B C D) := by
  obtain ⟨k,hk⟩ := hc
  have hh := (show ∀ i : Fin 4, (rotate i).1 ≠ i ∧ (rotate i).2.1 ≠ i ∧ (rotate i).2.2 ≠ i
    from by decide) j
  obtain ⟨x,hx,ex⟩ := (hk _).mpr hh.1
  obtain ⟨y,hy,ey⟩ := (hk _).mpr hh.2.1
  obtain ⟨z,hz,ez⟩ := (hk _).mpr hh.2.2
  let q : Choice := ⟨x,y,z,r j⟩
  have hq : q.sol (ev A B C D) := by
    refine ⟨ex.trans ey.symm, ex.trans ez.symm, ?_⟩
    intro v hv eq
    exact (hk _).mp ⟨v,hv,eq.symm.trans ex⟩ rfl
  refine ⟨q,?_,hq⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_filterMap.mpr ⟨z,hz,?_⟩⟩⟩
  change (if (q.next bad).any zero then none else some q) = some q
  simp [avoid_nonzero (next_sound ha hq)]

def walk (bad : List V) : ℕ → List (List Choice) → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,M :: ms => M.any fun q =>
      let b := q.next bad
      !(b.any zero) && walk b n (ms.map fun s => s.map (fun t => t.push (reduce q.x q.y q.z)))

lemma walk_sound {A B C D : ℚ} {bad : List V} (ms : List (List Choice)) (n : ℕ)
    (ha : avoid A B C D bad)
    (hc : ∀ M ∈ ms, ∃ q ∈ M, q.sol (ev A B C D)) :
    walk bad n ms = true := by
  induction n generalizing bad ms with
  | zero => rfl
  | succ n ih =>
    cases ms with
    | nil => rfl
    | cons M ms =>
      obtain ⟨q,hq,hs⟩ := hc M (List.mem_cons_self ..)
      rw [walk]
      apply List.any_eq_true.mpr
      refine ⟨q,hq,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · simp [avoid_nonzero (next_sound ha hs)]
      · apply ih _ (next_sound ha hs)
        intro N hn
        obtain ⟨B',hb,rfl⟩ := List.mem_map.mp hn
        obtain ⟨a,ha',ht⟩ := hc B' (List.mem_cons_of_mem _ hb)
        obtain ⟨r,hr,er⟩ := reduce_sound A B C D q.x q.y q.z hs.1 hs.2.1
        refine ⟨_,List.mem_map.mpr ⟨a,ha',rfl⟩,?_⟩
        refine ⟨by simp only [Choice.push,er,ht.1],by simp only [Choice.push,er,ht.2.1],?_⟩
        intro v hv
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
        rw [Choice.push, er, er]
        exact fun eq => ht.2.2 u hu (mul_left_cancel₀ hr eq)

def search (r : Rows) (bad : List V) (hs : List (Fin 4)) : Bool :=
  walk bad hs.length (hs.map (choices r bad))

lemma search_sound (A B C D : ℚ) (r : Rows) (bad : List V) (hs : List (Fin 4))
    (ha : avoid A B C D bad) (hc : ∀ i ∈ hs, incident A B C D r i) :
    search r bad hs = true := by
  apply walk_sound _ _ ha
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact choose_sound ha (hc i hi)

def sumV (x y : V) : V := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
lemma ev_sum (A B C D : ℚ) (x y : V) :
    ev A B C D (sumV x y) = ev A B C D x + ev A B C D y := by
  simp [sumV,ev]
  ring

def cells (f : Fin 5 → V) : List V := [f 0,f 1,f 2,f 3,f 4]

lemma mem_cells (v : V) (f : Fin 5 → V) : v ∈ cells f ↔ ∃ i, f i = v := by
  simp [cells]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp

def bans (f : Fin 5 → V) : List V :=
  [sub (f 0) (f 1),sub (f 0) (f 2),sub (f 0) (f 3),sub (f 0) (f 4),
   sub (f 1) (f 2),sub (f 1) (f 3),sub (f 1) (f 4),
   sub (f 2) (f 3),sub (f 2) (f 4),sub (f 3) (f 4)]

lemma bans_sound {A B C D : ℚ} {f : Fin 5 → V} {v : Fin 5 → ℚ} (h : Injective v)
    (e : ∀ i, ev A B C D (f i) = v i - v 0) : avoid A B C D (bans f) := by
  have diff (i j : Fin 5) (ne : i ≠ j) : ev A B C D (sub (f i) (f j)) ≠ 0 := by
    rw [ev_sub,e,e]
    exact sub_ne_zero.mpr (fun h0 => ne (h (sub_left_inj.mp h0)))
  intro r hr
  simp only [bans,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact diff _ _ (by decide)

def check (p : Fin 4 → Fin 5 → Fin 5) (x y z : Fin 5 → V) (order : List (Fin 4)) : Bool :=
  search (fun h => cells (fun i => sumV (z i) (y (p h i))))
    (bans z ++ bans y ++ bans x ++ bans (fun i => sumV (x i) (y i))) order

theorem reject (p : Fin 4 → Fin 5 → Fin 5) (x y z : Fin 5 → V) (order : List (Fin 4))
    (test : check p x y z order = false)
    (X Y Z : Fin 5 → ℚ) (hX : Injective X) (hY : Injective Y) (hZ : Injective Z)
    (hU : Injective (fun i => X i + Y i))
    (labels : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p h i) = k) ↔ h ≠ j)
    (A B C D : ℚ)
    (ex : ∀ i, ev A B C D (x i) = X i - X 0)
    (ey : ∀ i, ev A B C D (y i) = Y i - Y 0)
    (ez : ∀ i, ev A B C D (z i) = Z i - Z 0) : False := by
  let R : Rows := fun h => cells (fun i => sumV (z i) (y (p h i)))
  let b := bans z ++ bans y ++ bans x ++ bans (fun i => sumV (x i) (y i))
  have bu := bans_sound (f := fun i => sumV (x i) (y i)) (A := A) (B := B)
    (C := C) (D := D) hU (fun i => by rw [ev_sum,ex,ey]; ring)
  have hb : avoid A B C D b := by
    intro v hv
    simp only [b,List.mem_append] at hv
    rcases hv with ((h|h)|h)|h
    · exact bans_sound hZ ez v h
    · exact bans_sound hY ey v h
    · exact bans_sound hX ex v h
    · exact bu v h
  have hcol : ∀ i ∈ order, incident A B C D R i := by
    intro j _
    obtain ⟨k,hk⟩ := labels j
    refine ⟨k - (Z 0 + Y 0),?_⟩
    intro h
    refine Iff.trans ?_ (hk h)
    simp only [R,mem_cells]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,he⟩
      rw [ev_sum,ez,ey] at he
      exact ⟨i,by exact sub_left_inj.mp (show Z i + Y (p h i) - (Z 0 + Y 0) = k - (Z 0 + Y 0) by rw [← he];ring)⟩
    · rintro ⟨i,he⟩
      exact ⟨_,⟨i,rfl⟩,by rw [ev_sum,ez,ey,← he];ring⟩
  exact Bool.false_ne_true (test.symm.trans (search_sound _ _ _ _ R b order hb hcol))


private def x00 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨2,-2,0,0⟩,⟨4,-4,0,0⟩,⟨2,-3,0,0⟩]
private def y00 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨2,-1,0,0⟩,⟨2,0,0,0⟩,⟨0,1,0,0⟩,⟨0,2,0,0⟩]
private def z00 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,0,-1⟩,⟨0,0,2,-2⟩,⟨0,0,4,-4⟩,⟨0,0,2,-3⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check00 : check p00 x00 y00 z00 [1, 3, 0, 2] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject00 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p00 h i) = X (s00 h i) + Y (s00 h i))
    (h1 : ∀ h i, Z i + W (p00 h i) = Z (s00 h i) + W (s00 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p00 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e021 := h0 2 1
  change X 1 + Y 2 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 1 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 4 = X 2 + Y 2 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 1 + Y 1 at e024
  have e030 := h0 3 0
  change X 0 + Y 1 = X 4 + Y 4 at e030
  have e031 := h0 3 1
  change X 1 + Y 3 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 0 = X 1 + Y 1 at e032
  have e033 := h0 3 3
  change X 3 + Y 4 = X 2 + Y 2 at e033
  have e034 := h0 3 4
  change X 4 + Y 2 = X 3 + Y 3 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 1 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 4 = Z 2 + W 2 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 1 + W 1 at e124
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 4 + W 4 at e130
  have e131 := h1 3 1
  change Z 1 + W 3 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 0 = Z 1 + W 1 at e132
  have e133 := h1 3 3
  change Z 3 + W 4 = Z 2 + W 2 at e133
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 3 + W 3 at e134
  apply reject p00 x00 y00 z00 _ check00 X Y Z hx hy hz hu hc ((Y 2 - Y 0) / 2) ((Y 4 - Y 0) / 2) ((W 2 - W 0) / 2) ((W 4 - W 0) / 2)
  · intro i
    fin_cases i <;> norm_num [x00,ev] <;>
      linarith! only [e012, e013, e014, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y00,ev] <;>
      linarith! only [e012, e013, e014, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z00,ev] <;>
      linarith! only [e112, e113, e114, e121, e122, e123, e124, e130, e131, e132, e133, e134]
private def x01 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨1,-1,0,0⟩,⟨3,-2,0,0⟩,⟨2,-2,0,0⟩]
private def y01 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨3,-1,0,0⟩,⟨2,0,0,0⟩,⟨1,0,0,0⟩,⟨0,1,0,0⟩]
private def z01 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,0,-1⟩,⟨0,0,1,-1⟩,⟨0,0,3,-2⟩,⟨0,0,2,-2⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check01 : check p01 x01 y01 z01 [1, 0, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject01 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p01 h i) = X (s01 h i) + Y (s01 h i))
    (h1 : ∀ h i, Z i + W (p01 h i) = Z (s01 h i) + W (s01 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p01 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e021 := h0 2 1
  change X 1 + Y 2 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 1 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 4 = X 2 + Y 2 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 1 + Y 1 at e024
  have e030 := h0 3 0
  change X 0 + Y 1 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 3 = X 4 + Y 4 at e032
  have e033 := h0 3 3
  change X 3 + Y 0 = X 1 + Y 1 at e033
  have e034 := h0 3 4
  change X 4 + Y 2 = X 3 + Y 3 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 1 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 4 = Z 2 + W 2 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 1 + W 1 at e124
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 4 + W 4 at e132
  have e133 := h1 3 3
  change Z 3 + W 0 = Z 1 + W 1 at e133
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 3 + W 3 at e134
  apply reject p01 x01 y01 z01 _ check01 X Y Z hx hy hz hu hc ((Y 3 - Y 0) / 1) ((Y 4 - Y 0) / 1) ((W 3 - W 0) / 1) ((W 4 - W 0) / 1)
  · intro i
    fin_cases i <;> norm_num [x01,ev] <;>
      linarith! only [e012, e013, e014, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y01,ev] <;>
      linarith! only [e012, e013, e014, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z01,ev] <;>
      linarith! only [e112, e113, e114, e121, e122, e123, e124, e130, e131, e132, e133, e134]
private def x02 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,0,0,0⟩,⟨-4,0,0,0⟩,⟨-5,0,0,0⟩,⟨-6,0,0,0⟩]
private def y02 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨3,0,0,0⟩,⟨2,0,0,0⟩,⟨4,0,0,0⟩]
private def z02 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-3,0,0⟩,⟨0,-4,0,0⟩,⟨0,-5,0,0⟩,⟨0,-6,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check02 : check p02 x02 y02 z02 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject02 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p02 h i) = X (s02 h i) + Y (s02 h i))
    (h1 : ∀ h i, Z i + W (p02 h i) = Z (s02 h i) + W (s02 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p02 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 3 + Y 3 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 4 + Y 4 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 1 + Y 1 at e024
  have e030 := h0 3 0
  change X 0 + Y 1 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 2 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 0 = X 1 + Y 1 at e032
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 3 + W 3 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 4 + W 4 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 1 + W 1 at e124
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 2 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 0 = Z 1 + W 1 at e132
  apply reject p02 x02 y02 z02 _ check02 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 4) ((W 4 - W 0) / 4) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x02,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032]
  · intro i
    fin_cases i <;> norm_num [y02,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032]
  · intro i
    fin_cases i <;> norm_num [z02,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e123, e124, e130, e131, e132]
private def x03 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨-5,0,0,0⟩,⟨-4,0,0,0⟩,⟨-3,0,0,0⟩]
private def y03 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,0,0,0⟩,⟨2,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩]
private def z03 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,-5,0,0⟩,⟨0,-4,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check03 : check p03 x03 y03 z03 [1, 0, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject03 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p03 h i) = X (s03 h i) + Y (s03 h i))
    (h1 : ∀ h i, Z i + W (p03 h i) = Z (s03 h i) + W (s03 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p03 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 3 + Y 3 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 1 + Y 1 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 4 + Y 4 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 0 + Y 0 at e024
  have e030 := h0 3 0
  change X 0 + Y 1 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 3 = X 4 + Y 4 at e032
  have e033 := h0 3 3
  change X 3 + Y 0 = X 1 + Y 1 at e033
  have e034 := h0 3 4
  change X 4 + Y 2 = X 3 + Y 3 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 3 + W 3 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 1 + W 1 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 4 + W 4 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 0 + W 0 at e124
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 4 + W 4 at e132
  have e133 := h1 3 3
  change Z 3 + W 0 = Z 1 + W 1 at e133
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 3 + W 3 at e134
  apply reject p03 x03 y03 z03 _ check03 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 1) ((W 4 - W 0) / 1) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x03,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y03,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z03,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e123, e124, e130, e131, e132, e133, e134]
private def x04 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-3,0,0⟩,⟨2,-3,0,0⟩,⟨2,-2,0,0⟩,⟨2,-4,0,0⟩]
private def y04 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨2,0,0,0⟩,⟨0,3,0,0⟩,⟨0,1,0,0⟩,⟨0,2,0,0⟩]
private def z04 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,0,-3⟩,⟨0,0,2,-3⟩,⟨0,0,2,-2⟩,⟨0,0,2,-4⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check04 : check p04 x04 y04 z04 [0, 2, 1, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject04 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p04 h i) = X (s04 h i) + Y (s04 h i))
    (h1 : ∀ h i, Z i + W (p04 h i) = Z (s04 h i) + W (s04 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p04 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e030 := h0 3 0
  change X 0 + Y 1 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 2 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 4 = X 3 + Y 3 at e032
  have e033 := h0 3 3
  change X 3 + Y 0 = X 4 + Y 4 at e033
  have e034 := h0 3 4
  change X 4 + Y 3 = X 1 + Y 1 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 2 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 4 = Z 3 + W 3 at e132
  have e133 := h1 3 3
  change Z 3 + W 0 = Z 4 + W 4 at e133
  have e134 := h1 3 4
  change Z 4 + W 3 = Z 1 + W 1 at e134
  apply reject p04 x04 y04 z04 _ check04 X Y Z hx hy hz hu hc ((Y 1 - Y 0) / 2) ((Y 4 - Y 0) / 2) ((W 1 - W 0) / 2) ((W 4 - W 0) / 2)
  · intro i
    fin_cases i <;> norm_num [x04,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y04,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z04,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e130, e131, e132, e133, e134]
private def x05 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,-1,0,0⟩,⟨-4,2,0,0⟩,⟨-3,1,0,0⟩,⟨-2,0,0,0⟩]
private def y05 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,3,0,0⟩,⟨1,1,0,0⟩,⟨2,0,0,0⟩,⟨0,2,0,0⟩]
private def z05 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,-1,-1⟩,⟨0,0,-4,2⟩,⟨0,0,-3,1⟩,⟨0,0,-2,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check05 : check p05 x05 y05 z05 [0, 2, 1, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject05 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p05 h i) = X (s05 h i) + Y (s05 h i))
    (h1 : ∀ h i, Z i + W (p05 h i) = Z (s05 h i) + W (s05 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p05 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e030 := h0 3 0
  change X 0 + Y 1 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 3 + Y 3 at e031
  have e032 := h0 3 2
  change X 2 + Y 0 = X 1 + Y 1 at e032
  have e033 := h0 3 3
  change X 3 + Y 2 = X 4 + Y 4 at e033
  have e034 := h0 3 4
  change X 4 + Y 3 = X 0 + Y 0 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 3 + W 3 at e131
  have e132 := h1 3 2
  change Z 2 + W 0 = Z 1 + W 1 at e132
  have e133 := h1 3 3
  change Z 3 + W 2 = Z 4 + W 4 at e133
  have e134 := h1 3 4
  change Z 4 + W 3 = Z 0 + W 0 at e134
  apply reject p05 x05 y05 z05 _ check05 X Y Z hx hy hz hu hc ((Y 3 - Y 0) / 2) ((Y 4 - Y 0) / 2) ((W 3 - W 0) / 2) ((W 4 - W 0) / 2)
  · intro i
    fin_cases i <;> norm_num [x05,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y05,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z05,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e130, e131, e132, e133, e134]
private def x06 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-4,0,0,0⟩,⟨-1,0,0,0⟩,⟨-3,0,0,0⟩,⟨-2,0,0,0⟩]
private def y06 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨5,0,0,0⟩,⟨6,0,0,0⟩]
private def z06 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-4,0,0⟩,⟨0,-1,0,0⟩,⟨0,-3,0,0⟩,⟨0,-2,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check06 : check p06 x06 y06 z06 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject06 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p06 h i) = X (s06 h i) + Y (s06 h i))
    (h1 : ∀ h i, Z i + W (p06 h i) = Z (s06 h i) + W (s06 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p06 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e030 := h0 3 0
  change X 0 + Y 2 = X 4 + Y 4 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 3 + Y 3 at e031
  have e032 := h0 3 2
  change X 2 + Y 0 = X 1 + Y 1 at e032
  have e033 := h0 3 3
  change X 3 + Y 1 = X 0 + Y 0 at e033
  have e034 := h0 3 4
  change X 4 + Y 3 = X 2 + Y 2 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e130 := h1 3 0
  change Z 0 + W 2 = Z 4 + W 4 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 3 + W 3 at e131
  have e132 := h1 3 2
  change Z 2 + W 0 = Z 1 + W 1 at e132
  have e133 := h1 3 3
  change Z 3 + W 1 = Z 0 + W 0 at e133
  have e134 := h1 3 4
  change Z 4 + W 3 = Z 2 + W 2 at e134
  apply reject p06 x06 y06 z06 _ check06 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 6) ((W 4 - W 0) / 6) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x06,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y06,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z06,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e130, e131, e132, e133, e134]
private def x07 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩,⟨-2,0,0,0⟩,⟨2,0,0,0⟩]
private def y07 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨2,0,0,0⟩,⟨1,0,0,0⟩,⟨5,0,0,0⟩,⟨4,0,0,0⟩]
private def z07 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,1,0,0⟩,⟨0,-2,0,0⟩,⟨0,2,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check07 : check p07 x07 y07 z07 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject07 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p07 h i) = X (s07 h i) + Y (s07 h i))
    (h1 : ∀ h i, Z i + W (p07 h i) = Z (s07 h i) + W (s07 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p07 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e030 := h0 3 0
  change X 0 + Y 2 = X 1 + Y 1 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 3 + Y 3 at e031
  have e032 := h0 3 2
  change X 2 + Y 3 = X 4 + Y 4 at e032
  have e033 := h0 3 3
  change X 3 + Y 1 = X 0 + Y 0 at e033
  have e034 := h0 3 4
  change X 4 + Y 0 = X 2 + Y 2 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e130 := h1 3 0
  change Z 0 + W 2 = Z 1 + W 1 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 3 + W 3 at e131
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 4 + W 4 at e132
  have e133 := h1 3 3
  change Z 3 + W 1 = Z 0 + W 0 at e133
  have e134 := h1 3 4
  change Z 4 + W 0 = Z 2 + W 2 at e134
  apply reject p07 x07 y07 z07 _ check07 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 4) ((W 4 - W 0) / 4) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x07,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y07,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z07,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e130, e131, e132, e133, e134]
private def x08 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨-2,0,0,0⟩,⟨-3,0,0,0⟩,⟨-6,0,0,0⟩]
private def y08 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩,⟨-2,0,0,0⟩,⟨2,0,0,0⟩]
private def z08 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,-2,0,0⟩,⟨0,-3,0,0⟩,⟨0,-6,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check08 : check p08 x08 y08 z08 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject08 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p08 h i) = X (s08 h i) + Y (s08 h i))
    (h1 : ∀ h i, Z i + W (p08 h i) = Z (s08 h i) + W (s08 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p08 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e030 := h0 3 0
  change X 0 + Y 3 = X 1 + Y 1 at e030
  have e031 := h0 3 1
  change X 1 + Y 0 = X 2 + Y 2 at e031
  have e032 := h0 3 2
  change X 2 + Y 4 = X 0 + Y 0 at e032
  have e033 := h0 3 3
  change X 3 + Y 1 = X 4 + Y 4 at e033
  have e034 := h0 3 4
  change X 4 + Y 2 = X 3 + Y 3 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e130 := h1 3 0
  change Z 0 + W 3 = Z 1 + W 1 at e130
  have e131 := h1 3 1
  change Z 1 + W 0 = Z 2 + W 2 at e131
  have e132 := h1 3 2
  change Z 2 + W 4 = Z 0 + W 0 at e132
  have e133 := h1 3 3
  change Z 3 + W 1 = Z 4 + W 4 at e133
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 3 + W 3 at e134
  apply reject p08 x08 y08 z08 _ check08 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 2) ((W 4 - W 0) / 2) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x08,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y08,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z08,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e130, e131, e132, e133, e134]
private def x09 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨3,0,0,0⟩,⟨2,0,0,0⟩,⟨4,0,0,0⟩]
private def y09 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩,⟨3,0,0,0⟩,⟨2,0,0,0⟩]
private def z09 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,3,0,0⟩,⟨0,2,0,0⟩,⟨0,4,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check09 : check p09 x09 y09 z09 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject09 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p09 h i) = X (s09 h i) + Y (s09 h i))
    (h1 : ∀ h i, Z i + W (p09 h i) = Z (s09 h i) + W (s09 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p09 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e030 := h0 3 0
  change X 0 + Y 3 = X 1 + Y 1 at e030
  have e031 := h0 3 1
  change X 1 + Y 2 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 4 = X 3 + Y 3 at e032
  have e033 := h0 3 3
  change X 3 + Y 1 = X 4 + Y 4 at e033
  have e034 := h0 3 4
  change X 4 + Y 0 = X 2 + Y 2 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e130 := h1 3 0
  change Z 0 + W 3 = Z 1 + W 1 at e130
  have e131 := h1 3 1
  change Z 1 + W 2 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 4 = Z 3 + W 3 at e132
  have e133 := h1 3 3
  change Z 3 + W 1 = Z 4 + W 4 at e133
  have e134 := h1 3 4
  change Z 4 + W 0 = Z 2 + W 2 at e134
  apply reject p09 x09 y09 z09 _ check09 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 2) ((W 4 - W 0) / 2) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x09,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y09,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z09,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e130, e131, e132, e133, e134]
private def x10 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,1,0,0⟩,⟨0,2,0,0⟩,⟨0,-1,0,0⟩,⟨2,0,0,0⟩]
private def y10 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,1,0,0⟩,⟨0,-1,0,0⟩,⟨2,0,0,0⟩,⟨0,2,0,0⟩]
private def z10 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,0,1⟩,⟨0,0,0,2⟩,⟨0,0,0,-1⟩,⟨0,0,2,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check10 : check p10 x10 y10 z10 [0, 2, 1, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject10 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p10 h i) = X (s10 h i) + Y (s10 h i))
    (h1 : ∀ h i, Z i + W (p10 h i) = Z (s10 h i) + W (s10 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p10 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e030 := h0 3 0
  change X 0 + Y 4 = X 1 + Y 1 at e030
  have e031 := h0 3 1
  change X 1 + Y 0 = X 2 + Y 2 at e031
  have e032 := h0 3 2
  change X 2 + Y 3 = X 4 + Y 4 at e032
  have e033 := h0 3 3
  change X 3 + Y 1 = X 0 + Y 0 at e033
  have e034 := h0 3 4
  change X 4 + Y 2 = X 3 + Y 3 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e130 := h1 3 0
  change Z 0 + W 4 = Z 1 + W 1 at e130
  have e131 := h1 3 1
  change Z 1 + W 0 = Z 2 + W 2 at e131
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 4 + W 4 at e132
  have e133 := h1 3 3
  change Z 3 + W 1 = Z 0 + W 0 at e133
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 3 + W 3 at e134
  apply reject p10 x10 y10 z10 _ check10 X Y Z hx hy hz hu hc ((Y 3 - Y 0) / 2) ((Y 4 - Y 0) / 2) ((W 3 - W 0) / 2) ((W 4 - W 0) / 2)
  · intro i
    fin_cases i <;> norm_num [x10,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y10,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z10,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e130, e131, e132, e133, e134]
private def x11 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨-4,0,0,0⟩,⟨-5,0,0,0⟩,⟨-3,0,0,0⟩]
private def y11 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨1,0,0,0⟩,⟨3,0,0,0⟩,⟨2,0,0,0⟩]
private def z11 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-2,0,0⟩,⟨0,-4,0,0⟩,⟨0,-5,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check11 : check p11 x11 y11 z11 [1, 0, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject11 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p11 h i) = X (s11 h i) + Y (s11 h i))
    (h1 : ∀ h i, Z i + W (p11 h i) = Z (s11 h i) + W (s11 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p11 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 3 + Y 3 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e023 := h0 2 3
  change X 3 + Y 4 = X 2 + Y 2 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 0 + Y 0 at e024
  have e030 := h0 3 0
  change X 0 + Y 1 = X 3 + Y 3 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 3 = X 4 + Y 4 at e032
  have e033 := h0 3 3
  change X 3 + Y 2 = X 1 + Y 1 at e033
  have e034 := h0 3 4
  change X 4 + Y 0 = X 2 + Y 2 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 3 + W 3 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e123 := h1 2 3
  change Z 3 + W 4 = Z 2 + W 2 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 0 + W 0 at e124
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 3 + W 3 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 4 + W 4 at e132
  have e133 := h1 3 3
  change Z 3 + W 2 = Z 1 + W 1 at e133
  have e134 := h1 3 4
  change Z 4 + W 0 = Z 2 + W 2 at e134
  apply reject p11 x11 y11 z11 _ check11 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 2) ((W 4 - W 0) / 2) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x11,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y11,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z11,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e123, e124, e130, e131, e132, e133, e134]
private def x12 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-4,0,0,0⟩,⟨-2,0,0,0⟩,⟨-1,0,0,0⟩,⟨-3,0,0,0⟩]
private def y12 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨2,0,0,0⟩,⟨5,0,0,0⟩,⟨3,0,0,0⟩,⟨4,0,0,0⟩]
private def z12 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-4,0,0⟩,⟨0,-2,0,0⟩,⟨0,-1,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check12 : check p12 x12 y12 z12 [1, 0, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject12 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p12 h i) = X (s12 h i) + Y (s12 h i))
    (h1 : ∀ h i, Z i + W (p12 h i) = Z (s12 h i) + W (s12 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p12 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 3 + Y 3 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 1 + Y 1 at e022
  have e023 := h0 2 3
  change X 3 + Y 4 = X 2 + Y 2 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 0 + Y 0 at e024
  have e030 := h0 3 0
  change X 0 + Y 3 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 0 = X 1 + Y 1 at e032
  have e033 := h0 3 3
  change X 3 + Y 1 = X 4 + Y 4 at e033
  have e034 := h0 3 4
  change X 4 + Y 2 = X 3 + Y 3 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 3 + W 3 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 1 + W 1 at e122
  have e123 := h1 2 3
  change Z 3 + W 4 = Z 2 + W 2 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 0 + W 0 at e124
  have e130 := h1 3 0
  change Z 0 + W 3 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 0 = Z 1 + W 1 at e132
  have e133 := h1 3 3
  change Z 3 + W 1 = Z 4 + W 4 at e133
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 3 + W 3 at e134
  apply reject p12 x12 y12 z12 _ check12 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 4) ((W 4 - W 0) / 4) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x12,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y12,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z12,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e123, e124, e130, e131, e132, e133, e134]
private def x13 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨3,0,0,0⟩,⟨2,0,0,0⟩,⟨1,0,0,0⟩]
private def y13 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨4,0,0,0⟩,⟨2,0,0,0⟩,⟨1,0,0,0⟩,⟨3,0,0,0⟩]
private def z13 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-2,0,0⟩,⟨0,3,0,0⟩,⟨0,2,0,0⟩,⟨0,1,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check13 : check p13 x13 y13 z13 [1, 0, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject13 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p13 h i) = X (s13 h i) + Y (s13 h i))
    (h1 : ∀ h i, Z i + W (p13 h i) = Z (s13 h i) + W (s13 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p13 h i) = k) ↔ h ≠ j) :
    False := by
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 2 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 4 + Y 4 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 0 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 4 = X 2 + Y 2 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 1 + Y 1 at e024
  have e030 := h0 3 0
  change X 0 + Y 4 = X 3 + Y 3 at e030
  have e031 := h0 3 1
  change X 1 + Y 2 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 3 = X 4 + Y 4 at e032
  have e033 := h0 3 3
  change X 3 + Y 0 = X 1 + Y 1 at e033
  have e034 := h0 3 4
  change X 4 + Y 1 = X 2 + Y 2 at e034
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 2 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 4 + W 4 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 0 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 4 = Z 2 + W 2 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 1 + W 1 at e124
  have e130 := h1 3 0
  change Z 0 + W 4 = Z 3 + W 3 at e130
  have e131 := h1 3 1
  change Z 1 + W 2 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 4 + W 4 at e132
  have e133 := h1 3 3
  change Z 3 + W 0 = Z 1 + W 1 at e133
  have e134 := h1 3 4
  change Z 4 + W 1 = Z 2 + W 2 at e134
  apply reject p13 x13 y13 z13 _ check13 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 3) ((W 4 - W 0) / 3) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x13,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y13,ev] <;>
      linarith! only [e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z13,ev] <;>
      linarith! only [e112, e113, e114, e120, e121, e122, e123, e124, e130, e131, e132, e133, e134]
private def x14 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨-1,0,0,0⟩,⟨0,-2,0,0⟩,⟨0,-3,0,0⟩]
private def y14 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨1,-2,0,0⟩,⟨1,-1,0,0⟩,⟨1,0,0,0⟩,⟨0,1,0,0⟩]
private def z14 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,0,-1⟩,⟨0,0,-1,0⟩,⟨0,0,0,-2⟩,⟨0,0,0,-3⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check14 : check p14 x14 y14 z14 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject14 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p14 h i) = X (s14 h i) + Y (s14 h i))
    (h1 : ∀ h i, Z i + W (p14 h i) = Z (s14 h i) + W (s14 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p14 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 3 + Y 3 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 2 + Y 2 at e021
  have e022 := h0 2 2
  change X 2 + Y 3 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 1 + Y 1 at e023
  have e030 := h0 3 0
  change X 0 + Y 1 = X 3 + Y 3 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e033 := h0 3 3
  change X 3 + Y 0 = X 4 + Y 4 at e033
  have e034 := h0 3 4
  change X 4 + Y 3 = X 1 + Y 1 at e034
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 3 + W 3 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 2 + W 2 at e121
  have e122 := h1 2 2
  change Z 2 + W 3 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 1 + W 1 at e123
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 3 + W 3 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e133 := h1 3 3
  change Z 3 + W 0 = Z 4 + W 4 at e133
  have e134 := h1 3 4
  change Z 4 + W 3 = Z 1 + W 1 at e134
  apply reject p14 x14 y14 z14 _ check14 X Y Z hx hy hz hu hc ((Y 3 - Y 0) / 1) ((Y 4 - Y 0) / 1) ((W 3 - W 0) / 1) ((W 4 - W 0) / 1)
  · intro i
    fin_cases i <;> norm_num [x14,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e031, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y14,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e031, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z14,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e130, e131, e133, e134]
private def x15 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩,⟨-2,0,0,0⟩,⟨-3,0,0,0⟩]
private def y15 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,0,0,0⟩,⟨-2,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩]
private def z15 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,1,0,0⟩,⟨0,-2,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check15 : check p15 x15 y15 z15 [0, 2, 1, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject15 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p15 h i) = X (s15 h i) + Y (s15 h i))
    (h1 : ∀ h i, Z i + W (p15 h i) = Z (s15 h i) + W (s15 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p15 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 3 + Y 3 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 2 + Y 2 at e021
  have e022 := h0 2 2
  change X 2 + Y 3 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 1 + Y 1 at e023
  have e030 := h0 3 0
  change X 0 + Y 2 = X 4 + Y 4 at e030
  have e032 := h0 3 2
  change X 2 + Y 3 = X 0 + Y 0 at e032
  have e033 := h0 3 3
  change X 3 + Y 4 = X 2 + Y 2 at e033
  have e034 := h0 3 4
  change X 4 + Y 0 = X 3 + Y 3 at e034
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 3 + W 3 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 2 + W 2 at e121
  have e122 := h1 2 2
  change Z 2 + W 3 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 1 + W 1 at e123
  have e130 := h1 3 0
  change Z 0 + W 2 = Z 4 + W 4 at e130
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 0 + W 0 at e132
  have e133 := h1 3 3
  change Z 3 + W 4 = Z 2 + W 2 at e133
  have e134 := h1 3 4
  change Z 4 + W 0 = Z 3 + W 3 at e134
  apply reject p15 x15 y15 z15 _ check15 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 1) ((W 4 - W 0) / 1) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x15,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y15,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z15,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e130, e132, e133, e134]
private def x16 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩,⟨-2,0,0,0⟩,⟨-3,0,0,0⟩]
private def y16 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,0,0,0⟩,⟨-2,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩]
private def z16 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,1,0,0⟩,⟨0,-2,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check16 : check p16 x16 y16 z16 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject16 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p16 h i) = X (s16 h i) + Y (s16 h i))
    (h1 : ∀ h i, Z i + W (p16 h i) = Z (s16 h i) + W (s16 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p16 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 3 + Y 3 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 2 + Y 2 at e021
  have e022 := h0 2 2
  change X 2 + Y 3 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 1 + Y 1 at e023
  have e030 := h0 3 0
  change X 0 + Y 3 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 1 = X 4 + Y 4 at e032
  have e033 := h0 3 3
  change X 3 + Y 2 = X 1 + Y 1 at e033
  have e034 := h0 3 4
  change X 4 + Y 0 = X 3 + Y 3 at e034
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 3 + W 3 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 2 + W 2 at e121
  have e122 := h1 2 2
  change Z 2 + W 3 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 1 + W 1 at e123
  have e130 := h1 3 0
  change Z 0 + W 3 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 1 = Z 4 + W 4 at e132
  have e133 := h1 3 3
  change Z 3 + W 2 = Z 1 + W 1 at e133
  have e134 := h1 3 4
  change Z 4 + W 0 = Z 3 + W 3 at e134
  apply reject p16 x16 y16 z16 _ check16 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 1) ((W 4 - W 0) / 1) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x16,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y16,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e031, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z16,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e130, e131, e132, e133, e134]
private def x17 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨-3,0,0,0⟩,⟨-1,0,0,0⟩,⟨-4,0,0,0⟩]
private def y17 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩,⟨3,0,0,0⟩,⟨2,0,0,0⟩]
private def z17 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-2,0,0⟩,⟨0,-3,0,0⟩,⟨0,-1,0,0⟩,⟨0,-4,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check17 : check p17 x17 y17 z17 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject17 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p17 h i) = X (s17 h i) + Y (s17 h i))
    (h1 : ∀ h i, Z i + W (p17 h i) = Z (s17 h i) + W (s17 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p17 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 1 + Y 1 at e022
  have e024 := h0 2 4
  change X 4 + Y 2 = X 0 + Y 0 at e024
  have e030 := h0 3 0
  change X 0 + Y 1 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 2 = X 3 + Y 3 at e031
  have e032 := h0 3 2
  change X 2 + Y 3 = X 0 + Y 0 at e032
  have e033 := h0 3 3
  change X 3 + Y 0 = X 1 + Y 1 at e033
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 1 + W 1 at e122
  have e124 := h1 2 4
  change Z 4 + W 2 = Z 0 + W 0 at e124
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 2 = Z 3 + W 3 at e131
  have e132 := h1 3 2
  change Z 2 + W 3 = Z 0 + W 0 at e132
  have e133 := h1 3 3
  change Z 3 + W 0 = Z 1 + W 1 at e133
  apply reject p17 x17 y17 z17 _ check17 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 2) ((W 4 - W 0) / 2) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x17,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e024, e030, e031, e032, e033]
  · intro i
    fin_cases i <;> norm_num [y17,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e024, e030, e031, e032, e033]
  · intro i
    fin_cases i <;> norm_num [z17,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e124, e130, e131, e132, e133]
private def x18 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,2,0,0⟩,⟨-2,1,0,0⟩,⟨0,-1,0,0⟩,⟨-2,0,0,0⟩]
private def y18 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,1,0,0⟩,⟨2,0,0,0⟩,⟨0,3,0,0⟩,⟨0,2,0,0⟩]
private def z18 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,-2,2⟩,⟨0,0,-2,1⟩,⟨0,0,0,-1⟩,⟨0,0,-2,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check18 : check p18 x18 y18 z18 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject18 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p18 h i) = X (s18 h i) + Y (s18 h i))
    (h1 : ∀ h i, Z i + W (p18 h i) = Z (s18 h i) + W (s18 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p18 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 1 + Y 1 at e022
  have e024 := h0 2 4
  change X 4 + Y 2 = X 0 + Y 0 at e024
  have e030 := h0 3 0
  change X 0 + Y 4 = X 3 + Y 3 at e030
  have e031 := h0 3 1
  change X 1 + Y 0 = X 4 + Y 4 at e031
  have e033 := h0 3 3
  change X 3 + Y 1 = X 0 + Y 0 at e033
  have e034 := h0 3 4
  change X 4 + Y 3 = X 1 + Y 1 at e034
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 1 + W 1 at e122
  have e124 := h1 2 4
  change Z 4 + W 2 = Z 0 + W 0 at e124
  have e130 := h1 3 0
  change Z 0 + W 4 = Z 3 + W 3 at e130
  have e131 := h1 3 1
  change Z 1 + W 0 = Z 4 + W 4 at e131
  have e133 := h1 3 3
  change Z 3 + W 1 = Z 0 + W 0 at e133
  have e134 := h1 3 4
  change Z 4 + W 3 = Z 1 + W 1 at e134
  apply reject p18 x18 y18 z18 _ check18 X Y Z hx hy hz hu hc ((Y 2 - Y 0) / 2) ((Y 4 - Y 0) / 2) ((W 2 - W 0) / 2) ((W 4 - W 0) / 2)
  · intro i
    fin_cases i <;> norm_num [x18,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e024, e030, e031, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y18,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e024, e030, e031, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z18,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e124, e130, e131, e133, e134]
private def x19 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,1,0,0⟩,⟨1,0,0,0⟩,⟨1,1,0,0⟩]
private def y19 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨1,1,0,0⟩,⟨1,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,1,0,0⟩]
private def z19 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,0,-1⟩,⟨0,0,0,1⟩,⟨0,0,1,0⟩,⟨0,0,1,1⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check19 : check p19 x19 y19 z19 [0, 2, 1, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject19 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p19 h i) = X (s19 h i) + Y (s19 h i))
    (h1 : ∀ h i, Z i + W (p19 h i) = Z (s19 h i) + W (s19 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p19 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 3 + Y 3 at e021
  have e022 := h0 2 2
  change X 2 + Y 3 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 1 + Y 1 at e023
  have e030 := h0 3 0
  change X 0 + Y 2 = X 1 + Y 1 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 1 = X 4 + Y 4 at e032
  have e034 := h0 3 4
  change X 4 + Y 0 = X 2 + Y 2 at e034
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 3 + W 3 at e121
  have e122 := h1 2 2
  change Z 2 + W 3 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 1 + W 1 at e123
  have e130 := h1 3 0
  change Z 0 + W 2 = Z 1 + W 1 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 1 = Z 4 + W 4 at e132
  have e134 := h1 3 4
  change Z 4 + W 0 = Z 2 + W 2 at e134
  apply reject p19 x19 y19 z19 _ check19 X Y Z hx hy hz hu hc ((Y 2 - Y 0) / 1) ((Y 4 - Y 0) / 1) ((W 2 - W 0) / 1) ((W 4 - W 0) / 1)
  · intro i
    fin_cases i <;> norm_num [x19,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e031, e032, e034]
  · intro i
    fin_cases i <;> norm_num [y19,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e031, e032, e034]
  · intro i
    fin_cases i <;> norm_num [z19,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e130, e131, e132, e134]
private def x20 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-4,0,0,0⟩,⟨-1,0,0,0⟩,⟨-2,0,0,0⟩,⟨-3,0,0,0⟩]
private def y20 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨2,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩]
private def z20 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-4,0,0⟩,⟨0,-1,0,0⟩,⟨0,-2,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check20 : check p20 x20 y20 z20 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject20 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p20 h i) = X (s20 h i) + Y (s20 h i))
    (h1 : ∀ h i, Z i + W (p20 h i) = Z (s20 h i) + W (s20 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p20 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 3 + Y 3 at e021
  have e022 := h0 2 2
  change X 2 + Y 3 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 1 + Y 1 at e023
  have e030 := h0 3 0
  change X 0 + Y 3 = X 4 + Y 4 at e030
  have e032 := h0 3 2
  change X 2 + Y 0 = X 3 + Y 3 at e032
  have e033 := h0 3 3
  change X 3 + Y 4 = X 2 + Y 2 at e033
  have e034 := h0 3 4
  change X 4 + Y 2 = X 0 + Y 0 at e034
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 3 + W 3 at e121
  have e122 := h1 2 2
  change Z 2 + W 3 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 1 + W 1 at e123
  have e130 := h1 3 0
  change Z 0 + W 3 = Z 4 + W 4 at e130
  have e132 := h1 3 2
  change Z 2 + W 0 = Z 3 + W 3 at e132
  have e133 := h1 3 3
  change Z 3 + W 4 = Z 2 + W 2 at e133
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 0 + W 0 at e134
  apply reject p20 x20 y20 z20 _ check20 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 4) ((W 4 - W 0) / 4) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x20,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [y20,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e030, e032, e033, e034]
  · intro i
    fin_cases i <;> norm_num [z20,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e130, e132, e133, e134]
private def x21 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨-2,0,0,0⟩,⟨-4,0,0,0⟩,⟨-3,0,0,0⟩]
private def y21 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨-2,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩]
private def z21 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,-2,0,0⟩,⟨0,-4,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check21 : check p21 x21 y21 z21 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject21 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p21 h i) = X (s21 h i) + Y (s21 h i))
    (h1 : ∀ h i, Z i + W (p21 h i) = Z (s21 h i) + W (s21 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p21 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 1 + Y 1 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 2 + Y 2 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 4 + Y 4 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 3 + Y 3 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 2 + Y 2 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 1 + Y 1 at e024
  have e030 := h0 3 0
  change X 0 + Y 2 = X 1 + Y 1 at e030
  have e031 := h0 3 1
  change X 1 + Y 3 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 1 = X 3 + Y 3 at e032
  have e033 := h0 3 3
  change X 3 + Y 0 = X 2 + Y 2 at e033
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 1 + W 1 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 2 + W 2 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 4 + W 4 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 3 + W 3 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 2 + W 2 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 1 + W 1 at e124
  have e130 := h1 3 0
  change Z 0 + W 2 = Z 1 + W 1 at e130
  have e131 := h1 3 1
  change Z 1 + W 3 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 1 = Z 3 + W 3 at e132
  have e133 := h1 3 3
  change Z 3 + W 0 = Z 2 + W 2 at e133
  apply reject p21 x21 y21 z21 _ check21 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 2) ((W 4 - W 0) / 2) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x21,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033]
  · intro i
    fin_cases i <;> norm_num [y21,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e033]
  · intro i
    fin_cases i <;> norm_num [z21,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124, e130, e131, e132, e133]
private def x22 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨-1,0,0,0⟩]
private def y22 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨4,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩]
private def z22 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-2,0,0⟩,⟨0,1,0,0⟩,⟨0,2,0,0⟩,⟨0,-1,0,0⟩]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 80000 in
theorem check22 : check p22 x22 y22 z22 [0, 1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject22 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p22 h i) = X (s22 h i) + Y (s22 h i))
    (h1 : ∀ h i, Z i + W (p22 h i) = Z (s22 h i) + W (s22 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p22 h i) = k) ↔ h ≠ j) :
    False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 4 + Y 4 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 1 + Y 1 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 2 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 1 + Y 1 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 0 + Y 0 at e024
  have e030 := h0 3 0
  change X 0 + Y 1 = X 2 + Y 2 at e030
  have e031 := h0 3 1
  change X 1 + Y 4 = X 0 + Y 0 at e031
  have e032 := h0 3 2
  change X 2 + Y 0 = X 4 + Y 4 at e032
  have e034 := h0 3 4
  change X 4 + Y 2 = X 1 + Y 1 at e034
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 4 + W 4 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 1 + W 1 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 2 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 1 + W 1 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 0 + W 0 at e124
  have e130 := h1 3 0
  change Z 0 + W 1 = Z 2 + W 2 at e130
  have e131 := h1 3 1
  change Z 1 + W 4 = Z 0 + W 0 at e131
  have e132 := h1 3 2
  change Z 2 + W 0 = Z 4 + W 4 at e132
  have e134 := h1 3 4
  change Z 4 + W 2 = Z 1 + W 1 at e134
  apply reject p22 x22 y22 z22 _ check22 X Y Z hx hy hz hu hc ((Y 4 - Y 0) / 2) ((W 4 - W 0) / 2) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x22,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e034]
  · intro i
    fin_cases i <;> norm_num [y22,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024, e030, e031, e032, e034]
  · intro i
    fin_cases i <;> norm_num [z22,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124, e130, e131, e132, e134]

theorem rejectAll (n : Fin 23) : ¬ Exact (table n) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hu,h0,h1,hc⟩
  fin_cases n
  · exact reject00 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject01 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject02 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject03 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject04 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject05 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject06 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject07 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject08 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject09 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject10 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject11 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject12 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject13 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject14 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject15 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject16 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject17 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject18 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject19 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject20 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject21 X Y Z W hx hy hz hu h0 h1 hc
  · exact reject22 X Y Z W hx hy hz hu h0 h1 hc

end Tail5.Cert

open Finset Function
open scoped Classical
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨P,S,X,Y,Z,W,c,H⟩
  dsimp only at H
  rcases H with ⟨h1,h2,hX,hY,hZ,hW,hD,hU,hc,hu,_,_,_,_,_,_,_,_,hf,_,ha,hT,hlo,hhi,
    r,s,t,v,hr,hs,hrs,ht,hv,htv,_,he,he'⟩
  obtain ⟨A,a,b,hA,na,nb,hab,hhead⟩ := Tail5.partition _ P Y Z c ha hlo hhi
    r s t v hr hs hrs ht hv htv he he'
  have hn : ¬ Tail5.Tail true := by
    intro f
    obtain ⟨n,en⟩ := Tail5.cover f
    exact Tail5.Cert.rejectAll n en
  apply hn
  refine Tail5.majority A P S X Y Z W c true hX hY hZ hW hD hc h1 h2 hU
    (fun _ => hT) hu ?_ hA a b na nb hab hhead
  intro i j hij
  obtain ⟨hInj,hSub,hCard,_⟩ := hf i j hij
  have hm (l) (hl : P i l = P j l) : l ∈ univ.filter fun q => P i q = P j q :=
    mem_filter.mpr ⟨mem_univ _,hl⟩
  refine ⟨hCard, ?_, fun l m hl hh => hInj (hm l hl) (hm m hh)⟩
  intro l hl
  obtain ⟨k,_,he⟩ := mem_image.mp (hSub (mem_image.mpr ⟨l,hm l hl,rfl⟩))
  exact ⟨k,he⟩

