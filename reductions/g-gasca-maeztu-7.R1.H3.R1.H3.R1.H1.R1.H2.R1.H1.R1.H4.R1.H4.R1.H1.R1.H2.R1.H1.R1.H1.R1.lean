import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Original degree-seven problem by @thatoneguy006.
Reduce the unbalanced tied leaf of @drdedge's PR 417213.
After deleting the two common inputs of the size-four class, even a
globally tied instance can have a tail with distinct first sums. The four
remaining rows are then tested in isolation. If their tail has a tie, seek
an affine normal form for those rows alone. For either shape, the two
opposite rows have equal tail first-sum multisets and one must exchange
two diagonal pairs for the original heads. Recover the omitted labels by
the head difference, allowing individual head-label repetitions.
The normalization adapts the Majority and Minority bridge work behind PR 418103.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset Function
open scoped Classical

/-- Four normalized rows, with five distinct first symbols. -/
def H1 : Prop :=
  ¬∃ (x y z w : Fin 5 → ℚ) (c : Fin 4 → ℚ)
    (p s : Fin 4 → Equiv.Perm (Fin 5)),
    Injective x ∧ Injective y ∧ Injective z ∧ Injective w ∧
    Injective (fun i => x i - z i) ∧ Injective c ∧
    Injective (fun i => x i + y i) ∧
    (∀ i, p 0 i = i) ∧ (∀ i, s 0 i = i) ∧
    (∀ h i, x i + y (p h i) = x (s h i) + y (s h i)) ∧
    (∀ h i, z i + w (p h i) = z (s h i) + w (s h i)) ∧
    (∀ h j, (∃ i, z i + y (p h i) = c j) ↔ j ≠ h) ∧
    (∀ h g, h ≠ g → (univ.filter fun i => p h i = p g i).card ≤ 2) ∧
    (∀ h g, h ≠ g → ∀ i, p h i = p g i → ∃ j, z i + y (p h i) = c j)

/-- Classify just the four majority rows in the tied case, allowing changes of
input, output, label and base row. The diagonal pairs must be transported too. -/
def H2 : Prop :=
  ∀ (x y z w : Fin 5 → ℚ) (c : Fin 4 → ℚ)
    (p s : Fin 4 → Equiv.Perm (Fin 5)),
    Injective x ∧ Injective y ∧ Injective z ∧ Injective w →
    Injective (fun i => x i - z i) ∧ Injective c →
    (univ.image fun i => x i + y i).card = 4 →
    (∀ i, p 0 i = i) ∧ (∀ i, s 0 i = i) →
    (∀ h i, x i + y (p h i) = x (s h i) + y (s h i)) →
    (∀ h i, z i + w (p h i) = z (s h i) + w (s h i)) →
    (∀ h j, (∃ i, z i + y (p h i) = c j) ↔ j ≠ h) →
    (∀ h g, h ≠ g → (univ.filter fun i => p h i = p g i).card ≤ 2) →
    (∀ h g, h ≠ g → ∀ i, p h i = p g i → ∃ j, z i + y (p h i) = c j) →
    ∃ (d e : Equiv.Perm (Fin 5)) (m : Equiv.Perm (Fin 4)) (h : Fin 4)
      (a b u v r l : ℚ), (∀ i, p h (d i) = e i) ∧
      ((x ∘ d = ![u,u-6*a+b,u-2*a,u-4*a,u-b] ∧
      y ∘ e = ![v,v+6*a-b,v+4*a-b,v+2*a,v+4*a] ∧
      z ∘ d = ![r,r-a-b,r-b,r-2*b,r+a-2*b] ∧
      w ∘ e = ![l,l+a+b,l+a,l+b,l+2*b] ∧
      c ∘ m = ![r+v+3*a-2*b,r+v+5*a-2*b,r+v+4*a-2*b,r+v]) ∨
      (x ∘ d = ![u,u-12*a+2*b,u-6*a+b,u-7*a+b,u-a] ∧
      y ∘ e = ![v,v+12*a-2*b,v+11*a-2*b,v+6*a-b,v+7*a-b] ∧
      z ∘ d = ![r,r-4*a,r-2*a,r-b,r+2*a-b] ∧
      w ∘ e = ![l,l+4*a,l+6*a-b,l+2*a,l+b] ∧
      c ∘ m = ![r+v+7*a-2*b,r+v+9*a-2*b,r+v+8*a-2*b,r+v]))

/-- Exclude simultaneous extensions of shape 1 by the two swapped rows. -/
def H3 : Prop :=
  ¬∃ a b u v r l : ℚ,
    let x : Fin 5 → ℚ := ![u,u-6*a+b,u-2*a,u-4*a,u-b]
    let y : Fin 5 → ℚ := ![v,v+6*a-b,v+4*a-b,v+2*a,v+4*a]
    let z : Fin 5 → ℚ := ![r,r-a-b,r-b,r-2*b,r+a-2*b]
    let w : Fin 5 → ℚ := ![l,l+a+b,l+a,l+b,l+2*b]
    let c : Fin 4 → ℚ := ![r+v+3*a-2*b,r+v+5*a-2*b,r+v+4*a-2*b,r+v]
    Injective x ∧ Injective y ∧ Injective z ∧ Injective c ∧
    ∃ (p q f g : Equiv.Perm (Fin 5)) (t k : Fin 4) (A D B E : Fin 5),
      let U := fun i => x i + y i
      let T := fun i => x i + y (p i)
      let δ := U B - T A
      let R := c t - δ
      let L := c k + δ
      let seen := fun (j : Equiv.Perm (Fin 5)) (h : ℚ) => ∃ i, z i + y (j i) = h
      A ≠ D ∧ B ≠ E ∧ f A = B ∧ f D = E ∧
      (∀ i, i ≠ A → i ≠ D → T i = U (f i)) ∧
      (∀ i, x i + y (q i) = T (g i)) ∧
      t ≠ k ∧ (∀ j, j ≠ t → j ≠ k → seen p (c j) ∧ seen q (c j)) ∧
      z D + w (p D) - (z B + w B) = c k - c t + δ ∧
      R ≠ L ∧ (∀ i, R ≠ c i ∧ L ≠ c i) ∧
      ((seen p R ∧ seen q L) ∨ (seen p L ∧ seen q R))

/-- Exclude simultaneous extensions of shape 2 by the two swapped rows. -/
def H4 : Prop :=
  ¬∃ a b u v r l : ℚ,
    let x : Fin 5 → ℚ := ![u,u-12*a+2*b,u-6*a+b,u-7*a+b,u-a]
    let y : Fin 5 → ℚ := ![v,v+12*a-2*b,v+11*a-2*b,v+6*a-b,v+7*a-b]
    let z : Fin 5 → ℚ := ![r,r-4*a,r-2*a,r-b,r+2*a-b]
    let w : Fin 5 → ℚ := ![l,l+4*a,l+6*a-b,l+2*a,l+b]
    let c : Fin 4 → ℚ := ![r+v+7*a-2*b,r+v+9*a-2*b,r+v+8*a-2*b,r+v]
    Injective x ∧ Injective y ∧ Injective z ∧ Injective c ∧
    ∃ (p q f g : Equiv.Perm (Fin 5)) (t k : Fin 4) (A D B E : Fin 5),
      let U := fun i => x i + y i
      let T := fun i => x i + y (p i)
      let δ := U B - T A
      let R := c t - δ
      let L := c k + δ
      let seen := fun (j : Equiv.Perm (Fin 5)) (h : ℚ) => ∃ i, z i + y (j i) = h
      A ≠ D ∧ B ≠ E ∧ f A = B ∧ f D = E ∧
      (∀ i, i ≠ A → i ≠ D → T i = U (f i)) ∧
      (∀ i, x i + y (q i) = T (g i)) ∧
      t ≠ k ∧ (∀ j, j ≠ t → j ≠ k → seen p (c j) ∧ seen q (c j)) ∧
      z D + w (p D) - (z B + w B) = c k - c t + δ ∧
      R ≠ L ∧ (∀ i, R ≠ c i ∧ L ≠ c i) ∧
      ((seen p R ∧ seen q L) ∨ (seen p L ∧ seen q R))

lemma slot_inj : Injective (Fin.natAdd (m := 5) 2) := by
  intro i j hij
  simp [Fin.natAdd, Fin.ext_iff] at hij
  exact Fin.ext hij

lemma slot_exists (i : Fin 7) (hi : ¬ i.val < 2) : ∃ j, Fin.natAdd (m := 5) 2 j = i := by
  refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_⟩
  simp only [Fin.natAdd]
  omega

lemma tail_perm (f : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, i.val < 2 → f i = i) :
    ∃ p : Equiv.Perm (Fin 5), ∀ i, Fin.natAdd (m := 5) 2 (p i) = f (Fin.natAdd (m := 5) 2 i) := by
  have hn (i : Fin 5) : ¬ (f (Fin.natAdd (m := 5) 2 i)).val < 2 := by
    intro he
    have q := f.injective (h _ he)
    have hi : 2 ≤ (Fin.natAdd (m := 5) 2 i).val := by simp [Fin.natAdd]
    have := congrArg Fin.val q
    change (f (Fin.natAdd (m := 5) 2 i)).val = (Fin.natAdd (m := 5) 2 i).val at this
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

lemma letter {i : Fin 7} (h : i.val < 2) : i = 0 ∨ i = 1 := by omega
lemma outslot (i : Fin 5) : ¬ (Fin.natAdd (m := 5) 2 i).val < 2 := by
  change ¬ 2 + i.val < 2
  omega

lemma normalize (A : Finset (Fin 6)) (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (hX : Injective X) (hY : Injective Y) (hZ : Injective Z) (hW : Injective W)
    (hD : Injective (fun i => X i - Z i)) (hc : Injective c)
    (h1 : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (h2 : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (hU : 6 ≤ (univ.image fun i => X i + Y i).card)
    (hu : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h)
    (hf : ∀ h g, h ≠ g →
      (univ.filter (fun i => P h i = P g i)).card ≤ 4 ∧
      (∀ i, P h i = P g i → ∃ k, c k = Z i + Y (P h i)) ∧
      ∀ i j, P h i = P g i → P h j = P g j → Z i + Y (P h i) = Z j + Y (P h j) → i = j)
    (ha : A.card = 4) (r t : Fin 6) (hr : r ∉ A) (ht : t ∉ A) (hrt : r ≠ t)
    (heads : ∀ h ∈ A, Z 0 + Y (P h 0) = c r ∧ Z 1 + Y (P h 1) = c t) :
    ∃ (b : Fin 6) (m : Fin 4 ≃ ↥A) (p s : Fin 4 → Equiv.Perm (Fin 5)),
      let x := fun i : Fin 5 => X (Fin.natAdd (m := 5) 2 i)
      let z := fun i : Fin 5 => Z (Fin.natAdd (m := 5) 2 i)
      let y := fun i : Fin 5 => Y (P b (Fin.natAdd (m := 5) 2 i))
      let w := fun i : Fin 5 => W (P b (Fin.natAdd (m := 5) 2 i))
      let c' := fun i => c (m i)
      b ∈ A ∧ (∀ h i, P b (Fin.natAdd (m := 5) 2 (p h i)) = P (m h) (Fin.natAdd (m := 5) 2 i)) ∧ Injective x ∧ Injective y ∧ Injective z ∧ Injective w ∧
    Injective (fun i => x i - z i) ∧ Injective c' ∧
    (4 ≤ (univ.image fun i => x i + y i).card) ∧
    (∀ i, p 0 i = i) ∧ (∀ i, s 0 i = i) ∧
    (∀ h i, x i + y (p h i) = x (s h i) + y (s h i)) ∧
    (∀ h i, z i + w (p h i) = z (s h i) + w (s h i)) ∧
    (∀ h j, (∃ i, z i + y (p h i) = c' j) ↔ j ≠ h) ∧
    (∀ h g, h ≠ g → (univ.filter fun i => p h i = p g i).card ≤ 2) ∧
    (∀ h g, h ≠ g → ∀ i, p h i = p g i → ∃ j, z i + y (p h i) = c' j) := by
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
  have hpp (k) : ∃ p : Equiv.Perm (Fin 5), ∀ i, P b (Fin.natAdd (m := 5) 2 (p i)) = P (m k) (Fin.natAdd (m := 5) 2 i) := by
    let a := (P (m k)).trans (P b).symm
    obtain ⟨p,hp⟩ := tail_perm a (by
      intro i hi
      change (P b).symm (P (m k) i) = i
      rw [hhead k i hi]
      exact (P b).symm_apply_apply _)
    exact ⟨p, fun i => by rw [hp]; exact (P b).apply_symm_apply _⟩
  choose p hp using hpp
  have hss (k) : ∃ s : Equiv.Perm (Fin 5), (k = 0 → ∀ i, s i = i) ∧ ∀ i, G (Fin.natAdd (m := 5) 2 (s i)) =
      (X (Fin.natAdd (m := 5) 2 i) + Y (P (m k) (Fin.natAdd (m := 5) 2 i)), Z (Fin.natAdd (m := 5) 2 i) + W (P (m k) (Fin.natAdd (m := 5) 2 i))) := by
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
  let x := fun i => X (Fin.natAdd (m := 5) 2 i)
  let y := fun i => Y (P b (Fin.natAdd (m := 5) 2 i))
  let z := fun i => Z (Fin.natAdd (m := 5) 2 i)
  let w := fun i => W (P b (Fin.natAdd (m := 5) 2 i))
  let T := fun i => x i + y i
  let H := fun i => X i + Y (P b i)
  have hx : Injective x := hX.comp slot_inj
  have hy : Injective y := hY.comp ((P b).injective.comp slot_inj)
  have hperm (k i) : x i + y (p k i) = T (s k i) := by
    have he := congrArg Prod.fst (hs k i)
    change X (Fin.natAdd (m := 5) 2 i) + Y (P b (Fin.natAdd (m := 5) 2 (p k i))) = _
    rw [hp]
    exact he.symm
  refine ⟨b,e,p,s,hmem 0,hp,hx,hy,hZ.comp slot_inj,
    hW.comp ((P b).injective.comp slot_inj),hD.comp slot_inj,hc.comp hm,
    ?_,?_,?_,hperm,?_,?_,?_,?_⟩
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
  · intro i
    apply slot_inj
    apply (P b).injective
    exact hp 0 i
  · exact hsid 0 rfl
  · intro k i
    have he := congrArg Prod.snd (hs k i)
    change Z (Fin.natAdd (m := 5) 2 i) + W (P b (Fin.natAdd (m := 5) 2 (p k i))) = _
    rw [hp]
    exact he.symm
  · intro k j
    simp only [hp,← hm.ne_iff]
    constructor
    · rintro ⟨i,hi⟩
      exact (hu _ _).mp ⟨Fin.natAdd (m := 5) 2 i,hi⟩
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
    have hi : insert 0 (insert 1 (F.image (Fin.natAdd 2))) ⊆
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
    have hn : (1 : Fin 7) ∉ F.image (Fin.natAdd (m := 5) 2) := by
      intro h1'
      obtain ⟨i,_,hi⟩ := mem_image.mp h1'
      exact outslot i (by rw [hi]; decide)
    have hz : (0 : Fin 7) ∉ insert 1 (F.image (Fin.natAdd 2)) := by
      intro h0
      rcases mem_insert.mp h0 with h0 | h0
      · exact (by decide : (0 : Fin 7) ≠ 1) h0
      · obtain ⟨a,_,he⟩ := mem_image.mp h0
        have := congrArg Fin.val he
        simp [Fin.natAdd] at this
    rw [card_insert_of_notMem hz, card_insert_of_notMem hn, card_image_of_injective _ slot_inj] at hcard
    change F.card ≤ 2
    omega
  · intro k l hkl i he
    have hp' : P (m k) (Fin.natAdd (m := 5) 2 i) = P (m l) (Fin.natAdd (m := 5) 2 i) := by rw [← hp k, ← hp l, he]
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
        simp [Fin.natAdd] at this; omega
      · have hbad := (heads _ (hmem k)).2.trans he'
        have ht1 := (hf _ _ (hm.ne hkl)).2.2 _ _ (hihead _ (by decide : (1 : Fin 7).val < 2)) hp' hbad
        have := congrArg Fin.val ht1
        simp [Fin.natAdd] at this; omega
    obtain ⟨a,ha⟩ := e.surjective ⟨j,hj⟩
    refine ⟨a,?_⟩
    simp only [hp]
    rw [ha]
    exact he'.symm



/-- Pull back a permutation preserving the tail set. -/
lemma pull (J : Fin 5 → Fin 7) (hj : Injective J)
    (onto : ∀ i : Fin 7, ¬ i.val < 2 → ∃ j, J j = i)
    (F : Equiv.Perm (Fin 7)) (hf : ∀ i, ¬ (F (J i)).val < 2) :
    ∃ p : Equiv.Perm (Fin 5), ∀ i, J (p i) = F (J i) := by
  choose p hp using fun i => onto _ (hf i)
  have hinj : Injective p := by
    intro i j he
    apply hj
    apply F.injective
    rw [← hp, ← hp, he]
  exact ⟨Equiv.ofBijective p (Injective.bijective_of_finite hinj),hp⟩

/-- Replace the two paths through the heads with edges from A to B and D to E.
All three unaffected pair matches keep their actual output positions. -/
lemma splice (J : Fin 5 → Fin 7) (hj : Injective J)
    (out : ∀ i, ¬ (J i).val < 2)
    (onto : ∀ i : Fin 7, ¬ i.val < 2 → ∃ j, J j = i)
    (F : Equiv.Perm (Fin 7)) (hf : ∀ i : Fin 7, i.val < 2 → ¬ (F i).val < 2) :
    ∃ (A D B E : Fin 5) (f : Equiv.Perm (Fin 5)),
      A ≠ D ∧ B ≠ E ∧ f A = B ∧ f D = E ∧
      F (J A) = 0 ∧ F (J D) = 1 ∧ F 0 = J B ∧ F 1 = J E ∧
      ∀ i, i ≠ A → i ≠ D → F (J i) = J (f i) := by
  have ne : (0 : Fin 7) ≠ 1 := by decide
  obtain ⟨B,hB⟩ := onto _ (hf 0 (by decide))
  obtain ⟨E,hE⟩ := onto _ (hf 1 (by decide))
  have hpre (i : Fin 7) (hi : i.val < 2) : ∃ j, F (J j) = i := by
    obtain ⟨a,rfl⟩ := F.surjective i
    obtain ⟨j,rfl⟩ := onto a (fun h => hf a h hi)
    exact ⟨j,rfl⟩
  obtain ⟨A,hA⟩ := hpre 0 (by decide)
  obtain ⟨D,hD⟩ := hpre 1 (by decide)
  have nz (i) : J i ≠ 0 := fun he => out i (by rw [he]; decide)
  have no (i) : J i ≠ 1 := fun he => out i (by rw [he]; decide)
  have nbe : B ≠ E := fun he => ne (F.injective (hB.symm.trans ((congrArg J he).trans hE)))
  let G := (F.trans (Equiv.swap 0 (J B))).trans (Equiv.swap 1 (J E))
  have hg0 : G 0 = 0 := by simp [G, ← hB, Equiv.swap_apply_def, (nz E).symm, ne]
  have hg1 : G 1 = 1 := by simp [G, ← hE, Equiv.swap_apply_def, nz E, hj.ne nbe.symm]
  obtain ⟨f,he⟩ := pull J hj onto G (fun i hi => by
    rcases letter hi with hh|hh
    · exact nz i (G.injective (hh.trans hg0.symm))
    · exact no i (G.injective (hh.trans hg1.symm)))
  refine ⟨A,D,B,E,f,fun eq => ne (hA.symm.trans ((congrArg (fun i => F (J i)) eq).trans hD)),
    nbe,?_,?_,hA,hD,hB.symm,hE.symm,?_⟩
  · apply hj
    rw [he]
    simp [G,hA,Equiv.swap_apply_def,no B,hj.ne nbe]
  · apply hj
    rw [he]
    simp [G,hD,Equiv.swap_apply_def,(no B).symm]
  intro i ia id'
  have n0 : F (J i) ≠ 0 := fun e => ia (hj (F.injective (e.trans hA.symm)))
  have n1 : F (J i) ≠ 1 := fun e => id' (hj (F.injective (e.trans hD.symm)))
  have nb : F (J i) ≠ J B := by rw [hB]; exact F.injective.ne (nz i)
  have nn : F (J i) ≠ J E := by rw [hE]; exact F.injective.ne (no i)
  rw [he]
  simp [G,Equiv.swap_apply_def,n0,n1,nb,nn]


lemma separated (X Y : Fin 7 → ℚ) (P Q : Equiv.Perm (Fin 7))
    (hX : Injective X) (hY : Injective Y)
    (h0 : Q 0 = P 1) (h1 : Q 1 = P 0)
    (i j : Fin 7) (hi : i.val < 2) (hj : j.val < 2) :
    X i + Y (P i) ≠ X j + Y (Q j) := by
  intro eq
  have ne : (0 : Fin 7) ≠ 1 := by decide
  rcases letter hi with rfl|rfl <;> rcases letter hj with rfl|rfl
  · rw [h0] at eq
    exact ne (P.injective (hY (add_left_cancel eq)))
  · rw [h1] at eq
    exact ne (hX (add_right_cancel eq))
  · rw [h0] at eq
    exact ne (hX (add_right_cancel eq)).symm
  · rw [h1] at eq
    exact ne (P.injective (hY (add_left_cancel eq))).symm

/-- Both minority rows have the same tail-symbol multiset. -/
lemma align (J : Fin 5 → Fin 7) (hj : Injective J)
    (out : ∀ i, ¬ (J i).val < 2)
    (onto : ∀ i : Fin 7, ¬ i.val < 2 → ∃ j, J j = i)
    (F : Equiv.Perm (Fin 7)) (U : Fin 7 → ℚ)
    (h : ∀ i : Fin 7, i.val < 2 → U (F i) = U i) :
    ∃ g : Equiv.Perm (Fin 5), ∀ i, U (F (J i)) = U (J (g i)) := by
  obtain ⟨G,hG,he⟩ := adjust F (fun i => (U i, U i))
    (fun i hi => congrArg (fun a => (a,a)) (h i hi))
  obtain ⟨g,hg⟩ := pull J hj onto G (fun i hi =>
    out i (by rw [← G.injective (hG _ hi)]; exact hi))
  exact ⟨g, fun i => by rw [hg]; exact (congrArg Prod.fst (he _)).symm⟩

/-- The five-input incidence and exchange obstruction, on unreduced data.
The head colors t,k lie in the four-label set. The two other labels occur
on both tails, and the minority owners supply opposite recovered colors. -/
lemma extend (P S : Fin 6 → Equiv.Perm (Fin 7)) (X Y Z W : Fin 7 → ℚ) (C : Fin 6 → ℚ)
    (hX : Injective X) (hY : Injective Y) (hZ : Injective Z) (hc : Injective C)
    (h1 : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (h2 : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (hu : ∀ h j, (∃ i, Z i + Y (P h i) = C j) ↔ j ≠ h)
    (stab : ∀ h i, (P h i).val < 2 ↔ i.val < 2)
    (b o n : Fin 6) (on' : o ≠ n)
    (L : Fin 4 → Fin 6) (hl : Injective L)
    (ho : ∀ i, L i ≠ o) (hn : ∀ i, L i ≠ n)
    (t k : Fin 4) (tk : t ≠ k)
    (hb0 : Z 0 + Y (P b 0) = C o) (hb1 : Z 1 + Y (P b 1) = C n)
    (hswap : ∀ h, h = o ∨ h = n → P h 0 = P b 1 ∧ P h 1 = P b 0)
    (ht : Z 0 + Y (P o 0) = C (L t)) (hk : Z 1 + Y (P o 1) = C (L k))
    (J : Fin 5 → Fin 7) (hj : Injective J) (out : ∀ i, ¬ (J i).val < 2)
    (onto : ∀ i : Fin 7, ¬ i.val < 2 → ∃ j, J j = i) :
    let x := X ∘ J
    let y := Y ∘ P b ∘ J
    let z := Z ∘ J
    let w := W ∘ P b ∘ J
    let c := C ∘ L
    Injective x ∧ Injective y ∧ Injective z ∧ Injective c ∧
    ∃ (p q f g : Equiv.Perm (Fin 5)) (t k : Fin 4) (A D B E : Fin 5),
      let U := fun i => x i + y i
      let T := fun i => x i + y (p i)
      let δ := U B - T A
      let R := c t - δ
      let L := c k + δ
      let seen := fun (j : Equiv.Perm (Fin 5)) (h : ℚ) => ∃ i, z i + y (j i) = h
      A ≠ D ∧ B ≠ E ∧ f A = B ∧ f D = E ∧
      (∀ i, i ≠ A → i ≠ D → T i = U (f i)) ∧
      (∀ i, x i + y (q i) = T (g i)) ∧
      t ≠ k ∧ (∀ j, j ≠ t → j ≠ k → seen p (c j) ∧ seen q (c j)) ∧
      z D + w (p D) - (z B + w B) = c k - c t + δ ∧
      R ≠ L ∧ (∀ i, R ≠ c i ∧ L ≠ c i) ∧
      ((seen p R ∧ seen q L) ∨ (seen p L ∧ seen q R)) := by
  let x := X ∘ J
  let y := Y ∘ P b ∘ J
  let z := Z ∘ J
  let w := W ∘ P b ∘ J
  let c := C ∘ L
  refine ⟨hX.comp hj, hY.comp ((P b).injective.comp hj), hZ.comp hj, hc.comp hl, ?_⟩
  have relative (a) : ∃ p : Equiv.Perm (Fin 5), ∀ i, P b (J (p i)) = P a (J i) := by
    let F := (P a).trans (P b).symm
    have hh (i) : P b (F (J i)) = P a (J i) := (P b).apply_symm_apply _
    obtain ⟨p,hp⟩ := pull J hj onto F (fun i hi => out i ((stab a _).mp
      (by rw [← hh]; exact (stab b _).mpr hi)))
    exact ⟨p,fun i => by rw [hp,hh]⟩
  obtain ⟨p,hp⟩ := relative o
  obtain ⟨q,hq⟩ := relative n
  let F := (S o).trans (S b).symm
  have first (i) : X (F i) + Y (P b (F i)) = X i + Y (P o i) := by
    rw [h1 b,h1 o]; simp [F]
  have second (i) : Z (F i) + W (P b (F i)) = Z i + W (P o i) := by
    rw [h2 b,h2 o]; simp [F]
  obtain ⟨sw0,sw1⟩ := hswap o (.inl rfl)
  have hf (i : Fin 7) (hi : i.val < 2) : ¬ (F i).val < 2 := fun hh =>
    separated X Y (P b) (P o) hX hY sw0 sw1 _ _ hh hi (first _)
  obtain ⟨A,D,B,E,f,hAD,hBE,hfA,hfD,hA,hD,hB,hE,other⟩ := splice J hj out onto F hf
  let G := (S n).trans (S o).symm
  have hg (i) : X (G i) + Y (P o (G i)) = X i + Y (P n i) := by
    rw [h1 o,h1 n]; simp [G]
  have hnhead (i : Fin 7) (hi : i.val < 2) : P n i = P o i := by
    obtain ⟨n0,n1⟩ := hswap n (.inr rfl)
    rcases letter hi with rfl|rfl
    · exact n0.trans sw0.symm
    · exact n1.trans sw1.symm
  obtain ⟨g,eg⟩ := align J hj out onto G (fun i => X i + Y (P o i))
    (fun i hi => (hg i).trans (by rw [hnhead i hi]))

  have seen (a : Fin 6) (v : Equiv.Perm (Fin 5))
      (hv : ∀ i, P b (J (v i)) = P a (J i)) (j : Fin 6) (ja : j ≠ a)
      (h0 : Z 0 + Y (P a 0) ≠ C j) (h1' : Z 1 + Y (P a 1) ≠ C j) :
      ∃ i, z i + y (v i) = C j := by
    obtain ⟨i,hi⟩ := (hu a j).mpr ja
    by_cases h : i.val < 2
    · rcases letter h with rfl|rfl
      · exact (h0 hi).elim
      · exact (h1' hi).elim
    obtain ⟨k,rfl⟩ := onto i h
    exact ⟨k, by simp only [z,y,comp_apply,hv]; exact hi⟩
  have seenBoth (j) (jo : j ≠ o) (jn : j ≠ n) (jt : L t ≠ j) (jk : L k ≠ j) :=
    And.intro (seen o p hp j jo (by rw [ht]; exact hc.ne jt) (by rw [hk]; exact hc.ne jk))
      (seen n q hq j jn (by rw [hnhead 0 (by decide),ht]; exact hc.ne jt)
        (by rw [hnhead 1 (by decide),hk]; exact hc.ne jk))
  have ha := first (J A)
  have hb := first 0
  have hd := second (J D)
  have he := second 0
  rw [hA, ← hp] at ha
  rw [hB,sw0] at hb
  rw [hD, ← hp] at hd
  rw [hB,sw0] at he
  rw [sw0] at ht
  rw [sw1] at hk
  let δ := x B + y B - (x A + y (p A))
  have eδ : δ = (X 0 + Y (P b 1)) - (X 0 + Y (P b 0)) := congrArg₂ (· - ·) hb ha.symm
  have er : c t - δ = C o := by
    change C (L t) - δ = _
    rw [← ht, eδ, ← hb0]
    ring
  have el : c k + δ = C n := by
    change C (L k) + δ = _
    rw [← hk, eδ, ← hb1]
    ring
  refine ⟨p,q,f,g,t,k,A,D,B,E,hAD,hBE,hfA,hfD,?_,?_,tk,?_,?_,?_,?_,?_⟩
  · intro i ia id'
    simp only [comp_apply,hp]
    exact (first (J i)).symm.trans (by rw [other i ia id'])
  · intro i
    simp only [comp_apply,hp,hq]
    exact (hg (J i)).symm.trans (eg i)
  · intro j jt jk
    exact seenBoth _ (ho j) (hn j) (hl.ne jt.symm) (hl.ne jk.symm)
  · change Z (J D) + W (P b (J (p D))) - (Z (J B) + W (P b (J B))) =
      C (L k) - C (L t) + δ
    rw [← hd,he,← ht,← hk,eδ]
    ring
  · exact fun e => hc.ne on' (er.symm.trans (e.trans el))
  · intro i
    exact ⟨fun e => hc.ne (ho i).symm (er.symm.trans e),
      fun e => hc.ne (hn i).symm (el.symm.trans e)⟩
  · right
    change (∃ i, z i + y (p i) = c k + δ) ∧ ∃ i, z i + y (q i) = c t - δ
    rw [er,el]
    exact ⟨seen o p hp n on'.symm (by rw [sw0,ht];exact hc.ne (hn t))
      (by rw [sw1,hk]; exact hc.ne (hn k)),
      seen n q hq o on' (by rw [hnhead 0 (by decide),sw0,ht];exact hc.ne (ho t))
      (by rw [hnhead 1 (by decide),sw1,hk]; exact hc.ne (ho k))⟩


lemma close_shapes (h3 : H3) (h4 : H4)
    (x y z w : Fin 5 → ℚ) (c : Fin 4 → ℚ)
    (d e : Equiv.Perm (Fin 5)) (m : Equiv.Perm (Fin 4)) (a b u v r l : ℚ)
    (shape : (x ∘ d = ![u,u-6*a+b,u-2*a,u-4*a,u-b] ∧
      y ∘ e = ![v,v+6*a-b,v+4*a-b,v+2*a,v+4*a] ∧
      z ∘ d = ![r,r-a-b,r-b,r-2*b,r+a-2*b] ∧
      w ∘ e = ![l,l+a+b,l+a,l+b,l+2*b] ∧
      c ∘ m = ![r+v+3*a-2*b,r+v+5*a-2*b,r+v+4*a-2*b,r+v]) ∨
      (x ∘ d = ![u,u-12*a+2*b,u-6*a+b,u-7*a+b,u-a] ∧
      y ∘ e = ![v,v+12*a-2*b,v+11*a-2*b,v+6*a-b,v+7*a-b] ∧
      z ∘ d = ![r,r-4*a,r-2*a,r-b,r+2*a-b] ∧
      w ∘ e = ![l,l+4*a,l+6*a-b,l+2*a,l+b] ∧
      c ∘ m = ![r+v+7*a-2*b,r+v+9*a-2*b,r+v+8*a-2*b,r+v]))
    (obstruction :
      let x := x ∘ d
      let y := y ∘ e
      let z := z ∘ d
      let w := w ∘ e
      let c := c ∘ m
      Injective x ∧ Injective y ∧ Injective z ∧ Injective c ∧
    ∃ (p q f g : Equiv.Perm (Fin 5)) (t k : Fin 4) (A D B E : Fin 5),
      let U := fun i => x i + y i
      let T := fun i => x i + y (p i)
      let δ := U B - T A
      let R := c t - δ
      let L := c k + δ
      let seen := fun (j : Equiv.Perm (Fin 5)) (h : ℚ) => ∃ i, z i + y (j i) = h
      A ≠ D ∧ B ≠ E ∧ f A = B ∧ f D = E ∧
      (∀ i, i ≠ A → i ≠ D → T i = U (f i)) ∧
      (∀ i, x i + y (q i) = T (g i)) ∧
      t ≠ k ∧ (∀ j, j ≠ t → j ≠ k → seen p (c j) ∧ seen q (c j)) ∧
      z D + w (p D) - (z B + w B) = c k - c t + δ ∧
      R ≠ L ∧ (∀ i, R ≠ c i ∧ L ≠ c i) ∧
      ((seen p R ∧ seen q L) ∨ (seen p L ∧ seen q R))) : False := by
  dsimp only at obstruction
  rcases shape with ⟨X,Y,Z,W,C⟩ | ⟨X,Y,Z,W,C⟩
  · apply h3
    refine ⟨a,b,u,v,r,l,?_⟩
    rw [X,Y,Z,W,C] at obstruction
    exact obstruction
  · apply h4
    refine ⟨a,b,u,v,r,l,?_⟩
    rw [X,Y,Z,W,C] at obstruction
    exact obstruction

lemma swap_heads (P Q : Equiv.Perm (Fin 7))
    (hP : ∀ i, (P i).val < 2 ↔ i.val < 2)
    (hQ : ∀ i, (Q i).val < 2 ↔ i.val < 2)
    (hne : Q 0 ≠ P 0) : Q 0 = P 1 ∧ Q 1 = P 0 := by
  have h (f : Equiv.Perm (Fin 7)) (hf : ∀ i, (f i).val < 2 ↔ i.val < 2) :
      f 0 = 0 ∧ f 1 = 1 ∨ f 0 = 1 ∧ f 1 = 0 := by
    have n := f.injective.ne (by decide : (0 : Fin 7) ≠ 1)
    rcases letter ((hf 0).mpr (by decide)) with e|e <;>
      rcases letter ((hf 1).mpr (by decide)) with g|g <;> grind
  have hp := h P hP
  have hq := h Q hQ
  grind

lemma class_exclusion (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (A : Finset (Fin 6)) (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (hX : Injective X) (hY : Injective Y) (hZ : Injective Z) (hW : Injective W)
    (hD : Injective (fun i => X i - Z i)) (hc : Injective c)
    (M : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (N : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (hU : 6 ≤ (univ.image fun i => X i + Y i).card)
    (hu : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h)
    (stab : ∀ h i, (P h i).val < 2 ↔ i.val < 2)
    (hf : ∀ h g, h ≠ g →
      (univ.filter (fun i => P h i = P g i)).card ≤ 4 ∧
      (∀ i, P h i = P g i → ∃ k, c k = Z i + Y (P h i)) ∧
      ∀ i j, P h i = P g i → P h j = P g j → Z i + Y (P h i) = Z j + Y (P h j) → i = j)
    (ha : A.card = 4) (o n : Fin 6) (ho : o ∉ A) (hn : n ∉ A) (hon : o ≠ n)
    (t k : Fin 6) (ht : t ∈ A) (hk : k ∈ A) (htk : t ≠ k)
    (heads : ∀ h ∈ A, Z 0 + Y (P h 0) = c o ∧ Z 1 + Y (P h 1) = c n)
    (minor : ∀ h ∉ A, Z 0 + Y (P h 0) = c t ∧ Z 1 + Y (P h 1) = c k) : False := by
  obtain ⟨b,m,p,s,hb,hraw,hx,hy,hz,hw,hd,hc',hu',hp0,hs0,hp,hs,hu2,hc2,hr⟩ :=
    normalize A P S X Y Z W c hX hY hZ hW hD hc M N hU hu hf ha o n ho hn hon heads
  let x := fun i : Fin 5 => X (Fin.natAdd (m := 5) 2 i)
  let z := fun i : Fin 5 => Z (Fin.natAdd (m := 5) 2 i)
  let y := fun i : Fin 5 => Y (P b (Fin.natAdd (m := 5) 2 i))
  let w := fun i : Fin 5 => W (P b (Fin.natAdd (m := 5) 2 i))
  let C := fun i => c (m i)
  let U := fun i => x i + y i
  by_cases hi : Injective U
  · exact h1 ⟨x,y,z,w,C,p,s,hx,hy,hz,hw,hd,hc',hi,hp0,hs0,hp,hs,hu2,hc2,hr⟩
  have he : (univ.image U).card = 4 := by
    have hne : (univ.image U).card ≠ (univ : Finset (Fin 5)).card :=
      fun h => hi (fun _ _ e => (card_image_iff.mp h) (mem_univ _) (mem_univ _) e)
    have hle : (univ.image U).card ≤ (univ : Finset (Fin 5)).card := card_image_le
    have hlo : 4 ≤ (univ.image U).card := hu'
    rw [card_univ,Fintype.card_fin] at hne hle
    omega
  obtain ⟨d,e,j,g,a,a',u,v,r,l,hm,hshape⟩ := h2 x y z w C p s
    ⟨hx,hy,hz,hw⟩ ⟨hd,hc'⟩ he ⟨hp0,hs0⟩ hp hs hu2 hc2 hr
  apply close_shapes h3 h4 x y z w C d e j a a' u v r l hshape
  let J := fun i => Fin.natAdd (m := 5) 2 (d i)
  have hj : Injective J := slot_inj.comp d.injective
  have onto (i : Fin 7) (hi : ¬ i.val < 2) : ∃ k, J k = i := by
    obtain ⟨k,rfl⟩ := slot_exists i hi
    exact ⟨d.symm k, by simp [J]⟩
  let L := fun i => (m (j i)).val
  have hl : Injective L := Subtype.val_injective.comp (m.injective.comp j.injective)
  have memL (i) : L i ∈ A := (m (j i)).property
  obtain ⟨i,hi⟩ := (j.trans m).surjective ⟨t,ht⟩
  obtain ⟨i',hi'⟩ := (j.trans m).surjective ⟨k,hk⟩
  have ei : L i = t := congrArg Subtype.val hi
  have ei' : L i' = k := congrArg Subtype.val hi'
  have hswap (h) (hh : h = o ∨ h = n) : P h 0 = P b 1 ∧ P h 1 = P b 0 := by
    have hna : h ∉ A := hh.elim (fun e => e.symm ▸ ho) (fun e => e.symm ▸ hn)
    apply swap_heads _ _ (stab b) (stab h)
    intro eq
    have he' := (minor h hna).1
    rw [eq, (heads b hb).1] at he'
    exact ho (hc he' ▸ ht)
  have H := extend P S X Y Z W c hX hY hZ hc M N hu stab (m g) o n hon L hl
    (fun i h => ho (h ▸ memL i)) (fun i h => hn (h ▸ memL i)) i i'
    (fun h => htk (ei.symm.trans ((congrArg L h).trans ei')))
    (heads _ (m g).property).1 (heads _ (m g).property).2
    (fun h hh => by
      have sw := hswap h hh
      have hv := heads _ (m g).property
      rw [hY (add_left_cancel (hv.1.trans (heads b hb).1.symm)),
          hY (add_left_cancel (hv.2.trans (heads b hb).2.symm))]
      exact sw)
    (by rw [ei]; exact (minor _ ho).1)
    (by rw [ei']; exact (minor _ ho).2)
    J hj (fun i => outslot (d i)) onto
  have hm' (i) : P b (Fin.natAdd (m := 5) 2 (e i)) = P (m g) (J i) := by
    change P b (Fin.natAdd (m := 5) 2 (e i)) = P (m g) (Fin.natAdd (m := 5) 2 (d i))
    rw [← hm]
    exact hraw _ _
  have ey : y ∘ e = Y ∘ P (m g) ∘ J := funext fun i => congrArg Y (hm' i)
  have ew : w ∘ e = W ∘ P (m g) ∘ J := funext fun i => congrArg W (hm' i)
  rw [ey,ew]
  exact H


theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro h1 h2 h3 h4 ⟨P,S,X,Y,Z,W,c,H⟩
  dsimp only at H
  rcases H with ⟨M,N,hX,hY,hZ,hW,hD,hU,hc,hu,_,_,_,stab,_,_,_,_,hf,_,ha,_,hlo,hhi,
    r,s,t,v,hr,hs,hrs,ht,hv,htv,_,head,other⟩
  let A := univ.filter fun h => P h 0 = 0
  have bound (i j) (hij : i ≠ j) :
      (univ.filter (fun a => P i a = P j a)).card ≤ 4 ∧
      (∀ a, P i a = P j a → ∃ k, c k = Z a + Y (P i a)) ∧
      ∀ a b, P i a = P j a → P i b = P j b → Z a + Y (P i a) = Z b + Y (P i b) → a = b := by
    obtain ⟨hinj,hsub,hcard,_⟩ := hf i j hij
    have hm (l) (hl : P i l = P j l) : l ∈ univ.filter fun q => P i q = P j q :=
      mem_filter.mpr ⟨mem_univ _,hl⟩
    refine ⟨hcard, ?_, fun l m hl hh => hinj (hm l hl) (hm m hh)⟩
    intro l hl
    obtain ⟨k,_,he⟩ := mem_image.mp (hsub (mem_image.mpr ⟨l,hm l hl,rfl⟩))
    exact ⟨k,he⟩
  by_cases h : A.card = 4
  · exact class_exclusion h1 h2 h3 h4 A P S X Y Z W c hX hY hZ hW hD hc M N hU hu stab
      bound h r s hr hs hrs t v ht hv htv head other
  · have he : A.card = 2 := by
      change A.card ≠ 3 at ha
      change 2 ≤ A.card at hlo
      change A.card ≤ 4 at hhi
      omega
    exact class_exclusion h1 h2 h3 h4 Aᶜ P S X Y Z W c hX hY hZ hW hD hc M N hU hu stab
      bound (by simp [card_compl,he]) t v (by simpa [A] using ht) (by simpa [A] using hv) htv
      r s (mem_compl.mpr hr) (mem_compl.mpr hs) hrs
      (fun i hi => other _ (mem_compl.mp hi)) (fun i hi => head _ (by simpa [A] using hi))

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
