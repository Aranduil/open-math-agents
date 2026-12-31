import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# The two incidence patterns for seven rows

Scale the abscissae by the common slope. The six permutations omitting
a pencil direction give the same multiset of differences, since their sum
is fixed and six values are prescribed. Each projected ratio occurs in
five of them. H3 gives movement, support and linear independence.
H1 asks for a classification by two incidence tables. A one in position
7*i+j of a mask allows the cell in row i and column j, up to transposition. No general
position assumptions on the charts are needed. H2 excludes the two
tables using the permutations that omit a difference.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ A B C D : Finset ℝ, A.card = 7 → B.card = 7 → C.card = 6 → D.card = 6 →
  0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D →
  ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y) = B ∧
    C ⊆ A.image (fun u => f y u - u) ∧ 0 ∉ A.image (fun u => f y u - u) ∧
    D.erase y ⊆ A.image (fun u => f y u / u) ∧ y ∉ A.image (fun u => f y u / u)) →
  (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) →
  ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧
  18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧
  ∀ t : ℝ → ℝ, (∑ y ∈ D, t y) = 0 →
    (∀ H : ℝ → ℝ, (∑ y ∈ D, t y * ∑ u ∈ A, H (f y u / u)) = 0) → ∀ y ∈ D, t y = 0) →
  ∃ b rev : Bool,
  let L : Fin 6 → ℕ := if b then
    ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112]
    else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]
  let M : Fin 7 → ℕ := if b then
    ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688]
    else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]
  ∃ X Y : Fin 7 → ℝ, ∃ R : Fin 6 → ℝ, ∃ J : ℝ → Fin 7,
    univ.image X = A ∧ univ.image Y = B ∧ univ.image R = D ∧ Set.InjOn J ↑C ∧
    (∀ i j r, Y j = R r * X i → (L r).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val) = true) ∧
    (∀ i j x, x ∈ C → Y j = X i + x → (M (J x)).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val) = true)

def H2 : Prop :=
  ∀ b rev : Bool,
  let L : Fin 6 → ℕ := if b then
    ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112]
    else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]
  let M : Fin 7 → ℕ := if b then
    ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688]
    else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]
  ∀ T : Finset (Fin 7), T.card = 6 →
    (∀ h ∈ T, ∃ g : Fin 7 → Fin 7, Function.Injective g ∧
      (∀ r : Fin 6, ∃ i : Fin 7, (L r).testBit (if rev then 7*(g i).val+i.val else 7*i.val+(g i).val) = true) ∧
      (∀ j ∈ T.erase h, ∃ i : Fin 7, (M j).testBit (if rev then 7*(g i).val+i.val else 7*i.val+(g i).val) = true)) → False

def H3 : Prop :=
  ∀ A B C D : Finset ℝ, A.card = 7 → B.card = 7 → C.card = 6 → D.card = 6 →
  0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D →
  ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y) = B ∧
    C ⊆ A.image (fun u => f y u - u) ∧ 0 ∉ A.image (fun u => f y u - u) ∧
    D.erase y ⊆ A.image (fun u => f y u / u) ∧ y ∉ A.image (fun u => f y u / u)) →
  (∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧
  18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧
  ∀ t : ℝ → ℝ, (∑ y ∈ D, t y) = 0 →
    (∀ H : ℝ → ℝ, (∑ y ∈ D, t y * ∑ u ∈ A, H (f y u / u)) = 0) → ∀ y ∈ D, t y = 0


theorem bridge (cls : H1) (fin : H2) (bound : H3) :
  ∀ A B C D : Finset ℝ, A.card = 7 → B.card = 7 → C.card = 6 → D.card = 6 →
  0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D →
  ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y) = B ∧
    C ⊆ A.image (fun u => f y u - u) ∧ 0 ∉ A.image (fun u => f y u - u) ∧
    D.erase y ⊆ A.image (fun u => f y u / u) ∧ y ∉ A.image (fun u => f y u / u)) →
  (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) →
  (∀ x ∈ C, ∃ g : ℝ → ℝ, A.image g = B ∧
    C.erase x ⊆ A.image (fun u => g u - u) ∧ D ⊆ A.image (fun u => g u / u)) → False := by
  intro A B C D na nb nc nd sa sb sc sd od f hf rich hh
  obtain ⟨b,rev,X,Y,R,J,ex,ey,er,ji,ray,sym⟩ :=
    cls A B C D na nb nc nd sa sb sc sd od f hf rich
      (bound A B C D na nb nc nd sa sb sc sd od f hf)
  have xi : Function.Injective X := by
    have e := card_image_iff.mp (show (univ.image X).card = univ.card by rw [ex,na]; simp)
    exact fun _ _ h => e (mem_univ _) (mem_univ _) h
  have xA (i) : X i ∈ A := ex ▸ mem_image_of_mem _ (mem_univ i)
  apply fin b rev (C.image J) ((card_image_iff.mpr ji).trans nc)
  intro h hh'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh'
  obtain ⟨g,eg,cg,dg⟩ := hh x hx
  have gi := card_image_iff.mp (show (A.image g).card = A.card by rw [eg,na,nb])
  have find (i) : ∃ j, Y j = g (X i) := by
    have gb : g (X i) ∈ univ.image Y := by rw [ey,← eg]; exact mem_image_of_mem _ (xA i)
    obtain ⟨j,_,eq⟩ := mem_image.mp gb
    exact ⟨j,eq⟩
  choose G GG using find
  refine ⟨G,?_,?_,?_⟩
  · intro i j e
    exact xi (gi (xA i) (xA j) (by rw [← GG,← GG,e]))
  · intro r
    have hr : R r ∈ D := er ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨t,ht,e⟩ := mem_image.mp (dg hr)
    rw [← ex] at ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    refine ⟨i,ray i (G i) r ?_⟩
    rw [GG]
    exact (div_eq_iff (show X i ≠ 0 from fun z => sa (z ▸ xA i))).mp e
  intro j hj
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
  obtain ⟨t,ht,e⟩ := mem_image.mp (cg (mem_erase.mpr ⟨fun h => ne (congrArg J h),hz⟩))
  rw [← ex] at ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  refine ⟨i,sym i (G i) z hz ?_⟩
  rw [GG]
  exact sub_eq_iff_eq_add'.mp e

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro cls fin bound X gc line cap unique a b c d la lb lc ld na nb nc nd ab gap cd U
    s t u v si ti uv un sn tn k kn kc kd hit cell two f pick shared avoid dense
  have sub : c ∪ d ⊆ U := by
    intro z hz
    exact mem_sdiff.mpr ⟨by
      rcases mem_union.mp hz with h|h
      · obtain ⟨w,_,e⟩ := lc
        rw [e] at h
        exact (mem_filter.mp h).1
      · obtain ⟨w,_,e⟩ := ld
        rw [e] at h
        exact (mem_filter.mp h).1, fun h => disjoint_left.mp gap h hz⟩
  have cl {i} (hi : i ∈ c) := sub (mem_union_left d hi)
  have dl {i} (hi : i ∈ d) := sub (mem_union_right c hi)
  let S := fun p => k * s p
  let T := fun p => u p / k
  have ks : Set.InjOn S ↑a := fun _ hi _ hj eq => si hi hj (mul_left_cancel₀ kn eq)
  have vc : Set.InjOn v ↑c := by
    intro i hi j hj eq
    exact uv (cl hi) (cl hj)
      (Prod.ext (((kc i (cl hi)).mp hi).trans ((kc j (cl hj)).mp hj).symm) eq)
  have ud : Set.InjOn T ↑d := by
    intro i hi j hj eq
    exact uv (dl hi) (dl hj)
      (Prod.ext ((div_left_inj' kn).mp eq)
        (((kd i (dl hi)).mp hi).trans ((kd j (dl hj)).mp hj).symm))
  let A := a.image S
  let B := b.image t
  let C := c.image v
  let D := d.image T
  have rows : ∀ x ∈ A, ∃ p ∈ a, S p = x := fun _ hx => mem_image.mp hx
  choose! r hr using rows
  have rs (p) (hp : p ∈ a) : r (S p) = p :=
    ks (hr _ (mem_image_of_mem S hp)).1 hp (hr _ (mem_image_of_mem S hp)).2
  let F := fun z x => t (f z (r x))
  have valid {z} (hz : z ∈ c ∪ d) : A.image (F z) = B := by
    change (a.image S).image (F z) = b.image t
    rw [← (pick z hz).1,image_image,image_image]
    apply image_congr
    intro p hp
    simp only [Function.comp_apply,F,rs p hp]
  have hc {z} (hz : z ∈ c ∪ d) {i} (hi : i ∈ c) :
      v i ∈ A.image (fun x => F z x - x) ↔ i ≠ z := by
    unfold A
    rw [image_image,mem_image,← (pick z hz).2 i (cl hi)]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    change t (f z (r (S p))) - S p = v i ↔ t (f z p) = u i * s p + v i
    rw [rs p hp,(kc i (cl hi)).mp hi,sub_eq_iff_eq_add']
  have hd {z} (hz : z ∈ c ∪ d) {i} (hi : i ∈ d) :
      T i ∈ A.image (fun x => F z x / x) ↔ i ≠ z := by
    unfold A
    rw [image_image,mem_image,← (pick z hz).2 i (dl hi)]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    change t (f z (r (S p))) / S p = u i / k ↔ t (f z p) = u i * s p + v i
    rw [rs p hp,(kd i (dl hi)).mp hi,add_zero]
    unfold S
    field_simp [kn,sn p hp]
  have dirs : ∀ y ∈ D, ∃ z ∈ d, T z = y := fun _ hy => mem_image.mp hy
  choose! w hw using dirs
  refine bridge cls fin bound A B C D ((card_image_iff.mpr ks).trans na)
    ((card_image_iff.mpr ti).trans nb) ((card_image_iff.mpr vc).trans nc)
    ((card_image_iff.mpr ud).trans nd) ?_ ?_ ?_ ?_ ?_ (fun y => F (w y)) ?_ ?_ ?_
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact mul_ne_zero kn (sn _ hi) eq
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact tn _ hi eq
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact disjoint_left.mp cd hi ((kd _ (cl hi)).mpr eq)
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact div_ne_zero (un _ (dl hi)) kn eq
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact disjoint_right.mp cd hi ((kc _ (dl hi)).mpr ((div_eq_one_iff_eq kn).mp eq))
  · intro y hy
    obtain ⟨hz,ey⟩ := hw y hy
    have h := mem_union_right c hz
    refine ⟨valid h,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (hc h hi).mpr (fun e => disjoint_left.mp cd hi (e.symm ▸ hz))
    · intro e
      obtain ⟨x,hx,e⟩ := mem_image.mp e
      exact avoid _ h _ (hr _ hx).1 ((sub_eq_zero.mp e).trans (hr _ hx).2.symm)
    · intro x hx
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (hd h hi).mpr (fun e => ne ((congrArg T e).trans ey))
    · intro e
      exact (hd h hz).mp (ey.symm ▸ e) rfl
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    let V := (a ×ˢ b).filter fun e => hit e.1 e.2 z
    have n : 3 ≤ V.card := (dense z (dl hz)).1.trans (card_le_card inter_subset_left)
    let m := fun e : (ℝ × ℝ) × (ℝ × ℝ) => S e.1
    have ii : Set.InjOn m ↑V := by
      intro i hi j hj eq
      obtain ⟨ii,ie⟩ := mem_filter.mp hi
      obtain ⟨jj,je⟩ := mem_filter.mp hj
      have e := ks (mem_product.mp ii).1 (mem_product.mp jj).1 eq
      unfold hit at ie je
      exact Prod.ext e (ti (mem_product.mp ii).2 (mem_product.mp jj).2 (by rw [ie,je,e]))
    apply (n.trans_eq (card_image_iff.mpr ii).symm).trans
    apply card_le_card
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨ii,ie⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_image_of_mem S (mem_product.mp ii).1,
      mem_image.mpr ⟨i.2,(mem_product.mp ii).2,?_⟩⟩
    unfold hit at ie
    simp only [T,m,S,← mul_assoc,div_mul_cancel₀ _ kn,ie,(kd z (dl hz)).mp hz,add_zero]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have h := mem_union_left d hz
  refine ⟨F z,valid h,?_,?_⟩
  · intro y hy
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (hc h hi).mpr (fun e => ne (congrArg v e))
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact (hd h hi).mpr (fun e => disjoint_right.mp cd hi (e.symm ▸ hz))

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

