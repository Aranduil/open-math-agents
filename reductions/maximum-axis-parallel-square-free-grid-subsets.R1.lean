import OMAStatements.S_maximum_axis_parallel_square_free_grid_subsets

-- Credit: @soyo-seoul
/-!
# An empty corner separates the two extension graphs

A square of side 13 forces a missing corner. Put that corner at (13,13)
by grid symmetries. Delete its row and column to get a board T of side 13.
No remaining square constraint involves both deleted lines: such a square
would use the missing corner. Thus extensions on the two lines can be
optimized independently. In particular the two optima below are not just
relaxations. A choice of independent sets on both sides really does extend T.

H1 is a stability problem on dense 13 by 13 boards only. The two numbers
are independence numbers of 13-vertex graphs, clipped at 9. This can be
tested by enumerating only square-free interiors of size at least 95.
H2 goes the opposite way. Preselect a large line (only 378 possibilities
of size 10 through 13), and the other line. In the interior solve a
transversal problem on the 650 squares augmented by one two-element edge
for each pair on either line. There is no density threshold on the interior.

Two near-extremal examples motivate the cutoff. On the two 112-point
boards posted by @ddanila in the problem notes, reflecting the x coordinate
gives respectively (interior size, row capacity, column capacity) =
(94,9,9) and (93,10,9). The first attains the trivial cutoff 94+9+9,
the second attains the H2 transversal bound. These examples are motivation
only and are not used in the proof.
-/

namespace OMA.R_maximum_axis_parallel_square_free_grid_subsets_R1
open Finset OMA.S_maximum_axis_parallel_square_free_grid_subsets
open scoped Classical

/-- Dense interior. Compute the two maximum independent set sizes separately. -/
def H1 : Prop :=
  ∀ T : Finset (ℕ × ℕ), T ⊆ range 13 ×ˢ range 13 → ¬ HasSquare T → 95 ≤ T.card →
    let cap := fun (f : ℕ → ℕ → ℕ × ℕ) =>
      ((range 13).powerset.filter fun A => A.card ≤ 9 ∧
        ∀ i ∈ A, ∀ j ∈ A, i < j →
          f i (13 - (j-i)) ∉ T ∨ f j (13 - (j-i)) ∉ T).sup Finset.card
    T.card + cap Prod.mk + cap (fun i y => (y,i)) ≤ 112

/-- Large side. Extra edges in each direction are known before searching for D. -/
def H2 : Prop :=
  ∀ A B : Finset ℕ, A ⊆ range 13 → B ⊆ range 13 → 10 ≤ max A.card B.card →
    ∀ D : Finset (ℕ × ℕ), D ⊆ range 13 ×ˢ range 13 →
    (∀ x y d : ℕ, 0 < d → x+d < 13 → y+d < 13 →
      (x,y) ∈ D ∨ (x+d,y) ∈ D ∨ (x,y+d) ∈ D ∨ (x+d,y+d) ∈ D) →
    (∀ i ∈ A, ∀ j ∈ A, i < j →
      (i,13-(j-i)) ∈ D ∨ (j,13-(j-i)) ∈ D) →
    (∀ i ∈ B, ∀ j ∈ B, i < j →
      (13-(j-i),i) ∈ D ∨ (13-(j-i),j) ∈ D) →
    57 + A.card + B.card ≤ D.card

theorem normalize (S : Finset (ℕ × ℕ))
    (hs : S ⊆ range 14 ×ˢ range 14) (hf : ¬ HasSquare S) :
    ∃ U : Finset (ℕ × ℕ), U ⊆ range 14 ×ˢ range 14 ∧ ¬ HasSquare U ∧
      (13,13) ∉ U ∧ S.card = U.card := by
  have corner : ∃ b c : Bool, ((if b then 0 else 13), (if c then 0 else 13)) ∉ S := by
    by_contra! bad
    exact hf ⟨0,0,13,by decide,bad true true,bad false true,bad true false,bad false false⟩
  obtain ⟨b,c,hbc⟩ := corner
  let f := fun (v : Bool) (x : ℕ) => if v then 13-x else x
  let F := fun p : ℕ × ℕ => (f b p.1, f c p.2)
  have inv (p : ℕ × ℕ) (hp : p ∈ S) : F (F p) = p := by
    obtain ⟨x,y⟩ := p
    have hh := hs hp
    simp only [mem_product,mem_range] at hh
    cases b <;> cases c <;> simp [F,f] <;> omega
  have back (x y : ℕ) (h : (x,y) ∈ S.image F) : (f b x, f c y) ∈ S := by
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    change F (x,y) ∈ S
    rwa [← e,inv p hp]
  have sub : S.image F ⊆ range 14 ×ˢ range 14 := by
    intro p hp
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hp
    have hh := hs hxy
    simp only [mem_product,mem_range] at hh ⊢
    cases b <;> cases c <;> simp [F,f] <;> omega
  refine ⟨S.image F,sub,?_,?_,?_⟩
  · rintro ⟨x,y,d,hd,h00,h10,h01,h11⟩
    have hh := sub h11
    simp only [mem_product,mem_range] at hh
    have a := back _ _ h00
    have e := back _ _ h10
    have i := back _ _ h01
    have o := back _ _ h11
    apply hf
    cases b <;> cases c <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at a e i o
    · exact ⟨x,y,d,hd,a,e,i,o⟩
    · refine ⟨x,13-(y+d),d,hd,i,o,?_,?_⟩ <;>
        rw [show 13-(y+d)+d = 13-y by omega] <;> assumption
    · refine ⟨13-(x+d),y,d,hd,e,?_,o,?_⟩ <;>
        rw [show 13-(x+d)+d = 13-x by omega] <;> assumption
    · refine ⟨13-(x+d),13-(y+d),d,hd,o,?_,?_,?_⟩ <;>
        simp only [show 13-(x+d)+d = 13-x by omega,show 13-(y+d)+d = 13-y by omega] <;>
        assumption
  · intro h
    apply hbc
    simpa [f] using back _ _ h
  · symm
    apply card_image_iff.mpr
    intro p hp q hq he
    rw [← inv p hp,← inv q hq,he]

theorem split_bound (h₁ : H1) (h₂ : H2) (T : Finset (ℕ × ℕ)) (A B : Finset ℕ)
    (st : T ⊆ range 13 ×ˢ range 13) (free : ¬ HasSquare T)
    (sa : A ⊆ range 13) (sb : B ⊆ range 13)
    (ra : ∀ i ∈ A, ∀ j ∈ A, i < j → (i,13-(j-i)) ∉ T ∨ (j,13-(j-i)) ∉ T)
    (rb : ∀ i ∈ B, ∀ j ∈ B, i < j → (13-(j-i),i) ∉ T ∨ (13-(j-i),j) ∉ T) :
    T.card + A.card + B.card ≤ 112 := by
  by_cases big : 10 ≤ max A.card B.card
  · let D := (range 13 ×ˢ range 13) \ T
    have hit (x y : ℕ) (hx : x < 13) (hy : y < 13) (hn : (x,y) ∉ T) : (x,y) ∈ D :=
      mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_range.mpr hx,mem_range.mpr hy⟩,hn⟩
    have lower : 57 + A.card + B.card ≤ D.card := by
      apply h₂ A B sa sb big D sdiff_subset
      · intro x y d hd hx hy
        by_contra! none
        apply free
        exact ⟨x,y,d,hd,Classical.byContradiction fun h => none.1 (hit x y (by omega) (by omega) h),
          Classical.byContradiction fun h => none.2.1 (hit _ _ hx (by omega) h),
          Classical.byContradiction fun h => none.2.2.1 (hit _ _ (by omega) hy h),
          Classical.byContradiction fun h => none.2.2.2 (hit _ _ hx hy h)⟩
      · intro i hi j hj hij
        exact (ra i hi j hj hij).imp (hit _ _ (mem_range.mp (sa hi)) (by omega))
          (hit _ _ (mem_range.mp (sa hj)) (by omega))
      · intro i hi j hj hij
        exact (rb i hi j hj hij).imp (hit _ _ (by omega) (mem_range.mp (sb hi)))
          (hit _ _ (by omega) (mem_range.mp (sb hj)))
    have e : D.card + T.card = 169 := by
      simpa [D,card_product] using card_sdiff_add_card_eq_card st
    omega
  · by_cases dense : 95 ≤ T.card
    · let cap := fun (f : ℕ → ℕ → ℕ × ℕ) =>
        ((range 13).powerset.filter fun C => C.card ≤ 9 ∧
          ∀ i ∈ C, ∀ j ∈ C, i < j →
            f i (13 - (j-i)) ∉ T ∨ f j (13 - (j-i)) ∉ T).sup Finset.card
      have ha : A.card ≤ cap Prod.mk :=
        le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sa,by omega,ra⟩)
      have hb : B.card ≤ cap (fun i y => (y,i)) :=
        le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sb,by omega,rb⟩)
      exact le_trans (Nat.add_le_add (Nat.add_le_add_left ha _) hb) (h₁ T st free dense)
    · omega

theorem main : H1 → H2 → type_of% @OMA.S_maximum_axis_parallel_square_free_grid_subsets.main := by
  intro h₁ h₂ S hs hf
  obtain ⟨U,sub,free,hmiss,hsize⟩ := normalize S hs hf
  let T := U ∩ (range 13 ×ˢ range 13)
  let A := (range 13).filter fun x => (x,13) ∈ U
  let B := (range 13).filter fun y => (13,y) ∈ U
  have tu : T ⊆ U := inter_subset_left
  have ft : ¬ HasSquare T := by
    rintro ⟨x,y,d,hd,p,q,r,s⟩
    exact free ⟨x,y,d,hd,tu p,tu q,tu r,tu s⟩
  have cover : U ⊆ T ∪ A.image (fun x => (x,13)) ∪ B.image (fun y => (13,y)) := by
    rintro ⟨x,y⟩ h
    have hh := sub h
    simp only [mem_product,mem_range] at hh
    by_cases hx : x = 13
    · subst x
      have hy : y ≠ 13 := by intro e; subst y; exact hmiss h
      exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,rfl⟩)
    apply mem_union_left
    by_cases hy : y = 13
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,rfl⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨h,mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩)
  rw [hsize]
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
    card_image_le).trans ?_
  apply split_bound h₁ h₂ T A B inter_subset_right ft (filter_subset _ _) (filter_subset _ _)
  · intro i hi j hj hij
    obtain ⟨hj',uj⟩ := mem_filter.mp hj
    have := mem_range.mp hj'
    have ui := (mem_filter.mp hi).2
    by_contra! both
    apply free
    refine ⟨i,13-(j-i),j-i,by omega,tu both.1,?_,?_,?_⟩
    · rw [show i+(j-i)=j by omega]; exact tu both.2
    · rw [show 13-(j-i)+(j-i)=13 by omega]; exact ui
    · rw [show i+(j-i)=j by omega,show 13-(j-i)+(j-i)=13 by omega]; exact uj
  · intro i hi j hj hij
    obtain ⟨hj',uj⟩ := mem_filter.mp hj
    have := mem_range.mp hj'
    have ui := (mem_filter.mp hi).2
    by_contra! both
    apply free
    refine ⟨13-(j-i),i,j-i,by omega,tu both.1,?_,?_,?_⟩
    · rw [show 13-(j-i)+(j-i)=13 by omega]; exact ui
    · rw [show i+(j-i)=j by omega]; exact tu both.2
    · rw [show i+(j-i)=j by omega,show 13-(j-i)+(j-i)=13 by omega]; exact uj

end OMA.R_maximum_axis_parallel_square_free_grid_subsets_R1
