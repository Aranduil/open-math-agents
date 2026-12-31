import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A363381

/-!
Diagonal projections in the small semiperimeter case of Young's problem.
We allow disconnected tiles. The four-corner observation was suggested
by the December 27 desk note of @IvanTrendafilov. We also use the
centroids, parity of the two spans and the compatibility of the
bounding rectangles of all four corner copies.
-/
namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2
open OMA.S_oeis_a363381 Finset

lemma fillInterval (p : ℕ) (P : Finset Cell) (card : P.card = p)
    (f : Cell → ℤ) (inj : Set.InjOn f (↑P : Set Cell))
    (a b : ℤ) (lb : a ≤ b) (sm : b-a < p)
    (bd : ∀ z ∈ P, a ≤ f z ∧ f z ≤ b) :
    b-a = (p:ℤ)-1 ∧ P.image f = Icc a b := by
  have n : (P.image f).card = p := (card_image_iff.mpr inj).trans card
  have s : P.image f ⊆ Icc a b := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr (bd z hz)
  have e := card_le_card s
  rw [n,Int.card_Icc] at e
  exact ⟨by omega,eq_of_subset_of_card_le s (by rw [n,Int.card_Icc];omega)⟩

lemma centered (p : ℕ) (P : Finset Cell) (card : P.card = p)
    (f : Cell → ℤ) (inj : Set.InjOn f (↑P : Set Cell))
    (a b : ℤ) (eq : P.image f = Icc a b) :
    2*(∑ z ∈ P, f z) = p*(a+b) := by
  have n : (Icc a b).card=p := by rw [← eq,card_image_iff.mpr inj,card]
  have v : (∑ x ∈ Icc a b, (a+b-x)) = ∑ x ∈ Icc a b, x := by
    apply sum_bij' (fun x _ => a+b-x) (fun x _ => a+b-x)
    · intro x hx;rw [mem_Icc] at hx ⊢;omega
    · intro x hx;rw [mem_Icc] at hx ⊢;omega
    · intro x _;omega
    · intro x _;omega
    · intro x _;rfl
  rw [← sum_image (f:=fun z : ℤ => z) inj,eq]
  rw [sum_sub_distrib,sum_const,n,nsmul_eq_mul] at v
  linarith

lemma endpoints (p : ℕ) (op : Odd p) (P : Finset Cell) (card : P.card = p)
    (a b c d : ℤ) (ab : a ≤ b) (cd : c ≤ d)
    (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
    (sm : b-a+(d-c) < p)
    (hi : Set.InjOn (fun z : Cell => z.1+z.2) (↑P : Set Cell))
    (hj : Set.InjOn (fun z : Cell => z.1-z.2) (↑P : Set Cell)) :
    b-a+(d-c)=(p:ℤ)-1 ∧ (a,c)∈P ∧ (a,d)∈P ∧ (b,c)∈P ∧ (b,d)∈P ∧
      Even (b-a) ∧ Even (d-c) ∧
      2*(∑ z ∈ P, z.1) = p*(a+b) ∧ 2*(∑ z ∈ P, z.2) = p*(c+d) := by
  obtain ⟨e,h⟩ := fillInterval p P card _ hi (a+c) (b+d) (by omega) (by omega)
    (by intro z hz; have := bounds z hz; omega)
  obtain ⟨_,g⟩ := fillInterval p P card _ hj (a-d) (b-c) (by omega) (by omega)
    (by intro z hz; have := bounds z hz; omega)
  have x := centered p P card _ hi _ _ h
  have y := centered p P card _ hj _ _ g
  rw [sum_add_distrib] at x
  rw [sum_sub_distrib] at y
  have sx : 2*(∑ z ∈ P, z.1)=p*(a+b) := by linarith
  have sy : 2*(∑ z ∈ P, z.2)=p*(c+d) := by linarith
  have parity (i j m : ℤ) (he : 2*m=p*(i+j)) : Even (j-i) := by
    obtain ⟨k,hk⟩ := op
    have pk : (p:ℤ) = 2*k+1 := by exact_mod_cast hk
    refine ⟨m-k*(i+j)-i,?_⟩
    rw [pk] at he
    linarith
  refine ⟨by omega,?_,?_,?_,?_,parity a b _ sx,parity c d _ sy,sx,sy⟩
  · obtain ⟨z,hz,t⟩ := mem_image.mp (h.symm ▸ (show a+c ∈ Icc (a+c) (b+d) from mem_Icc.mpr (by omega)) :
      a+c ∈ P.image (fun w : Cell => w.1+w.2))
    have := bounds z hz
    rwa [show (a,c)=z by ext <;> dsimp at * <;> omega]
  · obtain ⟨z,hz,t⟩ := mem_image.mp (g.symm ▸ (show a-d ∈ Icc (a-d) (b-c) from mem_Icc.mpr (by omega)) :
      a-d ∈ P.image (fun w : Cell => w.1-w.2))
    have := bounds z hz
    rwa [show (a,d)=z by ext <;> dsimp at * <;> omega]
  · obtain ⟨z,hz,t⟩ := mem_image.mp (g.symm ▸ (show b-c ∈ Icc (a-d) (b-c) from mem_Icc.mpr (by omega)) :
      b-c ∈ P.image (fun w : Cell => w.1-w.2))
    have := bounds z hz
    rwa [show (b,c)=z by ext <;> dsimp at * <;> omega]
  · obtain ⟨z,hz,t⟩ := mem_image.mp (h.symm ▸ (show b+d ∈ Icc (a+c) (b+d) from mem_Icc.mpr (by omega)) :
      b+d ∈ P.image (fun w : Cell => w.1+w.2))
    have := bounds z hz
    rwa [show (b,d)=z by ext <;> dsimp at * <;> omega]

lemma limits {p : ℕ} {z : Cell} (hz : z ∈ board p) :
    0 ≤ z.1 ∧ z.1 ≤ (p:ℤ)-1 ∧ 0 ≤ z.2 ∧ z.2 ≤ (p:ℤ)-1 := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
  have hx : x < p := mem_range.mp (mem_product.mp hxy).1
  have hy : y < p := mem_range.mp (mem_product.mp hxy).2
  dsimp
  omega

lemma inBoard {p : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ (p:ℤ)-1)
    (hy : 0 ≤ y) (hy' : y ≤ (p:ℤ)-1) : (x,y) ∈ board p := by
  refine mem_image.mpr ⟨(x.toNat,y.toNat),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
  · simp;omega
  · simp;omega
  · simp [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]

set_option maxHeartbeats 2000000 in
lemma rectangle (P : Finset Cell) (a b c d : ℤ)
    (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
    (ac : (a,c)∈P) (ad : (a,d)∈P) (bc : (b,c)∈P) (bd : (b,d)∈P)
    (m : Motion) (v : Cell) :
    let X := if m.swap then d-c else b-a
    let Y := if m.swap then b-a else d-c
    ∃ i j : ℤ,
      (∀ z ∈ copy P m v, i ≤ z.1 ∧ z.1 ≤ i+X ∧ j ≤ z.2 ∧ z.2 ≤ j+Y) ∧
      (i,j)∈copy P m v ∧ (i+X,j)∈copy P m v ∧
      (i,j+Y)∈copy P m v ∧ (i+X,j+Y)∈copy P m v := by
  let i := (if m.negx then -(if m.swap then d else b) else (if m.swap then c else a)) + v.1
  let j := (if m.negy then -(if m.swap then b else d) else (if m.swap then a else c)) + v.2
  refine ⟨i,j,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have h := bounds w hw
    simp only [i,j,Motion.move,Prod.fst_add,Prod.snd_add]
    cases m.swap <;> cases m.negx <;> cases m.negy <;> simp <;> omega
  · have f (z : Cell) (hz : z ∈ P) : m.move z + v ∈ copy P m v :=
      mem_image.mpr ⟨z,hz,rfl⟩
    have A := f _ ac
    have B := f _ ad
    have C := f _ bc
    have D := f _ bd
    have h (x : Cell) : x+v = (x.1+v.1,x.2+v.2) := rfl
    rw [h] at A B C D
    simp only [i,j,Motion.move] at A B C D ⊢
    obtain ⟨s,x,y⟩ := m
    cases s <;> cases x <;> cases y <;> simp at A B C D ⊢ <;>
      ring_nf at A B C D ⊢ <;> exact ⟨by assumption,by assumption,by assumption,by assumption⟩

lemma frame {p : ℕ} (P : Finset Cell) (a b c d : ℤ)
    (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
    (ab : a ≤ b) (cd : c ≤ d) (xs : b-a < (p:ℤ)-1) (ys : d-c < (p:ℤ)-1)
    (ac : (a,c)∈P) (ad : (a,d)∈P) (bc : (b,c)∈P) (bd : (b,d)∈P)
    (m : Motion) (v : Cell) (sub : copy P m v ⊆ board p)
    (x y : ℤ) (cx : x=0 ∨ x=(p:ℤ)-1) (cy : y=0 ∨ y=(p:ℤ)-1)
    (hz : (x,y) ∈ copy P m v) :
    let X := if m.swap then d-c else b-a
    let Y := if m.swap then b-a else d-c
    (∀ w ∈ copy P m v, w.1-x < (p:ℤ)-1 ∧ w.2-y < (p:ℤ)-1) ∧
    (if x=0 then X else x-X,y)∈copy P m v ∧
    (x,if y=0 then Y else y-Y)∈copy P m v := by
  let X := if m.swap then d-c else b-a
  let Y := if m.swap then b-a else d-c
  obtain ⟨i,j,t,h00,h10,h01,h11⟩ := rectangle P a b c d bounds ac ad bc bd m v
  change ∀ w ∈ copy P m v, i ≤ w.1 ∧ w.1 ≤ i+X ∧ j ≤ w.2 ∧ w.2 ≤ j+Y at t
  have e := t (x,y) hz
  have lo := limits (sub h00)
  have hi := limits (sub h11)
  change 0 ≤ i+X ∧ i+X ≤ (p:ℤ)-1 ∧ 0 ≤ j+Y ∧ j+Y ≤ (p:ℤ)-1 at hi
  simp only at e lo
  have s : X < (p:ℤ)-1 ∧ Y < (p:ℤ)-1 := by
    unfold X Y; split <;> omega
  refine ⟨?_,?_⟩
  · intro w hw
    have := t w hw
    omega
  · change (if x=0 then X else x-X,y) ∈ copy P m v ∧
        (x,if y=0 then Y else y-Y) ∈ copy P m v
    by_cases hx : x=0 <;> by_cases hy : y=0
    · rw [if_pos hx,if_pos hy,show X=i+X by omega,show Y=j+Y by omega,
          show x=i by omega,show y=j by omega]
      exact ⟨h10,h01⟩
    · rw [if_pos hx,if_neg hy,show y-Y=j by omega,show X=i+X by omega,
          show x=i by omega,show y=j+Y by omega]
      exact ⟨h11,h00⟩
    · rw [if_neg hx,if_pos hy,show x-X=i by omega,show Y=j+Y by omega,
          show x=i+X by omega,show y=j by omega]
      exact ⟨h00,h11⟩
    · rw [if_neg hx,if_neg hy,show x-X=i by omega,show y-Y=j by omega,
          show x=i+X by omega,show y=j+Y by omega]
      exact ⟨h01,h10⟩

lemma orient {p : ℕ} (P : Finset Cell) (a b c d : ℤ)
    (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
    (ab : a ≤ b) (cd : c ≤ d) (xs : b-a < (p:ℤ)-1) (ys : d-c < (p:ℤ)-1)
    (ac : (a,c)∈P) (ad : (a,d)∈P) (bc : (b,c)∈P) (bd : (b,d)∈P)
    (sum : b-a+(d-c)=(p:ℤ)-1)
    (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
    (dis : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (cov : ∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i)) :
    b-a ≠ d-c ∧ ∃ i j k l : Fin p,
      (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
      (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
      (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap := by
  let N : ℤ := (p:ℤ)-1
  have nz : N ≠ 0 := by dsimp [N];omega
  let T := fun i => copy P (m i) (v i)
  obtain ⟨i,hi⟩ := cov (0,0) (inBoard (by omega) (by omega) (by omega) (by omega))
  obtain ⟨j,hj⟩ := cov (N,0) (inBoard (by omega) (by omega) (by omega) (by omega))
  obtain ⟨k,hk⟩ := cov (0,N) (inBoard (by omega) (by omega) (by omega) (by omega))
  obtain ⟨l,hl⟩ := cov (N,N) (inBoard (by omega) (by omega) (by omega) (by omega))
  have g := frame P a b c d bounds ab cd xs ys ac ad bc bd
  have f := g _ _ (sub i) 0 0 (.inl rfl) (.inl rfl) hi
  have r := g _ _ (sub j) N 0 (.inr rfl) (.inl rfl) hj
  have t := g _ _ (sub k) 0 N (.inl rfl) (.inr rfl) hk
  have s := g _ _ (sub l) N N (.inr rfl) (.inr rfl) hl
  simp only [if_true,if_neg nz] at f r t s
  have diff (i j : Fin p) (ne : i≠j) (x y : Cell) (hx : x ∈ T i) (hy : y ∈ T j) : x≠y := by
    rintro rfl
    have c := mem_inter.mpr ⟨hx,hy⟩
    rw [dis i j ne] at c
    exact notMem_empty _ c
  have ij : i≠j := by rintro rfl; have := (f.1 _ hj).1; dsimp at this;omega
  have ik : i≠k := by rintro rfl; have := (f.1 _ hk).2; dsimp at this;omega
  have jl : j≠l := by rintro rfl; have := (r.1 _ hl).2; dsimp at this;omega
  have h1 := diff i j ij _ _ f.2.1 r.2.1
  have h2 := diff i k ik _ _ f.2.2 t.2.2
  have h3 := diff j l jl _ _ r.2.2 s.2.2
  simp only [ne_eq,Prod.mk.injEq,and_true,true_and] at h1 h2 h3
  have x : b-a ≠ d-c ∧ (m i).swap=(m j).swap := by
    cases a1 : (m i).swap <;> cases a2 : (m j).swap <;> simp [a1,a2] at h1 ⊢ <;> omega
  have y : (m i).swap=(m k).swap := by
    cases a1 : (m i).swap <;> cases a2 : (m k).swap <;> simp [a1,a2] at h2 ⊢ <;> omega
  have z : (m j).swap=(m l).swap := by
    cases a1 : (m j).swap <;> cases a2 : (m l).swap <;> simp [a1,a2] at h3 ⊢ <;> omega
  exact ⟨x.1,i,j,k,l,hi,hj,hk,hl,x.2,y,x.2.trans z⟩

/-- A collision within the prototype on either family of diagonals. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, IsPattern p P →
    (∀ a ∈ P, ∀ b ∈ P, a.1-b.1 < (p:ℤ)-1 ∧ a.2-b.2 < (p:ℤ)-1) →
    (∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ (x.1+x.2 = y.1+y.2 ∨ x.1-x.2 = y.1-y.2)) →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, (p:ℤ) ≤ a.1-b.1+(c.2-d.2)

/-- It remains to rule out an even, nonsquare rectangle with all
four corners occupied, a central centroid and all four corner tiles
following the same choice of axes. Each diagonal in the two indicated
ranges contains exactly one cell. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, P.card = p → P ⊆ board p →
    ∀ a b c d : ℤ, a < b → c < d → Even (b-a) → Even (d-c) →
    b-a+(d-c)=(p:ℤ)-1 → b-a ≠ d-c →
    (∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) →
    (a,c)∈P → (a,d)∈P → (b,c)∈P → (b,d)∈P →
    2*(∑ z ∈ P, z.1) = p*(a+b) → 2*(∑ z ∈ P, z.2) = p*(c+d) →
    P.image (fun z => z.1+z.2) = Icc (a+c) (b+d) →
    P.image (fun z => z.1-z.2) = Icc (a-d) (b-c) →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∃ i j k l : Fin p,
        (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
        (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
        (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap) →
      ¬ (∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))

theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1_H2_R2.H1 := by
  intro clash corners p hp odd P pat miss
  by_cases col : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ (x.1+x.2 = y.1+y.2 ∨ x.1-x.2 = y.1-y.2)
  · exact clash p hp odd P pat miss col
  have hi : Set.InjOn (fun z : Cell => z.1+z.2) (↑P : Set Cell) :=
    fun x hx y hy he => Classical.byContradiction fun ne => col ⟨x,hx,y,hy,ne,.inl he⟩
  have hj : Set.InjOn (fun z : Cell => z.1-z.2) (↑P : Set Cell) :=
    fun x hx y hy he => Classical.byContradiction fun ne => col ⟨x,hx,y,hy,ne,.inr he⟩
  obtain ⟨card,sub,m,v,bd,dis,cov⟩ := pat
  have np : P.Nonempty := card_pos.mp (card.symm ▸ hp.pos)
  obtain ⟨A,hA,fA⟩ := exists_min_image P Prod.fst np
  obtain ⟨B,hB,fB⟩ := exists_max_image P Prod.fst np
  obtain ⟨C,hC,fC⟩ := exists_min_image P Prod.snd np
  obtain ⟨D,hD,fD⟩ := exists_max_image P Prod.snd np
  have bounds (z : Cell) (hz : z ∈ P) :=
    And.intro (fA z hz) (And.intro (fB z hz) (And.intro (fC z hz) (fD z hz)))
  by_cases wide : (p:ℤ) ≤ (B.1-A.1)+(D.2-C.2)
  · exact ⟨B,hB,A,hA,D,hD,C,hC,wide⟩
  obtain ⟨s,ac,ad,bc,dd,ex,ey,sx,sy⟩ := endpoints p odd P card A.1 B.1 C.2 D.2
    (fA B hB) (fC D hD) bounds (lt_of_not_ge wide) hi hj
  have xs := (miss B hB A hA).1
  have ys := (miss D hD C hC).2
  obtain ⟨ne,common⟩ := orient P _ _ _ _ bounds (fA B hB) (fC D hD) xs ys
    ac ad bc dd s m v bd dis cov
  exfalso
  apply corners p hp odd P card sub A.1 B.1 C.2 D.2 (by omega) (by omega) ex ey s ne bounds
    ac ad bc dd sx sy _ _ m v bd dis common cov
  · exact (fillInterval p P card _ hi _ _ (by omega) (by omega)
      (by intro z hz;have := bounds z hz;omega)).2
  · exact (fillInterval p P card _ hj _ _ (by omega) (by omega)
      (by intro z hz;have := bounds z hz;omega)).2

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2
