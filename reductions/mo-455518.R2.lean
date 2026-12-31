import OMAStatements.S_mo_455518

-- Source: https://mathoverflow.net/questions/455518
-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-455518.R1.lean
-- Credit: @gearashi for the largest maximizer argument and the rank lifting lemma adapted below.

/-!
An oriented compression of lower shadows. At both sides of a peak we can test
only families of higher-rank ideals closed under certain exchanges. An element
a in the top half may be traded for b whenever the result is an ideal and the
proper divisors of a are also proper divisors of b. In particular, any prime
in the top half can be traded for any newly available b greater than one.
The reverse exchange need not be legal on the whole level. Thus these moves
go beyond invariance under permutations of the incidence graph.
-/
namespace OMA.R_mo_455518_R2
open Finset OMA.S_mo_455518
open scoped Classical

private lemma fromIdeal {n : ℕ} {S : Finset ℕ} (h : S ∈ ideals n) : IsIdeal n S :=
  (mem_filter.mp h).2

private lemma toIdeal {n : ℕ} {S : Finset ℕ} (h : IsIdeal n S) : S ∈ ideals n :=
  mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩

private lemma invMove {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∉ S) :
    insert a ((insert b (S.erase a)).erase b) = S := by
  ext x
  simp only [mem_insert,mem_erase]
  grind

private lemma cardMove {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∉ S) :
    (insert b (S.erase a)).card = S.card := by
  rw [card_insert_of_notMem (fun h => hb (mem_erase.mp h).2)]
  exact card_erase_add_one ha

/-- Removing an element above n/2 cannot leave an unsupported multiple. -/
private lemma trim {n a : ℕ} {S : Finset ℕ} (h : S ∈ ideals n) (big : n < a+a) :
    S.erase a ∈ ideals n := by
  obtain ⟨hs,cl⟩ := fromIdeal h
  refine toIdeal ⟨(erase_subset _ _).trans hs, ?_⟩
  intro x hx d dvd
  obtain ⟨ne,mem⟩ := mem_erase.mp hx
  refine mem_erase.mpr ⟨?_,cl x mem d dvd⟩
  rintro rfl
  obtain ⟨pos,le⟩ := mem_Icc.mp (hs mem)
  obtain ⟨m,hm⟩ := dvd
  have mm : 2 ≤ m := by
    by_contra! lt
    interval_cases m <;> simp_all
  have := Nat.mul_le_mul_left d mm
  omega

/-- A lower vertex below a shifted upper vertex can be shifted back if
it contains b. Its other elements already belong to the unshifted ideal. -/
private lemma pullBack {n a b : ℕ} {S Y : Finset ℕ} (h : S ∈ ideals n) (ha : a ∈ S)
    (hb : b ∉ S) (pd : ∀ d, d ∣ a → d ≠ a → d ∣ b ∧ d ≠ b)
    (hy : Y ∈ ideals n) (by' : b ∈ Y) (le : Y ⊆ insert b (S.erase a)) :
    insert a (Y.erase b) ∈ ideals n ∧ insert a (Y.erase b) ⊆ S := by
  have ys : insert a (Y.erase b) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    exact (mem_erase.mp ((mem_insert.mp (le mem)).resolve_left ne)).2
  refine ⟨toIdeal ⟨ys.trans (fromIdeal h).1,?_⟩,ys⟩
  intro x hx d dvd
  rcases mem_insert.mp hx with eq | hx
  · by_cases e : d = a
    · exact mem_insert.mpr (.inl e)
    subst x
    obtain ⟨db,ne⟩ := pd d dvd e
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨ne,(fromIdeal hy).2 b by' d db⟩))
  · have mem := (fromIdeal hy).2 x (mem_erase.mp hx).2 d dvd
    have ne : d ≠ b := by
      rintro rfl
      exact hb ((fromIdeal h).2 x (ys (mem_insert_of_mem hx)) d dvd)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨ne,mem⟩))

/-- Every unshifted upper ideal covering the pulled-back vertex can move. -/
private lemma pushAcross {n a b : ℕ} {S Y : Finset ℕ} (h : S ∈ ideals n)
    (big : n < a+a) (hy : Y ∈ ideals n) (by' : b ∈ Y)
    (le : insert a (Y.erase b) ⊆ S) (ay : a ∉ Y) :
    insert b (S.erase a) ∈ ideals n ∧ Y ⊆ insert b (S.erase a) := by
  have ys : Y ⊆ insert b (S.erase a) := by
    intro x hx
    by_cases e : x = b
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨by grind,
      le (mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩))⟩))
  have ht := fromIdeal (trim h big)
  refine ⟨toIdeal ⟨insert_subset ((fromIdeal hy).1 by') ht.1,?_⟩,ys⟩
  intro x hx d dvd
  rcases mem_insert.mp hx with rfl | hx
  · exact ys ((fromIdeal hy).2 x by' d dvd)
  · exact mem_insert_of_mem (ht.2 x hx d dvd)

/- Simultaneous exchanges give an injection from new shadow members to lost ones.
The two levels are written out to avoid any assumptions about other ranks. -/
set_option maxHeartbeats 1400000 in
private lemma shift {n k a b : ℕ} (big : n < a+a)
    (pd : ∀ d, d ∣ a → d ≠ a → d ∣ b ∧ d ≠ b) :
    let L := (ideals n).filter (fun S => S.card = k+1)
    let M := (ideals n).filter (fun S => S.card = k)
    let N := fun (X : Finset (Finset ℕ)) => M.filter (fun Y => ∃ S ∈ X, Y ⊆ S)
    ∀ X ⊆ L, ∃ U ⊆ L, U.card = X.card ∧ (N U).card ≤ (N X).card ∧
      ∀ S ∈ X, a ∈ S → b ∉ S → insert b (S.erase a) ∈ L →
        insert b (S.erase a) ∉ X → insert b (S.erase a) ∈ U := by
  classical
  intro L M N X xl
  let f (s : Finset ℕ) := insert b (s.erase a)
  let g (s : Finset ℕ) := insert a (s.erase b)
  let E := X.filter (fun s => a ∈ s ∧ b ∉ s ∧ f s ∈ L ∧ f s ∉ X)
  let U := (X \ E) ∪ E.image f
  have ex : E ⊆ X := filter_subset _ _
  have sub : U ⊆ L := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · exact xl (mem_sdiff.mp h).1
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hs).2.2.2.1
  have inv : ∀ s ∈ E, g (f s) = s := by
    intro s hs
    obtain ⟨_,ha,hb,_⟩ := mem_filter.mp hs
    exact invMove ha hb
  have eq : U.card = X.card := by
    have dis : Disjoint (X \ E) (E.image f) := by
      apply disjoint_left.mpr
      intro t hx ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hs).2.2.2.2 (mem_sdiff.mp hx).1
    have inj : Set.InjOn f (E : Set (Finset ℕ)) := by
      intro s hs t ht h
      exact (inv _ hs).symm.trans ((congrArg g h).trans (inv _ ht))
    unfold U
    rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_sdiff_of_subset ex]
    exact Nat.sub_add_cancel (card_le_card ex)
  refine ⟨U,sub,eq,?_,fun s hs ha hb le ne => mem_union.mpr (.inr
    (mem_image_of_mem f (show s ∈ E from mem_filter.mpr ⟨hs,ha,hb,le,ne⟩)))⟩
  have pull (y) (h : y ∈ N U \ N X) : g y ∈ N X \ N U ∧ f (g y) = y := by
    obtain ⟨up,no⟩ := mem_sdiff.mp h
    obtain ⟨ym,t,ht,yt⟩ := mem_filter.mp up
    have avoid (s) (sx : s ∈ X) (ys : y ⊆ s) : False :=
      no (mem_filter.mpr ⟨ym,s,sx,ys⟩)
    rcases mem_union.mp ht with old | new
    · exact (avoid t (mem_sdiff.mp old).1 yt).elim
    obtain ⟨s,hs,rfl⟩ := mem_image.mp new
    obtain ⟨sx,ha,hb,_,_⟩ := mem_filter.mp hs
    have ne : a ≠ b := by grind
    have by' : b ∈ y := by
      by_contra h
      apply avoid s sx
      intro x hx
      exact (mem_erase.mp ((mem_insert.mp (yt hx)).resolve_left (by grind))).2
    have ay : a ∉ y := fun h => (mem_erase.mp ((mem_insert.mp (yt h)).resolve_left ne)).1 rfl
    have iy := (mem_filter.mp ym).1
    obtain ⟨ig,gs⟩ := pullBack (mem_filter.mp (xl sx)).1 ha hb pd iy by' yt
    have gm : g y ∈ M := mem_filter.mpr ⟨ig,(cardMove by' ay).trans (mem_filter.mp ym).2⟩
    refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨gm,s,sx,gs⟩,?_⟩, invMove by' ay⟩
    intro bad
    obtain ⟨_,v,hv,gv⟩ := mem_filter.mp bad
    have av : a ∈ v := gv (mem_insert_self _ _)
    rcases mem_union.mp hv with remain | moved
    · obtain ⟨vx,ve⟩ := mem_sdiff.mp remain
      have bv : b ∉ v := by
        intro bmem
        apply avoid v vx
        intro z hz
        by_cases hzb : z = b
        · exact hzb.symm ▸ bmem
        exact gv (mem_insert_of_mem (mem_erase.mpr ⟨hzb,hz⟩))
      obtain ⟨iv,cv⟩ := mem_filter.mp (xl vx)
      obtain ⟨ifv,yfv⟩ := pushAcross iv big iy by' gv ay
      exact ve (mem_filter.mpr ⟨vx,av,bv,mem_filter.mpr ⟨ifv,(cardMove av bv).trans cv⟩,
        fun h => avoid (f v) h yfv⟩)
    obtain ⟨u,_,rfl⟩ := mem_image.mp moved
    exact (mem_erase.mp ((mem_insert.mp av).resolve_left ne)).1 rfl
  have h : (N U \ N X).card ≤ (N X \ N U).card := by
    apply card_le_card_of_injOn g (fun y hy => (pull y hy).1)
    intro y hy z hz h
    exact (pull y hy).2.symm.trans ((congrArg f h).trans (pull z hz).2)
  have h₁ := card_sdiff_add_card_inter (N U) (N X)
  have h₂ := card_sdiff_add_card_inter (N X) (N U)
  rw [inter_comm] at h₂
  omega

set_option maxHeartbeats 1300000 in
/-- The inclusion-largest maximum-deficiency family is closed under all
oriented exchanges simultaneously, even when some moves form cycles. -/
private theorem compressed (n k u v : ℕ) :
    let L := (ideals n).filter (fun S => S.card = k+1)
    let M := (ideals n).filter (fun S => S.card = k)
    let N := fun (X : Finset (Finset ℕ)) => M.filter (fun Y => ∃ S ∈ X, Y ⊆ S)
    (∀ X ⊆ L,
      (∀ S ∈ X, ∀ a ∈ S, n < a+a → ∀ b : ℕ, b ∉ S →
        (∀ d, d ∣ a → d ≠ a → d ∣ b ∧ d ≠ b) →
        insert b (S.erase a) ∈ L → insert b (S.erase a) ∈ X) →
      X.card + u ≤ (N X).card + v) →
    ∀ X ⊆ L, X.card + u ≤ (N X).card + v := by
  classical
  intro L M N test
  let d (X : Finset (Finset ℕ)) : ℤ := X.card - (N X).card
  obtain ⟨P,hP,largest⟩ := exists_max_image L.powerset d ⟨∅,by simp⟩
  let best := L.powerset.filter (fun X => d X = d P)
  obtain ⟨A,hA,prefer⟩ := exists_max_image best card ⟨P,mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨hA,da⟩ := mem_filter.mp hA
  have aL := mem_powerset.mp hA
  have max (X) (h : X ⊆ L) : d X ≤ d A := da.symm ▸ largest X (mem_powerset.mpr h)
  have together (B : Finset (Finset ℕ)) (sub : B ⊆ L) (tie : d B = d A) : B ⊆ A := by
    have cover : N (A ∪ B) = N A ∪ N B := by
      ext y
      simp only [N,mem_filter,mem_union]
      constructor
      · rintro ⟨hy,x,hx,h⟩
        rcases hx with ha | hb
        · exact .inl ⟨hy,x,ha,h⟩
        · exact .inr ⟨hy,x,hb,h⟩
      · rintro (⟨hy,x,hx,h⟩ | ⟨hy,x,hx,h⟩)
        · exact ⟨hy,x,.inl hx,h⟩
        · exact ⟨hy,x,.inr hx,h⟩
    have shared : N (A ∩ B) ⊆ N A ∩ N B := by
      intro y hy
      obtain ⟨ym,x,hx,xy⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨ym,x,(mem_inter.mp hx).1,xy⟩,
        mem_filter.mpr ⟨ym,x,(mem_inter.mp hx).2,xy⟩⟩
    have hu := max (A ∪ B) (union_subset aL sub)
    have hi := max (A ∩ B) (inter_subset_left.trans aL)
    have du : d (A ∪ B) = d A := by
      have h₁ := card_union_add_card_inter A B
      have h₂ := card_union_add_card_inter (N A) (N B)
      have h₃ := card_le_card shared
      dsimp only [d] at tie hi hu ⊢
      rw [cover] at hu ⊢
      omega
    have sz := prefer (A ∪ B) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset aL sub),du.trans da⟩)
    exact (eq_of_subset_of_card_le subset_union_left sz) ▸ subset_union_right
  have bd : A.card + u ≤ (N A).card + v := by
    apply test A aL
    intro s hs a ha big b hb pd lv
    by_contra no
    obtain ⟨U,ul,cu,su,mov⟩ := shift (k:=k) big pd A aL
    have tie : d U = d A := by
      apply le_antisymm (max U ul)
      change (N U).card ≤ (N A).card at su
      dsimp only [d]
      omega
    exact no (together U ul tie (mov s hs ha hb lv no))
  intro X xl
  have hh := max X xl
  dsimp only [d] at hh
  omega

/-- An upper Hall test is equivalent to an excess bound on lower shadows.
This lets us retain the same direction of compression on both sides. -/
private theorem complementary (L M : Finset (Finset ℕ))
    (h : ∀ X ⊆ M, X.card + L.card ≤
      (L.filter (fun y => ∃ x ∈ X, y ⊆ x)).card + M.card) :
    ∀ Y ⊆ L, Y.card ≤ (M.filter (fun x => ∃ y ∈ Y, y ⊆ x)).card := by
  intro Y yl
  let Z := M.filter (fun x => ∃ y ∈ Y, y ⊆ x)
  have bd := h (M \ Z) sdiff_subset
  have le : L.filter (fun y => ∃ x ∈ M \ Z, y ⊆ x) ⊆ L \ Y := by
    intro y hy
    obtain ⟨hl,x,hx,yx⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hl,fun hY => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,y,hY,yx⟩)⟩
  have c := card_le_card le
  rw [card_sdiff_of_subset yl] at c
  rw [card_sdiff_of_subset (show Z ⊆ M from filter_subset _ _)] at bd
  have := card_le_card yl
  change Y.card ≤ Z.card
  omega

/-- Raise all members of an antichain at its lowest remaining rank simultaneously.
The direction q can be inclusion or reverse inclusion. -/
private theorem liftRanks {α : Type} [DecidableEq α] (L : Finset α) (rank : α → ℕ)
    (q : α → α → Prop) [DecidableRel q] (trans : ∀ {x y z}, q x y → q y z → q x z)
    (strict : ∀ x ∈ L, ∀ y ∈ L, q x y → rank y ≤ rank x → x = y)
    (A : Finset α) (sub : A ⊆ L) (anti : (∀ x ∈ A, ∀ y ∈ A, q x y → x = y)) (top : ℕ) (cap : ∀ x ∈ A, rank x ≤ top)
    (p : ℕ) (pt : p ≤ top) (hall : ∀ r < p, ∀ X ⊆ L.filter (fun x => rank x = r),
      X.card ≤ ((L.filter (fun x => rank x = r+1)).filter (fun y => ∃ x ∈ X, q x y)).card) :
    ∃ B ⊆ L, A.card ≤ B.card ∧ (∀ x ∈ B, ∀ y ∈ B, q x y → x = y) ∧ ∀ x ∈ B, p ≤ rank x ∧ rank x ≤ top := by
  classical
  induction p with
  | zero => exact ⟨A,sub,le_rfl,anti,fun x hx => ⟨Nat.zero_le _,cap x hx⟩⟩
  | succ p ih =>
    obtain ⟨B,bl,ab,sep,rangeB⟩ := ih (by omega) (fun r hr => hall r (by omega))
    let X := B.filter (fun x => rank x = p)
    let Y := B \ X
    let Z := (L.filter (fun x => rank x = p+1)).filter (fun y => ∃ x ∈ X, q x y)
    have xL : X ⊆ L.filter (fun x => rank x = p) := fun _ hx =>
      mem_filter.mpr ⟨bl (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    have cx : X.card ≤ Z.card := hall p (by omega) X xL
    have yl {x} (hx : x ∈ Y) : x ∈ B := (mem_sdiff.mp hx).1
    have yr {x} (hx : x ∈ Y) : p+1 ≤ rank x := by
      have lo := (rangeB x (yl hx)).1
      have ne : rank x ≠ p := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨yl hx,h⟩)
      omega
    have zinfo {z} (hz : z ∈ Z) :
        z ∈ L ∧ rank z = p+1 ∧ ∃ x ∈ B, rank x = p ∧ q x z := by
      obtain ⟨hz,x,hx,r⟩ := mem_filter.mp hz
      exact ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,r⟩
    have exclude {z y} (hz : z ∈ Z) (hy : y ∈ Y) (zy : q z y) : False := by
      obtain ⟨_,_,x,hx,xr,xz⟩ := zinfo hz
      have e := sep x hx y (yl hy) (trans xz zy)
      have := yr hy
      rw [e] at xr
      omega
    have dis : Disjoint Y Z := disjoint_left.mpr (by
      intro z hy hz
      obtain ⟨_,_,x,hx,xr,xz⟩ := zinfo hz
      have e := sep x hx z (yl hy) xz
      have := yr hy
      rw [e] at xr
      omega)
    refine ⟨Y ∪ Z,union_subset (fun _ h => bl (yl h)) (fun _ h => (zinfo h).1),?_,?_,?_⟩
    · rw [card_union_of_disjoint dis]
      have h : Y.card = B.card-X.card := card_sdiff_of_subset (filter_subset _ _)
      have := card_le_card (filter_subset (fun x => rank x = p) B)
      omega
    · intro x hx y hy le
      rcases mem_union.mp hx with xY | xZ <;> rcases mem_union.mp hy with yY | yZ
      · exact sep x (yl xY) y (yl yY) le
      · exact strict _ (bl (yl xY)) _ (zinfo yZ).1 le ((zinfo yZ).2.1 ▸ yr xY)
      · exact (exclude xZ yY le).elim
      · exact strict _ (zinfo xZ).1 _ (zinfo yZ).1 le (by rw [(zinfo xZ).2.1,(zinfo yZ).2.1])
    · intro x hx
      rcases mem_union.mp hx with y | z
      · exact ⟨yr y,(rangeB x (yl y)).2⟩
      · rw [(zinfo z).2.1]
        exact ⟨le_rfl,pt⟩

/-- Above the peak, every exchange-closed family expands downwards. -/
def H1 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card=j)).card ≤ ((ideals n).filter (fun D => D.card=p)).card) →
    ∀ k : ℕ, p ≤ k → k < n →
    let L := (ideals n).filter (fun S => S.card = k+1)
    let M := (ideals n).filter (fun S => S.card = k)
    ∀ X ⊆ L,
      (∀ S ∈ X, ∀ a ∈ S, n < a+a → ∀ b : ℕ, b ∉ S →
        (∀ d, d ∣ a → d ≠ a → d ∣ b ∧ d ≠ b) →
        insert b (S.erase a) ∈ L → insert b (S.erase a) ∈ X) →
      X.card ≤ (M.filter (fun Y => ∃ S ∈ X, Y ⊆ S)).card

/-- Below the peak the whole higher level maximizes lower-shadow deficiency among exchange-closed families. -/
def H2 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card=j)).card ≤ ((ideals n).filter (fun D => D.card=p)).card) →
    ∀ k : ℕ, k < p →
    let L := (ideals n).filter (fun S => S.card = k+1)
    let M := (ideals n).filter (fun S => S.card = k)
    ∀ X ⊆ L,
      (∀ S ∈ X, ∀ a ∈ S, n < a+a → ∀ b : ℕ, b ∉ S →
        (∀ d, d ∣ a → d ≠ a → d ∣ b ∧ d ≠ b) →
        insert b (S.erase a) ∈ L → insert b (S.erase a) ∈ X) →
      X.card + M.card ≤ (M.filter (fun Y => ∃ S ∈ X, Y ⊆ S)).card + L.card

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_455518.main := by
  classical
  intro down up n A sub anti
  let level (n r : ℕ) := (ideals n).filter (fun D => D.card = r)
  have bound (D) (h : D ∈ ideals n) : D.card ≤ n := by
    have hD : D ⊆ Icc 1 n := mem_powerset.mp (mem_filter.mp h).1
    simpa using card_le_card hD
  obtain ⟨p,mem,maximal⟩ := exists_max_image (range (n+1)) (fun j => (level n j).card)
    ⟨0,by simp⟩
  have pn : p ≤ n := by simpa using mem
  have peak (j) (le : j ≤ n) : (level n j).card ≤ (level n p).card :=
    maximal j (by simpa using le)
  have sep : ∀ a ∈ A, ∀ b ∈ A, a ⊆ b → a = b := by
    intro a ha b hb le
    by_contra ne
    exact anti ha hb ne le
  have upHall (r) (rp : r < p) :=
    complementary (level n r) (level n (r+1))
      (compressed n r (level n r).card (level n (r+1)).card (up n p pn peak r rp))
  obtain ⟨B,bL,sizeB,sB,rB⟩ := liftRanks (ideals n) Finset.card (fun a b => a ⊆ b)
    (fun xy yz => xy.trans yz) (fun _ _ _ _ => eq_of_subset_of_card_le)
    A sub sep n (fun x hx => bound x (sub hx)) p pn upHall
  let rev (D : Finset ℕ) := n-D.card
  have levelRev (r) (hr : r ≤ n) : (ideals n).filter (fun D => rev D = r) = level n (n-r) := by
    apply filter_congr
    intro D hD
    have := bound D hD
    dsimp [rev]
    omega
  have downHall (r) (rp : r < n-p) :
      ∀ X ⊆ (ideals n).filter (fun D => rev D = r),
        X.card ≤ (((ideals n).filter (fun D => rev D = r+1)).filter (fun y => ∃ x ∈ X, y ⊆ x)).card := by
    rw [levelRev _ (by omega),levelRev _ (by omega),show n-r = (n-(r+1))+1 by omega]
    exact compressed n (n-(r+1)) 0 0 (down n p pn peak (n-(r+1)) (by omega) (by omega))
  have strict (x) (hx : x ∈ ideals n) (y) (hy : y ∈ ideals n) (s : y ⊆ x) (h : rev y ≤ rev x) : x = y := by
    have := bound x hx
    have := bound y hy
    dsimp [rev] at h
    exact (eq_of_subset_of_card_le s (by omega)).symm
  obtain ⟨C,cL,sizeC,_,rC⟩ := liftRanks (ideals n) rev (fun a b => b ⊆ a)
    (fun yx zy => zy.trans yx) strict B bL (fun x hx y hy le => (sB y hy x hx le).symm)
    (n-p) (by intro x hx; have := (rB x hx).1; dsimp [rev]; omega) (n-p) le_rfl downHall
  refine ⟨p,sizeB.trans (sizeC.trans (card_le_card ?_))⟩
  intro x hx
  have h := rC x hx
  have := bound x (cL hx)
  dsimp [rev] at h
  exact mem_filter.mpr ⟨cL hx,by omega⟩

end OMA.R_mo_455518_R2
