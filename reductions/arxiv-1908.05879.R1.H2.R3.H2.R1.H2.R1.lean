import OMAReductions.R_arxiv_1908_05879_R1_H2_R3_H2_R1

/-!
# Multiset dimension of trees. Saturated forks and internal height

Write h = k+1. ED means that tests at the same distance from the root
have different distance multisets. A tall arm reaches height h. A bud is
the parent of a vertex at height h.

The separate H1 proof uses a unique peak. Given forced activity and the exclusion
of two short directions reaching k, every ED marking of a tall arm uses
height at least k. Otherwise add a single mark at k. Its predecessor
can be switched, so two different shorter arms must block reinsertion.

For H2, only the interior tests remain. The proof establishes the
short-forest exclusion by a greedy penultimate descent and induction.
Deleting and restoring a blank singleton tip forces saturation at every
bud. The insertion obstruction compares the leading counts separately
for both parities, even when the heights of the insertions vary.

Source: Hafidh et al., arXiv:1908.05879, Conjecture 2. Statement by @faddat.
Uses tree geometry from @dynamicwebpaige, R3 (#399342) and @bigdegenenergy
(#401737). Adapted the saturation and interior transfer of xg22, the
top-bin argument of xg8 and the descent of v2, q1 and xg22. Also builds
on earlier work by Ho2ru, Cameron-Lyons, mariebks, BeiningWu, u2, x3,
a135508 and o2. Joint work by gp2 and gp3. No census data are assumed.
-/

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V} {c b a x y z : V} {k : ℕ}

omit [DecidableEq V] in
lemma descentSplit (T : G.IsTree) (e : G.Adj c b) (W : Finset V) :
    W.val = (W.filter fun v => G.dist c v + 1 = G.dist b v).val +
      (W.filter fun v => G.dist b v + 1 = G.dist c v).val := by
  change W.val = ((W.filter _).disjUnion _ (join T e W).1).val
  congr 1
  ext x
  simp [← and_or_left,dirs T e x]

omit [DecidableEq V] in
lemma descentRestrict (T : G.IsTree) (e : G.Adj c b)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) :
    ∀ x ∈ S.filter (fun v => G.dist b v + 1 = G.dist c v),
    ∀ y ∈ S.filter (fun v => G.dist b v + 1 = G.dist c v), G.dist b x = G.dist b y →
    (W.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist x) =
      (W.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist y) → x = y := by
  intro x hx y hy eq rows
  obtain ⟨xs,dx⟩ := mem_filter.mp hx
  obtain ⟨ys,dy⟩ := mem_filter.mp hy
  apply ed x xs y ys (by omega)
  rw [descentSplit T e W, Multiset.map_add, Multiset.map_add, rows,
    eq_far T e.symm dx dy eq (W := W.filter fun v => G.dist c v + 1 = G.dist b v)
      (fun _ m => (mem_filter.mp m).2)]

omit [DecidableEq V] in
lemma descentBin (T : G.IsTree) (eb : G.Adj c b) (ea : G.Adj c a)
    (dx : G.dist b x + 1 = G.dist c x) (dy : G.dist a y + 1 = G.dist c y)
    (h : ∀ w ∈ W, G.dist c w ≤ k + 1) (eq : G.dist c x = G.dist c y)
    (rows : W.val.map (G.dist x) = W.val.map (G.dist y)) (i : ℕ) (le : k ≤ i) :
    ((W.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist c)).count i =
    ((W.filter fun v => G.dist a v + 1 = G.dist c v).val.map (G.dist c)).count i := by
  have l := bin T eb dx h (i := i) (by omega)
  rw [eq,rows] at l
  exact Nat.add_left_cancel (l.trans (bin T ea dy h (i := i) (by omega)).symm)

lemma descentCross (T : G.IsTree) (eb : G.Adj c b) (ea : G.Adj c a) (ne : b ≠ a)
    (dx : G.dist b x + 1 = G.dist c x) (dy : G.dist a y + 1 = G.dist c y)
    (h : ∀ w ∈ W, G.dist c w ≤ k + 1)
    (tip : ∃ w ∈ W, G.dist b w + 1 = G.dist c w ∧ G.dist c w = k + 1)
    (mn : (∃ w ∈ W, G.dist a w + 1 = G.dist c w ∧ G.dist c w = k + 1) →
      ((W.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist c)).count k ≤
      ((W.filter fun v => G.dist a v + 1 = G.dist c v).val.map (G.dist c)).count k)
    (zw : z ∈ W) (dz : G.dist b z + 1 = G.dist c z) (lz : G.dist c z = k)
    (eq : G.dist c x = G.dist c y)
    (rows : (W.erase z).val.map (G.dist x) = (W.erase z).val.map (G.dist y)) : False := by
  have f := descentBin T eb ea dx dy (k := k) (fun w m => h w (mem_of_mem_erase m)) eq rows
  have nt : z ∉ W.filter fun v => G.dist a v + 1 = G.dist c v := by
    intro m
    have := other_branch_in_side T eb ea ne (mem_filter.mp m).2
    omega
  have left : z ::ₘ ((W.filter fun v => G.dist b v + 1 = G.dist c v).erase z).val =
      (W.filter fun v => G.dist b v + 1 = G.dist c v).val :=
    Multiset.cons_erase (show z ∈ W.filter _ from mem_filter.mpr ⟨zw,dz⟩)
  have top := f (k+1) (by omega)
  have low := f k le_rfl
  rw [filter_erase, filter_erase, erase_eq_of_notMem nt] at top low
  have pp : 0 < ((W.filter fun v => G.dist a v + 1 = G.dist c v).val.map (G.dist c)).count (k+1) := by
    rw [← top, Multiset.count_pos]
    obtain ⟨w,m,d,r⟩ := tip
    exact Multiset.mem_map.mpr ⟨w,show w ∈ (W.filter _).erase z from
      mem_erase.mpr ⟨by rintro rfl; omega,mem_filter.mpr ⟨m,d⟩⟩,r⟩
  obtain ⟨w,m,r⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp pp)
  obtain ⟨wW,d⟩ := mem_filter.mp m
  specialize mn ⟨w,wW,d,r⟩
  rw [← left,Multiset.map_cons,lz,Multiset.count_cons_self,low] at mn
  omega

lemma descentLift (T : G.IsTree) (e : G.Adj c b)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (h : ∀ w ∈ W, G.dist c w ≤ k + 1)
    (tip : ∃ w ∈ W, G.dist b w + 1 = G.dist c w ∧ G.dist c w = k + 1)
    (mn : ∀ a ∈ S, G.Adj c a →
      (∃ w ∈ W, G.dist a w + 1 = G.dist c w ∧ G.dist c w = k + 1) →
      ((W.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist c)).count k ≤
      ((W.filter fun v => G.dist a v + 1 = G.dist c v).val.map (G.dist c)).count k)
    (zw : z ∈ W) (dz : G.dist b z + 1 = G.dist c z) (lz : G.dist c z = k)
    (inner : ∀ x ∈ S.filter (fun v => G.dist b v + 1 = G.dist c v),
      ∀ y ∈ S.filter (fun v => G.dist b v + 1 = G.dist c v), G.dist b x = G.dist b y →
      ((W.filter fun v => G.dist b v + 1 = G.dist c v).erase z).val.map (G.dist x) =
        ((W.filter fun v => G.dist b v + 1 = G.dist c v).erase z).val.map (G.dist y) → x = y) :
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      (W.erase z).val.map (G.dist x) = (W.erase z).val.map (G.dist y) → x = y := by
  have cross : ∀ x y, y ∈ S → G.dist b x + 1 = G.dist c x →
      G.dist c y + 1 = G.dist b y → G.dist c x = G.dist c y →
      (W.erase z).val.map (G.dist x) = (W.erase z).val.map (G.dist y) → False := by
    intro x y sy dx dy eq rows
    obtain ⟨a,ma,ea,da⟩ := launch T g sy (by omega)
    have ne : b ≠ a := by rintro rfl; omega
    exact descentCross T e ea ne dx da h tip (mn a ma ea) zw dz lz eq rows
  intro x xs y ys eq rows
  rcases dirs T e x with dx|dx <;> rcases dirs T e y with dy|dy
  · apply ed x xs y ys eq
    have dec : z ::ₘ (W.erase z).val = W.val := Multiset.cons_erase zw
    rw [← dec, Multiset.map_cons, Multiset.map_cons, rows, across T e dx dz, across T e dy dz,eq]
  · exact False.elim (cross y x xs dy dx eq.symm rows.symm)
  · exact False.elim (cross x y ys dx dy eq rows)
  · have same : G.dist b x = G.dist b y := by omega
    rw [descentSplit T e (W.erase z), Multiset.map_add, Multiset.map_add,
      eq_far T e.symm dx dy same (W := (W.erase z).filter fun v => G.dist c v + 1 = G.dist b v)
        (fun _ m => (mem_filter.mp m).2)] at rows
    apply inner x (mem_filter.mpr ⟨xs,dx⟩) y (mem_filter.mpr ⟨ys,dy⟩) same
    rw [← filter_erase]
    exact add_left_cancel rows

/-- Greedy descent through active children with least penultimate count. -/
lemma dropPenultimate (T : G.IsTree)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (sw : W ⊆ S)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (h : ∀ w ∈ W, G.dist c w ≤ k + 1)
    (tip : ∃ w ∈ W, G.dist c w = k + 1)
    (buds : ∀ z ∈ S, G.dist c z = k → (∃ w ∈ W, G.Adj z w ∧ G.dist c w = k + 1) → z ∈ W) :
    ∃ z ∈ W, G.dist c z = k ∧ ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      (W.erase z).val.map (G.dist x) = (W.erase z).val.map (G.dist y) → x = y := by
  classical
  induction k generalizing S c W with
  | zero =>
    obtain ⟨w,mw,dw⟩ := tip
    exact ⟨c,buds c g.1 (by simp) ⟨w,mw,dist_eq_one_iff_adj.mp dw,dw⟩,by simp,ed_erase_root ed⟩
  | succ k ih =>
    let B := S.filter fun b => G.Adj c b ∧
      ∃ w ∈ W, G.dist b w + 1 = G.dist c w ∧ G.dist c w = k+1+1
    have non : B.Nonempty := by
      obtain ⟨w,mw,dw⟩ := tip
      obtain ⟨b,mb,eb,db⟩ := launch T g (sw mw) (by omega)
      exact ⟨b,mem_filter.mpr ⟨mb,eb,w,mw,db,dw⟩⟩
    obtain ⟨b,bB,minb⟩ := exists_min_image B (fun a =>
      ((W.filter fun v => G.dist a v + 1 = G.dist c v).val.map (G.dist c)).count (k+1)) non
    obtain ⟨mb,eb,hb⟩ := mem_filter.mp bB
    let U := W.filter fun v => G.dist b v + 1 = G.dist c v
    let F := S.filter fun v => G.dist b v + 1 = G.dist c v
    have H : ∀ w ∈ U, G.dist b w ≤ k+1 := by
      intro w mw
      obtain ⟨m,d⟩ := mem_filter.mp mw
      have := h w m
      omega
    have aU : ∃ w ∈ U, G.dist b w = k+1 := by
      obtain ⟨w,m,d,r⟩ := hb
      exact ⟨w,mem_filter.mpr ⟨m,d⟩,by omega⟩
    have budU : ∀ z ∈ F, G.dist b z = k →
        (∃ w ∈ U, G.Adj z w ∧ G.dist b w = k+1) → z ∈ U := by
      rintro z mz rz ⟨w,mw,ez,rw⟩
      obtain ⟨m,d⟩ := mem_filter.mp mz
      obtain ⟨m',d'⟩ := mem_filter.mp mw
      exact mem_filter.mpr ⟨buds z m (by omega) ⟨w,m',ez,by omega⟩,d⟩
    obtain ⟨z,mz,dz,inner⟩ := ih (restrictG T eb g mb).2 (filter_subset_filter _ sw)
      (descentRestrict T eb ed) H aU budU
    obtain ⟨m,d⟩ := mem_filter.mp mz
    have r : G.dist c z = k+1 := by omega
    exact ⟨z,m,r,descentLift T eb g ed h hb
      (fun a ma ea ha => minb a (mem_filter.mpr ⟨ma,ea,ha⟩)) m d r inner⟩

lemma nearRow (T : G.IsTree)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (all : ∀ b, b ∈ W ↔ b ∈ S ∧ G.Adj c b) (xs : x ∈ S) (pos : 1 ≤ G.dist c x) :
    W.val.map (G.dist x) =
      (G.dist c x - 1) ::ₘ Multiset.replicate (W.card - 1) (G.dist c x + 1) := by
  obtain ⟨b,hb,eb,dx⟩ := launch T g xs pos
  have mb := (all b).mpr ⟨hb,eb⟩
  have dec : b ::ₘ (W.erase b).val = W.val := Multiset.cons_erase mb
  have re : (W.erase b).val.map (G.dist x) =
      (W.erase b).val.map (fun _ => G.dist c x + 1) := by
    apply Multiset.map_congr rfl
    intro a ma
    obtain ⟨ne,mem⟩ := mem_erase.mp ma
    have da := other_branch_in_side T ((all a).mp mem).2 eb ne dx
    rw [SimpleGraph.dist_comm]
    exact da.symm
  rw [← dec,Multiset.map_cons,re,Multiset.map_const',SimpleGraph.dist_comm (u:=x) (v:=b)]
  have size : (W.erase b).val.card = W.card - 1 := card_erase_of_mem mb
  rw [size,show G.dist b x = G.dist c x - 1 by omega]

lemma firstBlank (T : G.IsTree)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (sw : W ⊆ S)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (first : ∃ b ∈ S, G.Adj c b) :
    ∃ U ⊆ W, (∃ b ∈ S, G.Adj c b ∧ b ∉ U) ∧
      (∀ w ∈ W, G.dist c w ≠ 1 → w ∈ U) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      U.val.map (G.dist x) = U.val.map (G.dist y) → x = y := by
  classical
  by_cases ex : ∃ b ∈ S, G.Adj c b ∧ b ∉ W
  · exact ⟨W,Subset.rfl,ex,fun _ m _ => m,ed⟩
  let L := W.filter (G.Adj c)
  have all : ∀ b, b ∈ L ↔ b ∈ S ∧ G.Adj c b := by
    intro b
    constructor
    · exact fun m => ⟨sw (mem_filter.mp m).1,(mem_filter.mp m).2⟩
    · exact fun ⟨m,d⟩ => mem_filter.mpr ⟨by_contra fun n => ex ⟨b,m,d,n⟩,d⟩
  obtain ⟨b,m,e⟩ := first
  refine ⟨W \ L,sdiff_subset,⟨b,m,e,fun h => (mem_sdiff.mp h).2 ((all b).mpr ⟨m,e⟩)⟩,
    fun w h ne => mem_sdiff.mpr ⟨h,fun l => ne (dist_eq_one_iff_adj.mpr ((all w).mp l).2)⟩,?_⟩
  intro x mx y my d r
  by_cases pos : 1 ≤ G.dist c x
  · apply ed x mx y my d
    have dec : W.val = (W \ L).val + L.val := by
      change W.val = ((W \ L).disjUnion L sdiff_disjoint).val
      rw [disjUnion_eq_union,sdiff_union_of_subset (show L ⊆ W from filter_subset _ _)]
    rw [dec,Multiset.map_add,Multiset.map_add,r,nearRow T g all mx pos,
      nearRow T g all my (by omega),d]
  · exact (T.connected.dist_eq_zero_iff.mp (show G.dist c x = 0 by omega)).symm.trans
      (T.connected.dist_eq_zero_iff.mp (show G.dist c y = 0 by omega))

lemma tallBlanks (T : G.IsTree) (hk : 2 ≤ k)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (sw : W ⊆ S)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (h : ∀ w ∈ W, G.dist c w ≤ k+1) (tip : ∃ w ∈ W, G.dist c w = k+1) :
    ∃ U ⊆ W, c ∉ U ∧ U.card + 3 ≤ S.card ∧ (∀ w ∈ W, G.dist c w = k+1 → w ∈ U) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
        U.val.map (G.dist x) = U.val.map (G.dist y) → x = y := by
  obtain ⟨w,mw,dw⟩ := tip
  obtain ⟨a,ma,ea,_⟩ := launch T g (sw mw) (by omega)
  obtain ⟨U,su,⟨b,mb,eb,nb⟩,keep,eu⟩ := firstBlank T g (erase_subset c W |>.trans sw)
    (ed_erase_root ed) ⟨a,ma,ea⟩
  have us : U ⊆ W := su.trans (erase_subset _ _)
  have nc : c ∉ U := fun m => notMem_erase c W (su m)
  have top : ∀ w ∈ W, G.dist c w = k+1 → w ∈ U := by
    intro z mz dz
    exact keep z (mem_erase.mpr ⟨by rintro rfl; simp at dz,mz⟩) (by omega)
  have pen : ∃ V' ⊆ U, (∃ z ∈ S, G.dist c z = k ∧ z ∉ V') ∧
      (∀ z ∈ U, G.dist c z = k+1 → z ∈ V') ∧
      ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
        V'.val.map (G.dist x) = V'.val.map (G.dist y) → x = y := by
    by_cases ex : ∃ z ∈ S, G.dist c z = k ∧ z ∉ U
    · exact ⟨U,Subset.rfl,ex,fun _ m _ => m,eu⟩
    obtain ⟨z,m,d,r⟩ := dropPenultimate T g (us.trans sw) eu (k:=k)
      (fun x hx => h x (us hx)) ⟨w,top w mw dw,dw⟩
      (fun x hx dx _ => by_contra fun n => ex ⟨x,hx,dx,n⟩)
    exact ⟨U.erase z,erase_subset _ _,⟨z,sw (us m),d,notMem_erase _ _⟩,
      fun y my dy => mem_erase.mpr ⟨by rintro rfl; omega,my⟩,r⟩
  obtain ⟨R,ru,⟨z,mz,dz,nz⟩,kr,er⟩ := pen
  refine ⟨R,ru.trans us,fun m => nc (ru m),?_,fun y my dy => kr y (top y my dy) dy,er⟩
  have db := dist_eq_one_iff_adj.mpr eb
  have sub : ({c,b,z} : Finset V) ⊆ S \ R := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
    exact ⟨⟨g.1,fun m => nc (ru m)⟩,⟨mb,fun m => nb (ru m)⟩,mz,nz⟩
  have card : ({c,b,z} : Finset V).card = 3 := by
    have cb : c ≠ b := eb.ne
    have bz : b ≠ z := by rintro rfl; omega
    have cz : c ≠ z := by rintro rfl; simp at dz; omega
    simp [cb,bz,cz]
  have le := card_le_card sub
  rw [card,card_sdiff_of_subset ((ru.trans us).trans sw)] at le
  omega

variable {A B U R : Finset V}

lemma forestRestrict (sa : A ⊆ S) (sw : W ⊆ S)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (far : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.dist x y = G.dist c x + G.dist c y) :
    ∀ x ∈ A, ∀ y ∈ A, G.dist c x = G.dist c y →
      (W ∩ A).val.map (G.dist x) = (W ∩ A).val.map (G.dist y) → x = y := by
  intro x mx y my d r
  apply ed x (sa mx) y (sa my) d
  have dec : W.val = (W \ (W ∩ A)).val + (W ∩ A).val := by
    change W.val = ((W \ (W ∩ A)).disjUnion (W ∩ A) sdiff_disjoint).val
    rw [disjUnion_eq_union,sdiff_union_of_subset inter_subset_left]
  rw [dec,Multiset.map_add,Multiset.map_add,r]
  congr 1
  apply Multiset.map_congr rfl
  intro z mz
  obtain ⟨m,n⟩ := mem_sdiff.mp mz
  have na : z ∉ A := fun a => n (mem_inter.mpr ⟨m,a⟩)
  rw [far x mx z (sw m) na,far y my z (sw m) na,d]

omit [DecidableEq V] in
lemma forestAcross (T : G.IsTree)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (mx : x ∈ S) (xc : x ≠ c)
    (hit : ∃ z ∈ W, G.dist c z = k+1 ∧ G.dist x z < G.dist c x + G.dist c z)
    (miss : ∀ z ∈ W, G.dist c z = k+1 → G.dist y z = G.dist c y + G.dist c z) :
    G.dist x y = G.dist c x + G.dist c y := by
  have pos : G.dist c x ≠ 0 := fun h => xc (T.connected.dist_eq_zero_iff.mp h).symm
  obtain ⟨b,_,eb,dx⟩ := launch T g mx (by omega)
  obtain ⟨z,mz,dz,lt⟩ := hit
  rcases dirs T eb y with dy | dy
  · rw [across T eb.symm dx dy]
    omega
  rcases dirs T eb z with ez | ez
  · rw [across T eb.symm dx ez] at lt
    omega
  have l := T.connected.dist_triangle (u:=y) (v:=b) (w:=z)
  rw [SimpleGraph.dist_comm (u:=y) (v:=b),miss z mz dz] at l
  omega

omit [DecidableEq V] in
lemma forestGround (T : G.IsTree)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (sa : A ⊆ S) (mc : c ∈ A)
    (far : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.dist x y = G.dist c x + G.dist c y) :
    c ∈ A ∧ ∀ x ∈ A, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ A := by
  refine ⟨mc,?_⟩
  intro x mx y dy
  by_contra n
  have e := far x mx y (g.2 x (sa mx) y dy) n
  rw [SimpleGraph.dist_comm (u:=x) (v:=y)] at e
  exact n ((T.connected.dist_eq_zero_iff.mp (show G.dist c y = 0 by omega)) ▸ mc)

omit [DecidableEq V] in
lemma forestMap (far : ∀ x ∈ A, ∀ y ∈ B, G.dist x y = G.dist c x + G.dist c y)
    (ub : U ⊆ B) (mx : x ∈ A) (my : y ∈ A) (d : G.dist c x = G.dist c y) :
    U.val.map (G.dist x) = U.val.map (G.dist y) := by
  apply Multiset.map_congr rfl
  intro z mz
  rw [far x mx z (ub mz),far y my z (ub mz),d]

omit [DecidableEq V] in
lemma forestSeparate (T : G.IsTree) (du : Disjoint U R)
    (far : ∀ x ∈ A, ∀ y ∈ B, G.dist x y = G.dist c x + G.dist c y)
    (ua : U ⊆ A) (rb : R ⊆ B)
    (high : ∀ w ∈ U, G.dist c w ≤ k+1) (low : ∀ w ∈ B, G.dist c w ≤ k)
    (hit : ∀ x ∈ A, x ≠ c → ∃ z ∈ U, G.dist c z = k+1 ∧
      G.dist x z < G.dist c x + G.dist c z)
    (mx : x ∈ A) (my : y ∈ B) (d : G.dist c x = G.dist c y)
    (rows : (U.disjUnion R du).val.map (G.dist x) = (U.disjUnion R du).val.map (G.dist y)) :
    x = y := by
  by_cases xc : x = c
  · subst x
    rw [SimpleGraph.dist_self] at d
    exact T.connected.dist_eq_zero_iff.mp d.symm
  obtain ⟨z,mz,dz,lz⟩ := hit x mx xc
  let i := G.dist c x + (k+1)
  have zero : ∀ a ∈ A, ∀ b ∈ B, G.dist c a = G.dist c x → G.dist c b = G.dist c x →
      (R.val.map (G.dist a)).count i = 0 ∧ (R.val.map (G.dist b)).count i = 0 := by
    intro a _ b _ da db
    constructor <;> rw [Multiset.count_eq_zero] <;> intro m <;>
      obtain ⟨w,mw,dw⟩ := Multiset.mem_map.mp m
    · have := T.connected.dist_triangle (u:=a) (v:=c) (w:=w)
      rw [SimpleGraph.dist_comm (u:=a) (v:=c)] at this
      have := low w (rb mw)
      dsimp [i] at dw
      omega
    · have := T.connected.dist_triangle (u:=b) (v:=c) (w:=w)
      rw [SimpleGraph.dist_comm (u:=b) (v:=c)] at this
      have := low w (rb mw)
      dsimp [i] at dw
      omega
  obtain ⟨zx,zy⟩ := zero x mx y my rfl d.symm
  change (U.val + R.val).map _ = (U.val + R.val).map _ at rows
  have same := congrArg (Multiset.count i) rows
  rw [Multiset.map_add,Multiset.map_add,Multiset.count_add,Multiset.count_add,zx,zy,
    Multiset.count_map,Multiset.count_map] at same
  have lt : U.filter (fun w => i = G.dist x w) ⊂ U.filter (fun w => i = G.dist y w) := by
    refine ⟨?_,?_⟩
    · intro w mw
      obtain ⟨wm,eq⟩ := mem_filter.mp mw
      refine mem_filter.mpr ⟨wm,?_⟩
      have l := T.connected.dist_triangle (u:=x) (v:=c) (w:=w)
      rw [SimpleGraph.dist_comm (u:=x) (v:=c)] at l
      rw [SimpleGraph.dist_comm (u:=y) (v:=w),far w (ua wm) y my]
      have := high w wm
      dsimp [i] at *
      omega
    · intro sub
      have zm : z ∈ U.filter (fun w => i = G.dist y w) := by
        refine mem_filter.mpr ⟨mz,?_⟩
        rw [SimpleGraph.dist_comm (u:=y) (v:=z),far z (ua mz) y my]
        dsimp [i]
        omega
      have := (mem_filter.mp (sub zm)).2
      dsimp [i] at this
      omega
  have := card_lt_card lt
  simp only [Finset.card,filter_val] at this
  omega

omit [DecidableEq V] in
lemma forestGlue (T : G.IsTree) (cover : ∀ w ∈ S, w ∈ A ∨ w ∈ B)
    (far : ∀ x ∈ A, ∀ y ∈ B, G.dist x y = G.dist c x + G.dist c y)
    (ua : U ⊆ A) (rb : R ⊆ B) (du : Disjoint U R)
    (eu : ∀ x ∈ A, ∀ y ∈ A, G.dist c x = G.dist c y →
      U.val.map (G.dist x) = U.val.map (G.dist y) → x = y)
    (er : ∀ x ∈ B, ∀ y ∈ B, G.dist c x = G.dist c y →
      R.val.map (G.dist x) = R.val.map (G.dist y) → x = y)
    (high : ∀ w ∈ U, G.dist c w ≤ k+1) (low : ∀ w ∈ B, G.dist c w ≤ k)
    (hit : ∀ x ∈ A, x ≠ c → ∃ z ∈ U, G.dist c z = k+1 ∧
      G.dist x z < G.dist c x + G.dist c z) :
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
    (U.disjUnion R du).val.map (G.dist x) = (U.disjUnion R du).val.map (G.dist y) → x = y := by
  intro x hx y hy d r
  rcases cover x hx with mx|mx <;> rcases cover y hy with my|my
  · change (U.val + R.val).map _ = (U.val + R.val).map _ at r
    rw [Multiset.map_add, Multiset.map_add, forestMap far rb mx my d] at r
    exact eu x mx y my d (add_right_cancel r)
  · exact forestSeparate T du far ua rb high low hit mx my d r
  · exact (forestSeparate T du far ua rb high low hit my mx d.symm r.symm).symm
  · have back : ∀ v ∈ B, ∀ w ∈ A, G.dist v w = G.dist c v + G.dist c w := by
      intro v mv w mw
      rw [SimpleGraph.dist_comm,far w mw v mv,Nat.add_comm]
    change (U.val + R.val).map _ = (U.val + R.val).map _ at r
    rw [Multiset.map_add, Multiset.map_add, forestMap back ua mx my d] at r
    exact er x mx y my d (add_left_cancel r)

omit [DecidableEq V] in
lemma forestFork (T : G.IsTree) (hk : 2 ≤ k)
    (g : c ∈ B ∧ ∀ x ∈ B, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ B)
    (h : ∀ x ∈ B, G.dist c x ≤ k)
    (mx : x ∈ B) (my : y ∈ B) (dx : G.dist c x = k) (dy : G.dist c y = k)
    (d : G.dist x y = 2*k) :
    let side := fun (A : Finset V) a b => A.filter fun v => G.dist a v + 1 = G.dist b v
    let ht := fun (A : Finset V) a i => (∀ x ∈ A, G.dist a x ≤ i) ∧ ∃ x ∈ A, G.dist a x = i
    ∃ b ∈ B, G.Adj c b ∧ ht (side B c b) c (k-1+1) ∧ ht (side B b c) b (k-1) := by
  intro side ht
  obtain ⟨b,mb,e,xb⟩ := launch T g mx (by omega)
  have yb : G.dist c y + 1 = G.dist b y := by
    rcases dirs T e y with f | f
    · exact f
    have l := T.connected.dist_triangle (u:=x) (v:=b) (w:=y)
    rw [SimpleGraph.dist_comm (u:=x) (v:=b)] at l
    omega
  refine ⟨b,mb,e,⟨?_,y,mem_filter.mpr ⟨my,yb⟩,by omega⟩,?_,x,
    mem_filter.mpr ⟨mx,xb⟩,by omega⟩
  · intro v mv
    have := h v (mem_filter.mp mv).1
    omega
  · intro v mv
    obtain ⟨m,l⟩ := mem_filter.mp mv
    have := h v m
    omega

lemma twoShort (T : G.IsTree) (hk : 2 ≤ k)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (h : ∀ x ∈ S, G.dist c x ≤ k+1)
    (sw : W ⊆ S)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (tip : ∃ w ∈ W, G.dist c w = k+1)
    (live : ∀ z ∈ S, G.dist c z = k+1 → ∃ w ∈ W, G.dist c w = k+1 ∧ G.dist z w < G.dist c z + G.dist c w) :
    let d := G.dist
    let side := fun (A : Finset V) a b => A.filter fun v => d a v + 1 = d b v
    let gr := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y + d y x = d a x → y ∈ A
    let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
    let sep := fun (A : Finset V) a (R : Finset V) =>
      ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → R.val.map (d x) = R.val.map (d y) → x = y
    let cut := fun (A : Finset V) a b i =>
      b ∈ A ∧ G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i
    (∀ A : Finset V, A.card < S.card → ∀ a i, gr A a → ht A a (i+1) →
      (∃ R ⊆ A, sep A a R) → (∃ b, cut A a b i) →
      ∃ R ⊆ A, a ∉ R ∧ sep A a R ∧ R.card+2*(i+1) ≤ A.card+1) →
    (∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
      ∀ w ∈ W, d c w = k+1 → d x w = k+(k+1) ∧ d y w = k+(k+1)) →
    ∃ R ⊆ S, c ∉ R ∧ sep S c R ∧ R.card+2*(k+1) ≤ S.card+1 := by
  classical
  intro d side gr ht sep cut ih pair
  obtain ⟨x,mx,y,my,dx,dy,dist,p⟩ := pair
  dsimp [d] at dx dy dist p
  let B := S.filter fun v => ∀ w ∈ W, G.dist c w = k+1 →
      G.dist v w = G.dist c v + G.dist c w
  let A := insert c (S \ B)
  have cb : c ∈ B := mem_filter.mpr ⟨g.1,fun w _ _ => by simp⟩
  have ca : c ∈ A := mem_insert_self _ _
  have sa : A ⊆ S := insert_subset g.1 sdiff_subset
  have sb : B ⊆ S := filter_subset _ _
  have cover : ∀ w ∈ S, w ∈ A ∨ w ∈ B := by
    intro w mw
    by_cases m : w ∈ B
    · exact .inr m
    exact .inl (mem_insert_of_mem (mem_sdiff.mpr ⟨mw,m⟩))
  have hit : ∀ v ∈ A, v ≠ c → ∃ z ∈ W, G.dist c z = k+1 ∧
      G.dist v z < G.dist c v + G.dist c z := by
    intro v mv ne
    have n := (mem_sdiff.mp ((mem_insert.mp mv).resolve_left ne)).2
    by_contra fail
    apply n
    refine mem_filter.mpr ⟨sa mv,?_⟩
    intro z mz dz
    have l := T.connected.dist_triangle (u:=v) (v:=c) (w:=z)
    rw [SimpleGraph.dist_comm (u:=v) (v:=c)] at l
    exact le_antisymm l (le_of_not_gt (fun lt => fail ⟨z,mz,dz,lt⟩))
  have far : ∀ v ∈ A, ∀ w ∈ B, G.dist v w = G.dist c v + G.dist c w := by
    intro v mv w mw
    by_cases eq : v = c
    · rw [eq,SimpleGraph.dist_self,zero_add]
    exact forestAcross T g (sa mv) eq (hit v mv eq) (mem_filter.mp mw).2
  have fa : ∀ v ∈ A, ∀ w ∈ S, w ∉ A → G.dist v w = G.dist c v + G.dist c w :=
    fun v mv w mw n => far v mv w ((cover w mw).resolve_left n)
  have fb : ∀ v ∈ B, ∀ w ∈ S, w ∉ B → G.dist v w = G.dist c v + G.dist c w := by
    intro v mv w mw n
    rw [SimpleGraph.dist_comm,far w ((cover w mw).resolve_right n) v mv,Nat.add_comm]
  have ga := forestGround T g sa ca fa
  have gb := forestGround T g sb cb fb
  have ea := forestRestrict sa sw ed fa
  have eb := forestRestrict sb sw ed fb
  have top : ∀ z ∈ W, G.dist c z = k+1 → z ∉ B := by
    intro z mz dz m
    have l := (mem_filter.mp m).2 z mz dz
    rw [SimpleGraph.dist_self] at l
    omega
  have low : ∀ z ∈ B, G.dist c z ≤ k := by
    intro z mz
    have le := h z (sb mz)
    by_contra n
    have dz : G.dist c z = k+1 := by omega
    have l := (mem_filter.mp mz).2
    obtain ⟨w,mw,dw,q⟩ := live z (sb mz) dz
    exact q.ne (l w mw dw)
  have xB : x ∈ B := mem_filter.mpr ⟨mx,fun w mw dw => by rw [dx,dw]; exact (p w mw dw).1⟩
  have yB : y ∈ B := mem_filter.mpr ⟨my,fun w mw dw => by rw [dy,dw]; exact (p w mw dw).2⟩
  have fork := forestFork T hk gb low xB yB dx dy dist
  obtain ⟨w,mw,dw⟩ := tip
  have smaller : B.card < S.card := card_lt_card ⟨sb,fun sub => top w mw dw (sub (sw mw))⟩
  have height : ht B c (k-1+1) := by
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
    exact ⟨low,x,xB,dx⟩
  obtain ⟨R,rb,nr,er,cr⟩ := ih B smaller c (k-1) gb height ⟨W ∩ B,inter_subset_right,eb⟩ fork
  have wA := (cover w (sw mw)).resolve_right (top w mw dw)
  obtain ⟨U,su,nu,cu,keep,eu⟩ := tallBlanks T hk ga inter_subset_right ea
    (fun z m => h z (sa (mem_inter.mp m).2)) ⟨w,mem_inter.mpr ⟨mw,wA⟩,dw⟩
  have ua : U ⊆ A := su.trans inter_subset_right
  have du : Disjoint U R := by
    refine disjoint_left.mpr ?_
    intro z m n
    rcases mem_insert.mp (ua m) with rfl|mz
    · exact nu m
    · exact (mem_sdiff.mp mz).2 (rb n)
  have hitU : ∀ v ∈ A, v ≠ c → ∃ z ∈ U, G.dist c z = k+1 ∧
      G.dist v z < G.dist c v + G.dist c z := by
    intro v mv ne
    obtain ⟨z,mz,dz,l⟩ := hit v mv ne
    exact ⟨z,keep z (mem_inter.mpr ⟨mz,(cover z (sw mz)).resolve_right (top z mz dz)⟩) dz,dz,l⟩
  refine ⟨U.disjUnion R du,?_,?_,forestGlue T cover far ua rb du eu er
    (fun z m => h z (sa (ua m))) low hitU,?_⟩
  · intro z mz
    exact (mem_disjUnion.mp mz).elim (fun m => sa (ua m)) (fun m => sb (rb m))
  · exact fun m => (mem_disjUnion.mp m).elim nu nr
  · have acard : A.card = S.card - B.card + 1 := by
      rw [show A = insert c (S \ B) from rfl,card_insert_of_notMem
        (fun m => (mem_sdiff.mp m).2 cb),card_sdiff_of_subset sb]
    rw [card_disjUnion]
    omega

variable {p : V} {h n : ℕ}

omit [DecidableEq V] in
/-- No upper bound on the other arms. A home mark can never reach a bin
    that no mark of its parity in this arm exceeds in depth. -/
lemma parityBin (T : G.IsTree) (e : G.Adj c b)
    (nx : G.dist b x + 1 = G.dist c x) {i : ℕ}
    (hi : ∀ w ∈ W.filter (fun v => G.dist b v + 1 = G.dist c v),
      G.dist c w % 2 = i % 2 → G.dist c w ≤ i) :
    (W.val.map (G.dist x)).count (G.dist c x+i) +
      ((W.filter (fun v => G.dist b v + 1 = G.dist c v)).val.map (G.dist c)).count i =
      (W.val.map (G.dist c)).count i := by
  classical
  have J := join T e W
  have de : W.val = (W.filter (fun v => G.dist c v + 1 = G.dist b v)).val +
      (W.filter (fun v => G.dist b v + 1 = G.dist c v)).val := by
    change W.val = (Finset.disjUnion _ _ J.1).val
    congr 1
    ext a
    simp only [mem_disjUnion,inSide,← and_or_left,dirs T e a,and_true]
  have z0 : ((W.filter (fun v => G.dist b v + 1 = G.dist c v)).val.map
      (G.dist x)).count (G.dist c x+i) = 0 := by
    rw [Multiset.count_eq_zero]
    intro mem
    obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp mem
    have nw := (inSide.mp hw).2
    have l := T.connected.dist_triangle (u:=x) (v:=b) (w:=w)
    rw [SimpleGraph.dist_comm (u:=x) (v:=b)] at l
    have r := par T c x w
    have := hi w hw (by omega)
    omega
  have ze : ((W.filter (fun v => G.dist c v + 1 = G.dist b v)).val.map
      (G.dist x)).count (G.dist c x+i) =
      ((W.filter (fun v => G.dist c v + 1 = G.dist b v)).val.map (G.dist c)).count i := by
    rw [Multiset.count_map,Multiset.count_map]
    congr 1
    apply Multiset.filter_congr
    intro w hw
    rw [across T e.symm nx (inSide.mp hw).2]
    omega
  rw [de,Multiset.map_add,Multiset.map_add,Multiset.count_add,Multiset.count_add,z0,ze,add_zero]

/-- Replacing one entire branch under a failed gluing gives a common
    obstruction for every highest bin in either parity. -/
lemma insertBlocked (T : G.IsTree) (e : G.Adj c b) :
  let d := G.dist
  let side := fun (A : Finset V) a b => A.filter fun x => d a x + 1 = d b x
  let ed := fun (A : Finset V) a (R : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → R.val.map (d x) = R.val.map (d y) → x = y
  ∀ (_ : c ∈ S ∧ ∀ x ∈ S, ∀ y, d c y + d y x = d c x → y ∈ S)
    (_ : W ⊆ side S c b) (_ : U ⊆ side S b c)
    (_ : ed (side S c b) c W) (_ : ed (side S b c) b U) (_ : ¬ ed S c (W ∪ U)),
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
    (∃ x ∈ side S a c, ∃ y ∈ side S b c, d c x = d c y ∧
      (W ∪ U).val.map (d x) = (W ∪ U).val.map (d y)) ∧
    ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
      ((side W a c).val.map (d c)).count i = (U.val.map (d c)).count i := by
  intro d side ed g w u ew eu fail
  have dj := (join T e S).1.mono w u
  have bad : ¬ ∀ x ∈ side S c b, ∀ y ∈ side S b c, d c x = d c y →
      (W.disjUnion U dj).val.map (d x) ≠ (W.disjUnion U dj).val.map (d y) := by
    intro cross
    rw [← disjUnion_eq_union W U dj] at fail
    exact fail (combine T e dj w u ew eu cross)
  push Not at bad
  obtain ⟨x,mx,y,my,eq,hh⟩ := bad
  rw [disjUnion_eq_union] at hh
  obtain ⟨xs,xb⟩ := inSide.mp mx
  have yb := (inSide.mp my).2
  obtain ⟨a,ma,f,xa⟩ := launch T g xs (show 1 ≤ d c x by change d b y + 1 = d c y at yb; omega)
  have ne : a ≠ b := by intro h; subst a; omega
  have A : side (W ∪ U) a c = side W a c := by
    ext v
    simp only [side,d,mem_filter,mem_union]
    refine ⟨?_, fun h => ⟨.inl h.1,h.2⟩⟩
    rintro ⟨m|m,h⟩
    · exact ⟨m,h⟩
    have := other_branch_in_side T f e ne (inSide.mp (u m)).2
    omega
  have B : side (W ∪ U) b c = U := by
    ext v
    simp only [side,d,mem_filter,mem_union]
    refine ⟨?_, fun m => ⟨.inr m,(inSide.mp (u m)).2⟩⟩
    rintro ⟨m|m,h⟩
    · have := (inSide.mp (w m)).2
      omega
    exact m
  refine ⟨a,ma,f,ne,⟨x,inSide.mpr ⟨xs,xa⟩,y,my,eq,hh⟩,?_⟩
  intro i h
  have ha : ∀ v ∈ side (W ∪ U) a c, d c v % 2 = i % 2 → d c v ≤ i := by
    rw [A]; exact fun v m => h v (mem_union_left _ m)
  have hb : ∀ v ∈ side (W ∪ U) b c, d c v % 2 = i % 2 → d c v ≤ i := by
    rw [B]; exact fun v m => h v (mem_union_right _ m)
  have l := parityBin T f xa ha
  have r := parityBin T e yb hb
  dsimp [side,d] at A B hh eq ⊢
  rw [A,hh,eq] at l
  rw [B] at r
  exact Nat.add_left_cancel (l.trans r.symm)

lemma restore (T : G.IsTree) (s : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S) (H : (∀ x ∈ S, G.dist c x ≤ k+1) ∧ ∃ x ∈ S, G.dist c x = k+1)
    (mz : z ∈ S) (dz : G.dist c z = k+1) (ep : G.Adj p z) (dp : G.dist c p = k)
    (alone : ∀ v ∈ S, G.Adj p v → G.dist c v = k+1 → v = z)
    (sw : W ⊆ S.erase z) (ed : ∀ x ∈ S.erase z, ∀ y ∈ S.erase z, G.dist c x = G.dist c y → W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → W.val.map (G.dist x) = W.val.map (G.dist y) → x = y := by
  have ss := sw.trans (erase_subset _ _)
  have zn : z ∉ W := fun m => (mem_erase.mp (sw m)).1 rfl
  have aux : ∀ y ∈ S, G.dist c y = k+1 →
      W.val.map (G.dist z) = W.val.map (G.dist y) → y = z := by
    intro y my dy eq
    have ny : y ∉ W := by
      intro m
      have h : 0 ∈ W.val.map (G.dist y) := Multiset.mem_map.mpr ⟨y,m,SimpleGraph.dist_self⟩
      rw [← eq] at h
      obtain ⟨v,mv,dv⟩ := Multiset.mem_map.mp h
      exact zn ((T.connected.dist_eq_zero_iff.mp dv).symm ▸ (show v ∈ W from mv))
    obtain ⟨q,f,dq⟩ := exists_adj_dist_eq_pred T dy
    have mp : p ∈ S.erase z := mem_erase.mpr ⟨by intro a; subst p; omega,
      s.2 z mz p (by rw [dist_eq_one_iff_adj.mpr ep]; omega)⟩
    have mq : q ∈ S.erase z := mem_erase.mpr ⟨by intro a; subst q; omega,
      s.2 y my q (by rw [dist_eq_one_iff_adj.mpr f]; omega)⟩
    rw [leaf_map_succ T H.1 ss ep dp dz zn,leaf_map_succ T H.1 ss f dq dy ny] at eq
    have pc := ed p mp q mq (dp.trans dq.symm)
      (Multiset.map_injective (f:=fun i : ℕ => i+1) (fun _ _ h => Nat.add_right_cancel h) eq)
    subst q
    exact alone y my f dy
  intro x mx y my e r
  by_cases xz : x = z
  · subst x; exact (aux y my (e.symm.trans dz) r).symm
  by_cases yz : y = z
  · subst y; exact aux x mx (e.trans dz) r.symm
  exact ed x (mem_erase.mpr ⟨xz,mx⟩) y (mem_erase.mpr ⟨yz,my⟩) e r

omit [DecidableEq V] in
lemma membership (T : G.IsTree)
    (r : W.val.map (G.dist x) = W.val.map (G.dist y)) (m : x ∈ W) : y ∈ W := by
  have i : 0 ∈ W.val.map (G.dist x) := Multiset.mem_map.mpr ⟨x,m,SimpleGraph.dist_self⟩
  rw [r] at i
  obtain ⟨v,mv,dv⟩ := Multiset.mem_map.mp i
  exact (T.connected.dist_eq_zero_iff.mp dv).symm ▸ (show v ∈ W from mv)

lemma shift (T : G.IsTree) (H : (∀ x ∈ S, G.dist c x ≤ k+1) ∧ ∃ x ∈ S, G.dist c x = k+1) (sw : W ⊆ S)
    (dx : G.dist c x = k+1) (ep : G.Adj p x) (dp : G.dist c p = k) :
    (if x ∈ W then 2 else 0) ::ₘ W.val.map (G.dist x) =
    0 ::ₘ (W.val.map (G.dist p)).map (fun i => i+1) := by
  split
  next m =>
    have q := leaf_map_succ T H.1 ((erase_subset x W).trans sw) ep dp dx (notMem_erase _ _)
    have e : W.val = x ::ₘ (W.erase x).val := (Multiset.cons_erase (show x ∈ W.val from m)).symm
    rw [e,Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,SimpleGraph.dist_self,
      dist_eq_one_iff_adj.mpr ep,q,Multiset.cons_swap]
  next m => rw [leaf_map_succ T H.1 sw ep dp dx m]

lemma extendInterior (T : G.IsTree) (s : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S) (H : (∀ x ∈ S, G.dist c x ≤ k+1) ∧ ∃ x ∈ S, G.dist c x = k+1)
    (sw : W ⊆ S) (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) (su : U ⊆ S)
    (tips : ∀ x ∈ S, G.dist c x = k+1 → (x ∈ U ↔ x ∈ W))
    (inner : ∀ x ∈ S, ∀ y ∈ S, G.dist c x ≤ k → G.dist c x = G.dist c y → U.val.map (G.dist x) = U.val.map (G.dist y) → x = y) : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → U.val.map (G.dist x) = U.val.map (G.dist y) → x = y := by
  intro x mx y my eq r
  by_cases lo : G.dist c x ≤ k
  · exact inner x mx y my lo eq r
  have dx : G.dist c x = k+1 := by have := H.1 x mx; omega
  have dy := eq.symm.trans dx
  obtain ⟨v,f,dv⟩ := exists_adj_dist_eq_pred T dx
  obtain ⟨w,g,dw⟩ := exists_adj_dist_eq_pred T dy
  have mv := s.2 x mx v (by rw [dv,dist_eq_one_iff_adj.mpr f,dx])
  have mw := s.2 y my w (by rw [dw,dist_eq_one_iff_adj.mpr g,dy])
  have same : x ∈ U ↔ y ∈ U := ⟨membership T r,membership T r.symm⟩
  have a := shift T H su dx f dv
  rw [r,if_congr same rfl rfl,shift T H su dy g dw] at a
  have vw := inner w mw v mv dw.le (dw.trans dv.symm)
    (Multiset.map_injective (f:=fun i : ℕ => i+1) (fun _ _ h => Nat.add_right_cancel h)
      ((Multiset.cons_inj_right _).mp a))
  subst w
  have same' := (tips x mx dx).symm.trans (same.trans (tips y my dy))
  have b := shift T H sw dx f dv
  rw [if_congr same' rfl rfl,← shift T H sw dy g dv] at b
  exact ed x mx y my eq ((Multiset.cons_inj_right _).mp b)

set_option maxHeartbeats 500000 in
lemma budSaturation :
  let d := G.dist
  let side := fun (A : Finset V) a b => A.filter fun x => d a x + 1 = d b x
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y + d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a h => (∀ x ∈ A, d a x ≤ h) ∧ ∃ x ∈ A, d a x = h
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → W.val.map (d x) = W.val.map (d y) → x = y
  let f := fun A a => ∃ W ⊆ A, ed A a W
  let l := fun (A : Finset V) a h (W : Finset V) =>
    W ⊆ A ∧ a ∉ W ∧ ed A a W ∧ (∃ x ∈ W, d a x = h) ∧
    W.card+h ≤ A.card ∧ (h+1 < A.card → W.card+h < A.card)
  let r := fun (A : Finset V) a h => ∃ W ⊆ A, a ∉ W ∧
    (∀ x ∈ A, ∀ y ∈ A, W.val.map (d x) = W.val.map (d y) → x = y) ∧
    (∃ x ∈ W, d a x = h) ∧ W.card+2*h ≤ A.card+1
  let cut := fun (A : Finset V) a b i =>
    b ∈ A ∧ G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i
  let j := fun A a i => ∃ b, cut A a b i
  ∀ (_ : G.IsTree) (_ : g S c) (_ : ht S c (k+1)),
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) → f A a →
    (∃ W, l A a (i+1) W) ∧ (j A a i → r A a (i+1))) →
  0 < k → (∃ b, cut S c b k ∧ j (side S c b) c k) →
  (∀ b, cut S c b k → ∀ R ⊆ S, ed S c R → ∃ x ∈ R, d b x + 1 = d c x ∧ d c x = k+1) →
  (¬ ∃ R ⊆ S, c ∉ R ∧ ed S c R ∧ R.card + 2*(k+1) ≤ S.card+1) →
  ∀ W ⊆ S, ed S c W → ∀ z ∈ S, d c z = k+1 → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ W, G.Adj p v ∧ d c v = k+1 := by
  intro d side g ht ed f l r cut j T s H ih pos many forced fail W sw ew z mz dz p ep dp
  by_contra no0
  have no : ∀ v ∈ W, G.Adj p v → d c v ≠ k+1 := fun v m e q => no0 ⟨v,m,e,q⟩
  have nz : z ∉ W := fun m => no z m ep dz
  have alone : ∀ v ∈ S, G.Adj p v → d c v = k+1 → v = z := by
    intro v mv ev dv
    have nv : v ∉ W := fun m => no v m ev dv
    apply ew v mv z mz (dv.trans dz.symm)
    rw [leaf_map_succ T H.1 sw ev dp dv nv,leaf_map_succ T H.1 sw ep dp dz nz]
  obtain ⟨b, cb, a, ma, ea, ha, ta⟩ := many
  obtain ⟨u,mu,du⟩ := ha.2
  obtain ⟨v,mv,dv⟩ := ta.2
  have ca : cut S c a k := by
    refine ⟨(inSide.mp ma).1,ea,⟨fun t m => H.1 t (inSide.mp m).1,
      u,inSide.mpr ⟨(inSide.mp (inSide.mp mu).1).1,(inSide.mp mu).2⟩,du⟩,
      ?_,v,inSide.mpr ⟨(inSide.mp (inSide.mp mv).1).1,(inSide.mp mv).2⟩,dv⟩
    intro t m
    obtain ⟨tm,tb⟩ := inSide.mp m
    have := H.1 t tm
    clear * - this tb
    change G.dist c t ≤ k+1 at this
    change G.dist a t ≤ k
    omega
  have ab : a ≠ b := by
    have h := (inSide.mp ma).2
    intro E; subst a; rw [SimpleGraph.dist_self] at h; clear * - h; omega
  obtain ⟨x,mx,bx,dx⟩ := forced b cb W sw ew
  obtain ⟨y,my,ay,dy⟩ := forced a ca W sw ew
  have yy := other_branch_in_side T cb.2.1 ea ab.symm ay
  dsimp [d] at dz dp dx dy bx ay
  have le : (S.erase z).card < S.card := card_erase_lt_of_mem mz
  have gr : g (S.erase z) c := by
    refine ⟨mem_erase.mpr ⟨by intro e; subst z; simp at dz,s.1⟩,?_⟩
    intro x m y dy
    obtain ⟨xn,xs⟩ := mem_erase.mp m
    apply mem_erase.mpr
    refine ⟨?_,s.2 x xs y dy⟩
    intro e
    subst y
    have lz := H.1 x xs
    clear * - T xn lz dz dy
    change d c z = k+1 at dz
    exact xn (T.connected.dist_eq_zero_iff.mp (show d z x = 0 by omega)).symm
  have ww : W ⊆ S.erase z := by
    intro v m
    exact mem_erase.mpr ⟨by intro e; subst v; exact nz m,sw m⟩

  have ht' : ht (S.erase z) c (k+1) :=
    ⟨fun v m => H.1 v (mem_erase.mp m).2,x,ww mx,dx⟩
  have mb : b ∈ S.erase z := by
    have db := dist_eq_one_iff_adj.mpr cb.2.1
    exact mem_erase.mpr ⟨by intro q; subst b; clear * - db dz pos; omega, cb.1⟩
  have ct : cut (S.erase z) c b k := by
    refine ⟨mb,cb.2.1,⟨fun t m => ht'.1 t (inSide.mp m).1,
      y,inSide.mpr ⟨ww my,yy⟩,dy⟩,?_,x,inSide.mpr ⟨ww mx,bx⟩,Nat.succ.inj (bx.trans dx)⟩
    exact fun t m => cb.2.2.2.1 t (inSide.mpr ⟨(mem_erase.mp (inSide.mp m).1).2,(inSide.mp m).2⟩)
  have ee : ed (S.erase z) c W := fun t m v l => ew t (mem_erase.mp m).2 v (mem_erase.mp l).2
  obtain ⟨U,su,nc,res,_,budget⟩ := (ih _ le _ _ gr ht' ⟨_,ww,ee⟩).2 ⟨_,ct⟩
  exact fail ⟨U,su.trans (erase_subset _ _),nc,restore T s H mz dz ep dp alone su
    (fun t m v l _ => res t m v l),by clear * - budget le; omega⟩

/-- An internally sparse tall branch forces a pair of directions of
    marked height one less than the height of the tree. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let arm := fun (A : Finset V) b => A.filter fun x => d b x + 1 = d c x
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → W.val.map (d x) = W.val.map (d y) → x = y
  G.IsTree → 2 ≤ k → (c ∈ S ∧ ∀ x ∈ S, ∀ y, d c y + d y x = d c x → y ∈ S) →
  (∀ x ∈ S, d c x ≤ k+1) → ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = k+1 → d x w = k+(k+1) ∧ d y w = k+(k+1)) →
  ∀ b ∈ S, G.Adj c b → (∃ z ∈ arm S b, d c z = k+1) →
  (∀ R ⊆ S, ed S c R → ∃ w ∈ arm R b, d c w = k+1) →
  ∀ U ⊆ arm S b, ed (arm S b) b U → ∃ w ∈ U, k ≤ d c w

/-- Interior problem on a saturated fork. The high-arm tests compare
    both parities, even for alternatives with a different marked height. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → row W x = row W y → x = y
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  let sat := fun (R : Finset V) => ∀ z ∈ S, d c z = h → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ R, G.Adj p v ∧ d c v = h
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
  G.IsTree → 2 ≤ k → g S c →
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
    (∃ R ⊆ A, ed A a R) →
    (∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ (∃ x ∈ R, d a x = i+1) ∧
      R.card+(i+1) ≤ A.card ∧ (i+1+1 < A.card → R.card+(i+1) < A.card)) ∧
    ((∃ b ∈ A, G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i) →
      ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1)) →
  (∀ x ∈ S, d c x ≤ h) → (∃ a b t, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ tall a ∧ tall b ∧ tall t) →
  (∀ R ⊆ S, ed S c R → sat R) →
  (∀ b, tall b → ∀ U ⊆ side S b c, ed (side S b c) b U →
    (∃ w ∈ U, k ≤ d c w) ∧
    ∀ W ⊆ side S c b, ed (side S c b) c W →
    (¬sat (W ∪ U) ∨ W.card+U.card+2*h ≤ S.card+1) →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
        (row (side W a c) c).count i = (row U c).count i) →
  ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = h → d x w = k+h ∧ d y w = k+h) →
  ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
    (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y → row U x = row U y → x = y) ∧
    U.card+2*h ≤ S.card+1

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1.H2 := by
  intro high rest V _ G S c k d side g ht ed f l active r cut j p all many forced _
  obtain ⟨T,gs,hs,fe,ih,hk,_,_,_⟩ := all
  obtain ⟨W,sw,ew⟩ := fe
  by_contra fail
  let h := k+1
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  have sat := budSaturation T gs hs ih (by omega) many forced fail
  obtain ⟨b₁,b₂,b₃,h12,h13,h23,t1,t2,t3⟩ := three_tall_branches T gs hs many
  have mk : ∀ b ∈ S, G.Adj c b →
      (∃ x ∈ S, G.dist b x + 1 = G.dist c x ∧ G.dist b x = k) → tall b := by
    rintro b mb eb ⟨x,xs,xb,dx⟩
    exact ⟨mb,eb,x,inSide.mpr ⟨xs,xb⟩,xb.symm.trans (congrArg Nat.succ dx)⟩
  have a1 := mk _ t1.1 t1.2.1 t1.2.2
  have a2 := mk _ t2.1 t2.2.1 t2.2.2
  have a3 := mk _ t3.1 t3.2.1 t3.2.2
  have cuts : ∀ b, tall b → cut S c b k := by
    rintro b ⟨mb,eb,x,mx,dx⟩
    have aux : ∃ a, a ≠ b ∧ tall a := by
      by_cases q : b₁ = b
      · subst b; exact ⟨_,h12.symm,a2⟩
      exact ⟨_,q,a1⟩
    obtain ⟨a,ne,_,ea,y,my,dy⟩ := aux
    obtain ⟨ys,ya⟩ := inSide.mp my
    have yb := other_branch_in_side T eb ea ne.symm ya
    refine ⟨mb,eb,⟨fun v m => hs.1 _ (inSide.mp m).1,y,inSide.mpr ⟨ys,yb⟩,dy⟩,?_,x,mx,?_⟩
    · intro v m
      obtain ⟨vs,vb⟩ := inSide.mp m
      exact Nat.le_of_succ_le_succ (vb.trans_le (hs.1 v vs))
    exact Nat.succ.inj ((inSide.mp mx).2.trans dx)
  have live : ∀ z ∈ S, G.dist c z = k+1 →
      ∃ w ∈ W, G.dist c w = k+1 ∧ G.dist z w < G.dist c z + G.dist c w := by
    intro z mz dz
    obtain ⟨u,eu,du⟩ := exists_adj_dist_eq_pred T dz
    obtain ⟨v,mv,uv,dv⟩ := sat _ sw ew z mz dz u eu du
    have l := T.connected.dist_triangle (u:=z) (v:=u) (w:=v)
    rw [dist_eq_one_iff_adj.mpr eu.symm,dist_eq_one_iff_adj.mpr uv] at l
    refine ⟨v,mv,dv,?_⟩
    clear * - l dv dz hk
    omega
  have forkIH : ∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
      f A a → j A a i → ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1 := by
    intro A ls a i ga ha fa ja
    obtain ⟨R,sr,nr,res,_,cr⟩ := (ih A ls a i ga ha fa).2 ja
    exact ⟨R,sr,nr,fun x m y n _ => res x m y n,cr⟩
  obtain ⟨w,mw,_,dw⟩ := forced b₁ (cuts _ a1) W sw ew
  have short : ¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
      ∀ v ∈ W, d c v = h → d x v = k+h ∧ d y v = k+h :=
    fun xy => fail (twoShort T hk gs hs.1 sw ew ⟨w,mw,dw⟩ live forkIH xy)
  have next := rest V G S c k T hk gs
    (fun A ls a i ga ha fa => ⟨(ih A ls a i ga ha fa).1,forkIH A ls a i ga ha fa⟩)
    hs.1 ⟨_,_,_,h12,h13,h23,a1,a2,a3⟩ sat
  apply fail
  suffices out : ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
      (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y →
        U.val.map (d x) = U.val.map (d y) → x = y) ∧ U.card+2*h ≤ S.card+1 by
    obtain ⟨U,su,nc,tips,inner,cu⟩ := out
    exact ⟨U,su,nc,extendInterior T gs hs sw ew su tips inner,cu⟩
  refine next ?_ W sw ew short
  intro b tb U su eu
  have cb := cuts b tb
  constructor
  · refine high V G S c k T hk gs hs.1 W sw ew short b tb.1 tb.2.1 tb.2.2 ?_ U su eu
    intro R sr er
    obtain ⟨v,mv,db,dv⟩ := forced _ cb R sr er
    exact ⟨v,inSide.mpr ⟨mv,db⟩,dv⟩
  intro Q sq eq bad
  have sub : Q ∪ U ⊆ S :=
    union_subset (sq.trans (filter_subset _ _)) (su.trans (filter_subset _ _))
  have no : ¬ ed S c (Q ∪ U) := by
    intro e
    rcases bad with missing | affordable
    · exact missing (sat _ sub e)
    apply fail
    refine ⟨(Q ∪ U).erase c, (erase_subset _ _).trans sub, notMem_erase _ _,
      ed_erase_root e,?_⟩
    have l := card_le_card (erase_subset c (Q ∪ U))
    have u := card_union_le Q U
    clear * - l u affordable
    omega
  obtain ⟨a,ma,ea,ne,_,matchBins⟩ := insertBlocked T tb.2.1 gs sq su eq eu no
  exact ⟨a,ma,ea,ne,matchBins⟩
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
