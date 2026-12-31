import OMAReductions.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1

/-!
# Multiset dimension of trees. Saturated forks and internal height

Write h = k+1. ED means that tests at the same distance from the root
have different distance multisets. A tall arm reaches height h. A bud is
the parent of a vertex at height h.

H1 is proved in highInArm below. Given forced activity and the exclusion
of two short directions reaching k, every ED marking of a tall arm uses
height at least k. Otherwise add a single mark at k. Its predecessor
can be switched, so two different shorter arms must block reinsertion.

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

variable {p : V} {h n : ℕ}
/- In a collision at equal depth both tests see a unique highest mark
    at the same distance. No height bound is needed on the tests. -/
omit [DecidableEq V] in
lemma seePeak (T : G.IsTree) (m : p ∈ W)
    (top : ∀ w ∈ W, w ≠ p → G.dist c w < G.dist c p)
    (eq : G.dist c x = G.dist c y)
    (hh : W.val.map (G.dist x) = W.val.map (G.dist y)) :
    G.dist x p = G.dist y p := by
  induction n : G.dist c p generalizing c W with
  | zero =>
    have := T.connected.dist_eq_zero_iff.mp n
    subst p
    rw [dist_comm (u:=x),dist_comm (u:=y),eq]
  | succ i ih =>
    obtain ⟨a,da,ap⟩ := atDist T c p (show 1 ≤ G.dist c p by omega)
    have e := dist_eq_one_iff_adj.mp da
    have ax : ∀ t, G.dist a t + 1 = G.dist c t →
        G.dist t p < G.dist c t + G.dist c p := by
      intro t h
      have r := T.connected.dist_triangle (u:=t) (v:=a) (w:=p)
      rw [dist_comm (u:=t) (v:=a)] at r
      omega
    have far : ∀ t, G.dist c t + 1 = G.dist a t →
        G.dist t p = G.dist c t + G.dist c p := by
      intro t h
      rw [across T e h (by omega)]; omega
    have only : ∀ t, G.dist a t + 1 = G.dist c t →
        G.dist c t + G.dist c p ∉ W.val.map (G.dist t) := by
      intro t h hh'
      obtain ⟨w,mw,dw⟩ := Multiset.mem_map.mp hh'
      by_cases wh : w = p
      · subst w; exact (ax t h).ne dw
      have lt := top w mw wh
      have r := T.connected.dist_triangle (u:=t) (v:=c) (w:=w)
      rw [dist_comm (u:=t) (v:=c)] at r; omega
    rcases dirs T e x with l|l <;> rcases dirs T e y with r|r
    · rw [far x l,far y r,eq]
    · exfalso
      apply only y r
      rw [← hh,← eq]
      exact Multiset.mem_map.mpr ⟨p,m,far x l⟩
    · exfalso
      apply only x l
      rw [hh,eq]
      exact Multiset.mem_map.mpr ⟨p,m,far y r⟩
    · rw [descentSplit T e W,Multiset.map_add,Multiset.map_add,
        eq_far T e.symm l r (show G.dist a x = G.dist a y by omega)
          (W := W.filter fun v => G.dist c v + 1 = G.dist a v)
          (fun _ m => (mem_filter.mp m).2)] at hh
      refine ih (c:=a) (mem_filter.mpr ⟨m,by omega⟩) ?_ (by omega)
        (add_left_cancel hh) (by omega)
      intro w hw ne
      obtain ⟨mw,dw⟩ := mem_filter.mp hw
      have := top w mw ne
      omega

omit [DecidableEq V] in
lemma seeParent (T : G.IsTree) (a : G.Adj z p)
    (dp : G.dist c z + 1 = G.dist c p)
    (eq : G.dist c x = G.dist c y) (ep : G.dist x p = G.dist y p) :
    G.dist x z = G.dist y z := by
  rw [dist_comm (u:=x),dist_comm (u:=y)] at ep ⊢
  have cp : G.dist z c + 1 = G.dist p c := by
    rw [dist_comm (u:=z),dist_comm (u:=p),dp]
  have hit : ∀ t, G.dist p t + 1 = G.dist z t →
      G.dist c t = G.dist c p + G.dist p t := by
    intro t h
    rw [across T a cp h,dist_comm (u:=z) (v:=c),dp]
  have miss : ∀ t, G.dist z t + 1 = G.dist p t →
      G.dist c t < G.dist c p + G.dist p t := by
    intro t h
    have := T.connected.dist_triangle (u:=c) (v:=z) (w:=t)
    omega
  rcases dirs T a x with l|l <;> rcases dirs T a y with r|r
  · omega
  · have := hit y r; have := miss x l; omega
  · have := hit x l; have := miss y r; omega
  · omega

/-- Add an isolated highest mark. -/
lemma activatePeak (T : G.IsTree)
    (ed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (h : ∀ w ∈ W, G.dist c w < G.dist c p) :
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      (insert p W).val.map (G.dist x) = (insert p W).val.map (G.dist y) → x = y := by
  intro x xs y ys eq hh
  have np : p ∉ W := fun m => (h p m).false
  have same := seePeak T (mem_insert_self p W)
    (fun w m n => h w ((mem_insert.mp m).resolve_left n)) eq hh
  rw [insert_val_of_notMem np,Multiset.map_cons,Multiset.map_cons,same] at hh
  exact ed x xs y ys eq ((Multiset.cons_inj_right _).mp hh)

/-- The parent bit is immaterial to internal resolution. -/
lemma parentFree (T : G.IsTree) (a : G.Adj z p)
    (dp : G.dist c z + 1 = G.dist c p) (nz : z ∉ W)
    (m : p ∈ W) (top : ∀ w ∈ W, w ≠ p → G.dist c w < G.dist c p) :
    let ed := fun (U : Finset V) => ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      U.val.map (G.dist x) = U.val.map (G.dist y) → x = y
    ed W ↔ ed (insert z W) := by
  intro ed
  have q : ∀ w ∈ insert z W, w ≠ p → G.dist c w < G.dist c p := by
    intro w mw ne
    rcases mem_insert.mp mw with rfl|r
    · exact (Nat.lt_succ_self _).trans_eq dp
    exact top _ r ne
  constructor
  · intro e x xs y ys eq hh
    have same := seeParent T a dp eq (seePeak T (mem_insert_of_mem m) q eq hh)
    rw [insert_val_of_notMem nz,Multiset.map_cons,Multiset.map_cons,same] at hh
    exact e x xs y ys eq ((Multiset.cons_inj_right _).mp hh)
  · intro e x xs y ys eq hh
    apply e x xs y ys eq
    rw [insert_val_of_notMem nz,Multiset.map_cons,Multiset.map_cons,
      seeParent T a dp eq (seePeak T m top eq hh),hh]

/-- Match an internal marking at height k below the tips against the
    originally marked complement. -/
lemma shortBlock (T : G.IsTree) (e : G.Adj c b)
    (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (hs : ∀ x ∈ S, G.dist c x ≤ k+1) :
  let d := G.dist
  let arm := fun (A : Finset V) b => A.filter fun x => d b x + 1 = d c x
  let ed := fun (A : Finset V) a (R : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → R.val.map (d x) = R.val.map (d y) → x = y
  W ⊆ S → ed S c W →
  (∀ R ⊆ S, ed S c R → ∃ w ∈ arm R b, d c w = k+1) →
  U ⊆ arm S b → ed (arm S b) b U →
  (∀ v ∈ U, d c v ≤ k) → (∃ v ∈ U, d c v = k) →
  ∃ a ∈ S, G.Adj c a ∧ (∃ x ∈ arm S a, d c x = k) ∧
    (∀ w ∈ W, d c w = k+1 → d c w + 1 = d a w) ∧
    ((arm W a).val.map (d c)).count (k-1) = (U.val.map (d c)).count (k-1) := by
  intro d arm ed sw ew force su eu top h
  let R := W.filter fun v => d c v + 1 = d b v
  let A := S.filter fun v => d c v + 1 = d b v
  have sr : R ⊆ A := filter_subset_filter _ sw
  have er : ed A c R := by
    intro x hx y hy eq hh
    obtain ⟨xm,xb⟩ := inSide.mp hx
    obtain ⟨ym,yb⟩ := inSide.mp hy
    apply ew x xm y ym eq
    unfold R at hh
    unfold d at hh ⊢
    rw [descentSplit T e W,Multiset.map_add,Multiset.map_add,hh,
      eq_far T e xb yb eq (W:=arm W b) (fun w hw => (inSide.mp hw).2)]
  have no : ¬ ed S c (R ∪ U) := by
    intro ok
    have sru : R ∪ U ⊆ S :=
      union_subset ((filter_subset _ _).trans sw) (su.trans (filter_subset _ _))
    obtain ⟨v,mv,dv⟩ := force _ sru ok
    obtain ⟨m,t⟩ := mem_filter.mp mv
    rcases mem_union.mp m with m|m
    · have r := (mem_filter.mp m).2
      clear * - t r
      omega
    · have r := top v m
      clear * - r dv
      omega
  obtain ⟨a,ma,f,ne,_,same⟩ := insertBlocked T e g sr su er eu no
  have ar : arm R a = arm W a := by
    ext v
    simp only [arm,R,mem_filter]
    exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m =>
      ⟨⟨m.1,other_branch_in_side T e f ne.symm m.2⟩,m.2⟩⟩
  change ∀ i : ℕ, (∀ w ∈ arm R a ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
    ((arm R a).val.map (d c)).count i = (U.val.map (d c)).count i at same
  rw [ar] at same
  have bound : ∀ v ∈ arm W a ∪ U, d c v ≤ k+1 := by
    intro v mv
    rcases mem_union.mp mv with m|m
    · exact hs v (sw (mem_filter.mp m).1)
    exact Nat.le_succ_of_le (top v m)
  have away : ∀ w ∈ W, d c w = k+1 → d c w + 1 = d a w := by
    intro w mw dw
    rcases dirs T f w with r|r
    · exact r
    have same' := same (k+1) (fun v m _ => bound v m)
    have z : (U.val.map (d c)).count (k+1) = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro m
      obtain ⟨v,mv,hv⟩ := Multiset.mem_map.mp m
      exact (Nat.ne_of_lt (Nat.lt_succ_of_le (top v mv))) hv
    have bad := Multiset.count_eq_zero.mp (same'.trans z)
    exact False.elim (bad (Multiset.mem_map.mpr ⟨w,mem_filter.mpr ⟨mw,r⟩,dw⟩))
  have low : ∀ v ∈ arm W a ∪ U, d c v ≤ k := by
    intro v mv
    rcases mem_union.mp mv with m|m
    · obtain ⟨mw,r⟩ := mem_filter.mp m
      have l : d c v ≤ k+1 := hs v (sw mw)
      have s := away v mw
      clear * - l s r
      omega
    exact top v m
  refine ⟨a,ma,f,?_,away,same (k-1) ?_⟩
  · obtain ⟨v,mv,dv⟩ := h
    have pos := Multiset.count_pos.mpr
      (show k ∈ U.val.map (d c) from Multiset.mem_map.mpr ⟨v,mv,dv⟩)
    rw [← same k (fun v m _ => low v m)] at pos
    obtain ⟨x,mx,dx⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp pos)
    exact ⟨x,filter_subset_filter _ sw mx,dx⟩
  · intro v mv dv
    have t := low v mv
    clear * - t dv
    omega

set_option maxHeartbeats 400000 in
theorem highInArm : H1 := by
  intro V _ G S c k d arm ed T hk g hs W sw ew short b mb eb ht force U su eu
  by_contra low
  have small : ∀ w ∈ U, G.dist c w < k :=
    fun w m => Nat.lt_of_not_ge (fun le => low ⟨w,m,le⟩)
  obtain ⟨t,mt,dt⟩ := ht
  obtain ⟨p,pt,dp⟩ := exists_adj_dist_eq_pred T dt
  obtain ⟨z,zp,dz⟩ := exists_adj_dist_eq_pred T
    (show G.dist c p = (k-1)+1 by omega)
  have branch : ∀ u ∈ arm S b, ∀ v, G.Adj v u → G.dist c v+1 = G.dist c u →
      0 < G.dist c v → v ∈ arm S b := by
    intro u mu v ev dv pos
    obtain ⟨us,ub⟩ := inSide.mp mu
    have one := dist_eq_one_iff_adj.mpr ev
    refine inSide.mpr ⟨g.2 u us v (by unfold d; rw [one,dv]),?_⟩
    rcases dirs T eb v with l|l
    · have r := across T eb l ub
      clear * - r one pos
      omega
    exact l
  have mp := branch t mt p pt (by rw [dp]; exact dt.symm) (by omega)
  have mz := branch p mp z zp (by omega) (by omega)
  have level : ∀ w ∈ arm S b, G.dist b w+1 = G.dist c w := fun _ m => (inSide.mp m).2
  have before : ∀ w ∈ U, G.dist b w < G.dist b p := by
    intro w m
    have s := small w m
    have r := level w (su m)
    have t := level p mp
    clear * - s r t dp
    omega
  have e1 := activatePeak T eu before
  have kp : G.dist b z+1 = G.dist b p := by
    have f := level z mz
    have j := level p mp
    clear * - f j dz dp hk
    omega
  let D := insert p U
  have md : p ∈ D := mem_insert_self _ _
  have sd : D ⊆ arm S b := insert_subset mp su
  have top : ∀ w ∈ D, w ≠ p → G.dist b w < G.dist b p :=
    fun w m n => before w ((mem_insert.mp m).resolve_left n)
  let A := D.erase z
  have sa : A ⊆ arm S b := (erase_subset _ _).trans sd
  have mpa : p ∈ A := mem_erase.mpr ⟨zp.ne.symm,md⟩
  have free := parentFree (S:=arm S b) T zp kp (notMem_erase z D) mpa
    (fun w m => top w (mem_erase.mp m).2)
  have e0 : ed (arm S b) b A := by
    by_cases hz : z ∈ D
    · apply free.mpr
      rw [insert_erase hz]
      exact e1
    unfold A
    rw [erase_eq_of_notMem hz]
    exact e1
  have ea := free.mp e0
  have ba : ∀ v ∈ A, G.dist c v ≤ k := by
    intro v m
    rcases mem_insert.mp (show v ∈ insert p U from (mem_erase.mp m).2) with rfl|u
    · exact dp.le
    exact (small v u).le
  have bz : ∀ v ∈ insert z A, G.dist c v ≤ k := by
    intro v m
    rcases mem_insert.mp m with rfl|m
    · exact dz.trans_le (Nat.sub_le _ _)
    exact ba _ m
  obtain ⟨a,_,fa,⟨x,mx,dx⟩,fx,sx⟩ :=
    shortBlock T eb g hs sw ew force sa e0 ba ⟨p,mpa,dp⟩
  obtain ⟨a',_,fa',⟨y,my,dy⟩,fy,sy⟩ :=
    shortBlock T eb g hs sw ew force (insert_subset mz sa) ea bz ⟨p,mem_insert_of_mem mpa,dp⟩
  have ne : a ≠ a' := by
    intro same
    subst a'
    have nz : z ∉ A := notMem_erase _ _
    rw [sx,insert_val_of_notMem nz,Multiset.map_cons,dz,Multiset.count_cons_self] at sy
    exact Nat.ne_of_lt (Nat.lt_succ_self _) sy
  obtain ⟨xs,xa⟩ := inSide.mp mx
  obtain ⟨ys,ya⟩ := inSide.mp my
  apply short
  refine ⟨x,xs,y,ys,dx,dy,?_,?_⟩
  · have xb := other_branch_in_side T fa' fa ne.symm xa
    change G.dist x y = 2*k
    rw [across T fa' xb ya]
    clear * - dx dy ya
    omega
  intro w mw dw
  have lx := fx w mw dw
  have ly := fy w mw dw
  change G.dist x w = _ ∧ G.dist y w = _
  rw [dist_comm (u:=x) (v:=w),dist_comm (u:=y) (v:=w),
    across T fa lx xa,across T fa' ly ya]
  change G.dist c w = k+1 at dw
  clear * - dx dy dw xa ya
  omega

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.H1 := by
  exact OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.highInArm
