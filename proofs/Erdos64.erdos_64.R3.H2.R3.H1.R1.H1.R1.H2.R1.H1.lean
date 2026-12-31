import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H2_R1

-- Step Erdos64.erdos_64.R3.H2.R3.H1.R1.H1.R1.H2.R1.H1
-- Credit: @ErwinTxp
-- Related finite checks: Ducoffe and Dumitru (arXiv 2609.28594).
-- We only use a two-layer count and a path lemma on at most five vertices.
open SimpleGraph Finset
namespace FourAround

variable {V : Type} {G : SimpleGraph V}

def Found (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma noSquare (h : ¬ Found G) {r a x b : V}
    (ra : G.Adj r a) (ax : G.Adj a x) (xb : G.Adj x b) (br : G.Adj b r)
    (ne : a ≠ b) : x = r := by
  by_contra diff
  apply h
  let c : G.Walk r r := .cons ra (.cons ax (.cons xb (.cons br .nil)))
  refine ⟨2, r, c, le_rfl, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩, rfl⟩
  change (Walk.cons ax (.cons xb (.cons br .nil))).IsPath
  rw [Walk.isPath_def]
  simp [ax.ne, ne, ra.ne.symm, xb.ne, diff, br.ne]

lemma eight {r a s t u v w b : V}
    (ra : G.Adj r a) (as' : G.Adj a s) (st : G.Adj s t) (tu : G.Adj t u)
    (uv : G.Adj u v) (vw : G.Adj v w) (wb : G.Adj w b) (br : G.Adj b r)
    (h : [a,s,t,u,v,w,b,r].Nodup) : Found G := by
  let c : G.Walk r r := .cons ra (.cons as' (.cons st (.cons tu (.cons uv
    (.cons vw (.cons wb (.cons br .nil)))))))
  refine ⟨3, r, c, by decide, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨?_,by simp [c]⟩, rfl⟩
  exact (Walk.isPath_def _).mpr h

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

def Cross (G : SimpleGraph V) (S : Finset V) (r : V) : Prop :=
  ∃ a b c d e, [a,b,c,d,e].Nodup ∧
    a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ e ∈ S ∧ a ≠ r ∧ e ≠ r ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e

lemma arms {S : Finset V} {x : V} (deg : 2 ≤ (G.neighborFinset x ∩ S).card)
    (r : V) : ∃ a ∈ S, G.Adj x a ∧ a ≠ r := by
  obtain ⟨a,ha,ne⟩ := exists_mem_ne deg r
  obtain ⟨ha,hs⟩ := mem_inter.mp ha
  exact ⟨a,hs,(G.mem_neighborFinset _ _).mp ha,ne⟩

/-- A triangle in a set of four or five vertices of internal minimum degree
two has a path to the two other vertices. The order of its corners can be
chosen so that a prescribed corner is not an endpoint. -/
lemma fromTriangle {S : Finset V} {x y z : V}
    (no : ¬ Found G) (lo : 4 ≤ S.card) (hi : S.card ≤ 5)
    (deg : ∀ v ∈ S, 2 ≤ (G.neighborFinset v ∩ S).card)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : Cross G S x := by
  let T : Finset V := {x,y,z}
  have sz : T.card = 3 := by simp [T,xy.ne,xz.ne,yz.ne]
  have sub : T ⊆ S := by
    intro v h
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < S.card by omega)
  obtain ⟨a,ha,hv'⟩ := exists_mem_notMem_of_card_lt_card
    (show ((S \ T).erase v).card < (G.neighborFinset v ∩ S).card by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hv,nv⟩),card_sdiff_of_subset sub]
      have := deg v hv
      omega)
  obtain ⟨va,as'⟩ := mem_inter.mp ha
  have av := (G.mem_neighborFinset v a).mp va
  have ta : a ∈ T := by
    by_contra out
    exact hv' (mem_erase.mpr ⟨av.ne.symm,mem_sdiff.mpr ⟨as',out⟩⟩)
  obtain ⟨w,hw,vw,ne⟩ := arms (deg v hv) a
  have nw : w ∉ T := by
    intro tw
    have aux : ∃ u ∈ T, u ≠ a ∧ u ≠ w := by
      obtain ⟨u,tu,h⟩ := exists_mem_notMem_of_card_lt_card
        (show ({a,w} : Finset V).card < T.card by simp [ne.symm,sz])
      simp at h
      exact ⟨u,tu,h⟩
    obtain ⟨u,tu,ua,uw⟩ := aux
    have complete : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj i j := by
      intro i hi' j hj' ij
      simp only [T,mem_insert,mem_singleton] at hi' hj'
      rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;>
        first | contradiction | assumption | exact xy.symm | exact xz.symm | exact yz.symm
    have eq := noSquare no av (complete a ta u tu ua.symm)
      (complete u tu w tw uw) vw.symm ne.symm
    exact nv (eq ▸ tu)
  simp only [T,mem_insert,mem_singleton,not_or] at ta nv nw
  rcases ta with rfl|rfl|rfl
  · refine ⟨w,v,a,y,z,?_,hw,hv,hx,hy,hz,nw.1,xz.ne.symm,vw.symm,av,xy,yz⟩
    simp [vw.ne.symm,nw,nv,xy.ne,xz.ne,yz.ne]
  · refine ⟨w,v,a,x,z,?_,hw,hv,hy,hx,hz,nw.1,xz.ne.symm,vw.symm,av,xy.symm,xz⟩
    simp [vw.ne.symm,nw,nv,xy.ne.symm,xz.ne,yz.ne]
  · refine ⟨w,v,a,x,y,?_,hw,hv,hz,hx,hy,nw.1,xy.ne.symm,vw.symm,av,xz.symm,xy⟩
    simp [vw.ne.symm,nw,nv,xy.ne,xz.ne.symm,yz.ne.symm]

lemma cross {S : Finset V} {x : V} (no : ¬ Found G)
    (lo : 4 ≤ S.card) (hi : S.card ≤ 5)
    (deg : ∀ v ∈ S, 2 ≤ (G.neighborFinset v ∩ S).card)
    (hx : x ∈ S) : Cross G S x := by
  obtain ⟨y,z,hy,hz,ne⟩ := one_lt_card_iff.mp (deg x hx)
  obtain ⟨hy,ys⟩ := mem_inter.mp hy
  obtain ⟨hz,zs⟩ := mem_inter.mp hz
  have xy := (G.mem_neighborFinset x y).mp hy
  have xz := (G.mem_neighborFinset x z).mp hz
  by_cases yz : G.Adj y z
  · exact fromTriangle no lo hi deg hx ys zs xy xz yz
  obtain ⟨a,ha,ya,ax⟩ := arms (deg y ys) x
  obtain ⟨b,hb,zb,bx⟩ := arms (deg z zs) x
  have ab : a ≠ b := by
    rintro rfl
    exact ax (noSquare no xy ya zb.symm xz.symm ne)
  have az : a ≠ z := by rintro rfl; exact yz ya
  have yb : y ≠ b := by rintro rfl; exact yz zb.symm
  refine ⟨a,y,x,z,b,?_,ha,ys,hx,zs,hb,ax,bx,ya.symm,xy.symm,xz,zb⟩
  simp [ya.ne.symm,ax,az,ab,xy.ne.symm,ne,yb,xz.ne,bx.symm,zb.ne]

/-- Outside the closed neighbourhood of r, every vertex loses at most one
edge. Every neighbour of r has a private edge to that exterior. -/
lemma exterior (no : ¬ Found G) (low : ∀ v, 3 ≤ G.degree v) (r : V) :
    let S := univ \ insert r (G.neighborFinset r)
    (∀ v ∈ S, 2 ≤ (G.neighborFinset v ∩ S).card) ∧
    (∀ a, G.Adj r a → ∃ v ∈ S, G.Adj a v) := by
  intro S
  have small (v : V) (ne : v ≠ r) :
      (G.neighborFinset v ∩ G.neighborFinset r).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_inter, mem_neighborFinset] at ha hb
    by_contra h
    exact ne (noSquare no ha.2 ha.1.symm hb.1 hb.2.symm h)
  have count (v : V) (ne : v ≠ r) : 2 ≤ (G.neighborFinset v \ G.neighborFinset r).card := by
    have bound := small v ne
    have tot := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset r)
    rw [card_neighborFinset_eq_degree] at tot
    have := low v
    omega
  have inside {v w : V} (h : w ∈ G.neighborFinset v \ G.neighborFinset r)
      (wr : w ≠ r) : w ∈ S :=
    mem_sdiff.mpr ⟨mem_univ w, fun m => (mem_insert.mp m).elim wr (mem_sdiff.mp h).2⟩
  constructor
  · intro v hv
    have hr : v ∉ insert r (G.neighborFinset r) := (mem_sdiff.mp hv).2
    simp only [mem_insert, mem_neighborFinset, not_or] at hr
    refine (count v hr.1).trans (card_le_card ?_)
    intro w hw
    have hit := (mem_sdiff.mp hw).1
    refine mem_inter.mpr ⟨hit,inside hw ?_⟩
    rintro rfl
    exact hr.2 ((G.mem_neighborFinset _ _).mp hit).symm
  · intro a ra
    obtain ⟨v,hv,ne⟩ := exists_mem_ne (count a ra.ne.symm) r
    exact ⟨v,inside hv ne,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1⟩

lemma many {S : Finset V} {r : V} (no : ¬ Found G) (high : 4 ≤ G.degree r)
    (nr : r ∉ S) (out : ∀ a, G.Adj r a → ∃ v ∈ S, G.Adj a v) :
    ∃ f : V → V, (∀ a, G.Adj r a → f a ∈ S ∧ G.Adj a (f a)) ∧
      4 ≤ ((G.neighborFinset r).image f).card := by
  classical
  have choice : ∀ a, ∃ v, G.Adj r a → v ∈ S ∧ G.Adj a v := by
    intro a
    by_cases ra : G.Adj r a
    · obtain ⟨v,hs,adj⟩ := out a ra
      exact ⟨v,fun _ => ⟨hs,adj⟩⟩
    · exact ⟨a,fun h => (ra h).elim⟩
  choose f hf using choice
  refine ⟨f,hf,?_⟩
  have inj : Set.InjOn f ↑(G.neighborFinset r) := by
    intro a ha b hb eq
    have ra := (G.mem_neighborFinset _ _).mp ha
    have rb := (G.mem_neighborFinset _ _).mp hb
    by_contra ne
    have eq' := noSquare no ra (hf a ra).2 (eq.symm ▸ (hf b rb).2.symm) rb.symm ne
    exact nr (eq' ▸ (hf a ra).1)
  rw [card_image_of_injOn inj, card_neighborFinset_eq_degree]
  exact high

lemma finish (n : Fintype.card V ≤ 10) (low : ∀ v, 3 ≤ G.degree v)
    {r : V} (high : 4 ≤ G.degree r) : Found G := by
  by_contra no
  let N := G.neighborFinset r
  let S := univ \ insert r N
  have nr : r ∉ S := by simp [S]
  have small : S.card ≤ 5 := by
    have h : r ∉ N := fun hr => ((G.mem_neighborFinset _ _).mp hr).ne rfl
    dsimp [S]
    rw [card_univ_sdiff,card_insert_of_notMem h]
    have : N.card = G.degree r := G.card_neighborFinset_eq_degree r
    omega
  obtain ⟨d,out⟩ := exterior no low r
  obtain ⟨f,hf,large⟩ := many no high nr out
  let B := N.image f
  change 4 ≤ B.card at large
  have sub : B ⊆ S := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact (hf a ((G.mem_neighborFinset _ _).mp ha)).1
  have lo := large.trans (card_le_card sub)
  have ex : ∃ x ∈ S, ∀ v ∈ S, v ≠ x → v ∈ B := by
    have upper : (S \ B).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
    by_cases h : (S \ B).Nonempty
    · obtain ⟨x,hx⟩ := h
      refine ⟨x,(mem_sdiff.mp hx).1,fun v hv ne => ?_⟩
      by_contra nv
      exact ne (card_le_one.mp upper v (mem_sdiff.mpr ⟨hv,nv⟩) x hx)
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨x,hx,fun v hv _ => by
        by_contra nv
        exact h ⟨v,mem_sdiff.mpr ⟨hv,nv⟩⟩⟩
  obtain ⟨x,hx,rep⟩ := ex
  obtain ⟨s,t,u,v,w,hp,hs,ht,hu,hv,hw,sx,wx,st,tu,uv,vw⟩ := cross no lo small d hx
  obtain ⟨a,ha,fa⟩ := mem_image.mp (rep s hs sx)
  obtain ⟨b,hb,fb⟩ := mem_image.mp (rep w hw wx)
  have ra := (G.mem_neighborFinset r a).mp ha
  have rb := (G.mem_neighborFinset r b).mp hb
  have as' := (hf a ra).2
  have bw := (hf b rb).2
  rw [fa] at as'
  rw [fb] at bw
  have ab : a ≠ b := by
    rintro rfl
    have sw := fa.symm.trans fb
    exact (List.nodup_cons.mp hp).1 (by simp [sw])
  apply no
  apply eight ra as' st tu uv vw bw.symm rb.symm
  have sep {y} (hy : y ∈ S) : a ≠ y ∧ y ≠ b ∧ y ≠ r := by
    have h := (mem_sdiff.mp hy).2
    exact ⟨fun e => h (mem_insert_of_mem (e ▸ ha)),
      fun e => h (mem_insert_of_mem (e.symm ▸ hb)), fun e => nr (e ▸ hy)⟩
  have nd : ([s,t,u,v,w] ++ [b,r]).Nodup := by
    refine List.nodup_append.mpr ⟨hp,by simp [rb.ne.symm],?_⟩
    intro y hy z hz
    have ys : y ∈ S := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl <;> assumption
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (sep ys).2.1
    · exact (sep ys).2.2
  exact List.nodup_cons.mpr ⟨by
    simp [(sep hs).1,(sep ht).1,(sep hu).1,(sep hv).1,(sep hw).1,ab,ra.ne.symm], nd⟩

end FourAround

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ n min _ _ high
  classical
  obtain ⟨r,hr⟩ := high
  exact FourAround.finish n (fun v => min.trans (G.minDegree_le_degree v)) hr
