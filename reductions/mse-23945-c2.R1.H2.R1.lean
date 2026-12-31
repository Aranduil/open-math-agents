import OMAReductions.R_mse_23945_c2_R1
-- Credit: @Qwert-ly

/- Proof guide

The four statements and main are at the end of the file. All four use
only the graph definitions from the parent problem and Mathlib.

The deleted vertex is in the core exactly when its card contains no
large solid induced subgraph. The lemmas large_core and joint give
the lower bound of two and the matching of
marked deletions in the two-vertex case. For larger cores, encode each
link by the isomorphism class of its band with ordered endpoints.
Problem.cyclic restricts how the components outside the core can occur.

Choose a band of maximum weight k and read the other links in order.
Battle.slim and Belt.stretched enter the proof of Summit.unique_peak,
so a counterexample must have a tie on each side. When two bands exhaust
the exterior, Brace.forced leaves only a triangle with a bare third edge.
Otherwise Stage.heavy bounds the order by 2*k+5 and large_piece finds
a connected interior of size k whose endpoints are adjacent. -/

section
open Set.Subset renaming antisymm → setEq, rfl → subRefl
open SimpleGraph renaming induce_union_connected → unionConn
open Set renaming
  sdiff_subset → diffSub,
  singleton_subset_iff → oneSub,
  ncard_le_ncard → cardMono,
  subset_union_left → unionL,
  mem_image_of_mem → imageMem,
  toFinite → finSet,
  disjoint_left → disjL,
  subset_union_right → unionR,
  ncard_image_of_injective → cardImg,
  mem_toFinset → memFin,
  insert_subset → insSub,
  sdiff_singleton_eq_self → eraseEq,
  ncard_pair → cardTwo,
  not_subset → notSub,
  union_subset → unionSub,
  eq_of_subset_of_ncard_le → eqOfCard,
  image_singleton → imgOne,
  ncard_sdiff_singleton_add_one → cardErase,
  ncard_pos → cardPos,
  union_comm → unionSwap,
  ncard_singleton → cardOne,
  ncard_lt_ncard → cardLt,
  image_sdiff → imgDiff

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type}

private def OnSet (G H:SimpleGraph V) (f:V→ V) (S:Set V):Prop :=
 ∀ x∈S,∀ y∈S,H.Adj (f x) (f y)↔G.Adj x y

lemma OnSet.mono {G H:SimpleGraph V} {f:V→ V} {S T:Set V}
  (h:OnSet G H f T) (s:S⊆T):OnSet G H f S :=
 fun x hx y hy=>h x (s hx) y (s hy)

lemma OnSet.iso {G H:SimpleGraph V} {e:V≃V} {S:Set V}
  (h:OnSet G H e S):Nonempty (G.induce S ≃g H.induce (e '' S)) :=
 ⟨⟨Equiv.Set.image e S e.injective,fun {x y}=>h x x.2 y y.2⟩⟩

lemma OnSet.inverse {G H:SimpleGraph V} {e:V≃V} {S:Set V}
  (h:OnSet G H e S):OnSet H G e.symm (e '' S):= by
 rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
 simpa using (h x hx y hy).symm

lemma extendCard {G H:SimpleGraph V} {v w:V}
  (h:Nonempty ((G.induce {u:V | u≠v}) ≃g (H.induce {u:V | u≠w}))) :
  ∃ e:V≃V,e v=w∧OnSet G H e {u:V | u≠v}:= by
 classical
 obtain ⟨i⟩:=h
 let f:V→ V:=fun x=>if hx:x≠v then (i ⟨x,hx⟩).1 else w
 let g:V→ V:=fun x=>if hx:x≠w then (i.symm ⟨x,hx⟩).1 else v
 have hf (x:V) (hx:x≠v):f x=(i ⟨x,hx⟩).1:=dif_pos hx
 have hg (x:V) (hx:x≠w):g x=(i.symm ⟨x,hx⟩).1:=dif_pos hx
 have fv:f v=w:=dif_neg (by simp)
 have gw:g w=v:=dif_neg (by simp)
 refine ⟨⟨f,g,?_,?_⟩,fv,?_⟩
 ·intro x
  by_cases hx:x=v
  ·rw [hx,fv,gw]
  rw [hf x hx,hg _ (i ⟨x,hx⟩).2]
  simp
 ·intro x
  by_cases hx:x=w
  ·rw [hx,gw,fv]
  rw [hg x hx,hf _ (i.symm ⟨x,hx⟩).2]
  simp
 ·intro x hx y hy
  change H.Adj (f x) (f y)↔G.Adj x y
  rw [hf x hx,hf y hy]
  exact i.map_rel_iff (a:=⟨x,hx⟩) (b:=⟨y,hy⟩)

private def Away (a b:V):Set V:={x | x≠a∧x≠b}

lemma away_comm (a b:V):Away a b=Away b a:= by
 ext x
 exact and_comm

lemma away_image (e:V≃V) (a b:V):e '' Away a b=Away (e a) (e b):= by
 ext y
 obtain ⟨x,rfl⟩:=e.surjective y
 simp [Away,e.injective.eq_iff]

lemma away_count [Fintype V] {a b:V} (hab:a≠b) :
  (Away a b).ncard+2=Fintype.card V:= by
 have h:(Away a b)ᶜ={a,b}:= by
  ext x
  simp [Away]
  tauto
 have n:=Set.ncard_add_ncard_compl (Away a b)
 rw [h,cardTwo hab,Nat.card_eq_fintype_card] at n
 exact n

lemma conn_single (G:SimpleGraph V) (x:V):(G.induce {x}).Connected:= by
 have:Nonempty ({x}:Set V):=⟨⟨x,rfl⟩⟩
 exact ⟨fun a b=>by rw [Subsingleton.elim a b]⟩

lemma conn_nonempty {G:SimpleGraph V} {S:Set V} (h:(G.induce S).Connected) :
  S.Nonempty :=
 let x:=h.nonempty.some
 ⟨x,x.2⟩

private structure Frame (V:Type) where
 g:SimpleGraph V
 a:V
 b:V
namespace Frame

private def out (A:Frame V):=Away A.a A.b

private def flip (A:Frame V):Frame V:=⟨A.g,A.b,A.a⟩

lemma flip_out (A:Frame V):A.flip.out=A.out:=away_comm _ _

private structure Fits (A B:Frame V) (f:V→ V) (S:Set V):Prop where
 edges:OnSet A.g B.g f S
 left:∀ x∈S,B.g.Adj B.a (f x)↔A.g.Adj A.a x
 right:∀ x∈S,B.g.Adj B.b (f x)↔A.g.Adj A.b x
variable {A B C:Frame V} {S T U:Set V} {e:V≃V}

lemma Fits.mono {f:V→ V} (h:A.Fits B f T) (s:S⊆T):A.Fits B f S :=
 ⟨h.edges.mono s,fun x hx=>h.left x (s hx),fun x hx=>h.right x (s hx)⟩

lemma Fits.invert (h:A.Fits B e S):B.Fits A e.symm (e '' S):= by
 refine ⟨h.edges.inverse,?_,?_⟩
 ·rintro _ ⟨x,hx,rfl⟩
  simpa using (h.left x hx).symm
 ·rintro _ ⟨x,hx,rfl⟩
  simpa using (h.right x hx).symm

lemma Fits.reverse {f:V→ V} (h:A.Fits B f S):A.flip.Fits B.flip f S :=
 ⟨h.edges,h.right,h.left⟩

lemma Fits.trans {d:V≃V} (h:A.Fits B e S) (k:B.Fits C d (e '' S)) :
  A.Fits C (e.trans d) S :=
 ⟨fun x hx y hy=>(k.edges _ (imageMem e hx) _
  (imageMem e hy)).trans (h.edges x hx y hy),
  fun x hx=>(k.left _ (imageMem e hx)).trans (h.left x hx),
  fun x hx=>(k.right _ (imageMem e hx)).trans (h.right x hx)⟩

private def Copy (A:Frame V) (S:Set V) (B:Frame V) (T:Set V):Prop :=
 ∃ e:V≃V,e '' S=T∧A.Fits B e S

lemma Copy.refl (A:Frame V) (S:Set V):A.Copy S A S :=
 ⟨Equiv.refl _,Set.image_id _,fun _ _ _ _=>Iff.rfl,
  fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩

lemma Copy.symm (h:A.Copy S B T):B.Copy T A S:= by
 obtain ⟨e,rfl,h⟩:=h
 exact ⟨e.symm,by ext;simp,h.invert⟩

lemma Copy.trans (h:A.Copy S B T) (k:B.Copy T C U):A.Copy S C U:= by
 obtain ⟨e,rfl,h⟩:=h
 obtain ⟨d,rfl,k⟩:=k
 exact ⟨e.trans d,by rw [Set.image_image];rfl,h.trans k⟩

lemma Copy.card (h:A.Copy S B T):S.ncard=T.ncard:= by
 obtain ⟨e,rfl,_⟩:=h
 exact (cardImg _ e.injective).symm

lemma Copy.conn (h:A.Copy S B T) :
  (A.g.induce S).Connected↔(B.g.induce T).Connected:= by
 obtain ⟨e,rfl,h⟩:=h
 exact h.edges.iso.some.connected_iff
end Frame
end OMA.SP

namespace OMA.SP.Frame
open Classical
variable {V:Type} {A B:Frame V} {S T U W:Set V}

private abbrev Test (V:Type):=Frame V × Set V

private noncomputable def occ (A:Frame V) (U:Set V) (P:Test V) (S:Set V):ℚ :=
 if S⊆U∧(A.g.induce S).Connected∧A.Copy S P.1 P.2 then 1 else 0

lemma occ_pos (A:Frame V) (U:Set V) (P:Test V) (S:Set V) :
  0≤ A.occ U P S:= by
 unfold occ
 split <;> norm_num

lemma occ_good {P:Test V} (h:A.occ U P S≠0) :
  S⊆U∧(A.g.induce S).Connected∧A.Copy S P.1 P.2:= by
 unfold occ at h
 split at h
 ·assumption
 ·contradiction

lemma Copy.occ_eq {e:V≃V} (h:A.Fits B e S) (P:Test V) (U:Set V) :
  A.occ U P S=B.occ (e '' U) P (e '' S):= by
 have c:A.Copy S B (e '' S):=⟨e,rfl,h⟩
 have ce:A.Copy S P.1 P.2↔B.Copy (e '' S) P.1 P.2 :=
  ⟨c.symm.trans,c.trans⟩
 simp only [occ,c.conn,ce,Set.image_subset_image_iff e.injective]
variable [Fintype V]

private noncomputable def total (A:Frame V) (U:Set V) (P:Test V):ℚ :=
 ∑ S:Set V,A.occ U P S

lemma Copy.total_eq (h:A.Copy U B W) (P:Test V) :
  A.total U P=B.total W P:= by
 obtain ⟨e,rfl,h⟩:=h
 apply Fintype.sum_equiv (Equiv.Set.congr e)
 intro S
 change A.occ U P S=B.occ (e '' U) P (e '' S)
 by_cases hs:S⊆U
 ·exact Copy.occ_eq (h.mono hs) P U
 ·simp [occ,Set.image_subset_image_iff e.injective,hs]

lemma seen (h:∀ P,A.total U P=B.total W P)
  (hs:S⊆U) (hc:(A.g.induce S).Connected) :
  ∃ T⊆W,(B.g.induce T).Connected∧A.Copy S B T:= by
 have hp:0< A.total U (A,S):= by
  exact Finset.sum_pos' (fun X _=>occ_pos _ _ _ _)
   ⟨S,Finset.mem_univ _,by simp [occ,hs,hc,Copy.refl]⟩
 rw [h] at hp
 obtain ⟨T,_,ht⟩:=Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
 obtain ⟨ht,hc,hcopy⟩:=occ_good ht
 exact ⟨T,ht,hc,hcopy.symm⟩

private structure Big (A:Frame V) (U S:Set V):Prop where
 sub:S⊆U
 conn:(A.g.induce S).Connected
 bound:∀ X⊆U,(A.g.induce X).Connected→ X.ncard≤ S.ncard

lemma big_exists (A:Frame V) (h:U.Nonempty):∃ S,A.Big U S:= by
 obtain ⟨x,hx⟩:=h
 let D:={S:Set V | S⊆U∧(A.g.induce S).Connected}
 obtain ⟨S,⟨hs,hc⟩,hm⟩:=Set.exists_max_image D Set.ncard (finSet _)
  ⟨{x},oneSub.mpr hx,conn_single _ _⟩
 exact ⟨S,hs,hc,fun X hX hconn=>hm X ⟨hX,hconn⟩⟩

lemma Big.other (m:A.Big U S) (h:∀ P,A.total U P=B.total W P) :
  ∃ T,B.Big W T∧A.Copy S B T:= by
 obtain ⟨T,ht,hc,he⟩:=seen h m.sub m.conn
 refine ⟨T,⟨ht,hc,?_⟩,he⟩
 intro Y hy cy
 obtain ⟨X,hX,cX,hYX⟩:=seen (fun p=>(h p).symm) hy cy
 rw [hYX.card,←he.card]
 exact m.bound X hX cX

lemma Big.no_edge (m:A.Big U S) {x y:V} (hx:x∈S) (hy:y∈U \ S) :
  ¬ A.g.Adj x y:= by
 intro he
 have hc:=SimpleGraph.connected_induce_union m.conn.preconnected
  (conn_single A.g y).preconnected hx (Set.mem_singleton y) he
 have hs:S∪{y}⊆U:=unionSub m.sub (oneSub.mpr hy.1)
 have lt:S ⊂ S∪{y}:=⟨unionL,fun h=>hy.2 (h (Or.inr rfl))⟩
 exact (cardLt lt).not_ge (m.bound _ hs hc)

lemma Big.dichotomy (m:A.Big U S) (ht:T⊆U) (hc:(A.g.induce T).Connected) :
  T⊆S∨T⊆U \ S:= by
 by_cases hi:(S∩T).Nonempty
 ·have hu:=unionConn m.conn.preconnected hc.preconnected hi
  have he:=eqOfCard (unionL (t:=T) (s:=S))
   (m.bound _ (unionSub m.sub ht) hu)
  exact Or.inl (fun x hx=>he.symm▸(show x∈S∪T from Or.inr hx))
 ·exact Or.inr (fun x hx=>⟨ht hx,fun hx'=>hi ⟨x,hx',hx⟩⟩)

lemma Big.split (m:A.Big U S) (P:Test V) :
  A.total U P=A.total S P+A.total (U \ S) P:= by
 unfold total
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro T _
 by_cases hc:(A.g.induce T).Connected
 ·by_cases ht:T⊆U
  ·obtain ⟨x,hx⟩:=conn_nonempty hc
   rcases m.dichotomy ht hc with h | h
   ·have h':¬ T⊆U \ S:=fun k=>(k hx).2 (h hx)
    simp [occ,ht,h,h']
   ·have h':¬ T⊆S:=fun k=>(h hx).2 (k hx)
    simp [occ,ht,h,h']
  ·have hs:¬ T⊆S:=fun h=>ht (h.trans m.sub)
   have hd:¬ T⊆U \ S:=fun h=>ht (h.trans diffSub)
   simp [occ,ht,hs,hd]
 ·simp [occ,hc]

private structure Embeds (A B:Frame V) (U W:Set V) (f:V→ V):Prop where
 maps:Set.MapsTo f U W
 inj:Set.InjOn f U
 fit:A.Fits B f U

lemma join_maps {f g:V→ V} (m:A.Big U S) (n:B.Big W T)
  (a:A.Embeds B S T f) (b:A.Embeds B (U \ S) (W \ T) g) :
  ∃ d,A.Embeds B U W d:= by
 let d:=S.piecewise f g
 have d1 {x:V} (h:x∈S):d x=f x:=if_pos h
 have d2 {x:V} (h:x∉S):d x=g x:=if_neg h
 have cross {x y:V} (hx:x∈S) (hy:y∈U \ S) :
   d x≠d y∧(B.g.Adj (d x) (d y)↔A.g.Adj x y):= by
  rw [d1 hx,d2 hy.2]
  have h1:=a.maps hx
  have h2:=b.maps hy
  exact ⟨fun he=>h2.2 (he▸h1),iff_of_false (n.no_edge h1 h2) (m.no_edge hx hy)⟩
 refine ⟨d,?_,?_,⟨?_,?_,?_⟩⟩
 ·intro x hx
  by_cases h:x∈S
  ·rw [d1 h]
   exact n.sub (a.maps h)
  ·rw [d2 h]
   exact (b.maps ⟨hx,h⟩).1
 ·intro x hx y hy he
  by_cases h:x∈S <;> by_cases k:y∈S
  ·rw [d1 h,d1 k] at he
   exact a.inj h k he
  ·exact ((cross h ⟨hy,k⟩).1 he).elim
  ·exact ((cross k ⟨hx,h⟩).1 he.symm).elim
  ·rw [d2 h,d2 k] at he
   exact b.inj ⟨hx,h⟩ ⟨hy,k⟩ he
 ·intro x hx y hy
  by_cases h:x∈S <;> by_cases k:y∈S
  ·rw [d1 h,d1 k]
   exact a.fit.edges x h y k
  ·exact (cross h ⟨hy,k⟩).2
  ·rw [B.g.adj_comm,A.g.adj_comm]
   exact (cross k ⟨hx,h⟩).2
  ·rw [d2 h,d2 k]
   exact b.fit.edges x ⟨hx,h⟩ y ⟨hy,k⟩
 ·intro x hx
  by_cases h:x∈S
  ·rw [d1 h]
   exact a.fit.left x h
  ·rw [d2 h]
   exact b.fit.left x ⟨hx,h⟩
 ·intro x hx
  by_cases h:x∈S
  ·rw [d1 h]
   exact a.fit.right x h
  ·rw [d2 h]
   exact b.fit.right x ⟨hx,h⟩

lemma embed_totals (A B:Frame V):∀ U W:Set V,
  (∀ P,A.total U P=B.total W P)→∃ f,A.Embeds B U W f:= by
 intro U
 induction U using WellFounded.induction (measure (fun S:Set V=>S.ncard)).wf with
 | h U ih =>
  intro W h
  by_cases he:U.Nonempty
  ·obtain ⟨S,m⟩:=big_exists A he
   obtain ⟨T,n,c⟩:=m.other h
   have lt:U \ S ⊂ U:= by
    obtain ⟨x,hx⟩:=conn_nonempty m.conn
    exact ⟨diffSub,fun k=>(k (m.sub hx)).2 hx⟩
   have eq:∀ P,A.total (U \ S) P=B.total (W \ T) P:= by
    intro P
    have k:=h P
    rw [m.split,n.split,c.total_eq] at k
    exact add_left_cancel k
   obtain ⟨g,hg⟩:=ih _ (cardLt lt) _ eq
   obtain ⟨e,rfl,he⟩:=c
   exact join_maps m n (f:=e) ⟨fun _ hx=>imageMem e hx,
    e.injective.injOn,he⟩ hg
  ·rw [Set.not_nonempty_iff_eq_empty.mp he]
   exact ⟨id,fun _ hx=>hx.elim,fun _ hx=>hx.elim,
    fun _ hx=>hx.elim,fun _ hx=>hx.elim,fun _ hx=>hx.elim⟩

lemma iso_of_totals (ha:A.a≠A.b) (hb:B.a≠B.b)
  (hab:B.g.Adj B.a B.b↔A.g.Adj A.a A.b)
  (h:∀ P,A.total A.out P=B.total B.out P):Nonempty (A.g ≃g B.g):= by
 obtain ⟨f,m⟩:=embed_totals A B _ _ h
 let g:V→ V:=fun x=>if x=A.a then B.a else if x=A.b then B.b else f x
 have ga:g A.a=B.a:=if_pos rfl
 have gb:g A.b=B.b:= by simp [g,ha.symm]
 have go {x:V} (hx:x∈A.out):g x=f x:= by
  simp [g,hx.1,hx.2]
 have ia (x:V):g x=B.a→ x=A.a:= by
  by_cases h:x=A.a
  ·exact fun _=>h
  by_cases k:x=A.b
  ·rw [k,gb]
   exact fun he=>(hb he.symm).elim
  rw [go (x:=x) ⟨h,k⟩]
  exact fun he=>((m.maps ⟨h,k⟩).1 he).elim
 have ib (x:V):g x=B.b→ x=A.b:= by
  by_cases k:x=A.b
  ·exact fun _=>k
  by_cases h:x=A.a
  ·rw [h,ga]
   exact fun he=>(hb he).elim
  rw [go (x:=x) ⟨h,k⟩]
  exact fun he=>((m.maps ⟨h,k⟩).2 he).elim
 have inj:Function.Injective g:= by
  intro x y he
  by_cases hx:x=A.a
  ·exact hx.trans (ia y (he.symm.trans (hx▸ga))).symm
  by_cases hy:y=A.a
  ·exact (ia x (he.trans (hy▸ga))).trans hy.symm
  by_cases kx:x=A.b
  ·exact kx.trans (ib y (he.symm.trans (kx▸gb))).symm
  by_cases ky:y=A.b
  ·exact (ib x (he.trans (ky▸gb))).trans ky.symm
  rw [go (x:=x) ⟨hx,kx⟩,go (x:=y) ⟨hy,ky⟩] at he
  exact m.inj ⟨hx,kx⟩ ⟨hy,ky⟩ he
 have aa (x:V):B.g.Adj (g A.a) (g x)↔A.g.Adj A.a x:= by
  by_cases h:x=A.a
  ·simp [h]
  by_cases k:x=A.b
  ·rw [k,ga,gb]
   exact hab
  rw [ga,go (x:=x) ⟨h,k⟩]
  exact m.fit.left _ ⟨h,k⟩
 have bb (x:V):B.g.Adj (g A.b) (g x)↔A.g.Adj A.b x:= by
  by_cases h:x=A.a
  ·rw [h,B.g.adj_comm,A.g.adj_comm]
   exact aa _
  by_cases k:x=A.b
  ·simp [k]
  rw [gb,go (x:=x) ⟨h,k⟩]
  exact m.fit.right _ ⟨h,k⟩
 refine ⟨⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),?_⟩⟩
 intro x y
 change B.g.Adj (g x) (g y)↔A.g.Adj x y
 by_cases hx:x=A.a
 ·rw [hx]
  exact aa _
 by_cases hy:y=A.a
 ·rw [hy,B.g.adj_comm,A.g.adj_comm]
  exact aa _
 by_cases kx:x=A.b
 ·rw [kx]
  exact bb _
 by_cases ky:y=A.b
 ·rw [ky,B.g.adj_comm,A.g.adj_comm]
  exact bb _
 rw [go (x:=x) ⟨hx,kx⟩,go (x:=y) ⟨hy,ky⟩]
 exact m.fit.edges _ ⟨hx,kx⟩ _ ⟨hy,ky⟩
end OMA.SP.Frame
namespace OMA.SP
open Classical
variable {V I:Type} [Fintype V] [Fintype I]
namespace Frame
variable {A B:Frame V} {v w:V}

private def Tri (A:Frame V):Prop :=
 ∀ S T:Set V,S⊆A.out→ T⊆A.out →
  (A.g.induce S).Connected→(A.g.induce T).Connected →
  (A.out \ (S∪T)).Nonempty
end Frame
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} {G H:SimpleGraph V} {U S T:Set V} {x y z:V}

private def Bicon (G:SimpleGraph V):=∀ x,(G.induce {u:V | u≠x}).Connected

private def part (G:SimpleGraph V) (U:Set V) (x:V):Set V :=
 {y | ∃ S⊆U,(G.induce S).Connected∧x∈S∧y∈S}

lemma part_sub:part G U x⊆U:= by
 rintro _ ⟨S,hS,_,_,hy⟩
 exact hS hy

lemma self_part (G:SimpleGraph V) (hx:x∈U):x∈part G U x :=
 ⟨{x},oneSub.mpr hx,conn_single _ _,rfl,rfl⟩

lemma part_rev (h:y∈part G U x):x∈part G U y:= by
 obtain ⟨S,hS,hc,hx,hy⟩:=h
 exact ⟨S,hS,hc,hy,hx⟩

lemma part_mono (G:SimpleGraph V) (x:V) (h:S⊆T):part G S x⊆part G T x:= by
 rintro y ⟨U,k,c,hx,hy⟩
 exact ⟨U,k.trans h,c,hx,hy⟩

lemma part_trans (h:y∈part G U x) (k:z∈part G U y):z∈part G U x:= by
 obtain ⟨S,hS,hc,hx,hy⟩:=h
 obtain ⟨T,hT,hd,hy',hz⟩:=k
 exact ⟨S∪T,unionSub hS hT,
  unionConn hc.preconnected hd.preconnected ⟨y,hy,hy'⟩,
  Or.inl hx,Or.inr hz⟩

lemma part_edge (h:y∈part G U x) (hz:z∈U) (he:G.Adj y z):z∈part G U x:= by
 obtain ⟨S,hS,hc,hx,hy⟩:=h
 exact ⟨S∪{z},unionSub hS (oneSub.mpr hz),
  SimpleGraph.connected_induce_union hc.preconnected (conn_single G z).preconnected
   hy (Set.mem_singleton z) he,Or.inl hx,Or.inr rfl⟩

lemma part_cross (h:(G.induce U).Connected) (hx:x∈U) (hy:y∈U)
  (hs:x∈S) (ht:y∉S) :
  ∃ p∈S,∃ q∈U,q∉S∧G.Adj p q:= by
 obtain ⟨w⟩:=h.preconnected ⟨x,hx⟩ ⟨y,hy⟩
 obtain ⟨p,hp,q,hq,he⟩:=PartialTwoTree.walk_crosses_set (G:=G.induce U)
  {u | u.1∈S} w hs ht
 exact ⟨p,hp,q,q.2,hq,he⟩

lemma part_exit (h:(G.induce U).Connected) (hx:x∈U) (hy:y∈U)
  (hs:x∈S) (ht:y∉part G S x) :
  ∃ z∈U,z∉S∧∃ p∈part G S x,G.Adj p z:= by
 obtain ⟨p,hp,q,hq,hns,he⟩:=part_cross h hx hy (self_part G hs) ht
 exact ⟨q,hq,fun k=>hns (part_edge hp k he),p,hp,he⟩

lemma part_conn [Finite V] (G:SimpleGraph V) (hx:x∈U) :
  (G.induce (part G U x)).Connected:= by
 let D:={S:Set V | S⊆U∧(G.induce S).Connected∧x∈S}
 obtain ⟨S,⟨hs,hc,hx'⟩,hm⟩:=Set.exists_max_image D Set.ncard (finSet _)
  ⟨{x},oneSub.mpr hx,conn_single _ _,rfl⟩
 have h:part G U x=S:= by
  refine setEq ?_ (fun y hy=>⟨S,hs,hc,hx',hy⟩)
  rintro y ⟨T,ht,hd,hxt,hyt⟩
  have hu:=unionConn hc.preconnected hd.preconnected ⟨x,hx',hxt⟩
  have he:=eqOfCard (unionL (t:=T) (s:=S))
   (hm _ ⟨unionSub hs ht,hu,Or.inl hx'⟩)
  exact he.symm▸(show y∈S∪T from Or.inr hyt)
 rw [h]
 exact hc

lemma part_image {e:V≃V} (h:OnSet G H e U) (x:V) :
  e '' part G U x=part H (e '' U) (e x):= by
 have sub {A B:SimpleGraph V} {d:V≃V} {W:Set V} (k:OnSet A B d W)
   (y z:V) (hz:z∈part A W y):d z∈part B (d '' W) (d y):= by
  obtain ⟨S,hs,hc,hy,hz⟩:=hz
  exact ⟨d '' S,Set.image_mono hs,(k.mono hs).iso.some.connected_iff.mp hc,
   imageMem _ hy,imageMem _ hz⟩
 apply setEq
 ·rintro _ ⟨z,hz,rfl⟩
  exact sub h x z hz
 ·intro z hz
  have hh:=sub h.inverse (e x) z hz
  exact ⟨e.symm z,by simpa using hh,e.apply_symm_apply _⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} {G H:SimpleGraph V} {U S T:Set V} {a b c d v x:V}
variable [Fintype V] {k:ℕ}

lemma cover_size {R:Set V} (h:∀ z,z∈S∨z∈T∨z∈R) :
  Fintype.card V≤ S.ncard+T.ncard+R.ncard:= by
 have h1:(Set.univ:Set V)⊆(S∪T)∪R:= by
  intro z _
  exact (or_assoc).mpr (h z)
 have n:=cardMono h1
 rw [Set.ncard_univ,Nat.card_eq_fintype_card] at n
 exact n.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))

private def SamePair (a b c d:V):=(a=c∧b=d)∨(a=d∧b=c)
end OMA.SP

namespace OMA.SP
open Classical
variable {V:Type} {G H:SimpleGraph V} {U S T:Set V} {x y z v:V}

private def ClosedIn (G:SimpleGraph V) (U S:Set V):Prop :=
 S⊆U∧∀ x∈S,∀ y∈U,G.Adj x y→ y∈S

lemma ClosedIn.step (h:ClosedIn G U S) (hx:x∈S):part G U x⊆S:= by
 rintro y ⟨W,hW,hc,hx',hy⟩
 by_contra n
 obtain ⟨p,hp,q,hq,nq,he⟩:=part_cross hc hx' hy hx n
 exact nq (h.2 _ hp _ (hW hq) he)

lemma part_closed (G:SimpleGraph V) (U:Set V) (x:V) :
  ClosedIn G U (part G U x) :=
 ⟨part_sub,fun _ hx _ hy he=>part_edge hx hy he⟩
end OMA.SP

namespace OMA.SP.Frame
open Classical
variable {V:Type} {A B:Frame V} {U S T:Set V} {x y z v:V}

private def Live (A:Frame V) (U:Set V):Prop :=
 ∀ x∈U,(∃ y∈part A.g U x,A.g.Adj A.a y)∧(∃ y∈part A.g U x,A.g.Adj A.b y)

lemma live_of_bicon (A:Frame V) (h:Bicon A.g) (ab:A.a≠A.b):A.Live A.out:= by
 intro x hx
 constructor
 ·have hn:A.a∉part A.g A.out x:=fun k=>(part_sub k).1 rfl
  obtain ⟨u,hu,hn,p,hp,he⟩:=part_exit (h A.b) (x:=x) (y:=A.a) hx.2 ab hx hn
  have a:u=A.a:= by by_contra m;exact hn ⟨m,hu⟩
  exact ⟨p,hp,a▸he.symm⟩
 ·have hn:A.b∉part A.g A.out x:=fun k=>(part_sub k).2 rfl
  obtain ⟨u,hu,hn,p,hp,he⟩:=part_exit (h A.a) (x:=x) (y:=A.b) hx.1 ab.symm hx hn
  have a:u=A.b:= by by_contra m;exact hn ⟨hu,m⟩
  exact ⟨p,hp,a▸he.symm⟩
end OMA.SP.Frame
namespace OMA.SP
open Classical
variable {V:Type} {G H:SimpleGraph V} {U S T:Set V} {x y z v:V}

private def pieces (G:SimpleGraph V) (U:Set V) :=
 {S:Set V | ClosedIn G U S∧(G.induce S).Connected}

lemma piece_eq (h:S∈pieces G U) (hx:x∈S):S=part G U x :=
 setEq (fun _ hy=>⟨S,h.1.1,h.2,hx,hy⟩) (h.1.step hx)

lemma part_piece [Finite V] (G:SimpleGraph V) (hx:x∈U):part G U x∈pieces G U :=
 ⟨part_closed _ _ _,part_conn _ hx⟩

lemma bij_sum {I J:Type} [Fintype I] [Fintype J] {X:Set I} {Y:Set J} {e:I→ J}
  (he:Set.BijOn e X Y) {f:I→ℚ} {g:J→ℚ}
  (h:∀ i∈X,f i=g (e i)) :
  ∑ i∈X.toFinset,f i=∑ j∈Y.toFinset,g j:= by
 apply Finset.sum_bij (fun i _=>e i)
 ·intro i hi
  exact memFin.mpr (he.1 (memFin.mp hi))
 ·intro i hi j hj
  exact he.2.1 (memFin.mp hi) (memFin.mp hj)
 ·intro j hj
  obtain ⟨i,hi,hij⟩:=he.2.2 (memFin.mp hj)
  exact ⟨i,memFin.mpr hi,hij⟩
 exact fun i hi=>h i (memFin.mp hi)
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} {G H:SimpleGraph V} {U S T:Set V} {a b c d v:V} {k:ℕ}

private def Thin (G:SimpleGraph V) (k:ℕ) (U:Set V) :=
 ∀ X⊆U,(G.induce X).Connected→ X.ncard≤ k

lemma Thin.pull {e:V≃V} (h:Thin H k (e '' U)) (he:OnSet G H e U) :
  Thin G k U:= by
 intro X hx cX
 have m:=h _ (Set.image_mono hx) ((he.mono hx).iso.some.connected_iff.mp cX)
 rw [cardImg _ e.injective] at m
 exact m

lemma Thin.push {e:V≃V} (h:Thin G k U) (he:OnSet G H e U) :
  Thin H k (e '' U):= by
 refine Thin.pull (e:=e.symm) ?_ he.inverse
 simpa using h

lemma Thin.part_le [Finite V] (h:Thin G k U) (x:V):(part G U x).ncard≤ k:= by
 by_cases hx:x∈U
 ·exact h _ part_sub (part_conn G hx)
 have e:part G U x=∅:=Set.eq_empty_iff_forall_notMem.mpr
  (fun _ hz=>hx (part_sub (part_rev hz)))
 simp [e]

lemma part_anchor (ha:a∈U) (_hy:b∈U) (h:∃ z∈part G S b,G.Adj a z)
  (s:part G S b⊆U) [Finite V]:b∈part G U a:= by
 obtain ⟨z,hz,e⟩:=h
 have hS:=part_sub (part_rev hz)
 have p:z∈part G U b:=⟨_,s,part_conn G hS,self_part _ hS,hz⟩
 exact part_rev (part_edge p ha e.symm)
end OMA.SP

namespace OMA.SP.Frame
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} {A B:Frame V} {σ:V≃V} {k r:ℕ} {v w:V}

private structure Links (A B:Frame V) (σ:V≃V):Prop where
 ca:Bicon A.g
 cb:Bicon B.g
 ab:A.a≠A.b
 cd:B.a≠B.b
 same:∃ e:V≃V,e '' A.out=B.out∧OnSet A.g B.g e A.out
 cards:∀ v,∃ e:V≃V,e v=σ v∧OnSet A.g B.g e {x | x≠v}

lemma Links.thin (l:A.Links B σ) (h:Thin A.g k A.out):Thin B.g k B.out:= by
 obtain ⟨e,eq,he⟩:=l.same
 rw [← eq]
 exact h.push he
variable [Fintype V]
end OMA.SP.Frame
namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} {G:SimpleGraph V} {U S T:Set V} {a b x y z:V}

private structure Narrow (G:SimpleGraph V) (a b:V) (S:Set V):Prop where
 closed:ClosedIn G (Away a b) S
 conn:(G.induce S).Connected
 left:∃ x∈S,G.Adj a x
 right:∃ y∈S,G.Adj b y
 minimal:∀ T⊆S,(G.induce T).Connected→(∃ x∈T,G.Adj a x) →
  (∃ y∈T,G.Adj b y)→ S⊆T

lemma Narrow.flip (h:Narrow G a b S):Narrow G b a S :=
 ⟨by rw [away_comm];exact h.closed,h.conn,h.right,h.left,fun t ht c r l=>h.minimal t ht c l r⟩

lemma conn_extend (c:(G.induce S).Connected) (h:(G.induce U).Connected)
  (s:S⊆U) (n:¬ U⊆S) :
  ∃ y∈U,y∉S∧(G.induce (S∪{y})).Connected∧∃ x∈S,G.Adj y x:= by
 obtain ⟨x,hx⟩:=conn_nonempty c
 obtain ⟨z,hz,hz'⟩:=notSub.mp n
 obtain ⟨p,hp,q,hq,f,e⟩:=part_cross h (s hx) hz hx hz'
 exact ⟨q,hq,f,SimpleGraph.connected_induce_union c.preconnected (conn_single G q).preconnected
  hp (Set.mem_singleton q) e,p,hp,e.symm⟩

lemma Narrow.coincide (h:Narrow G a b S) (hx:x∈S) (ax:G.Adj a x)
  (bx:G.Adj b x):S={x} :=
 setEq (h.minimal _ (oneSub.mpr hx) (conn_single _ _)
  ⟨x,rfl,ax⟩ ⟨x,rfl,bx⟩) (oneSub.mpr hx)

lemma Narrow.adjoin (h:Narrow G a b S) (hx:x∈S) (ax:G.Adj a x)
  (st:T⊆S) (ct:(G.induce T).Connected) (xt:∃ z∈T,G.Adj x z)
  (bt:∃ z∈T,G.Adj b z):S⊆T∪{x}:= by
 obtain ⟨z,hz,e⟩:=xt
 obtain ⟨w,hw,f⟩:=bt
 exact h.minimal _ (unionSub st (oneSub.mpr hx))
  (SimpleGraph.connected_induce_union ct.preconnected (conn_single G x).preconnected hz
   (Set.mem_singleton x) e.symm) ⟨x,Or.inr rfl,ax⟩ ⟨w,Or.inl hw,f⟩
variable [Finite V]

lemma Narrow.tail (h:Narrow G a b S) (hx:x∈S) (ax:G.Adj a x)
  (hy:y∈S) (by':G.Adj b y) (xy:x≠y) :
  (G.induce (S \ {x})).Connected∧∃ z∈S \ {x},G.Adj x z:= by
 have yt:y∈S \ {x}:=⟨hy,xy.symm⟩
 let T:=part G (S \ {x}) y
 have xt:x∉T:=fun k=>(part_sub k).2 rfl
 obtain ⟨u,hu,nu,p,hp,he⟩:=part_exit h.conn hy hx yt xt
 have ex:u=x:= by by_contra n;exact nu ⟨hu,n⟩
 have ep:G.Adj x p:= by rw [← ex];exact he.symm
 have m:=h.adjoin hx ax (part_sub.trans diffSub) (part_conn G yt)
  ⟨p,hp,ep⟩ ⟨y,self_part _ yt,by'⟩
 have eq:S \ {x}=T :=
  setEq (fun _ h=>(m h.1).resolve_right h.2) part_sub
 rw [eq]
 exact ⟨part_conn _ yt,p,hp,ep⟩

lemma Narrow.first (h:Narrow G a b S) (hx:x∈S) (ax:G.Adj a x)
  (hz:z∈S) (az:G.Adj a z):z=x:= by
 obtain ⟨y,hy,by'⟩:=h.right
 by_cases xy:x=y
 ·subst y
  rw [h.coincide hx ax by'] at hz
  exact hz
 have ct:=(h.tail hx ax hy by' xy).1
 by_contra ne
 have sub:=h.minimal _ diffSub ct ⟨z,⟨hz,ne⟩,az⟩ ⟨y,⟨hy,Ne.symm xy⟩,by'⟩
 exact (sub hx).2 rfl

lemma Narrow.peel (h:Narrow G a b S) (hx:x∈S) (ax:G.Adj a x)
  (hy:y∈S) (by':G.Adj b y) (xy:x≠y):Narrow G x b (S \ {x}):= by
 obtain ⟨c,e⟩:=h.tail hx ax hy by' xy
 refine ⟨⟨fun _ ht=>⟨ht.2,(h.closed.1 ht.1).2⟩,?_⟩,c,e,⟨y,⟨hy,xy.symm⟩,by'⟩,?_⟩
 ·intro p hp q hq pq
  have qa:q≠a:= by
   rintro rfl
   exact hp.2 (h.first hx ax hp.1 pq.symm)
  exact ⟨h.closed.2 _ hp.1 _ ⟨qa,hq.2⟩ pq,hq.1⟩
 ·intro T ht ct xt bt z hz
  have m:=h.adjoin hx ax (ht.trans diffSub) ct xt bt
  exact (m hz.1).resolve_right hz.2

lemma Narrow.first_deg (h:Narrow G a b S) (hx:x∈S) (ax:G.Adj a x) :
  (G.neighborSet x).ncard≤2:= by
 obtain ⟨y,hy,by'⟩:=h.right
 obtain ⟨z,f⟩:∃ z,G.neighborSet x⊆({a,z}:Set V):= by
  by_cases xy:x=y
  ·subst y
   refine ⟨b,fun p hp=>?_⟩
   by_cases pa:p=a
   ·exact Or.inl pa
   right
   by_contra n
   have ps:=h.closed.2 _ hx p ⟨pa,n⟩ hp
   rw [h.coincide hx ax by'] at ps
   exact (G.ne_of_adj hp).symm ps
  have m:=h.peel hx ax hy by' xy
  obtain ⟨z,hz,xz⟩:=m.left
  refine ⟨z,fun p hp=>?_⟩
  by_cases pa:p=a
  ·exact Or.inl pa
  have pb:p≠b:= by
   rintro rfl
   exact xy (h.flip.first hy by' hx (show G.Adj x p from hp).symm)
  have ps:=h.closed.2 _ hx p ⟨pa,pb⟩ hp
  exact Or.inr (m.first hz xz ⟨ps,(G.ne_of_adj hp).symm⟩ hp)
 apply (cardMono f).trans
 by_cases e:a=z
 ·simp [e]
 exact (cardTwo e).le

lemma narrow_degrees (G:SimpleGraph V) :
  ∀ (S:Set V) (a b:V),Narrow G a b S→∀ x∈S,(G.neighborSet x).ncard≤2:= by
 intro S
 induction S using WellFounded.induction (measure (fun S:Set V=>S.ncard)).wf with
 | h S ih =>
  intro a b h z hz
  obtain ⟨x,hx,ax⟩:=h.left
  obtain ⟨y,hy,by'⟩:=h.right
  by_cases zx:z=x
  ·subst z
   exact h.first_deg hx ax
  by_cases xy:x=y
  ·subst y
   rw [h.coincide hx ax by'] at hz
   exact (zx hz).elim
  have lt:S \ {x} ⊂ S:=⟨diffSub,fun i=>(i hx).2 rfl⟩
  exact ih _ (cardLt lt) _ _ (h.peel hx ax hy by' xy) _ ⟨hz,zx⟩

private def NearHigh (G:SimpleGraph V):Prop :=
 ∀ x,∃ y,G.Adj x y∧3≤(G.neighborSet y).ncard

lemma Narrow.ends (h:Narrow G a b S) (high:NearHigh G)
  (hx:x∈S) (ax:G.Adj a x) (hy:y∈S) (by':G.Adj b y):S={x,y}:= by
 refine setEq ?_ (insSub hx (oneSub.mpr hy))
 intro z hz
 obtain ⟨w,zw,d⟩:=high z
 by_cases wa:w=a
 ·subst w
  exact Or.inl (h.first hx ax hz zw.symm)
 by_cases wb:w=b
 ·subst w
  exact Or.inr (h.flip.first hy by' hz zw.symm)
 have:=narrow_degrees G _ _ _ h w (h.closed.2 _ hz _ ⟨wa,wb⟩ zw)
 omega
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} {G H:SimpleGraph V} {U S T:Set V} {a b x y z v:V}

lemma iso_of_subset [Fintype V] (hV:3≤ Fintype.card V) (hd:SameDeck G H)
  {e:V≃V} (h:∀ x y,G.Adj x y→ H.Adj (e x) (e y)) :
  Nonempty (G ≃g H):= by
 obtain ⟨σ,k⟩:=hd
 have hf (x:V):e '' G.neighborSet x⊆H.neighborSet (e x):= by
  rintro _ ⟨y,hy,rfl⟩
  exact h x y hy
 have hle (x:V):(G.neighborSet x).ncard≤(H.neighborSet (e x)).ncard:= by
  have m:=cardMono (hf x)
  rw [cardImg _ e.injective] at m
  exact m
 have hall (x:V):e '' G.neighborSet x=H.neighborSet (e x):= by
  apply eqOfCard (hf x)
  rw [cardImg _ e.injective]
  by_contra! lt
  have a:=Finset.sum_lt_sum (s:=Finset.univ) (fun x _=>hle x) ⟨x,Finset.mem_univ _,lt⟩
  rw [e.sum_comp (fun x=>(H.neighborSet x).ncard),sum_deg,sum_deg,edges_eq hV σ k] at a
  exact (lt_irrefl _ a)
 refine ⟨⟨e,?_⟩⟩
 intro x y
 refine ⟨fun a=>?_,h x y⟩
 have hy:e y∈H.neighborSet (e x):=a
 rw [← hall] at hy
 exact show y∈G.neighborSet x by simpa using hy
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {σ:V≃V}
 {A B:Frame V} {a b:V} {k:ℕ}

omit [Fintype V] in
lemma SameDeck_reverse (hd:SameDeck G H):SameDeck H G:= by
 obtain ⟨σ,cards⟩:=hd
 refine ⟨σ.symm,fun v=>?_⟩
 have m:=cards (σ.symm v)
 rw [σ.apply_symm_apply] at m
 exact ⟨m.some.symm⟩

lemma min_transfer (hV:3≤ Fintype.card V) (hd:SameDeck G H)
  (mind:∀ v,2≤(G.neighborSet v).ncard) :
  ∀ v,2≤(H.neighborSet v).ncard:= by
 obtain ⟨σ,cards⟩:=hd
 intro v
 obtain ⟨x,rfl⟩:=σ.surjective v
 rw [← deg_eq hV σ cards]
 exact mind x
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} {G:SimpleGraph V} {P U A B C D S T:Set V} {x y z r:V}

private def Touch (G:SimpleGraph V) (x:V) (S:Set V):=∃ y∈S,G.Adj x y

private def Meet (G:SimpleGraph V) (S T:Set V):=∃ x∈S,Touch G x T

lemma Meet.symm (h:Meet G S T):Meet G T S:= by
 obtain ⟨x,hx,y,hy,e⟩:=h
 exact ⟨y,hy,x,hx,e.symm⟩

lemma Meet.mono (h:Meet G A B) (l:A⊆S) (k:B⊆T):Meet G S T:= by
 obtain ⟨x,hx,y,hy,e⟩:=h
 exact ⟨x,l hx,y,k hy,e⟩

lemma Meet.join (h:Meet G S T) (s:(G.induce S).Connected) (t:(G.induce T).Connected) :
  (G.induce (S∪T)).Connected:= by
 obtain ⟨x,hx,y,hy,e⟩:=h
 exact SimpleGraph.connected_induce_union s.preconnected t.preconnected hx hy e

lemma Touch.meet (h:Touch G x S):Meet G {x} S:=⟨x,rfl,h⟩

lemma Touch.mono (h:Touch G x S) (s:S⊆T):Touch G x T:= by
 obtain ⟨y,hy,e⟩:=h
 exact ⟨y,s hy,e⟩

lemma Touch.image {e:V≃V} {H:SimpleGraph V} (h:Touch G x S) (s:S⊆U)
  (m:OnSet G H e U) (hx:x∈U):Touch H (e x) (e '' S):= by
 obtain ⟨y,hy,a⟩:=h
 exact ⟨e y,imageMem _ hy,(m _ hx _ (s hy)).mpr a⟩

lemma four_sets (ca:(G.induce A).Connected) (cb:(G.induce B).Connected)
  (cc:(G.induce C).Connected) (cd:(G.induce D).Connected)
  (ab:Disjoint A B) (ac:Disjoint A C) (ad:Disjoint A D)
  (bc:Disjoint B C) (bd:Disjoint B D) (cD:Disjoint C D)
  (fab:Meet G A B) (fac:Meet G A C) (fad:Meet G A D)
  (fbc:Meet G B C) (fbd:Meet G B D) (fcd:Meet G C D):HasK4Minor G:= by
 let F:Fin 4→ Set V:=![A,B,C,D]
 have h:∀ i,(G.induce (F i)).Connected:= by
  intro i
  fin_cases i
  ·exact ca
  ·exact cb
  ·exact cc
  ·exact cd
 refine ⟨F,fun i=>conn_nonempty (h i),?_,h,?_⟩
 ·intro i j ij
  fin_cases i <;> fin_cases j <;> try contradiction
  ·exact ab
  ·exact ac
  ·exact ad
  ·exact ab.symm
  ·exact bc
  ·exact bd
  ·exact ac.symm
  ·exact bc.symm
  ·exact cD
  ·exact ad.symm
  ·exact bd.symm
  ·exact cD.symm
 ·intro i j ij
  fin_cases i <;> fin_cases j <;> try contradiction
  ·exact fab
  ·exact fac
  ·exact fad
  ·exact fab.symm
  ·exact fbc
  ·exact fbd
  ·exact fac.symm
  ·exact fbc.symm
  ·exact fcd
  ·exact fad.symm
  ·exact fbd.symm
  ·exact fcd.symm

private structure Arm (G:SimpleGraph V) (P U:Set V) (r:V) (S:Set V):Prop where
 sub:S⊆U \ {r}
 conn:(G.induce S).Connected
 base:Meet G P S
 tip:Touch G r S

lemma Arm.enlarge (a:Arm G P U r S) (s:S⊆T) (t:T⊆U \ {r})
  (c:(G.induce T).Connected):Arm G P U r T :=
 ⟨t,c,a.base.mono subRefl s,a.tip.mono s⟩

lemma apex_minor (cp:(G.induce P).Connected) (d:Disjoint P U) (hr:r∈U)
  (e:Touch G r P) (a:Arm G P U r A) (b:Arm G P U r B)
  (ab:Disjoint A B) (h:Meet G A B):HasK4Minor G :=
 four_sets cp (conn_single _ r) a.conn b.conn
  (d.mono_right (oneSub.mpr hr))
  (d.mono_right (a.sub.trans diffSub)) (d.mono_right (b.sub.trans diffSub))
  (Set.disjoint_singleton_left.mpr (fun k=>(a.sub k).2 rfl))
  (Set.disjoint_singleton_left.mpr (fun k=>(b.sub k).2 rfl))
  ab e.meet.symm a.base b.base a.tip.meet b.tip.meet h

lemma triple_minor (cp:(G.induce P).Connected) (d:Disjoint P U) (hr:r∈U)
  (a:Arm G P U r A) (b:Arm G P U r B) (c:Arm G P U r C)
  (ab:Disjoint A B) (ac:Disjoint A C) (bc:Disjoint B C)
  (h:Meet G A B):HasK4Minor G:= by
 have pr:Disjoint (P∪C) {r}:=Set.disjoint_singleton_right.mpr (by
  rintro (p | p)
  ·exact disjL.mp d p hr
  ·exact (c.sub p).2 rfl)
 have pa:=d.mono_right (a.sub.trans diffSub)
 have pb:=d.mono_right (b.sub.trans diffSub)
 exact four_sets (c.base.join cp c.conn) (conn_single _ r) a.conn b.conn pr
  (Disjoint.union_left pa ac.symm) (Disjoint.union_left pb bc.symm)
  (Set.disjoint_singleton_left.mpr (fun k=>(a.sub k).2 rfl))
  (Set.disjoint_singleton_left.mpr (fun k=>(b.sub k).2 rfl))
  ab (c.tip.meet.symm.mono unionR subRefl)
  (a.base.mono unionL subRefl)
  (b.base.mono unionL subRefl) a.tip.meet b.tip.meet h

lemma component_in (c:(G.induce S).Connected) (s:S⊆U) (hx:x∈S):S⊆part G U x :=
 fun _ hy=>⟨S,s,c,hx,hy⟩

lemma parts_disjoint (h:y∉part G U x):Disjoint (part G U x) (part G U y) :=
 disjL.mpr (fun _ hx hy=>h (part_trans hx (part_rev hy)))

lemma part_contacts (c:(G.induce U).Connected) (hr:r∈U)
  (hx:x∈U) (ne:x≠r):Touch G r (part G (U \ {r}) x):= by
 have n:r∉part G (U \ {r}) x:=fun k=>(part_sub k).2 rfl
 obtain ⟨q,hq,k,p,hp,e⟩:=part_exit (S:=U \ {r}) c hx hr ⟨hx,ne⟩ n
 have qr:q=r:= by by_contra h;exact k ⟨hq,h⟩
 exact ⟨p,hp,qr▸e.symm⟩

lemma intersect_or_hit (h:y∈part G U x) (_s:S⊆U) (hx:x∈S) (hy:y∉S) :
  Meet G S (U \ S):= by
 obtain ⟨W,w,c,u,v⟩:=h
 obtain ⟨p,hp,q,hq,k,e⟩:=part_cross c u v hx hy
 exact ⟨p,hp,q,⟨w hq,k⟩,e⟩
variable [Finite V]

lemma two_apart (free:¬ HasK4Minor G) (cp:(G.induce P).Connected) (d:Disjoint P U)
  (hr:r∈U) (e:Touch G r P) (a:Arm G P U r A) (b:Arm G P U r B)
  (ab:Disjoint A B) (hx:x∈A) (hy:y∈B):y∉part G (U \ {r}) x:= by
 intro h
 let W:=(U \ {r}) \ B
 have asub:A⊆W:=fun _ j=>⟨a.sub j,disjL.mp ab j⟩
 let R:=part G W x
 have n:y∉R:=fun k=>(part_sub k).2 hy
 obtain ⟨p,hp,q,⟨hq,f⟩,g⟩ :=
  intersect_or_hit h (show R⊆U \ {r} from part_sub.trans diffSub)
   (self_part _ (asub hx)) n
 have qb:q∈B:= by
  by_contra k
  exact f (part_edge hp ⟨hq,k⟩ g)
 exact free (apex_minor cp d hr e
  (a.enlarge (component_in a.conn asub hx) (part_sub.trans diffSub)
   (part_conn G (asub hx))) b (disjL.mpr (fun _ h=>(part_sub h).2))
   ⟨p,hp,q,qb,g⟩)

lemma three_apart (free:¬ HasK4Minor G) (cp:(G.induce P).Connected) (d:Disjoint P U)
  (hr:r∈U) (a:Arm G P U r A) (b:Arm G P U r B) (c:Arm G P U r C)
  (ab:Disjoint A B) (ac:Disjoint A C) (bc:Disjoint B C)
  (hx:x∈A) (hy:y∈B):y∉part G (U \ {r}) x:= by
 intro h
 let W:=(U \ {r}) \ (B∪C)
 have asub:A⊆W:=fun _ j=>⟨a.sub j,fun m =>
  m.elim (disjL.mp ab j) (disjL.mp ac j)⟩
 let R:=part G W x
 have n:y∉R:=fun k=>(part_sub k).2 (Or.inl hy)
 obtain ⟨p,hp,q,⟨hq,f⟩,g⟩ :=
  intersect_or_hit h (show R⊆U \ {r} from part_sub.trans diffSub)
   (self_part _ (asub hx)) n
 have qb:q∈B∪C:= by
  by_contra k
  exact f (part_edge hp ⟨hq,k⟩ g)
 have a':Arm G P U r R:=a.enlarge (component_in a.conn asub hx)
  (part_sub.trans diffSub) (part_conn G (asub hx))
 have rb:Disjoint R B:=disjL.mpr
  (fun _ i j=>(part_sub i).2 (Or.inl j))
 have rc:Disjoint R C:=disjL.mpr
  (fun _ i j=>(part_sub i).2 (Or.inr j))
 rcases qb with q' | q'
 ·exact free (triple_minor cp d hr a' b c rb rc bc ⟨p,hp,q,q',g⟩)
 ·exact free (triple_minor cp d hr a' c b rc rb bc.symm ⟨p,hp,q,q',g⟩)

lemma minimal_pair (c:(G.induce U).Connected) (hx:x∈U) (hy:y∈U) :
  ∃ S⊆U,(G.induce S).Connected∧x∈S∧y∈S ∧
   ∀ r∈S,y∉part G (S \ {r}) x:= by
 let F:={S:Set V | S⊆U∧(G.induce S).Connected∧x∈S∧y∈S}
 obtain ⟨S,⟨su,cs,xs,ys⟩,mn⟩:=Set.exists_min_image F Set.ncard (finSet _)
  ⟨U,subRefl,c,hx,hy⟩
 refine ⟨S,su,cs,xs,ys,?_⟩
 rintro r hr ⟨T,t,ct,xt,yt⟩
 have lt:T ⊂ S:=⟨t.trans diffSub,fun k=>(t (k hr)).2 rfl⟩
 exact (cardLt lt).not_ge (mn T ⟨lt.1.trans su,ct,xt,yt⟩)

lemma arm_side (hs:S⊆U) (cs:(G.induce S).Connected) (hr:r∈S)
  (hx:x∈S) (ex:Touch G x P) (xr:x≠r) :
  Arm G P U r (part G (S \ {r}) x) :=
 ⟨part_sub.trans (Set.sdiff_subset_sdiff hs subRefl),
  part_conn _ ⟨hx,xr⟩,
  ex.meet.symm.mono subRefl (oneSub.mpr (self_part _ ⟨hx,xr⟩)),
  part_contacts cs hr hx xr⟩

theorem tripod (free:¬ HasK4Minor G) (cp:(G.induce P).Connected) (d:Disjoint P U)
  (cu:(G.induce U).Connected) (hx:x∈U) (_hy:y∈U) (hz:z∈U)
  (xy:x≠y) (_xz:x≠z) (_yz:y≠z)
  (ex:Touch G x P) (ey:Touch G y P) (ez:Touch G z P) :
  ∃ r∈U,y∉part G (U \ {r}) x∧z∉part G (U \ {r}) x ∧
   z∉part G (U \ {r}) y:= by
 by_cases m:y∈part G (U \ {z}) x
 case neg=>exact ⟨z,hz,m,fun k=>(part_sub k).2 rfl,fun k=>(part_sub k).2 rfl⟩
 obtain ⟨W,t,c,hx',hy'⟩:=m
 obtain ⟨S,s,cs,xs,ys,mn⟩:=minimal_pair c hx' hy'
 have su:S⊆U:=s.trans (t.trans diffSub)
 have zu:z∈U \ S:=⟨hz,fun h=>(t (s h)).2 rfl⟩
 let Z:=part G (U \ S) z
 have nz:x∉Z:=fun h=>(part_sub h).2 xs
 obtain ⟨r,hr,k,p,hp,a⟩:=part_exit cu hz hx zu nz
 have rs:r∈S:= by by_contra j;exact k ⟨hr,j⟩
 have rz:Disjoint S Z:=disjL.mpr (fun _ i j=>(part_sub j).2 i)
 have zZ:=self_part G zu
 have az:Arm G P U r Z :=
  ⟨fun w j=>⟨(part_sub j).1,fun e=>(part_sub j).2 (by rw [show w=r from e];exact rs)⟩,
   part_conn _ zu,ez.meet.symm.mono subRefl (oneSub.mpr zZ),
   p,hp,a.symm⟩
 have dx:Disjoint (part G (S \ {r}) x) Z:=rz.mono_left (part_sub.trans diffSub)
 have dy:Disjoint (part G (S \ {r}) y) Z:=rz.mono_left (part_sub.trans diffSub)
 refine ⟨r,hr,?_⟩
 by_cases xr:x=r
 ·subst r
  have ay:=arm_side su cs rs ys ey xy.symm
  exact ⟨fun i=>(part_sub (part_rev i)).2 rfl,fun i=>(part_sub (part_rev i)).2 rfl,
   two_apart free cp d hr ex ay az dy (self_part _ ⟨ys,xy.symm⟩) zZ⟩
 have ax:=arm_side su cs rs xs ex xr
 have xX:=self_part G (show x∈S \ {r} from ⟨xs,xr⟩)
 by_cases yr:y=r
 ·subst r
  exact ⟨fun i=>(part_sub i).2 rfl,two_apart free cp d hr ey ax az dx xX zZ,
   fun i=>(part_sub (part_rev i)).2 rfl⟩
 have ay:=arm_side su cs rs ys ey yr
 have yY:=self_part G (show y∈S \ {r} from ⟨ys,yr⟩)
 have dd:=parts_disjoint (mn r rs)
 exact ⟨three_apart free cp d hr ax ay az dd dx dy xX yY,
  three_apart free cp d hr ax az ay dx dd dy.symm xX zZ,
  three_apart free cp d hr ay az ax dy dd.symm dx.symm yY zZ⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} {G H:SimpleGraph V} {A B C U W X Y:Set V} {x y z a b:V}

private def Solid (G:SimpleGraph V) (U:Set V):Prop :=
 (G.induce U).Connected∧∀ r,(G.induce (U \ {r})).Connected

lemma Solid.image {e:V≃V} (h:Solid G U) (k:OnSet G H e U) :
  Solid H (e '' U):= by
 refine ⟨k.iso.some.connected_iff.mp h.1,?_⟩
 intro r
 obtain ⟨s,rfl⟩:=e.surjective r
 have m:=(k.mono (diffSub (t:=({s}:Set V)))).iso.some.connected_iff.mp (h.2 s)
 rw [imgDiff e.injective,imgOne] at m
 exact m

lemma Solid.exists_other (h:Solid G U) (x:V):∃ y∈U,y≠x:= by
 obtain ⟨y,hy⟩:=conn_nonempty (h.2 x)
 exact ⟨y,hy.1,hy.2⟩

lemma connected_of_part [Finite V] (hx:x∈U) (h:U⊆part G U x) :
  (G.induce U).Connected:= by
 have e:=setEq part_sub h
 exact e▸part_conn G hx

lemma Solid.apex [Finite V] (free:¬ HasK4Minor G)
  (s:Solid G U) (c:(G.induce A).Connected) (d:Disjoint A U)
  (hx:x∈U) (hy:y∈U) (hz:z∈U)
  (xy:x≠y) (tx:Touch G x A) (ty:Touch G y A) (tz:Touch G z A) :
  z=x∨z=y:= by
 by_contra! n
 obtain ⟨r,_,f,g,k⟩:=tripod free c d s.1 hx hy hz xy n.1.symm n.2.symm tx ty tz
 have t {p q:V} (hp:p∈U) (hq:q∈U) (a:p≠r) (b:q≠r) :
   q∈part G (U \ {r}) p:=⟨_,subRefl,s.2 r,⟨hp,a⟩,⟨hq,b⟩⟩
 by_cases e:x=r
 ·subst r
  exact k (t hy hz xy.symm n.1)
 by_cases i:y=r
 ·subst r
  exact g (t hx hz e n.2)
 exact f (t hx hy e i)

private structure Boundary (G:SimpleGraph V) (X:Set V) (a b:V):Prop where
 ne:a≠b
 sub:X⊆Away a b
 left:Touch G a X
 right:Touch G b X
 ends:∀ z∉X,Touch G z X→ z=a∨z=b

lemma Boundary.flip (h:Boundary G X a b):Boundary G X b a :=
 ⟨h.ne.symm,fun _ k=>⟨(h.sub k).2,(h.sub k).1⟩,h.right,h.left,
  fun _ n k=>(h.ends _ n k).symm⟩

lemma Boundary.closed (h:Boundary G X a b):ClosedIn G (Away a b) X:= by
 refine ⟨h.sub,fun p hp q hq e=>?_⟩
 by_contra n
 exact (h.ends q n ⟨p,hp,e.symm⟩).elim hq.1 hq.2

lemma Boundary.na (h:Boundary G X a b):a∉X:=fun p=>(h.sub p).1 rfl

lemma Boundary.nb (h:Boundary G X a b):b∉X:=fun p=>(h.sub p).2 rfl

lemma exterior_boundary [Finite V] (free:¬ HasK4Minor G) (conn:Bicon G)
  (s:Solid G U) (p:X∈pieces G Uᶜ) :
  ∃ a∈U,∃ b∈U,Boundary G X a b:= by
 obtain ⟨x,hx⟩:=conn_nonempty p.2
 have outside (z:V) (n:z∉X) (t:Touch G z X):z∈U:= by
  obtain ⟨y,hy,e⟩:=t
  by_contra m
  exact n (p.1.2 _ hy _ m e.symm)
 have step (z:V) (hz:z∈U):∃ y∈U,y≠z∧Touch G y X:= by
  obtain ⟨w,hw,m⟩:=s.exists_other z
  have nx:x≠z:=fun e=>p.1.1 hx (e.symm▸hz)
  have nw:w∉X:=fun k=>p.1.1 k hw
  obtain ⟨i,hi,j,hj,nj,e⟩:=part_cross (conn z) (x:=x) (y:=w) nx m hx nw
  have t:Touch G j X:=⟨i,hi,e.symm⟩
  exact ⟨j,outside _ nj t,hj,t⟩
 obtain ⟨u,hu⟩:=conn_nonempty s.1
 obtain ⟨a,ha,_,ta⟩:=step u hu
 obtain ⟨b,hb,ne,tb⟩:=step a ha
 have d:Disjoint X U:=disjL.mpr (fun _ i=>p.1.1 i)
 refine ⟨a,ha,b,hb,ne.symm,?_,ta,tb,?_⟩
 ·intro z hz
  exact ⟨fun e=>p.1.1 hz (e.symm▸ha),fun e=>p.1.1 hz (e.symm▸hb)⟩
 ·exact fun z n t=>s.apex free p.2 d ha hb (outside z n t) ne.symm ta tb t
variable [Fintype V]

private def Large (G:SimpleGraph V) (U:Set V) :=
 Solid G U∧Fintype.card V+1<2 * U.ncard

private def core (G:SimpleGraph V):Set V:={x | ∀ U,Large G U→ x∈U}

lemma Large.card_inter (s:Large G U) (t:Large G W):2≤(U∩W).ncard:= by
 have h:=Set.ncard_union_add_ncard_inter U W
 have n:=cardMono (Set.subset_univ (U∪W))
 rw [Set.ncard_univ,Nat.card_eq_fintype_card] at n
 have:=s.2
 have:=t.2
 omega

lemma Large.sub (s:Large G U):core G⊆U:=fun _ h=>h U s

lemma Large.image {e:V≃V} (s:Large G U) (m:OnSet G H e U) :
  Large H (e '' U):= by
 refine ⟨s.1.image m,?_⟩
 rw [cardImg _ e.injective]
 exact s.2

lemma outside_card {e:V≃V} (h:OnSet G H e {z | z≠x}) (n:x∉core G) :
  e x∉core H:= by
 change ¬ ∀ U,Large G U→ x∈U at n
 push Not at n
 obtain ⟨U,l,nx⟩:=n
 have s:U⊆{z | z≠x}:=fun _ hz i=>nx (i▸hz)
 intro k
 have t:=(l.image (h.mono s)).sub k
 exact nx (by simpa using t)

lemma core_match {e:V≃V} (h:OnSet G H e {z | z≠x}) :
  x∈core G↔e x∈core H:= by
 have m:OnSet H G e.symm {z | z≠e x}:= by
  apply h.inverse.mono
  intro y hy
  exact ⟨e.symm y,fun q=>hy (e.symm_apply_eq.mp q),e.apply_symm_apply _⟩
 constructor
 ·intro k
  by_contra n
  exact outside_card m n (by simpa using k)
 ·exact fun k=>by by_contra n;exact outside_card h n k

lemma core_size (hd:SameDeck G H):(core G).ncard=(core H).ncard:= by
 obtain ⟨σ,cards⟩:=hd
 have f (x:V):x∈core G↔σ x∈core H:= by
  obtain ⟨e,he,h⟩:=extendCard (cards x)
  rw [← he]
  exact core_match h
 have eq:σ '' core G=core H:= by
  ext y
  obtain ⟨x,rfl⟩:=σ.surjective y
  simpa using f x
 rw [← eq,cardImg _ σ.injective]

private def Wing (G:SimpleGraph V) (X:Set V):=∃ U,Large G U∧X∈pieces G Uᶜ

lemma outside_wing (nx:x∉core G):∃ X,Wing G X∧x∈X:= by
 have h:¬ ∀ U,Large G U→ x∈U:=nx
 push Not at h
 obtain ⟨U,c,i⟩:=h
 exact ⟨part G Uᶜ x,⟨U,c,part_piece _ i⟩,self_part _ i⟩

lemma Wing.sub (h:Wing G X):X⊆(core G)ᶜ:= by
 obtain ⟨_,k,m⟩:=h
 exact fun _ i j=>m.1.1 i (k.sub j)

lemma Wing.size (h:Wing G X):2 * X.ncard+2≤ Fintype.card V:= by
 obtain ⟨U,c,h⟩:=h
 have k:=cardMono h.1.1
 have t:=Set.ncard_add_ncard_compl U
 rw [Nat.card_eq_fintype_card] at t
 have:=c.2
 omega

lemma Wing.absorb (h:Wing G X) (f:Boundary G X a b)
  (s:Large G W) (na:a∉W):X⊆Wᶜ:= by
 obtain ⟨U,t,p⟩:=h
 have m:¬ U∩W⊆{b}:= by
  intro c
  have k:=cardMono c
  have n:=t.card_inter s
  rw [cardOne] at k
  omega
 obtain ⟨y,⟨yu,yw⟩,yb⟩:=notSub.mp m
 intro x hx xw
 have hw:x∈W \ {b}:=⟨xw,(f.sub hx).2⟩
 have yn:y∉X:=fun k=>p.1.1 k yu
 obtain ⟨i,hi,j,hj,n,e⟩:=part_cross (s.1.2 b) hw ⟨yw,yb⟩ hx yn
 rcases f.ends j n ⟨i,hi,e.symm⟩ with eq | eq
 ·exact na (eq▸hj.1)
 ·exact hj.2 eq

lemma max_wing (free:¬ HasK4Minor G) (conn:Bicon G) (nx:x∉core G) :
  Wing G (part G (core G)ᶜ x)∧∃ a∈core G,∃ b∈core G,
   Boundary G (part G (core G)ᶜ x) a b:= by
 obtain ⟨T,t,i⟩:=outside_wing nx
 let F:={X | Wing G X∧x∈X}
 obtain ⟨X,⟨w,hx⟩,max⟩:=Set.exists_max_image F Set.ncard (finSet _) ⟨T,t,i⟩
 obtain ⟨U,l,p⟩:=w
 have w:Wing G X:=⟨U,l,p⟩
 obtain ⟨a,_,b,_,h⟩:=exterior_boundary free conn l.1 p
 have bound {a b:V} (f:Boundary G X a b):a∈core G:= by
  intro W g
  by_contra n
  have sx:=w.absorb f g n
  have sub:=component_in p.2 sx hx
  have c:Wing G (part G Wᶜ x):=⟨W,g,part_piece G (sx hx)⟩
  obtain ⟨u,hu,e⟩:=f.left
  have k:a∈part G Wᶜ x:=part_edge (sub hu) n e.symm
  have lt:X ⊂ part G Wᶜ x:=⟨sub,fun i=>f.na (i k)⟩
  exact (cardLt lt).not_ge (max _ ⟨c,sub hx⟩)
 have ha:=bound h
 have hb:=bound h.flip
 have cl:ClosedIn G (core G)ᶜ X :=
  ⟨w.sub,fun i hi j hj e=>h.closed.2 i hi j
   ⟨fun u=>hj (u.symm▸ha),fun u=>hj (u.symm▸hb)⟩ e⟩
 have eq:=piece_eq (show X∈pieces G (core G)ᶜ from ⟨cl,p.2⟩) hx
 rw [← eq]
 exact ⟨w,a,ha,b,hb,h⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} {G:SimpleGraph V} {U X Y:Set V} {a b c x y z v:V}

private def Strong (G:SimpleGraph V) (a b:V):Prop:=G.Adj a b∨(Frame.mk G a b).Tri

lemma three_of_parts (hx:x∈Away a b) (hy:y∈Away a b) (hz:z∈Away a b)
  (xy:y∉part G (Away a b) x) (xz:z∉part G (Away a b) x)
  (yz:z∉part G (Away a b) y):(Frame.mk G a b).Tri:= by
 intro S T hs ht cs ct
 by_contra n
 have f (i:V) (hi:i∈Away a b):i∈S∪T:= by
  by_contra k
  exact n ⟨i,hi,k⟩
 rcases f x hx with s | t
 ·rcases f y hy with s' | t'
  ·exact xy ⟨_,hs,cs,s,s'⟩
  rcases f z hz with u | u
  ·exact xz ⟨_,hs,cs,s,u⟩
  exact yz ⟨_,ht,ct,t',u⟩
 ·rcases f y hy with s' | t'
  ·rcases f z hz with u | u
   ·exact yz ⟨_,hs,cs,s',u⟩
   exact xz ⟨_,ht,ct,t,u⟩
  exact xy ⟨_,ht,ct,t,t'⟩

lemma pair_not_in (h:X⊆Away a b):a∉X∧b∉X :=
 ⟨fun k=>(h k).1 rfl,fun k=>(h k).2 rfl⟩

lemma ClosedIn.boundary (h:ClosedIn G (Away a b) X)
  (hx:x∈X) (hy:y∉X) (e:G.Adj x y) :
  y=a∨y=b:= by
 by_contra! n
 exact hy (h.2 x hx y n e)
variable [Finite V]

lemma join_poles (c:Bicon G) (ab:a≠b) (hs:X∈pieces G (Away a b))
  (s:Strong G a b) (hv:v∈Away a b) :
  b∈part G (Xᶜ \ {v}) a:= by
 have aa:a∈Xᶜ \ {v}:=⟨(pair_not_in hs.1.1).1,hv.1.symm⟩
 have bb:b∈Xᶜ \ {v}:=⟨(pair_not_in hs.1.1).2,hv.2.symm⟩
 rcases s with e | t
 ·exact part_edge (self_part _ aa) bb e
 obtain ⟨z,hz,zn⟩:=t X (part G (Away a b) v) hs.1.1 part_sub hs.2 (part_conn _ hv)
 have sub:part G (Away a b) z⊆Xᶜ \ {v}:= by
  intro w hw
  exact ⟨fun k=>zn (Or.inl (hs.1.step k (part_rev hw))),
   fun i=>zn (Or.inr (part_rev (show v∈part G (Away a b) z by
    rw [← (show w=v from i)];exact hw)))⟩
 have l:=Frame.live_of_bicon ⟨G,a,b⟩ c ab z hz
 have ht:=sub (self_part G hz)
 exact part_trans (part_anchor aa ht l.1 sub) (part_rev (part_anchor bb ht l.2 sub))

lemma cut_closed_conn (c:Bicon G) (h:ClosedIn G (Away a b) X)
  {r:V} (hr:r∈Xᶜ \ {v}) (m:∀ p,p=a∨p=b→ p≠v →
   p∈part G (Xᶜ \ {v}) r):(G.induce (Xᶜ \ {v})).Connected:= by
 apply connected_of_part hr
 intro z hz
 by_contra nz
 have hn:r∉part G (Xᶜ \ {v}) z:=fun k=>nz (part_rev k)
 obtain ⟨q,hq,nq,p,hp,e⟩:=part_exit (c v) (x:=z) (y:=r) hz.2 hr.2 hz hn
 have qX:q∈X:= by by_contra f;exact nq ⟨f,hq⟩
 have pX:p∉X:=(part_sub hp).1
 have k:=m p (h.boundary qX pX e.symm) (part_sub hp).2
 exact nz (part_trans k (part_rev hp))

lemma Strong.solid_compl (s:Strong G a b) (c:Bicon G) (ab:a≠b)
  (p:X∈pieces G (Away a b)):Solid G Xᶜ:= by
 obtain ⟨na,nb⟩:=pair_not_in p.1.1
 have all (v:V):(G.induce (Xᶜ \ {v})).Connected:= by
  by_cases va:v=a
  ·subst v
   have hb:b∈Xᶜ \ {a}:=⟨nb,ab.symm⟩
   apply cut_closed_conn c p.1 hb
   rintro i (rfl | rfl) ne
   ·contradiction
   ·exact self_part _ hb
  have ha:a∈Xᶜ \ {v}:=⟨na,Ne.symm va⟩
  apply cut_closed_conn c p.1 ha
  rintro i (rfl | rfl) ne
  ·exact self_part _ ha
  ·exact join_poles c ab p s ⟨va,ne.symm⟩
 refine ⟨?_,all⟩
 obtain ⟨z,hz⟩:=conn_nonempty p.2
 have n:z∉Xᶜ:=fun k=>k hz
 have e:Xᶜ \ {z}=Xᶜ:=eraseEq n
 have k:=all z
 rw [e] at k
 exact k
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G:SimpleGraph V} {U X Y:Set V} {a b c x y z v:V}

lemma Strong.core_large (s:Strong G a b) (c:Bicon G) (ab:a≠b)
  (hx:x∈core G) (p:X∈pieces G (Away a b)) (m:x∈X) :
  Fintype.card V≤2 * X.ncard+1:= by
 by_contra! n
 have k:=Set.ncard_add_ncard_compl X
 rw [Nat.card_eq_fintype_card] at k
 have l:Large G Xᶜ:=⟨s.solid_compl c ab p,by omega⟩
 exact l.sub hx m

lemma Strong.same_side (s:Strong G a b) (c:Bicon G) (ab:a≠b)
  (hx:x∈core G) (hy:y∈core G) (ax:x∈Away a b) (ay:y∈Away a b) :
  y∈part G (Away a b) x:= by
 by_contra n
 have m:=s.core_large c ab hx (part_piece G ax) (self_part _ ax)
 have k:=s.core_large c ab hy (part_piece G ay) (self_part _ ay)
 have d:=parts_disjoint n
 have eq:=Set.ncard_union_eq d
 have le:(part G (Away a b) x∪part G (Away a b) y).ncard≤(Away a b).ncard :=
  cardMono (unionSub part_sub part_sub)
 have:=away_count ab
 omega

lemma core_pair_bound (free:¬ OMA.S_mse_23945_c2.HasK4Minor G) (conn:Bicon G)
  (eq:core G={a,b}) (k:ℕ) (hk:Fintype.card V≤2*k+3) :
  Thin G k (Away a b):= by
 intro X hx c
 obtain ⟨x,m⟩:=conn_nonempty c
 have h:Away a b=(core G)ᶜ:= by
  rw [eq]
  ext z
  simp [Away]
 rw [h] at hx
 have w:=(max_wing (G:=G) (x:=x) free conn (hx m)).1
 have u:=w.size
 have n:=cardMono (component_in c hx m)
 omega
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G:SimpleGraph V} {x y z a b v r:V} {A B C U X:Set V}

private def Link (G:SimpleGraph V) (a b:V):Prop :=
 a∈core G∧b∈core G∧a≠b ∧
  (G.Adj a b∨∃ X∈pieces G (core G)ᶜ,Boundary G X a b)

lemma Link.symm (h:Link G a b):Link G b a:= by
 refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
 rcases h.2.2.2 with e | ⟨X,p,k⟩
 ·exact Or.inl e.symm
 ·exact Or.inr ⟨X,p,k.flip⟩

private structure Lane (G:SimpleGraph V) (a b:V) (S:Set V):Prop where
 link:Link G a b
 source:a∉S
 target:b∈S
 conn:(G.induce S).Connected
 touch:Touch G a S
 only:∀ z∈S,z≠b→ z∉core G∧Boundary G (part G (core G)ᶜ z) a b

lemma Link.lane (h:Link G a b):∃ S,Lane G a b S:= by
 rcases h.2.2.2 with e | ⟨X,p,k⟩
 ·exact ⟨{b},h,h.2.2.1,rfl,conn_single _ _,⟨b,rfl,e⟩,
   fun _ hz ne=>(ne hz).elim⟩
 refine ⟨{b}∪X,h,fun f=>f.elim h.2.2.1 k.na,Or.inl rfl,
  k.right.meet.join (conn_single _ _) p.2,k.left.mono unionR,?_⟩
 intro z hz ne
 have zX:z∈X:=hz.resolve_left ne
 exact ⟨p.1.1 zX,by rw [← piece_eq p zX];exact k⟩

lemma Lane.separate (f:Lane G v x A) (g:Lane G v y B) (n:x≠y) :
  Disjoint A B:= by
 rw [disjL]
 intro z za zb
 by_cases zx:z=x
 ·subst z
  exact (g.only _ zb n).1 f.link.2.1
 by_cases zy:z=y
 ·subst z
  exact (f.only _ za n.symm).1 g.link.2.1
 have h:=(f.only _ za zx).2
 have k:=(g.only _ zb zy).2
 exact (k.ends x h.nb h.right).elim h.ne.symm n

lemma Lane.join (f:Lane G v x A) (g:Lane G v y B) (conn:Bicon G)
  (vr:v≠r) (s:Strong G v r) (na:r∉A) (nb:r∉B)
  {i j:V} (hi:i∈A) (hj:j∈B):j∈part G (Away v r) i:= by
 have sa:A⊆Away v r :=
  fun _ h=>⟨fun e=>f.source (e▸h),fun e=>na (e▸h)⟩
 have sb:B⊆Away v r :=
  fun _ h=>⟨fun e=>g.source (e▸h),fun e=>nb (e▸h)⟩
 have m:=s.same_side conn vr f.link.2.1 g.link.2.1 (sa f.target) (sb g.target)
 exact part_trans (component_in f.conn sa hi f.target) (part_trans m
  (component_in g.conn sb g.target hj))

lemma arms_separator (free:¬ HasK4Minor G) (conn:Bicon G)
  (hx:G.Adj v x) (hy:G.Adj v y) (hz:G.Adj v z)
  (xy:x≠y) (xz:x≠z) (yz:y≠z) :
  ∃ r,v≠r∧Strong G v r∧y∉part G (Away v r) x ∧
   z∉part G (Away v r) x∧z∉part G (Away v r) y:= by
 have d:Disjoint ({v}:Set V) {x | x≠v}:=Set.disjoint_singleton_left.mpr (by simp)
 obtain ⟨r,rv,i,j,k⟩:=tripod (x:=x) (y:=y) (z:=z) free (conn_single _ v) d
  (conn v) hx.ne' hy.ne' hz.ne' xy xz yz ⟨v,rfl,hx.symm⟩ ⟨v,rfl,hy.symm⟩ ⟨v,rfl,hz.symm⟩
 refine ⟨r,Ne.symm rv,?_,i,j,k⟩
 by_cases av:G.Adj v r
 ·exact Or.inl av
 have m {w:V} (h:G.Adj v w):w∈Away v r :=
  ⟨h.ne',fun e=>av (e▸h)⟩
 exact Or.inr (three_of_parts (m hx) (m hy) (m hz) i j k)

theorem link_at_most_two (free:¬ HasK4Minor G) (conn:Bicon G)
  (h:Link G v x) (k:Link G v y) (xy:x≠y) (m:Link G v z):z=x∨z=y:= by
 by_contra! n
 obtain ⟨A,a⟩:=h.lane
 obtain ⟨B,b⟩:=k.lane
 obtain ⟨C,c⟩:=m.lane
 have ab:=disjL.mp (a.separate b xy)
 have ac:=disjL.mp (a.separate c n.1.symm)
 have bc:=disjL.mp (b.separate c n.2.symm)
 obtain ⟨i,hi,ei⟩:=a.touch
 obtain ⟨j,hj,ej⟩:=b.touch
 obtain ⟨w,hw,ew⟩:=c.touch
 obtain ⟨r,vr,s,f,g,t⟩:=arms_separator free conn ei ej ew
  (fun u=>ab hi (u.symm▸hj)) (fun u=>ac hi (u.symm▸hw))
  (fun u=>bc hj (u.symm▸hw))
 by_cases ra:r∈A
 ·exact t (b.join c conn vr s (ab ra) (ac ra) hj hw)
 by_cases rb:r∈B
 ·exact g (a.join c conn vr s ra (bc rb) hi hw)
 exact f (a.join b conn vr s ra rb hi hj)

private def fan (G:SimpleGraph V) (v:V) :=
 {x | x=v∨x∉core G∧Touch G v (part G (core G)ᶜ x)}

lemma core_piece (free:¬ HasK4Minor G) (conn:Bicon G)
  (p:X∈pieces G (core G)ᶜ) :
  Wing G X∧∃ a∈core G,∃ b∈core G,Boundary G X a b:= by
 obtain ⟨x,hx⟩:=conn_nonempty p.2
 rw [piece_eq p hx]
 exact max_wing free conn (p.1.1 hx)

lemma fan_edge (free:¬ HasK4Minor G) (conn:Bicon G)
  (hv:v∈core G) (hx:x∈fan G v) (hy:y∉fan G v) (e:G.Adj x y) :
  Link G v y:= by
 have vy:v≠y:=fun k=>hy (Or.inl k.symm)
 rcases hx with rfl | ⟨xn,tx⟩
 ·have cy:y∈core G:= by
   by_contra n
   exact hy (Or.inr ⟨n,y,self_part _ n,e⟩)
  exact ⟨hv,cy,vy,Or.inl e⟩
 let X:=part G (core G)ᶜ x
 have p:X∈pieces G (core G)ᶜ:=part_piece G xn
 have yX:y∉X:= by
  intro k
  exact hy (Or.inr ⟨p.1.1 k,by rw [← piece_eq p k];exact tx⟩)
 obtain ⟨_,a,ca,b,cb,m⟩:=core_piece free conn p
 have ha:=m.ends v (fun i=>p.1.1 i hv) tx
 have hb:=m.ends y yX ⟨x,self_part _ xn,e.symm⟩
 rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
 ·contradiction
 ·exact ⟨ca,cb,vy,Or.inr ⟨X,p,m⟩⟩
 ·exact ⟨cb,ca,vy,Or.inr ⟨X,p,m.flip⟩⟩
 ·contradiction

lemma link_avoiding (free:¬ HasK4Minor G) (conn:Bicon G)
  (hv:v∈core G) (hy:y∈core G) (vy:v≠y)
  (vx:v≠x) (yx:y≠x):∃ z,Link G v z∧z≠x:= by
 have vF:v∈fan G v:=Or.inl rfl
 have yF:y∉fan G v:= by
  rintro (e | h)
  ·exact vy e.symm
  ·exact h.1 hy
 obtain ⟨i,hi,j,hj,n,e⟩:=part_cross (conn x) (x:=v) (y:=y) vx yx vF yF
 exact ⟨j,fan_edge free conn hv hi n e,hj⟩

lemma two_links (free:¬ HasK4Minor G) (conn:Bicon G) (n:3≤(core G).ncard)
  (hv:v∈core G):∃ x y,x≠y∧{z | Link G v z}={x,y}:= by
 have spare (x:V) (h:v≠x):∃ y∈core G,y≠v∧y≠x:= by
  have k:¬ core G⊆{v,x}:= by
   intro m
   have u:=cardMono m
   rw [cardTwo h] at u
   omega
  obtain ⟨y,hy,i⟩:=notSub.mp k
  exact ⟨y,hy,fun e=>i (Or.inl e),fun e=>i (Or.inr e)⟩
 have i:¬ core G⊆{v}:= by
  intro m
  have u:=cardMono m
  rw [cardOne] at u
  omega
 obtain ⟨x,_,xn⟩:=notSub.mp i
 have vx:v≠x:=fun e=>xn e.symm
 obtain ⟨y,hy,yv,yx⟩:=spare x vx
 obtain ⟨a,la,_⟩:=link_avoiding free conn hv hy yv.symm vx yx
 obtain ⟨w,hw,wv,wa⟩:=spare a la.2.2.1
 obtain ⟨b,lb,ba⟩:=link_avoiding free conn hv hw wv.symm la.2.2.1 wa
 refine ⟨a,b,ba.symm,setEq
  (fun _ hz=>link_at_most_two free conn la lb ba.symm hz) ?_⟩
 exact insSub la (oneSub.mpr lb)
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G:SimpleGraph V} {x y z a b v r:V} {A B U X Y:Set V}

lemma large_core (free:¬ HasK4Minor G) (conn:Bicon G) (hV:5≤ Fintype.card V) :
  2≤(core G).ncard:= by
 by_cases h:∀ x,x∈core G
 ·have e:core G=Set.univ:=Set.eq_univ_of_forall h
  rw [e,Set.ncard_univ,Nat.card_eq_fintype_card]
  omega
 push Not at h
 obtain ⟨x,hx⟩:=h
 obtain ⟨_,a,ha,b,hb,m⟩:=max_wing free conn hx
 have c:=cardMono (show ({a,b}:Set V)⊆core G from
  insSub ha (oneSub.mpr hb))
 rw [cardTwo m.ne] at c
 exact c

private def skeleton (G:SimpleGraph V):SimpleGraph (core G) where
 Adj x y:=Link G x y
 symm:=⟨fun _ _ h=>h.symm⟩
 loopless:=⟨fun _ h=>h.2.2.1 rfl⟩

lemma link_degree (free:¬ HasK4Minor G) (conn:Bicon G) (n:3≤(core G).ncard)
  (a:core G):((skeleton G).neighborSet a).ncard=2:= by
 obtain ⟨x,y,ne,e⟩:=two_links free conn n a.2
 have eq:Subtype.val '' ((skeleton G).neighborSet a)=({x,y}:Set V):= by
  rw [← e]
  ext v
  constructor
  ·rintro ⟨z,hz,rfl⟩
   exact hz
  intro h
  have m:Link G a v:=h
  exact ⟨⟨v,m.2.1⟩,m,rfl⟩
 rw [← cardImg _ Subtype.val_injective,eq,cardTwo ne]

lemma links_reach (free:¬ HasK4Minor G) (conn:Bicon G) (cg:G.Connected)
  (sub:A⊆core G) (ne:A.Nonempty) (step:∀ x∈A,∀ y,Link G x y→ y∈A) :
  core G⊆A:= by
 let W:={z | ∃ v∈A,z∈fan G v}
 obtain ⟨x,hx⟩:=ne
 have xw:x∈W:=⟨x,hx,Or.inl rfl⟩
 have all (y:V):y∈W:= by
  by_contra n
  obtain ⟨p,⟨v,hv,m⟩,q,t,e⟩:=PartialTwoTree.walk_crosses_set W
   (cg.preconnected x y).some xw n
  have qv:q∉fan G v:=fun i=>t ⟨v,hv,i⟩
  exact t ⟨q,step _ hv _ (fan_edge free conn (sub hv) m qv e),Or.inl rfl⟩
 intro y hy
 obtain ⟨v,hv,h | h⟩:=all y
 ·exact h.symm▸hv
 ·exact (h.1 hy).elim

lemma prev_ne_next {k:ℕ} [NeZero k] (hk:3≤ k) (i:Fin k):i - 1≠i+1:= by
 obtain ⟨m,rfl⟩:∃ m,k=m+3:=⟨k-3,by omega⟩
 simp only [ne_eq,sub_eq_iff_eq_add,add_assoc i,left_eq_add]
 exact ne_of_beq_false rfl

private structure Circuit (G:SimpleGraph V) (k:ℕ) [NeZero k] where
 len:3≤ k
 p:Fin k→ V
 inj:Function.Injective p
 full:Set.range p=core G
 edge:∀ i,Link G (p i) (p (i+1))

lemma cycle_cover {k:ℕ} [NeZero k] {p:Fin k→ V}
  (free:¬ HasK4Minor G) (conn:Bicon G)
  (hk:3≤ k) (inj:Function.Injective p) (link:∀ i,Link G (p i) (p (i+1)))
  {v:V} {i:Fin k} (h:Link G (p i) v):v=p (i-1)∨v=p (i+1):= by
 have t:=(link (i-1)).symm
 rw [sub_add_cancel] at t
 exact link_at_most_two free conn t (link i) (inj.ne (prev_ne_next hk i)) h

theorem get_circuit (free:¬ HasK4Minor G) (conn:Bicon G) (cg:G.Connected)
  (n:3≤(core G).ncard) :
  ∃ k:ℕ,∃ _:NeZero k,Nonempty (Circuit G k):= by
 classical
 have hv:Nonempty (core G):= by
  obtain ⟨x,hx⟩:=(cardPos (finSet (core G))).mp (by omega)
  exact ⟨⟨x,hx⟩⟩
 obtain ⟨k,hk,c,inj,e⟩:=PartialTwoTree.exists_cycle_of_min_deg_ge_two (skeleton G)
  hv (fun a=>(link_degree free conn n a).ge)
 let:NeZero k:=⟨by omega⟩
 let p:Fin k→ V:=fun i=>(c i).1
 have hp:Function.Injective p:=Subtype.val_injective.comp inj
 have m (i:Fin k):Link G (p i) (p (i+1)):= by
  have s:i+1=(⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩:Fin k):= by
   apply Fin.ext
   change (i.val+(1:Fin k).val) % k=_
   have q:(1:Fin k).val=1:=Nat.mod_eq_of_lt (by omega:1< k)
   rw [q]
  rw [s]
  exact e i
 have sub:Set.range p⊆core G:= by rintro _ ⟨i,rfl⟩;exact (c i).2
 have eq:Set.range p=core G:= by
  refine setEq sub (links_reach free conn cg sub ⟨p 0,0,rfl⟩ ?_)
  rintro _ ⟨i,rfl⟩ y h
  rcases cycle_cover free conn hk hp m h with he | he
  ·exact ⟨_,he.symm⟩
  ·exact ⟨_,he.symm⟩
 exact ⟨k,inferInstance,⟨hk,p,hp,eq,m⟩⟩

lemma Circuit.length {k:ℕ} [NeZero k] (C:Circuit G k):(core G).ncard=k:= by
 rw [← C.full,Set.ncard_range_of_injective C.inj,Nat.card_eq_fintype_card,Fintype.card_fin]

lemma spare_core (n:3≤(core G).ncard) (ne:a≠b):∃ x∈core G,x∈Away a b:= by
 have f:¬ core G⊆{a,b}:= by
  intro m
  have k:=cardMono m
  rw [cardTwo ne] at k
  omega
 obtain ⟨x,hx,t⟩:=notSub.mp f
 exact ⟨x,hx,fun u=>t (Or.inl u),fun u=>t (Or.inr u)⟩

lemma extra_link (free:¬ HasK4Minor G) (conn:Bicon G) (n:3≤(core G).ncard)
  (h:Link G a b):∃ z,Link G a z∧z≠b:= by
 obtain ⟨x,hx,m⟩:=spare_core n h.2.2.1
 exact link_avoiding free conn h.1 hx m.1.symm h.2.2.1 m.2

lemma boundary_of_piece (free:¬ HasK4Minor G) (conn:Bicon G)
  (p:X∈pieces G (core G)ᶜ) (ha:a∈core G) (hb:b∈core G)
  (ab:a≠b) (ta:Touch G a X) (tb:Touch G b X):Boundary G X a b:= by
 obtain ⟨_,u,_,w,_,m⟩:=core_piece free conn p
 rcases m.ends a (fun i=>p.1.1 i ha) ta with rfl | rfl <;>
  rcases m.ends b (fun i=>p.1.1 i hb) tb with rfl | rfl
 ·contradiction
 ·exact m
 ·exact m.flip
 ·contradiction

omit [Fintype V] in
lemma part_cross_both {S:Set V} (h:(G.induce U).Connected) (hx:x∈U) (hy:y∈U)
  (hs:x∈S) (ht:y∉S) :
  ∃ p∈S,p∈U∧∃ q∈U,q∉S∧G.Adj p q:= by
 obtain ⟨w⟩:=h.preconnected ⟨x,hx⟩ ⟨y,hy⟩
 obtain ⟨p,hp,q,hq,he⟩:=PartialTwoTree.walk_crosses_set (G:=G.induce U)
  {u | u.1∈S} w hs ht
 exact ⟨p,hp,p.2,q,q.2,hq,he⟩

lemma Link.alternative (free:¬ HasK4Minor G) (conn:Bicon G) (n:3≤(core G).ncard)
  (h:Link G a b) (no:¬ G.Adj a b)
  (p:X∈pieces G (core G)ᶜ) (m:Boundary G X a b) :
  ∃ Y∈pieces G (core G)ᶜ,Boundary G Y a b∧Disjoint X Y:= by
 obtain ⟨z,t,zb⟩:=extra_link free conn n h
 obtain ⟨⟨U,cu,xu⟩,_⟩:=core_piece free conn p
 have au:a∈U \ {z}:=⟨cu.sub h.1,t.2.2.1⟩
 have bu:b∈U \ {z}:=⟨cu.sub h.2.1,zb.symm⟩
 have bf:b∉fan G a:=fun f=>f.elim m.ne.symm (fun i=>i.1 h.2.1)
 obtain ⟨i,hi,iu,j,hj,jn,e⟩:=part_cross_both (cu.1.2 z) au bu
  (show a∈fan G a from Or.inl rfl) bf
 have f:=fan_edge free conn h.1 hi jn e
 have jb:j=b:=(link_at_most_two free conn h t zb.symm f).resolve_right hj.2
 subst j
 rcases hi with rfl | ⟨ic,ta⟩
 ·exact (no e).elim
 have pp:part G (core G)ᶜ i∈pieces G (core G)ᶜ:=part_piece _ ic
 have tb:Touch G b (part G (core G)ᶜ i):=⟨i,self_part _ ic,e.symm⟩
 refine ⟨_,pp,boundary_of_piece free conn pp h.1 h.2.1 m.ne ta tb,?_⟩
 rw [disjL]
 intro w hw kw
 have iw:=p.1.step hw (part_rev kw)
 exact xu.1.1 iw iu.1
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G:SimpleGraph V} {x y z a b c d:V} {X Y:Set V}

lemma Link.strong (h:Link G a b) (free:¬ HasK4Minor G) (conn:Bicon G)
  (n:3≤(core G).ncard):Strong G a b:= by
 by_cases e:G.Adj a b
 ·exact Or.inl e
 obtain ⟨X,p,m⟩:=h.2.2.2.resolve_left e
 obtain ⟨Y,q,l,ds⟩:=h.alternative free conn n e p m
 obtain ⟨z,hz,az⟩:=spare_core n m.ne
 obtain ⟨x,hx⟩:=conn_nonempty p.2
 obtain ⟨y,hy⟩:=conn_nonempty q.2
 exact Or.inr (three_of_parts (m.sub hx) (l.sub hy) az
  (fun k=>disjL.mp ds (m.closed.step hx k) hy)
  (fun k=>p.1.1 (m.closed.step hx k) hz) (fun k=>q.1.1 (l.closed.step hy k) hz))

private def inside (G:SimpleGraph V) (a b:V) :=
 {x | x∉core G∧Boundary G (part G (core G)ᶜ x) a b}

private def band (G:SimpleGraph V) (a b:V):Set V:={a,b}∪inside G a b

lemma inside_sub:inside G a b⊆Away a b:=fun _ h=>h.2.sub (self_part G h.1)

lemma inside_flip:inside G a b=inside G b a :=
 Set.ext fun _=>⟨fun h=>⟨h.1,h.2.flip⟩,fun h=>⟨h.1,h.2.flip⟩⟩

lemma band_flip:band G a b=band G b a:= by
 rw [band,band,inside_flip,Set.pair_comm]

lemma inside_closed:ClosedIn G (Away a b) (inside G a b):= by
 refine ⟨inside_sub,fun x h y m e=>?_⟩
 have ky:=h.2.closed.2 _ (self_part G h.1) _ m e
 exact ⟨part_sub ky,by rw [← piece_eq (part_piece G h.1) ky];exact h.2⟩

lemma inside_unique (hx:x∈inside G a b) (hy:x∈inside G c d) :
  (a=c∧b=d)∨(a=d∧b=c):= by
 rcases hy.2.ends a hx.2.na hx.2.left with rfl | rfl <;>
  rcases hy.2.ends b hx.2.nb hx.2.right with rfl | rfl
 ·exact (hx.2.ne rfl).elim
 ·exact Or.inl ⟨rfl,rfl⟩
 ·exact Or.inr ⟨rfl,rfl⟩
 ·exact (hx.2.ne rfl).elim

lemma in_some_inside (free:¬ HasK4Minor G) (conn:Bicon G) (hx:x∉core G) :
  ∃ a b,Link G a b∧x∈inside G a b:= by
 obtain ⟨_,a,ha,b,hb,k⟩:=max_wing free conn hx
 exact ⟨a,b,⟨ha,hb,k.ne,Or.inr ⟨_,part_piece G hx,k⟩⟩,hx,k⟩

lemma Link.band_eq (h:Link G a b) (free:¬ HasK4Minor G) (conn:Bicon G)
  (n:3≤(core G).ncard) (hz:z∈core G) (az:z∈Away a b) :
  band G a b=(part G (Away a b) z)ᶜ:= by
 have side {w:V} (hw:w∈core G) (aw:w∈Away a b):w∈part G (Away a b) z :=
  (h.strong free conn n).same_side conn h.2.2.1 hz hw az aw
 ext x
 constructor
 ·intro m k
  rcases m with (rfl | e) | i
  ·exact (part_sub k).1 rfl
  ·exact (part_sub k).2 e
  ·exact (inside_closed.step i (part_rev k)).1 hz
 intro t
 by_cases xa:x=a
 ·exact Or.inl (Or.inl xa)
 by_cases xb:x=b
 ·exact Or.inl (Or.inr xb)
 have ax:x∈Away a b:=⟨xa,xb⟩
 have nc:x∉core G:=fun m=>t (side m ax)
 obtain ⟨u,v,f,l⟩:=in_some_inside free conn nc
 have sub:part G (core G)ᶜ x⊆Away a b:= by
  intro i hi
  exact ⟨fun e=>part_sub hi (e.symm▸h.1),fun e=>part_sub hi (e.symm▸h.2.1)⟩
 have forced (w:V) (cw:w∈core G) (mw:Touch G w (part G (core G)ᶜ x)) :
   w=a∨w=b:= by
  by_contra! q
  exact t (part_trans (side cw q) (part_anchor q ax mw sub))
 rcases forced _ f.1 l.2.left with rfl | rfl <;>
  rcases forced _ f.2.1 l.2.right with rfl | rfl
 ·exact (f.2.2.1 rfl).elim
 ·exact Or.inr l
 ·exact Or.inr ⟨nc,l.2.flip⟩
 ·exact (f.2.2.1 rfl).elim

lemma band_size (ne:a≠b) :
  (band G a b).ncard=2+(inside G a b).ncard:= by
 have h:Disjoint ({a,b}:Set V) (inside G a b):= by
  rw [disjL]
  intro x m i
  exact m.elim (inside_sub i).1 (inside_sub i).2
 rw [band,Set.ncard_union_eq h,cardTwo ne]

theorem Link.block (h:Link G a b) (free:¬ HasK4Minor G) (conn:Bicon G)
  (n:3≤(core G).ncard) :
  Solid G (band G a b)∧2 * (inside G a b).ncard+3≤ Fintype.card V:= by
 obtain ⟨z,hz,az⟩:=spare_core n h.2.2.1
 have q:=part_piece G az
 have s:=h.strong free conn n
 have eq:=h.band_eq free conn n hz az
 rw [eq]
 refine ⟨s.solid_compl conn h.2.2.1 q,?_⟩
 have k:=s.core_large conn h.2.2.1 hz q (self_part G az)
 have e:=Set.ncard_add_ncard_compl (part G (Away a b) z)
 rw [← eq,band_size h.2.2.1,Nat.card_eq_fintype_card] at e
 omega
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b v x y z:V}
 {e:V≃V} {X D E U S:Set V}

private def Stable (G:SimpleGraph V) (D:Set V):Prop :=
 core G⊆D∧∀ x∉core G,∃ U⊆D,Large G U∧x∉U

lemma Stable.align (h:Stable G D) (eq:(core G).ncard=(core H).ncard)
  (m:OnSet G H e D):e '' core G=core H:= by
 symm
 refine eqOfCard ?_ ?_
 ·intro y hy
  obtain ⟨x,rfl⟩:=e.surjective y
  apply imageMem
  by_contra n
  obtain ⟨U,s,k,f⟩:=h.2 _ n
  have t:=(k.image (m.mono s)).sub hy
  exact f (by simpa using t)
 ·rw [cardImg _ e.injective,eq]

lemma Stable.transport (h:Stable G D) (eq:(core G).ncard=(core H).ncard)
  (m:OnSet G H e D):Stable H (e '' D):= by
 rw [Stable,← h.align eq m]
 refine ⟨Set.image_mono h.1,?_⟩
 intro y hy
 obtain ⟨x,rfl⟩:=e.surjective y
 obtain ⟨U,s,k,f⟩:=h.2 x (fun t=>hy (imageMem _ t))
 exact ⟨_,Set.image_mono s,k.image (m.mono s),by simpa using f⟩

lemma touch_survives (s:Solid G D) (ha:a∈D)
  (p:X∈pieces G (core G)ᶜ) (k:Boundary G X a b)
  (hx:x∈D) (mx:x∈X):Touch G a (part G (D \ core G) x):= by
 let P:=part G (D \ core G) x
 have i:P⊆X:=fun _ hz=>p.1.step mx (part_mono _ _ (fun _ h=>h.2) hz)
 have m:x∈P:=self_part G (show x∈D \ core G from ⟨hx,p.1.1 mx⟩)
 have u:x∈D \ {b}:=⟨hx,(k.sub mx).2⟩
 have t:a∈D \ {b}:=⟨ha,k.ne⟩
 obtain ⟨y,py,z,hz,nz,f⟩:=part_cross (s.2 b) u t m (fun l=>k.na (i l))
 have zX:z∉X:=fun l=>nz (part_edge py ⟨hz.1,p.1.1 l⟩ f)
 have za:z=a:=(k.ends _ zX ⟨y,i py,f.symm⟩).resolve_right hz.2
 exact ⟨y,py,za▸f.symm⟩

lemma inside_push (free:¬ HasK4Minor H) (conn:Bicon H) (s:Solid G D)
  (sub:core G⊆D) (eq:e '' core G=core H) (m:OnSet G H e D)
  (l:Link G a b) (hx:x∈inside G a b) (hd:x∈D) :
  e x∈inside H (e a) (e b):= by
 have nc:e x∉core H:= by rw [← eq];simpa using hx.1
 have ca:e a∈core H:=eq▸imageMem e l.1
 have cb:e b∈core H:=eq▸imageMem e l.2.1
 let P:=part G (D \ core G) x
 have sb:P⊆D:=part_sub.trans diffSub
 have i:e '' P⊆part H (core H)ᶜ (e x):= by
  rw [part_image (m.mono diffSub)]
  apply part_mono
  rintro _ ⟨y,hy,rfl⟩
  rw [Set.mem_compl_iff,← eq]
  simpa using hy.2
 have p:=part_piece G (show x∈(core G)ᶜ from hx.1)
 have t:=touch_survives s (sub l.1) p hx.2 hd (self_part _ hx.1)
 have u:=touch_survives s (sub l.2.1) p hx.2.flip hd (self_part _ hx.1)
 exact ⟨nc,boundary_of_piece free conn (part_piece _ nc) ca cb (e.injective.ne l.2.2.1)
  ((t.image sb m (sub l.1)).mono i) ((u.image sb m (sub l.2.1)).mono i)⟩

lemma Link.retains (l:Link G a b) (free:¬ HasK4Minor G) (conn:Bicon G)
  (n:3≤(core G).ncard) (h:X∈pieces G (core G)ᶜ) (d:Xᶜ⊆D) :
  G.Adj a b∨∃ x∈inside G a b,x∈D:= by
 by_cases ab:G.Adj a b
 ·exact Or.inl ab
 obtain ⟨Y,p,k⟩:=l.2.2.2.resolve_left ab
 obtain ⟨Z,q,t,f⟩:=l.alternative free conn n ab p k
 obtain ⟨y,hy⟩:=conn_nonempty p.2
 obtain ⟨z,hz⟩:=conn_nonempty q.2
 by_cases yx:y∈X
 ·have r:=(piece_eq p hy).trans (piece_eq h yx).symm
  exact Or.inr ⟨z,⟨q.1.1 hz,by rw [← piece_eq q hz];exact t⟩,
   d (fun i=>disjL.mp f (r.symm▸i) hz)⟩
 exact Or.inr ⟨y,⟨p.1.1 hy,by rw [← piece_eq p hy];exact k⟩,d yx⟩

lemma Stable.match_link (u:Stable G D) (s:Solid G D)
  (sub:∃ X∈pieces G (core G)ᶜ,Xᶜ⊆D)
  (free:¬ HasK4Minor G) (conn:Bicon G) (fh:¬ HasK4Minor H) (ch:Bicon H)
  (n:3≤(core G).ncard) (eq:(core G).ncard=(core H).ncard)
  (m:OnSet G H e D) (l:Link G a b) :
  Link H (e a) (e b)∧e '' (inside G a b∩D)=inside H (e a) (e b)∩e '' D:= by
 have f:=u.align eq m
 have j {x:V} (h:x∈inside G a b) (k:x∈D):e x∈inside H (e a) (e b) :=
  inside_push fh ch s u.1 f m l h k
 have ca:e a∈core H:=f▸imageMem e l.1
 have cb:e b∈core H:=f▸imageMem e l.2.1
 have l':Link H (e a) (e b):= by
  refine ⟨ca,cb,e.injective.ne l.2.2.1,?_⟩
  obtain ⟨X,h,d⟩:=sub
  rcases l.retains free conn n h d with a | ⟨x,hx,dx⟩
  ·exact Or.inl ((m _ (u.1 l.1) _ (u.1 l.2.1)).mpr a)
  ·have z:=j hx dx
   exact Or.inr ⟨_,part_piece _ z.1,z.2⟩
 refine ⟨l',setEq ?_ ?_⟩
 ·rintro _ ⟨x,hx,rfl⟩
  exact ⟨j hx.1 hx.2,imageMem _ hx.2⟩
 ·rintro _ ⟨hx,x,hd,rfl⟩
  have r:e.symm '' core H=core G:= by rw [← f];simp
  have g:=inside_push free conn (s.image m) (u.transport eq m).1 r m.inverse l' hx
   (imageMem e hd)
  exact ⟨x,⟨by simpa using g,hd⟩,rfl⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} {G:SimpleGraph V} {a b x y z:V} {U S D T X W:Set V}

lemma Solid.close [Finite V] (s:Solid G U) (w:Solid G W) (h:U⊆D) (d:D⊆W)
  (f:∀ i∈D,i∉U→∀ j∈W,G.Adj i j→ j∈D):Solid G D:= by
 have cut (R:Set V) (k:(G.induce (U \ R)).Connected)
   (m:(G.induce (W \ R)).Connected):(G.induce (D \ R)).Connected:= by
  obtain ⟨r,hr⟩:=conn_nonempty k
  have rD:r∈D \ R:=⟨h hr.1,hr.2⟩
  apply connected_of_part rD
  intro x hx
  by_contra n
  have p:r∉part G (D \ R) x:=fun i=>n (part_rev i)
  obtain ⟨q,hq,nq,y,hy,e⟩:=part_exit m
   (show x∈W \ R from ⟨d hx.1,hx.2⟩) ⟨d rD.1,rD.2⟩ hx p
  have ny:y∉U:=fun i=>n (part_trans
   (component_in k (Set.sdiff_subset_sdiff h subRefl) hr ⟨i,(part_sub hy).2⟩)
   (part_rev hy))
  exact nq ⟨f y (part_sub hy).1 ny q hq.1 e,hq.2⟩
 have emp (R:Set V):R \ ∅=R:= by ext;simp
 have t:=cut ∅
 rw [emp,emp,emp] at t
 exact ⟨t s.1 w.1,fun v=>cut {v} (s.2 v) (w.2 v)⟩

lemma Solid.single_edge (e:G.Adj a b):Solid G {a,b}:= by
 have eq:({a,b}:Set V)={a}∪{b}:= by ext;simp;tauto
 have c:(G.induce ({a,b}:Set V)).Connected:= by
  rw [eq]
  exact Meet.join (G:=G) ⟨a,rfl,b,rfl,e⟩ (conn_single G _) (conn_single G _)
 refine ⟨c,fun z=>?_⟩
 by_cases za:z=a
 ·subst z
  have h:({a,b}:Set V) \ {a}={b}:= by have:=e.ne;ext;simp;grind
  rw [h]
  exact conn_single G _
 by_cases zb:z=b
 ·subst z
  have h:({a,b}:Set V) \ {b}={a}:= by have:=e.ne;ext;simp;grind
  rw [h]
  exact conn_single G _
 rw [eraseEq (fun m=>m.elim za zb)]
 exact c
variable [Finite V]

lemma connected_of_reach (s:S⊆U) (c:(G.induce S).Connected)
  (m:∀ x∈U,∃ y∈S,y∈part G U x):(G.induce U).Connected:= by
 obtain ⟨z,hz⟩:=conn_nonempty c
 apply connected_of_part (s hz)
 intro x hx
 obtain ⟨y,hy,k⟩:=m x hx
 exact part_trans (component_in c s hz hy) (part_rev k)

lemma complement_part (c:(G.induce S).Connected) (hz:z∈S)
  (p:X∈pieces G (S \ {z})):(G.induce (S \ X)).Connected:= by
 have nz:z∉X:=fun i=>(p.1.1 i).2 rfl
 apply connected_of_part (show z∈S \ X from ⟨hz,nz⟩)
 intro x hx
 by_contra n
 have f:z∉part G (S \ X) x:=fun t=>n (part_rev t)
 obtain ⟨q,hq,nq,i,hi,e⟩:=part_exit c hx.1 hz hx f
 have qx:q∈X:= by by_contra k;exact nq ⟨hq,k⟩
 have iz:i≠z:=fun k=>f (k▸hi)
 exact (part_sub hi).2 (p.1.2 q qx i ⟨(part_sub hi).1,iz⟩ e.symm)

private structure Route (G:SimpleGraph V) (a b:V) (T:Set V):Prop where
 sub:T⊆Away a b
 conn:(G.induce T).Connected
 left:Touch G a T
 right:Touch G b T
 use:∀ z x,x∈T \ {z} →
  ∃ w∈({a,b}:Set V) \ {z},Touch G w (part G (T \ {z}) x)

lemma pick_route (ab:a≠b) (dis:S⊆Away a b) (c:(G.induce S).Connected)
  (at':Touch G a S) (bt:Touch G b S):∃ T⊆S,Route G a b T:= by
 let F:={T:Set V | T⊆S∧(G.induce T).Connected∧Touch G a T∧Touch G b T}
 obtain ⟨T,⟨sub,h,ta,tb⟩,min⟩:=Set.exists_min_image F Set.ncard (finSet _)
  ⟨S,subRefl,c,at',bt⟩
 refine ⟨T,sub,sub.trans dis,h,ta,tb,fun z x m=>?_⟩
 let P:=part G (T \ {z}) x
 by_cases zT:z∈T
 ·have zu:=dis (sub zT)
  have r:¬ (Touch G a (T \ P)∧Touch G b (T \ P)):= by
   intro o
   have j:=min _ ⟨diffSub.trans sub,complement_part h zT (part_piece G m),o⟩
   exact (cardLt (show T \ P ⊂ T from ⟨diffSub,
    fun q=>(q m.1).2 (self_part _ m)⟩)).not_ge j
  have one {w:V} (t:Touch G w T):Touch G w (T \ P)∨Touch G w P:= by
   obtain ⟨y,hy,e⟩:=t
   by_cases j:y∈P
   ·exact Or.inr ⟨y,j,e⟩
   ·exact Or.inl ⟨y,⟨hy,j⟩,e⟩
  rcases one ta with u | u
  ·exact ⟨b,⟨Or.inr rfl,zu.2.symm⟩,(one tb).resolve_left (fun v=>r ⟨u,v⟩)⟩
  exact ⟨a,⟨Or.inl rfl,zu.1.symm⟩,u⟩
 ·have full:T⊆P:=component_in h (Set.subset_sdiff_singleton subRefl zT) m.1
  by_cases za:z=a
  ·exact ⟨b,⟨Or.inr rfl,fun k=>ab (za.symm.trans (show z=b from Eq.symm k))⟩,tb.mono full⟩
  exact ⟨a,⟨Or.inl rfl,Ne.symm za⟩,ta.mono full⟩

omit [Finite V] in
lemma Route.connect (h:Route G a b T) (sub:T⊆U)
  (ha:a∈U) (hb:b∈U):b∈part G U a:= by
 obtain ⟨y,hy,e⟩:=h.left
 obtain ⟨z,hz,f⟩:=h.right
 exact part_edge (part_trans (part_edge (self_part G ha) (sub hy) e)
  (component_in h.conn sub hy hz)) hb f.symm

lemma Route.reach (h:Route G a b T) (sub:T⊆U) (ha:a∈U) (hb:b∈U)
  (m:x∈T \ {z}):∃ w∈({a,b}:Set V) \ {z},w∈part G (U \ {z}) x:= by
 obtain ⟨w,hw,t⟩:=h.use z x m
 have i:({a,b}:Set V)⊆U:=insSub ha (oneSub.mpr hb)
 exact ⟨w,hw,part_rev (part_anchor ⟨i hw.1,hw.2⟩ ⟨sub m.1,m.2⟩ t
  (part_sub.trans (Set.sdiff_subset_sdiff sub subRefl)))⟩

lemma add_route (s:Solid G U) (ha:a∈U) (hb:b∈U) (ab:a≠b)
  (dis:Disjoint S U) (c:(G.induce S).Connected) (at':Touch G a S) (bt:Touch G b S) :
  ∃ T⊆S,T.Nonempty∧Solid G (U∪T):= by
 have ss:S⊆Away a b:=fun _ h =>
  ⟨fun e=>disjL.mp dis (e▸h) ha,fun e=>disjL.mp dis (e▸h) hb⟩
 obtain ⟨T,sub,r⟩:=pick_route ab ss c at' bt
 have j:Meet G U T:=⟨a,ha,r.left⟩
 refine ⟨T,sub,conn_nonempty r.conn,j.join s.1 r.conn,fun z=>?_⟩
 apply connected_of_reach (Set.sdiff_subset_sdiff unionL subRefl) (s.2 z)
 intro x hx
 rcases hx.1 with i | i
 ·exact ⟨x,⟨i,hx.2⟩,self_part _ hx⟩
 obtain ⟨w,hw,k⟩:=r.reach unionR (Or.inl ha) (Or.inl hb)
  (show x∈T \ {z} from ⟨i,hx.2⟩)
 exact ⟨w,⟨insSub ha (oneSub.mpr hb) hw.1,hw.2⟩,k⟩

lemma Route.cycle (p:Route G a b S) (q:Route G a b T) (ab:a≠b)
  (d:Disjoint S T):Solid G ({a,b}∪(S∪T)):= by
 let W:=({a,b}:Set V)∪(S∪T)
 have sa:a∈W:=Or.inl (Or.inl rfl)
 have sb:b∈W:=Or.inl (Or.inr rfl)
 have ss:S⊆W:=fun _ i=>Or.inr (Or.inl i)
 have st:T⊆W:=fun _ i=>Or.inr (Or.inr i)
 have m:(G.induce W).Connected:= by
  have e:Meet G S {a}:=p.left.meet.symm
  have f:Meet G (S∪{a}) {b}:=(p.right.mono unionL).meet.symm
  have j:Meet G (S∪{a}∪{b}) T:=⟨a,Or.inl (Or.inr rfl),q.left⟩
  have i:=j.join (f.join (e.join p.conn (conn_single G _)) (conn_single G _)) q.conn
  have eq:W=S∪{a}∪{b}∪T:= by unfold W;ext;simp;tauto
  rw [eq];exact i
 refine ⟨m,fun z=>?_⟩
 have ne:(({a,b}:Set V) \ {z}).Nonempty:= by
  by_cases za:z=a
  ·exact ⟨b,Or.inr rfl,za.symm▸ab.symm⟩
  exact ⟨a,Or.inl rfl,Ne.symm za⟩
 obtain ⟨r,hr⟩:=ne
 have su:({a,b}:Set V) \ {z}⊆W \ {z} :=
  Set.sdiff_subset_sdiff unionL subRefl
 have pair {u:V} (hu:u∈({a,b}:Set V) \ {z}):u∈part G (W \ {z}) r:= by
  have k {i j:V} (hi:i∈W \ {z}) (hj:j∈W \ {z})
    (ia:i=a) (jb:j=b):j∈part G (W \ {z}) i:= by
   subst i j
   by_cases zs:z∈S
   ·exact q.connect (Set.subset_sdiff_singleton st (disjL.mp d zs)) hi hj
   exact p.connect (Set.subset_sdiff_singleton ss zs) hi hj
  rcases hr.1 with i | i <;> rcases hu.1 with j | j
  ·rw [show u=r from j.trans i.symm];exact self_part _ (su hr)
  ·exact k (su hr) (su hu) i j
  ·exact part_rev (k (su hu) (su hr) j i)
  ·rw [show u=r from (show u=b from j).trans (show r=b from i).symm]
   exact self_part _ (su hr)
 apply connected_of_part (su hr)
 intro x hx
 rcases hx.1 with i | i
 ·exact pair ⟨i,hx.2⟩
 have h:∃ w∈({a,b}:Set V) \ {z},w∈part G (W \ {z}) x:= by
  rcases i with u | u
  ·exact p.reach ss sa sb ⟨u,hx.2⟩
  exact q.reach st sa sb ⟨u,hx.2⟩
 obtain ⟨w,hw,k⟩:=h
 exact part_trans (pair hw) (part_rev k)
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G:SimpleGraph V} {a b x y z:V} {U S D T X W:Set V}

lemma solid_max_ear (free:¬ HasK4Minor G) (conn:Bicon G) (h:Solid G U)
  (lt:U ⊂ W) (max:∀ T,U ⊂ T→ T ⊂ W→¬ Solid G T)
  (cl:ClosedIn G Uᶜ (W \ U)) :
  ∃ a b,a∈U∧b∈U∧a≠b∧Narrow G a b (W \ U):= by
 obtain ⟨x,hx,nx⟩:=notSub.mp lt.2
 have p:=part_piece G (show x∈Uᶜ from nx)
 obtain ⟨a,ha,b,hb,k⟩:=exterior_boundary free conn h p
 have sub:part G Uᶜ x⊆W \ U:=cl.step ⟨hx,nx⟩
 have req (Y:Set V) (s:Y⊆W \ U) (c:(G.induce Y).Connected)
   (ta:Touch G a Y) (tb:Touch G b Y):W \ U⊆Y:= by
  have d:Disjoint Y U:=disjL.mpr (fun _ hy=>(s hy).2)
  obtain ⟨T,i,⟨w,hw⟩,t⟩:=add_route h ha hb k.ne d c ta tb
  have f:U ⊂ U∪T:=⟨unionL,fun j=>(s (i hw)).2 (j (Or.inr hw))⟩
  have g:U∪T⊆W:=unionSub lt.1 (i.trans (s.trans diffSub))
  have j:W⊆U∪T:= by by_contra r;exact max _ f ⟨g,r⟩ t
  exact fun z hz=>i ((j hz.1).resolve_left hz.2)
 have e:=setEq (req _ sub p.2 k.left k.right) sub
 refine ⟨a,b,ha,hb,k.ne,?_,?_,?_,?_,req⟩
 ·rw [e];exact k.closed
 ·rw [e];exact p.2
 ·rw [e];exact k.left
 ·rw [e];exact k.right

lemma solid_ear (free:¬ HasK4Minor G) (conn:Bicon G)
  (s:Solid G U) (lt:U ⊂ W) (cl:ClosedIn G Uᶜ (W \ U)) :
  ∃ D,Solid G D∧U⊆D∧D ⊂ W∧∃ a b,a∈D∧b∈D∧a≠b∧Narrow G a b (W \ D):= by
 let F:={D | Solid G D∧U⊆D∧D ⊂ W}
 obtain ⟨D,⟨h,i,r⟩,f⟩:=Set.exists_max_image F Set.ncard (finSet _)
  ⟨U,s,subRefl,lt⟩
 refine ⟨D,h,i,r,solid_max_ear free conn h r ?_ ?_⟩
 ·intro T j k t
  exact (cardLt j).not_ge (f _ ⟨t,i.trans j.1,k⟩)
 ·refine ⟨fun _ m=>m.2,?_⟩
  intro v hv w hw e
  exact ⟨(cl.2 v ⟨hv.1,fun l=>hv.2 (i l)⟩ w (fun l=>hw (i l)) e).1,hw⟩

private def Reducible (G:SimpleGraph V) (a b:V) :=
 ∃ U,Solid G U∧a∈U∧b∈U∧U ⊂ band G a b

lemma band_out_closed (ha:a∈U) (hb:b∈U) :
  ClosedIn G Uᶜ (band G a b \ U):= by
 refine ⟨fun _ h=>h.2,?_⟩
 intro i hi j hj e
 have m:i∈inside G a b:=hi.1.resolve_left (fun h =>
  h.elim (fun k=>hi.2 (k.symm▸ha)) (fun k=>hi.2 ((show i=b from k).symm▸hb)))
 have n:j∈Away a b:=⟨fun k=>hj (k.symm▸ha),fun k=>hj (k.symm▸hb)⟩
 exact ⟨Or.inr (inside_closed.2 i m j n e),hj⟩

lemma Reducible.ear (free:¬ HasK4Minor G) (conn:Bicon G) (r:Reducible G a b) :
  ∃ X⊆inside G a b,Solid G (band G a b \ X) ∧
   ∃ c d,c∈band G a b \ X∧d∈band G a b \ X∧c≠d∧Narrow G c d X:= by
 obtain ⟨U,s,u,v,t⟩:=r
 obtain ⟨D,h,i,lt,m⟩:=solid_ear free conn s t (band_out_closed u v)
 have eq:band G a b \ (band G a b \ D)=D:= by
  ext x
  change _∧¬ (_∧_)↔_
  have:x∈D→ x∈band G a b:=fun i=>lt.1 i
  tauto
 refine ⟨band G a b \ D,?_,by rw [eq];exact h,by rw [eq];exact m⟩
 intro x hx
 exact hx.1.resolve_left (fun q=>q.elim (fun j=>hx.2 (j.symm▸i u))
  (fun j=>hx.2 ((show x=b from j).symm▸i v)))

lemma reducible_edge (e:G.Adj a b) (m:(inside G a b).Nonempty) :
  Reducible G a b:= by
 obtain ⟨x,hx⟩:=m
 refine ⟨{a,b},Solid.single_edge e,Or.inl rfl,Or.inr rfl,unionL,?_⟩
 intro f
 exact (f (show x∈band G a b from Or.inr hx)).elim (inside_sub hx).1 (inside_sub hx).2

lemma to_inside (p:X∈pieces G (core G)ᶜ) (m:Boundary G X a b) :
  X⊆inside G a b:=fun _ h=>⟨p.1.1 h,by rw [← piece_eq p h];exact m⟩

lemma Link.minimal (l:Link G a b) (free:¬ HasK4Minor G) (conn:Bicon G)
  (n:3≤(core G).ncard) (nr:¬ Reducible G a b)
  (p:X∈pieces G (core G)ᶜ) (m:Boundary G X a b) :
  Narrow G a b X∧∃ Y∈pieces G (core G)ᶜ,Boundary G Y a b∧Disjoint X Y ∧
   inside G a b=X∪Y:= by
 obtain ⟨x,hx⟩:=conn_nonempty p.2
 have ix:=to_inside p m
 have ne:=fun e:G.Adj a b=>nr (reducible_edge e ⟨x,ix hx⟩)
 obtain ⟨Y,q,f,ds⟩:=l.alternative free conn n ne p m
 obtain ⟨B,sb,t⟩:=pick_route m.ne f.sub q.2 f.left f.right
 have fill (A:Set V) (sa:A⊆X) (c:(G.induce A).Connected)
   (u:Touch G a A) (v:Touch G b A):inside G a b⊆A∪Y:= by
  obtain ⟨C,sc,h⟩:=pick_route m.ne (sa.trans m.sub) c u v
  have i:=h.cycle t m.ne (ds.mono (sc.trans sa) sb)
  have j:{a,b}∪(C∪B)⊆band G a b :=
   unionSub unionL
    ((unionSub (sc.trans (sa.trans ix)) (sb.trans (to_inside q f))).trans
     unionR)
  have e:band G a b⊆{a,b}∪(C∪B):= by
   by_contra k
   exact nr ⟨_,i,Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),j,k⟩
  intro w hw
  have s:=(e (Or.inr hw)).resolve_left (fun g=>g.elim (inside_sub hw).1 (inside_sub hw).2)
  exact s.imp (@sc w) (@sb w)
 refine ⟨⟨m.closed,p.2,m.left,m.right,?_⟩,Y,q,f,ds,
  setEq (fill _ subRefl p.2 m.left m.right) (unionSub ix (to_inside q f))⟩
 intro A sa c u v w hw
 exact (fill _ sa c u v (ix hw)).resolve_right (disjL.mp ds hw)
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} {G:SimpleGraph V} {a b x y z:V} {U S D T X Y W Z:Set V}

lemma solid_all (cg:G.Connected) (conn:Bicon G):Solid G Set.univ:= by
 refine ⟨G.induceUnivIso.connected_iff.mpr cg,fun v=>?_⟩
 have e:(Set.univ \ {v}:Set V)={w | w≠v}:= by ext;simp
 rw [e]
 exact conn v
variable [Fintype V]

private def Through (G:SimpleGraph V) (a b:V) (T:Set V):Prop :=
 T⊆Away a b∧(G.induce T).Connected∧Touch G a T∧Touch G b T

lemma middle (h:(G.induce U).Connected) (aU:a∈U) (bU:b∈U)
  (l:a≠b) (g:¬ G.Adj a b):∃ R⊆U,Through G a b R:= by
 let S:=U \ {b}
 have aa:a∈S:=⟨aU,l⟩
 have n:b∉part G S a:=fun i=>(part_sub i).2 rfl
 obtain ⟨j,hj,k,x,hx,e⟩:=part_exit h aU bU aa n
 have jb:j=b:= by by_contra d;exact k ⟨hj,d⟩
 subst j
 let T:=S \ {a}
 have i:x∈T:=⟨part_sub hx,fun xa=>g ((show x=a from xa)▸e)⟩
 have c:=part_conn G aa
 have q:=self_part G aa
 have s:part G S a \ {a}⊆T:=Set.sdiff_subset_sdiff part_sub subRefl
 have t:=part_contacts c q hx (show x≠a from i.2)
 exact ⟨part G T x,part_sub.trans (diffSub.trans diffSub),
  fun _ j=>⟨(part_sub j).2,(part_sub j).1.2⟩,part_conn G i,
  t.mono (part_mono G x s),x,self_part G i,e.symm⟩

lemma Solid.avoid (p:Solid G U) (ha:a∈U) (hb:b∈U) (sub:U⊆band G a b) (f:y∈inside G a b)
  (l:a≠b) (t:Through G a b Z) (e:Zᶜ=band G a b) :
  ∃ W⊆Z∪U∪{a,b},Solid G W∧a∈W∧b∈W∧y∉W:= by
 have yn:y∉Z:= by change y∈Zᶜ;rw [e];exact Or.inr f
 have yp:y∉({a,b}:Set V):=fun m=>m.elim (inside_sub f).1 (inside_sub f).2
 by_cases g:G.Adj a b
 ·exact ⟨{a,b},unionR,Solid.single_edge g,Or.inl rfl,Or.inr rfl,yp⟩
 have dis:Disjoint Z U:=disjL.mpr (fun _ i j =>
  (show _∈Zᶜ from e.symm▸sub j) i)
 obtain ⟨R,j,r⟩:=middle (p.2 y) ⟨ha,(inside_sub f).1.symm⟩ ⟨hb,(inside_sub f).2.symm⟩ l g
 have s:R⊆U:=j.trans diffSub
 have ny:y∉R:=fun m=>(j m).2 rfl
 obtain ⟨P,i,u⟩:=pick_route l t.1 t.2.1 t.2.2.1 t.2.2.2
 obtain ⟨Q,k,v⟩:=pick_route l r.1 r.2.1 r.2.2.1 r.2.2.2
 have c:=u.cycle v l (dis.mono i (k.trans s))
 refine ⟨_,unionSub unionR
  ((unionSub (i.trans unionL) ((k.trans s).trans unionR)).trans
   unionL),c,Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),?_⟩
 exact fun j=>j.elim yp (fun k'=>k'.elim (fun w=>yn (i w)) (fun w=>ny (k w)))

lemma large_complement (s:Solid G D) (sub:Dᶜ⊆U)
  (k:2 * U.ncard+2≤ Fintype.card V):Large G D:= by
 have h:=cardMono sub
 have f:=Set.ncard_add_ncard_compl D
 rw [Nat.card_eq_fintype_card] at f
 exact ⟨s,by omega⟩

lemma Link.avoid_local (l:Link G a b) (free:¬ HasK4Minor G) (conn:Bicon G)
  (cg:G.Connected) (n:3≤(core G).ncard)
  (i:X⊆inside G a b) (p:Solid G (band G a b \ X)) (f:y∈inside G a b) :
  ∃ D⊆Xᶜ,Large G D∧y∉D:= by
 obtain ⟨z,hz,az⟩:=spare_core n l.2.2.1
 let Z:=part G (Away a b) z
 have t:Through G a b Z:=⟨part_sub,part_conn G az,
  Frame.live_of_bicon ⟨G,a,b⟩ conn l.2.2.1 z az⟩
 have e:=(l.band_eq free conn n hz az).symm
 have ha:a∈band G a b \ X:=⟨Or.inl (Or.inl rfl),fun h=>(inside_sub (i h)).1 rfl⟩
 have hb:b∈band G a b \ X:=⟨Or.inl (Or.inr rfl),fun h=>(inside_sub (i h)).2 rfl⟩
 obtain ⟨W,s,k,wa,wb,yn⟩:=p.avoid ha hb diffSub f l.2.2.1 t e
 have xu {v:V} (h:v∈Z):v∉X:=fun m =>
  (show v∈Zᶜ from e.symm▸(show v∈band G a b from Or.inr (i m))) h
 have wy:y∉Z:= by change y∈Zᶜ;rw [e];exact Or.inr f
 have sw:W∪Z⊆Xᶜ:= by
  rintro v (h | h)
  ·rcases s h with (u | u) | u
   ·exact xu u
   ·exact u.2
   exact fun j=>u.elim (inside_sub (i j)).1 (inside_sub (i j)).2
  exact xu h
 have c:Solid G (W∪Z):= by
  apply k.close (solid_all cg conn) unionL (Set.subset_univ _)
  intro v hv nv w _ g
  by_cases wZ:w∈Z
  ·exact Or.inr wZ
  have d:=(part_closed G (Away a b) z).boundary (hv.resolve_left nv) wZ g
  exact Or.inl (insSub wa (oneSub.mpr wb) d)
 have sub:(W∪Z)ᶜ⊆inside G a b:= by
  intro v hv
  have j:v∈Zᶜ:=fun w=>hv (Or.inr w)
  rw [e] at j
  exact j.resolve_left (fun m=>hv (Or.inl
   (insSub wa (oneSub.mpr wb) m)))
 exact ⟨_,sw,large_complement c sub (by have:=(l.block free conn n).2;omega),
  fun u=>u.elim yn wy⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G:SimpleGraph V} {a b x y z:V} {U S D T X Y W Z:Set V}

lemma band_replace (s:Solid G (band G a b \ X)) (i:X⊆inside G a b)
  (m:Solid G W) (f:band G a b⊆W):Solid G (W \ X):= by
 apply s.close m (Set.sdiff_subset_sdiff f subRefl) diffSub
 intro v hv nv w hw g
 have u:v∉band G a b:=fun h=>nv ⟨h,hv.2⟩
 have k:v∈Away a b:=⟨fun h=>u (Or.inl (Or.inl h)),fun h=>u (Or.inl (Or.inr h))⟩
 exact ⟨hw,fun h=>u (Or.inr (inside_closed.2 w (i h) v k g.symm))⟩

private def Slack (G:SimpleGraph V) (r:ℕ):Prop :=
 ∀ Y∈pieces G (core G)ᶜ,2 * (Y.ncard+r)+2≤ Fintype.card V

lemma Link.stable (l:Link G a b) (free:¬ HasK4Minor G) (conn:Bicon G)
  (cg:G.Connected) (n:3≤(core G).ncard)
  (i:X⊆inside G a b) (p:Solid G (band G a b \ X))
  (k:Slack G X.ncard):Stable G Xᶜ∧Solid G Xᶜ:= by
 have sa:=solid_all cg conn
 refine ⟨⟨fun _ h j=>(i j).1 h,?_⟩,?_⟩
 ·intro y hy
  by_cases f:y∈inside G a b
  ·exact l.avoid_local free conn cg n i p f
  let Y:=part G (core G)ᶜ y
  have q:Y∈pieces G (core G)ᶜ:=part_piece _ hy
  obtain ⟨_,c,hc,d,hd,t⟩:=core_piece free conn q
  have link:Link G c d:=⟨hc,hd,t.ne,Or.inr ⟨_,q,t⟩⟩
  have s:=(link.strong free conn n).solid_compl conn t.ne
   (show Y∈pieces G (Away c d) from ⟨t.closed,q.2⟩)
  have sub:band G a b⊆Yᶜ:= by
   intro v hv m
   rcases hv with (u | u) | u
   ·exact q.1.1 m (u.symm▸l.1)
   ·exact q.1.1 m ((show v=b from u).symm▸l.2.1)
   exact f ⟨hy,by change Boundary G Y a b;rw [piece_eq q m];exact u.2⟩
  have r:=band_replace p i s sub
  have z:(Yᶜ \ X)ᶜ⊆Y∪X:= by
   intro v hv
   by_contra o
   exact hv ⟨fun j=>o (Or.inl j),fun j=>o (Or.inr j)⟩
  have bnd:=k Y q
  have:=Set.ncard_union_le Y X
  exact ⟨_,fun _ j=>j.2,large_complement r z (by omega),fun j=>j.1 (self_part _ hy)⟩
 ·have h:=band_replace p i sa (Set.subset_univ _)
  rw [show Set.univ \ X=Xᶜ by ext;simp] at h
  exact h
end OMA.SP

namespace OMA.SP

private structure Tile (V:Type) where
 g:SimpleGraph V
 a:V
 b:V
 body:Set V
variable {V:Type}
namespace Tile
variable {A B C:Tile V} {e d:V≃V}

private def flip (A:Tile V):Tile V:=⟨A.g,A.b,A.a,A.body⟩

private def all (A:Tile V):Set V:={A.a,A.b}∪A.body

private def Matches (A B:Tile V) (e:V≃V):Prop :=
 e A.a=B.a∧e A.b=B.b∧e '' A.body=B.body∧OnSet A.g B.g e A.all

lemma Matches.full (m:A.Matches B e):e '' A.all=B.all:= by
 rw [all,all,Set.image_union,Set.image_insert_eq,imgOne,m.1,m.2.1,m.2.2.1]

lemma Matches.inv (m:A.Matches B e):B.Matches A e.symm:= by
 refine ⟨e.symm_apply_eq.mpr m.1.symm,e.symm_apply_eq.mpr m.2.1.symm,?_,?_⟩
 ·rw [← m.2.2.1]
  simp
 ·rw [← m.full]
  exact m.2.2.2.inverse

lemma Matches.trans (m:A.Matches B e) (n:B.Matches C d):A.Matches C (e.trans d):= by
 refine ⟨by simp [m.1,n.1],by simp [m.2.1,n.2.1],?_,?_⟩
 ·rw [← n.2.2.1,← m.2.2.1,Set.image_image];rfl
 intro x hx y hy
 have s:Set.MapsTo e A.all B.all:=Set.mapsTo_iff_image_subset.mpr m.full.subset
 exact (n.2.2.2 _ (s hx) _ (s hy)).trans (m.2.2.2 x hx y hy)

lemma flip_all (A:Tile V):A.flip.all=A.all:= by
 change {A.b,A.a}∪A.body={A.a,A.b}∪A.body
 rw [Set.pair_comm]

lemma Matches.rev (m:A.Matches B e):A.flip.Matches B.flip e:= by
 refine ⟨m.2.1,m.1,m.2.2.1,?_⟩
 rw [flip_all]
 exact m.2.2.2

private instance tileSetoid (V:Type):Setoid (Tile V) where
 r A B:=∃ e,A.Matches B e
 iseqv:=⟨fun _=>⟨Equiv.refl _,rfl,rfl,Set.image_id _,fun _ _ _ _=>Iff.rfl⟩,
  fun ⟨e,h⟩=>⟨e.symm,h.inv⟩,fun ⟨e,h⟩ ⟨d,k⟩=>⟨e.trans d,h.trans k⟩⟩
end Tile

private def Color (V:Type):=Quotient (Tile.tileSetoid V)

private def Tile.color (A:Tile V):Color V:=Quotient.mk _ A

lemma Tile.color_eq {A B:Tile V}:A.color=B.color↔∃ e,A.Matches B e :=
 Quotient.eq

private def Color.flip:Color V→ Color V :=
 Quotient.map Tile.flip (by rintro a b ⟨e,h⟩;exact ⟨e,h.rev⟩)

lemma Color.flip_flip (c:Color V):c.flip.flip=c:= by
 induction c using Quotient.inductionOn with
 | _ A=>rfl

private noncomputable def Color.size:Color V→ℕ :=
 Quotient.lift (fun A:Tile V=>A.body.ncard) (by
  rintro a b ⟨e,h⟩
  rw [← h.2.2.1,cardImg _ e.injective])

lemma Color.size_flip (c:Color V):c.flip.size=c.size:= by
 induction c using Quotient.inductionOn with
 | _ A=>rfl
namespace Tile
variable {A B:Tile V} {e:V≃V} {x y:V}

private def drop (A:Tile V) (p:V × V):Tile V :=
 ⟨A.g,A.a,A.b,A.body \ {p.1,p.2}⟩

private def low (A:Tile V) (x:V):Prop :=
 (A.g.neighborSet x∩A.all).ncard≤2

private def ThinPair (A:Tile V) (p:V × V):Prop :=
 p.1∈A.body∧p.2∈A.body∧(p.1=p.2∨A.g.Adj p.1 p.2)∧A.low p.1∧A.low p.2

private def cuts (A:Tile V):={p | A.ThinPair p∧Solid A.g (A.drop p).all}

private def move (e:V≃V):V × V≃V × V:=Equiv.prodCongr e e

lemma Matches.drop (m:A.Matches B e) (p:V × V) :
  (A.drop p).Matches (B.drop (move e p)) e:= by
 refine ⟨m.1,m.2.1,?_,m.2.2.2.mono ?_⟩
 ·change e '' (A.body \ {p.1,p.2})=B.body \ {e p.1,e p.2}
  rw [imgDiff e.injective,m.2.2.1,Set.image_insert_eq,imgOne]
 exact Set.union_subset_union subRefl diffSub

lemma Matches.low (m:A.Matches B e) (hx:x∈A.body):A.low x↔B.low (e x):= by
 have s:e '' (A.g.neighborSet x∩A.all)=B.g.neighborSet (e x)∩B.all:= by
  ext z
  obtain ⟨y,rfl⟩:=e.surjective z
  have im (U:Set V):e y∈e '' U↔y∈U:= by simp
  rw [im,Set.mem_inter_iff,Set.mem_inter_iff,← m.full,im]
  exact and_congr_left fun h=>(m.2.2.2 x (Or.inr hx) y h).symm
 unfold Tile.low
 rw [← s,cardImg _ e.injective]

lemma Matches.pair (m:A.Matches B e) {p:V × V} (h:A.ThinPair p) :
  B.ThinPair (move e p):= by
 have s:Set.MapsTo e A.body B.body:=Set.mapsTo_iff_image_subset.mpr m.2.2.1.subset
 exact ⟨s h.1,s h.2.1,h.2.2.1.imp (congrArg e)
  (m.2.2.2 _ (Or.inr h.1) _ (Or.inr h.2.1)).mpr,
  (m.low h.1).mp h.2.2.2.1,(m.low h.2.1).mp h.2.2.2.2⟩

lemma Matches.cut (m:A.Matches B e) {p:V × V} (h:p∈A.cuts) :
  move e p∈B.cuts:= by
 refine ⟨m.pair h.1,?_⟩
 rw [← (m.drop p).full]
 exact h.2.image (m.drop p).2.2.2

lemma Matches.cuts (m:A.Matches B e):Set.BijOn (move e) A.cuts B.cuts:= by
 refine ⟨fun _ h=>m.cut h,(move e).injective.injOn,?_⟩
 intro p hp
 exact ⟨_,m.inv.cut hp,(move e).apply_symm_apply p⟩

lemma flip_drop (A:Tile V) (p:V × V):(A.flip.drop p)=(A.drop p).flip:=rfl

lemma flip_pair (A:Tile V) (p:V × V):A.flip.ThinPair p↔A.ThinPair p:= by
 unfold ThinPair low
 rw [flip_all]
 rfl

lemma flip_cuts (A:Tile V):A.flip.cuts=A.cuts:= by
 ext p
 simp only [cuts,Set.mem_ofPred_eq,flip_pair,flip_drop,flip_all]
 rfl

lemma drop_smaller [Finite V] {p:V × V} (h:A.ThinPair p) :
  (A.drop p).body.ncard< A.body.ncard :=
 cardLt ⟨diffSub,fun f=>(f h.1).2 (Or.inl rfl)⟩
end Tile
end OMA.SP

namespace OMA.SP.Color
open Classical
variable {V:Type} {a b c:Color V}

private def Next (a b:Color V):Prop :=
 ∃ A:Tile V,∃ p∈A.cuts,A.color=a∧(A.drop p).color=b

lemma Next.flip (h:a.Next b):a.flip.Next b.flip:= by
 obtain ⟨A,p,hp,rfl,rfl⟩:=h
 exact ⟨A.flip,p,by rw [Tile.flip_cuts];exact hp,rfl,rfl⟩

lemma Next.present {A:Tile V} (h:A.color.Next b) :
  ∃ p∈A.cuts,(A.drop p).color=b:= by
 obtain ⟨B,q,hq,e,rfl⟩:=h
 obtain ⟨d,m⟩:=Tile.color_eq.mp e
 exact ⟨_,m.cut hq,(Tile.color_eq.mpr ⟨d,m.drop q⟩).symm⟩

lemma Next.smaller [Finite V] (h:a.Next b):b.size< a.size:= by
 obtain ⟨A,p,hp,rfl,rfl⟩:=h
 exact Tile.drop_smaller hp.1

private def Last (a:Color V):Prop:=∀ b,¬ a.Next b

lemma Last.flip (h:a.Last):a.flip.Last:= by
 intro b k
 have t:=k.flip
 rw [flip_flip] at t
 exact h _ t

private inductive Cost:Color V→ℕ→ Prop where
| base {a:Color V}:a.Last→ Cost a (1+a.size/2)
| step {a b:Color V} {n:ℕ}:a.Next b→ Cost b n→ Cost a n

lemma Cost.flip {n:ℕ} (h:Cost a n):Cost a.flip n:= by
 induction h with
 | base l=>simpa only [size_flip] using Cost.base l.flip
 | step t _ ih=>exact Cost.step t.flip ih
variable [Finite V]

lemma cost_exists (a:Color V):∃ n,Cost a n:= by
 induction a using WellFounded.induction (measure (@size V)).wf with
 | h a ih =>
  by_cases k:a.Last
  ·exact ⟨_,Cost.base k⟩
  unfold Last at k
  push Not at k
  obtain ⟨b,t⟩:=k
  obtain ⟨n,c⟩:=ih b t.smaller
  exact ⟨n,Cost.step t c⟩

private noncomputable def width (a:Color V):ℕ:=Nat.find (cost_exists a)

lemma has_width (a:Color V):Cost a a.width:=Nat.find_spec (cost_exists a)

lemma Cost.bound {n:ℕ} (h:Cost a n):a.width≤ n:=Nat.find_min' (cost_exists a) h

lemma width_flip (a:Color V):a.flip.width=a.width:= by
 have t:=(has_width a.flip).flip
 rw [flip_flip] at t
 exact le_antisymm (has_width a).flip.bound t.bound

lemma Next.bound (h:a.Next b):a.width≤ b.width:=(Cost.step h (has_width b)).bound

lemma Last.width (l:a.Last):a.width=1+a.size/2:= by
 have m {b:Color V} {n:ℕ} (h:Cost b n) (k:b.Last):n=1+b.size/2:= by
  cases h with
  | base _=>rfl
  | step t _=>exact (k _ t).elim
 exact m (has_width a) l

lemma width_pos (a:Color V):0< a.width:= by
 have m {b:Color V} {n:ℕ} (h:Cost b n):0< n:= by
  induction h with
  | base _=>omega
  | step _ _ ih=>exact ih
 exact m (has_width a)

lemma width_zero (h:a.size=0):a.width=1:= by
 have l:a.Last:=fun _ k=>by have:=k.smaller;omega
 rw [l.width,h]

lemma optimal (n:¬ a.Last):∃ b,a.Next b∧b.width=a.width:= by
 have m {b:Color V} {j:ℕ} (h:Cost b j) (k:¬ b.Last) :
   ∃ c,b.Next c∧c.width≤ j:= by
  cases h with
  | base l=>exact (k l).elim
  | step t f=>exact ⟨_,t,f.bound⟩
 obtain ⟨b,t,h⟩:=m (has_width a) n
 exact ⟨b,t,le_antisymm h t.bound⟩
end OMA.SP.Color
namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d v w x y z:V}
 {X:Set V} {p:V × V}

private structure Net (G:SimpleGraph V):Prop where
 free:¬ HasK4Minor G
 conn:Bicon G
 cg:G.Connected
 many:3≤(core G).ncard
 min:∀ x,2≤(G.neighborSet x).ncard
 high:NearHigh G

private def tile (G:SimpleGraph V) (a b:V):Tile V:=⟨G,a,b,inside G a b⟩

lemma tile_flip (G:SimpleGraph V) (a b:V):(tile G a b).flip=tile G b a:= by
 unfold tile Tile.flip
 dsimp
 rw [inside_flip]

private def erased (p:V × V):Set V:={p.1,p.2}

omit [Fintype V] in
lemma erased_image (e:V≃V) (p:V × V):e '' erased p=erased (Tile.move e p):= by
 rw [erased,Set.image_insert_eq,imgOne]
 rfl

omit [Fintype V] in
lemma erased_size (p:V × V):(erased p).ncard≤2:= by
 by_cases h:p.1=p.2
 ·simp [erased,h]
 ·exact (cardTwo h).le

lemma drop_all (h:erased p⊆inside G a b) :
  ((tile G a b).drop p).all=band G a b \ erased p:= by
 change ({a,b}:Set V)∪(inside G a b \ erased p)=_
 ext x
 constructor
 ·rintro (m | m)
  ·exact ⟨Or.inl m,fun j=>m.elim (inside_sub (h j)).1 (inside_sub (h j)).2⟩
  ·exact ⟨Or.inr m.1,m.2⟩
 intro m
 exact m.1.imp_right (fun t=>⟨t,m.2⟩)

lemma inside_neighbor (hx:x∈inside G a b):G.neighborSet x⊆band G a b:= by
 intro w hw
 by_cases wa:w=a
 ·exact Or.inl (Or.inl wa)
 by_cases wb:w=b
 ·exact Or.inl (Or.inr wb)
 exact Or.inr (inside_closed.2 _ hx _ ⟨wa,wb⟩ hw)

lemma tile_low (hx:x∈inside G a b) :
  (tile G a b).low x↔(G.neighborSet x).ncard≤2:= by
 change (G.neighborSet x∩band G a b).ncard≤2↔_
 rw [Set.inter_eq_self_of_subset_left (inside_neighbor hx)]

private def Light (G:SimpleGraph V) (p:V × V):Prop :=
 (p.1=p.2∨G.Adj p.1 p.2)∧(G.neighborSet p.1).ncard≤2 ∧
  (G.neighborSet p.2).ncard≤2

lemma thin_iff :
  (tile G a b).ThinPair p↔erased p⊆inside G a b∧Light G p:= by
 constructor
 ·intro h
  exact ⟨insSub h.1 (oneSub.mpr h.2.1),h.2.2.1,
   (tile_low h.1).mp h.2.2.2.1,(tile_low h.2.1).mp h.2.2.2.2⟩
 rintro ⟨i,f,g,k⟩
 have v:=i (Set.mem_insert _ _)
 have w:=i (show p.2∈erased p from Or.inr rfl)
 exact ⟨v,w,f,(tile_low v).mpr g,(tile_low w).mpr k⟩

lemma Narrow.light (h:Narrow G a b X) (high:NearHigh G) :
  ∃ p,X=erased p∧Light G p:= by
 obtain ⟨v,hv,ev⟩:=h.left
 obtain ⟨w,hw,ew⟩:=h.right
 have e:=h.ends high hv ev hw ew
 refine ⟨(v,w),e,?_,narrow_degrees G _ _ _ h _ hv,narrow_degrees G _ _ _ h _ hw⟩
 by_cases vw:v=w
 ·exact Or.inl vw
 obtain ⟨z,hz,f⟩:=(h.tail hv ev hw ew vw).2
 have zX:=hz.1
 rw [e] at zX
 have zw:z=w:=zX.resolve_left hz.2
 exact Or.inr (zw▸f)

lemma tile_last (net:Net G) (h:(tile G a b).color.Last):¬ Reducible G a b:= by
 intro r
 obtain ⟨X,i,s,c,d,_,_,_,k⟩:=r.ear net.free net.conn
 obtain ⟨p,rfl,t⟩:=k.light net.high
 exact h _ ⟨tile G a b,p,⟨thin_iff.mpr ⟨i,t⟩,by rw [drop_all i];exact s⟩,rfl,rfl⟩

lemma Light.sub_piece (h:Light G p) (m:p.1∉core G) (n:p.2∉core G) :
  erased p⊆part G (core G)ᶜ p.1:= by
 have t:=self_part G (show p.1∈(core G)ᶜ from m)
 refine insSub t (oneSub.mpr ?_)
 rcases h.1 with e | g
 ·rw [← e];exact t
 exact part_edge t n g

lemma Light.inside (h:Light G p) (net:Net G) (m:core G⊆(erased p)ᶜ) :
  ∃ a b,Link G a b∧erased p⊆SP.inside G a b:= by
 have t:=h.sub_piece (fun u=>m u (Or.inl rfl)) (fun u=>m u (Or.inr rfl))
 have p1:=part_piece G (show p.1∈(core G)ᶜ from fun u=>m u (Or.inl rfl))
 obtain ⟨_,a,ha,b,hb,k⟩:=core_piece net.free net.conn p1
 exact ⟨a,b,⟨ha,hb,k.ne,Or.inr ⟨_,p1,k⟩⟩,t.trans (to_inside p1 k)⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d v w x y z:V}
 {e:V≃V} {X:Set V} {p:V × V}

lemma light_neighbor (he:OnSet G H e {z | z≠v}) (hw:G.Adj v w)
  (m:2≤(H.neighborSet (e w)).ncard) (l:(G.neighborSet w).ncard≤2) :
  H.Adj (e v) (e w)∧(H.neighborSet (e w)).ncard≤2:= by
 have k:e '' (G.neighborSet w \ {v})=H.neighborSet (e w) \ {e v}:= by
  ext u
  obtain ⟨y,rfl⟩:=e.surjective u
  have im (S:Set V):e y∈e '' S↔y∈S:= by simp
  rw [im,Set.mem_sdiff,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_singleton_iff,
   e.injective.eq_iff]
  exact and_congr_left (fun h=>(he w hw.ne' y h).symm)
 have t:=cardErase
  (show v∈G.neighborSet w from hw.symm) (finSet _)
 rw [← cardImg _ e.injective,k] at t
 have adj:e v∈H.neighborSet (e w):= by
  by_contra n
  rw [eraseEq n] at t
  omega
 have j:=cardErase adj (finSet _)
 exact ⟨(show H.Adj (e w) (e v) from adj).symm,by omega⟩

private structure Couple (G H:SimpleGraph V) where
 left:Net G
 right:Net H
 k:(core G).ncard=(core H).ncard
 box:V × V≃V × V
 iso:∀ p,Light G p→ Light H (box p) ∧
  ∃ e:V≃V,Tile.move e p=box p∧OnSet G H e (erased p)ᶜ
 rev:∀ q,Light H q→ Light G (box.symm q) ∧
  ∃ e:V≃V,Tile.move e q=box.symm q∧OnSet H G e (erased q)ᶜ

private def Couple.symm (m:Couple G H):Couple H G :=
 ⟨m.right,m.left,m.k.symm,m.box.symm,m.rev,m.iso⟩

lemma Light.transfer (n:Net H) (h:Light G p) (he:OnSet G H e {z | z≠p.1})
  (l:(G.neighborSet p.1).ncard=(H.neighborSet (e p.1)).ncard) :
  Light H (Tile.move e p):= by
 have m:(H.neighborSet (e p.1)).ncard≤2:=l▸h.2.1
 change (e p.1=e p.2∨H.Adj (e p.1) (e p.2))∧_∧(H.neighborSet (e p.2)).ncard≤2
 rcases h.1 with a | a
 ·exact ⟨Or.inl (congrArg _ a),m,by rw [← a];exact m⟩
 obtain ⟨i,j⟩:=light_neighbor he a (n.min _) h.2.2
 exact ⟨Or.inr i,m,j⟩

lemma couple_exists (net:Net G) (nh:Net H) (hn:3≤ Fintype.card V) (hd:SameDeck G H) :
  Nonempty (Couple G H):= by
 have eq:=core_size hd
 obtain ⟨σ,h⟩:=hd
 choose f hf he using fun x=>extendCard (h x)
 let box:V × V≃V × V:={
  toFun:=fun p=>(σ p.1,f p.1 p.2)
  invFun:=fun p=>(σ.symm p.1,(f (σ.symm p.1)).symm p.2)
  left_inv:= by rintro ⟨v,w⟩;simp
  right_inv:= by rintro ⟨v,w⟩;simp }
 have m (p:V × V):Tile.move (f p.1) p=box p:=Prod.ext (hf p.1) rfl
 have l (x:V):(G.neighborSet x).ncard=(H.neighborSet (f x x)).ncard:= by
  rw [hf,deg_eq hn σ h]
 refine ⟨net,nh,eq,box,?_,?_⟩
 ·intro p hp
  rw [← m]
  exact ⟨hp.transfer nh (he p.1) (l _),f p.1,rfl,(he p.1).mono (fun _ i q=>i (Or.inl q))⟩
 ·intro q
  obtain ⟨p,rfl⟩:=box.surjective q
  rw [box.symm_apply_apply,← m]
  intro j
  have e:OnSet H G (f p.1).symm {z | z≠f p.1 p.1}:= by
   apply (he p.1).inverse.mono
   intro z hz
   exact ⟨_,fun k=>hz ((f p.1).symm_apply_eq.mp k),(f p.1).apply_symm_apply _⟩
  have r:Tile.move (f p.1).symm (Tile.move (f p.1) p)=p:=(Tile.move _).symm_apply_apply p
  have g:=j.transfer net e (by
   change (H.neighborSet (f p.1 p.1)).ncard =
    (G.neighborSet ((f p.1).symm (f p.1 p.1))).ncard
   rw [Equiv.symm_apply_apply,l])
  rw [r] at g
  exact ⟨g,_,r,e.mono (fun _ i u=>i (Or.inl u))⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d v w x y z:V}
 {e:V≃V} {W U X Y Z D R:Set V}

private def watch (G:SimpleGraph V) (D:Set V):={v∈D | ∀ U⊆D,Large G U→ v∈U}

lemma watch_core (h:core G⊆D):core G⊆watch G D :=
 fun _ m=>⟨h m,fun _ _ k=>k.sub m⟩

lemma watch_image (m:OnSet G H e D):e '' watch G D=watch H (e '' D):= by
 have push {A B:SimpleGraph V} {f:V≃V} {S:Set V} (t:OnSet A B f S) :
   watch B (f '' S)⊆f '' watch A S:= by
  intro y h
  obtain ⟨x,hx,rfl⟩:=h.1
  refine ⟨x,⟨hx,fun U s l=>?_⟩,rfl⟩
  have i:=h.2 _ (Set.image_mono s) (l.image (t.mono s))
  simpa using i
 have k:=push m.inverse
 rw [Equiv.symm_image_image] at k
 refine setEq ?_ (push m)
 simpa using Set.image_mono (f:=e) k

lemma Solid.route_through (s:Solid G D) (aD:a∈D) (bD:b∈D)
  (ab:a≠b) (zD:z∈D) (az:z∈Away a b) :
  Through G a b (part G (D∩Away a b) z):= by
 have meet {x y:V} (xy:x≠y) (hx:x∈D) (xz:z∈Away x y) :
   Touch G x (part G (D∩Away x y) z):= by
  have p:z∈D∩Away x y:=⟨zD,xz⟩
  have n:x∉part G (D∩Away x y) z:=fun i=>(part_sub i).2.1 rfl
  obtain ⟨q,hq,k,j,hj,e⟩:=part_exit (s.2 y) ⟨zD,xz.2⟩ ⟨hx,xy⟩ p n
  have qx:q=x:= by by_contra f;exact k ⟨hq.1,f,hq.2⟩
  exact ⟨j,hj,qx▸e.symm⟩
 refine ⟨fun _ h=>(part_sub h).2,part_conn G ⟨zD,az⟩,meet ab aD az,?_⟩
 rw [away_comm]
 exact meet ab.symm bD ⟨az.2,az.1⟩

lemma Through.enclose (s:Solid G D) (f:Solid G W)
  (i:W⊆D) (m:W⊆Yᶜ) (c:ClosedIn G (Away a b) Y)
  (ha:a∈W) (hb:b∈W):Solid G (D \ Y):= by
 apply f.close (D:=D \ Y) s (fun _ j=>⟨i j,m j⟩) diffSub
 intro v hv nv w hw g
 refine ⟨hw,fun j=>nv ?_⟩
 exact insSub ha (oneSub.mpr hb) (c.boundary j hv.2 g.symm)

lemma Through.union_solid (h:Through G a b R) (t:Through G a b Z)
  (ab:a≠b) (d:Disjoint Z R) :
  ∃ W⊆{a,b}∪(Z∪R),Solid G W∧a∈W∧b∈W:= by
 obtain ⟨P,i,u⟩:=pick_route ab t.1 t.2.1 t.2.2.1 t.2.2.2
 obtain ⟨Q,k,v⟩:=pick_route ab h.1 h.2.1 h.2.2.1 h.2.2.2
 exact ⟨_,Set.union_subset_union subRefl (Set.union_subset_union i k),u.cycle v ab (d.mono i k),
  Or.inl (Or.inl rfl),Or.inl (Or.inr rfl)⟩

lemma Link.clean (l:Link G a b) (net:Net G)
  (s:Solid G D) (cov:core G⊆D) (sub:inside G a b⊆D)
  (p:Y∈pieces G (core G)ᶜ) (f:Boundary G Y a b):Solid G (D \ Y):= by
 have aa:=cov l.1
 have bb:=cov l.2.1
 have i:({a,b}:Set V)⊆D:=insSub aa (oneSub.mpr bb)
 have m:({a,b}:Set V)⊆Yᶜ:=fun _ h v=>h.elim (f.sub v).1 (f.sub v).2
 by_cases e:G.Adj a b
 ·exact Through.enclose s (Solid.single_edge e) i m f.closed (Or.inl rfl) (Or.inr rfl)
 obtain ⟨z,hz,az⟩:=spare_core net.many f.ne
 let Z:=part G (D∩Away a b) z
 have t:Through G a b Z:=s.route_through aa bb f.ne (cov hz) az
 have o:Disjoint Z (inside G a b):= by
  rw [disjL]
  intro w hw iw
  have k:w∈part G (Away a b) z:=part_mono G z Set.inter_subset_right hw
  exact (inside_closed.step iw (part_rev k)).1 hz
 obtain ⟨R,q,k,d⟩:=l.alternative net.free net.conn net.many e p f
 have r:Through G a b R:=⟨k.sub,q.2,k.left,k.right⟩
 obtain ⟨W,j,c,wa,wb⟩:=r.union_solid t f.ne (o.mono_right (to_inside q k))
 have zD:Z⊆D:=part_sub.trans Set.inter_subset_left
 have zY:Z⊆Yᶜ:=fun _ h y=>disjL.mp o h (to_inside p f y)
 have rY:R⊆Yᶜ:=fun _ h=>disjL.mp d.symm h
 exact Through.enclose s c
  (j.trans (unionSub i (unionSub zD ((to_inside q k).trans sub))))
  (j.trans (unionSub m (unionSub zY rY))) f.closed wa wb

lemma Link.outside_watch (l:Link G a b) (net:Net G) (s:Solid G Xᶜ) (cov:core G⊆Xᶜ)
  (k:Slack G X.ncard) (sub:inside G a b⊆Xᶜ) :
  inside G a b⊆(watch G Xᶜ)ᶜ:= by
 intro y hy t
 let Y:=part G (core G)ᶜ y
 have q:Y∈pieces G (core G)ᶜ:=part_piece G hy.1
 have c:=l.clean net s cov sub q hy.2
 have z:(Xᶜ \ Y)ᶜ⊆Y∪X:= by
  intro v hv
  by_contra o
  exact hv ⟨fun j=>o (Or.inr j),fun j=>o (Or.inl j)⟩
 have bnd:=k Y q
 have:=Set.ncard_union_le Y X
 have u:=t.2 _ diffSub (large_complement c z (by omega))
 exact u.2 (self_part _ hy.1)
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G:SimpleGraph V} {a b c d v w x y z:V}
 {W U X Y Z D R:Set V}

lemma Through.locate (h:Through G a b R) (net:Net G) (l:Link G a b)
  (i:R⊆(core G)ᶜ):R⊆inside G a b:= by
 intro x hx
 have s:=component_in h.2.1 i hx
 exact ⟨i hx,boundary_of_piece net.free net.conn (part_piece _ (i hx)) l.1 l.2.1 l.2.2.1
  (h.2.2.1.mono s) (h.2.2.2.mono s)⟩

lemma Link.passage (l:Link G a b) (net:Net G) (g:¬ G.Adj a b) (t:Large G U) :
  ∃ R⊆inside G a b,Through G a b R∧R⊆U:= by
 obtain ⟨z,m,n⟩:=extra_link net.free net.conn net.many l
 let S:=(U \ {z})∩fan G a
 have sa:a∈S:=⟨⟨t.sub l.1,m.2.2.1⟩,Or.inl rfl⟩
 have sb:b∉part G S a :=
  fun h=>(part_sub h).2.elim l.2.2.1.symm (fun i=>i.1 l.2.1)
 have bu:b∈U \ {z}:=⟨t.sub l.2.1,n.symm⟩
 obtain ⟨j,hj,k,i,hi,e⟩:=part_exit (t.1.2 z) sa.1 bu sa sb
 have h:=fan_edge net.free net.conn l.1 (part_sub hi).2 (fun u=>k ⟨hj,u⟩) e
 have jb:j=b:=(link_at_most_two net.free net.conn l m n.symm h).resolve_right hj.2
 subst j
 have p:=SimpleGraph.connected_induce_union (part_conn G sa).preconnected
  (conn_single G b).preconnected hi (Set.mem_singleton b) e
 obtain ⟨R,r,f⟩:=middle p (Or.inl (self_part G sa)) (Or.inr rfl) l.2.2.1 g
 have sub:R⊆S:=fun _ u=>part_sub ((r u).resolve_right (f.1 u).2)
 have i:R⊆(core G)ᶜ:= by
  intro x hx
  exact ((sub hx).2.resolve_left (f.1 hx).1).1
 exact ⟨R,f.locate net l i,f,fun _ u=>(sub u).1.1⟩

lemma Link.avoid_path (l:Link G a b) (net:Net G)
  (i:X⊆inside G a b) (f:y∈inside G a b)
  (path:G.Adj a b∨∃ R⊆inside G a b,Through G a b R∧R⊆Xᶜ∧y∉R) :
  y∉watch G Xᶜ:= by
 obtain ⟨z,hz,az⟩:=spare_core net.many l.2.2.1
 let Z:=part G (Away a b) z
 have t:Through G a b Z:=⟨part_sub,part_conn G az,
  Frame.live_of_bicon ⟨G,a,b⟩ net.conn l.2.2.1 z az⟩
 have e:=(l.band_eq net.free net.conn net.many hz az).symm
 have dz:Disjoint Z (inside G a b):=disjL.mpr fun v h j =>
  (show v∈Zᶜ from e.symm▸(show v∈band G a b from Or.inr j)) h
 have q (w:V) (hw:w∈inside G a b):w∉({a,b}:Set V) :=
  fun m=>m.elim (inside_sub hw).1 (inside_sub hw).2
 have yp:=q _ f
 have xp:({a,b}:Set V)⊆Xᶜ:=fun w h j=>q w (i j) h
 have yz:=disjL.mp dz.symm f
 have xz:Z⊆Xᶜ:=fun _ h j=>disjL.mp dz h (i j)
 have aux:∃ W⊆Xᶜ,Solid G W∧a∈W∧b∈W∧y∉W:= by
  rcases path with g | ⟨R,s,r,rx,ry⟩
  ·exact ⟨_,xp,Solid.single_edge g,Or.inl rfl,Or.inr rfl,yp⟩
  obtain ⟨W,u,h,m,n⟩:=r.union_solid t l.2.2.1 (dz.mono_right s)
  exact ⟨W,u.trans (unionSub xp (unionSub xz rx)),h,m,n,
   fun j=>(u j).elim yp (fun v=>v.elim yz ry)⟩
 obtain ⟨W,u,h,m,n,j⟩:=aux
 have c:Solid G (W∪Z):= by
  apply h.close (solid_all net.cg net.conn) unionL (Set.subset_univ _)
  intro v hv nv w _ g
  by_cases wz:w∈Z
  ·exact Or.inr wz
  have d:=(part_closed G (Away a b) z).boundary (hv.resolve_left nv) wz g
  exact Or.inl (insSub m (oneSub.mpr n) d)
 have sub:(W∪Z)ᶜ⊆inside G a b:= by
  intro v hv
  have k:v∈Zᶜ:=fun w=>hv (Or.inr w)
  rw [e] at k
  exact k.resolve_left (fun s=>hv (Or.inl (insSub m (oneSub.mpr n) s)))
 have bound:=(l.block net.free net.conn net.many).2
 intro r
 exact (r.2 _ (unionSub u xz) (large_complement c sub (by omega))).elim j yz

lemma Link.watched (l:Link G a b) (net:Net G)
  (i:X⊆inside G a b) (f:y∈inside G a b \ X) :
  y∈watch G Xᶜ↔¬ G.Adj a b ∧
  ∀ R⊆inside G a b,Through G a b R→ R⊆Xᶜ→ y∈R:= by
 refine ⟨fun h=>⟨fun e=>l.avoid_path net i f.1 (Or.inl e) h,?_⟩,?_⟩
 ·intro R s p k
  by_contra n
  exact l.avoid_path net i f.1 (Or.inr ⟨R,s,p,k,n⟩) h
 rintro ⟨g,t⟩
 refine ⟨f.2,fun U u h=>?_⟩
 obtain ⟨R,s,p,k⟩:=l.passage net g h
 exact k (t R s p (k.trans u))
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d u v w x y z:V}
 {e:V≃V} {W U X Y Z D R:Set V} {p q:V × V}

omit [Fintype V] in
lemma SamePair.rev (h:SamePair a b c d):SamePair c d a b:= by
 rcases h with ⟨i,j⟩ | ⟨i,j⟩
 ·exact Or.inl ⟨i.symm,j.symm⟩
 ·exact Or.inr ⟨j.symm,i.symm⟩

lemma SamePair.eq_inside (h:SamePair a b c d) (G:SimpleGraph V) :
  inside G a b=inside G c d:= by
 rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·rfl
 ·exact inside_flip

private def dirs (G:SimpleGraph V):={p:V × V | Link G p.1 p.2∧(inside G p.1 p.2).Nonempty}

private def others (G:SimpleGraph V) (a b:V):=dirs G \ {(a,b),(b,a)}

lemma others_iff:(x,y)∈others G a b ↔
  Link G x y∧(inside G x y).Nonempty∧¬ SamePair x y a b:= by
 simp only [others,dirs,SamePair,Set.mem_sdiff,Set.mem_ofPred_eq,Set.mem_insert_iff,
  Set.mem_singleton_iff,Prod.mk.injEq,and_assoc]

lemma others_count (l:Link G a b) (i:(inside G a b).Nonempty) :
  (others G a b).ncard+2=(dirs G).ncard:= by
 have s:({(a,b),(b,a)}:Set (V × V))⊆dirs G :=
  insSub ⟨l,i⟩ (oneSub.mpr ⟨l.symm,by rw [inside_flip];exact i⟩)
 have n:(a,b)≠(b,a):=fun k=>l.2.2.1 (congrArg Prod.fst k)
 rw [others,Set.ncard_sdiff s,cardTwo n]
 have j:=cardMono s
 rw [cardTwo n] at j
 omega

private structure Strike (G:SimpleGraph V) (a b:V) (p:V × V):Prop where
 net:Net G
 link:Link G a b
 sub:erased p⊆inside G a b
 light:Light G p
 solid:Solid G (erased p)ᶜ
 slack:Slack G (erased p).ncard
namespace Strike

lemma cov (h:Strike G a b p):core G⊆(erased p)ᶜ :=
 fun _ u m=>(h.sub m).1 u

lemma old (h:Strike G a b p):core G⊆watch G (erased p)ᶜ:=watch_core h.cov

lemma some (h:Strike G a b p):(inside G a b).Nonempty:=⟨p.1,h.sub (Or.inl rfl)⟩

lemma count (h:Strike G a b p):(others G a b).ncard+2=(dirs G).ncard :=
 others_count h.link h.some

lemma untouched (h:Strike G a b p) (n:¬ SamePair x y a b) :
  inside G x y⊆(erased p)ᶜ :=
 fun _ m i=>n (inside_unique m (h.sub i))

lemma spare (h:Strike G a b p) (l:Link G x y) (n:¬ SamePair x y a b) :
  inside G x y⊆(erased p)ᶜ \ watch G (erased p)ᶜ :=
 fun _ m=>⟨h.untouched n m,l.outside_watch h.net h.solid h.cov h.slack (h.untouched n) m⟩

lemma new (h:Strike G a b p) (w:x∈watch G (erased p)ᶜ) (n:x∉core G) :
  x∈inside G a b \ erased p:= by
 obtain ⟨i,j,l,m⟩:=in_some_inside h.net.free h.net.conn n
 have e:SamePair i j a b:= by by_contra t;exact (h.spare l t m).2 w
 exact ⟨e.eq_inside G▸m,w.1⟩

private def Full (G:SimpleGraph V) (a b:V) (p:V × V):Prop :=
 inside G a b \ erased p⊆watch G (erased p)ᶜ

lemma full_eq (h:Strike G a b p) (f:Full G a b p) :
  watch G (erased p)ᶜ=core G∪(inside G a b \ erased p):= by
 refine setEq ?_ (unionSub h.old f)
 intro x hx
 by_cases n:x∈core G
 ·exact Or.inl n
 exact Or.inr (h.new hx n)

lemma uncovered (h:Strike G a b p) (f:Full G a b p)
  (m:x∈(erased p)ᶜ \ watch G (erased p)ᶜ) :
  ∃ i j,(i,j)∈others G a b∧x∈inside G i j:= by
 obtain ⟨i,j,l,k⟩:=in_some_inside h.net.free h.net.conn (x:=x) (fun n=>m.2 (h.old n))
 refine ⟨i,j,others_iff.mpr ⟨l,⟨x,k⟩,?_⟩,k⟩
 exact fun s=>m.2 (f ⟨s.eq_inside G▸k,m.1⟩)

lemma limit (h:Strike G a b p) (f:Full G a b p)
  (hy:y∈watch G (erased p)ᶜ) (m:x∈(erased p)ᶜ \ watch G (erased p)ᶜ)
  (g:G.Adj y x):y∈core G:= by
 by_contra n
 have u:=h.new hy n
 have ax:x∈Away a b :=
  ⟨fun t=>m.2 (t.symm▸h.old h.link.1),fun t=>m.2 (t.symm▸h.old h.link.2.1)⟩
 exact m.2 (f ⟨inside_closed.2 y u.1 x ax g,m.1⟩)
end Strike

private structure Compare (G H:SimpleGraph V) (p q:V × V) (e:V≃V):Prop where
 mark:Tile.move e p=q
 edges:OnSet G H e (erased p)ᶜ
namespace Compare

omit [Fintype V] in
lemma del (m:Compare G H p q e):e '' erased p=erased q:= by rw [erased_image,m.mark]

omit [Fintype V] in
lemma rest (m:Compare G H p q e):e '' (erased p)ᶜ=(erased q)ᶜ:= by
 rw [Equiv.image_compl,m.del]

omit [Fintype V] in
lemma inv (m:Compare G H p q e):Compare H G q p e.symm:= by
 refine ⟨?_,?_⟩
 ·rw [← m.mark]
  exact (Tile.move e).symm_apply_apply _
 ·rw [← m.rest]
  exact m.edges.inverse

lemma common (m:Compare G H p q e) :
  e '' watch G (erased p)ᶜ=watch H (erased q)ᶜ:= by
 rw [watch_image m.edges,m.rest]

lemma cout (m:Compare G H p q e) :
  e '' ((erased p)ᶜ \ watch G (erased p)ᶜ)=(erased q)ᶜ \ watch H (erased q)ᶜ:= by
 rw [imgDiff e.injective,m.rest,m.common]

lemma carrier (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (f:Strike.Full H c d q) (i:(x,y)∈others G a b) :
  (e x,e y)∈others H c d∧e '' inside G x y⊆inside H (e x) (e y):= by
 obtain ⟨l,⟨w,hw⟩,n⟩:=others_iff.mp i
 have img:e '' inside G x y⊆(erased q)ᶜ \ watch H (erased q)ᶜ :=
  (Set.image_mono (h.spare l n)).trans m.cout.subset
 have old {v:V} (j:v∈core G) (p:Touch G v (inside G x y)) :
   e v∈core H:= by
  have k:=p.image (h.untouched n) m.edges (h.cov j)
  obtain ⟨z,hz,ez⟩:=k
  exact t.limit f (m.common.subset (imageMem _ (h.old j))) (img hz) ez
 have sub {z:V} (j:z∈inside G x y):part G (core G)ᶜ z⊆inside G x y :=
  to_inside (part_piece G j.1) j.2
 have u:=old l.1 (hw.2.left.mono (sub hw))
 have v:=old l.2.1 (hw.2.right.mono (sub hw))
 have lift:e '' inside G x y⊆inside H (e x) (e y):= by
  rintro _ ⟨z,j,rfl⟩
  have a:=sub j
  have s:=a.trans (h.untouched n)
  have tx:=j.2.left.image s m.edges (h.cov l.1)
  have ty:=j.2.right.image s m.edges (h.cov l.2.1)
  have k:e '' part G (core G)ᶜ z⊆(core H)ᶜ:=fun _ r p =>
   (img (Set.image_mono a r)).2 (t.old p)
  have g:=imageMem e (self_part G (show z∈(core G)ᶜ from j.1))
  have ne:=(m.edges.mono s).iso.some.connected_iff.mp (part_conn G (show z∈(core G)ᶜ from j.1))
  have j':=component_in ne k g
  exact ⟨k g,boundary_of_piece t.net.free t.net.conn (part_piece _ (k g)) u v
   (e.injective.ne l.2.2.1) (tx.mono j') (ty.mono j')⟩
 have ew:=imageMem e hw
 have z:=lift ew
 refine ⟨others_iff.mpr ⟨⟨u,v,e.injective.ne l.2.2.1,Or.inr ⟨_,part_piece _ z.1,z.2⟩⟩,
  ⟨e w,z⟩,?_⟩,lift⟩
 exact fun j=>(img ew).2 (f ⟨j.eq_inside H▸z,(img ew).1⟩)

lemma survives (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (f:Strike.Full H c d q) :
  Tile.move e '' others G a b⊆others H c d:= by
 rintro _ ⟨⟨x,y⟩,i,rfl⟩
 exact (m.carrier h t f i).1

lemma count_le (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (f:Strike.Full H c d q):(dirs G).ncard≤(dirs H).ncard:= by
 have i:=cardMono (m.survives h t f)
 rw [cardImg _ (Tile.move e).injective] at i
 rw [← h.count,← t.count]
 omega

lemma covers (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (f:Strike.Full H c d q) (n:(dirs H).ncard≤(dirs G).ncard) :
  Tile.move e '' others G a b=others H c d:= by
 apply eqOfCard (m.survives h t f)
 rw [cardImg _ (Tile.move e).injective]
 rw [← h.count,← t.count] at n
 omega

lemma full (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (f:Strike.Full H c d q) (n:(dirs H).ncard≤(dirs G).ncard) :
  Strike.Full G a b p:= by
 intro w hw
 by_contra z
 have i:=m.cout.subset (imageMem e (show w∈(erased p)ᶜ \ watch G (erased p)ᶜ
  from ⟨hw.2,z⟩))
 obtain ⟨u,v,g,j⟩:=t.uncovered f i
 rw [← m.covers h t f n] at g
 obtain ⟨⟨x,y⟩,r,k⟩:=g
 change (e x,e y)=(u,v) at k
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj k
 have o:=others_iff.mp r
 have s:part H (core H)ᶜ (e w)⊆inside H (e x) (e y) :=
  to_inside (part_piece H j.1) j.2
 have y1:=others_iff.mp (m.carrier h t f r).1
 have k:=s.trans (t.untouched y1.2.2)
 have tx:=j.2.left.image k m.inv.edges (t.cov y1.1.1)
 have ty:=j.2.right.image k m.inv.edges (t.cov y1.1.2.1)
 rw [Equiv.symm_apply_apply] at tx ty
 have sub:e.symm '' part H (core H)ᶜ (e w)⊆(core G)ᶜ:= by
  intro i hi d
  have v:=(Set.image_mono (f:=e.symm) (s.trans (t.spare y1.1 y1.2.2))) hi
  rw [m.inv.cout] at v
  exact v.2 (h.old d)
 have b:=imageMem e.symm (self_part H (show e w∈(core H)ᶜ from j.1))
 rw [Equiv.symm_apply_apply] at b
 have l:=(m.inv.edges.mono k).iso.some.connected_iff.mp
  (part_conn H (show e w∈(core H)ᶜ from j.1))
 have k':=component_in l sub b
 have nw:w∈inside G x y:=⟨sub b,boundary_of_piece h.net.free h.net.conn
  (part_piece _ (sub b)) o.1.1 o.1.2.1 o.1.2.2.1 (tx.mono k') (ty.mono k')⟩
 exact o.2.2 (inside_unique nw hw.1)
end Compare
end OMA.SP

namespace OMA.SP
variable {V:Type} {G H:SimpleGraph V} {a b c d u v w x y z:V}
 {e:V≃V} {W U X Y Z D R:Set V} {p q:V × V}

lemma Through.image (h:Through G a b R) (he:OnSet G H e U)
  (ha:a∈U) (hb:b∈U) (s:R⊆U):Through H (e a) (e b) (e '' R):= by
 refine ⟨?_,(he.mono s).iso.some.connected_iff.mp h.2.1,
  h.2.2.1.image s he ha,h.2.2.2.image s he hb⟩
 rw [← away_image]
 exact Set.image_mono h.1

lemma Through.flip (h:Through G a b R):Through G b a R :=
 ⟨by rw [away_comm];exact h.1,h.2.1,h.2.2.2,h.2.2.1⟩
namespace Tile

private def Flat (A:Tile V) (p:V × V):Prop :=
 ((A.drop p).body.Nonempty→¬ A.g.Adj A.a A.b) ∧
 ∀ R⊆(A.drop p).body,Through A.g A.a A.b R→(A.drop p).body⊆R

private def sweep (A:Tile V):={p | A.ThinPair p∧A.Flat p}
variable {A B:Tile V}

lemma Matches.flat (m:A.Matches B e) (k:A.Flat p):B.Flat (move e p):= by
 have a:B.a∈B.all:=Or.inl (Or.inl rfl)
 have b:B.b∈B.all:=Or.inl (Or.inr rfl)
 have i:=(m.drop p).2.2.1
 constructor
 ·rintro ⟨w,hw⟩ j
  rw [← i] at hw
  obtain ⟨z,hz,_⟩:=hw
  rw [← m.1,← m.2.1] at j
  exact k.1 ⟨z,hz⟩ ((m.2.2.2 _ (Or.inl (Or.inl rfl)) _ (Or.inl (Or.inr rfl))).mp j)
 intro R s h
 have t:R⊆B.all:=s.trans (diffSub.trans unionR)
 have f:=h.image m.inv.2.2.2 a b t
 rw [m.inv.1,m.inv.2.1] at f
 have d:e.symm '' R⊆(A.drop p).body:= by
  rw [← i] at s
  simpa using Set.image_mono (f:=e.symm) s
 rw [← i]
 simpa using Set.image_mono (f:=e) (k.2 _ d f)

lemma Matches.sweep (m:A.Matches B e):Set.BijOn (move e) A.sweep B.sweep:= by
 refine ⟨fun _ h=>⟨m.pair h.1,m.flat h.2⟩,(move e).injective.injOn,?_⟩
 intro y hy
 exact ⟨move e.symm y,⟨m.inv.pair hy.1,m.inv.flat hy.2⟩,(move e).apply_symm_apply _⟩

lemma flip_flat (A:Tile V) (p:V × V):A.flip.Flat p↔A.Flat p:= by
 constructor <;> intro h
 ·exact ⟨fun i k=>h.1 i k.symm,fun R m k=>h.2 R m k.flip⟩
 exact ⟨fun i k=>h.1 i k.symm,fun R m k=>h.2 R m k.flip⟩

lemma flip_sweep (A:Tile V):A.flip.sweep=A.sweep:= by
 ext p
 exact and_congr (flip_pair _ _) (flip_flat _ _)
end Tile
variable [Fintype V]

lemma Strike.full_iff (h:Strike G a b p) :
  Strike.Full G a b p↔(tile G a b).Flat p:= by
 change _↔((inside G a b \ erased p).Nonempty→¬ G.Adj a b) ∧
  ∀ R⊆inside G a b \ erased p,Through G a b R→ inside G a b \ erased p⊆R
 constructor
 ·intro f
  refine ⟨?_,fun R m t y hy=>?_⟩
  ·rintro ⟨x,hx⟩
   exact ((h.link.watched h.net h.sub hx).mp (f hx)).1
  exact ((h.link.watched h.net h.sub hy).mp (f hy)).2 R
   (m.trans diffSub) t (fun _ k=>(m k).2)
 rintro ⟨g,m⟩ y hy
 apply (h.link.watched h.net h.sub hy).mpr
 exact ⟨g ⟨_,hy⟩,fun R s t k=>m R (fun _ i=>⟨s i,k i⟩) t hy⟩

lemma small_contact (ab:a≠b) (ax:G.Adj a x) (bx:G.Adj b x)
  (lx:(G.neighborSet x).ncard≤2) (xy:G.Adj x y) (o:y∈Away a b):False:= by
 have sub:({a,b}:Set V)⊆G.neighborSet x :=
  insSub ax.symm (oneSub.mpr bx.symm)
 have e:=eqOfCard sub (by rw [cardTwo ab];exact lx)
 have h:y∈({a,b}:Set V):=e.symm▸(show y∈G.neighborSet x from xy)
 exact h.elim o.1 o.2

lemma narrow_light (l:Light G p) (h:Boundary G (erased p) a b)
  (c:(G.induce (erased p)).Connected):Narrow G a b (erased p):= by
 refine ⟨h.closed,c,h.left,h.right,?_⟩
 intro T s _ t j
 obtain ⟨x,hx,ax⟩:=t
 obtain ⟨y,hy,by'⟩:=j
 by_cases xy:x=y
 ·subst y
  rintro z (u | u)
  ·subst z
   rcases s hx with e | e
   ·exact e▸hx
   have w:x=p.2:=e
   subst x
   rcases l.1 with f | f
   ·rw [f];exact hx
   exact (small_contact h.ne ax by' l.2.2 f.symm (h.sub (Or.inl rfl))).elim
  ·have k:z=p.2:=u
   subst z
   rcases s hx with e | e
   ·subst x
    rcases l.1 with f | f
    ·rw [← f];exact hx
    exact (small_contact h.ne ax by' l.2.1 f (h.sub (Or.inr rfl))).elim
   exact (show x=p.2 from e)▸hx
 have i:({x,y}:Set V)⊆T:=insSub hx (oneSub.mpr hy)
 have z:=eqOfCard (i.trans s) (by rw [cardTwo xy];exact erased_size _)
 exact z▸i

lemma sweep_shape (net:Net G) (l:Link G a b) (s:p∈(tile G a b).sweep) :
  Narrow G a b (erased p)∧(inside G a b \ erased p=∅ ∨
   (¬ G.Adj a b∧Narrow G a b (inside G a b \ erased p))):= by
 obtain ⟨i,t⟩:=thin_iff.mp s.1
 have f:((inside G a b \ erased p).Nonempty→¬ G.Adj a b) ∧
   ∀ R⊆inside G a b \ erased p,Through G a b R→ inside G a b \ erased p⊆R:=s.2
 let X:=part G (core G)ᶜ p.1
 have v:=i (show p.1∈erased p from Or.inl rfl)
 have w:=i (show p.2∈erased p from Or.inr rfl)
 have j:erased p⊆X:=t.sub_piece v.1 w.1
 have m:X∈pieces G (core G)ᶜ:=part_piece G v.1
 have h:Boundary G X a b:=v.2
 have g:=to_inside m h
 have k (u:X⊆erased p):Narrow G a b (erased p) :=
  narrow_light t (setEq u j▸h) (setEq u j▸m.2)
 by_cases n:(inside G a b \ erased p).Nonempty
 ·obtain ⟨Y,q,y,d⟩:=l.alternative net.free net.conn net.many (f.1 n) m h
  have sy:Y⊆inside G a b \ erased p:=fun _ r =>
   ⟨to_inside q y r,fun e=>disjL.mp d (j e) r⟩
  have r:=f.2 Y sy ⟨y.sub,q.2,y.left,y.right⟩
  have u:X⊆erased p:= by
   intro z hz
   by_contra o
   exact disjL.mp d hz (r ⟨g hz,o⟩)
  refine ⟨k u,Or.inr ⟨f.1 n,?_⟩⟩
  rw [setEq r sy]
  exact ⟨y.closed,q.2,y.left,y.right,fun T st c a b =>
   sy.trans (f.2 T (st.trans sy) ⟨st.trans y.sub,c,a,b⟩)⟩
 have u:X⊆erased p:=fun z hz=>by by_contra o;exact n ⟨z,g hz,o⟩
 exact ⟨k u,Or.inl (Set.not_nonempty_iff_eq_empty.mp n)⟩
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d u v w x y z:V}
 {e:V≃V} {W U X Y Z D R:Set V} {p q:V × V}

lemma Slack.pair (s:Slack G 2) (p:V × V):Slack G (erased p).ncard:= by
 intro Y h
 have:=s Y h
 have:=erased_size p
 omega

lemma Strike.large (h:Strike G a b p):Large G (erased p)ᶜ:= by
 have m:=h.sub (show p.1∈erased p from Or.inl rfl)
 have k:=h.slack _ (part_piece G (show p.1∈(core G)ᶜ from m.1))
 exact large_complement h.solid (compl_compl (erased p)).subset (by omega)

lemma Strike.single (h:Strike G a b p) :
  ∃ X∈pieces G (core G)ᶜ,Xᶜ⊆(erased p)ᶜ:= by
 have m:=h.sub (show p.1∈erased p from Or.inl rfl)
 have n:=h.sub (show p.2∈erased p from Or.inr rfl)
 exact ⟨_,part_piece G m.1,Set.compl_subset_compl.mpr (h.light.sub_piece m.1 n.1)⟩

lemma Couple.transport (r:Couple G H) (s:Slack H 2) (h:Strike G a b p) :
  ∃ (e:V≃V) (c d:V),Compare G H p (r.box p) e∧Strike H c d (r.box p):= by
 obtain ⟨l,e,t,m⟩:=r.iso p h.light
 have i:Compare G H p (r.box p) e:=⟨t,m⟩
 have w:=h.large.image m
 rw [i.rest] at w
 obtain ⟨c,d,k,f⟩:=l.inside r.right w.sub
 exact ⟨e,c,d,i,r.right,k,f,l,w.1,s.pair _⟩

lemma cut_strike (net:Net G) (l:Link G a b) (s:Slack G 2)
  (m:p∈(tile G a b).cuts):Strike G a b p∧Stable G (erased p)ᶜ:= by
 obtain ⟨j,k⟩:=thin_iff.mp m.1
 have t:=m.2
 rw [drop_all j] at t
 obtain ⟨r,w⟩:=l.stable net.free net.conn net.cg net.many j t (s.pair p)
 exact ⟨⟨net,l,j,k,w,s.pair _⟩,r⟩

lemma sweep_strike (net:Net G) (l:Link G a b) (s:Slack G 2)
  (m:p∈(tile G a b).sweep):Strike G a b p∧Strike.Full G a b p:= by
 have t:=(sweep_shape net l m).1
 have r:=(l.strong net.free net.conn net.many).solid_compl net.conn l.2.2.1
  (show erased p∈pieces G (Away a b) from ⟨t.closed,t.conn⟩)
 obtain ⟨i,j⟩:=thin_iff.mp m.1
 have k:Strike G a b p:=⟨net,l,i,j,r,s.pair _⟩
 exact ⟨k,k.full_iff.mpr m.2⟩

lemma Link.terminal (l:Link G a b) (net:Net G) (h:(tile G a b).color.Last)
  (i:(inside G a b).Nonempty) :
  ∃ X Y,Narrow G a b X∧Narrow G a b Y∧inside G a b=X∪Y ∧
   Disjoint X Y∧X.ncard≤ Y.ncard∧¬ G.Adj a b:= by
 obtain ⟨x,hx⟩:=i
 have n:=tile_last net h
 have t:=part_piece G (show x∈(core G)ᶜ from hx.1)
 obtain ⟨p,Y,q,f,d,e⟩:=l.minimal net.free net.conn net.many n t hx.2
 have j:=(l.minimal net.free net.conn net.many n q f).1
 have g:¬ G.Adj a b:=fun u=>n (reducible_edge u ⟨x,hx⟩)
 rcases le_total (part G (core G)ᶜ x).ncard Y.ncard with m | m
 ·exact ⟨_,_,p,j,e,d,m,g⟩
 exact ⟨_,_,j,p,e.trans (unionSwap _ _),d.symm,m,g⟩

lemma Narrow.one_two (h:Narrow G a b X) (n:NearHigh G):1≤ X.ncard∧X.ncard≤2:= by
 obtain ⟨p,rfl,_⟩:=h.light n
 exact ⟨(cardPos (finSet _)).mpr ⟨p.1,Or.inl rfl⟩,erased_size _⟩

lemma terminal_move (l:Link G a b) (net:Net G) (h:(tile G a b).color.Last)
  (i:(inside G a b).Nonempty) :
  ∃ p∈(tile G a b).sweep,1+(inside G a b \ erased p).ncard=(tile G a b).color.width:= by
 obtain ⟨X,Y,u,v,e,d,j,g⟩:=l.terminal net h i
 obtain ⟨p,rfl,w⟩:=v.light net.high
 have sub:erased p⊆inside G a b:=e.symm▸unionR
 have f:inside G a b \ erased p=X:= by
  rw [e]
  exact setEq (fun _ k=>k.1.resolve_right k.2)
   (fun _ k=>⟨Or.inl k,disjL.mp d k⟩)
 refine ⟨p,⟨thin_iff.mpr ⟨sub,w⟩,fun _=>g,?_⟩,?_⟩
 ·change ∀ R⊆inside G a b \ erased p,Through G a b R→ inside G a b \ erased p⊆R
  rw [f]
  exact fun R s t=>u.minimal R s t.2.1 t.2.2.1 t.2.2.2
 rw [f,h.width]
 change 1+X.ncard=1+(inside G a b).ncard / 2
 rw [e,Set.ncard_union_eq d]
 have:=u.one_two net.high
 have:=v.one_two net.high
 omega

lemma move_exists (l:Link G a b) (net:Net G) (i:(inside G a b).Nonempty) :
  (∃ p∈(tile G a b).cuts,((tile G a b).drop p).color.width=(tile G a b).color.width) ∨
  (∃ p∈(tile G a b).sweep,1+(inside G a b \ erased p).ncard=(tile G a b).color.width):= by
 by_cases n:(tile G a b).color.Last
 ·exact Or.inr (terminal_move l net n i)
 obtain ⟨d,t,w⟩:=Color.optimal n
 obtain ⟨p,k,rfl⟩:=t.present
 exact Or.inl ⟨p,k,w⟩

lemma Strike.drop_full (h:Strike G a b p) (l:Link G x y) :
  ((tile G x y).drop p).all=band G x y∩(erased p)ᶜ:= by
 change ({x,y}:Set V)∪(inside G x y \ erased p)=_
 ext v
 refine ⟨?_,fun j=>j.1.imp_right (fun m=>⟨m,j.2⟩)⟩
 rintro (m | m)
 ·exact ⟨Or.inl m,h.cov (insSub l.1 (oneSub.mpr l.2.1) m)⟩
 exact ⟨Or.inr m.1,m.2⟩

lemma Strike.uncut (h:Strike G a b p) (o:¬ SamePair x y a b) :
  (tile G x y).drop p=tile G x y:= by
 have eq:inside G x y \ erased p=inside G x y :=
  setEq diffSub (fun _ m=>⟨m,h.untouched o m⟩)
 change Tile.mk G x y (inside G x y \ erased p)=_
 rw [eq];rfl

lemma Strike.hit (_h:Strike G a b p) (k:p∈(tile G a b).cuts)
  (i:SamePair x y a b):p∈(tile G x y).cuts:= by
 rcases i with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·exact k
 rw [← tile_flip,Tile.flip_cuts]
 exact k

lemma Strike.residual (h:Strike G a b p) (k:p∈(tile G a b).cuts)
  (l:Link G x y):Solid G ((tile G x y).drop p).all:= by
 by_cases o:SamePair x y a b
 ·exact (h.hit k o).2
 rw [h.uncut o]
 exact (l.block h.net.free h.net.conn h.net.many).1

lemma Compare.stable (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (u:Stable G (erased p)ᶜ)
  (l:Link G x y) :
  Link H (e x) (e y)∧((tile G x y).drop p).Matches ((tile H (e x) (e y)).drop q) e:= by
 have j:=u.match_link h.solid h.single h.net.free h.net.conn t.net.free t.net.conn
  h.net.many eq m.edges l
 rw [m.rest] at j
 exact ⟨j.1,rfl,rfl,j.2,m.edges.mono (by rw [h.drop_full l];exact Set.inter_subset_right)⟩

lemma Compare.cut (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (s:Slack G 2) (k:p∈(tile G a b).cuts) :
  q∈(tile H c d).cuts:= by
 have g:=(cut_strike h.net h.link s k).2
 have r:=g.transport eq m.edges
 rw [m.rest] at r
 have i:=m.inv.stable t h eq.symm r t.link
 have f:=i.2.inv
 have x:=(h.residual k i.1).image f.2.2.2
 rw [f.full] at x
 exact ⟨thin_iff.mpr ⟨t.sub,t.light⟩,x⟩

lemma Compare.full_size (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (f:Strike.Full G a b p) (g:Strike.Full H c d q) :
  (inside G a b \ erased p).ncard=(inside H c d \ erased q).ncard:= by
 have i:=cardImg (watch G (erased p)ᶜ) e.injective
 have j:Disjoint (core G) (inside G a b \ erased p) :=
  disjL.mpr (fun _ n k=>k.1.1 n)
 have k:Disjoint (core H) (inside H c d \ erased q) :=
  disjL.mpr (fun _ n r=>r.1.1 n)
 rw [m.common,h.full_eq f,t.full_eq g,Set.ncard_union_eq j,Set.ncard_union_eq k,eq] at i
 exact (Nat.add_left_cancel i).symm

lemma Compare.complete (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (f:Strike.Full G a b p) (g:Strike.Full H c d q) (i:(x,y)∈others G a b) :
  (e x,e y)∈others H c d∧(tile G x y).Matches (tile H (e x) (e y)) e:= by
 obtain ⟨j,k⟩:=m.carrier h t g i
 have z:=(m.inv.carrier t h f j).2
 rw [e.symm_apply_apply,e.symm_apply_apply] at z
 have sub:band G x y⊆(erased p)ᶜ:= by
  obtain ⟨l,_,n⟩:=others_iff.mp i
  exact unionSub (insSub (h.cov l.1) (oneSub.mpr
   (h.cov l.2.1))) (h.untouched n)
 exact ⟨j,rfl,rfl,setEq k (by simpa [tile] using Set.image_mono (f:=e) z),
  m.edges.mono sub⟩
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d u v w x y z:V}
 {e:V≃V} {p q:V × V} {A B:Tile V}

lemma Net.busy (net:Net G) (h:v∈core G) (k:3≤(G.neighborSet v).ncard) :
  ∃ a,(v,a)∈dirs G:= by
 obtain ⟨x,y,n,m⟩:=two_links net.free net.conn net.many h
 have i:¬ G.neighborSet v⊆{a | Link G v a}:= by
  intro t
  have f:=cardMono t
  rw [m,cardTwo n] at f
  omega
 obtain ⟨z,hz,nz⟩:=notSub.mp i
 have r:z∉core G:=fun b=>nz ⟨h,b,G.ne_of_adj hz,Or.inl hz⟩
 obtain ⟨a,b,l,t⟩:=in_some_inside net.free net.conn r
 have j:v∉inside G a b:=fun m=>m.1 h
 rcases inside_closed.boundary t j (show G.Adj v z from hz).symm with rfl | rfl
 ·exact ⟨_,l,z,t⟩
 exact ⟨_,l.symm,z,⟨t.1,t.2.flip⟩⟩

lemma Net.nontrivial (net:Net G):(dirs G).Nonempty:= by
 obtain ⟨x,hx⟩:=(cardPos (finSet _)).mp (show 0<(core G).ncard by
  have:=net.many;omega)
 obtain ⟨v,hv,k⟩:=net.high x
 by_cases m:v∈core G
 ·obtain ⟨a,ha⟩:=net.busy m k
  exact ⟨_,ha⟩
 obtain ⟨a,b,l,t⟩:=in_some_inside net.free net.conn m
 exact ⟨(a,b),l,v,t⟩

lemma Net.another (net:Net G) (s:Slack G 2) (h:(a,b)∈dirs G) :
  (others G a b).Nonempty:= by
 obtain ⟨l,⟨v,hv⟩⟩:=h
 change Link G a b at l
 change v∈inside G a b at hv
 by_contra f
 have all {x y:V} (i:(x,y)∈dirs G):SamePair x y a b:= by
  by_contra n
  exact f ⟨_,others_iff.mpr ⟨i.1,i.2,n⟩⟩
 have sub:(core G)ᶜ⊆inside G a b:= by
  intro w hw
  obtain ⟨u,z,i,k⟩:=in_some_inside net.free net.conn hw
  have t:=all (x:=u) (y:=z) ⟨i,w,k⟩
  exact t.eq_inside G▸k
 obtain ⟨x,lx,xb⟩:=extra_link net.free net.conn net.many l
 obtain ⟨y,ly,ya⟩:=extra_link net.free net.conn net.many l.symm
 have i:core G⊆({a,b}:Set V)∪{x,y}:= by
  intro w hw
  by_cases m:w∈({a,b}:Set V)
  ·exact Or.inl m
  have wa:w≠a:=fun e=>m (Or.inl e)
  have wb:w≠b:=fun e=>m (Or.inr e)
  obtain ⟨z,g,k⟩:=net.high w
  have cz:z∈core G:= by
   by_contra n
   have q:w∉inside G a b:=fun o=>o.1 hw
   exact m (inside_closed.boundary (sub n) q g.symm)
  obtain ⟨r,u⟩:=net.busy cz k
  rcases all u with ⟨rfl,_⟩ | ⟨rfl,_⟩
  ·exact Or.inr (Or.inl ((link_at_most_two net.free net.conn lx l xb
    ⟨cz,hw,g.ne',Or.inl g.symm⟩).resolve_right wb))
  exact Or.inr (Or.inr ((link_at_most_two net.free net.conn ly l.symm ya
   ⟨cz,hw,g.ne',Or.inl g.symm⟩).resolve_right wa))
 have m:=(cardMono i).trans (Set.ncard_union_le _ _)
 rw [cardTwo l.2.2.1] at m
 have k:({x,y}:Set V).ncard≤2:=erased_size (x,y)
 have w:=l.block net.free net.conn net.many
 have j:=Set.ncard_add_ncard_compl (core G)
 rw [Nat.card_eq_fintype_card] at j
 have t:=cardMono sub
 have q:=part_piece G (show v∈(core G)ᶜ from hv.1)
 have qp:=(cardPos (finSet _)).mpr
  (show (part G (core G)ᶜ v).Nonempty from ⟨v,self_part _ hv.1⟩)
 have r:=s _ q
 have:=w.2
 omega

private def Tile.Rich (A:Tile V):Prop:=∃ p∈A.cuts,(A.drop p).body.Nonempty

omit [Fintype V] in
lemma Tile.Rich.nonempty (r:A.Rich):A.body.Nonempty:= by
 obtain ⟨p,hp,_⟩:=r
 exact ⟨p.1,hp.1.1⟩

omit [Fintype V] in
lemma Tile.Rich.image (r:A.Rich) (m:A.Matches B e):B.Rich:= by
 obtain ⟨p,hp,j⟩:=r
 exact ⟨_,m.cut hp,by rw [← (m.drop p).2.2.1];exact j.image e⟩

lemma Couple.dominant (r:Couple G H) (s:Slack G 2) (t:Slack H 2)
  (lt:(dirs G).ncard<(dirs H).ncard) (i:(a,b)∈dirs G) :
  (tile G a b).Rich:= by
 have l:Link G a b:=i.1
 have n:¬ ∃ p∈(tile G a b).sweep,True:= by
  rintro ⟨p,m,_⟩
  obtain ⟨h,f⟩:=sweep_strike r.left l s m
  obtain ⟨e,c,d,k,w⟩:=r.transport t h
  exact lt.not_ge (k.inv.count_le w h f)
 rcases move_exists l r.left i.2 with ⟨p,m,_⟩ | ⟨p,m,_⟩
 ·refine ⟨p,m,?_⟩
  by_contra o
  exact n ⟨p,⟨m.1,fun k=>(o k).elim,fun _ _ _ _ j=>(o ⟨_,j⟩).elim⟩,trivial⟩
 exact (n ⟨p,m,trivial⟩).elim

lemma Compare.rich_le (m:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (s:Slack G 2) (k:p∈(tile G a b).cuts)
  (live:((tile G a b).drop p).body.Nonempty) :
  (dirs G).ncard≤(dirs H).ncard:= by
 have j:Tile.move e '' dirs G⊆dirs H:= by
  rintro _ ⟨⟨x,y⟩,i,rfl⟩
  obtain ⟨l,z⟩:=m.stable h t eq (cut_strike h.net h.link s k).2 i.1
  have u:((tile G x y).drop p).body.Nonempty:= by
   by_cases o:SamePair x y a b
   ·change (inside G x y \ erased p).Nonempty
    rw [o.eq_inside]
    exact live
   rw [h.uncut o]
   exact i.2
  have f:=u.image e
  rw [z.2.2.1] at f
  exact ⟨l,f.mono diffSub⟩
 have:=cardMono j
 rwa [cardImg _ (Tile.move e).injective] at this

lemma Couple.nondecreasing (r:Couple G H) (s:Slack G 2) (t:Slack H 2) :
  (dirs H).ncard≤(dirs G).ncard:= by
 by_contra! lt
 have no {x y:V} (l:Link H x y) (j:(tile H x y).Rich):False:= by
  obtain ⟨p,k,hp⟩:=j
  have h:=(cut_strike r.right l t k).1
  obtain ⟨e,i,z,m,w⟩:=r.symm.transport s h
  exact lt.not_ge (m.rich_le h w r.k.symm t k hp)
 obtain ⟨⟨a,b⟩,h⟩:=r.left.nontrivial
 obtain ⟨p,k,_⟩:=r.dominant s t lt h
 obtain ⟨g,u⟩:=cut_strike r.left (show Link G a b from h.1) s k
 obtain ⟨e,c,d,m,w⟩:=r.transport t g
 obtain ⟨⟨x,y⟩,o⟩:=r.left.another s h
 obtain ⟨l,j,f⟩:=others_iff.mp o
 have z:=r.dominant s t lt (a:=x) (b:=y) ⟨l,j⟩
 obtain ⟨l',b'⟩:=m.stable g w r.k u l
 rw [g.uncut f] at b'
 have rich:=z.image b'
 by_cases hit:SamePair (e x) (e y) c d
 ·exact no l' ⟨_,w.hit (m.cut g w r.k s k) hit,rich.nonempty⟩
 rw [w.uncut hit] at rich
 exact no l' rich

theorem Couple.dirs (r:Couple G H) (s:Slack G 2) (t:Slack H 2) :
  (SP.dirs G).ncard=(SP.dirs H).ncard :=
 le_antisymm (r.symm.nondecreasing t s) (r.nondecreasing s t)
end OMA.SP

namespace OMA.SP
open Classical
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d x y:V}
 {e:V≃V} {p q:V × V} {A B:Tile V}

lemma Color.width_bound (c:Color V):c.width≤1+c.size / 2:= by
 have aux {a:Color V} {n:ℕ} (h:Color.Cost a n):n≤1+a.size / 2:= by
  induction h with
  | base _=>exact le_rfl
  | step t _ ih=>have:=t.smaller;omega
 exact aux c.has_width

lemma sweep_bound (l:Link G a b) (net:Net G) (m:p∈(tile G a b).sweep) :
  (tile G a b).color.width≤1+((tile G a b).drop p).body.ncard:= by
 obtain ⟨i,w⟩:=thin_iff.mp m.1
 have k:=Set.ncard_sdiff i
 have h:=cardMono i
 have j:=erased_size p
 by_cases n:(inside G a b \ erased p).Nonempty
 ·have d:=(cardPos (finSet _)).mpr n
  have r:=(tile G a b).color.width_bound
  change _≤1+(inside G a b).ncard / 2 at r
  change _≤1+(inside G a b \ erased p).ncard
  omega
 have eq:=Set.not_nonempty_iff_eq_empty.mp n
 have g:G.Adj a b:= by
  by_contra o
  have z:=part_piece G (show p.1∈(core G)ᶜ from (i (Or.inl rfl)).1)
  obtain ⟨Y,t,v,f⟩:=l.alternative net.free net.conn net.many o z (i (Or.inl rfl)).2
  obtain ⟨y,hy⟩:=conn_nonempty t.2
  have s:=w.sub_piece (i (Or.inl rfl)).1 (i (Or.inr rfl)).1
  exact n ⟨y,to_inside t v hy,fun u=>disjL.mp f (s u) hy⟩
 have d:((tile G a b).drop p).body=∅:=eq
 have t:p∈(tile G a b).cuts:= by
  refine ⟨m.1,?_⟩
  rw [Tile.all,d,Set.union_empty]
  exact Solid.single_edge g
 have k':(tile G a b).color.Next ((tile G a b).drop p).color:=⟨_,p,t,rfl,rfl⟩
 have bnd:=k'.bound
 rw [Color.width_zero (show ((tile G a b).drop p).color.size=0 from
  show ((tile G a b).drop p).body.ncard=0 by rw [d,Set.ncard_empty])] at bnd
 exact bnd.trans (Nat.le_add_right _ _)

private inductive Mode
 | contract
 | sweep
 deriving DecidableEq

private instance:Fintype Mode:=⟨{.contract,.sweep},by intro x;cases x <;> simp⟩
namespace Tile

private def pool (A:Tile V):Mode→ Set (V × V)
 | .contract=>A.cuts
 | .sweep=>A.sweep

private noncomputable def price (A:Tile V) (p:V × V):Mode→ℕ
 | .contract=>(A.drop p).color.width
 | .sweep=>1+(A.drop p).body.ncard

private def moves (A:Tile V) (m:Mode):={p∈A.pool m | A.price p m=A.color.width}

private abbrev Mark (V:Type):=Option (Color V)

private noncomputable def mark (A:Tile V):Mark V:=if A.body.Nonempty then some A.color else none

private noncomputable def out (A:Tile V) (p:V × V):Mode→ Mark V
 | .contract=>(A.drop p).mark
 | .sweep=>none

omit [Fintype V] in
lemma Matches.mark (t:A.Matches B e):A.mark=B.mark:= by
 have g:=Tile.color_eq.mpr ⟨_,t⟩
 unfold Tile.mark
 rw [← t.2.2.1,Set.image_nonempty,g]

omit [Fintype V] in
lemma Matches.pool (t:A.Matches B e) (m:Mode):Set.BijOn (move e) (A.pool m) (B.pool m):= by
 cases m
 ·exact t.cuts
 exact t.sweep

omit [Fintype V] in
lemma Matches.out (t:A.Matches B e) (p:V × V) (m:Mode) :
  A.out p m=B.out (move e p) m:= by
 cases m
 ·exact (t.drop p).mark
 rfl

lemma Matches.price (t:A.Matches B e) (p:V × V) (m:Mode) :
  A.price p m=B.price (move e p) m:= by
 cases m
 ·simp only [Tile.price,Tile.color_eq.mpr ⟨_,t.drop p⟩]
 simp only [Tile.price,← (t.drop p).2.2.1,cardImg _ e.injective]

lemma Matches.moves (t:A.Matches B e) (m:Mode) :
  Set.BijOn (move e) (A.moves m) (B.moves m):= by
 have z (p:V × V):A.price p m=A.color.width↔B.price (move e p) m=B.color.width:= by
  rw [t.price,Tile.color_eq.mpr ⟨_,t⟩]
 refine ⟨fun _ h=>⟨(t.pool m).1 h.1,(z _).mp h.2⟩,(move e).injective.injOn,?_⟩
 rintro q ⟨k,l⟩
 obtain ⟨p,h,rfl⟩:=(t.pool m).2.2 k
 exact ⟨p,⟨h,(z _).mpr l⟩,rfl⟩

omit [Fintype V] in
lemma flip_pool (A:Tile V) (m:Mode):A.flip.pool m=A.pool m:= by
 cases m
 ·exact flip_cuts _
 exact flip_sweep _

lemma flip_price (A:Tile V) (p:V × V) (m:Mode):A.flip.price p m=A.price p m:= by
 cases m
 ·exact Color.width_flip (A.drop p).color
 rfl

lemma flip_moves (A:Tile V) (m:Mode):A.flip.moves m=A.moves m:= by
 ext p
 simp only [moves,Set.mem_ofPred_eq,flip_pool,flip_price]
 rw [show A.flip.color=A.color.flip from rfl,Color.width_flip]
end Tile

lemma link_price (net:Net G) (l:Link G a b) {m:Mode} (h:p∈(tile G a b).pool m) :
  (tile G a b).color.width≤(tile G a b).price p m:= by
 cases m
 ·exact Color.Next.bound (show (tile G a b).color.Next ((tile G a b).drop p).color from
   ⟨_,p,h,rfl,rfl⟩)
 exact sweep_bound l net h

lemma link_move (net:Net G) (l:Link G a b) (i:(inside G a b).Nonempty) :
  ∃ m,((tile G a b).moves m).Nonempty:= by
 rcases move_exists l net i with ⟨p,k,j⟩ | ⟨p,k,j⟩
 ·exact ⟨.contract,p,k,j⟩
 exact ⟨.sweep,p,k,j⟩
end OMA.SP

namespace OMA.SP
open Classical
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d u v w x y z:V}
 {e:V≃V} {p q:V × V} {A B:Tile V} {m:Mode}

private noncomputable def weight (G:SimpleGraph V) (r:V × V):ℕ :=
 (tile G r.1 r.2).color.width - 1

private noncomputable def changeWeight (G:SimpleGraph V) (p r:V × V):ℕ :=
 ((tile G r.1 r.2).drop p).color.width - 1

private noncomputable def score (G:SimpleGraph V):ℕ:=∑ r∈(dirs G).toFinset,weight G r

private noncomputable def restScore (G:SimpleGraph V) (a b:V):ℕ :=
 ∑ r∈(others G a b).toFinset,weight G r

lemma score_split (l:Link G a b) (h:(inside G a b).Nonempty) (f:V × V→ℕ)
  (r:f (b,a)=f (a,b)) :
  ∑ i∈(dirs G).toFinset,f i =
   (∑ i∈(others G a b).toFinset,f i)+2 * f (a,b):= by
 have eq:(dirs G).toFinset=insert (a,b) (insert (b,a) (others G a b).toFinset):= by
  have i:(a,b)∈dirs G:=⟨l,h⟩
  have j:(b,a)∈dirs G:=⟨l.symm,by rw [inside_flip];exact h⟩
  ext p
  simp only [memFin,Finset.mem_insert,others]
  grind
 have n:(a,b)≠(b,a):=fun k=>l.2.2.1 (congrArg Prod.fst k)
 have ka:(a,b)∉insert (b,a) (others G a b).toFinset :=
  fun i=>(memFin.mp ((Finset.mem_insert.mp i).resolve_left n)).2 (Or.inl rfl)
 have kb:(b,a)∉(others G a b).toFinset :=
  fun i=>(memFin.mp i).2 (Or.inr rfl)
 rw [eq,Finset.sum_insert ka,Finset.sum_insert kb,r]
 omega

lemma Strike.score (h:Strike G a b p) :
  SP.score G=restScore G a b+2 * ((tile G a b).color.width - 1):= by
 apply score_split h.link h.some (weight G)
 change (tile G b a).color.width - 1=(tile G a b).color.width - 1
 rw [← tile_flip,show (tile G a b).flip.color=(tile G a b).color.flip from rfl,Color.width_flip]

lemma Strike.edited_score (h:Strike G a b p) :
  (∑ r∈(dirs G).toFinset,changeWeight G p r) =
   restScore G a b+2 * (((tile G a b).drop p).color.width - 1):= by
 have s:changeWeight G p (b,a)=changeWeight G p (a,b):= by
  unfold changeWeight
  dsimp
  rw [← tile_flip,Tile.flip_drop]
  exact congrArg (fun n=>n - 1) (Color.width_flip ((tile G a b).drop p).color)
 rw [score_split h.link h.some _ s]
 congr 1
 apply Finset.sum_congr rfl
 rintro ⟨x,y⟩ i
 have n:=(others_iff.mp (memFin.mp i)).2.2
 unfold weight changeWeight
 dsimp
 rw [h.uncut n]

private def arrows (G:SimpleGraph V):={r:V × V | Link G r.1 r.2}

lemma score_arrows (G:SimpleGraph V) (p:V × V) :
  (∑ r∈(dirs G).toFinset,changeWeight G p r) =
   ∑ r∈(arrows G).toFinset,changeWeight G p r:= by
 apply Finset.sum_subset
 ·intro i m
  exact memFin.mpr (memFin.mp m).1
 intro r i n
 have l:Link G r.1 r.2:=(show r∈arrows G from memFin.mp i)
 have u:¬ ((tile G r.1 r.2).drop p).body.Nonempty :=
  fun h=>n (memFin.mpr ⟨l,h.mono diffSub⟩)
 have j:((tile G r.1 r.2).drop p).color.size=0:= by
  change ((tile G r.1 r.2).drop p).body.ncard=0
  rw [Set.not_nonempty_iff_eq_empty.mp u,Set.ncard_empty]
 rw [changeWeight,Color.width_zero j]
 rfl

lemma Compare.directed (i:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (s:Stable G (erased p)ᶜ) :
  Set.BijOn (Tile.move e) (arrows G) (arrows H):= by
 have r:=s.transport eq i.edges
 rw [i.rest] at r
 refine ⟨fun _ n=>(i.stable h t eq s n).1,(Tile.move e).injective.injOn,?_⟩
 intro j m
 exact ⟨Tile.move e.symm j,(i.inv.stable t h eq.symm r m).1,(Tile.move e).apply_symm_apply _⟩

lemma sum_bij_nat {I J:Type} [Fintype I] [Fintype J] {X:Set I} {Y:Set J} {e:I→ J}
  (he:Set.BijOn e X Y) {f:I→ℕ} {g:J→ℕ}
  (h:∀ i∈X,f i=g (e i)) :
  ∑ i∈X.toFinset,f i=∑ j∈Y.toFinset,g j:= by
 apply Finset.sum_bij (fun i _=>e i)
 ·intro i hi
  exact memFin.mpr (he.1 (memFin.mp hi))
 ·intro i hi j hj
  exact he.2.1 (memFin.mp hi) (memFin.mp hj)
 ·intro j hj
  obtain ⟨i,hi,hij⟩:=he.2.2 (memFin.mp hj)
  exact ⟨i,memFin.mpr hi,hij⟩
 exact fun i hi=>h i (memFin.mp hi)

lemma Compare.cost_cut (i:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (s:Stable G (erased p)ᶜ) :
  restScore G a b+2 * (((tile G a b).drop p).color.width - 1) =
   restScore H c d+2 * (((tile H c d).drop q).color.width - 1):= by
 rw [← h.edited_score,← t.edited_score,score_arrows,score_arrows]
 apply sum_bij_nat (i.directed h t eq s)
 rintro ⟨x,y⟩ l
 have j:=(i.stable h t eq s (show Link G x y from l)).2
 exact congrArg (fun c=>Color.width c - 1) (Tile.color_eq.mpr ⟨e,j⟩)

lemma Compare.cost_sweep (i:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (f:Strike.Full G a b p) (g:Strike.Full H c d q) :
  restScore G a b+2 * (inside G a b \ erased p).ncard =
   restScore H c d+2 * (inside H c d \ erased q).ncard:= by
 have j:Set.BijOn (Tile.move e) (others G a b) (others H c d):= by
  refine ⟨fun _ m=>(i.complete h t f g m).1,(Tile.move e).injective.injOn,?_⟩
  intro w r
  exact ⟨Tile.move e.symm w,(i.inv.complete t h g f r).1,(Tile.move e).apply_symm_apply _⟩
 rw [i.full_size h t eq f g]
 congr 1
 apply sum_bij_nat j
 rintro ⟨x,y⟩ l
 have o:=(i.complete h t f g l).2
 exact congrArg (fun c=>Color.width c - 1) (Tile.color_eq.mpr ⟨e,o⟩)
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d:V}
 {e:V≃V} {p q:V × V} {m:Mode}

lemma pool_strike (net:Net G) (s:Slack G 2) (l:Link G a b)
  (h:p∈(tile G a b).pool m):Strike G a b p:= by
 cases m
 ·exact (cut_strike net l s h).1
 exact (sweep_strike net l s h).1

lemma Compare.pool (i:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (f:(dirs G).ncard=(dirs H).ncard)
  (s:Slack G 2) (k:p∈(tile G a b).pool m) :
  q∈(tile H c d).pool m ∧
  restScore G a b+2 * ((tile G a b).price p m - 1) =
   restScore H c d+2 * ((tile H c d).price q m - 1):= by
 cases m
 ·exact ⟨i.cut h t eq s k,i.cost_cut h t eq (cut_strike h.net h.link s k).2⟩
 have g:=(sweep_strike h.net h.link s k).2
 have j:=i.inv.full t h g f.le
 refine ⟨⟨thin_iff.mpr ⟨t.sub,t.light⟩,t.full_iff.mp j⟩,?_⟩
 have o:=i.cost_sweep h t eq g j
 change restScore G a b+2 * (1+(inside G a b \ erased p).ncard - 1) =
  restScore H c d+2 * (1+(inside H c d \ erased q).ncard - 1)
 omega

lemma Compare.value (i:Compare G H p q e) (h:Strike G a b p) (t:Strike H c d q)
  (eq:(core G).ncard=(core H).ncard) (f:(dirs G).ncard=(dirs H).ncard)
  (s:Slack G 2) (k:p∈(tile G a b).moves m) :
  score H≤ score G∧(score H=score G→ q∈(tile H c d).moves m):= by
 obtain ⟨l,j⟩:=i.pool h t eq f s k.1
 rw [k.2,← h.score] at j
 have u:=link_price t.net t.link l
 have v:=(tile H c d).color.width_pos
 rw [t.score]
 exact ⟨by omega,fun z=>⟨l,by omega⟩⟩

lemma Couple.bound (r:Couple G H) (s:Slack G 2) (t:Slack H 2):score H≤ score G:= by
 obtain ⟨⟨a,b⟩,l,f⟩:=r.left.nontrivial
 change Link G a b at l
 obtain ⟨m,p,k⟩:=link_move r.left l f
 have h:=pool_strike r.left s l k.1
 obtain ⟨e,c,d,i,u⟩:=r.transport t h
 exact (i.value h u r.k (r.dirs s t) s k).1

lemma Couple.value (r:Couple G H) (s:Slack G 2) (t:Slack H 2):score G=score H :=
 le_antisymm (r.symm.bound t s) (r.bound s t)

lemma Couple.moves (r:Couple G H) (s:Slack G 2) (t:Slack H 2) (l:Link G a b)
  (k:p∈(tile G a b).moves m) :
  ∃ (e:V≃V) (c d:V),Compare G H p (r.box p) e ∧
   Strike G a b p∧Strike H c d (r.box p)∧r.box p∈(tile H c d).moves m:= by
 have h:=pool_strike r.left s l k.1
 obtain ⟨e,c,d,i,u⟩:=r.transport t h
 exact ⟨e,c,d,i,h,u,(i.value h u r.k (r.dirs s t) s k).2 (r.value s t).symm⟩
end OMA.SP

namespace OMA.SP
open Classical
open Tile (Mark)
variable {V:Type} [Fintype V] {G:SimpleGraph V} {a b:V}
 {A B:Tile V} {p:V × V} {m:Mode} {e:V≃V}

private def rev:Mark V→ Mark V:=Option.map Color.flip

omit [Fintype V] in
lemma rev_rev (c:Mark V):rev (rev c)=c:= by
 cases c <;> simp [rev,Color.flip_flip]

omit [Fintype V] in
lemma rev_eq {x y:Mark V}:rev x=rev y↔x=y :=
 (Function.LeftInverse.injective (show Function.LeftInverse (@rev V) rev from rev_rev)).eq_iff

private noncomputable def sizeOfMark:Mark V→ℕ
 | none=>0
 | some c=>c.size

omit [Fintype V] in
lemma sizeOfMark_rev (c:Mark V):sizeOfMark (rev c)=sizeOfMark c:= by
 cases c with
 | none=>rfl
 | some c=>exact Color.size_flip c
namespace Tile

omit [Fintype V] in
lemma mark_flip (B:Tile V):B.flip.mark=rev B.mark:= by
 unfold mark
 change (if B.body.Nonempty then _ else _)=_
 split <;> rfl

omit [Fintype V] in
lemma out_flip (B:Tile V) (p:V × V) (m:Mode):B.flip.out p m=rev (B.out p m):= by
 cases m
 ·exact mark_flip (B.drop p)
 rfl

lemma used (h:p∈A.moves m):A.ThinPair p:= by
 cases m <;> exact h.1.1

lemma shrinks (h:p∈A.moves m):sizeOfMark (A.out p m)< A.color.size:= by
 have k:(A.drop p).body.ncard< A.color.size:=drop_smaller (used h)
 cases m with
 | sweep=>exact Nat.zero_le _ |>.trans_lt k
 | contract =>
  change sizeOfMark (A.drop p).mark<_
  unfold mark
  split
  ·exact k
  exact Nat.zero_le _ |>.trans_lt k

private noncomputable def replies (A:Tile V) (F:Mark V→ℚ) :=
 ∑ m:Mode,∑ p∈(A.moves m).toFinset,F (A.out p m)

lemma Matches.replies (i:A.Matches B e) (F:Mark V→ℚ) :
  A.replies F=B.replies F:= by
 apply Finset.sum_congr rfl
 intro m _
 apply bij_sum (i.moves m)
 exact fun p _=>congrArg F (i.out p m)

lemma replies_flip (A:Tile V) (F:Mark V→ℚ) :
  A.flip.replies F=A.replies (fun c=>F (rev c)):= by
 simp only [replies,flip_moves,out_flip]

lemma replies_mono (A:Tile V) {F L:Mark V→ℚ}
  (h:∀ c,sizeOfMark c< A.color.size→ F c=L c):A.replies F=A.replies L:= by
 apply Finset.sum_congr rfl
 intro m _
 apply Finset.sum_congr rfl
 exact fun p i=>h _ (shrinks (memFin.mp i))
end Tile

private noncomputable def response:Mark V→(Mark V→ℚ)→ℚ
 | none=>fun _=>0
 | some c=>Quotient.lift Tile.replies (by
   rintro A B ⟨e,t⟩
   exact funext t.replies) c

lemma response_color (A:Tile V) (F:Mark V→ℚ) :
  response (some A.color) F=A.replies F:=rfl

lemma response_mark (A:Tile V) (F:Mark V→ℚ) :
  response A.mark F=A.replies F:= by
 unfold Tile.mark
 split
 ·exact response_color _ _
 next n =>
  have eq (m:Mode):A.moves m=∅:= by
   apply Set.eq_empty_iff_forall_notMem.mpr
   exact fun p j=>n ⟨p.1,(Tile.used j).1⟩
  simp [response,Tile.replies,eq]

lemma response_flip (a:Mark V) (F:Mark V→ℚ) :
  response (rev a) F=response a (fun c=>F (rev c)):= by
 cases a with
 | none=>rfl
 | some c =>
  induction c using Quotient.inductionOn with
  | _ A=>exact Tile.replies_flip A F

lemma response_congr (a:Mark V) {F L:Mark V→ℚ}
  (h:∀ c,sizeOfMark c< sizeOfMark a→ F c=L c) :
  response a F=response a L:= by
 cases a with
 | none=>rfl
 | some c =>
  induction c using Quotient.inductionOn with
  | _ A=>exact Tile.replies_mono A h

lemma response_sum {I:Type} [Fintype I] (a:Mark V) (F:I→ Mark V→ℚ) :
  response a (fun c=>∑ i,F i c)=∑ i,response a (F i):= by
 cases a with
 | none=>simp [response]
 | some c =>
  induction c using Quotient.inductionOn with
  | _ A =>
   change A.replies (fun c=>∑ i,F i c)=∑ i,A.replies (F i)
   unfold Tile.replies
   rw [Finset.sum_comm (f:=fun i m=>∑ p∈(A.moves m).toFinset,F i (A.out p m))]
   apply Finset.sum_congr rfl
   exact fun _ _=>Finset.sum_comm

lemma response_add (a:Mark V) (F L:Mark V→ℚ) :
  response a (fun c=>F c+L c)=response a F+response a L:= by
 cases a with
 | none=>simp [response]
 | some c =>
  induction c using Quotient.inductionOn with
  | _ A =>
   change A.replies (fun c=>F c+L c)=A.replies F+A.replies L
   simp only [Tile.replies,Finset.sum_add_distrib]

private noncomputable def rate (a:Mark V):=response a (fun _=>1)

lemma rate_zero:rate (none:Mark V)=0:=rfl

lemma rate_rev (a:Mark V):rate (rev a)=rate a:=response_flip _ _

lemma response_const (a:Mark V) (q:ℚ):response a (fun _=>q)=rate a * q:= by
 cases a with
 | none=>simp [response,rate]
 | some c =>
  induction c using Quotient.inductionOn with
  | _ A =>
   change A.replies (fun _=>q)=A.replies (fun _=>1) * q
   simp only [Tile.replies,Finset.sum_mul,one_mul]

lemma rate_nonneg (a:Mark V):0≤ rate a:= by
 cases a with
 | none=>exact le_rfl
 | some c =>
  induction c using Quotient.inductionOn with
  | _ A =>
   change 0≤ A.replies (fun _=>1)
   exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>zero_le_one))

lemma link_rate (net:Net G) (l:Link G a b) (m:(tile G a b).mark≠none) :
  0< rate (tile G a b).mark:= by
 have h:(tile G a b).body.Nonempty:= by by_contra n;exact m (if_neg n)
 obtain ⟨i,p,k⟩:=link_move net l h
 rw [rate,response_mark]
 apply Finset.sum_pos' (fun _ _=>Finset.sum_nonneg (fun _ _=>zero_le_one))
 exact ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _=>zero_le_one)
  ⟨p,memFin.mpr k,zero_lt_one⟩⟩
end OMA.SP

namespace OMA.SP
open Classical
open Tile (Mark)

private abbrev Board (V P:Type):=P→ Mark V
namespace Board
variable {P V:Type} [Fintype P] [Fintype V] {A B:Board V P} {S:Set P} {p:P}

private def support (A:Board V P):={x | A x≠none}

private def Ready (A:Board V P):=∀ i∈support A,0< rate (A i)

private noncomputable def lengthSum (A:Board V P):=∑ i,sizeOfMark (A i)

private noncomputable def total (A:Board V P):=∑ i,rate (A i)

private noncomputable def put (A:Board V P) (i:P) (a:Mark V):Board V P :=
 fun x=>if x=i then a else A x

private noncomputable def mask (S:Set P) (A:Board V P):Board V P :=
 fun x=>if x∈S then A x else none

private noncomputable def process (A:Board V P) (F:Board V P→ℚ):ℚ :=
 ∑ x,response (A x) (fun b=>F (put A x b))

omit [Fintype V] in
lemma put_lt {a:Mark V} (h:sizeOfMark a< sizeOfMark (A p)) :
  lengthSum (put A p a)< lengthSum A:= by
 unfold lengthSum
 refine Finset.sum_lt_sum ?_ ⟨p,Finset.mem_univ _,by simpa [put] using h⟩
 intro x _
 by_cases e:x=p
 ·subst x;simpa [put] using h.le
 simp [put,e]

lemma process_congr (A:Board V P) {F L:Board V P→ℚ}
  (h:∀ B,lengthSum B< lengthSum A→ F B=L B):process A F=process A L:= by
 apply Finset.sum_congr rfl
 intro x _
 apply response_congr
 exact fun b i=>h _ (put_lt i)

lemma process_const (A:Board V P) (q:ℚ):process A (fun _=>q)=total A * q:= by
 simp only [process,total,Finset.sum_mul,response_const]

lemma process_add (A:Board V P) (F L:Board V P→ℚ) :
  process A (fun B=>F B+L B)=process A F+process A L:= by
 unfold process
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 exact response_add _ _ _

lemma process_sum {I:Type} [Fintype I] (A:Board V P) (F:I→ Board V P→ℚ) :
  process A (fun B=>∑ i,F i B)=∑ i,process A (F i):= by
 unfold process
 rw [Finset.sum_comm (f:=fun i x=>response (A x) (fun b=>F i (put A x b)))]
 apply Finset.sum_congr rfl
 intro i _
 exact response_sum (A i) (fun j b=>F j (put A i b))

lemma mask_total_lt (r:Ready A) (n:¬ support A⊆S):total (mask S A)< total A:= by
 obtain ⟨x,hx,o⟩:=notSub.mp n
 apply Finset.sum_lt_sum _ ⟨x,Finset.mem_univ _,by simpa [mask,o,rate_zero] using r x hx⟩
 intro i _
 by_cases hi:i∈S
 ·simp [mask,hi]
 simpa [mask,hi,rate_zero] using rate_nonneg (A i)

lemma process_mask (A:Board V P) (S:Set P) (F:Board V P→ℚ) :
  process A (fun B=>F (mask S B)) =
   (total A - total (mask S A)) * F (mask S A)+process (mask S A) F:= by
 unfold total process
 rw [← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 by_cases hi:i∈S
 ·have e (c:Mark V):mask S (put A i c)=put (mask S A) i c:= by
   ext x
   by_cases k:x=i
   ·subst x;simp [mask,put,hi]
   simp [mask,put,k]
  rw [show mask S A i=A i from if_pos hi,sub_self,zero_mul,zero_add]
  exact congrArg (response (A i)) (funext fun c=>congrArg F (e c))
 ·have e (c:Mark V):mask S (put A i c)=mask S A:= by
   ext x
   by_cases k:x=i
   ·subst x;simp [mask,hi]
   simp [mask,put,k]
  have q:response (A i) (fun c=>F (mask S (put A i c))) =
    response (A i) (fun _=>F (mask S A)) :=
   congrArg (response (A i)) (funext fun c=>congrArg F (e c))
  rw [q,response_const,show mask S A i=none from if_neg hi,rate_zero,sub_zero]
  exact (add_zero _).symm

lemma arith_inverse (F:Board V P→ℚ) (N:ℚ) (m:ℕ) :
  ∃ L:Board V P→ℚ,∀ A,lengthSum A< m→ total A< N →
   F A=(N - total A) * L A+process A L:= by
 induction m with
 | zero=>exact ⟨F,fun _ h=>(Nat.not_lt_zero _ h).elim⟩
 | succ m ih =>
  obtain ⟨L,h⟩:=ih
  let K:Board V P→ℚ:=fun A =>
   if lengthSum A< m then L A else (F A - process A L) / (N - total A)
  refine ⟨K,fun A j i=>?_⟩
  have e:=process_congr A (F:=K) (L:=L) (fun B b=>if_pos (by omega))
  rw [e]
  by_cases k:lengthSum A< m
  ·rw [show K A=L A from if_pos k]
   exact h A k i
  rw [show K A=_ from if_neg k,mul_div_cancel₀ _ (sub_ne_zero.mpr i.ne'),sub_add_cancel]
end Board
end OMA.SP

namespace OMA.SP.Board
open Tile (Mark)
variable {V:Type} [Fintype V] {P:Type} [Fintype P] [AddCommGroup P]
 {A B C:Board V P} {s t:P}

private def slide (s:P):P≃P :=
 ⟨fun x=>s+x,fun x=>x - s,by intro x;dsimp;abel,by intro x;dsimp;abel⟩

private def invert (s:P):P≃P :=
 ⟨fun x=>s - x,fun x=>s - x,fun _=>sub_sub_cancel _ _,fun _=>sub_sub_cancel _ _⟩

private def rot (A:Board V P) (t:P):Board V P:=fun x=>A (t+x)

private def mirror (A:Board V P) (t:P):Board V P:=fun x=>rev (A (t - x))

private def Aligned (A B:Board V P):Prop:=∃ t,B=rot A t∨B=mirror A t

private noncomputable def census (A:Board V P) (F:Board V P→ℚ) :=
 ∑ t,(F (rot A t)+F (mirror A t))
section
omit [Fintype V] [Fintype P]

lemma rot_rot (A:Board V P) (s t:P):rot (rot A s) t=rot A (s+t):= by
 funext x
 simp [rot,add_assoc]

lemma rot_mirror (A:Board V P) (s t:P):mirror (rot A s) t=mirror A (s+t):= by
 funext x
 simp [rot,mirror,← add_sub_assoc]

lemma mirror_rot (A:Board V P) (s t:P):rot (mirror A s) t=mirror A (s-t):= by
 funext x
 simp [rot,mirror,sub_add_eq_sub_sub]

lemma mirror_mirror (A:Board V P) (s t:P):mirror (mirror A s) t=rot A (s-t):= by
 funext x
 unfold mirror rot
 rw [rev_rev]
 congr 1
 abel

lemma rot_zero (A:Board V P):rot A 0=A:= by funext;simp [rot]

lemma Aligned.refl (A:Board V P):Aligned A A:=⟨0,Or.inl (rot_zero A).symm⟩

lemma Aligned.symm (h:Aligned A B):Aligned B A:= by
 obtain ⟨t,h | h⟩:=h
 ·exact ⟨-t,Or.inl (by rw [h,rot_rot,add_neg_cancel,rot_zero])⟩
 exact ⟨t,Or.inr (by rw [h,mirror_mirror,sub_self,rot_zero])⟩

lemma Aligned.trans (h:Aligned A B) (k:Aligned B C):Aligned A C:= by
 obtain ⟨s,h | h⟩:=h <;> obtain ⟨t,k | k⟩:=k
 ·exact ⟨s+t,Or.inl (by rw [k,h,rot_rot])⟩
 ·exact ⟨s+t,Or.inr (by rw [k,h,rot_mirror])⟩
 ·exact ⟨s-t,Or.inr (by rw [k,h,mirror_rot])⟩
 ·exact ⟨s-t,Or.inl (by rw [k,h,mirror_mirror])⟩

lemma rot_put (A:Board V P) (x t:P) (c:Mark V) :
  rot (put A (t+x) c) t=put (rot A t) x c:= by
 funext z
 have k:t+z=t+x↔z=x:=(slide t).injective.eq_iff
 unfold rot put
 by_cases i:z=x
 ·rw [if_pos (k.mpr i),if_pos i]
 rw [if_neg (k.not.mpr i),if_neg i]

lemma mirror_put (A:Board V P) (x t:P) (c:Mark V) :
  mirror (put A (t-x) c) t=put (mirror A t) x (rev c):= by
 funext z
 have k:t - z=t - x↔z=x:=(invert t).injective.eq_iff
 unfold mirror put
 by_cases i:z=x
 ·rw [if_pos (k.mpr i),if_pos i]
 rw [if_neg (k.not.mpr i),if_neg i]

lemma rev_none {c:Mark V}:rev c=none↔c=none:= by
 exact rev_eq (y:=none)

lemma Aligned.card (h:Aligned A B):(support A).ncard=(support B).ncard:= by
 obtain ⟨t,rfl | rfl⟩:=h
 ·have e:slide t '' support (rot A t)=support A:= by
   ext x
   obtain ⟨i,rfl⟩:=(slide t).surjective x
   exact (show slide t i∈slide t '' support (rot A t)↔i∈support (rot A t) by simp)
  rw [← e,cardImg _ (slide t).injective]
 ·have e:invert t '' support (mirror A t)=support A:= by
   ext x
   obtain ⟨i,rfl⟩:=(invert t).surjective x
   have j:invert t i∈invert t '' support (mirror A t)↔i∈support (mirror A t):= by simp
   rw [j]
   exact not_congr rev_none
  rw [← e,cardImg _ (invert t).injective]
end

omit [Fintype V] in
lemma Aligned.census (h:Aligned A B) (F:Board V P→ℚ):Board.census A F=Board.census B F:= by
 symm
 obtain ⟨s,rfl | rfl⟩:=h
 ·apply Fintype.sum_equiv (slide s)
  intro t
  rw [rot_rot,rot_mirror]
  rfl
 ·apply Fintype.sum_equiv (invert s)
  intro t
  rw [mirror_rot,mirror_mirror,add_comm]
  rfl

omit [Fintype P] in
lemma Aligned.ready (h:Aligned A B) (r:Ready A):Ready B:= by
 obtain ⟨t,rfl | rfl⟩:=h
 ·exact fun i m=>r _ m
 intro i m
 change 0< rate (rev (A (t-i)))
 rw [rate_rev]
 exact r (t-i) (fun k=>m (by simp [mirror,k,rev]))

lemma Aligned.total (h:Aligned A B):Board.total A=Board.total B:= by
 symm
 obtain ⟨t,rfl | rfl⟩:=h
 ·exact (slide t).sum_comp (fun x=>rate (A x))
 ·unfold Board.total mirror
  simp_rw [rate_rev]
  exact (invert t).sum_comp (fun x=>rate (A x))

lemma process_rot (A:Board V P) (t:P) (F:Board V P→ℚ) :
  process A (fun B=>F (rot B t))=process (rot A t) F:= by
 symm
 apply Fintype.sum_equiv (slide t)
 intro x
 change response (A (t+x)) _=response (A (t+x)) (fun c=>F (rot (put A (t+x) c) t))
 simp_rw [rot_put]

lemma process_mirror (A:Board V P) (t:P) (F:Board V P→ℚ) :
  process A (fun B=>F (mirror B t))=process (mirror A t) F:= by
 symm
 apply Fintype.sum_equiv (invert t)
 intro x
 change response (rev (A (t-x))) _=response (A (t-x)) (fun c=>F (mirror (put A (t-x) c) t))
 rw [response_flip]
 simp_rw [mirror_put]

lemma process_census (A:Board V P) (F:Board V P→ℚ) :
  process A (fun B=>census B F)=census A (fun B=>process B F):= by
 unfold census
 rw [process_sum _ (fun t B=>F (rot B t)+F (mirror B t))]
 apply Finset.sum_congr rfl
 intro t _
 rw [process_add _ (fun B=>F (rot B t)) (fun B=>F (mirror B t)),
  process_rot,process_mirror]

private def Same (A B:Board V P):Prop :=
 ∀ F:Board V P→ℚ,process A (fun C=>census C F)=process B (fun C=>census C F)

lemma Same.total (h:Same A B):Board.total A=Board.total B:= by
 have j:=h (fun _=>1)
 have k (C:Board V P):census C (fun _=>1)=(Fintype.card P:ℚ) * 2:= by
  simp [census];ring
 simp_rw [k,process_const] at j
 exact mul_right_cancel₀ (by positivity) j
end OMA.SP.Board
namespace OMA.SP.Board
open Tile (Mark)
open Classical
variable {V:Type} [Fintype V] {P:Type} [Fintype P] [AddCommGroup P]
 {A B C D:Board V P} {S:Set P} {s t:P}

omit [Fintype V] in
lemma Aligned.length (h:Aligned A B):lengthSum A=lengthSum B:= by
 symm
 obtain ⟨t,rfl | rfl⟩:=h
 ·exact (slide t).sum_comp (fun x=>sizeOfMark (A x))
 ·unfold lengthSum mirror
  simp_rw [sizeOfMark_rev]
  exact (invert t).sum_comp (fun x=>sizeOfMark (A x))

omit [Fintype V] [AddCommGroup P] in
lemma mask_le (A:Board V P) (S:Set P):lengthSum (mask S A)≤ lengthSum A:= by
 apply Finset.sum_le_sum
 intro i _
 by_cases k:i∈S
 ·simp [mask,k]
 ·simp [mask,k,sizeOfMark]

omit [Fintype V] in
lemma census_congr {F L:Board V P→ℚ} (h:∀ C,Aligned A C→ F C=L C) :
  census A F=census A L:= by
 apply Finset.sum_congr rfl
 intro t _
 rw [h _ ⟨t,Or.inl rfl⟩,h _ ⟨t,Or.inr rfl⟩]

private def Proper (A B:Board V P) :=
 ∀ S:Set P,S.ncard<(support A).ncard→ S.ncard<(support B).ncard →
 ∀ F:Board V P→ℚ,census A (fun U=>F (mask S U))=census B (fun U=>F (mask S U))

lemma Same.proper (h:Same A B) (ra:Ready A) (rb:Ready B):Proper A B:= by
 intro S na nb F
 obtain ⟨g,l⟩:=arith_inverse F (Board.total A) (lengthSum A+lengthSum B+1)
 have aux (X:Board V P) (r:Ready X) (u:S.ncard<(support X).ncard)
   (v:lengthSum X≤ lengthSum A+lengthSum B) (t:Board.total X=Board.total A) :
   census X (fun U=>F (mask S U)) =
    census X (fun U=>process U (fun D=>g (mask S D))):= by
  apply census_congr
  intro Y m
  have k:¬ support Y⊆S:= by
   intro i
   exact u.not_ge (m.card.le.trans (cardMono i))
  have f:=mask_total_lt (m.ready r) k
  have y:=m.length
  have z:=mask_le Y S
  rw [process_mask,← m.total,t]
  rw [← m.total,t] at f
  exact l (mask S Y) (by omega) f
 rw [aux A ra na (by omega) rfl,aux B rb nb (by omega) h.total.symm,← process_census,
  ← process_census]
 exact h _
section
omit [Fintype V]

lemma Proper.symm (h:Proper A B):Proper B A :=
 fun S i j F=>(h S j i F).symm

lemma Proper.move (h:Proper A B) (i:Aligned A C) (j:Aligned B D):Proper C D:= by
 intro S k l F
 rw [← i.census,← j.census]
 rw [← i.card] at k
 rw [← j.card] at l
 exact h S k l F

lemma Proper.test (h:Proper A B) (i:S.ncard<(support A).ncard)
  (j:S.ncard<(support B).ncard) {F:Board V P→ℚ}
  (f:∀ C,F (mask S C)=F C):census A F=census B F:= by
 have l:=h S i j F
 simpa only [f] using l

lemma Proper.match_on (h:Proper A B) (i:S.ncard<(support A).ncard)
  (j:S.ncard<(support B).ncard):∃ C,Aligned B C∧∀ x∈S,C x=A x:= by
 let F:Board V P→ℚ:=fun T=>if T=mask S A then 1 else 0
 have nn (T:Board V P):0≤ F T:= by unfold F;split <;> norm_num
 have k:0< census A (fun U=>F (mask S U)):= by
  apply Finset.sum_pos' (fun _ _=>add_nonneg (nn _) (nn _))
  refine ⟨0,Finset.mem_univ _,add_pos_of_pos_of_nonneg ?_ (nn _)⟩
  simp [rot_zero,F]
 rw [h S i j F] at k
 obtain ⟨t,_,w⟩:=Finset.exists_ne_zero_of_sum_ne_zero k.ne'
 change F (mask S (rot B t))+F (mask S (mirror B t))≠0 at w
 have aux (C:Board V P) (r:Aligned B C) (o:F (mask S C)≠0) :
   ∃ C,Aligned B C∧∀ x∈S,C x=A x:= by
  have e:mask S C=mask S A:= by by_contra n;exact o (if_neg n)
  exact ⟨C,r,fun x m=>by simpa [mask,m] using congrFun e x⟩
 by_cases n:F (mask S (rot B t))=0
 ·exact aux _ ⟨t,Or.inr rfl⟩ (fun z=>w (by rw [n,z,add_zero]))
 exact aux _ ⟨t,Or.inl rfl⟩ n
end
end OMA.SP.Board
namespace OMA.SP.Board
open Classical
open Tile (Mark)
variable {V P:Type} [Fintype P] [AddCommGroup P]
 {A B:Board V P} {a b c d:Mark V} {p q t:P}

private noncomputable def hit (a c:Mark V):ℚ:=if c=a then 1 else 0

lemma hit_rev (a c:Mark V):hit a (rev c)=hit (rev a) c:= by
 have e:rev c=a↔c=rev a:= by rw [← rev_eq (x:=c),rev_rev]
 simp only [hit,e]

lemma hit_self (a:Mark V):hit a a=1:=if_pos rfl

lemma hit_zero (h:a≠none):hit a none=0:=if_neg h.symm

lemma rev_ne (h:a≠none):rev a≠none:=fun k=>h (rev_none.mp k)

private noncomputable def single (a:Mark V) (A:Board V P):=hit a (A 0)

private noncomputable def pair (a b:Mark V) (t:P) (A:Board V P) :=
 hit a (A 0) * hit b (A t)

private noncomputable def arc (a b:Mark V) (t:P) (A:Board V P) :=
 ∑ x,hit a (A x) * hit b (A (x+t))

omit [AddCommGroup P] in
lemma one_put (h:A p=none) (u:a≠none) (c:Mark V) :
  (∑ x,hit a (put A p c x))=(∑ x,hit a (A x))+hit a c:= by
 calc
  _=∑ x,(hit a (A x)+if x=p then hit a c else 0):= by
   apply Finset.sum_congr rfl
   intro x _
   by_cases i:x=p
   ·subst x
    simp [put,h,hit_zero u]
   simp [put,i]
  _=_:= by rw [Finset.sum_add_distrib];simp

lemma single_put (h:A p=none) (u:a≠none) (c:Mark V) :
  census (put A p c) (single a) =
   census A (single a)+(hit a c+hit (rev a) c):= by
 simp only [census,single,rot,mirror,add_zero,sub_zero,hit_rev,Finset.sum_add_distrib]
 rw [one_put h u,one_put h (rev_ne u)]
 ring

lemma arc_put (h:A p=none) (u:a≠none) (v:b≠none) (n:t≠0) (c:Mark V) :
  arc a b t (put A p c) =
   arc a b t A+hit a c * hit b (A (p+t))+hit b c * hit a (A (p-t)):= by
 calc
  _=∑ x,(hit a (A x) * hit b (A (x+t)) +
    (if x=p then hit a c * hit b (A (p+t)) else 0) +
    if x=p-t then hit b c * hit a (A (p-t)) else 0):= by
   apply Finset.sum_congr rfl
   intro x _
   by_cases i:x=p
   ·subst x
    have f:p+t≠p:=fun e=>n (add_left_cancel (e.trans (add_zero p).symm))
    have g:p≠p - t:=fun e=>f ((eq_sub_iff_add_eq.mp e))
    simp [put,h,hit_zero u,f,g]
   by_cases j:x=p-t
   ·have e:=eq_sub_iff_add_eq.mp j
    simp only [put,e,if_neg i,if_true,if_pos j,h,hit_zero v]
    rw [j]
    ring
   have k:x+t≠p:=fun l=>j (eq_sub_iff_add_eq.mpr l)
   simp [put,i,j,k]
  _=_:= by simp [arc,Finset.sum_add_distrib]

lemma pair_census (A:Board V P) (a b:Mark V) (t:P) :
  census A (pair a b t)=arc a b t A+arc (rev a) (rev b) (-t) A:= by
 simp only [census,pair,rot,mirror,add_zero,neg_zero,hit_rev,Finset.sum_add_distrib,arc,
  sub_eq_add_neg]

private noncomputable def effect (A:Board V P) (c a b:Mark V) (p t:P) :=
 hit a c * hit b (A (p+t))+hit b c * hit a (A (p-t)) +
 hit (rev a) c * hit (rev b) (A (p-t))+hit (rev b) c * hit (rev a) (A (p+t))

lemma pair_put (h:A p=none) (u:a≠none) (v:b≠none) (n:t≠0) (c:Mark V) :
  census (put A p c) (pair a b t)=census A (pair a b t)+effect A c a b p t:= by
 rw [pair_census,pair_census,arc_put h u v n,arc_put h (rev_ne u) (rev_ne v) (neg_ne_zero.mpr n)]
 simp only [effect,sub_neg_eq_add,← sub_eq_add_neg]
 ring

lemma Proper.tally (h:Proper A B) (na:3≤(support A).ncard) (nb:3≤(support B).ncard)
  (a:Mark V):census A (single a)=census B (single a):= by
 apply h.test (S:={0}) (by rw [cardOne];omega) (by rw [cardOne];omega)
 intro C;simp [single,mask]

lemma Proper.pairs (h:Proper A B) (na:3≤(support A).ncard) (nb:3≤(support B).ncard)
  (a b:Mark V) (t:P):census A (pair a b t)=census B (pair a b t):= by
 have k:({0,t}:Set P).ncard≤2:=erased_size (0,t)
 apply h.test (S:={0,t}) (by omega) (by omega)
 intro C;simp [pair,mask]

private structure Replace (A:Board V P) (p q:P) (c d:Mark V):Prop where
 vacant:A p=none
 vacant':A q=none
 left:c≠none
 right:d≠none
 many:3≤(support (put A p c)).ncard
 more:3≤(support (put A q d)).ncard
 counts:Proper (put A p c) (put A q d)

lemma Replace.label (r:Replace A p q c d):d=c∨d=rev c:= by
 have e:=r.counts.tally r.many r.more c
 rw [single_put r.vacant r.left,single_put r.vacant' r.left,add_right_inj,hit_self] at e
 by_contra! n
 unfold hit at e
 rw [if_neg n.1,if_neg n.2] at e
 split at e <;> norm_num at e

lemma Replace.equal (r:Replace A p q c d) (v:b≠none) (t:P) :
  effect A c c b p t=effect A d c b q t:= by
 by_cases n:t=0
 ·simp [effect,n,r.vacant,r.vacant',hit_zero v,hit_zero r.left,hit_zero (rev_ne v),
   hit_zero (rev_ne r.left)]
 have e:=r.counts.pairs r.many r.more c b t
 rw [pair_put r.vacant r.left v n,pair_put r.vacant' r.left v n] at e
 exact add_left_cancel e
end OMA.SP.Board
namespace OMA.SP.Board
open Tile (Mark)
open Classical
variable {V P:Type} [Fintype P] [AddCommGroup P]
 {A B:Board V P} {a b c d:Mark V} {p q t:P}

lemma hit_rev_arg {a b:Mark V} (k:rev a=a):hit (rev b) a=hit b a:= by
 rw [← hit_rev,k]

lemma hit_diff {a b:Mark V} (n:b≠a):hit a b=0:=if_neg n

lemma hit_ext {a b:Mark V} (f:∀ c,c≠none→ hit c a=hit c b):a=b:= by
 by_contra n
 by_cases h:a=none
 ·have k:b≠none:=fun z=>n (h.trans z.symm)
  have t:=f b k
  rw [hit_diff n,hit_self] at t
  norm_num at t
 have t:=f a h
 rw [hit_self,hit_diff (Ne.symm n)] at t
 norm_num at t

lemma Replace.symmetric (r:Replace A p q c c) (k:rev c=c) (v:b≠none) (t:P) :
  hit b (A (p+t)) - hit (rev b) (A (q-t)) =
   hit b (A (q+t)) - hit (rev b) (A (p-t)):= by
 have e:=r.equal v t
 unfold effect at e
 rw [hit_rev_arg (b:=b) k] at e
 rw [k,hit_self] at e
 by_cases i:b=c
 ·subst b
  rw [k,hit_self] at e
  rw [k]
  linarith
 rw [hit_diff (Ne.symm i)] at e
 linarith

lemma Replace.directed (r:Replace A p q c c) (k:rev c≠c) (v:b≠none) (i:b≠c)
  (t:P):hit b (A (p+t))=hit b (A (q+t)):= by
 have e:=r.equal v t
 unfold effect at e
 rw [hit_self,hit_diff (Ne.symm i),hit_diff k.symm] at e
 by_cases j:b=rev c
 ·subst b
  rw [rev_rev,hit_self] at e
  linarith
 have f:c≠rev b:=fun g=>j (by rw [g,rev_rev])
 rw [hit_diff f] at e
 linarith

lemma Replace.reflected (r:Replace A p q c (rev c)) (k:rev c≠c)
  (v:b≠none) (i:b≠c) (t:P) :
  hit b (A (p+t))=hit (rev b) (A (q-t)):= by
 have e:=r.equal v t
 unfold effect at e
 simp only [hit_self,hit_diff (Ne.symm i),hit_diff k.symm,hit_diff k,
  hit_diff (rev_eq.not.mpr (Ne.symm i))] at e
 by_cases j:b=rev c
 ·subst b
  simp only [rev_rev,hit_self] at e ⊢
  linarith
 have f:c≠rev b:=fun g=>j (by rw [g,rev_rev])
 rw [hit_diff f,hit_diff (Ne.symm j)] at e
 linarith

omit [Fintype P] in
lemma mirror_insert (h:∀ x,A x=rev (A (p+q-x))) (c:Mark V) :
  Aligned (put A p c) (put A q (rev c)):= by
 refine ⟨p+q,Or.inr ?_⟩
 funext x
 have k:p+q-x=p↔x=q:= by
  rw [sub_eq_iff_eq_add]
  exact ⟨fun i=>(add_left_cancel i).symm,fun i=>by rw [i]⟩
 by_cases t:x=q
 ·simp [mirror,put,t]
 simp [mirror,put,k,t,h x]

lemma Replace.opposite (r:Replace A p q c (rev c)) :
  Aligned (put A p c) (put A q (rev c))∨rev c=c:= by
 by_cases k:rev c=c
 ·exact Or.inr k
 left
 apply mirror_insert
 intro x
 apply hit_ext
 intro b v
 rw [hit_rev]
 by_cases i:b=c
 ·subst b
  have e:=r.reflected k (rev_ne r.left) k (q-x)
  rw [rev_rev,show p+(q-x)=p+q-x by abel,sub_sub_cancel] at e
  exact e.symm
 have e:=r.reflected k v i (x-p)
 rw [show p+(x-p)=x by abel,show q-(x-p)=p+q-x by abel] at e
 exact e
end OMA.SP.Board
namespace OMA.SP.Board
open Tile (Mark)
open Classical
variable {V:Type} {N:ℕ} [NeZero N] {A B:Board V (ZMod N)} {c d:Mark V}
 {p q u:ZMod N} {r j:ℕ}

lemma periodic_zero (f:ZMod N→ℚ) (i:j< r)
  (shift:∀ t,f (u+(r:ZMod N)+t)=f (u+(j:ZMod N)+t))
  (vacant:∀ k:ℕ,j≤ k→ k< r→ f (u+k)=0) (x:ZMod N):f x=0:= by
 have all (k:ℕ):f (u+j+(k:ZMod N))=0:= by
  induction k using Nat.strong_induction_on with
  | h k ih =>
   by_cases m:j+k< r
   ·have e:=vacant (j+k) (by omega) m
    rwa [Nat.cast_add,← add_assoc] at e
   let t:=j+k - r
   have h:j+k=r+t:= by unfold t;omega
   have e:u+(j:ZMod N)+k=u+r+(t:ZMod N):= by
    rw [add_assoc,← Nat.cast_add,h,Nat.cast_add,add_assoc]
   rw [e,shift]
   exact ih t (by omega)
 have m:=all (x-(u+j)).val
 rwa [ZMod.natCast_zmod_val,add_sub_cancel] at m

private def Uniform (A:Board V (ZMod N)) (c:Mark V):=∀ i∈support A,A i=c

private def Hard (A B:Board V (ZMod N)) :=
 ∃ C D c,Aligned A C∧Aligned B D∧rev c≠c∧Uniform C c∧Uniform D c

omit [NeZero N] in
lemma Hard.symm (h:Hard A B):Hard B A:= by
 obtain ⟨C,D,c,i,j,t,f,g⟩:=h
 exact ⟨D,C,c,j,i,t,g,f⟩

omit [NeZero N] in
lemma Hard.lift {C D:Board V (ZMod N)} (h:Hard C D)
  (a:Aligned A C) (b:Aligned B D):Hard A B:= by
 obtain ⟨X,Y,c,i,j,t,f,g⟩:=h
 exact ⟨X,Y,c,a.trans i,b.trans j,t,f,g⟩

lemma Replace.gap (h:Replace A (u+r) (u+j) c c)
  (le:j≤ r) (f:∀ k:ℕ,k≤ r→ A (u+k)=none) :
  Aligned (put A (u+r) c) (put A (u+j) c) ∨
   Hard (put A (u+r) c) (put A (u+j) c):= by
 rcases le.eq_or_lt with e | i
 ·subst j
  exact Or.inl (.refl _)
 by_cases s:rev c=c
 ·left
  have m:∀ x,A x=rev (A ((u+r)+(u+j)-x)):= by
   intro x
   apply hit_ext
   intro b v
   rw [hit_rev]
   let L:=fun x=>hit b (A x) - hit (rev b) (A ((u+r)+(u+j)-x))
   have shift (t:ZMod N):L (u+r+t)=L (u+j+t):= by
    unfold L
    rw [show u+r+(u+j)-(u+r+t)=u+j-t by abel,show u+r+(u+j)-(u+j+t)=u+r-t by abel]
    exact h.symmetric s v t
   have w (k:ℕ) (lo:j≤ k) (hi:k< r):L (u+k)=0:= by
    have e:u+r+(u+j)-(u+k)=u+((r+j-k:ℕ):ZMod N):= by
     rw [Nat.cast_sub (by omega),Nat.cast_add]
     abel
    unfold L
    rw [e,f _ hi.le,f _ (by omega),hit_zero v,hit_zero (rev_ne v),sub_zero]
   exact sub_eq_zero.mp (periodic_zero L i shift w x)
  have k:=mirror_insert (p:=u+r) (q:=u+j) m c
  rw [s] at k
  exact k
 right
 have rich:Uniform A c:= by
  intro x hx
  by_contra n
  have v:A x≠none:=hx
  have e:=periodic_zero (fun z=>hit (A x) (A z)) i (h.directed s v n)
   (fun k _ hi=>by rw [f _ hi.le,hit_zero v]) x
  rw [hit_self] at e
  norm_num at e
 have b (p:ZMod N):Uniform (put A p c) c:= by
  intro i h
  by_cases e:i=p
  ·exact if_pos e
  exact (show put A p c i=A i from if_neg e).trans
   (rich i (fun k=>h (by rw [put,if_neg e,k])))
 exact ⟨_,_,c,.refl _,.refl _,s,b _,b _⟩

lemma Replace.near (h:Replace A (u+r) (u+j) c d)
  (le:j≤ r) (f:∀ k:ℕ,k≤ r→ A (u+k)=none) :
  Aligned (put A (u+r) c) (put A (u+j) d) ∨
   Hard (put A (u+r) c) (put A (u+j) d):= by
 rcases h.label with e | e
 ·subst d;exact h.gap le f
 subst d
 rcases h.opposite with k | k
 ·exact Or.inl k
 rw [k] at h ⊢
 exact h.gap le f

private def Hole (A:Board V (ZMod N)) (u:ZMod N) (r:ℕ):=∀ k:ℕ,k< r→ A (u+k)=none

lemma Hole.lt (h:Hole A u r) (n:3≤(support A).ncard):r< N:= by
 by_contra! k
 obtain ⟨x,hx⟩:=(cardPos (finSet _)).mp (show 0<(support A).ncard by omega)
 have j:=h (x-u).val (lt_of_lt_of_le (ZMod.val_lt _) k)
 rw [ZMod.natCast_zmod_val,add_sub_cancel] at j
 exact hx j

omit [NeZero N] in
lemma Hole.extend (h:Hole A u r) (g:A (u+r)=none):Hole A u (r+1):= by
 intro k f
 rcases Nat.lt_or_eq_of_le (show k≤ r by omega) with l | l
 ·exact h k l
 rw [l];exact g

lemma Proper.at_hole (h:Proper A B) (n:3≤(support A).ncard)
  (eq:(support A).ncard=(support B).ncard) (k:Hole A u r)
  (g:A (u+r)≠none) (lim:∀ C,Aligned B C→¬ Hole C u (r+1)) :
  Aligned A B∨Hard A B:= by
 let p:=u+(r:ZMod N)
 let S:=support A \ {p}
 have ns:S.ncard+1=(support A).ncard :=
  cardErase (show p∈support A from g) (finSet _)
 obtain ⟨C,t,m⟩:=h.match_on (S:=S) (by omega) (by omega)
 have nc:=t.card
 have inc:S⊆support C:=fun x hx j=>hx.1 ((m x hx).symm.trans j)
 have o:∃ j:ℕ,j≤ r∧C (u+j)≠none:= by
  by_contra! i
  exact lim C t (fun j f=>i _ (by omega))
 obtain ⟨j,hj,y⟩:=o
 let q:=u+(j:ZMod N)
 let D:=mask S A
 have off (x:ZMod N) (f:x∉S):D x=none:=if_neg f
 have free (z:ℕ) (hz:z≤ r):u+(z:ZMod N)∉S:= by
  intro i
  rcases hz.eq_or_lt with l | l
  ·exact i.2 (by rw [l];rfl)
  exact i.1 (k z l)
 have union_eq:insert q S=support C:= by
  apply eqOfCard (insSub (show q∈support C from y) inc)
  rw [Set.ncard_insert_of_notMem (free j hj)]
  omega
 have a:put D p (A p)=A:= by
  funext x
  by_cases xp:x=p
  ·subst x;exact if_pos rfl
  rw [put,if_neg xp]
  by_cases ix:x∈S
  ·exact if_pos ix
  rw [off _ ix]
  by_contra f
  exact ix ⟨Ne.symm f,xp⟩
 have b:put D q (C q)=C:= by
  funext x
  by_cases xq:x=q
  ·subst x;exact if_pos rfl
  rw [put,if_neg xq]
  by_cases ix:x∈S
  ·exact (show D x=A x from if_pos ix).trans (m _ ix).symm
  rw [off _ ix]
  by_contra f
  have i:x∈support C:=Ne.symm f
  rw [← union_eq] at i
  exact ix (i.resolve_left xq)
 have z:Replace D (u+r) (u+j) (A p) (C q):= by
  refine ⟨off _ (free r le_rfl),off _ (free j hj),g,y,?_,?_,?_⟩
  ·rw [show u+(r:ZMod N)=p from rfl,a];exact n
  ·rw [show u+(j:ZMod N)=q from rfl,b];omega
  ·rw [show u+(r:ZMod N)=p from rfl,show u+(j:ZMod N)=q from rfl,a,b]
   exact h.move (.refl A) t
 have w:=z.near hj (fun x e=>off _ (free x e))
 rw [show u+(r:ZMod N)=p from rfl,show u+(j:ZMod N)=q from rfl,a,b] at w
 exact w.imp (fun i=>i.trans t.symm) (fun i=>i.lift (.refl A) t)

lemma Proper.locate (h:Proper A B) (n:3≤(support A).ncard)
  (eq:(support A).ncard=(support B).ncard):Aligned A B∨Hard A B:= by
 let F:={r:ℕ | r< N∧∃ C u,(Aligned A C∨Aligned B C)∧Hole C u r}
 have fin:F.Finite:=(Set.finite_Iio N).subset (fun _ f=>f.1)
 have z:0∈F:=⟨NeZero.pos N,A,0,Or.inl (.refl A),fun _ h=>(Nat.not_lt_zero _ h).elim⟩
 obtain ⟨r,⟨_,C,u,w,k⟩,max⟩:=Set.exists_max_image F id fin ⟨0,z⟩
 have lim (D:Board V (ZMod N)) (i:Aligned A D∨Aligned B D):¬ Hole D u (r+1):= by
  intro o
  have d:3≤(support D).ncard:=i.elim (fun j=>n.trans j.card.le)
   (fun j=>n.trans (eq.le.trans j.card.le))
  exact (Nat.not_succ_le_self r) (max _ ⟨o.lt d,D,u,i,o⟩)
 have g:C (u+r)≠none:=fun m=>lim C w (k.extend m)
 rcases w with ac | bc
 ·have o:=(h.move ac (.refl B)).at_hole (n.trans ac.card.le) (ac.card.symm.trans eq) k g
   (fun D j=>lim D (Or.inr j))
  exact o.imp ac.trans (fun i=>i.lift ac (.refl B))
 have j:=eq.trans bc.card
 have o:=(h.symm.move bc (.refl A)).at_hole (n.trans j.le) j.symm k g
  (fun D i=>lim D (Or.inl i))
 exact o.imp (fun i=>(bc.trans i).symm) (fun i=>i.symm.lift (.refl A) bc)
end OMA.SP.Board
namespace OMA.SP
open Tile (Mark)
open Classical
variable {V P:Type} [Fintype V] [Fintype P] [AddCommGroup P]
 {A B C D:Board V P} {a c d:Mark V} {x y:P} {T:Tile V}
 {m:Mode} {p:V × V}

lemma response_nonneg (a:Mark V) {F:Mark V→ℚ} (h:∀ i,0≤ F i):0≤ response a F:= by
 cases a with
 | none=>exact le_rfl
 | some c =>
  induction c using Quotient.inductionOn with
  | _ A =>
   change 0≤ A.replies F
   exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>h _))

lemma response_positive {F:Mark V→ℚ} (h:∀ i,0≤ F i)
  (k:p∈T.moves m) (u:0< F (T.out p m)):0< response (some T.color) F:= by
 rw [response_color]
 apply Finset.sum_pos' (fun _ _=>Finset.sum_nonneg (fun _ _=>h _))
 exact ⟨m,Finset.mem_univ _,Finset.sum_pos' (fun _ _=>h _) ⟨p,memFin.mpr k,u⟩⟩
namespace Board

lemma Same.move (h:Same A B) (s:Aligned A C) (t:Aligned B D):Same C D:= by
 intro F
 rw [process_census,process_census,← s.census,← t.census,← process_census,← process_census]
 exact h F

lemma Same.edit (h:Same A B) (g:A x=some T.color) (k:p∈T.moves m) :
  ∃ y∈support B,∃ d,Aligned (put B y d) (put A x (T.out p m)):= by
 let C:=put A x (T.out p m)
 let F:Board V P→ℚ:=fun L=>if L=C then 1 else 0
 have f (L:Board V P):0≤ F L:= by unfold F;split <;> norm_num
 have z (L:Board V P):0≤ census L F:=Finset.sum_nonneg
  (fun _ _=>add_nonneg (f _) (f _))
 have j:0< census C F:= by
  apply Finset.sum_pos' (fun _ _=>add_nonneg (f _) (f _))
  refine ⟨0,Finset.mem_univ _,add_pos_of_pos_of_nonneg ?_ (f _)⟩
  simp [F,rot_zero]
 have i:0< process A (fun U=>census U F):= by
  apply Finset.sum_pos' (fun _ _=>response_nonneg _ (fun _=>z _))
  refine ⟨x,Finset.mem_univ _,?_⟩
  rw [g]
  exact response_positive (fun _=>z _) k j
 rw [h F] at i
 obtain ⟨y,_,u⟩:=Finset.exists_ne_zero_of_sum_ne_zero i.ne'
 have by':B y≠none:= by intro l;rw [l] at u;exact u rfl
 have w:∃ d,census (put B y d) F≠0:= by
  by_contra! n
  apply u
  simp_rw [n,response_const,mul_zero]
 obtain ⟨d,nd⟩:=w
 obtain ⟨t,_,v⟩:=Finset.exists_ne_zero_of_sum_ne_zero nd
 refine ⟨y,by',d,t,?_⟩
 by_contra! r
 exact v (by simp [F,C,r.1.symm,r.2.symm])

private def Mobile (A:Board V P):=∀ i,rev (A i)≠A i →
 ∃ T:Tile V,A i=some T.color∧∃ m,∃ p∈T.moves m,T.out p m≠none

omit [Fintype P] in
lemma Aligned.mobile (h:Aligned A B) (m:Mobile A):Mobile B:= by
 obtain ⟨t,rfl | rfl⟩:=h
 ·exact fun i v=>m (t+i) v
 intro i v
 have e:rev (A (t-i))≠A (t-i):=fun k=>v (by unfold mirror;rw [k,k])
 obtain ⟨T,g,d,p,u,r⟩:=m (t-i) e
 exact ⟨T.flip,by unfold mirror;rw [g];rfl,d,p,by rw [Tile.flip_moves];exact u,
  by rw [Tile.out_flip];exact rev_ne r⟩

omit [Fintype V] [Fintype P] [AddCommGroup P] in
lemma put_support (h:x∈support A):support (put A x c)⊆support A:= by
 intro y hy
 by_cases e:y=x
 ·exact e.symm▸h
 exact fun j=>hy (by rw [put,if_neg e,j])

omit [Fintype V] [Fintype P] [AddCommGroup P] in
lemma support_put (h:x∈support A) (k:c≠none) :
  support (put A x c)=support A:= by
 refine setEq (put_support h) ?_
 intro y hy
 by_cases e:y=x
 ·exact fun i=>k (by simpa [put,e] using i)
 exact fun i=>hy (by simpa [put,e] using i)
end Board
end OMA.SP

namespace OMA.SP.Board
open Tile (Mark)
open Classical
variable {V:Type} {N:ℕ} [NeZero N] {A B:Board V (ZMod N)} {c d a:Mark V} {x y:ZMod N}

lemma Uniform.tie (u:Uniform A c) (v:Uniform B c) (k:rev c≠c)
  (n:3≤(support A).ncard) (eq:(support A).ncard=(support B).ncard)
  (h:x∈support A) (j:y∈support B) (ne:a≠none)
  (m:Aligned (put B y d) (put A x a)):Aligned A B:= by
 have s:=m.card
 rw [support_put h ne] at s
 have i:=eqOfCard (put_support (c:=d) j) (eq.symm.trans s.symm).le
 obtain ⟨t,e | e⟩:=m
 ·apply Aligned.symm
  refine ⟨t,Or.inl ?_⟩
  funext z
  have f:z∈support A↔t+z∈support B:= by
   rw [← support_put h ne,← i,e]
   rfl
  change A z=B (t+z)
  by_cases q:z∈support A
  ·exact (u z q).trans (v _ (f.mp q)).symm
  have g:t+z∉support B:=fun b=>q (f.mpr b)
  simp only [support,Set.mem_ofPred_eq,ne_eq,not_not] at g q
  rw [q,g]
 ·have f:¬ support A⊆{x,t-y}:= by
   intro z
   have a:=(cardMono z).trans (erased_size (x,t-y))
   omega
  obtain ⟨z,hz,jz⟩:=notSub.mp f
  have zx:z≠x:=fun q=>jz (Or.inl q)
  have zy:t-z≠y:=fun q=>jz (Or.inr (by rw [← q,sub_sub_cancel];rfl))
  have w:=congrFun e z
  rw [put,if_neg zx,mirror,put,if_neg zy,u z hz] at w
  have r:t-z∈support B:=fun p =>
   (show A z≠none from hz) (by rw [u z hz,w,p];rfl)
  rw [v _ r] at w
  exact (k w.symm).elim
variable [Fintype V]

theorem Same.align (h:Same A B) (ra:Ready A) (rb:Ready B) (mobile:Mobile A)
  (n:3≤(support A).ncard) (eq:(support A).ncard=(support B).ncard):Aligned A B:= by
 rcases (h.proper ra rb).locate n eq with t | ⟨C,D,c,i,j,k,u,v⟩
 ·exact t
 have nc:=n.trans i.card.le
 obtain ⟨x,hx⟩:=(cardPos (finSet _)).mp (show 0<(support C).ncard by omega)
 obtain ⟨T,w,m,p,b,d⟩:=i.mobile mobile x (by rw [u _ hx];exact k)
 obtain ⟨y,hy,a,f⟩:=(h.move i j).edit w b
 have z:=u.tie v k nc (i.card.symm.trans (eq.trans j.card)) hx hy d f
 exact i.trans (z.trans j.symm)
end OMA.SP.Board
namespace OMA.SP
open Classical
variable {V:Type} [Fintype V] {G:SimpleGraph V} {a b x y:V} {X Y:Set V} {p:V × V}

private def Reflects (G:SimpleGraph V) (a b:V) (X:Set V):Prop :=
 ∃ e:V≃V,(∀ x∉X,e x=x)∧e '' X=X ∧
  (Frame.mk G a b).Fits (Frame.mk G b a) e X

lemma Narrow.reflects (h:Narrow G a b X) (n:NearHigh G):Reflects G a b X:= by
 obtain ⟨x,hx,i⟩:=h.left
 obtain ⟨y,hy,j⟩:=h.right
 have eq:=h.ends n hx i hy j
 let e:=Equiv.swap x y
 have u:e x=y:=Equiv.swap_apply_left _ _
 have v:e y=x:=Equiv.swap_apply_right _ _
 have f:G.Adj b x↔G.Adj a y:= by
  constructor
  ·intro k
   have xy:=h.flip.first hy j hx k
   rw [← xy];exact i
  ·intro k
   have yx:=h.first hx i hy k
   rw [← yx];exact j
 rw [eq]
 refine ⟨e,?_,?_,?_,?_,?_⟩
 ·intro z nz
  exact Equiv.swap_apply_of_ne_of_ne (fun k=>nz (Or.inl k)) (fun k=>nz (Or.inr k))
 ·rw [Set.image_insert_eq,imgOne,u,v,Set.pair_comm]
 ·rintro z (rfl | rfl) w (rfl | rfl) <;> simp [u,v,G.adj_comm]
 ·change ∀ z∈({x,y}:Set V),G.Adj b (e z)↔G.Adj a z
  rintro z (rfl | rfl)
  ·rw [u];exact iff_of_true j i
  rw [v];exact f
 ·change ∀ z∈({x,y}:Set V),G.Adj a (e z)↔G.Adj b z
  rintro z (rfl | rfl)
  ·rw [u];exact f.symm
  rw [v];exact iff_of_true i j

omit [Fintype V] in
lemma Reflects.union (m:Reflects G a b X) (n:Reflects G a b Y)
  (d:Disjoint X Y) (f:∀ x∈X,∀ y∈Y,¬ G.Adj x y):Reflects G a b (X∪Y):= by
 obtain ⟨e,u,h,k⟩:=m
 obtain ⟨t,v,j,l⟩:=n
 have s {x:V} (i:x∈X):e x∈X:=h.subset (imageMem e i)
 have r {y:V} (i:y∈Y):t y∈Y:=j.subset (imageMem t i)
 have eq {x:V} (i:x∈X):(e.trans t) x=e x :=
  v _ (disjL.mp d (s i))
 have g {y:V} (i:y∈Y):(e.trans t) y=t y:=congrArg t (u y (disjL.mp d.symm i))
 refine ⟨e.trans t,?_,?_,?_,?_,?_⟩
 ·intro z nz
  exact (congrArg t (u z (fun a=>nz (Or.inl a)))).trans (v z (fun a=>nz (Or.inr a)))
 ·rw [Set.image_union,Set.image_congr (show Set.EqOn (e.trans t) e X from fun _ i=>eq i),
   Set.image_congr (show Set.EqOn (e.trans t) t Y from fun _ i=>g i),h,j]
 ·rintro x (i | i) y (w | w)
  ·rw [eq i,eq w];exact k.edges x i y w
  ·rw [eq i,g w];exact iff_of_false (f _ (s i) _ (r w)) (f _ i _ w)
  ·rw [g i,eq w]
   exact iff_of_false (fun z=>f _ (s w) _ (r i) z.symm) (fun z=>f _ w _ i z.symm)
  ·rw [g i,g w];exact l.edges x i y w
 ·rintro x (i | i)
  ·rw [eq i];exact k.left _ i
  ·rw [g i];exact l.left _ i
 ·rintro x (i | i)
  ·rw [eq i];exact k.right _ i
  ·rw [g i];exact l.right _ i

lemma Reflects.symmetric (m:Reflects G a b (inside G a b)) :
  (tile G a b).color.flip=(tile G a b).color:= by
 obtain ⟨e,u,j,k⟩:=m
 have na:=(pair_not_in (inside_sub (G:=G) (a:=a) (b:=b))).1
 have nb:=(pair_not_in (inside_sub (G:=G) (a:=a) (b:=b))).2
 let g:=e.trans (Equiv.swap a b)
 have ga:g a=b:= by simp [g,u a na]
 have gb:g b=a:= by simp [g,u b nb]
 have eq {x:V} (h:x∈inside G a b):g x=e x:= by
  have t:=inside_sub (j.subset (imageMem e h))
  exact Equiv.swap_apply_of_ne_of_ne t.1 t.2
 symm
 change (tile G a b).color=(tile G a b).flip.color
 refine Tile.color_eq.mpr ⟨g,ga,gb,?_,?_⟩
 ·exact (Set.image_congr (show Set.EqOn g e (inside G a b) from fun _ i=>eq i)).trans j
 have row {x:V} (h:x∈band G a b):(G.Adj (g a) (g x)↔G.Adj a x) ∧
   (G.Adj (g b) (g x)↔G.Adj b x):= by
  rw [ga,gb]
  rcases h with (rfl | rfl) | i
  ·rw [ga];simp [G.adj_comm]
  ·rw [gb];simp [G.adj_comm]
  rw [eq i]
  exact ⟨k.left _ i,k.right _ i⟩
 change OnSet G G g (band G a b)
 rintro x hx y hy
 rcases hx with (rfl | rfl) | i
 ·exact (row hy).1
 ·exact (row hy).2
 rcases hy with (rfl | rfl) | o
 ·rw [G.adj_comm,G.adj_comm x];exact (row (Or.inr i)).1
 ·rw [G.adj_comm,G.adj_comm x];exact (row (Or.inr i)).2
 rw [eq i,eq o]
 exact k.edges _ i _ o

lemma sweep_symmetric (net:Net G) (l:Link G a b) (h:p∈(tile G a b).sweep) :
  (tile G a b).color.flip=(tile G a b).color:= by
 obtain ⟨n,t⟩:=sweep_shape net l h
 have j:=(thin_iff.mp h.1).1
 have eq:inside G a b=erased p∪(inside G a b \ erased p):= by
  ext x
  have z:x∈erased p→ x∈inside G a b:=fun i=>j i
  simp only [Set.mem_union,Set.mem_sdiff]
  tauto
 apply Reflects.symmetric
 rw [eq]
 rcases t with r | ⟨_,m⟩
 ·rw [r,Set.union_empty];exact n.reflects net.high
 exact (n.reflects net.high).union (m.reflects net.high)
  (disjL.mpr (fun _ i o=>o.2 i))
  (fun x hx y hy g=>hy.2 (n.closed.2 x hx y (inside_sub hy.1) g))

lemma link_mobile (net:Net G) (l:Link G a b)
  (n:rev (tile G a b).mark≠(tile G a b).mark) :
  ∃ T:Tile V,(tile G a b).mark=some T.color∧∃ m,∃ p∈T.moves m,T.out p m≠none:= by
 unfold Tile.mark at n ⊢
 split at n
 next i =>
  rw [if_pos i]
  obtain ⟨m,p,u⟩:=link_move net l i
  have k:p∉(tile G a b).sweep:=fun h=>n (congrArg some (sweep_symmetric net l h))
  refine ⟨tile G a b,rfl,m,p,u,?_⟩
  cases m with
  | sweep=>exact (k u.1).elim
  | contract =>
   have o:((tile G a b).drop p).body.Nonempty:= by
    by_contra f
    exact k ⟨(Tile.used u),fun j=>(f j).elim,fun _ _ _ _ j=>(f ⟨_,j⟩).elim⟩
   change ((tile G a b).drop p).mark≠none
   simp [Tile.mark,o]
 exact (n rfl).elim
end OMA.SP

namespace OMA.SP
open Classical
open Tile (Mark)

private noncomputable def spanMark {V:Type} [Finite V]:Mark V→ℕ
 | none=>1
 | some c=>c.width
variable {V:Type} {G:SimpleGraph V} {x y z w a b:V} {k:ℕ} [NeZero k]

lemma spanMark_rev [Finite V] (m:Mark V):spanMark (rev m)=spanMark m:= by
 cases m with
 | none=>rfl
 | some c=>exact Color.width_flip c

lemma Tile.span_mark [Finite V] (A:Tile V):spanMark A.mark=A.color.width:= by
 unfold mark
 split
 ·rfl
 next h =>
  exact (Color.width_zero (show A.color.size=0 from
   show A.body.ncard=0 by rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty])).symm

lemma Tile.mark_ne (A:Tile V):A.mark≠none↔A.body.Nonempty:= by
 simp [mark]

private structure Oriented (R:V→ V→ Prop):Prop where
 toEq:∀ {x y z},R x y→ R x z→ y=z
 ofEq:∀ {x y z},R y x→ R z x→ y=z
 anti:∀ {x y},R x y→¬ R y x

private structure Round (R:V→ V→ Prop)  : Prop extends Oriented R where
 start:∃ x y,R x y
 prev:∀ {x y},R x y→∃ z,R z x
 walk:∀ P:V→ V→ Prop,(∃ x y,R x y∧P x y) →
  (∀ x y z,R x y→ R y z→ P x y→ P y z)→∀ {x y},R x y→ P x y

lemma Oriented.rev {R:V→ V→ Prop} (o:Oriented R) :
  Oriented (fun x y=>R y x):=⟨o.ofEq,o.toEq,o.anti⟩
open Fin.NatCast in
lemma rotate_induction {P:Fin k→ Prop} {i:Fin k} (h:P i)
  (step:∀ j,P j→ P (j+1)) (j:Fin k):P j:= by
 have all (n:ℕ):P (i+(n:Fin k)):= by
  induction n with
  | zero=>simpa using h
  | succ n ih=>rw [Nat.cast_succ,← add_assoc];exact step _ ih
 have t:=all (j-i).val
 simpa [add_sub_cancel] using t
namespace Circuit
variable [Fintype V] (C:Circuit G k) {i j:Fin k}

private def go (x y:V):Prop:=∃ i,C.p i=x∧C.p (i+1)=y

private def letter (i:Fin k):=tile G (C.p i) (C.p (i+1))

lemma arc (i:Fin k):C.go (C.p i) (C.p (i+1)):=⟨i,rfl,rfl⟩

lemma link (h:C.go x y):Link G x y:= by
 obtain ⟨i,rfl,rfl⟩:=h
 exact C.edge i

lemma cover (net:Net G) (h:Link G x y):C.go x y∨C.go y x:= by
 obtain ⟨i,rfl⟩:x∈Set.range C.p:=C.full.symm▸h.1
 rcases cycle_cover net.free net.conn C.len C.inj C.edge h with rfl | rfl
 ·exact Or.inr ⟨i-1,rfl,by rw [sub_add_cancel]⟩
 exact Or.inl (C.arc i)

lemma round:Round C.go:= by
 constructor
 ·constructor
  ·rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,e,rfl⟩
   rw [C.inj e]
  ·rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,e⟩
   rw [add_right_cancel (C.inj e)]
  ·rintro _ _ ⟨i,rfl,rfl⟩ ⟨j,e,f⟩
   exact prev_ne_next C.len i ((eq_sub_of_add_eq (C.inj f)).symm.trans (C.inj e))
 ·exact ⟨_,_,C.arc 0⟩
 ·rintro _ _ ⟨i,rfl,rfl⟩
  exact ⟨_,i-1,rfl,by rw [sub_add_cancel]⟩
 rintro P ⟨_,_,⟨i,rfl,rfl⟩,h⟩ s _ _ ⟨j,rfl,rfl⟩
 exact rotate_induction (P:=fun i=>P (C.p i) (C.p (i+1))) h
  (fun t=>s _ _ _ (C.arc t) (C.arc _)) j

lemma unique (h:SamePair (C.p i) (C.p (i+1)) (C.p j) (C.p (j+1))):i=j:= by
 rcases h with h | ⟨e,f⟩
 ·exact C.inj h.1
 exact (C.round.anti (C.arc i) ⟨j,f.symm,e.symm⟩).elim

private def route:Fin k × Bool→ V × V:=fun r =>
 if r.2 then (C.p r.1,C.p (r.1+1)) else (C.p (r.1+1),C.p r.1)

lemma enumeration (net:Net G):Set.BijOn C.route Set.univ (arrows G):= by
 refine ⟨?_,?_,?_⟩
 ·rintro ⟨i,_ | _⟩ _
  ·exact (C.edge i).symm
  exact C.edge i
 ·rintro ⟨i,_ | _⟩ _ ⟨j,_ | _⟩ _ h
  ·exact Prod.ext (C.inj (congrArg Prod.snd h)) rfl
  ·exact (C.round.anti (C.arc j) ⟨i,congrArg Prod.snd h,congrArg Prod.fst h⟩).elim
  ·exact (C.round.anti (C.arc j) ⟨i,congrArg Prod.fst h,congrArg Prod.snd h⟩).elim
  exact Prod.ext (C.inj (congrArg Prod.fst h)) rfl
 rintro ⟨x,y⟩ h
 rcases C.cover net (show Link G x y from h) with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
 ·exact ⟨(i,true),Set.mem_univ _,rfl⟩
 exact ⟨(i,false),Set.mem_univ _,rfl⟩

lemma sum (net:Net G) (f:Tile V→ℕ) (r:∀ T,f T.flip=f T) :
  (∑ p∈(arrows G).toFinset,f (tile G p.1 p.2)) =
   ∑ i:Fin k,2 * f (C.letter i):= by
 have h:=C.enumeration net
 have m:(∑ i:Fin k × Bool,f (tile G (C.route i).1 (C.route i).2)) =
   ∑ p∈(arrows G).toFinset,f (tile G p.1 p.2):= by
  apply Finset.sum_bij (fun i _=>C.route i)
  ·exact fun i _=>memFin.mpr (h.1 (Set.mem_univ i))
  ·exact fun i _ j _=>h.2.1 (Set.mem_univ i) (Set.mem_univ j)
  ·intro p hp
   obtain ⟨i,_,e⟩:=h.2.2 (memFin.mp hp)
   exact ⟨i,Finset.mem_univ _,e⟩
  ·exact fun _ _=>rfl
 rw [← m,Fintype.sum_prod_type]
 apply Finset.sum_congr rfl
 intro i _
 rw [Fintype.sum_bool]
 change f (C.letter i)+f (tile G (C.p (i+1)) (C.p i))=_
 rw [← tile_flip,r,two_mul]
 rfl

private noncomputable def step (i:Fin k):ℕ:=(C.letter i).color.width

lemma step_pos (i:Fin k):0< C.step i:=(C.letter i).color.width_pos

lemma period (net:Net G):(∑ i:Fin k,2 * C.step i)=2 * k+score G:= by
 have eq:score G=∑ r∈(arrows G).toFinset,weight G r:= by
  apply Finset.sum_subset
  ·exact fun i h=>memFin.mpr (memFin.mp h).1
  intro r h n
  have m:¬ (tile G r.1 r.2).body.Nonempty :=
   fun i=>n (memFin.mpr ⟨show r∈arrows G from memFin.mp h,i⟩)
  have j:(tile G r.1 r.2).color.size=0 :=
   show (tile G r.1 r.2).body.ncard=0 by rw [Set.not_nonempty_iff_eq_empty.mp m,Set.ncard_empty]
  rw [weight,Color.width_zero j]
  rfl
 rw [eq,show (∑ r∈(arrows G).toFinset,weight G r) =
  ∑ i:Fin k,2 * (C.step i - 1) from C.sum net (fun T=>T.color.width - 1)
   (fun T=>congrArg (· - 1) (Color.width_flip T.color))]
 have e:2 * k=∑ _i:Fin k,2:= by simp [mul_comm]
 rw [e,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 have:=C.step_pos i
 omega

private def active (C:Circuit G k):Set (Fin k):={i | (C.letter i).mark≠none}

lemma count (net:Net G):(dirs G).ncard=2 * C.active.ncard:= by
 let f:Tile V→ℕ:=fun T=>if T.mark≠none then 1 else 0
 have h:(dirs G).toFinset=(arrows G).toFinset.filter
   (fun r=>(tile G r.1 r.2).mark≠none):= by
  ext p
  simp only [memFin,Finset.mem_filter,Tile.mark_ne]
  rfl
 have t:C.active.toFinset=Finset.univ.filter (fun i=>(C.letter i).mark≠none):= by
  ext i
  rw [memFin,Finset.mem_filter]
  simp [active]
 have s:=C.sum net f (fun T=>by simp only [f,Tile.mark_flip,ne_eq,Board.rev_none])
 rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card',h,t]
 simpa only [f,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  using s
end Circuit
end OMA.SP

namespace OMA.SP.Circuit
open Classical
open Tile (Mark)
variable {V:Type} [Fintype V] {G:SimpleGraph V}
 {k N:ℕ} [NeZero k] (C:Circuit G k)

private noncomputable def tick (n:ℕ):ℕ :=
 ∑ i∈Finset.univ.filter (fun i:Fin k=>i.val< n),2 * C.step i

lemma tick_mono:Monotone C.tick:= by
 intro x y s
 apply Finset.sum_le_sum_of_subset
 intro i h
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp h).2 s⟩

lemma tick_step (i:Fin k):C.tick (i.val+1)=C.tick i.val+2 * C.step i:= by
 have eq:Finset.univ.filter (fun j:Fin k=>j.val< i.val+1) =
   insert i (Finset.univ.filter (fun j=>j.val< i.val)):= by
  ext j
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,Fin.ext_iff]
  omega
 unfold tick
 rw [eq,Finset.sum_insert (by simp),add_comm]

lemma tick_end (net:Net G) (d:N=2 * k+score G):C.tick k=N:= by
 unfold tick
 rw [Finset.filter_true_of_mem (fun i _=>i.isLt),C.period net,d]

private noncomputable def phase (C:Circuit G k) (N:ℕ) (x:V):ZMod N :=
 (C.tick (Function.invFun C.p x).val:ZMod N)

private noncomputable def mid (C:Circuit G k) (N:ℕ) (i:Fin k):ZMod N :=
 C.phase N (C.p i)+C.step i

lemma phase_eq (N:ℕ) (i:Fin k):C.phase N (C.p i)=(C.tick i.val:ZMod N):= by
 unfold phase
 rw [Function.leftInverse_invFun C.inj i]

lemma phase_step (net:Net G) (d:N=2 * k+score G) (i:Fin k) :
  C.phase N (C.p (i+1))=C.phase N (C.p i)+C.step i+C.step i:= by
 have m:(i+1).val=(i.val+1)%k:= by
  change (i.val+(1:Fin k).val) % k=_
  have l:=C.len
  rw [show (1:Fin k).val=1 from Nat.mod_eq_of_lt (by omega:1< k)]
 have j:C.phase N (C.p i)+C.step i+C.step i=(C.tick (i.val+1):ZMod N):= by
  rw [C.tick_step,C.phase_eq,two_mul,Nat.cast_add,Nat.cast_add,add_assoc]
 rw [j,C.phase_eq,m]
 by_cases s:i.val+1< k
 ·rw [Nat.mod_eq_of_lt s]
 rw [show i.val+1=k by omega,Nat.mod_self,C.tick_end net d,ZMod.natCast_self]
 simp [tick]

lemma spaced (net:Net G) (d:N=2 * k+score G)
  (w:Fin k→ℕ) (small:∀ i,w i<2 * C.step i) :
  Function.Injective (fun i:Fin k=>((C.tick i.val+w i:ℕ):ZMod N)):= by
 have h (i:Fin k):C.tick i.val+w i< C.tick (i.val+1):= by
  rw [C.tick_step]
  exact Nat.add_lt_add_left (small i) _
 have t (i:Fin k):C.tick i.val+w i< N :=
  lt_of_lt_of_le (h i) ((C.tick_mono i.isLt).trans_eq (C.tick_end net d))
 have s:StrictMono (fun i:Fin k=>C.tick i.val+w i) :=
  fun i j r=>lt_of_lt_of_le (h i) ((C.tick_mono (show i.val+1≤ j.val from r)).trans
   (Nat.le_add_right _ _))
 intro i j e
 have u:=congrArg ZMod.val e
 dsimp only at u
 rw [ZMod.val_natCast_of_lt (t i),ZMod.val_natCast_of_lt (t j)] at u
 exact s.injective u

lemma phase_inj (net:Net G) (d:N=2 * k+score G) :
  Set.InjOn (C.phase N) (core G):= by
 rw [← C.full]
 rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
 have h:=C.spaced net d (fun _=>0) (fun i=>Nat.mul_pos (by decide) (C.step_pos i))
 rw [C.phase_eq,C.phase_eq] at e
 exact congrArg C.p (h (by simpa using e))

lemma mid_inj (net:Net G) (d:N=2 * k+score G):Function.Injective (C.mid N):= by
 have h:=C.spaced net d C.step (fun i=>by have:=C.step_pos i;omega)
 intro i j e
 apply h
 simp only [mid,C.phase_eq] at e
 simpa only [Nat.cast_add] using e

private noncomputable def board (C:Circuit G k) (N:ℕ):Board V (ZMod N):=fun z =>
 if h:∃ i,C.mid N i=z then (C.letter h.choose).mark else none

lemma shown (net:Net G) (d:N=2 * k+score G) (i:Fin k) :
  C.board N (C.mid N i)=(C.letter i).mark:= by
 let h:∃ j,C.mid N j=C.mid N i:=⟨i,rfl⟩
 rw [board,dif_pos h,C.mid_inj net d h.choose_spec]

lemma position {z:ZMod N} (n:C.board N z≠none):∃ i,C.mid N i=z:= by
 by_contra f
 exact n (dif_neg f)

lemma card (net:Net G) (d:N=2 * k+score G) :
  (dirs G).ncard=2 * (Board.support (C.board N)).ncard:= by
 have eq:Board.support (C.board N)=C.mid N '' C.active:= by
  ext z
  constructor
  ·intro n
   obtain ⟨i,rfl⟩:=C.position n
   change C.board N (C.mid N i)≠none at n
   rw [C.shown net d] at n
   exact ⟨i,n,rfl⟩
  rintro ⟨i,m,rfl⟩
  change C.board N (C.mid N i)≠none
  rw [C.shown net d]
  exact m
 rw [eq,cardImg _ (C.mid_inj net d),C.count net]

lemma ready (net:Net G) (d:N=2 * k+score G):Board.Ready (C.board N):= by
 intro z n
 obtain ⟨i,rfl⟩:=C.position n
 change C.board N (C.mid N i)≠none at n
 rw [C.shown net d] at n ⊢
 exact link_rate net (C.edge i) n

lemma mobile (net:Net G) (d:N=2 * k+score G):Board.Mobile (C.board N):= by
 intro z n
 obtain ⟨i,rfl⟩:=C.position (show C.board N z≠none from fun a=>n (by rw [a];rfl))
 rw [C.shown net d] at n ⊢
 exact link_mobile net (C.edge i) n
end OMA.SP.Circuit
namespace OMA.SP
variable {V:Type} {R S:V→ V→ Prop} {x y z a b t u v:V}

private def divide (R:V→ V→ Prop) (a b t x y:V):Prop :=
 R x y∧x≠a∨x=a∧y=t∨x=t∧y=b

private def Fresh (R:V→ V→ Prop) (t:V):=∀ {x y},R x y→ t≠x∧t≠y

lemma Fresh.divide (f:Fresh R u) (ne:u≠t) (e:R a b) :
  Fresh (SP.divide R a b t) u:= by
 rintro _ _ (⟨h,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
 ·exact f h
 ·exact ⟨(f e).1,ne⟩
 exact ⟨ne,(f e).2⟩

lemma Oriented.ne (o:Oriented R) (h:R x y):x≠y:= by
 rintro rfl
 exact o.anti h h

lemma Oriented.divide (o:Oriented R) (f:Fresh R t) (e:R a b) :
  Oriented (SP.divide R a b t):= by
 have ta:=(f e).1
 have tb:=(f e).2
 have ab:=o.ne e
 have g {x y:V} (r:R x y) (n:x≠a):y≠b:= by
  rintro rfl
  exact n (o.ofEq r e)
 constructor
 ·rintro _ _ _ (⟨r,n⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
   (⟨s,m⟩ | ⟨i,j⟩ | ⟨i,j⟩)
  ·exact o.toEq r s
  ·contradiction
  ·exact ((f r).1 i.symm).elim
  ·contradiction
  ·exact j.symm
  ·exact (ta i.symm).elim
  ·exact ((f s).1 rfl).elim
  ·contradiction
  ·exact j.symm
 ·rintro _ _ _ (⟨r,n⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
   (⟨s,m⟩ | ⟨i,j⟩ | ⟨i,j⟩)
  ·exact o.ofEq r s
  ·exact ((f r).2 j.symm).elim
  ·exact (g r n j).elim
  ·exact ((f s).2 rfl).elim
  ·exact i.symm
  ·contradiction
  ·exact (g s m rfl).elim
  ·exact (tb j.symm).elim
  ·exact i.symm
 rintro _ _ (⟨r,n⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  (⟨s,m⟩ | ⟨i,j⟩ | ⟨i,j⟩)
 ·exact o.anti r s
 ·exact (f r).1 j.symm
 ·exact (f r).2 i.symm
 ·exact (f s).1 rfl
 ·contradiction
 ·contradiction
 ·exact (f s).2 rfl
 ·exact ab i.symm
 ·exact tb i.symm

lemma Round.divide (o:Round R) (f:Fresh R t) (e:R a b) :
  Round (SP.divide R a b t):= by
 let S:=SP.divide R a b t
 have at':S a t:=Or.inr (Or.inl ⟨rfl,rfl⟩)
 have tb:S t b:=Or.inr (Or.inr ⟨rfl,rfl⟩)
 have enter {x y:V} (h:R x y):∃ z,S z y:= by
  by_cases s:x=a
  ·subst x;rw [o.toEq h e];exact ⟨_,tb⟩
  exact ⟨_,Or.inl ⟨h,s⟩⟩
 have prev {x y:V} (h:R x y):∃ z,S z x:= by
  obtain ⟨_,p⟩:=o.prev h
  exact enter p
 have k:=o.toOriented.divide f e
 refine ⟨k,⟨_,_,at'⟩,?_,?_⟩
 ·rintro _ _ (⟨h,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  ·exact prev h
  ·exact prev e
  exact ⟨_,at'⟩
 rintro P ⟨u,v,r,q⟩ step
 let Q:=fun (_ y:V)=>∃ z,S z y∧P z y
 have start:∃ x y,R x y∧Q x y:= by
  rcases r with ⟨r,n⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact ⟨_,_,r,_,Or.inl ⟨r,n⟩,q⟩
  ·exact ⟨_,_,e,_,tb,step _ _ _ at' tb q⟩
  exact ⟨_,_,e,_,tb,q⟩
 have follow:∀ x y z,R x y→ R y z→ Q x y→ Q y z:= by
  rintro _ y z _ yz ⟨w,c,m⟩
  by_cases j:y=a
  ·subst y
   rw [o.toEq yz e]
   exact ⟨_,tb,step _ _ _ at' tb (step _ _ _ c at' m)⟩
  have l:S y z:=Or.inl ⟨yz,j⟩
  exact ⟨_,l,step _ _ _ c l m⟩
 have pass {x y z:V} (h:R x y) (m:S z y):P z y:= by
  obtain ⟨w,s,i⟩:=o.walk Q start follow h
  rwa [k.ofEq m s]
 rintro _ _ (⟨r,n⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
 ·exact pass r (Or.inl ⟨r,n⟩)
 ·obtain ⟨_,p⟩:=o.prev e
  obtain ⟨_,s⟩:=enter p
  exact step _ _ _ s at' (pass p s)
 exact pass e tb
end OMA.SP

namespace OMA.SP
open Tile (Mark)
variable {V:Type} [Fintype V] {N:ℕ}
 {R S:V→ V→ Prop} {M T:V→ V→ Mark V} {f g:V→ ZMod N}
 {A B:Board V (ZMod N)} {e:V≃V} {a b x y:V}

private structure Plot (R:V→ V→ Prop) (M:V→ V→ Mark V) (f:V→ ZMod N)
  (A:Board V (ZMod N)):Prop where
 flip:∀ x y,M y x=rev (M x y)
 step:∀ {x y},R x y→ f y=f x+spanMark (M x y)+spanMark (M x y)
 read:∀ z m,m≠none→(A z=m ↔
  ∃ x y,R x y∧M x y=m∧z=f x+spanMark m)

lemma Plot.reverse (h:Plot R M f A) :
  Plot (fun x y=>R y x) M (fun x=>-f x) (Board.mirror A 0):= by
 refine ⟨h.flip,?_,?_⟩
 ·intro x y r
  rw [h.flip y x,spanMark_rev,h.step r]
  abel
 intro z m n
 have t:rev m≠none:=Board.rev_none.not.mpr n
 change rev (A (0-z))=m↔_
 rw [← rev_eq,rev_rev,h.read _ _ t,spanMark_rev]
 constructor
 ·rintro ⟨x,y,r,q,i⟩
  refine ⟨y,x,r,by rw [h.flip,q,rev_rev],?_⟩
  rw [h.step r,q,spanMark_rev]
  have u:z=-(f x+(spanMark m:ZMod N)):= by rw [← i];abel
  rw [u]
  abel
 rintro ⟨x,y,r,q,i⟩
 refine ⟨y,x,r,by rw [h.flip,q],?_⟩
 rw [i,h.step r,h.flip x y,q,spanMark_rev]
 abel

private def Carries (R S:V→ V→ Prop) (M T:V→ V→ Mark V) (e:V≃V) :=
 ∀ {x y},R x y∨R y x→(S (e x) (e y)∨S (e y) (e x))∧M x y=T (e x) (e y)

omit [Fintype V] in
lemma Carries.left (h:Carries R S M T e):Carries (fun x y=>R y x) S M T e :=
 fun r=>h r.symm

omit [Fintype V] in
lemma Carries.right (h:Carries R S M T e):Carries R (fun x y=>S y x) M T e :=
 fun r=>⟨(h r).1.symm,(h r).2⟩

omit [Fintype V] in
lemma mark_ext {m n:Mark V} (h:∀ a,a≠none→(m=a↔n=a)):m=n:= by
 by_cases s:m=none
 ·by_cases q:n=none
  ·exact s.trans q.symm
  exact (h n q).mpr rfl
 exact ((h m s).mp rfl).symm

lemma Plot.straight (h:Plot R M f A) (j:Plot S T g B) (r:Round R) (s:Oriented S)
  (u:Carries R S M T e) (v:Carries S R T M e.symm)
  (p:R a b) (q:S (e a) (e b)):Board.Aligned A B:= by
 let t:=f a - g (e a)
 let P:=fun x y=>S (e x) (e y)∧f x=t+g (e x)
 have init:∃ x y,R x y∧P x y:=⟨a,b,p,q,(sub_add_cancel _ _).symm⟩
 have step:∀ x y z,R x y→ R y z→ P x y→ P y z:= by
  rintro x y z l k ⟨c,w⟩
  refine ⟨(u (Or.inl k)).1.resolve_right ?_,?_⟩
  ·intro n
   have xx:=e.injective (s.ofEq n c)
   subst z
   exact r.anti l k
  rw [h.step l,j.step c,w,(u (Or.inl l)).2]
  abel
 have send {x y} (l:R x y):S (e x) (e y)∧f x=t+g (e x) :=
  r.walk P init step l
 refine ⟨t,Or.inl ?_⟩
 funext z
 apply mark_ext
 intro m n
 change B z=m↔A (t+z)=m
 rw [h.read _ _ n,j.read _ _ n]
 constructor
 ·rintro ⟨x,y,l,c,i⟩
  obtain ⟨x,rfl⟩:=e.surjective x
  obtain ⟨y,rfl⟩:=e.surjective y
  have d:=(v (Or.inl l)).1
  rw [e.symm_apply_apply,e.symm_apply_apply] at d
  have fwd:=d.resolve_right (fun w=>s.anti l (send w).1)
  exact ⟨x,y,fwd,(u (Or.inl fwd)).2.trans c,by rw [(send fwd).2,i,add_assoc]⟩
 rintro ⟨x,y,l,c,i⟩
 obtain ⟨a,b⟩:=send l
 rw [b,add_assoc] at i
 exact ⟨_,_,a,(u (Or.inl l)).2.symm.trans c,add_left_cancel i⟩

lemma Plot.align (h:Plot R M f A) (j:Plot S T g B) (r:Round R) (s:Oriented S)
  (u:Carries R S M T e) (v:Carries S R T M e.symm):Board.Aligned A B:= by
 obtain ⟨a,b,p⟩:=r.start
 rcases (u (Or.inl p)).1 with q | q
 ·exact h.straight j r s u v p q
 have m:=h.straight j.reverse r s.rev u.right v.left p q
 exact m.trans (Board.Aligned.symm ⟨0,Or.inr rfl⟩)
end OMA.SP

namespace OMA.SP
open Classical
open Tile (Mark)
variable {V:Type} [Fintype V] {G H:SimpleGraph V}
 {k N:ℕ} [NeZero k] {p q:V × V} {e:V≃V} {i j:Fin k}

private noncomputable def raw (G:SimpleGraph V) (x y:V):=(tile G x y).mark

private noncomputable def ink (G:SimpleGraph V) (p:V × V) (x y:V):=((tile G x y).drop p).mark
namespace Circuit
variable (C:Circuit G k) (D:Circuit H k)

lemma note (net:Net G) (d:N=2 * k+score G) (z:ZMod N) (m:Mark V) (n:m≠none) :
  C.board N z=m↔∃ i,(C.letter i).mark=m∧z=C.mid N i:= by
 constructor
 ·intro h
  obtain ⟨i,rfl⟩:=C.position (h.symm▸n)
  exact ⟨i,(C.shown net d i).symm.trans h,rfl⟩
 rintro ⟨i,rfl,rfl⟩
 exact C.shown net d i

lemma edit (net:Net G) (d:N=2 * k+score G)
  (i:Fin k) (u:Mark V) (z:ZMod N) (m:Mark V) (n:m≠none) :
  Board.put (C.board N) (C.mid N i) u z=m ↔
   ∃ j,(if j=i then u else (C.letter j).mark)=m∧z=C.mid N j:= by
 rw [Board.put]
 constructor
 ·split
  next l=>exact fun h=>⟨i,by rw [if_pos rfl,h],l⟩
  next l =>
   intro h
   obtain ⟨j,t,q⟩:=(C.note net d z m n).mp h
   exact ⟨j,by rw [if_neg (show j≠i by rintro rfl;contradiction),t],q⟩
 rintro ⟨j,t,rfl⟩
 rw [(C.mid_inj net d).eq_iff,C.shown net d]
 by_cases h:j=i
 ·rw [if_pos h] at t ⊢;exact t
 rw [if_neg h] at t ⊢;exact t

lemma plot (net:Net G) (d:N=2 * k+score G) :
  Plot C.go (raw G) (C.phase N) (C.board N):= by
 refine ⟨?_,?_,?_⟩
 ·intro x y
  rw [raw,← tile_flip,Tile.mark_flip];rfl
 ·rintro _ _ ⟨i,rfl,rfl⟩
  rw [raw,Tile.span_mark]
  exact C.phase_step net d i
 intro z m n
 rw [C.note net d z m n]
 constructor
 ·rintro ⟨i,rfl,rfl⟩
  exact ⟨_,_,C.arc i,rfl,by rw [Tile.span_mark];rfl⟩
 rintro ⟨_,_,⟨i,rfl,rfl⟩,rfl,h⟩
 exact ⟨i,rfl,by rw [h,raw,Tile.span_mark];rfl⟩

lemma plot_cut (net:Net G) (d:N=2 * k+score G)
  (s:Strike G (C.p i) (C.p (i+1)) p) (u:p∈(C.letter i).moves .contract) :
  Plot C.go (ink G p) (C.phase N)
   (Board.put (C.board N) (C.mid N i) ((C.letter i).out p .contract)):= by
 have h (j:Fin k) :
   ink G p (C.p j) (C.p (j+1)) =
    (if j=i then (C.letter i).out p .contract else (C.letter j).mark) ∧
   spanMark (ink G p (C.p j) (C.p (j+1)))=C.step j:= by
  rw [ink,Tile.span_mark]
  by_cases l:j=i
  ·subst j
   rw [if_pos rfl]
   exact ⟨rfl,u.2⟩
  rw [if_neg l,s.uncut (fun k=>l (C.unique k))]
  exact ⟨rfl,rfl⟩
 refine ⟨?_,?_,?_⟩
 ·intro x y
  rw [ink,← tile_flip,Tile.flip_drop,Tile.mark_flip];rfl
 ·rintro _ _ ⟨j,rfl,rfl⟩
  rw [(h j).2]
  exact C.phase_step net d j
 intro z m n
 rw [C.edit net d _ _ z m n]
 constructor
 ·rintro ⟨j,c,rfl⟩
  have r:=(h j).1.trans c
  exact ⟨_,_,C.arc j,r,by rw [← r,(h j).2];rfl⟩
 rintro ⟨_,_,⟨j,rfl,rfl⟩,rfl,k⟩
 exact ⟨j,(h j).1.symm,by rw [k,(h j).2];rfl⟩

lemma send_cut (a:Compare G H p q e)
  (s:Strike G (C.p i) (C.p (i+1)) p) (t:Strike H (D.p j) (D.p (j+1)) q)
  (u:Stable G (erased p)ᶜ) :
  Carries C.go D.go (ink G p) (ink H q) e:= by
 intro x y h
 have l:=h.elim (fun n=>C.link n) (fun n=>(C.link n).symm)
 obtain ⟨m,r⟩:=a.stable s t (C.length.trans D.length.symm) u l
 exact ⟨D.cover t.net m,r.mark⟩
end Circuit
end OMA.SP

namespace OMA.SP
open Classical
open Tile (Mark)
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {R S:V→ V→ Prop}
 {a b c d x y u v:V} {p q:V × V} {e:V≃V}

lemma others_swap (h:(x,y)∈others G a b):(y,x)∈others G a b:= by
 obtain ⟨l,m,k⟩:=others_iff.mp h
 refine others_iff.mpr ⟨l.symm,by rw [inside_flip];exact m,?_⟩
 intro h
 apply k
 rcases h with ⟨i,j⟩ | ⟨i,j⟩
 ·exact Or.inr ⟨j,i⟩
 exact Or.inl ⟨j,i⟩

private noncomputable def plain (G:SimpleGraph V) (a b x y:V):Mark V :=
 if (x,y)∈others G a b then (tile G x y).mark else none

lemma plain_flip (G:SimpleGraph V) (a b x y:V) :
  plain G a b y x=rev (plain G a b x y):= by
 by_cases n:(x,y)∈others G a b
 ·rw [plain,plain,if_pos n,if_pos (others_swap n),← tile_flip,Tile.mark_flip]
 rw [plain,plain,if_neg n,if_neg (fun i=>n (others_swap i))]
 rfl

lemma plain_other (n:¬ SamePair x y a b) (l:Link G x y) :
  plain G a b x y=(tile G x y).mark:= by
 by_cases m:(inside G x y).Nonempty
 ·exact if_pos (others_iff.mpr ⟨l,m,n⟩)
 rw [plain,if_neg (fun i=>m (others_iff.mp i).2.1),Tile.mark,if_neg (show ¬ (tile G x y).body.Nonempty from m)]

private def Rail (G:SimpleGraph V) (a b:V) (p:V × V) (x y:V) :=
 x∈watch G (erased p)ᶜ∧y∈watch G (erased p)ᶜ ∧
  (G.Adj x y∨(x,y)∈others G a b)

lemma Rail.flip (h:Rail G a b p x y):Rail G a b p y x :=
 ⟨h.2.1,h.1,h.2.2.imp (fun i=>i.symm) others_swap⟩

lemma Compare.rails (i:Compare G H p q e) (h:Strike G a b p) (j:Strike H c d q)
  (s:Strike.Full G a b p) (t:Strike.Full H c d q)
  (r:∀ x y,R x y∨R y x↔Rail G a b p x y)
  (w:∀ x y,S x y∨S y x↔Rail H c d q x y) :
  Carries R S (plain G a b) (plain H c d) e:= by
 intro x y k
 have m:=(r x y).mp k
 have o:(x,y)∈others G a b↔(e x,e y)∈others H c d:= by
  refine ⟨fun n=>(i.complete h j s t n).1,?_⟩
  intro n
  simpa only [e.symm_apply_apply] using (i.inv.complete j h t s n).1
 refine ⟨(w _ _).mpr ⟨i.common.subset (imageMem _ m.1),
  i.common.subset (imageMem _ m.2.1),
  m.2.2.imp (i.edges _ m.1.1 _ m.2.1.1).mpr o.mp⟩,?_⟩
 by_cases n:(x,y)∈others G a b
 ·rw [plain,plain,if_pos n,if_pos (o.mp n)]
  exact (i.complete h j s t n).2.mark
 rw [plain,plain,if_neg n,if_neg (o.not.mp n)]

private structure Bridge (G:SimpleGraph V) (a b:V) (Y:Set V) (S:V→ V→ Prop):Prop where
 edges:∀ {x y},S x y→ G.Adj x y∧x∈({a,b}∪Y)∧y∈({a,b}∪Y)
 closes:∀ {x y},x∈Y→ G.Adj x y→ S x y∨S y x
 direct:G.Adj a b→ S a b

lemma Bridge.none (k:Bridge G a b (inside G a b \ erased p) S)
  (l:S x y):plain G a b x y=none:= by
 obtain ⟨g,m,n⟩:=k.edges l
 apply if_neg
 intro j
 obtain ⟨t,_,s⟩:=others_iff.mp j
 have ha:=m.resolve_right (fun i=>i.1.1 t.1)
 have hb:=n.resolve_right (fun i=>i.1.1 t.2.1)
 rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
 ·exact g.ne rfl
 ·exact s (Or.inl ⟨rfl,rfl⟩)
 ·exact s (Or.inr ⟨rfl,rfl⟩)
 exact g.ne rfl

private def splice (R:V→ V→ Prop) (a:V) (S:V→ V→ Prop) (x y:V) :=
 R x y∧x≠a∨S x y
namespace Circuit
variable {k:ℕ} [NeZero k] {i:Fin k} (C:Circuit G k)

lemma spare (u:C.go a b) (r:C.go x y) (n:x≠a):¬ SamePair x y a b:= by
 rintro (⟨m,_⟩ | ⟨rfl,rfl⟩)
 ·contradiction
 exact C.round.anti u r

lemma rail_splice (m:C.go a b) (h:Strike G a b p) (f:Strike.Full G a b p)
  (k:Bridge G a b (inside G a b \ erased p) S) (x y:V) :
  splice C.go a S x y∨splice C.go a S y x↔Rail G a b p x y:= by
 have part:({a,b}:Set V)∪(inside G a b \ erased p)⊆watch G (erased p)ᶜ :=
  unionSub (insSub (h.old h.link.1)
   (oneSub.mpr (h.old h.link.2.1))) f
 have forward {x y:V} (i:splice C.go a S x y):Rail G a b p x y:= by
  rcases i with ⟨l,n⟩ | r
  ·have t:=C.link l
   refine ⟨h.old t.1,h.old t.2.1,?_⟩
   rcases t.2.2.2 with g | ⟨X,u,w⟩
   ·exact Or.inl g
   exact Or.inr (others_iff.mpr ⟨t,(conn_nonempty u.2).mono (to_inside u w),C.spare m l n⟩)
  obtain ⟨g,l,n⟩:=k.edges r
  exact ⟨part l,part n,Or.inl g⟩
 have keep {x y:V} (l:C.go x y) (n:¬ SamePair x y a b):splice C.go a S x y:= by
  refine Or.inl ⟨l,?_⟩
  rintro rfl
  exact n (Or.inl ⟨rfl,C.round.toEq l m⟩)
 have via {x y:V} (t:Link G x y) (n:¬ SamePair x y a b) :
   splice C.go a S x y∨splice C.go a S y x:= by
  rcases C.cover h.net t with j | j
  ·exact Or.inl (keep j n)
  refine Or.inr (keep j ?_)
  rintro (⟨q,w⟩ | ⟨q,w⟩)
  ·exact n (Or.inr ⟨w,q⟩)
  exact n (Or.inl ⟨w,q⟩)
 have off {x y:V} (hw:x∈watch G (erased p)ᶜ) (n:x∉core G) (e:G.Adj x y) :
   splice C.go a S x y∨splice C.go a S y x :=
  (k.closes (h.new hw n) e).imp Or.inr Or.inr
 refine ⟨fun i=>i.elim forward (fun j=>(forward j).flip),?_⟩
 rintro ⟨hx,hy,g | t⟩
 ·by_cases u:x∈core G
  ·by_cases v:y∈core G
   ·by_cases s:SamePair x y a b
    ·rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     ·exact Or.inl (Or.inr (k.direct g))
     exact Or.inr (Or.inr (k.direct g.symm))
    exact via ⟨u,v,g.ne,Or.inl g⟩ s
   exact (off hy v g.symm).symm
  exact off hx u g
 exact via (others_iff.mp t).1 (others_iff.mp t).2.2
end Circuit
end OMA.SP

namespace OMA.SP
open Classical
variable {V:Type} {G:SimpleGraph V} {R S:V→ V→ Prop}
 {x y a b u v:V} {Y:Set V}

private def trail (a b u v x y:V) :=
 x=a∧y=u∨x=v∧y=b∨x=u∧y=v∧u≠v

lemma Round.trail (o:Round R) (fu:Fresh R u) (fv:Fresh R v) (h:R a b) :
  Round (splice R a (SP.trail a b u v)):= by
 have r:=o.divide fu h
 by_cases e:u=v
 ·subst v
  have eq:splice R a (SP.trail a b u u)=SP.divide R a b u:= by
   funext x y
   simp [splice,SP.trail,SP.divide]
  rwa [eq]
 have j:SP.divide R a b u u b:=Or.inr (Or.inr ⟨rfl,rfl⟩)
 have k:=r.divide (fv.divide (Ne.symm e) h) j
 have eq:splice R a (SP.trail a b u v)=SP.divide (SP.divide R a b u) u b v:= by
  funext x y
  apply propext
  have n:=(fu h).1
  have m:R x y→ u≠x:=fun i=>(fu i).1
  unfold splice SP.trail SP.divide
  grind
 rwa [eq]
variable [Fintype V] {p:V × V}

lemma Narrow.bridge (h:Narrow G a b Y) (high:NearHigh G) (n:¬ G.Adj a b)
  (hu:u∈Y) (au:G.Adj a u) (hv:v∈Y) (bv:G.Adj b v) :
  Bridge G a b Y (trail a b u v):= by
 have eq:=h.ends high hu au hv bv
 refine ⟨?_,?_,fun e=>(n e).elim⟩
 ·rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,ne⟩)
  ·exact ⟨au,Or.inl (Or.inl rfl),Or.inr hu⟩
  ·exact ⟨bv.symm,Or.inr hv,Or.inl (Or.inr rfl)⟩
  obtain ⟨z,hz,f⟩:=(h.tail hu au hv bv ne).2
  have i:=hz.1
  rw [eq] at i
  have t:=i.resolve_left hz.2
  rw [Set.mem_singleton_iff] at t
  exact ⟨t▸f,Or.inr hu,Or.inr hv⟩
 intro x y hx e
 by_cases hy:y∈Y
 ·rw [eq] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  ·exact (e.ne rfl).elim
  ·exact Or.inl (Or.inr (Or.inr ⟨rfl,rfl,e.ne⟩))
  ·exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,e.ne'⟩))
  exact (e.ne rfl).elim
 rcases h.closed.boundary hx hy e with rfl | rfl
 ·exact Or.inr (Or.inl ⟨rfl,h.first hu au hx e.symm⟩)
 exact Or.inl (Or.inr (Or.inl ⟨h.flip.first hv bv hx e.symm,rfl⟩))

lemma Strike.adj_empty (h:Strike G a b p) (z:inside G a b \ erased p=∅):G.Adj a b:= by
 by_contra o
 have m:=(h.sub (show p.1∈erased p from Or.inl rfl)).1
 have y:=(h.sub (show p.2∈erased p from Or.inr rfl)).1
 have l:=part_piece G (show p.1∈(core G)ᶜ from m)
 obtain ⟨Y,t,r,f⟩:=h.link.alternative h.net.free h.net.conn h.net.many o l
  (h.sub (Or.inl rfl)).2
 obtain ⟨w,hw⟩:=conn_nonempty t.2
 have s:=h.light.sub_piece m y
 have j:w∈inside G a b \ erased p :=
  ⟨to_inside t r hw,fun k=>disjL.mp f (s k) hw⟩
 rw [z] at j
 exact j

private def segment (a b x y:V):=x=a∧y=b

omit [Fintype V] in
lemma segment_bridge (g:G.Adj a b) (z:Y=∅):Bridge G a b Y (segment a b):= by
 subst Y
 refine ⟨?_,fun _ _=>by contradiction,fun _=>⟨rfl,rfl⟩⟩
 rintro _ _ ⟨rfl,rfl⟩
 exact ⟨g,Or.inl (Or.inl rfl),Or.inl (Or.inr rfl)⟩

omit [Fintype V] in
lemma Round.segment (o:Round R) (h:R a b):Round (splice R a (SP.segment a b)):= by
 have eq:splice R a (SP.segment a b)=R:= by
  funext x y
  apply propext
  constructor
  ·rintro (i | ⟨rfl,rfl⟩)
   ·exact i.1
   exact h
  intro i
  by_cases n:x=a
  ·subst x
   exact Or.inr ⟨rfl,o.toEq i h⟩
  exact Or.inl ⟨i,n⟩
 rwa [eq]
end OMA.SP

namespace OMA.SP
open Classical
open Tile (Mark)
variable {V:Type} [Fintype V] {G H:SimpleGraph V}
 {a b u v:V} {k N:ℕ} [NeZero k] {p:V × V} {i:Fin k}
 {S R:V→ V→ Prop} {f g:V→ ZMod N}

private structure Crosses (G:SimpleGraph V) (a b:V) (p:V × V) (R:V→ V→ Prop)
  (f:V→ ZMod N) (A:Board V (ZMod N)):Prop where
 round:Round R
 test:∀ x y,R x y∨R y x↔Rail G a b p x y
 plot:Plot R (plain G a b) f A
namespace Circuit
variable (C:Circuit G k)

lemma crosses (d:N=2 * k+score G) (s:Strike G (C.p i) (C.p (i+1)) p)
  (full:Strike.Full G (C.p i) (C.p (i+1)) p)
  (path:Bridge G (C.p i) (C.p (i+1)) (inside G (C.p i) (C.p (i+1)) \ erased p) S)
  (o:Round (splice C.go (C.p i) S))
  (old:∀ x∈core G,f x=C.phase N x)
  (step:∀ x y,S x y→ f y=f x+1+1) :
  Crosses G (C.p i) (C.p (i+1)) p (splice C.go (C.p i) S) f
   (Board.put (C.board N) (C.mid N i) none):= by
 have val {j} (n:j≠i) :
   plain G (C.p i) (C.p (i+1)) (C.p j) (C.p (j+1))=(C.letter j).mark :=
  plain_other (fun e=>n (C.unique e)) (C.edge j)
 have pos {j} {m:Mark V} (t:(C.letter j).mark=m) :
   f (C.p j)+spanMark m=C.mid N j:= by
  rw [old _ (C.edge j).1,← t,Tile.span_mark];rfl
 refine ⟨o,C.rail_splice (C.arc i) s full path,plain_flip _ _ _,?_,?_⟩
 ·rintro x y (⟨⟨j,rfl,rfl⟩,ne⟩ | h)
  ·rw [old _ (C.edge j).2.1,old _ (C.edge j).1,val (fun w=>ne (congrArg C.p w)),Tile.span_mark]
   exact C.phase_step s.net d j
  rw [path.none h]
  simpa only [spanMark,Nat.cast_one] using step x y h
 intro z m n
 rw [C.edit s.net d _ _ z m n]
 constructor
 ·rintro ⟨j,t,rfl⟩
  have ne:j≠i:= by
   rintro rfl
   rw [if_pos rfl] at t
   exact n t.symm
  rw [if_neg ne] at t
  exact ⟨_,_,Or.inl ⟨C.arc j,C.inj.ne ne⟩,(val ne).trans t,(pos t).symm⟩
 rintro ⟨_,_,(⟨⟨j,rfl,rfl⟩,l⟩ | h),c,q⟩
 ·have ne:j≠i:=fun w=>l (congrArg C.p w)
  rw [val ne] at c
  exact ⟨j,by rw [if_neg ne,c],q.trans (pos c)⟩
 exact (n (c.symm.trans (path.none h))).elim

lemma fresh {u:V} (n:u∉core G):Fresh C.go u :=
 fun h=>⟨fun e=>n (e.symm▸(C.link h).1),fun e=>n (e.symm▸(C.link h).2.1)⟩

lemma expansion (d:N=2 * k+score G) (s:Strike G (C.p i) (C.p (i+1)) p)
  (m:p∈(C.letter i).moves .sweep) :
  ∃ R f,Crosses G (C.p i) (C.p (i+1)) p R f (Board.put (C.board N) (C.mid N i) none):= by
 have h:p∈(tile G (C.p i) (C.p (i+1))).sweep:=m.1
 have full:=s.full_iff.mpr h.2
 let Y:=inside G (C.p i) (C.p (i+1)) \ erased p
 have size:1+Y.ncard=C.step i:=m.2
 have l:=C.phase_step s.net d i
 rw [← size] at l
 rcases (sweep_shape s.net s.link h).2 with z | ⟨n,g⟩
 ·refine ⟨_,_,C.crosses d s full (segment_bridge (s.adj_empty z) z)
   (C.round.segment (C.arc i)) (f:=C.phase N) (fun _ _=>rfl) ?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  change Y=∅ at z
  simpa only [z,Set.ncard_empty,add_zero,Nat.cast_one] using l
 obtain ⟨u,hu,au⟩:=g.left
 obtain ⟨v,hv,bv⟩:=g.right
 have yu:u∉core G:=hu.1.1
 have yv:v∉core G:=hv.1.1
 have eq:Y={u,v}:=g.ends s.net.high hu au hv bv
 let t:=C.phase N (C.p i)
 let f:V→ ZMod N:=fun x=>if x=u then t+1+1 else
  if x=v then t+1+1+1+1 else C.phase N x
 have old (x:V) (r:x∈core G):f x=C.phase N x:= by
  have xu:x≠u:=fun w=>yu (w▸r)
  have xv:x≠v:=fun w=>yv (w▸r)
  simp only [f,if_neg xu,if_neg xv]
 refine ⟨_,_,C.crosses d s full (g.bridge s.net.high n hu au hv bv)
  (C.round.trail (C.fresh yu) (C.fresh yv) (C.arc i)) old ?_⟩
 have fu:f u=t+1+1:=if_pos rfl
 have fv (q:u≠v):f v=t+1+1+1+1:= by simp [f,q.symm]
 rintro x y (⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy,q⟩) <;> subst x <;> subst y
 ·rw [old _ s.link.1,fu]
 ·rw [old _ s.link.2.1,l,eq]
  by_cases q:u=v
  ·subst v
   simp only [fu,Set.insert_eq_of_mem (Set.mem_singleton u),cardOne]
   simp only [Nat.cast_add,Nat.cast_one,t]
   abel
  rw [fv q,cardTwo q]
  change _+((1+(1+1):ℕ):ZMod N)+((1+(1+1):ℕ):ZMod N)=_
  simp only [Nat.cast_add,Nat.cast_one,t]
  abel
 rw [fv q,fu]
end Circuit
end OMA.SP

namespace OMA.SP
open Classical
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {k N:ℕ} [NeZero k]
 {i j:Fin k} {a b:V} {p q:V × V} {m:Mode} {e:V≃V}

lemma Strike.swap (s:Strike G a b p):Strike G b a p :=
 ⟨s.net,s.link.symm,by rw [inside_flip];exact s.sub,s.light,s.solid,s.slack⟩
namespace Circuit
variable (C:Circuit G k) (D:Circuit H k)

private noncomputable def changed (C:Circuit G k) (N:ℕ) (i:Fin k) (p:V × V) (m:Mode) :=
 Board.put (C.board N) (C.mid N i) ((C.letter i).out p m)

lemma travel (d:N=2 * k+score G) (f:N=2 * k+score H)
  (s:Slack G 2) (t:Slack H 2) (r:Compare G H p q e)
  (h:Strike G (C.p i) (C.p (i+1)) p) (l:Strike H (D.p j) (D.p (j+1)) q)
  (u:p∈(C.letter i).moves m) (v:q∈(D.letter j).moves m) :
  Board.Aligned (C.changed N i p m) (D.changed N j q m):= by
 cases m
 ·have a:=(cut_strike h.net h.link s u.1).2
  have b:=(cut_strike l.net l.link t v.1).2
  exact (C.plot_cut h.net d h u).align (D.plot_cut l.net f l v) C.round D.round.toOriented
   (C.send_cut D r h l a) (D.send_cut C r.inv l h b)
 obtain ⟨_,_,w⟩:=C.expansion d h u
 obtain ⟨_,_,z⟩:=D.expansion f l v
 have a:=h.full_iff.mpr (show p∈(tile G (C.p i) (C.p (i+1))).sweep from u.1).2
 have b:=l.full_iff.mpr (show q∈(tile H (D.p j) (D.p (j+1))).sweep from v.1).2
 exact w.plot.align z.plot w.round z.round.toOriented
  (r.rails h l a b w.test z.test) (r.inv.rails l h b a z.test w.test)

lemma occurs (s:Strike G a b p) (u:p∈(tile G a b).moves m) :
  ∃ j,Strike G (C.p j) (C.p (j+1)) p∧p∈(C.letter j).moves m:= by
 rcases C.cover s.net s.link with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
 ·exact ⟨j,s,u⟩
 exact ⟨j,s.swap,by rw [letter,← tile_flip,Tile.flip_moves];exact u⟩

lemma exchange (r:Couple G H) (s:Slack G 2) (t:Slack H 2)
  (d:N=2 * k+score G) (f:N=2 * k+score H)
  (u:p∈(C.letter i).moves m) :
  ∃ j,r.box p∈(D.letter j).moves m ∧
   Board.Aligned (C.changed N i p m) (D.changed N j (r.box p) m):= by
 obtain ⟨e,a,b,w,h,l,v⟩:=r.moves s t (C.edge i) u
 obtain ⟨j,l,v⟩:=D.occurs l v
 exact ⟨j,v,C.travel D d f s t w h l u v⟩

lemma distinct (u:p∈(C.letter i).moves m) (v:p∈(C.letter j).moves m):i=j :=
 C.unique (inside_unique (Tile.used u).1 (Tile.used v).1)
end Circuit
end OMA.SP

namespace OMA.SP.Circuit
open Classical
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {k N:ℕ} [NeZero k] [NeZero N]
 {i:Fin k} {p:V × V} {m:Mode} (C:Circuit G k) (D:Circuit H k)

private noncomputable def bill (C:Circuit G k) (F:Board V (ZMod N)→ℚ) (m:Mode) (p:V × V) :=
 ∑ i,if p∈(C.letter i).moves m then F (C.changed N i p m) else 0

lemma process (net:Net G) (d:N=2 * k+score G)
  (F:Board V (ZMod N)→ℚ) :
  Board.process (C.board N) F=∑ m:Mode,∑ p,C.bill F m p:= by
 let L:=fun z=>response (C.board N z) (fun c=>F (Board.put (C.board N) z c))
 have b:∑ z∈Finset.univ.image (C.mid N),L z=∑ z,L z:= by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ n
  have g:C.board N z=none:= by
   by_contra f
   obtain ⟨i,rfl⟩:=C.position f
   exact n (Finset.mem_image.mpr ⟨_,Finset.mem_univ i,rfl⟩)
  unfold L
  rw [g]
  rfl
 change ∑ z,L z=_
 rw [← b,Finset.sum_image (C.mid_inj net d).injOn]
 have t (i:Fin k):L (C.mid N i)=∑ m:Mode,∑ p:V × V,
   if p∈(C.letter i).moves m then F (C.changed N i p m) else 0:= by
  rw [show L (C.mid N i)=_ from
   congrArg (fun a=>response a (fun c=>F (Board.put (C.board N) (C.mid N i) c)))
    (C.shown net d i),response_mark,Tile.replies]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_filter]
  have h:((C.letter i).moves m).toFinset =
    Finset.univ.filter (fun p=>p∈(C.letter i).moves m):= by
   ext p
   rw [memFin,Finset.mem_filter]
   simp
  rw [h];rfl
 simp_rw [t]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 exact fun _ _=>Finset.sum_comm

omit [NeZero N] in
lemma cost (F:Board V (ZMod N)→ℚ) (u:p∈(C.letter i).moves m) :
  C.bill F m p=F (C.changed N i p m):= by
 unfold bill
 rw [Finset.sum_eq_single i,if_pos u]
 ·intro j _ n
  exact if_neg (fun v=>n (C.distinct v u))
 simp

omit [NeZero N] in
lemma idle (F:Board V (ZMod N)→ℚ) (n:¬ ∃ i,p∈(C.letter i).moves m) :
  C.bill F m p=0 :=
 Finset.sum_eq_zero fun j _=>if_neg (fun h=>n ⟨j,h⟩)

lemma same (r:Couple G H) (s:Slack G 2) (t:Slack H 2)
  (d:N=2 * k+score G) (f:N=2 * k+score H) :
  Board.Same (C.board N) (D.board N):= by
 intro F
 rw [C.process r.left d,D.process r.right f]
 apply Finset.sum_congr rfl
 intro m _
 apply Fintype.sum_equiv r.box
 intro p
 by_cases n:∃ i,p∈(C.letter i).moves m
 ·obtain ⟨i,u⟩:=n
  obtain ⟨j,v,h⟩:=C.exchange D r s t d f u
  rw [C.cost _ u,D.cost _ v]
  exact h.census _
 have q:¬ ∃ j,r.box p∈(D.letter j).moves m:= by
  rintro ⟨j,v⟩
  obtain ⟨i,u,_⟩:=D.exchange C r.symm t s f d v
  apply n
  refine ⟨i,?_⟩
  change r.box.symm (r.box p)∈_ at u
  rwa [r.box.symm_apply_apply] at u
 rw [C.idle _ n,D.idle _ q]

theorem aligned (r:Couple G H) (s:Slack G 2) (t:Slack H 2)
  (d:N=2 * k+score G) (n:6≤(dirs G).ncard) :
  Board.Aligned (C.board N) (D.board N):= by
 have f:=d.trans (congrArg (2 * k+·) (r.value s t))
 have u:=C.card r.left d
 have v:=D.card r.right f
 have j:=r.dirs s t
 exact (C.same D r s t d f).align (C.ready r.left d) (D.ready r.right f) (C.mobile r.left d)
  (by omega) (by omega)
end OMA.SP.Circuit
namespace OMA.SP
open Tile (Mark)
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {x y u v:V}
 {R S:V→ V→ Prop} {N:ℕ} {A B:Board V (ZMod N)}
 {f g:V→ ZMod N}

private structure Axis (G:SimpleGraph V) (R:V→ V→ Prop) (f:V→ ZMod N)
  (A:Board V (ZMod N)):Prop where
 oriented:Oriented R
 link:∀ {x y},R x y→ Link G x y
 out:∀ x∈core G,∃ y,R x y
 inj:Set.InjOn f (core G)
 plot:Plot R (raw G) f A

lemma Axis.shift (j:Axis G R f B) (t:ZMod N) (h:B=Board.rot A t) :
  Axis G R (fun x=>t+f x) A:= by
 refine ⟨j.oriented,j.link,j.out,fun _ i _ l e=>j.inj i l (add_left_cancel e),
  j.plot.flip,?_,?_⟩
 ·intro x y r
  rw [j.plot.step r]
  abel
 intro z m n
 have i:=j.plot.read (z-t) m n
 rw [h,Board.rot,add_sub_cancel] at i
 rw [i]
 apply exists_congr
 intro x
 apply exists_congr
 intro y
 rw [sub_eq_iff_eq_add']
 simp only [add_assoc]

lemma Axis.read (j:Axis G R f A) (r:R x y) (m:Mark V) (n:m≠none) :
  raw G x y=m↔A (f x+spanMark m)=m:= by
 rw [j.plot.read _ _ n]
 refine ⟨fun i=>⟨_,_,r,i,rfl⟩,?_⟩
 rintro ⟨u,v,s,h,w⟩
 have e:=j.inj (j.link r).1 (j.link s).1 (add_right_cancel w)
 subst u
 rwa [j.oriented.toEq r s]

lemma Axis.agree (j:Axis G R f A) (l:Axis H S g A) (r:R x y) (s:S u v)
  (e:f x=g u):raw G x y=raw H u v∧f y=g v:= by
 have k:raw G x y=raw H u v:= by
  apply mark_ext
  intro m n
  rw [j.read r m n,l.read s m n,e]
 exact ⟨k,by rw [j.plot.step r,l.plot.step s,k,e]⟩

lemma Axis.cover (j:Axis G R f A) (l:Axis H S g A) (r:Round R)
  (n:(Board.support A).Nonempty):∀ x∈core G,∃ y∈core H,f x=g y:= by
 obtain ⟨z,n⟩:=n
 obtain ⟨a,b,m,_,u⟩:=(j.plot.read z (A z) n).mp rfl
 obtain ⟨c,d,s,_,v⟩:=(l.plot.read z (A z) n).mp rfl
 let P:=fun x (_:V)=>∃ y∈core H,f x=g y
 have start:∃ x y,R x y∧P x y :=
  ⟨a,b,m,c,(l.link s).1,add_right_cancel (u.symm.trans v)⟩
 have step:∀ x y z,R x y→ R y z→ P x y→ P y z:= by
  rintro x y z i _ ⟨p,hp,e⟩
  obtain ⟨q,h⟩:=l.out p hp
  exact ⟨q,(l.link h).2.1,(j.agree l i h e).2⟩
 intro x hx
 obtain ⟨y,p⟩:=j.out x hx
 exact r.walk P start step p

private structure Roots (G H:SimpleGraph V) (b:V→ V):Prop where
 toCore:Set.MapsTo b (core G) (core H)
 inject:Set.InjOn b (core G)
 pairs:∀ {x y},Link G x y→ Link H (b x) (b y)∧raw G x y=raw H (b x) (b y)

lemma raw_flip (G:SimpleGraph V) (x y:V):raw G y x=rev (raw G x y):= by
 rw [raw,← tile_flip,Tile.mark_flip];rfl
namespace Circuit
variable {k:ℕ} [NeZero k] (C:Circuit G k) (D:Circuit H k)

lemma out (x:V) (h:x∈core G):∃ y,C.go x y:= by
 obtain ⟨i,rfl⟩:x∈Set.range C.p:=C.full.symm▸h
 exact ⟨_,C.arc i⟩

lemma axis (net:Net G) (d:N=2 * k+score G):Axis G C.go (C.phase N) (C.board N) :=
 ⟨C.round.toOriented,fun h=>C.link h,C.out,C.phase_inj net d,C.plot net d⟩

lemma turn (net:Net G) (d:N=2 * k+score G) :
  Axis G (fun x y=>C.go y x) (fun x=>-C.phase N x) (Board.mirror (C.board N) 0):= by
 refine ⟨C.round.toOriented.rev,fun h=>(C.link h).symm,?_,
  fun _ i _ l e=>C.phase_inj net d i l (neg_injective e),(C.plot net d).reverse⟩
 intro x h
 obtain ⟨_,j⟩:=C.out x h
 exact C.round.prev j

lemma roots (net:Net G) (d:N=2 * k+score G) (l:Axis H S g (C.board N))
  (n:(Board.support (C.board N)).Nonempty):∃ b,Roots G H b:= by
 classical
 have j:=C.axis net d
 have u:=j.cover l C.round n
 have w (x:V):∃ y,x∈core G→ y∈core H∧C.phase N x=g y:= by
  by_cases h:x∈core G
  ·obtain ⟨y,hy,f⟩:=u x h
   exact ⟨y,fun _=>⟨hy,f⟩⟩
  exact ⟨x,fun i=>(h i).elim⟩
 choose b hb using w
 have t {x y} (r:C.go x y):Link H (b x) (b y)∧raw G x y=raw H (b x) (b y):= by
  obtain ⟨hx,e⟩:=hb x (C.link r).1
  obtain ⟨v,s⟩:=l.out _ hx
  obtain ⟨m,k⟩:=j.agree l r s e
  obtain ⟨hy,f⟩:=hb y (C.link r).2.1
  have h:=l.inj hy (l.link s).2.1 (f.symm.trans k)
  rw [h]
  exact ⟨l.link s,m⟩
 refine ⟨b,fun x h=>(hb x h).1,?_,?_⟩
 ·intro x hx y hy e
  exact j.inj hx hy (by rw [(hb x hx).2,(hb y hy).2,e])
 intro x y h
 rcases C.cover net h with r | r
 ·exact t r
 exact ⟨(t r).1.symm,by rw [raw_flip G y x,raw_flip H (b y) (b x),(t r).2]⟩

lemma match_roots (net:Net G) (nh:Net H) (d:N=2 * k+score G)
  (f:N=2 * k+score H) (h:Board.Aligned (C.board N) (D.board N))
  (n:(Board.support (C.board N)).Nonempty):∃ b,Roots G H b:= by
 obtain ⟨t,t1 | t1⟩:=h
 ·exact C.roots net d ((D.axis nh f).shift t t1) n
 exact C.roots net d ((D.turn nh f).shift (t-0) (by rw [t1,Board.mirror_mirror])) n
end Circuit
end OMA.SP

namespace OMA.SP
open Classical
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V}
 {x y a c d:V} {b:V→ V}

lemma Link.empty_adj (l:Link G a c) (n:¬ (inside G a c).Nonempty):G.Adj a c:= by
 rcases l.2.2.2 with g | ⟨X,h,q⟩
 ·exact g
 exact (n ((conn_nonempty h.2).mono (to_inside h q))).elim

lemma Roots.lift (r:Roots G H b) (l:Link G a c) :
  ∃ g:V→ V,g a=b a∧g c=b c ∧
   Set.InjOn g (inside G a c)∧Set.MapsTo g (inside G a c) (inside H (b a) (b c)) ∧
   ∀ x∈band G a c,∀ y∈band G a c,G.Adj x y→ H.Adj (g x) (g y):= by
 obtain ⟨t,f⟩:=r.pairs l
 change (tile G a c).mark=(tile H (b a) (b c)).mark at f
 have eq:(tile G a c).body.Nonempty↔(tile H (b a) (b c)).body.Nonempty:= by
  rw [← Tile.mark_ne,← Tile.mark_ne,f]
 by_cases m:(tile G a c).body.Nonempty
 ·rw [Tile.mark,Tile.mark,if_pos m,if_pos (eq.mp m)] at f
  obtain ⟨e,h⟩:=Tile.color_eq.mp (Option.some.inj f)
  refine ⟨e,h.1,h.2.1,e.injective.injOn,Set.mapsTo_iff_image_subset.mpr h.2.2.1.subset,?_⟩
  exact fun x hx y hy=>(h.2.2.2 x hx y hy).mpr
 have j:=t.empty_adj (eq.not.mp m)
 have no {z:V} (i:z∈inside G a c):False:=m ⟨z,i⟩
 refine ⟨b,rfl,rfl,fun _ u=>(no u).elim,fun _ u=>(no u).elim,?_⟩
 intro x hx y hy g
 rcases hx.resolve_right no with rfl | rfl <;> rcases hy.resolve_right no with rfl | rfl
 ·exact (g.ne rfl).elim
 ·exact j
 ·exact j.symm
 exact (g.ne rfl).elim
namespace Circuit
variable {k:ℕ} [NeZero k] (C:Circuit G k) {i j:Fin k}

lemma body (net:Net G) (n:x∉core G) :
  ∃ i,x∈inside G (C.p i) (C.p (i+1)):= by
 obtain ⟨a,c,l,h⟩:=in_some_inside net.free net.conn n
 rcases C.cover net l with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
 ·exact ⟨_,h⟩
 exact ⟨i,by rw [inside_flip];exact h⟩

lemma in_band (net:Net G) (e:G.Adj x y) :
  ∃ i,x∈band G (C.p i) (C.p (i+1))∧y∈band G (C.p i) (C.p (i+1)):= by
 by_cases u:x∈core G
 ·by_cases v:y∈core G
  ·rcases C.cover net ⟨u,v,e.ne,Or.inl e⟩ with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
   ·exact ⟨i,Or.inl (Or.inl rfl),Or.inl (Or.inr rfl)⟩
   exact ⟨i,Or.inl (Or.inr rfl),Or.inl (Or.inl rfl)⟩
  obtain ⟨i,t⟩:=C.body net v
  exact ⟨i,inside_neighbor t e.symm,Or.inr t⟩
 obtain ⟨i,t⟩:=C.body net u
 exact ⟨i,Or.inr t,inside_neighbor t e⟩

lemma uniq_image (r:Roots G H b)
  (h:x∈inside H (b (C.p i)) (b (C.p (i+1))))
  (t:x∈inside H (b (C.p j)) (b (C.p (j+1)))):i=j:= by
 have m (i:Fin k):=(C.edge i).1
 apply C.unique
 rcases inside_unique h t with ⟨u,v⟩ | ⟨u,v⟩
 ·exact Or.inl ⟨r.inject (m _) (m _) u,r.inject (m _) (m _) v⟩
 exact Or.inr ⟨r.inject (m _) (m _) u,r.inject (m _) (m _) v⟩

include C in
theorem assemble (net:Net G) (r:Roots G H b) (hd:SameDeck G H)
  (hV:3≤ Fintype.card V):Nonempty (G ≃g H):= by
 choose f h using fun i=>r.lift (C.edge i)
 let g:=fun x=>if hx:x∈core G then b x else f (C.body net hx).choose x
 have old {x:V} (hx:x∈core G):g x=b x:=dif_pos hx
 have inside_eq {x:V} {i} (hx:x∈inside G (C.p i) (C.p (i+1))):g x=f i x:= by
  have t:=C.body net hx.1
  have e:=C.unique (inside_unique t.choose_spec hx)
  unfold g
  rw [dif_neg hx.1,e]
 have whole {x:V} {i} (hx:x∈band G (C.p i) (C.p (i+1))):g x=f i x:= by
  rcases hx with (rfl | rfl) | l
  ·rw [old (C.edge i).1,(h i).1]
  ·rw [old (C.edge i).2.1,(h i).2.1]
  exact inside_eq l
 have sent {x:V} {i} (hx:x∈inside G (C.p i) (C.p (i+1))) :
   g x∈inside H (b (C.p i)) (b (C.p (i+1))):= by
  rw [inside_eq hx]
  exact (h i).2.2.2.1 hx
 have iff' (x:V):x∈core G↔g x∈core H:= by
  refine ⟨fun n=>by rw [old n];exact r.toCore n,?_⟩
  intro i
  by_contra k
  obtain ⟨_,u⟩:=C.body net k
  exact (sent u).1 i
 have inj:Function.Injective g:= by
  intro x y e
  by_cases u:x∈core G
  ·have v:y∈core G:=(iff' y).mpr (e▸(iff' x).mp u)
   rw [old u,old v] at e
   exact r.inject u v e
  have v:y∉core G:=fun i=>u ((iff' x).mpr (e.symm▸(iff' y).mp i))
  obtain ⟨i,l⟩:=C.body net u
  obtain ⟨j,m⟩:=C.body net v
  have z:=C.uniq_image r (sent l) (show g x∈inside H (b (C.p j)) (b (C.p (j+1))) by
   rw [e];exact sent m)
  subst j
  rw [inside_eq l,inside_eq m] at e
  exact (h i).2.2.1 l m e
 apply iso_of_subset hV hd (e:=Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj))
 intro x y e
 change H.Adj (g x) (g y)
 obtain ⟨i,u,v⟩:=C.in_band net e
 rw [whole u,whole v]
 exact (h i).2.2.2.2 x u y v e
end Circuit

theorem cyclic_reconstruction (r:Couple G H) (s:Slack G 2) (t:Slack H 2)
  (n:6≤(dirs G).ncard) (hd:SameDeck G H) (hV:3≤ Fintype.card V) :
  Nonempty (G ≃g H):= by
 obtain ⟨k,ik,⟨C⟩⟩:=get_circuit r.left.free r.left.conn r.left.cg r.left.many
 obtain ⟨l,il,⟨D⟩⟩:=get_circuit r.right.free r.right.conn r.right.cg r.right.many
 have e:=C.length.symm.trans (r.k.trans D.length)
 subst l
 let N:=2 * k+score G
 have len:=C.len
 have:NeZero N:=⟨by unfold N;omega⟩
 have d:N=2 * k+score G:=rfl
 have m:=C.aligned D r s t d n
 have i:=C.card r.left d
 have p:(Board.support (C.board N)).Nonempty:=(cardPos (finSet _)).mp (by omega)
 obtain ⟨b,f⟩:=C.match_roots D r.left r.right d (by rw [d,r.value s t]) m p
 exact C.assemble r.left f hd hV
end OMA.SP

namespace OMA.SP
open Classical
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {x y a b c d:V} {X:Set V}

lemma Net.short (net:Net G):(core G).ncard≤2 * (dirs G).ncard:= by
 have r (z:V × V):∃ w,z∈dirs G→ Link G z.1 w∧w≠z.2:= by
  by_cases h:z∈dirs G
  ·obtain ⟨w,t⟩:=extra_link net.free net.conn net.many h.1
   exact ⟨w,fun _=>t⟩
  exact ⟨z.1,fun k=>(h k).elim⟩
 choose alt s using r
 have inc:core G⊆Prod.fst '' dirs G∪alt '' dirs G:= by
  intro x hx
  by_cases n:x∈Prod.fst '' dirs G
  ·exact Or.inl n
  obtain ⟨y,g,k⟩:=net.high x
  have hy:y∈core G:= by
   by_contra i
   obtain ⟨a,b,l,t⟩:=in_some_inside net.free net.conn i
   rcases inside_closed.boundary t (fun h=>h.1 hx) g.symm with hx | hx <;> subst x
   ·exact n ⟨(a,b),⟨l,y,t⟩,rfl⟩
   exact n ⟨(b,a),⟨l.symm,y,⟨t.1,t.2.flip⟩⟩,rfl⟩
  obtain ⟨z,h⟩:=net.busy hy k
  obtain ⟨m,l⟩:=s _ h
  have ne:x≠z:= by
   intro e
   subst z
   exact n ⟨(x,y),⟨h.1.symm,by change (inside G x y).Nonempty;rw [inside_flip];exact h.2⟩,rfl⟩
  have i:Link G y x:=⟨hy,hx,g.ne',Or.inl g.symm⟩
  exact Or.inr ⟨_,h,((link_at_most_two net.free net.conn m h.1 l i).resolve_right ne).symm⟩
 refine (cardMono inc).trans ((Set.ncard_union_le _ _).trans ?_)
 rw [two_mul]
 exact Nat.add_le_add Set.ncard_image_le Set.ncard_image_le

lemma Net.twins (net:Net G) (sl:Slack G 2) (small:(dirs G).ncard<6) :
  (dirs G).ncard=4∧(core G).ncard≤8 ∧
  ∃ a b c d,(a,b)∈dirs G∧(c,d)∈others G a b ∧
   (core G)ᶜ=inside G a b∪inside G c d:= by
 obtain ⟨⟨a,b⟩,l⟩:=net.nontrivial
 obtain ⟨⟨c,d⟩,h⟩:=net.another sl l
 have m:=others_count (show Link G a b from l.1) l.2
 have n:=(others_iff.mp h).1.2.2.1
 have s:({(c,d),(d,c)}:Set (V × V))⊆others G a b :=
  insSub h (oneSub.mpr (others_swap h))
 have card:({(c,d),(d,c)}:Set (V × V)).ncard=2 :=
  cardTwo (fun t=>n (congrArg Prod.fst t))
 have t:=cardMono s
 have le:=net.short
 have upper:(dirs G).ncard≤4:= by
  obtain ⟨_,_,⟨C⟩⟩:=get_circuit net.free net.conn net.cg net.many
  have:=C.count net
  omega
 have eq:=eqOfCard s (by omega)
 refine ⟨by omega,by omega,a,b,c,d,l,h,setEq ?_ ?_⟩
 ·intro x hx
  obtain ⟨i,j,u,v⟩:=in_some_inside net.free net.conn hx
  by_cases r:SamePair i j a b
  ·exact Or.inl (r.eq_inside G▸v)
  have g:=others_iff.mpr (show Link G i j∧(inside G i j).Nonempty∧¬ SamePair i j a b from
   ⟨u,⟨x,v⟩,r⟩)
  rw [← eq,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq,Prod.mk.injEq] at g
  exact Or.inr ((show SamePair i j c d from g).eq_inside G▸v)
 rintro x (i | i) <;> exact i.1

lemma Net.heavy (net:Net G) (sl:¬ Slack G 2) :
  ∃ a b,(a,b)∈dirs G∧Fintype.card V≤2 * (inside G a b).ncard+5 ∧
  ∃ X∈pieces G (core G)ᶜ,Boundary G X a b∧Fintype.card V≤2 * X.ncard+5:= by
 unfold Slack at sl
 push Not at sl
 obtain ⟨X,h,i⟩:=sl
 obtain ⟨_,a,ha,b,hb,w⟩:=core_piece net.free net.conn h
 have inc:=to_inside h w
 have j:=cardMono inc
 exact ⟨a,b,⟨⟨ha,hb,w.ne,Or.inr ⟨_,h,w⟩⟩,(conn_nonempty h.2).mono inc⟩,by omega,
  X,h,w,by omega⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G:SimpleGraph V} {x y q a b:V}
 {S T U X Y Z:Set V}

lemma peel_other (h:(G.induce S).Connected) (hx:x∈S) (hy:y∈S) (ne:y≠x) :
  ∃ z∈S,z≠x∧(G.induce (S \ {z})).Connected:= by
 let F:={T:Set V | x∈T∧T⊆S∧¬ S⊆T∧(G.induce T).Connected}
 obtain ⟨T,⟨xt,s,n,c⟩,m⟩:=Set.exists_max_image F Set.ncard (finSet _)
  ⟨{x},rfl,oneSub.mpr hx,fun i=>ne (i hy),conn_single G x⟩
 obtain ⟨z,hz,nz,d,_⟩:=conn_extend c h s n
 have t:S⊆T∪{z}:= by
  by_contra o
  have i:=m _ ⟨Or.inl xt,unionSub s (oneSub.mpr hz),o,d⟩
  exact (cardLt (show T ⊂ T∪{z} from ⟨unionL,
   fun l=>nz (l (Or.inr rfl))⟩)).not_ge i
 have e:S \ {z}=T:=setEq
  (fun _ i=>(t i.1).resolve_right i.2) (Set.subset_sdiff_singleton s nz)
 exact ⟨z,hz,fun k=>nz (k.symm▸xt),by rw [e];exact c⟩

omit [Fintype V] in
lemma cut_touch (h:y∉part G (U \ S) x) (hx:x∈U \ S)
  (m:y∈part G (U \ (S \ {q})) x):Touch G q (part G (U \ S) x):= by
 obtain ⟨W,w,c,i,j⟩:=m
 obtain ⟨z,hz,n,t,ht,g⟩:=part_exit c i j hx h
 have e:z=q:= by
  by_contra l
  exact n ⟨(w hz).1,fun u=>(w hz).2 ⟨u,l⟩⟩
 exact ⟨_,ht,e▸g.symm⟩

lemma cut_pair_minor (d:Disjoint Y U) (t:Through G a b Y)
  (s:S⊆U) (ha:a∈U \ S) (hb:b∈U \ S) (sep:b∉part G (U \ S) a)
  (h:(G.induce S).Connected) (hx:x∈S) (hy:y∈S) (ne:y≠x)
  (cx:(G.induce (S \ {x})).Connected)
  (p:b∈part G (U \ (S \ {x})) a) (q:b∈part G (U \ (S \ {y})) a) :
  HasK4Minor G:= by
 let A:=part G (U \ S) a
 let B:=part G (U \ S) b
 have aa:a∈A:=self_part G ha
 have bb:b∈B:=self_part G hb
 have l:Meet G A Y:=⟨a,aa,t.2.2.1⟩
 have ad:Disjoint (A∪Y) S :=
  Set.disjoint_union_left.mpr ⟨disjL.mpr (fun _ h i=>(part_sub h).2 i),d.mono_right s⟩
 have bd:Disjoint B S:=disjL.mpr (fun _ h i=>(part_sub h).2 i)
 have ab:Disjoint (A∪Y) B:=Set.disjoint_union_left.mpr
  ⟨parts_disjoint sep,d.mono_right (part_sub.trans diffSub)⟩
 have sp:a∉B:=fun i=>sep (part_rev i)
 have one:({x}:Set V)⊆S:=oneSub.mpr hx
 have ys:y∈S \ {x}:=⟨hy,ne⟩
 have m:=part_contacts h hx hy ne
 exact four_sets (l.join (part_conn _ ha) t.2.1) (part_conn _ hb) (conn_single G x) cx
  ab (ad.mono_right one) (ad.mono_right diffSub)
  (bd.mono_right one) (bd.mono_right diffSub)
  (Set.disjoint_singleton_left.mpr (fun j=>j.2 rfl))
  (Meet.symm ⟨b,bb,t.2.2.2.mono unionR⟩)
  ((cut_touch sep ha p).mono unionL).meet.symm
  (Meet.symm ⟨y,ys,(cut_touch sep ha q).mono unionL⟩)
  (cut_touch sp hb (part_rev p)).meet.symm
  (Meet.symm ⟨y,ys,cut_touch sp hb (part_rev q)⟩)
  (m.mono part_sub).meet

theorem single_cut (free:¬ HasK4Minor G) (d:Disjoint Y U) (t:Through G a b Y)
  (s:Z⊆U) (ha:a∈U \ Z) (hb:b∈U \ Z)
  (c:(G.induce Z).Connected) (k:b∉part G (U \ Z) a) :
  ∃ x∈Z,b∉part G (U \ {x}) a:= by
 let F:={S:Set V | S⊆Z∧(G.induce S).Connected∧b∉part G (U \ S) a}
 obtain ⟨S,⟨i,h,sep⟩,min⟩:=Set.exists_min_image F Set.ncard (finSet _)
  ⟨Z,subRefl,c,k⟩
 obtain ⟨z,hz⟩:=conn_nonempty h
 by_cases o:S⊆{z}
 ·exact ⟨z,i hz,fun p=>sep (part_mono G a (Set.sdiff_subset_sdiff subRefl o) p)⟩
 obtain ⟨w,hw,n⟩:=notSub.mp o
 obtain ⟨x,hx,xz,cx⟩:=peel_other h hz hw n
 obtain ⟨y,hy,yx,cy⟩:=peel_other h hx hz xz.symm
 have live {q} (hq:q∈S) (j:(G.induce (S \ {q})).Connected) :
   b∈part G (U \ (S \ {q})) a:= by
  by_contra m
  exact (cardLt (show S \ {q} ⊂ S from ⟨diffSub,fun r=>(r hq).2 rfl⟩)).not_ge
   (min _ ⟨diffSub.trans i,j,m⟩)
 exact (free (cut_pair_minor d t (i.trans s) ⟨ha.1,fun r=>ha.2 (i r)⟩
  ⟨hb.1,fun r=>hb.2 (i r)⟩ sep h hx hy yx cx (live hx cx) (live hy cy))).elim
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c x:V} {X U:Set V}

omit [Fintype V] in
lemma piece_through (conn:Bicon G) (ne:a≠b) (p:X∈pieces G (Away a b)) :
  Through G a b X:= by
 obtain ⟨x,hx⟩:=conn_nonempty p.2
 have h:=Frame.live_of_bicon ⟨G,a,b⟩ conn ne x (p.1.1 hx)
 refine ⟨p.1.1,p.2,?_⟩
 rw [piece_eq p hx]
 exact h

lemma Solid.split (s:Solid G U) (free:¬ HasK4Minor G)
  (d:Disjoint X U) (t:Through G a b X) (ha:a∈U) (hb:b∈U)
  (ab:a≠b) (n:¬ G.Adj a b) :
  ∃ y∈U∩Away a b,∃ z∈U∩Away a b,z∉part G (U∩Away a b) y:= by
 obtain ⟨R,m,h⟩:=middle s.1 ha hb ab n
 obtain ⟨y,hy⟩:=conn_nonempty h.2.1
 have i:y∈U∩Away a b:=⟨m hy,h.1 hy⟩
 refine ⟨y,i,?_⟩
 by_contra! j
 have ca:a∈U \ (U∩Away a b):=⟨ha,fun k=>k.2.1 rfl⟩
 have cb:b∈U \ (U∩Away a b):=⟨hb,fun k=>k.2.2 rfl⟩
 have no:b∉part G (U \ (U∩Away a b)) a:= by
  rintro ⟨W,w,c,u,v⟩
  have q:b∉({a}:Set V):=ab.symm
  obtain ⟨r,hr,l,hl,nl,e⟩:=part_cross c u v (Set.mem_singleton a) q
  have eq:l=b:= by by_contra k;exact (w hl).2 ⟨(w hl).1,nl,k⟩
  exact n (by rw [← (show r=a from hr),← eq];exact e)
 obtain ⟨x,hx,g⟩:=single_cut free d t Set.inter_subset_left ca cb (connected_of_part i j) no
 exact g ⟨_,subRefl,s.2 x,⟨ha,hx.2.1.symm⟩,⟨hb,hx.2.2.symm⟩⟩

lemma strong_of_solid (free:¬ HasK4Minor G) (conn:Bicon G) (ab:a≠b)
  (p:X∈pieces G (Away a b)) (s:Solid G Xᶜ):Strong G a b:= by
 by_cases e:G.Adj a b
 ·exact Or.inl e
 obtain ⟨x,hx⟩:=conn_nonempty p.2
 obtain ⟨ha,hb⟩:=pair_not_in p.1.1
 obtain ⟨y,hy,z,hz,t⟩:=s.split free disjoint_compl_right (piece_through conn ab p) ha hb ab e
 refine Or.inr (three_of_parts (p.1.1 hx) hy.2 hz.2
  (fun m=>hy.1 (p.1.step hx m)) (fun m=>hz.1 (p.1.step hx m)) ?_)
 intro n
 have sub:part G (Away a b) y⊆Xᶜ∩Away a b :=
  fun _ m=>⟨fun j=>hy.1 (p.1.step j (part_rev m)),part_sub m⟩
 exact t ⟨_,sub,part_conn G hy.2,self_part G hy.2,n⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {k:ℕ}
 {a b c d x y:V} {e σ:V≃V} {U X:Set V} {A B:Frame V}

lemma shared_cover (conn:Bicon G) (ab:a≠b) (_ad:a≠d) (bd:b≠d) :
  ∀ x,x∈part G (Away a b) d∨x∈part G (Away a d) b∨x∈({a}:Set V):= by
 intro x
 by_cases e:x=a
 ·exact Or.inr (Or.inr e)
 by_cases t:x=b
 ·subst x
  exact Or.inr (Or.inl (self_part G ⟨ab.symm,bd⟩))
 by_cases n:x∈part G (Away a b) d
 ·exact Or.inl n
 have r:x∈Away a b:=⟨e,t⟩
 have m:b∉part G (Away a b) x:=fun i=>(part_sub i).2 rfl
 obtain ⟨z,hz,nz,q,hq,g⟩:=part_exit (conn a) (x:=x) (y:=b) e ab.symm r m
 have zb:z=b:= by by_contra o;exact nz ⟨hz,o⟩
 subst z
 have inc:part G (Away a b) x⊆Away a d:= by
  intro w hw
  exact ⟨(part_sub hw).1,fun h=>n (part_rev (by rw [← h];exact hw))⟩
 have i:=component_in (part_conn G r) inc (self_part G r) hq
 exact Or.inr (Or.inl (part_rev (part_edge i ⟨ab.symm,bd⟩ g)))

lemma post_unique (conn:Bicon G) (ab:a≠b) (ad:a≠d)
  (n:2*k+2≤ Fintype.card V) (h:Thin G k (Away a b)) (s:Thin G k (Away a d)) :
  b=d:= by
 by_contra o
 have t:=cover_size (shared_cover conn ab ad o)
 rw [cardOne] at t
 have:=h.part_le d
 have:=s.part_le b
 omega

lemma post_match (conn:Bicon H) (ab:a≠b) (cd:c≠d)
  (n:2*k+2≤ Fintype.card V) (h:Thin G k (Away a b)) (s:Thin H k (Away c d))
  (ea:e a=c) (i:OnSet G H e {x | x≠a}):e b=d:= by
 have t:=h.push (i.mono (fun _ w=>w.1))
 rw [away_image,ea] at t
 exact post_unique conn (ea▸e.injective.ne ab) cd n t s

lemma degree_marks (ab:a≠b) (i:OnSet G H e {x | x≠a})
  (d:(G.neighborSet b).ncard=(H.neighborSet (e b)).ncard) :
  H.Adj (e a) (e b)↔G.Adj a b:= by
 have eq:e '' (G.neighborSet b \ {a})=H.neighborSet (e b) \ {e a}:= by
  ext y
  obtain ⟨x,rfl⟩:=e.surjective y
  have j (S:Set V):e x∈e '' S↔x∈S:= by simp
  rw [j,Set.mem_sdiff,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_singleton_iff,e.injective.eq_iff]
  exact and_congr_left (fun n=>(i b ab.symm x n).symm)
 have m:=cardImg (G.neighborSet b \ {a}) e.injective
 rw [eq] at m
 have t:e a∈H.neighborSet (e b)↔a∈G.neighborSet b:= by
  constructor
  ·intro u
   by_contra q
   have r:=cardErase u (finSet _)
   rw [eraseEq q] at m
   omega
  intro u
  by_contra q
  have r:=cardErase u (finSet _)
  rw [eraseEq q] at m
  omega
 exact ⟨fun h=>(show G.Adj b a from t.mp h.symm).symm,
  fun h=>(show H.Adj (e b) (e a) from t.mpr h.symm).symm⟩

private def Marginal (A B:Frame V) :=
 ∃ e:V≃V,e A.a=B.a∧e A.b=B.b∧OnSet A.g B.g e {x | x≠A.a}

private structure Anchored (A B:Frame V) (σ:V≃V):Prop where
 links:A.Links B σ
 left:σ A.a=B.a
 right:σ A.b=B.b
 one:Marginal A B
 two:Marginal A.flip B.flip
 sameEdge:B.g.Adj B.a B.b↔A.g.Adj A.a A.b

lemma joint (n:3≤ Fintype.card V) (free:¬ HasK4Minor G) (fh:¬ HasK4Minor H)
  (conn:Bicon G) (ch:Bicon H) (hd:SameDeck G H)
  (ab:a≠b) (eq:core G={a,b}) :
  ∃ (c d:V) (σ:V≃V),core H={c,d}∧Anchored ⟨G,a,b⟩ ⟨H,c,d⟩ σ:= by
 obtain ⟨σ,f⟩:=hd
 have fe:core H={σ a,σ b}:= by
  have m:σ '' core G=core H:= by
   ext y
   obtain ⟨x,rfl⟩:=σ.surjective y
   obtain ⟨e,u,h⟩:=extendCard (f x)
   have v:=core_match h
   rw [u] at v
   simpa using v
  rw [← m,eq,Set.image_insert_eq,imgOne]
 let k:=(Fintype.card V - 2)/2
 have u:2*k+2≤ Fintype.card V:= by unfold k;omega
 have v:Fintype.card V≤2*k+3:= by unfold k;omega
 have p:=core_pair_bound free conn eq k v
 have q:=core_pair_bound fh ch fe k v
 have ne:=σ.injective.ne ab
 obtain ⟨e,m,h⟩:=extendCard (f a)
 obtain ⟨g,t,i⟩:=extendCard (f b)
 have eb:=post_match ch ab ne u p q m h
 have ga:=post_match ch ab.symm ne.symm u
  (by rw [away_comm];exact p) (by rw [away_comm];exact q) t i
 have l:(Frame.mk G a b).Links ⟨H,σ a,σ b⟩ σ :=
  ⟨conn,ch,ab,ne,⟨e,by change e '' Away a b=Away (σ a) (σ b);rw [away_image,m,eb],
    h.mono (fun _ j=>j.1)⟩,fun w=>extendCard (f w)⟩
 refine ⟨_,_,_,fe,l,rfl,rfl,⟨e,m,eb,h⟩,⟨g,t,ga,i⟩,?_⟩
 change H.Adj (σ a) (σ b)↔G.Adj a b
 rw [← m,← eb]
 exact degree_marks ab h (by rw [eb];exact deg_eq n σ f b)
end OMA.SP

namespace OMA.SP
namespace Frame
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {A B:Frame V}
 {a b c d x y v w:V} {k:ℕ} {P Q:Set V} {e:V≃V}

private def Only (A:Frame V) (P:Set V) (d:V):Prop :=
 d∈P∧∀ x∈P,A.g.Adj A.b x↔x=d
end Frame
end OMA.SP

namespace OMA.SP
variable {V:Type} {G:SimpleGraph V} {S T U X Y P Q:Set V}
 {x y z v d:V} {A B:Frame V} {e:V≃V} {k:ℕ}
namespace Frame

private def Several (A:Frame V) (P:Set V) :=
 ∃ x∈P,∃ y∈P,x≠y∧A.g.Adj A.a x∧A.g.Adj A.a y
variable [Fintype V]
end Frame
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} {G H:SimpleGraph V} {v w:V} {e:V≃V}

private structure Card (G H:SimpleGraph V) (v w:V) (e:V≃V):Prop where
 at_v:e v=w
 edges:OnSet G H e {x | x≠v}

lemma Card.inverse (m:Card G H v w e):Card H G w v e.symm:= by
 refine ⟨e.symm_apply_eq.mpr m.at_v.symm,m.edges.inverse.mono ?_⟩
 exact fun x i=>⟨e.symm x,fun k=>i ((e.symm_apply_eq.mp k).trans m.at_v),e.apply_symm_apply _⟩
end OMA.SP

namespace OMA.SP
namespace Frame
variable {V:Type} [Fintype V] {A B:Frame V}
 {v w d x y z:V} {P Q T U:Set V} {e:V≃V} {k:ℕ}

omit [Fintype V] in
lemma mapped_out (j:SamePair (e A.a) (e A.b) B.a B.b):e '' A.out=B.out:= by
 rw [out,away_image,out]
 rcases j with ⟨m,n⟩ | ⟨m,n⟩
 ·rw [m,n]
 rw [m,n,away_comm]
end Frame
end OMA.SP

namespace OMA.SP.Frame
variable {V:Type} {A B:Frame V} {P Q T R:Set V}
 {v w d x y z:V} {e:V≃V} {k:ℕ}

private def stamp (A:Frame V) (P:Set V):Tile V:=⟨A.g,A.a,A.b,P⟩

lemma stamp_fits (s:(A.stamp P).Matches (B.stamp Q) e):A.Fits B e P:= by
 have a:e A.a=B.a:=s.1
 have b:e A.b=B.b:=s.2.1
 refine ⟨s.2.2.2.mono unionR,?_,?_⟩
 ·intro x hx
  rw [← a]
  exact s.2.2.2 _ (Or.inl (Or.inl rfl)) x (Or.inr hx)
 intro x hx
 rw [← b]
 exact s.2.2.2 _ (Or.inl (Or.inr rfl)) x (Or.inr hx)
variable [Fintype V]
end OMA.SP.Frame
namespace OMA.SP.Frame
open Classical
variable {V:Type} {A B:Frame V} {P Q T:Set V}
 {v w d x y z:V} {e f:V≃V} {k:ℕ}

private def turn (A:Frame V) (d:V):Frame V:=⟨A.g,A.a,d⟩

lemma Only.close (p:P∈pieces A.g A.out) (o:A.Only P d) :
  ClosedIn A.g (A.turn d).out (P \ {d}):= by
 refine ⟨fun _ i=>⟨(p.1.1 i.1).1,i.2⟩,?_⟩
 intro x hx y hy t
 have n:y≠A.b:= by
  intro e
  subst y
  exact hx.2 ((o.2 _ hx.1).mp t.symm)
 exact ⟨p.1.2 _ hx.1 _ ⟨hy.1,n⟩ t,hy.2⟩
end OMA.SP.Frame
namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {k:ℕ} {p:Prop}
 {c d v w x y z:V} {P Q R:Set V} {e σ:V≃V}

omit [Fintype V] in
lemma SamePair.swap {a b c d:V} (h:SamePair a b c d):SamePair a b d c:=h.symm
end OMA.SP

namespace OMA.SP
open Classical
variable {V:Type} {G H:SimpleGraph V} {x y a b c d z u v:V}
 {U W X Y S:Set V} {e f:V≃V}

private structure Joint (G:SimpleGraph V) (b:V) (U W:Set V):Prop where
 fst:b∈U
 snd:b∈W
 gap:∀ x∈U,x≠b→∀ y∈W,y≠b→ x≠y∧¬ G.Adj x y

lemma Joint.rev (h:Joint G b U W):Joint G b W U :=
 ⟨h.snd,h.fst,fun _ i n _ j m=>⟨(h.gap _ j m _ i n).1.symm,
  fun g=>(h.gap _ j m _ i n).2 g.symm⟩⟩

lemma Joint.cross (h:Joint G b U W) (i:x∈U) (j:x∈W):x=b:= by
 by_contra n
 exact (h.gap _ i n _ j n).1 rfl

lemma Joint.no_pass (h:Joint G b U W) (s:S⊆U∪W)
  (l:(G.induce (S \ {b})).Connected) (p:x∈U) (q:x∈S) (n:x≠b):S⊆U:= by
 intro y hy
 by_contra k
 have ny:y≠b:=fun g=>k (g.symm▸h.fst)
 obtain ⟨v,hv,t,w,hw,m,g⟩:=part_cross_both l (x:=x) (y:=y) ⟨q,n⟩ ⟨hy,ny⟩ p k
 exact (h.gap _ hv t.2 _ ((s hw.1).resolve_left m) hw.2).2 g

lemma Joint.image (h:Joint G b U W) (i:OnSet G H e (U∪W)) :
  Joint H (e b) (e '' U) (e '' W):= by
 refine ⟨imageMem _ h.fst,imageMem _ h.snd,?_⟩
 rintro _ ⟨x,hx,rfl⟩ nx _ ⟨y,hy,rfl⟩ ny
 have m:=h.gap x hx (mt (congrArg e) nx) y hy (mt (congrArg e) ny)
 exact ⟨e.injective.ne m.1,fun g=>m.2 ((i x (Or.inl hx) y (Or.inr hy)).mp g)⟩

lemma Joint.glue [Finite V] (h:Joint G b U W)
  (j:Joint H (e b) (e '' U) (f '' W)) (k:f b=e b)
  (i:OnSet G H e U) (m:OnSet G H f W) :
  ∃ g:V≃V,Set.EqOn g e U∧Set.EqOn g f W∧OnSet G H g (U∪W):= by
 let p:=U.piecewise e f
 have l {x} (hx:x∈U):p x=e x:=if_pos hx
 have r {x} (hx:x∈W):p x=f x:= by
  by_cases t:x∈U
  ·rw [l t,h.cross t hx,k]
  exact if_neg t
 have cross {x y} (hx:x∈U) (hy:y∈W) :
   (p x=p y→ x=y)∧(H.Adj (p x) (p y)↔G.Adj x y):= by
  by_cases xb:x=b
  ·subst x
   rw [r h.snd,r hy]
   exact ⟨fun z=>f.injective z,m _ h.snd _ hy⟩
  by_cases yb:y=b
  ·subst y
   rw [l hx,l h.fst]
   exact ⟨fun z=>e.injective z,i _ hx _ h.fst⟩
  have w:=j.gap _ (imageMem e hx) (e.injective.ne xb) _
   (imageMem f hy) (by rw [← k];exact f.injective.ne yb)
  rw [l hx,r hy]
  exact ⟨fun t=>(w.1 t).elim,iff_of_false w.2 (h.gap _ hx xb _ hy yb).2⟩
 have inj:Set.InjOn p (U∪W):= by
  rintro x (a|a) y (b|b) z
  ·rw [l a,l b] at z;exact e.injective z
  ·exact (cross a b).1 z
  ·exact ((cross b a).1 z.symm).symm
  rw [r a,r b] at z;exact f.injective z
 obtain ⟨g,t⟩:=Equiv.Perm.exists_extending_pair (fun x:↥(U∪W)=>(x:V))
  (fun x=>p x) Subtype.val_injective (fun a b m=>Subtype.ext (inj a.2 b.2 m))
 have eq {x} (hx:x∈U∪W):g x=p x:=t ⟨x,hx⟩
 refine ⟨g,fun _ h=>(eq (Or.inl h)).trans (l h),fun _ h=>(eq (Or.inr h)).trans (r h),?_⟩
 intro x hx y hy
 rw [eq hx,eq hy]
 rcases hx with a|a <;> rcases hy with b|b
 ·rw [l a,l b];exact i _ a _ b
 ·exact (cross a b).2
 ·rw [G.adj_comm,H.adj_comm];exact (cross b a).2
 rw [r a,r b];exact m _ a _ b

private def tag (G:SimpleGraph V) (a b:V) (U:Set V):=(Tile.mk G a b U).color

lemma tag_eq (s:a∈U) (t:b∈U):tag G a b U=tag H c d W ↔
  ∃ e:V≃V,e a=c∧e b=d∧e '' U=W∧OnSet G H e U:= by
 simp only [tag,Tile.color_eq,Tile.Matches,Tile.all,
  Set.union_eq_self_of_subset_left (insSub s (oneSub.mpr t))]

lemma tag_rev (G:SimpleGraph V) (a b:V) (U:Set V):(tag G a b U).flip=tag G b a U:=rfl

lemma tags_join [Finite V] {u v w:V}
  (p:a∈U) (q:c∈W) (h:Joint G b U W) (j:Joint H v X Y)
  (l:tag G a b U=tag H u v X) (r:tag G b c W=tag H v w Y) :
  tag G a c (U∪W)=tag H u w (X∪Y):= by
 obtain ⟨e,ea,eb,rfl,i⟩:=(tag_eq p h.fst).mp l
 obtain ⟨f,fb,fc,rfl,m⟩:=(tag_eq h.snd q).mp r
 subst v
 obtain ⟨g,k,n,t⟩:=h.glue j fb i m
 refine (tag_eq (U:=U∪W) (Or.inl p) (Or.inr q)).mpr ⟨g,(k p).trans ea,(n q).trans fc,?_,t⟩
 rw [Set.image_union,Set.image_congr k,Set.image_congr n]
end OMA.SP

namespace OMA.SP
variable {V:Type} {G H:SimpleGraph V} {x y a b c d z u v:V}
 {U W X Y S:Set V} {e f:V≃V} {L M:List (Color V)}

private inductive Chain (G:SimpleGraph V):V→ V→ Set V→ List (Color V)→ Prop where
 | nil (a:V):Chain G a a {a} []
 | cons {a b c:V} {U W:Set V} {L:List (Color V)}
   (i:a∈U) (n:a≠b) (s:Solid G U) (j:Joint G b U W)
   (t:Chain G b c W L):Chain G a c (U∪W) (tag G a b U :: L)

private def mirror (L:List (Color V)):=L.reverse.map Color.flip

lemma mirror_append (L M:List (Color V)):mirror (L ++ M)=mirror M ++ mirror L:= by
 simp [mirror]

lemma mirror_mirror (L:List (Color V)):mirror (mirror L)=L:= by
 simp [mirror,List.map_reverse,List.map_map,Function.comp_def,Color.flip_flip]

private noncomputable def spanLen (L:List (Color V)):ℕ:=(L.map (fun c=>c.size - 1)).sum

lemma span_append (L M:List (Color V)):spanLen (L ++ M)=spanLen L+spanLen M:= by
 simp [spanLen]

lemma span_mirror (L:List (Color V)):spanLen (mirror L)=spanLen L:= by
 simp [spanLen,mirror,List.map_map,Function.comp_def,Color.size_flip]
namespace Chain

lemma first (h:Chain G a b U L):a∈U:= by
 induction h with
 | nil=>exact rfl
 | cons i _ _ _ _ _=>exact Or.inl i

lemma last (h:Chain G a b U L):b∈U:= by
 induction h with
 | nil=>exact rfl
 | cons _ _ _ _ _ ih=>exact Or.inr ih

lemma conn (h:Chain G a b U L):(G.induce U).Connected:= by
 induction h with
 | nil=>exact conn_single _ _
 | cons _ _ s j _ ih =>
  exact unionConn s.1.preconnected ih.preconnected ⟨_,j.fst,j.snd⟩

lemma single (i:a∈U) (k:b∈U) (n:a≠b) (s:Solid G U) :
  Chain G a b U [tag G a b U]:= by
 have j:Joint G b U {b}:=⟨k,rfl,fun _ _ _ _ h m=>(m h).elim⟩
 simpa only [Set.union_eq_self_of_subset_right (oneSub.mpr k)] using
  cons i n s j (nil b)

lemma append (h:Chain G a b U L) (q:Chain G b c W M) (k:Joint G b U W) :
  Chain G a c (U∪W) (L ++ M):= by
 induction h with
 | nil=>simpa [Set.union_eq_self_of_subset_left (oneSub.mpr q.first)] using q
 | @cons a b d X Y l i n s j t ih =>
  have r:Joint G d Y W :=
   ⟨t.last,k.snd,fun x hx=>k.gap x (Or.inr hx)⟩
  have v:Joint G b X (Y∪W):= by
   refine ⟨j.fst,Or.inl j.snd,?_⟩
   rintro x hx nx y (hy|hy) ny
   ·exact j.gap _ hx nx _ hy ny
   have xd:x≠d:=fun f=>nx (j.cross hx (f.symm▸t.last))
   by_cases yd:y=d
   ·exact j.gap x hx nx y (yd.symm▸t.last) ny
   exact k.gap x (Or.inl hx) xd y hy yd
  rw [Set.union_assoc,List.cons_append]
  exact cons i n s v (ih q r)

lemma reverse (h:Chain G a b U L):Chain G b a U (mirror L):= by
 induction h with
 | nil=>exact nil _
 | @cons a b d X Y l i n s j t ih =>
  have v:=ih.append (single j.fst i n.symm s) j.rev
  rw [unionSwap] at v
  simpa only [mirror,List.reverse_cons,List.map_append,List.map_singleton,tag_rev] using v

lemma image (h:Chain G a b U L) (m:OnSet G H e U) :
  Chain H (e a) (e b) (e '' U) L:= by
 induction h with
 | nil=>rw [imgOne];exact nil _
 | @cons a b d X Y l i n s j t ih =>
  have x:=m.mono unionL
  rw [Set.image_union,(tag_eq i j.fst).mpr ⟨e,rfl,rfl,rfl,x⟩]
  exact cons (imageMem _ i) (e.injective.ne n)
   (s.image x) (j.image m) (ih (m.mono unionR))

lemma span [Finite V] (h:Chain G a b U L):spanLen L+1=U.ncard:= by
 induction h with
 | nil=>simp [spanLen]
 | @cons a b d X Y l i n s j t ih =>
  have e:X∩Y={b} :=
   setEq (fun _ k=>j.cross k.1 k.2) (oneSub.mpr ⟨j.fst,j.snd⟩)
  have m:=Set.ncard_union_add_ncard_inter X Y
  rw [e,cardOne] at m
  have q:0< X.ncard:=(cardPos (finSet _)).mpr ⟨a,i⟩
  change X.ncard - 1+spanLen l+1=_
  omega

lemma unique (h:Chain G a b U L) (m:Chain G a b U M):L=M:= by
 induction h generalizing M with
 | nil a =>
  generalize hu:({a}:Set V)=U' at m
  cases m with
  | nil=>rfl
  | cons i n _ j =>
   have g:=hu.symm.subset (Or.inl j.fst)
   exact (n (Eq.symm g)).elim
 | @cons a b d X Y l i n s j t ih =>
  generalize hu:X∪Y=U' at m
  cases m with
  | nil=>exact (n (Eq.symm (hu.subset (Or.inl j.fst)))).elim
  | @cons _ c _ R T r p q w f g =>
   have eq:X=R:=setEq
    (f.no_pass (unionL.trans hu.subset) (s.2 _) p i q)
    (j.no_pass (unionL.trans hu.symm.subset) (w.2 _) i p n)
   subst R
   have bc:b=c:= by
    by_contra ne
    by_cases e:d=b
    ·exact ne (f.cross j.fst (e▸g.last))
    have w:d∉X:=fun h=>e (j.cross h t.last)
    have l:Y⊆X:= by
     have m:c∉Y:=fun o=>ne (j.cross f.fst o).symm
     apply f.no_pass (unionR.trans hu.subset) _ j.fst j.snd ne
     rw [eraseEq m]
     exact t.conn
    exact w (l t.last)
   subst c
   have eq:Y=T:= by
    apply setEq
    ·intro x hx
     rcases hu.subset (Or.inr hx) with u | u
     ·exact (j.cross u hx).symm▸f.snd
     exact u
    ·intro x hx
     rcases hu.symm.subset (Or.inr hx) with u | u
     ·exact (f.cross u hx).symm▸j.snd
     exact u
   subst T
   rw [ih g]
end Chain
end OMA.SP

namespace OMA.SP
variable {V:Type} [Finite V] {G H:SimpleGraph V} {x y a b c d z u v:V}
 {U W X Y S:Set V} {e f:V≃V} {L M:List (Color V)}

lemma Chain.match_tag (h:Chain G a b U L) (m:Chain H x y S L) :
  tag G a b U=tag H x y S:= by
 classical
 induction L generalizing a b U x y S with
 | nil =>
  cases h
  cases m
  apply (tag_eq (Set.mem_singleton _) (Set.mem_singleton _)).mpr
  refine ⟨Equiv.swap a x,Equiv.swap_apply_left _ _,Equiv.swap_apply_left _ _,by simp,?_⟩
  rintro _ rfl _ rfl
  simp
 | cons r l ih =>
  generalize e:r :: l=R at h
  generalize n:r :: l=T at m
  cases h with
  | nil=>contradiction
  | cons i _ _ j t =>
   cases m with
   | nil=>contradiction
   | cons u _ _ g v =>
    obtain ⟨a1,b1⟩:=List.cons.inj e
    obtain ⟨a2,b2⟩:=List.cons.inj n
    rw [← b1] at t
    rw [← b2] at v
    exact tags_join i t.last j g (a1.symm.trans a2) (ih t v)

private structure Strand (G:SimpleGraph V) (a b:V) (U:Set V):Prop where
 left:a∈U
 right:b∈U
 ne:a≠b
 conn:(G.induce U).Connected
 wall:∀ x∈U,x∈Away a b→∀ y,G.Adj x y→ y∈U

omit [Finite V] in
lemma Strand.rev (h:Strand G a b U):Strand G b a U :=
 ⟨h.right,h.left,h.ne.symm,h.conn,fun x i j=>h.wall x i ⟨j.2,j.1⟩⟩

omit [Finite V] in
lemma Strand.step (h:Strand G a b U) (g:Bicon G) (i:x∈U \ {z}) :
  x∈part G (U \ {z}) a∨x∈part G (U \ {z}) b:= by
 by_contra! v
 have k {y} (m:y∈part G (U \ {z}) x):y∈Away a b :=
  ⟨fun f=>v.1 (part_rev (f▸m)),fun f=>v.2 (part_rev (f▸m))⟩
 have ext {y} (p:y∈U) (q:y≠z):y∈part G (U \ {z}) x:= by
  by_contra w
  obtain ⟨r,j,o,t,m,e⟩:=part_exit (g z) (x:=x) (y:=y) i.2 q i w
  exact o ⟨h.wall t (part_sub m).1 (k m) _ e,j⟩
 by_cases r:a=z
 ·exact v.2 (part_rev (ext h.right (r▸h.ne.symm)))
 exact v.1 (part_rev (ext h.left r))

lemma Strand.broken (h:Strand G a b U) (g:Bicon G) (n:¬ Solid G U) :
  ∃ z∈U∩Away a b,b∉part G (U \ {z}) a:= by
 by_contra! l
 apply n
 refine ⟨h.conn,fun z=>?_⟩
 by_cases wz:z∈U
 ·by_cases za:z=a
  ·subst z
   apply connected_of_part (show b∈U \ {a} from ⟨h.right,h.ne.symm⟩)
   intro x i
   exact (h.step g i).resolve_left (fun k=>(part_sub (part_rev k)).2 rfl)
  apply connected_of_part (show a∈U \ {z} from ⟨h.left,Ne.symm za⟩)
  intro x i
  rcases h.step g i with p | p
  ·exact p
  exact part_trans (l z ⟨wz,za,Ne.symm (part_sub (part_rev p)).2⟩) p
 rw [eraseEq wz]
 exact h.conn

lemma Strand.left_half (h:Strand G a b U) (i:z∈U∩Away a b)
  (n:b∉part G (U \ {z}) a):Strand G a z (insert z (part G (U \ {z}) a)):= by
 have aa:a∈U \ {z}:=⟨h.left,i.2.1.symm⟩
 refine ⟨Or.inr (self_part _ aa),Or.inl rfl,i.2.1.symm,?_,?_⟩
 ·obtain ⟨w,j,e⟩:=part_contacts h.conn i.1 h.left i.2.1.symm
  have eq:insert z (part G (U \ {z}) a)={z}∪part G (U \ {z}) a:= by ext;simp
  rw [eq]
  exact Meet.join ⟨_,rfl,w,j,e⟩ (conn_single _ _) (part_conn _ aa)
 intro x hx v y e
 have r:=hx.resolve_left v.2
 have u:=h.wall x (part_sub r).1 ⟨v.1,fun t=>n (t▸r)⟩ y e
 by_cases j:y=z
 ·exact Or.inl j
 exact Or.inr (part_edge r ⟨u,j⟩ e)

lemma Strand.divide (h:Strand G a b U) (g:Bicon G) (i:z∈U∩Away a b)
  (n:b∉part G (U \ {z}) a) :
  ∃ X Y,Strand G a z X∧Strand G z b Y∧U=X∪Y∧Joint G z X Y:= by
 refine ⟨_,_,h.left_half i n,(h.rev.left_half ⟨i.1,i.2.2,i.2.1⟩
  (fun k=>n (part_rev k))).rev,?_,Or.inl rfl,Or.inl rfl,?_⟩
 ·apply setEq
  ·intro x hx
   by_cases e:x=z
   ·exact Or.inl (Or.inl e)
   exact (h.step g ⟨hx,e⟩).imp Or.inr Or.inr
  exact unionSub (insSub i.1 (part_sub.trans diffSub))
   (insSub i.1 (part_sub.trans diffSub))
 intro x hx nx y hy ny
 have t:=hx.resolve_left nx
 have r:=hy.resolve_left ny
 exact ⟨fun e=>n (part_trans (e▸t) (part_rev r)),
  fun e=>n (part_trans (part_edge t (part_sub r) e) (part_rev r))⟩

theorem Strand.chain (h:Strand G a b U) (g:Bicon G) :
  ∃ L,Chain G a b U L:= by
 induction U using WellFounded.induction (measure (fun S:Set V=>S.ncard)).wf generalizing a b with
 | h U ih =>
  by_cases n:Solid G U
  ·exact ⟨_,Chain.single h.left h.right h.ne n⟩
  obtain ⟨z,i,n⟩:=h.broken g n
  obtain ⟨X,Y,u,v,rfl,j⟩:=h.divide g i n
  have x:X ⊂ X∪Y:=⟨unionL,
   fun w=>v.ne (j.cross (w (Or.inr v.right)) v.right).symm⟩
  have y:Y ⊂ X∪Y:=⟨unionR,
   fun w=>u.ne (j.cross u.left (w (Or.inl u.left)))⟩
  obtain ⟨L,l⟩:=ih X (cardLt x) u
  obtain ⟨M,m⟩:=ih Y (cardLt y) v
  exact ⟨_,l.append m j⟩
end OMA.SP

namespace OMA.SP.Frame
open Classical
variable {V:Type} [Fintype V] {A B:Frame V} {k:ℕ}
 {a b c d v x y w:V} {P Q R S T U W X Y:Set V} {e σ:V≃V}
 {L M N O:List (Color V)}

private def slab (A:Frame V) (P:Set V):={A.a,A.b}∪P

private def Read (A:Frame V) (P:Set V) (L:List (Color V)):=Chain A.g A.a A.b (A.slab P) L

omit [Fintype V] in
lemma slab_rev (A:Frame V) (P:Set V):A.flip.slab P=A.slab P:= by
 change ({A.b,A.a}:Set V)∪P={A.a,A.b}∪P
 rw [Set.pair_comm]

omit [Fintype V] in
lemma Read.rev (h:A.Read P L):A.flip.Read P (mirror L):= by
 rw [Read,slab_rev]
 exact Chain.reverse h

lemma Read.copy (h:A.Read P L) (g:B.Read Q L) (p:P⊆A.out) (q:Q⊆B.out) :
  A.Copy P B Q:= by
 obtain ⟨e,a,b,eq,t⟩:=(tag_eq (Chain.first h) (Chain.last h)).mp (Chain.match_tag h g)
 have eq':e '' P=Q:= by
  have f {C:Frame V} {S} (i:S⊆C.out):C.slab S∩C.out=S :=
   setEq (fun _ j=>j.1.resolve_left (fun w=>w.elim j.2.1 j.2.2))
    (fun _ j=>⟨Or.inr j,i j⟩)
  rw [← f p,Set.image_inter e.injective,eq,mapped_out (A:=A) (B:=B) (Or.inl ⟨a,b⟩),f q]
 exact ⟨e,eq',stamp_fits (A:=A) (B:=B) (Q:=Q) ⟨a,b,eq',t⟩⟩

lemma piece_split (A:Frame V) (s:S∈pieces A.g U) (P:Test V) :
  A.total U P=A.total S P+A.total (U \ S) P:= by
 unfold total
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro T _
 by_cases hc:(A.g.induce T).Connected
 ·by_cases ht:T⊆U
  ·obtain ⟨x,hx⟩:=conn_nonempty hc
   by_cases m:x∈S
   ·have i:=(component_in hc ht hx).trans (s.1.step m)
    have d:¬ T⊆U \ S:=fun k=>(k hx).2 m
    simp [occ,ht,i,d]
   have i:T⊆U \ S:=fun y j=>⟨ht j,fun w=>m (s.1.step w (component_in hc ht j hx))⟩
   have d:¬ T⊆S:=fun k=>m (k hx)
   simp [occ,ht,i,d]
  ·have u:¬ T⊆S:=fun h=>ht (h.trans s.1.1)
   have v:¬ T⊆U \ S:=fun h=>ht (h.trans diffSub)
   simp [occ,ht,u,v]
 simp [occ,hc]
end OMA.SP.Frame
namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Finite V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v x y w:V} {P Q R S T U W X Y D:Set V} {e σ:V≃V}

omit [Finite V] in
lemma Chain.nonempty {L:List (Color V)} (h:Chain G a b U L) (n:a≠b):L≠[]:= by
 rintro rfl
 cases h
 exact n rfl

omit [Finite V] in
lemma Card.remaining (m:Card G H v w e):e '' {z | z≠v}={z | z≠w}:= by
 ext z
 obtain ⟨p,rfl⟩:=e.surjective z
 rw [← m.at_v]
 simp
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1 OMA.SP.Frame
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d:V} {k:ℕ}

private def Unforced (G:SimpleGraph V):=∀ v:V,∃ u w,G.Adj v u∧w≠v∧¬ G.Adj v w ∧
  (G.neighborSet w).ncard+1=(G.neighborSet u).ncard

private structure Profile (G:SimpleGraph V):Prop where
 free:¬ HasK4Minor G
 cg:G.Connected
 conn:Bicon G
 loose:Unforced G
 min:∀ x,2≤(G.neighborSet x).ncard
 low:∃ x,(G.neighborSet x).ncard=2

private structure Problem (G H:SimpleGraph V):Prop where
 size:5≤ Fintype.card V
 left:Profile G
 right:Profile H
 deck:SameDeck G H

omit [Fintype V] in
lemma Profile.high (g:Profile G):NearHigh G:= by
 intro x
 obtain ⟨y,z,i,_,_,w⟩:=g.loose x
 have:=g.min z
 exact ⟨y,i,by omega⟩

lemma Profile.net (g:Profile G) (n:3≤(core G).ncard):Net G :=
 ⟨g.free,g.conn,g.cg,n,g.min,g.high⟩

lemma Problem.hV (p:Problem G H):3≤ Fintype.card V:=(show 3≤5 by decide).trans p.size

lemma Problem.symm (p:Problem G H):Problem H G :=
 ⟨p.size,p.right,p.left,SameDeck_reverse p.deck⟩

lemma Problem.couple (p:Problem G H) (n:3≤(core G).ncard):Nonempty (Couple G H) :=
 couple_exists (p.left.net n) (p.right.net (core_size p.deck▸n)) p.hV p.deck

theorem by_problems (h:∀ (V:Type) [Fintype V] (G H:SimpleGraph V),
  Problem G H→ Nonempty (G ≃g H)):H2:= by
 intro V _ n G H f l d i j s t u m b
 have k:3≤ Fintype.card V:= by omega
 have q:=min_transfer k d m
 have g:Profile G:=⟨f,i,s,u,m,b⟩
 obtain ⟨v,hv⟩:=b
 obtain ⟨σ,z⟩:=d
 by_cases r:Unforced H
 ·have w:(H.neighborSet (σ v)).ncard=2:=(deg_eq k σ z v).symm.trans hv
  exact h V G H ⟨n,g,⟨l,j,t,r,q,σ v,w⟩,σ,z⟩
 unfold Unforced at r
 push Not at r
 obtain ⟨x,hx⟩:=r
 obtain ⟨τ,o⟩:=SameDeck_reverse (G:=G) (H:=H) ⟨σ,z⟩
 exact ⟨(PartialTwoTree.theory_degree_forced_iso H G τ o (deg_eq k τ o)
  ⟨x,fun u i w=>hx u w i⟩).some.symm⟩

lemma Profile.not_singletons (g:Profile G) (n:a≠b) (t:Thin G k (Away a b)) :
  2≤ k:= by
 by_contra! u
 have small (x) (i:x∈Away a b):(G.neighborSet x).ncard≤2:= by
  have h:G.neighborSet x⊆{a,b}:= by
   intro y j
   by_contra m
   have o:y∈Away a b:=⟨fun s=>m (Or.inl s),fun s=>m (Or.inr s)⟩
   have l:({x,y}:Set V)⊆part G (Away a b) x :=
    insSub (self_part _ i) (oneSub.mpr (part_edge (self_part _ i) o j))
   have f:=(cardMono l).trans (t.part_le _)
   rw [cardTwo (G.ne_of_adj j)] at f
   omega
  exact (cardMono h).trans_eq (cardTwo n)
 obtain ⟨x,j,h⟩:=g.high a
 have xb:x=b:= by
  by_contra v
  have:=small x ⟨j.ne',v⟩
  omega
 subst x
 obtain ⟨_,y,_,w,o,_⟩:=g.loose a
 have r:y∈Away a b:=⟨w,fun s=>o (s.symm▸j)⟩
 obtain ⟨p,s,f⟩:=((live_of_bicon ⟨G,a,b⟩ g.conn n) _ r).1
 have ne:y≠p:=fun i=>o (i.symm▸f)
 have i:({y,p}:Set V)⊆part G (Away a b) y :=
  insSub (self_part _ r) (oneSub.mpr s)
 have e:=(cardMono i).trans (t.part_le _)
 rw [cardTwo ne] at e
 omega
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d:V} {k:ℕ}

private def Heavy (G:SimpleGraph V) :=
 Net G∧∃ a b P Q,(a,b)∈dirs G∧P∈pieces G (core G)ᶜ∧Boundary G P a b ∧
  Q∈pieces G (Away a b)∧Q=(band G a b)ᶜ ∧
  P⊆inside G a b∧(inside G a b \ P).ncard≤1 ∧
  Strong G a b∧(inside G a b=P→ G.Adj a b) ∧
  2*P.ncard+3≤ Fintype.card V∧Fintype.card V≤2*P.ncard+5 ∧
  (inside G a b).ncard< Q.ncard∧Q.ncard≤ P.ncard+3

private def DoubleBand (G:SimpleGraph V) :=
 Net G∧Slack G 2∧(dirs G).ncard=4∧(core G).ncard≤8 ∧
  ∃ a b c d,(a,b)∈dirs G∧(c,d)∈others G a b ∧
   (core G)ᶜ=inside G a b∪inside G c d ∧
   2*(inside G a b).ncard+3≤ Fintype.card V ∧
   Fintype.card V≤2*(inside G a b).ncard+8

lemma Net.large_side (l:Net G) (s:¬ Slack G 2):Heavy G:= by
 obtain ⟨a,b,m,_,P,h,t,i⟩:=l.heavy s
 obtain ⟨x,hx,o⟩:=spare_core l.many t.ne
 have p:Link G a b:=m.1
 have eq:=p.band_eq l.free l.conn l.many hx o
 let Q:=(band G a b)ᶜ
 have e:Q∈pieces G (Away a b):= by
  unfold Q
  rw [eq,compl_compl]
  exact part_piece _ o
 have r:=to_inside h t
 have j:=cardMono r
 have u:=(p.block l.free l.conn l.many).2
 have n:2+(inside G a b).ncard+Q.ncard=Fintype.card V:= by
  rw [← band_size t.ne,← Nat.card_eq_fintype_card]
  exact Set.ncard_add_ncard_compl _
 refine ⟨l,a,b,P,Q,m,h,t,e,rfl,r,by rw [Set.ncard_sdiff r];omega,
  p.strong l.free l.conn l.many,?_,by omega,i,by omega,by omega⟩
 intro y
 by_contra g
 obtain ⟨Y,q,f,w⟩:=p.alternative l.free l.conn l.many g h t
 obtain ⟨z,hz⟩:=conn_nonempty q.2
 exact disjL.mp w (y▸to_inside q f hz) hz

lemma Net.double_case (l:Net G) (s:Slack G 2) (t:(dirs G).ncard<6) :
  DoubleBand G:= by
 obtain ⟨f,i,a,b,c,d,m,n,g⟩:=l.twins s t
 have count:=Set.ncard_add_ncard_compl (core G)
 rw [Nat.card_eq_fintype_card,g] at count
 have r:=Set.ncard_union_le (inside G a b) (inside G c d)
 obtain ⟨p,q,h⟩:=others_iff.mp n
 have j:Link G a b:=m.1
 refine ⟨l,s,f,i,?_⟩
 rcases le_total (inside G c d).ncard (inside G a b).ncard with v|v
 ·exact ⟨a,b,c,d,m,n,g,(j.block l.free l.conn l.many).2,by omega⟩
 exact ⟨c,d,a,b,⟨p,q⟩,others_iff.mpr ⟨j,m.2,fun k=>h k.rev⟩,
  g.trans (unionSwap _ _),(p.block l.free l.conn l.many).2,by omega⟩

lemma Problem.cyclic (p:Problem G H) (n:3≤(core G).ncard)
  (no:¬ Nonempty (G ≃g H)) :
  Heavy G∨Heavy H∨(DoubleBand G∧DoubleBand H):= by
 obtain ⟨r⟩:=p.couple n
 by_cases s:Slack G 2
 ·by_cases t:Slack H 2
  ·have k:(dirs G).ncard<6:= by
    by_contra! k
    exact no (cyclic_reconstruction r s t k p.deck p.hV)
   exact Or.inr (Or.inr ⟨r.left.double_case s k,r.right.double_case t (by rw [← r.dirs s t];exact k)⟩)
  exact Or.inr (Or.inl (r.right.large_side t))
 exact Or.inl (r.left.large_side s)
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X S:Set V} {e σ:V≃V}

lemma Solid.poles (s:Solid G U) (net:Net G) (i:v∈core G) (n:v∉U) :
  ∃ c d,U∩core G⊆{c,d}:= by
 let X:=part G Uᶜ v
 have h:X∈pieces G Uᶜ:=part_piece G n
 obtain ⟨p,hp,q,hq,m⟩:=exterior_boundary net.free net.conn s h
 have k:=strong_of_solid net.free net.conn m.ne
  (show X∈pieces G (Away p q) from ⟨m.closed,h.2⟩)
  (Solid.close s (solid_all net.cg net.conn) (fun _ f g=>h.1.1 g f) (Set.subset_univ _)
   (fun _ o l _ _ r t=>o (h.1.2 _ t _ l r.symm)))
 refine ⟨p,q,fun w hw=>?_⟩
 by_contra r
 have u:=self_part G (show v∈Uᶜ from n)
 exact h.1.1 (m.closed.step u (k.same_side net.conn m.ne i hw.2 (m.sub u)
  ⟨fun l=>r (Or.inl l),fun l=>r (Or.inr l)⟩)) hw.1

lemma Solid.gate (s:Solid G U) (i:x∈U) (h:x∈inside G a b)
  (j:y∈U) (n:y∉band G a b):a∈U:= by
 have k:x∈U \ {b}:=⟨i,(inside_sub h).2⟩
 have l:y∈U \ {b}:=⟨j,fun f=>n (Or.inl (Or.inr f))⟩
 obtain ⟨r,hr,t,ht,f,g⟩:=part_cross (s.2 b) k l h (fun p=>n (Or.inr p))
 have u:=(inside_closed.boundary hr f g).resolve_right ht.2
 exact u▸ht.1

lemma Solid.gates (s:Solid G U) (i:x∈U) (h:x∈inside G a b)
  (j:y∈U) (n:y∉band G a b):a∈U∧b∈U:= by
 exact ⟨s.gate i h j n,s.gate i (a:=b) (b:=a) (by rw [inside_flip];exact h)
  j (by rw [band_flip];exact n)⟩

omit [Fintype V] in
lemma pair_mem {a b c d:V} (p:a≠b) (u:a∈({c,d}:Set V))
  (v:b∈({c,d}:Set V)):SamePair a b c d:= by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u v
 unfold SamePair
 grind

lemma Solid.enclosed (s:Solid G U) (net:Net G) (i:v∈core G) (n:v∉U)
  (r:x∈U) (l:Link G a b) (h:x∈inside G a b):U⊆band G a b:= by
 intro y j
 by_contra k
 obtain ⟨c,d,p⟩:=s.poles net i n
 obtain ⟨ha,hb⟩:=s.gates r h j k
 have t:=pair_mem l.2.2.1 (p ⟨ha,l.1⟩) (p ⟨hb,l.2.1⟩)
 have z:U∩core G⊆{a,b}:= by
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact p
  rw [Set.pair_comm];exact p
 obtain ⟨w,u,f,m⟩:=in_some_inside net.free net.conn
  (show y∉core G from fun i=>k (Or.inl (z ⟨j,i⟩)))
 have q:x∉band G w u:= by
  rintro ((d|d)|g)
  ·exact h.1 (d.symm▸f.1)
  ·exact h.1 ((show x=u from d).symm▸f.2.1)
  exact k (Or.inr ((show SamePair w u a b from inside_unique g h).eq_inside G▸m))
 obtain ⟨hw,hu⟩:=s.gates j m r q
 exact k (Or.inr ((pair_mem f.2.2.1 (z ⟨hw,f.1⟩) (z ⟨hu,f.2.1⟩)).eq_inside G▸m))

lemma Solid.lodged (s:Solid G U) (net:Net G) (i:v∈core G) (n:v∉U)
  (big:3≤ U.ncard):∃ a b,Link G a b∧U⊆band G a b:= by
 by_cases q:U⊆core G
 ·obtain ⟨a,b,t⟩:=s.poles net i n
  have f:U⊆({a,b}:Set V):=fun _ j=>t ⟨j,q j⟩
  have g:=cardMono f
  have k:({a,b}:Set V).ncard≤2:=erased_size (a,b)
  omega
 obtain ⟨x,h,u⟩:=notSub.mp q
 obtain ⟨a,b,l,k⟩:=in_some_inside net.free net.conn u
 exact ⟨a,b,l,s.enclosed net i n h l k⟩
end OMA.SP

namespace OMA.SP
variable {V:Type} {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X S T:Set V} {e σ:V≃V}

private def snip (G:SimpleGraph V) (a b:V):SimpleGraph V where
 Adj x y:=G.Adj x y∧¬ SamePair x y a b
 symm:=⟨fun _ _ h=>⟨h.1.symm,fun t=>h.2 t.rev.swap.rev⟩⟩
 loopless:=⟨fun _ h=>h.1.ne rfl⟩

lemma snip_rev:snip G a b=snip G b a:= by
 ext x y
 exact and_congr_right (fun _=>not_congr ⟨SamePair.swap,SamePair.swap⟩)

lemma snip_edge (i:y∈Away a b):(snip G a b).Adj x y↔G.Adj x y :=
 ⟨And.left,fun g=>⟨g,fun h=>h.elim (fun j=>i.2 j.2) (fun j=>i.1 j.2)⟩⟩

lemma snip_on (s:S⊆Away a b):OnSet G (snip G a b) (Equiv.refl V) S :=
 fun _ _ _ j=>snip_edge (s j)

lemma snip_conn (s:S⊆Away a b) :
  ((snip G a b).induce S).Connected↔(G.induce S).Connected:= by
 have j:=(snip_on (G:=G) s).iso.some.connected_iff
 rw [show (Equiv.refl V) '' S=S from Set.image_id _] at j
 exact j.symm

lemma snip_matches (h:OnSet G H e S) (i:e a=c) (j:e b=d) :
  OnSet (snip G a b) (snip H c d) e S:= by
 subst c d
 intro x hx y hy
 exact and_congr (h x hx y hy) (not_congr (show SamePair (e x) (e y) (e a) (e b) ↔
  SamePair x y a b by simp [SamePair]))

lemma snip_path (p:Through G a b S) (m:S⊆U) (i:a∈U) (j:b∈U) :
  b∈part (snip G a b) U a:= by
 obtain ⟨x,hx,u⟩:=p.2.2.1
 obtain ⟨y,hy,w⟩:=p.2.2.2
 exact part_edge (part_trans
  (part_edge (self_part _ i) (m hx) ((snip_edge (p.1 hx)).mpr u))
  (component_in ((snip_conn p.1).mpr p.2.1) m hx hy)) j ((snip_edge (p.1 hy)).mpr w).symm
variable [Fintype V]

lemma snip_connect (p:(G.induce U).Connected)
  (q:a∈U→ b∈U→ b∈part (snip G a b) U a) :
  ((snip G a b).induce U).Connected:= by
 obtain ⟨x,hx⟩:=conn_nonempty p
 apply connected_of_part hx
 intro y hy
 by_contra n
 obtain ⟨z,hz,t,ht,k,g⟩:=part_cross p hx hy
  (self_part (snip G a b) hx) n
 have j:SamePair z t a b:= by by_contra f;exact k (part_edge hz ht ⟨g,f⟩)
 rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·exact k (part_trans hz (q (part_sub hz) ht))
 exact k (part_trans hz (part_rev (q ht (part_sub hz))))
end OMA.SP

namespace OMA.SP
variable {V:Type} {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X S T:Set V} {e σ:V≃V} {L M N:List (Color V)}

private def hinges (G:SimpleGraph V) (a b:V) (U:Set V) :=
 {v∈U | b∉part G (U \ {v}) a}

lemma hinges_start (G:SimpleGraph V) (b:V) (ha:a∈U):a∈hinges G a b U :=
 ⟨ha,fun i=>(part_sub (part_rev i)).2 rfl⟩

lemma Joint.pass (j:Joint G b U W) (ha:a∈U) (n:a≠b)
  (hc:c∈W) (p:c∈part G ((U∪W) \ {v}) a):c∈part G (W \ {v}) b:= by
 obtain ⟨R,r,q,i,k⟩:=p
 have t:=(r k).2
 have cn:c∈W \ {v}:=⟨hc,t⟩
 have w:a∉part G (W \ {v}) c:=fun u=>n (j.cross ha (part_sub u).1)
 obtain ⟨x,hx,o,y,hy,g⟩:=part_exit q k i cn w
 have f:x∉W:=fun m=>o ⟨m,(r hx).2⟩
 have xb:x≠b:=fun u=>f (u.symm▸j.snd)
 have yb:y=b:= by
  by_contra h
  exact (j.gap x ((r hx).1.resolve_right f) xb _ (part_sub hy).1 h).2 g.symm
 exact part_rev (yb▸hy)

lemma Joint.hinges (j:Joint G b U W) (ha:a∈U) (n:a≠b) (hc:c∈W)
  (s:Solid G U) (w:(G.induce W).Connected) :
  SP.hinges G a c (U∪W)=insert a (SP.hinges G b c W):= by
 ext v
 constructor
 ·rintro ⟨i,o⟩
  by_cases t:v=a
  ·exact Or.inl t
  have h:v∈W:= by
   by_contra u
   have m:b≠v:=fun e=>u (e▸j.snd)
   exact o (part_trans
    ⟨_,Set.sdiff_subset_sdiff unionL subRefl,s.2 v,⟨ha,Ne.symm t⟩,j.fst,m⟩
    ⟨_,Set.subset_sdiff_singleton unionR u,w,j.snd,hc⟩)
  refine Or.inr ⟨h,fun e=>o (part_trans ?_ (part_mono _ _
   (Set.sdiff_subset_sdiff unionR subRefl) e))⟩
  exact ⟨_,Set.sdiff_subset_sdiff unionL subRefl,s.2 v,⟨ha,Ne.symm t⟩,
   j.fst,(part_sub (part_rev e)).2⟩
 rintro (rfl|⟨i,k⟩)
 ·exact hinges_start G c (Or.inl ha)
 exact ⟨Or.inr i,fun m=>k (j.pass ha n hc m)⟩
variable [Fintype V]

lemma Chain.count_hinges (h:Chain G a b U L):(hinges G a b U).ncard=L.length+1:= by
 induction h with
 | nil a =>
  have eq:hinges G a a {a}={a}:=setEq (fun _ i=>i.1)
   (oneSub.mpr (hinges_start G _ rfl))
  rw [eq,cardOne];rfl
 | cons i n s j t ih =>
  rw [j.hinges i n t.last s t.conn,Set.ncard_insert_of_notMem
   (fun k=>n (j.cross i k.1)),ih,List.length_cons]
end OMA.SP

namespace OMA.SP
variable {V:Type} {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X Y S T:Set V} {e σ:V≃V} {L M N:List (Color V)}

lemma Joint.group (i:Joint G b U (W∪X)) (j:Joint G c W X) (p:b∈W) :
  Joint G c (U∪W) X:= by
 refine ⟨Or.inr j.fst,j.snd,?_⟩
 rintro x (hx|hx) nx y hy ny
 ·by_cases xb:x=b
  ·exact j.gap x (xb.symm▸p) nx y hy ny
  exact i.gap x hx xb y (Or.inr hy) (fun k=>ny (k.trans (j.cross p (k▸hy))))
 exact j.gap x hx nx y hy ny

lemma Joint.extend (i:Joint G b U W) (j:Joint G c (U∪W) X) (p:c∈W) :
  Joint G b U (W∪X):= by
 have h:=j.rev
 rw [unionSwap U W] at h
 rw [unionSwap W X]
 exact (h.group i.rev p).rev

lemma Joint.glance (j:Joint G b U W) (i:X⊆U) (p:b∈X):Joint G b X W :=
 ⟨p,j.snd,fun _ k=>j.gap _ (i k)⟩
namespace Chain

lemma diff (h:Chain G a b U L) (f:L≠[]):a≠b:= by
 cases h with
 | nil=>contradiction
 | cons i n _ j t=>exact fun e=>n (j.cross i (e.symm▸t.last))

lemma cut (h:Chain G a b U (L ++ M)) :
  ∃ c X Y,Chain G a c X L∧Chain G c b Y M∧Joint G c X Y∧U=X∪Y:= by
 induction L generalizing a b U with
 | nil =>
  refine ⟨a,{a},U,nil a,h,⟨rfl,h.first,fun _ hx nx=>(nx hx).elim⟩,?_⟩
  exact (Set.union_eq_self_of_subset_left (oneSub.mpr h.first)).symm
 | cons s L ih =>
  simp only [List.cons_append] at h
  generalize hU:U=D at h
  cases h with
  | @cons _ c _ X Y l i n t j k =>
   obtain ⟨p,R,T,m,g,w,r⟩:=ih k
   subst Y
   exact ⟨p,X∪R,T,cons i n t (j.rev.glance unionL m.first).rev m,
    g,j.group w m.first,by rw [Set.union_assoc]⟩

lemma terminal (h:Chain G a b U L) (f:L≠[]) :
  (G.induce (U \ {b})).Connected:= by
 induction h with
 | nil=>contradiction
 | @cons a x b X Y l i n t j k ih =>
  by_cases r:l=[]
  ·subst l
   cases k
   rw [Set.union_eq_self_of_subset_right (oneSub.mpr j.fst)]
   exact t.2 _
  have p:=k.diff r
  have u:b∉X:=fun z=>p (j.cross z k.last).symm
  rw [Set.union_sdiff_distrib,eraseEq u]
  exact unionConn t.1.preconnected (ih r).preconnected
   ⟨_,j.fst,j.snd,p⟩

lemma least [Finite V] (h:Chain G a b U L):L.length≤ spanLen L:= by
 induction h with
 | nil=>exact Nat.zero_le _
 | @cons a x b X Y l i n t j k ih =>
  have e:=cardMono (insSub i (oneSub.mpr j.fst))
  rw [cardTwo n] at e
  change l.length+1≤ X.ncard - 1+spanLen l
  omega
end Chain

private inductive Lead (G:SimpleGraph V):V→ Set V→ List (Color V)→ Prop where
 | nil {a b:V} {U:Set V} (k:(G.induce U).Connected) (p:a∈U)
   (q:b∈U) (n:b≠a):Lead G a U []
 | cons {a b:V} {U W:Set V} {L:List (Color V)}
   (p:a∈U) (n:a≠b) (s:Solid G U) (j:Joint G b U W)
   (q:Lead G b W L):Lead G a (U∪W) (tag G a b U :: L)

lemma Chain.lead (h:Chain G a b U L) (j:Joint G b U W)
  (m:(G.induce W).Connected) (p:x∈W) (n:x≠b):Lead G a (U∪W) L:= by
 induction h with
 | nil =>
  rw [Set.union_eq_self_of_subset_left (oneSub.mpr j.snd)]
  exact .nil m j.snd p n
 | cons i f s k t ih =>
  rw [Set.union_assoc]
  exact .cons i f s (k.extend j t.last) (ih (j.glance unionR t.last) n)
namespace Lead

lemma rest (h:Lead G a U L):(G.induce U).Connected∧∃ y∈U,y≠a:= by
 induction h with
 | nil k _ q n=>exact ⟨k,_,q,n⟩
 | cons _ n s j _ ih=>exact ⟨unionConn
   s.1.preconnected ih.1.preconnected ⟨_,j.fst,j.snd⟩,_,Or.inl j.fst,n.symm⟩

lemma image (h:Lead G a U L) (m:OnSet G H e U):Lead H (e a) (e '' U) L:= by
 induction h with
 | nil k p q n =>
  exact .nil (m.iso.some.connected_iff.mp k) (imageMem _ p)
   (imageMem _ q) (e.injective.ne n)
 | cons p n s j _ ih =>
  have t:=m.mono unionL
  rw [Set.image_union,(tag_eq p j.fst).mpr ⟨e,rfl,rfl,rfl,t⟩]
  exact .cons (imageMem _ p) (e.injective.ne n) (s.image t) (j.image m)
   (ih (m.mono unionR))

lemma unique (h:Lead G a U L) (k:Lead G a U M) (f:L.length=M.length):L=M:= by
 induction h generalizing M with
 | nil=>exact (List.eq_nil_of_length_eq_zero f.symm).symm
 | @cons a b X Y R i n s j t ih =>
  generalize e:X∪Y=Z at k
  cases k with
  | nil=>simp at f
  | @cons _ c S T Q p r u l g =>
   have eq:X=S:=setEq
    (l.no_pass (unionL.trans e.subset) (s.2 _) p i r)
    (j.no_pass (unionL.trans e.symm.subset) (u.2 _) i p n)
   subst S
   have bc:b=c:= by
    by_contra m
    obtain ⟨w,d,hd,nd⟩:=t.rest
    have x:c∉Y:=fun q=>m (j.cross l.fst q).symm
    have v:=l.no_pass (x:=b) (S:=Y) (unionR.trans e.subset)
    rw [eraseEq x] at v
    exact nd (j.cross (v w j.fst j.snd m hd) hd)
   subst c
   have eq:Y=T:= by
    apply setEq
    ·intro x hx
     rcases e.subset (Or.inr hx) with v|v
     ·exact (j.cross v hx).symm▸l.snd
     exact v
    intro x hx
    rcases e.symm.subset (Or.inr hx) with v|v
    ·exact (l.cross v hx).symm▸j.snd
    exact v
   subst T
   rw [ih g (Nat.succ.inj f)]
end Lead
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X Y S T:Set V} {e σ:V≃V} {L M N P Q:List (Color V)} {u w:Color V}

private def Printed (L:List (Color V)):=∃ G:SimpleGraph V,∃ a b X,Chain G a b X L

private def Truncated (L:List (Color V)) (u:Color V) :=
 ∃ G:SimpleGraph V,∃ a b X,Chain G a b X L∧a≠b∧tag G a a (X \ {b})=u

private def Reads (u:Color V) (L:List (Color V)) :=
 ∃ G:SimpleGraph V,∃ a X,a∈X∧Lead G a X L∧tag G a a X=u

private def Seen (L:List (Color V)) (u:Color V) :=
 2≤ u.size∧u.size+2≤ spanLen L∧∃ P Q,L=P ++ Q∧Truncated P u

omit [Fintype V] in
lemma Printed.cut (h:Printed (L ++ M)):Printed L∧Printed M:= by
 obtain ⟨G,a,b,X,k⟩:=h
 obtain ⟨c,U,W,p,q,_,_⟩:=k.cut
 exact ⟨⟨_,_,_,_,p⟩,_,_,_,_,q⟩

omit [Fintype V] in
lemma Printed.rev (h:Printed L):Printed (mirror L):= by
 obtain ⟨G,a,b,X,k⟩:=h
 exact ⟨_,_,_,_,k.reverse⟩

lemma Printed.least (h:Printed L):L.length≤ spanLen L:= by
 obtain ⟨G,a,b,X,k⟩:=h
 exact k.least

lemma Truncated.size (h:Truncated L u):u.size=spanLen L:= by
 obtain ⟨G,a,b,X,k,_,rfl⟩:=h
 change (X \ {b}).ncard=spanLen L
 exact Nat.add_right_cancel ((cardErase k.last (finSet _)).trans k.span.symm)

lemma Truncated.agree (h:Truncated L u) (m:Truncated L w):u=w:= by
 obtain ⟨G,a,b,X,k,n,rfl⟩:=h
 obtain ⟨H,c,d,Y,l,_,rfl⟩:=m
 obtain ⟨e,rfl,rfl,rfl,t⟩:=(tag_eq k.first k.last).mp (k.match_tag l)
 exact (tag_eq (U:=X \ {b}) ⟨k.first,n⟩ ⟨k.first,n⟩).mpr
  ⟨e,rfl,rfl,by rw [imgDiff e.injective,imgOne],t.mono diffSub⟩

omit [Fintype V] in
lemma Reads.same (p:Reads u L) (q:Reads u M) (e:L.length=M.length):L=M:= by
 obtain ⟨G,a,X,i,l,rfl⟩:=p
 obtain ⟨H,c,Y,j,m,t⟩:=q
 obtain ⟨f,rfl,_,rfl,h⟩:=(tag_eq i i).mp t.symm
 exact (l.image h).unique m e

omit [Fintype V] in
lemma Truncated.before (h:Truncated (L ++ M) u) (n:spanLen M≠0) :
  ∃ (G:SimpleGraph V) (a b c:V) (X Y:Set V),Chain G a b X L∧Chain G b c Y M ∧
  Joint G b X (Y \ {c})∧tag G a a (X∪(Y \ {c}))=u:= by
 obtain ⟨G,a,c,S,k,_,rfl⟩:=h
 obtain ⟨b,X,Y,p,q,j,rfl⟩:=k.cut
 have i:=q.diff (fun e=>n (by rw [e];rfl))
 have f:c∉X:=fun t=>i (j.cross t q.last).symm
 exact ⟨_,_,_,_,_,_,p,q,(j.rev.glance diffSub ⟨j.snd,i⟩).rev,
  by rw [Set.union_sdiff_distrib,eraseEq f]⟩

lemma Truncated.read (h:Truncated (L ++ M) u) (n:2≤ spanLen M):Reads u L:= by
 obtain ⟨G,a,b,c,X,Y,k,l,j,rfl⟩:=h.before (by omega)
 have q:¬ Y \ {c}⊆({b}:Set V):= by
  intro u
  have m:=cardMono u
  rw [cardOne] at m
  have:=cardErase l.last (finSet _)
  have:=l.span
  omega
 obtain ⟨v,hv,r⟩:=notSub.mp q
 have f:M≠[]:=fun w=>by subst M;change 2≤0 at n;omega
 exact ⟨_,_,_,Or.inl k.first,k.lead j (l.terminal f) hv r,rfl⟩

lemma Seen.read (h:Seen (L ++ M) u) (p:spanLen L+2≤ u.size):Reads u L:= by
 obtain ⟨_,_,X,Y,j,t⟩:=h
 have r:=t.size
 rcases List.append_eq_append_iff.mp j with ⟨S,rfl,_⟩|⟨S,rfl,_⟩
 ·rw [span_append] at r
  exact t.read (by omega)
 rw [span_append] at p
 omega
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X Y S T:Set V} {e σ:V≃V} {L M N P Q R:List (Color V)} {u w:Color V}

lemma Printed.blank (h:Printed L) (i:spanLen L=0):L=[] :=
 List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h.least.trans_eq i))

lemma Printed.look (k:Printed (L ++ M)) (l:2≤ spanLen L) (m:2≤ spanLen M) :
  ∃ u,Seen (L ++ M) u∧u.size=spanLen L:= by
 obtain ⟨G,a,b,U,p⟩:=k.cut.1
 have t:Truncated L (tag G a a (U \ {b})) :=
  ⟨_,_,_,_,p,p.diff (by rintro rfl;change 2≤0 at l;omega),rfl⟩
 rw [← t.size] at l
 exact ⟨_,⟨l,by rw [span_append,t.size];omega,L,M,rfl,t⟩,t.size⟩
end OMA.SP

namespace OMA.SP
variable {V:Type} {L M N P Q R:List (Color V)} {u w f g r:Color V}

lemma mirror_len (L:List (Color V)):(mirror L).length=L.length:= by simp [mirror]

lemma mirror_inj (h:mirror L=mirror M):L=M:= by
 simpa only [mirror_mirror] using congrArg mirror h

private def Echo (f:Color V) (L:List (Color V)) (g:Color V) (M:List (Color V)) :=
 ∀ u,Seen L u→(f=g∧Seen M u)∨(f=g.flip∧Seen (mirror M) u)
variable [Fintype V]
end OMA.SP

namespace OMA.SP
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X Y S T:Set V} {e σ:V≃V} {L M N:List (Color V)} {u w:Color V}

omit [Fintype V] in
lemma Chain.at_joint (p:Chain G a b X L) (j:Joint G b X Y) (ab:a≠b) :
  part G ((X∪Y) \ {b}) a=X \ {b}:= by
 have f:L≠[]:= by intro t;subst L;cases p;contradiction
 have t:a∈X \ {b}:=⟨p.first,ab⟩
 refine setEq ?_ (component_in (p.terminal f)
  (Set.sdiff_subset_sdiff unionL subRefl) t)
 have r:ClosedIn G ((X∪Y) \ {b}) (X \ {b}):= by
  refine ⟨Set.sdiff_subset_sdiff unionL subRefl,?_⟩
  intro x i y k h
  exact ⟨k.1.resolve_right (fun m=>(j.gap _ i.1 i.2 _ m k.2).2 h),k.2⟩
 exact r.step t

private def hem (G:SimpleGraph V) (a b v:V) :=
 part (snip G a b) ((inside G a b)ᶜ \ {v}) a

private def Strip (G:SimpleGraph V) (a b:V) (L:List (Color V)) :=
 Chain (snip G a b) a b (inside G a b)ᶜ L

private def Display (G:SimpleGraph V) (a b v:V) (u:Color V) :=
 v∈core G∧v∉band G a b∧2≤(hem G a b v).ncard ∧
  2≤(hem G b a v).ncard∧tag (snip G a b) a a (hem G a b v)=u

lemma Strip.rev (p:Strip G a b L):Strip G b a (mirror L):= by
 rw [Strip,snip_rev,inside_flip]
 exact Chain.reverse p

lemma hem_count (p:Chain (snip G a b) a v X L) (j:Joint (snip G a b) v X Y)
  (r:(inside G a b)ᶜ=X∪Y) (n:a≠v) :
  hem G a b v=X \ {v}∧(hem G a b v).ncard=spanLen L:= by
 rw [hem,r,p.at_joint j n]
 exact ⟨rfl,Nat.add_right_cancel
  ((cardErase p.last (finSet _)).trans p.span.symm)⟩

lemma hem_both (p:Chain (snip G a b) a v X L) (q:Chain (snip G a b) v b Y M)
  (j:Joint (snip G a b) v X Y) (r:(inside G a b)ᶜ=X∪Y) (n:v∈Away a b) :
  hem G a b v=X \ {v}∧(hem G a b v).ncard=spanLen L ∧
  (hem G b a v).ncard=spanLen M:= by
 obtain ⟨f,h⟩:=hem_count p j r n.1.symm
 have w:Chain (snip G b a) b v Y (mirror M):= by rw [snip_rev];exact q.reverse
 have g:=(hem_count w (X:=Y) (Y:=X) (by rw [snip_rev];exact j.rev)
  (by rw [inside_flip,r,unionSwap]) n.2.symm).2
 exact ⟨f,h,g.trans (span_mirror _)⟩
end OMA.SP

namespace OMA.SP
open OMA.S_mse_23945_c2
variable {V:Type} [Fintype V] {G H:SimpleGraph V} {a b c d x y z v:V}
 {U W X Y S T:Set V} {e σ:V≃V} {L M N:List (Color V)} {u w:Color V}

lemma hem_start (i:v∉band G a b):a∈hem G a b v :=
 self_part _ ⟨(pair_not_in inside_sub).1,fun p=>i (Or.inl (Or.inl (Eq.symm p)))⟩

lemma hem_exit (i:v∉band G a b) (h:2≤(hem G a b v).ncard) :
  ∃ x∉band G a b,x≠v∧G.Adj a x:= by
 have j:=hem_start i
 have f:¬ hem G a b v⊆({a}:Set V):= by
  intro r
  have t:=cardMono r
  rw [cardOne] at t
  omega
 have c:((snip G a b).induce (hem G a b v)).Connected:=part_conn _ (part_sub j)
 obtain ⟨x,hx,n,_,_,rfl,g⟩:=conn_extend (conn_single _ _)
  c (oneSub.mpr j) f
 refine ⟨x,?_,(part_sub hx).2,g.1.symm⟩
 rintro ((m|m)|m)
 ·exact n m
 ·exact g.2 (Or.inr ⟨m,rfl⟩)
 exact (part_sub hx).1 m

lemma exits_mark (m:Card G H v z e) (i:v∉band G a b) (h:2≤(hem G a b v).ncard)
  (s:e '' band G a b=band H c d):e a∈({c,d}:Set V):= by
 obtain ⟨x,n,w,g⟩:=hem_exit i h
 have q:e x∉band H c d:= by rw [← s];simpa using n
 have l:=s.subset (imageMem e
  (show a∈band G a b from Or.inl (Or.inl rfl)))
 rcases l with l | l
 ·exact l
 have r:e x∈Away c d:=⟨fun k=>q (Or.inl (Or.inl k)),fun k=>q (Or.inl (Or.inr k))⟩
 exact (q (Or.inr (inside_closed.2 _ l _ r
  ((m.edges a (fun k=>i (Or.inl (Or.inl (Eq.symm k)))) x w).mpr g)))).elim

lemma inside_of_band (s:e '' band G a b=band H c d) (i:e a=c) (j:e b=d) :
  e '' inside G a b=inside H c d:= by
 have t (K:SimpleGraph V) (p q:V):inside K p q=band K p q∩Away p q :=
  setEq (fun _ h=>⟨Or.inr h,inside_sub h⟩)
   (fun _ h=>h.1.resolve_left (fun k=>k.elim h.2.1 h.2.2))
 rw [t,t H,Set.image_inter e.injective,s,away_image,i,j]

lemma hem_image (m:Card G H v z e) (s:e '' band G a b=band H c d)
  (i:e a=c) (j:e b=d) :
  e '' hem G a b v=hem H c d z:= by
 have t:=snip_matches m.edges i j
 have inc:(inside G a b)ᶜ \ {v}⊆{x | x≠v}:=fun _ h=>h.2
 rw [hem,hem,part_image (t.mono inc),imgDiff e.injective,
  Equiv.image_compl,inside_of_band s i j,imgOne,m.at_v,i]

private def imprint (G:SimpleGraph V) (a b:V):=tag G a b (band G a b)

lemma imprint_rev:imprint G b a=(imprint G a b).flip:= by
 rw [imprint,band_flip];rfl

lemma Display.across (r:Display G a b v u)
  (m:Card G H v z e) (s:e '' band G a b=band H c d)
  (i:e a=c) (j:e b=d):imprint G a b=imprint H c d∧Display H c d z u:= by
 obtain ⟨k,n,x,y,t⟩:=r
 have bnd:band G a b⊆{w | w≠v}:=fun _ h f=>n (f▸h)
 have f:=hem_image m s i j
 have g:=hem_image m (a:=b) (b:=a) (by rw [band_flip,band_flip (G:=H)];exact s) j i
 have p:z∈core H:=m.at_v▸(core_match m.edges).mp k
 have q:z∉band H c d:= by rw [← s,← m.at_v];simpa using n
 refine ⟨(tag_eq (U:=band G a b) (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))).mpr
  ⟨_,i,j,s,m.edges.mono bnd⟩,p,q,?_,?_,?_⟩
 ·rwa [← f,cardImg _ e.injective]
 ·rwa [← g,cardImg _ e.injective]
 rw [← t]
 exact ((tag_eq (hem_start n) (hem_start n)).mpr
  ⟨_,i,i,f,(snip_matches m.edges i j).mono (fun _ h=>(part_sub h).2)⟩).symm
end OMA.SP

namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U X Y:Set V} {e f σ:V≃V}
open Classical

omit [Fintype V] in
lemma stamp_of (a:e A.a=B.a) (b:e A.b=B.b) (eq:e '' P=Q)
  (g:B.g.Adj B.a B.b↔A.g.Adj A.a A.b) (t:A.Fits B e P) :
  (A.stamp P).Matches (B.stamp Q) e:= by
 refine ⟨a,b,eq,?_⟩
 have l:∀ x∈({A.a,A.b}:Set V),∀ y∈{A.a,A.b}∪P,
   B.g.Adj (e x) (e y)↔A.g.Adj x y:= by
  rintro x (rfl|rfl) y ((rfl|rfl)|h)
  ·simp
  ·rw [a,b];exact g
  ·rw [a];exact t.left _ h
  ·rw [b,a,B.g.adj_comm,A.g.adj_comm];exact g
  ·simp
  rw [b];exact t.right _ h
 rintro x (i|i) y j
 ·exact l _ i _ j
 rcases j with j|j
 ·exact (B.g.adj_comm _ _).trans ((l _ j _ (Or.inr i)).trans (A.g.adj_comm _ _))
 exact t.edges _ i _ j
end OMA.SP.Frame
namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} {A B:Frame V} {G H:SimpleGraph V} {S T U P Q:Set V}
 {a b d x y z v w:V} {c r u t p q m h:Color V} {e:V≃V} {k:ℕ} {j:Bool}

lemma extend_point (e:V≃V) (a b:V) (f:a∉S) (g:b∉e '' S) :
  ∃ d:V≃V,d a=b∧Set.EqOn d e S:= by
 classical
 exact ⟨e.trans (Equiv.swap (e a) b),Equiv.swap_apply_left _ _,
  fun x i=>Equiv.swap_apply_of_ne_of_ne (e.injective.ne (fun j=>f (j▸i)))
   (fun j=>g ⟨_,i,j⟩)⟩

lemma extend_two (e:V≃V) (l:S⊆A.out) (g:e '' S⊆B.out)
  (a:A.a≠A.b) (b:B.a≠B.b) :
  ∃ d:V≃V,d A.a=B.a∧d A.b=B.b∧Set.EqOn d e S:= by
 obtain ⟨f,u,v⟩:=extend_point e A.a B.a (fun i=>(l i).1 rfl) (fun i=>(g i).1 rfl)
 have q:B.b∉f '' insert A.a S:= by
  rw [Set.image_insert_eq,u,Set.image_congr v]
  exact fun i=>i.elim b.symm (fun h=>(g h).2 rfl)
 obtain ⟨d,m,n⟩:=extend_point f A.b B.b (fun i=>i.elim a.symm (fun h=>(l h).2 rfl)) q
 exact ⟨_,(n (Set.mem_insert _ _)).trans u,m,fun _ i=>(n (Or.inr i)).trans (v i)⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
open OMA.S_mse_23945_c2

lemma conn_neighbor (p:(G.induce P).Connected) (i:v∈P) (s:2≤ P.ncard) :
  ∃ x∈P,G.Adj v x:= by
 have t:=cardErase i (finSet _)
 obtain ⟨z,j,l⟩:=(cardPos (finSet (P \ {v}))).mp (by omega)
 obtain ⟨w,rfl,x,h,_,g⟩:=part_cross p i j (Set.mem_singleton v) l
 exact ⟨x,h,g⟩

lemma edge_pair_of_conn (p:(G.induce P).Connected) (i:x∈P) (j:y∈P)
  (s:P.ncard=2) (n:x≠y):P={x,y}∧G.Adj x y:= by
 have l:P={x,y}:=(eqOfCard
  (insSub i (oneSub.mpr j))
  (s.trans (cardTwo n).symm).le).symm
 obtain ⟨z,u,g⟩:=conn_neighbor p i s.ge
 rw [l] at u
 exact ⟨l,(show z=y from u.resolve_left g.ne')▸g⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}

omit [Fintype V] in
lemma Chain.single_solid (h:Chain G a b S [r]):Solid G S:= by
 generalize d:[r]=L at h
 cases h with
 | nil=>contradiction
 | cons i _ t j h =>
  have e:=(List.cons.inj d).2
  rw [← e] at h
  cases h
  rw [Set.union_eq_self_of_subset_right (oneSub.mpr j.fst)]
  exact t

omit [Fintype V] in
lemma Chain.length_one (h:Chain G a b S L) (n:L.length=1):Solid G S:= by
 obtain ⟨r,rfl⟩:=List.length_eq_one_iff.mp n
 exact h.single_solid

lemma Chain.first_big (h:Chain G a b S (L ++ M)) (n:L.length=1)
  (i:G.Adj a x) (j:G.Adj a y) (p:x∈S) (q:y∈S) (v:x≠y) :
  2≤ spanLen L:= by
 obtain ⟨z,U,W,u,_,w,rfl⟩:=h.cut
 have az:=u.diff (by rintro rfl;simp at n)
 have sub {x} (f:G.Adj a x) (g:x∈U∪W):x∈U:= by
  rcases g with k|k
  ·exact k
  by_cases t:x=z
  ·exact t.symm▸w.fst
  exact ((w.gap _ u.first az _ k t).2 f).elim
 have m:=cardMono (insSub u.first
  (insSub (sub i p) (oneSub.mpr (sub j q))))
 rw [Set.ncard_insert_of_notMem (fun l=>l.elim i.ne j.ne),cardTwo v,← u.span] at m
 omega

omit [Fintype V] in
lemma snip_free (f:¬ OMA.S_mse_23945_c2.HasK4Minor G) :
  ¬ OMA.S_mse_23945_c2.HasK4Minor (snip G a b):= by
 rintro ⟨B,n,d,c,h⟩
 refine f ⟨B,n,d,fun i=>(c i).mono (show (snip G a b).induce (B i)≤ G.induce (B i) from
  fun _ _ e=>e.1),?_⟩
 intro i j l
 obtain ⟨x,u,y,v,g⟩:=h i j l
 exact ⟨x,u,y,v,g.1⟩
namespace Frame

private def clipped (A:Frame V):=Frame.mk (snip A.g A.a A.b) A.a A.b
end Frame
end OMA.SP

namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U X Y:Set V} {e f σ:V≃V}
open Classical

private noncomputable def loss (A:Frame V) (U:Set V) (v:V) (t:Test V) :=
 A.total U t - A.total (U \ {v}) t

lemma loss_eq (A:Frame V) (U:Set V) (v:V) (t:Test V) :
  A.loss U v t=∑ X:Set V,if v∈X then A.occ U t X else 0:= by
 unfold loss total
 rw [← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro X _
 by_cases i:v∈X
 ·have l:¬ X⊆U \ {v}:=fun f=>(f i).2 rfl
  simp [occ,l,i]
 have h:X⊆U \ {v}↔X⊆U :=
  ⟨fun u=>u.trans diffSub,fun t=>Set.subset_sdiff_singleton t i⟩
 by_cases e:(A.g.induce X).Connected <;> simp [occ,i,h,e]

lemma loss_witness {t:Test V} (h:A.loss U v t≠0) :
  ∃ S,v∈S∧S⊆U∧(A.g.induce S).Connected∧A.Copy S t.1 t.2:= by
 rw [loss_eq] at h
 obtain ⟨X,_,l⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 split at l
 ·exact ⟨_,by assumption,occ_good l⟩
 contradiction

lemma Big.loss (h:A.Big U S) (i:v∈S) (t:Test V):A.loss U v t=A.loss S v t:= by
 rw [loss_eq,loss_eq]
 apply Finset.sum_congr rfl
 intro X _
 by_cases j:v∈X
 ·by_cases k:(A.g.induce X).Connected
  ·have e:X⊆U↔X⊆S :=
    ⟨fun u=>(h.dichotomy u k).resolve_right (fun w=>(w j).2 i),fun g=>g.trans h.sub⟩
   simp [occ,e,k]
  simp [occ,k]
 simp [j]

lemma Big.hit {t:Test V} (h:A.Big U S) (i:v∈S) (l:A.Copy S t.1 t.2) :
  A.loss U v t=1:= by
 rw [h.loss i,loss_eq]
 rw [Finset.sum_eq_single S]
 ·simp [i,occ,h.conn,l]
 ·intro X _ m
  split
  ·by_contra j
   obtain ⟨u,_,w⟩:=occ_good j
   exact m (eqOfCard u ((l.card.trans w.card.symm).le))
  rfl
 simp

lemma Big.cap {t:Test V} (h:A.Big U S) (s:S.ncard=t.2.ncard) (v:V) :
  A.loss U v t≤1:= by
 by_cases g:A.loss U v t=0
 ·rw [g];norm_num
 obtain ⟨X,i,u,j,l⟩:=loss_witness g
 have m:A.Big U X:=⟨u,j,by rw [l.card,← s];exact h.bound⟩
 exact (m.hit i l).le
end OMA.SP.Frame
namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}

private structure Summit (G:SimpleGraph V) (a b:V) (k:ℕ):Prop where
 net:Net G
 link:Link G a b
 pos:0< k
 size:(inside G a b).ncard=k
 top:∀ x y,Link G x y→(inside G x y).ncard≤ k

lemma Net.summit (g:Net G):∃ a b k,Summit G a b k:= by
 obtain ⟨⟨a,b⟩,⟨l,o⟩,t⟩:=Set.exists_max_image (dirs G)
  (fun p=>(inside G p.1 p.2).ncard) (finSet _) g.nontrivial
 refine ⟨a,b,_,g,l,(cardPos (finSet _)).mpr o,rfl,?_⟩
 intro x y i
 by_cases h:0<(inside G x y).ncard
 ·exact t (x,y) ⟨i,(cardPos (finSet _)).mp h⟩
 omega
namespace Summit

lemma rev (h:Summit G a b k):Summit G b a k :=
 ⟨h.net,h.link.symm,h.pos,by rw [inside_flip,h.size],h.top⟩

lemma solid (h:Summit G a b k):Solid G (band G a b) :=
 (h.link.block h.net.free h.net.conn h.net.many).1

lemma count (h:Summit G a b k):(band G a b).ncard=k+2:= by
 rw [band_size h.link.2.2.1,h.size,Nat.add_comm]

lemma away (h:Summit G a b k):(band G a b)ᶜ∈pieces G (Away a b):= by
 obtain ⟨z,i,n⟩:=spare_core h.net.many h.link.2.2.1
 rw [h.link.band_eq h.net.free h.net.conn h.net.many i n,compl_compl]
 exact part_piece _ n

lemma outside (h:Summit G a b k):k+1≤(band G a b)ᶜ.ncard:= by
 have n:=(h.link.block h.net.free h.net.conn h.net.many).2
 have e:=Set.ncard_add_ncard_compl (band G a b)
 rw [Nat.card_eq_fintype_card,h.count] at e
 rw [h.size] at n
 omega

lemma bound {l:ℕ} (h:Summit G a b k) (f:Summit H c d l) (p:Problem G H) :
  k≤ l:= by
 obtain ⟨v,hv,r⟩:=spare_core h.net.many h.link.2.2.1
 have n:v∉band G a b:=fun i=>i.elim (fun o=>o.elim r.1 r.2) (fun u=>u.1 hv)
 obtain ⟨σ,i⟩:=p.deck
 obtain ⟨e,_,m⟩:=extendCard (i v)
 have w:=h.solid.image (m.mono (fun _ j t=>n (t▸j)))
 have t:=cardImg (band G a b) e.injective
 have:=h.pos
 rw [h.count] at t
 obtain ⟨x,y,g,z⟩:=w.lodged f.net ((core_match m).mp hv) (by simpa using n) (by omega)
 have l:=cardMono z
 rw [band_size g.2.2.1] at l
 have:=f.top _ _ g
 omega

lemma across (h:Summit G a b k) (p:Problem G H):∃ c d,Summit H c d k:= by
 obtain ⟨c,d,l,f⟩:=(p.right.net (core_size p.deck▸h.net.many)).summit
 rw [le_antisymm (h.bound f p) (f.bound h p.symm)]
 exact ⟨_,_,f⟩

lemma capture (h:Summit G a b k) (s:Solid G S) (n:¬ core G⊆S)
  (l:S.ncard=k+2):∃ x y,Summit G x y k∧S=band G x y:= by
 obtain ⟨v,i,j⟩:=notSub.mp n
 have:=h.pos
 obtain ⟨x,y,g,r⟩:=s.lodged h.net i j (by omega)
 have m:=h.top _ _ g
 have f:=cardMono r
 rw [band_size g.2.2.1] at f
 exact ⟨x,y,⟨h.net,g,h.pos,by omega,h.top⟩,
  eqOfCard r (by rw [band_size g.2.2.1];omega)⟩

lemma cover (h:Summit G a b k) (t:(G.induce T).Connected)
  (s:T⊆(core G)ᶜ) (l:k≤ T.ncard) :
  ∃ x y,Summit G x y k∧T=inside G x y:= by
 obtain ⟨z,i⟩:=conn_nonempty t
 obtain ⟨x,y,g,r⟩:=in_some_inside h.net.free h.net.conn (s i)
 have v:T⊆inside G x y:=(component_in t s i).trans
  (to_inside (part_piece _ (s i)) r.2)
 have m:=h.top _ _ g
 have f:=cardMono v
 exact ⟨x,y,⟨h.net,g,h.pos,by omega,h.top⟩,eqOfCard v (by omega)⟩

lemma on_pair (h:Summit G a b k) (m:SamePair x y a b):Summit G x y k:= by
 rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact h
 exact h.rev
end Summit

private def farSide (G:SimpleGraph V) (a b:V):Set V:=(band G a b)ᶜ

lemma farSide_eq (G:SimpleGraph V) (a b:V) :
  farSide G a b=Away a b \ inside G a b:= by
 ext z
 simp [farSide,band,Away,and_assoc]

lemma farSide_flip:farSide G b a=farSide G a b:= by
 rw [farSide,band_flip];rfl

lemma inside_eq (G:SimpleGraph V) (a b:V) :
  inside G a b=Away a b \ farSide G a b:= by
 rw [farSide_eq,Set.sdiff_sdiff_cancel_left inside_sub]

lemma separating_contact (h:x∈band G a b) (j:Touch G x T)
  (i:T⊆farSide G a b):x∈({a,b}:Set V):= by
 obtain ⟨y,u,g⟩:=j
 exact h.resolve_right (fun m=>i u (inside_neighbor m g))

lemma touching_inside (h:x∉inside G a b) (j:Touch G x (inside G a b)) :
  x∈({a,b}:Set V):= by
 obtain ⟨y,u,g⟩:=j
 exact inside_closed.boundary u h g.symm

lemma Summit.place (h:Summit G a b k) (f:Summit H c d k) (m:Card G H v w e)
  (i:v∈farSide G a b) (t:Through G a b (farSide G a b \ {v})) :
  Summit H (e a) (e b) k∧w∈farSide H (e a) (e b) ∧
  ((e '' inside G a b=inside H (e a) (e b) ∧
   e '' (farSide G a b \ {v})=farSide H (e a) (e b) \ {w}) ∨
   (e '' (farSide G a b \ {v})=inside H (e a) (e b) ∧
   e '' inside G a b=farSide H (e a) (e b) \ {w})):= by
 have u:=h.away.1.1 i
 have u':w∈Away (e a) (e b):= by
  rw [← away_image,← m.at_v]
  exact imageMem e u
 have r:=t.image m.edges u.1.symm u.2.symm (fun _ k=>k.2)
 have n:w∉e '' (farSide G a b \ {v}):= by rw [← m.at_v];simp
 have g:e '' (farSide G a b \ {v})=(e '' band G a b)ᶜ \ {w}:= by
  rw [farSide,imgDiff e.injective,Equiv.image_compl,imgOne,m.at_v]
 have z:=e.injective.ne h.link.2.2.1
 by_cases k':core H⊆e '' band G a b
 ·have s:e '' (farSide G a b \ {v})⊆(core H)ᶜ:= by
   rw [g]
   exact diffSub.trans (Set.compl_subset_compl.mpr k')
  have l:k≤(e '' (farSide G a b \ {v})).ncard:= by
   rw [cardImg _ e.injective]
   have p:=cardErase i (finSet _)
   have q:k+1≤(farSide G a b).ncard:=h.outside
   omega
  obtain ⟨x,y,p,o⟩:=f.cover r.2.1 s l
  rw [o] at r n
  have j:=pair_mem z (touching_inside (pair_not_in r.1).1 r.2.2.1)
   (touching_inside (pair_not_in r.1).2 r.2.2.2)
  have l':=o.trans (j.eq_inside H).symm
  refine ⟨p.on_pair j,by rw [farSide_eq,j.eq_inside];exact ⟨u',n⟩,Or.inr ⟨l',?_⟩⟩
  have i':v∉inside G a b:=fun q=>i (Or.inr q)
  have q:e '' inside G a b=(Away (e a) (e b) \ {w}) \
    e '' (farSide G a b \ {v}):= by
   rw [← m.at_v,← away_image,← imgOne,← imgDiff e.injective,
    ← imgDiff e.injective]
   congr 1
   have l:=inside_eq G a b
   rw [l]
   ext x
   simp only [Set.mem_sdiff,Set.mem_singleton_iff]
   grind
  rw [q,l',farSide_eq]
  ext x
  simp only [Set.mem_sdiff]
  tauto
 have s:=h.solid.image (m.edges.mono (fun _ j l=>i (l▸j)))
 obtain ⟨x,y,p,o⟩:=f.capture s k'
  ((cardImg _ e.injective).trans h.count)
 rw [o] at g
 have l:e '' (farSide G a b \ {v})⊆farSide H x y:=g.subset.trans diffSub
 have j:=pair_mem z
  (separating_contact (o.subset (imageMem e (Or.inl (Or.inl rfl)))) r.2.2.1 l)
  (separating_contact (o.subset (imageMem e (Or.inl (Or.inr rfl)))) r.2.2.2 l)
 have cap:e '' band G a b=band H (e a) (e b):= by
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact o
  rw [band_flip (G:=H)]
  exact o
 refine ⟨p.on_pair j,?_,Or.inl ⟨inside_of_band cap rfl rfl,?_⟩⟩
 ·change w∉band H (e a) (e b)
  rw [← cap,← m.at_v]
  simpa using (show v∉band G a b from i)
 rw [farSide,farSide,imgDiff e.injective,Equiv.image_compl,cap,imgOne,m.at_v]
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}

private inductive Fence (G:SimpleGraph V) (k:ℕ):V→ Set V→ List (Color V)→ Prop where
 | nil {a b:V} {P Q:Set V} (i:a∈P) (n:a≠b)
   (j:Joint G b P Q) (t:P.ncard< k) (s:(G.induce (P∪Q)).Connected) :
   Fence G k a (P∪Q) []
 | cons {a b:V} {P Q:Set V} {L:List (Color V)}
   (i:a∈P) (n:a≠b) (s:Solid G P) (j:Joint G b P Q)
   (f:Fence G k b Q L):Fence G k a (P∪Q) (tag G a b P :: L)

lemma Chain.fence (h:Chain G a b P L) (j:Joint G b P Q)
  (f:Fence G k b Q M):Fence G k a (P∪Q) (L ++ M):= by
 induction h with
 | nil =>
  rw [Set.union_eq_self_of_subset_left (oneSub.mpr j.snd)]
  exact f
 | cons i n s j' t ih =>
  rw [Set.union_assoc,List.cons_append]
  exact .cons i n s (j'.extend j t.last) (ih (j.glance unionR t.last) f)
variable {l:ℕ}

lemma Fence.lead (f:Fence G k a S L):Lead G a S L:= by
 induction f with
 | nil i n j _ s=>exact .nil s (Or.inl i) (Or.inl j.fst) n.symm
 | cons i n s j _ ih=>exact .cons i n s j ih

lemma Fence.image (f:Fence G k a S L) (q:OnSet G H e S) :
  Fence H k (e a) (e '' S) L:= by
 induction f with
 | nil i n j t s =>
  have z:=q.iso.some.connected_iff.mp s
  rw [Set.image_union] at z ⊢
  exact .nil (imageMem _ i) (e.injective.ne n) (j.image q)
   (by rw [cardImg _ e.injective];exact t) z
 | cons i n s j _ ih =>
  have g:=q.mono unionL
  rw [Set.image_union,(tag_eq i j.fst).mpr ⟨e,rfl,rfl,rfl,g⟩]
  exact .cons (imageMem _ i) (e.injective.ne n) (s.image g) (j.image q)
   (ih (q.mono unionR))

lemma Fence.pos (h:Fence G k a S L):0< k:= by
 induction h with
 | nil _ _ _ i _=>omega
 | cons _ _ _ _ _ ih=>exact ih

lemma Fence.early [Fintype V] (f:Fence G k a S L) (g:Fence G l a S M) (m:L.length< M.length) :
  ∃ r N,M=L ++ r :: N∧r.size< k:= by
 induction f generalizing M with
 | @nil a b X Y i n j t _ =>
  generalize h:X∪Y=D at g
  cases g with
  | nil=>exact (Nat.lt_irrefl 0 m).elim
  | @cons _ c P Q R x _ z _ _ =>
   have bnd:P⊆X:=j.no_pass (unionL.trans h.symm.subset) (z.2 b) i x n
   exact ⟨_,_,rfl,(cardMono bnd).trans_lt t⟩
 | @cons a b X Y R i n s j t ih =>
  generalize h:X∪Y=D at g
  cases g with
  | nil=>simp at m
  | @cons _ c P Q Z x r u d y =>
   have eq:X=P:=setEq
    (d.no_pass (unionL.trans h.subset) (s.2 _) x i r)
    (j.no_pass (unionL.trans h.symm.subset) (u.2 _) i x n)
   subst P
   have bc:b=c:= by
    by_contra o
    obtain ⟨w,z,hz,nd⟩:=t.lead.rest
    have v:c∉Y:=fun q=>o (j.cross d.fst q).symm
    have bnd:=d.no_pass (x:=b) (S:=Y) (unionR.trans h.subset)
    rw [eraseEq v] at bnd
    exact nd (j.cross (bnd w j.fst j.snd o hz) hz)
   subst c
   have yz:Y=Q:= by
    apply setEq
    ·intro a ha
     rcases h.subset (Or.inr ha) with q|q
     ·exact (j.cross q ha).symm▸d.snd
     exact q
    intro a ha
    rcases h.symm.subset (Or.inr ha) with q|q
    ·exact (d.cross q ha).symm▸j.snd
    exact q
   subst Q
   obtain ⟨r,N,rfl,q⟩:=ih y (Nat.lt_of_succ_lt_succ m)
   exact ⟨_,_,rfl,q⟩

private def Record (c:Color V) (L:List (Color V)) (k:ℕ):Prop :=
 ∃ G:SimpleGraph V,∃ a b S,a∈S∧b∈S∧Fence G k a S L∧tag G a b S=c

lemma Record.join (f:Record u L k) (g:Record u M l) :
  ∃ G:SimpleGraph V,∃ a S,Fence G k a S L∧Fence G l a S M:= by
 obtain ⟨G,a,b,S,i,j,p,rfl⟩:=f
 obtain ⟨H,x,y,T,u,v,q,t⟩:=g
 obtain ⟨e,rfl,_,rfl,d⟩:=(tag_eq i j).mp t.symm
 exact ⟨_,_,_,p.image d,q⟩

lemma Record.eq (f:Record u L k) (g:Record u M l) (m:L.length=M.length):L=M:= by
 obtain ⟨G,a,S,p,q⟩:=f.join g
 exact p.lead.unique q.lead m

lemma Record.lt [Fintype V] (f:Record u L k) (g:Record u M l) (m:L.length< M.length) :
  ∃ r N,M=L ++ r :: N∧r.size< k:= by
 obtain ⟨G,a,S,p,q⟩:=f.join g
 exact p.early q m
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
variable {i j p q:ℕ}

private def Scar (L:List (Color V)) (i:ℕ) (u:Color V) :=
 ∃ P c Q,L=P ++ c :: Q∧P.length=i∧Record u P c.size∧Record u.flip (mirror Q) c.size

private def Differs (L M:List (Color V)) (i j:ℕ):Prop :=
 ∃ P r s X Y,L=P ++ r :: X∧M=P ++ s :: Y∧r≠s ∧
  P.length=min i j∧(i< j↔s.size< r.size)

omit [Fintype V] in
lemma Scar.rev (h:Scar L i u):Scar (mirror L) (L.length-1-i) u.flip:= by
 obtain ⟨P,c,Q,rfl,rfl,a,b⟩:=h
 refine ⟨mirror Q,c.flip,mirror P,?_,?_,?_,?_⟩
 ·simp [mirror,List.append_assoc]
 ·rw [mirror_len,List.length_append,List.length_cons];omega
 ·rw [Color.size_flip];exact b
 rw [Color.size_flip,Color.flip_flip,mirror_mirror];exact a

omit [Fintype V] in
lemma Scar.bound (h:Scar L i u):i< L.length:= by
 obtain ⟨P,c,Q,rfl,rfl,_⟩:=h
 rw [List.length_append,List.length_cons];omega

omit [Fintype V] in
lemma Differs.det (h:Differs L M i j) (f:Differs L M p q) :
  min i j=min p q∧(i< j↔p< q):= by
 obtain ⟨X,a,b,S,T,rfl,rfl,n,r,t⟩:=h
 obtain ⟨Y,c,d,U,W,l,m,o,v,w⟩:=f
 have h:X.length=Y.length:= by
  rcases List.append_eq_append_iff.mp l with ⟨Z,k,_⟩|⟨Z,k,_⟩
  ·subst Y
   cases Z with
   | nil=>simp
   | cons e E =>
    simp only [List.append_assoc,List.append_cancel_left_eq,List.cons_append,List.cons.injEq] at l m
    exact (n (l.1.trans m.1.symm)).elim
  subst X
  cases Z with
  | nil=>simp
  | cons e E =>
   simp only [List.append_assoc,List.append_cancel_left_eq,List.cons_append,List.cons.injEq] at l m
   exact (o (l.1.symm.trans m.1)).elim
 have a':=(List.cons.inj (List.append_inj l h).2).1
 have b':=(List.cons.inj (List.append_inj m h).2).1
 exact ⟨r.symm.trans (h.trans v),by rw [t,w,a',b']⟩

lemma Scar.front (h:Scar L i u) (f:Scar M j u) (n:L≠M)
  (len:L.length=M.length) (span:spanLen L=spanLen M):Differs L M i j:= by
 obtain ⟨P,c,Q,rfl,rfl,a,b⟩:=h
 obtain ⟨X,d,Y,rfl,rfl,g,l⟩:=f
 rcases lt_trichotomy P.length X.length with t|t|t
 ·obtain ⟨r,N,rfl,k⟩:=a.lt g t
  exact ⟨P,c,r,Q,N ++ d :: Y,rfl,by rw [List.append_assoc,List.cons_append],
   fun i=>k.ne (congrArg Color.size i.symm),(min_eq_left t.le).symm,iff_of_true t k⟩
 ·have e:=a.eq g t
  subst X
  have r:=mirror_inj (b.eq l (by
   simp only [List.length_append,List.length_cons] at len
   rw [mirror_len,mirror_len];omega))
  subst Y
  have ne:c≠d:= by rintro rfl;contradiction
  have w (o:Color V):spanLen (o :: Q)=o.size - 1+spanLen Q:=rfl
  rw [span_append,span_append,w,w] at span
  have pos (c:Color V) (i:Record u P c.size):0< c.size:= by
   obtain ⟨G,a,b,S,_,_,p,_⟩:=i
   exact p.pos
  have:=pos c a
  have:=pos d g
  exact ⟨P,c,d,Q,Q,rfl,rfl,ne,by simp,by omega⟩
 obtain ⟨r,N,rfl,k⟩:=g.lt a t
 exact ⟨X,r,d,N ++ c :: Q,Y,by rw [List.append_assoc,List.cons_append],rfl,
  fun i=>k.ne (congrArg Color.size i),(min_eq_right t.le).symm,by omega⟩

lemma Scar.det (h:Scar L i u) (f:Scar M j u) (h':Scar L p r) (f':Scar M q r)
  (n:L≠M) (len:L.length=M.length) (span:spanLen L=spanLen M):i=p:= by
 obtain ⟨t,v⟩:=(h.front f n len span).det (h'.front f' n len span)
 have m:mirror L≠mirror M:=mt mirror_inj n
 have e:(mirror L).length=(mirror M).length:= by rw [mirror_len,mirror_len,len]
 have g:spanLen (mirror L)=spanLen (mirror M):= by rw [span_mirror,span_mirror,span]
 have z:=((h.rev.front f.rev m e g).det (h'.rev.front f'.rev m e g)).1
 have:=h.bound
 have:=f.bound
 have:=h'.bound
 have:=f'.bound
 omega
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}

private def Panel (G:SimpleGraph V) (a b:V) (S:Set V) (L:List (Color V)) (x y:V)
  (Q:Set V) (M:List (Color V)) :=
 ∃ P R,Chain G a x P L∧Chain G y b R M∧x∈Q∧y∈Q∧x≠y∧Solid G Q ∧
  Joint G x P (Q∪R)∧Joint G y Q R∧S=P∪(Q∪R)
section
omit [Fintype V]

lemma Chain.panel (p:Chain G a b S (L ++ u :: M)) :
  ∃ x y Q,Panel G a b S L x y Q M∧u=tag G x y Q:= by
 obtain ⟨x,P,T,l,t,j,h⟩:=p.cut
 cases t with
 | cons i n s w r=>exact ⟨_,_,_,⟨_,_,l,r,i,w.fst,n,s,j,w,h⟩,rfl⟩

lemma Panel.rev (p:Panel G a b S L x y Q M) :
  Panel G b a S (mirror M) y x Q (mirror L):= by
 obtain ⟨P,R,l,r,i,j,n,s,u,t,h⟩:=p
 have g:=u.rev.glance unionL i
 have f:=(u.group t i).rev
 rw [unionSwap P Q] at f
 exact ⟨R,P,r.reverse,l.reverse,j,i,n.symm,s,f,g,by rw [h];ac_rfl⟩

lemma Panel.word (p:Panel G a b S L x y Q M):Chain G a b S (L ++ tag G x y Q :: M):= by
 obtain ⟨P,R,l,r,i,_,n,s,u,t,rfl⟩:=p
 exact l.append (.cons i n s t r) u

lemma Chain.internal (p:Chain G a b S L) (i:v∈S) (k:b∈part G (S \ {v}) a) :
  ∃ X x y Q Y,Panel G a b S X x y Q Y∧v∈Q∩Away x y:= by
 induction p with
 | nil a=>exact ((part_sub k).2 (Eq.symm i)).elim
 | @cons a x b P R M m n s j l ih =>
  have u:=j.pass m n l.last k
  have h:v≠x:=(show x≠v from (part_sub (part_rev u)).2).symm
  rcases i with i|i
  ·exact ⟨[],a,x,P,M,⟨{a},R,.nil a,l,m,j.fst,n,s,
    ⟨rfl,Or.inl m,fun _ q ne=>(ne q).elim⟩,j,
    (Set.union_eq_self_of_subset_left (oneSub.mpr
     (show a∈P∪R from Or.inl m))).symm⟩,
    i,(show a≠v from (part_sub (part_rev k)).2).symm,h⟩
  obtain ⟨L,y,z,T,N,⟨U,W,c,d,f,g,o,sol,t,r,rfl⟩,w⟩:=ih i u
  exact ⟨_ :: L,y,z,T,N,⟨P∪U,W,
   .cons m n s (j.rev.glance unionL c.first).rev c,d,f,g,o,sol,
   j.group t c.first,r,(Set.union_assoc _ _ _).symm⟩,w⟩

lemma Panel.member (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y) :
  v∈S∩Away a b:= by
 obtain ⟨P,R,l,r,_,_,_,_,u,t,rfl⟩:=p
 have m:v∉P:=fun h=>i.2.1 (u.cross h (Or.inl i.1))
 have n:v∉R:=fun h=>i.2.2 (t.cross i.1 h)
 exact ⟨Or.inr (Or.inl i.1),fun h=>m (h.symm▸l.first),fun h=>n (h.symm▸r.last)⟩
end

lemma Panel.left (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y) :
  Record (tag G a b (S \ {v})) L Q.ncard:= by
 have g:=p.member i
 have l:=p.word
 obtain ⟨P,R,m,r,u,j,n,s,f,t,rfl⟩:=p
 have h:v∉P:=fun h=>i.2.1 (f.cross h (Or.inl i.1))
 have w:v∉R:=fun h=>i.2.2 (t.cross i.1 h)
 refine ⟨G,a,b,(P∪(Q∪R)) \ {v},⟨l.first,g.2.1.symm⟩,⟨l.last,g.2.2.symm⟩,?_,rfl⟩
 rw [Set.union_sdiff_distrib,Set.union_sdiff_distrib,
  eraseEq h,eraseEq w]
 have b:Joint G y (Q \ {v}) R:=t.glance diffSub ⟨j,i.2.2.symm⟩
 rw [← List.append_nil L]
 apply m.fence (f.rev.glance (Set.union_subset_union diffSub subRefl)
  (Or.inl ⟨u,i.2.1.symm⟩)).rev
 refine .nil ⟨u,i.2.1.symm⟩ n b (by
   have:=cardErase i.1 (finSet _);omega) ?_
 exact unionConn (s.2 _).preconnected r.conn.preconnected
  ⟨_,b.fst,r.first⟩

lemma Panel.scar (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y) :
  Scar (L ++ tag G x y Q :: M) L.length (tag G a b (S \ {v})) :=
 ⟨L,_,M,rfl,rfl,p.left i,p.rev.left ⟨i.1,i.2.2,i.2.1⟩⟩

lemma Chain.scar (p:Chain G a b S L) (i:v∈S) (k:b∈part G (S \ {v}) a) :
  ∃ j,Scar L j (tag G a b (S \ {v})):= by
 obtain ⟨X,x,y,Q,Y,p',z⟩:=p.internal i k
 rw [p.unique p'.word]
 exact ⟨_,p'.scar z⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y:Set V}
namespace Summit

lemma through (h:Summit G a b k):Through G a b (band G a b)ᶜ:= by
 obtain ⟨v,hv,va⟩:=spare_core h.net.many h.link.2.2.1
 rw [h.link.band_eq h.net.free h.net.conn h.net.many hv va,compl_compl]
 exact piece_through h.net.conn h.link.2.2.1 (part_piece G va)

lemma route (h:Summit G a b k):∃ R⊆inside G a b,Through G a b R:= by
 have t:3≤(band G a b).ncard:= by rw [h.count];have:=h.pos;omega
 rw [band_size h.link.2.2.1] at t
 obtain ⟨x,k⟩:=(cardPos (finSet (inside G a b))).mp (by omega)
 exact ⟨_,inside_closed.step k,piece_through h.net.conn h.link.2.2.1 (part_piece G (inside_sub k))⟩

lemma bicon (h:Summit G a b k):Bicon (snip G a b):= by
 intro z
 apply snip_connect (h.net.conn z)
 intro i j
 by_cases k:z∈band G a b
 ·exact snip_path h.through (fun _ m f=>m (f.symm▸k)) i j
 obtain ⟨R,s,t⟩:=h.route
 exact snip_path t (fun _ m f=>k (Or.inr (f▸s m))) i j

lemma rail (h:Summit G a b k):Strand (snip G a b) a b (inside G a b)ᶜ:= by
 obtain ⟨i,j⟩:=pair_not_in (inside_sub (G:=G) (a:=a) (b:=b))
 have sub:(band G a b)ᶜ⊆(inside G a b)ᶜ:=fun _ m q=>m (Or.inr q)
 have p:b∈part (snip G a b) (inside G a b)ᶜ a:=snip_path h.through sub i j
 refine ⟨i,j,h.link.2.2.1,connected_of_part i ?_,fun _ hx r _ g k =>
  hx (inside_closed.2 _ k _ r g.1.symm)⟩
 intro x hx
 by_cases e:x=a
 ·subst x;exact self_part _ hx
 by_cases f:x=b
 ·exact f.symm▸p
 obtain ⟨y,hy,g⟩:=h.through.2.2.1
 have k:x∈(band G a b)ᶜ:=fun q=>q.elim (fun r=>r.elim e f) hx
 exact part_trans (part_edge (self_part _ i) (sub hy)
  ((snip_edge (h.through.1 hy)).mpr g)) (component_in
   ((snip_conn h.through.1).mpr h.through.2.1) sub hy k)

lemma marked (h:Summit G a b k) :
  hinges (snip G a b) a b (inside G a b)ᶜ=core G:= by
 ext x
 constructor
 ·intro i
  by_contra n
  obtain ⟨U,o⟩:=not_forall.mp n
  obtain ⟨s,u⟩:=Classical.not_imp.mp o
  obtain ⟨z,hz,p⟩:=spare_core h.net.many h.link.2.2.1
  have aU:=s.sub h.link.1
  have bU:=s.sub h.link.2.1
  have q:=s.1.route_through aU bU h.link.2.2.1 (s.sub hz) p
  apply i.2
  refine snip_path q (fun y j=>⟨?_,fun k=>u (k▸(part_sub j).1)⟩)
   ⟨h.rail.left,fun k=>u (k▸aU)⟩ ⟨h.rail.right,fun k=>u (k▸bU)⟩
  intro w
  exact (inside_closed.step w (part_rev (part_mono _ _ Set.inter_subset_right j))).1 hz
 intro i
 refine ⟨fun m=>m.1 i,?_⟩
 rintro ⟨S,q,l,j,k⟩
 have t:¬ (snip G a b).Adj a b:=fun g=>g.2 (Or.inl ⟨rfl,rfl⟩)
 obtain ⟨T,r,H,m,⟨y,wy,u⟩,z,wz,g⟩:=middle l j k h.link.2.2.1 t
 have dis:Disjoint T (band G a b):=disjL.mpr (fun x m n =>
  n.elim (fun t=>t.elim (H m).1 (H m).2) (q (r m)).1)
 obtain ⟨P,sub,⟨w,hw⟩,f⟩:=add_route h.solid (Or.inl (Or.inl rfl))
  (Or.inl (Or.inr rfl)) h.link.2.2.1 dis ((snip_conn H).mp m)
  ⟨_,wy,u.1⟩ ⟨_,wz,g.1⟩
 have no:x∉band G a b∪P:= by
  rintro (((rfl|e)|m)|p)
  ·exact (q j).2 rfl
  ·exact (q k).2 (show x=b from e).symm
  ·exact m.1 i
  exact (q (r (sub p))).2 rfl
 obtain ⟨R,v,hR⟩:=h.route
 obtain ⟨d,hd⟩:=conn_nonempty hR.2.1
 exact disjL.mp dis (sub hw)
  (f.enclosed h.net i no (Or.inl (Or.inr (v hd))) h.link (v hd) (Or.inr hw))

lemma perimeter (h:Summit G a b k) :
  (band G a b)ᶜ∈pieces G (Away a b)∧Away a b \ (band G a b)ᶜ=inside G a b:= by
 obtain ⟨v,i,g⟩:=spare_core h.net.many h.link.2.2.1
 refine ⟨?_,setEq ?_ (fun _ p=>⟨inside_sub p,fun m=>m (Or.inr p)⟩)⟩
 ·rw [h.link.band_eq h.net.free h.net.conn h.net.many i g,compl_compl]
  exact part_piece _ g
 intro x m
 have l:x∈band G a b:= by by_contra f;exact m.2 f
 exact l.resolve_left (fun t=>t.elim m.1.1 m.1.2)

lemma attach (h:Summit G a b k) (k:Summit H c d k)
  (i:imprint G a b=imprint H c d)
  (p:Strip G a b L) (q:Strip H c d L):Nonempty (G ≃g H):= by
 let A:=Frame.mk G a b
 let B:=Frame.mk H c d
 have ax:a∈band G a b:=Or.inl (Or.inl rfl)
 have bx:b∈band G a b:=Or.inl (Or.inr rfl)
 obtain ⟨e,m,n,v,t⟩:=(tag_eq ax bx).mp i
 have z:A.Copy (inside G a b) B (inside H c d):= by
  have s:(A.stamp (inside G a b)).Matches (B.stamp (inside H c d)) e :=
   ⟨m,n,inside_of_band v m n,t⟩
  exact ⟨_,s.2.2.1,stamp_fits s⟩
 obtain ⟨f,r,u,w,l⟩:=(tag_eq (Chain.first p) (Chain.last p)).mp (Chain.match_tag p q)
 have eq:f '' (band G a b)ᶜ=(band H c d)ᶜ:= by
  have g (J:SimpleGraph V) (s t:V):(band J s t)ᶜ=(inside J s t)ᶜ∩Away s t:= by
   ext x
   simp [band,Away]
   tauto
  rw [g,g H,Set.image_inter f.injective,w,away_image,r,u]
 have y:A.Copy (band G a b)ᶜ B (band H c d)ᶜ:= by
  have run (x) (hx:x∈(inside G a b)ᶜ) (j) (ij:j∈(band G a b)ᶜ) :
    H.Adj (f x) (f j)↔G.Adj x j :=
   (snip_edge (a:=c) (b:=d) (k.through.1 (eq.subset (imageMem _ ij)))).symm.trans
    ((l x hx j (fun t=>ij (Or.inr t))).trans (snip_edge (h.through.1 ij)))
  refine ⟨_,eq,fun x hx=>run x (fun m=>hx (Or.inr m)),?_,?_⟩
  ·change ∀ x∈_,H.Adj c (f x)↔G.Adj a x
   rw [← r];exact run a h.rail.left
  change ∀ x∈_,H.Adj d (f x)↔G.Adj b x
  rw [← u];exact run b h.rail.right
 apply iso_of_totals (A:=A) (B:=B) h.link.2.2.1 k.link.2.2.1
 ·change H.Adj c d↔G.Adj a b
  rw [← m,← n];exact t _ ax _ bx
 intro o
 change A.total (Away a b) o=B.total (Away c d) o
 rw [piece_split A h.perimeter.1,piece_split B k.perimeter.1,h.perimeter.2,k.perimeter.2,
  z.total_eq,y.total_eq]
end Summit
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}

lemma pare_conn (t:(G.induce S).Connected) (i:a∈S) (j:b∈S) (n:a≠b) :
  ∃ z∈S,z≠a∧(G.induce (S \ {z})).Connected:= by
 let D:={U:Set V | a∈U∧U⊆S∧(G.induce U).Connected∧¬ S⊆U}
 obtain ⟨U,⟨aU,s,c,r⟩,k⟩:=Set.exists_max_image D Set.ncard (finSet _)
  ⟨{a},rfl,oneSub.mpr i,conn_single G a,fun m=>n (Eq.symm (m j))⟩
 obtain ⟨z,h,u,l,_⟩:=conn_extend c t s r
 have f:S⊆U∪{z}:= by
  by_contra p
  have m:=k (U∪{z}) ⟨Or.inl aU,unionSub s (oneSub.mpr h),l,p⟩
  exact (cardLt (s:=U) (t:=U∪{z})
   ⟨unionL,fun j=>u (j (Or.inr rfl))⟩).not_ge m
 have eq:S \ {z}=U :=
  setEq (fun _ q=>(f q.1).resolve_right q.2) (Set.subset_sdiff_singleton s u)
 exact ⟨_,h,fun p=>u (p.symm▸aU),by rw [eq];exact c⟩

lemma Chain.close_end (p:Chain G a x P L) (j:Joint G x P Q)
  (i:x≠y) (q:y∈Q) (s:Solid G Q) (n:3≤ Q.ncard) :
  ∃ v∈Q∩Away x y,(G.induce (((P∪Q) \ {v}) \ {a})).Connected:= by
 have r:¬ Q⊆({x,y}:Set V):= by
  intro h
  have k:=cardMono h
  rw [cardTwo i] at k
  omega
 obtain ⟨z,t,o⟩:=notSub.mp r
 have d:z≠x:=fun h=>o (Or.inl h)
 have u:z≠y:=fun h=>o (Or.inr h)
 by_cases e:a=x
 ·subst x
  have eq:P={a}:= by
   have l:L=[]:= by by_contra k;exact p.diff k rfl
   subst L
   cases p
   rfl
  obtain ⟨v,w,m,h⟩:=pare_conn (s.2 a) ⟨q,i.symm⟩ ⟨t,d⟩ u.symm
  refine ⟨v,⟨w.1,w.2,m⟩,?_⟩
  rw [eq,Set.union_eq_self_of_subset_left (oneSub.mpr j.snd)]
  have l:(Q \ {v}) \ {a}=(Q \ {a}) \ {v}:= by ext r;simp;tauto
  rw [l];exact h
 have na:a∉Q:=fun h=>e (j.cross p.first h)
 have nz:z∉P:=fun h=>d (j.cross h t)
 refine ⟨z,⟨t,d,u⟩,?_⟩
 rw [Set.union_sdiff_distrib,eraseEq nz,Set.union_sdiff_distrib,
  eraseEq (show a∉Q \ {z} from fun l=>na l.1)]
 have l:=p.reverse.terminal (fun h=>e (by have r:=p.reverse;rw [h] at r;cases r;rfl))
 exact unionConn l.preconnected (s.2 z).preconnected
  ⟨x,⟨j.fst,Ne.symm e⟩,j.snd,d.symm⟩

lemma Panel.on_right (p:Panel G a b S L x y Q M) (e:y≠b)
  (t:3≤ Q.ncard):∃ v∈Q∩Away x y,
  (G.induce ((S∩Away a b) \ {v})).Connected:= by
 obtain ⟨P,R,l,r,i,j,n,s,h,g,rfl⟩:=p
 have d:=h.group g i
 have w:=(h.rev.glance unionL i).rev
 obtain ⟨v,m,c⟩:=l.close_end w n j s t
 have ya:y≠a:=fun q=>n ((h.cross l.first (Or.inl (q▸j))).symm.trans q.symm)
 have f:b∉P∪Q:=fun u=>e (d.cross u r.last).symm
 have o:v∉R:=fun u=>m.2.2 (g.cross m.1 u)
 have k:a∉R:=fun u=>ya (d.cross (Or.inl l.first) u).symm
 have eq:((P∪(Q∪R))∩Away a b) \ {v} =
   (((P∪Q) \ {v}) \ {a})∪(R \ {b}):= by
  rw [← Set.union_assoc]
  ext z
  simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff,Away,Set.mem_ofPred_eq,Set.mem_singleton_iff]
  grind
 refine ⟨v,m,?_⟩
 rw [eq]
 have u:=r.terminal (by intro k;subst M;cases r;contradiction)
 exact unionConn c.preconnected u.preconnected
  ⟨y,⟨⟨Or.inr j,m.2.2.symm⟩,ya⟩,g.snd,e⟩

lemma Panel.choose (p:Panel G a b S L x y Q M) (e:2≤(L ++ u :: M).length)
  (t:3≤ Q.ncard):∃ v∈Q∩Away x y,
  (G.induce ((S∩Away a b) \ {v})).Connected:= by
 by_cases k:y=b
 ·have g:x≠a:= by
   intro m
   obtain ⟨P,R,l,r,_⟩:=p
   have f:L=[]:= by by_contra v;exact l.diff v m.symm
   have w:M=[]:= by by_contra v;exact r.diff v k
   simp [f,w] at e
  obtain ⟨v,i,j⟩:=p.rev.on_right g t
  exact ⟨_,⟨i.1,i.2.2,i.2.1⟩,by rw [away_comm];exact j⟩
 exact p.on_right k t

omit [Fintype V] in
lemma Panel.survives (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y) :
  (G.induce (S \ {v})).Connected:= by
 obtain ⟨P,R,l,r,m,j,_,s,h,g,rfl⟩:=p
 have t:v∉P:=fun u=>i.2.1 (h.cross u (Or.inl i.1))
 have u:v∉R:=fun q=>i.2.2 (g.cross i.1 q)
 rw [Set.union_sdiff_distrib,Set.union_sdiff_distrib,eraseEq t,
  eraseEq u]
 have c:=unionConn (s.2 v).preconnected r.conn.preconnected
  (show ((Q \ {v})∩R).Nonempty from ⟨y,⟨j,i.2.2.symm⟩,g.snd⟩)
 exact unionConn l.conn.preconnected c.preconnected
  ⟨_,h.fst,Or.inl ⟨m,i.2.1.symm⟩⟩

private def ActiveAt (L:List (Color V)) (i:ℕ):Prop :=
 ∃ P r Q,L=P ++ r :: Q∧P.length=i∧3≤ r.size

private def traceDrop (G:SimpleGraph V) (a b v:V) :=
 tag (snip G a b) a b ((inside G a b)ᶜ \ {v})

lemma trace_flip:traceDrop G b a v=(traceDrop G a b v).flip:= by
 rw [traceDrop,snip_rev,inside_flip];rfl

lemma farSide_inter (G:SimpleGraph V) (a b:V) :
  (inside G a b)ᶜ∩Away a b=farSide G a b:= by
 rw [farSide_eq]
 exact Set.inter_comm _ _

lemma Summit.pick {i:ℕ} (h:Summit G a b k) (p:Strip G a b L) (s:ActiveAt L i) :
  ∃ v∈farSide G a b,Through G a b (farSide G a b \ {v}) ∧
   Scar L i (traceDrop G a b v):= by
 obtain ⟨X,r,Y,rfl,rfl,m⟩:=s
 have len:=Chain.count_hinges p
 rw [h.marked] at len
 obtain ⟨x,y,Q,t,rfl⟩:=Chain.panel p
 obtain ⟨v,l,c⟩:=t.choose (u:=tag (snip G a b) x y Q) (by have:=h.net.many;omega) m
 have g:=t.member l
 have n:=h.link.2.2.1
 have w:¬ (snip G a b).Adj a b:=fun e=>e.2 (Or.inl ⟨rfl,rfl⟩)
 obtain ⟨T,o,q⟩:=middle (t.survives l) ⟨h.rail.left,g.2.1.symm⟩
  ⟨h.rail.right,g.2.2.symm⟩ n w
 rw [farSide_inter] at c g
 have d:T⊆farSide G a b \ {v}:=fun z j =>
  ⟨(farSide_inter G a b).subset ⟨(o j).1,q.1 j⟩,(o j).2⟩
 obtain ⟨r,u,f⟩:=q.2.2.1
 obtain ⟨z,i,j⟩:=q.2.2.2
 have e:farSide G a b \ {v}⊆Away a b:=diffSub.trans h.away.1.1
 exact ⟨v,g,⟨e,(snip_conn e).mp c,⟨r,d u,f.1⟩,z,d i,j.1⟩,t.scar l⟩

private def tint (G:SimpleGraph V) (a b:V):=tag (snip G a b) a b (band G a b)

lemma tint_rev:tint G b a=(tint G a b).flip:= by
 rw [tint,snip_rev,band_flip]
 rfl

lemma tint_of (h:imprint G a b=imprint H c d):tint G a b=tint H c d:= by
 have i:a∈band G a b:=Or.inl (Or.inl rfl)
 have j:b∈band G a b:=Or.inl (Or.inr rfl)
 obtain ⟨e,m,n,t,f⟩:=(tag_eq i j).mp h
 exact (tag_eq i j).mpr ⟨e,m,n,t,snip_matches f m n⟩

lemma trace_all (G:SimpleGraph V) (a b v:V) (i:v∈Away a b) :
  (inside G a b)ᶜ \ {v}={a,b}∪(farSide G a b \ {v}):= by
 have s:=pair_not_in (inside_sub (G:=G) (a:=a) (b:=b))
 rw [farSide_eq]
 ext z
 simp only [Set.mem_sdiff,Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_union,
  Set.mem_insert_iff,Away,Set.mem_ofPred_eq]
 have:=i.1
 have:=i.2
 grind

lemma Summit.reveal (h:Summit G a b k) (f:Summit H c d k) (m:Card G H v w e)
  (i:v∈farSide G a b) (t:Through G a b (farSide G a b \ {v})) :
  Summit H (e a) (e b) k∧w∈farSide H (e a) (e b) ∧
  ((imprint G a b=imprint H (e a) (e b) ∧
   traceDrop G a b v=traceDrop H (e a) (e b) w) ∨
   (traceDrop G a b v=tint H (e a) (e b) ∧
   tint G a b=traceDrop H (e a) (e b) w)):= by
 obtain ⟨q,j,p⟩:=h.place f m i t
 refine ⟨q,j,?_⟩
 have n:=h.away.1.1 i
 have r:=q.away.1.1 j
 have av:a∈(inside G a b)ᶜ \ {v}:=⟨h.rail.left,n.1.symm⟩
 have bv:b∈(inside G a b)ᶜ \ {v}:=⟨h.rail.right,n.2.symm⟩
 have ai:a∈band G a b:=Or.inl (Or.inl rfl)
 have bi:b∈band G a b:=Or.inl (Or.inr rfl)
 have onB:OnSet G H e (band G a b):=m.edges.mono (fun _ g l=>i (l▸g))
 have onC:OnSet G H e ((inside G a b)ᶜ \ {v}):=m.edges.mono (fun _ g=>g.2)
 rcases p with ⟨s,y⟩|⟨s,y⟩
 ·refine Or.inl ⟨(tag_eq ai bi).mpr ⟨e,rfl,rfl,?_,onB⟩,
   (tag_eq av bv).mpr ⟨e,rfl,rfl,?_,snip_matches onC rfl rfl⟩⟩
  ·rw [band,band,Set.image_union,Set.image_insert_eq,imgOne,s]
  rw [trace_all G a b v n,trace_all H (e a) (e b) w r,
   Set.image_union,Set.image_insert_eq,imgOne,y]
 refine Or.inr ⟨(tag_eq av bv).mpr ⟨e,rfl,rfl,?_,snip_matches onC rfl rfl⟩,
  (tag_eq ai bi).mpr ⟨e,rfl,rfl,?_,snip_matches onB rfl rfl⟩⟩
 ·rw [trace_all G a b v n,band,Set.image_union,Set.image_insert_eq,imgOne,s]
 rw [band,trace_all H (e a) (e b) w r,Set.image_union,Set.image_insert_eq,imgOne,y]

private def Sole (G:SimpleGraph V) (a b:V) (k:ℕ) :=
 ∀ x y,Summit G x y k→ SamePair x y a b

lemma Sole.rev (i:Sole G a b k):Sole G b a k :=
 fun x y l=>(i x y l).swap

lemma Summit.recover (h:Summit G a b k) (f:Summit H c d k)
  (s:Sole H c d k) (p:Problem G H) (l:imprint G a b=imprint H c d)
  (i:v∈farSide G a b) (t:Through G a b (farSide G a b \ {v})) :
  ∃ w∈farSide H c d,traceDrop G a b v=traceDrop H c d w ∨
   (imprint G a b=imprint H d c∧traceDrop G a b v=traceDrop H d c w):= by
 obtain ⟨σ,j⟩:=p.deck
 obtain ⟨e,z,u⟩:=extendCard (j v)
 obtain ⟨q,g,r⟩:=h.reveal f (show Card G H v (σ v) e from ⟨z,u⟩) i t
 rcases s _ _ q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·refine ⟨_,g,Or.inl ?_⟩
  rcases r with r|r
  ·exact r.2
  exact r.1.trans ((tint_of l).symm.trans r.2)
 rw [farSide_flip] at g
 refine ⟨_,g,?_⟩
 rcases r with r|r
 ·exact Or.inr r
 apply Or.inl
 rw [r.1,trace_flip (G:=H),← r.2,tint_of l,tint_rev]

lemma Summit.in_trace (h:Summit G a b k) (i:v∈farSide G a b)
  (t:Through G a b (farSide G a b \ {v})) :
  b∈part (snip G a b) ((inside G a b)ᶜ \ {v}) a:= by
 have m:=h.away.1.1 i
 exact snip_path t (fun _ p=>⟨fun l=>p.1 (Or.inr l),p.2⟩)
  ⟨h.rail.left,m.1.symm⟩ ⟨h.rail.right,m.2.symm⟩

lemma Summit.transfer (h:Summit G a b k) (_f:Summit H c d k)
  (q:Strip H c d M) (i:v∈farSide G a b) (j:w∈farSide H c d)
  (t:Through G a b (farSide G a b \ {v}))
  (l:traceDrop G a b v=traceDrop H c d w) :
  ∃ z,Scar M z (traceDrop G a b v):= by
 have n:=h.away.1.1 i
 have u:=h.in_trace i t
 obtain ⟨e,ea,eb,eq,s⟩:=(tag_eq (G:=snip G a b)
  (U:=(inside G a b)ᶜ \ {v}) ⟨h.rail.left,n.1.symm⟩ ⟨h.rail.right,n.2.symm⟩).mp l
 have p:d∈part (snip H c d) ((inside H c d)ᶜ \ {w}) c:= by
  have z:=imageMem e u
  rw [part_image s,eq,ea,eb] at z
  exact z
 rw [l]
 exact Chain.scar q (fun t=>j (Or.inr t)) p

lemma Summit.look {i:ℕ} (h:Summit G a b k) (f:Summit H c d k)
  (s:Sole H c d k) (p:Problem G H) (l:imprint G a b=imprint H c d)
  (m:Strip G a b L) (n:Strip H c d M) (u:ActiveAt L i) :
  ∃ z r,Scar L i r∧(Scar M z r∨(imprint G a b=imprint H d c∧Scar (mirror M) z r)):= by
 obtain ⟨v,j,t,x⟩:=h.pick m u
 obtain ⟨w,y,g|⟨g,o⟩⟩:=h.recover f s p l j t
 ·obtain ⟨z,hz⟩:=h.transfer f n j y t g
  exact ⟨_,_,x,Or.inl hz⟩
 obtain ⟨z,hz⟩:=h.transfer f.rev n.rev j (by rw [farSide_flip];exact y) t o
 exact ⟨_,_,x,Or.inr ⟨g,hz⟩⟩

lemma Summit.sizes (h:Summit G a b k) (f:Summit H c d k)
  (p:Problem G H) (m:Strip G a b L) (n:Strip H c d M) :
  L.length=M.length∧spanLen L=spanLen M:= by
 have j:=Chain.count_hinges m
 have g:=Chain.count_hinges n
 rw [h.marked] at j
 rw [f.marked,← core_size p.deck] at g
 have x:=Set.ncard_add_ncard_compl (inside G a b)
 have y:=Set.ncard_add_ncard_compl (inside H c d)
 rw [h.size] at x
 rw [f.size] at y
 have i:=Chain.span m
 have l:=Chain.span n
 omega
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
variable {i j:ℕ}

lemma Scar.in_order (h:Scar L i u) (f:Scar L j u):j≤ i:= by
 by_contra! t
 obtain ⟨P,c,Q,rfl,rfl,a,_⟩:=h
 obtain ⟨X,d,Y,h,rfl,g,_⟩:=f
 obtain ⟨r,N,rfl,k⟩:=a.lt g t
 rw [List.append_assoc,List.cons_append] at h
 obtain ⟨rfl,_⟩:=List.cons.inj (List.append_cancel_left h)
 exact (lt_irrefl _ k)

lemma Scar.one (h:Scar L i u) (f:Scar L j u):i=j :=
 Nat.le_antisymm (f.in_order h) (h.in_order f)

private def FewPlaces (L:List (Color V)):Prop :=
 ∀ i j k,ActiveAt L i→ ActiveAt L j→ ActiveAt L k→ i=j∨i=k∨j=k

omit [Fintype V] in
lemma few_of_two {D E:ℕ→ Prop}
  (l:∀ i,ActiveAt L i→ D i∨E i)
  (m:∀ i j,D i→ D j→ i=j)
  (n:∀ i j,E i→ E j→ i=j):FewPlaces L:= by
 intro i j k u v w
 have:=l i u
 have:=l j v
 have:=l k w
 grind

private def Dented (L M:List (Color V)) (i:ℕ) :=
 ∃ r j,Scar L i r∧Scar M j r

lemma Dented.one (h:Dented L M i) (f:Dented L M j) (n:L≠M)
  (len:L.length=M.length) (span:spanLen L=spanLen M):i=j:= by
 obtain ⟨_,_,p,q⟩:=h
 obtain ⟨_,_,v,t⟩:=f
 exact p.det q v t n len span
namespace Summit

lemma two (h:Summit G a b k) (f:Summit H c d k)
  (s:Sole H c d k) (p:Problem G H) (l:imprint G a b=imprint H c d)
  (m:Strip G a b L) (no:¬ Nonempty (G ≃g H)):FewPlaces L:= by
 obtain ⟨M,n⟩:=f.rail.chain f.bicon
 have mn:L≠M:=fun e=>no (h.attach f l m (e.symm▸n))
 obtain ⟨len,span⟩:=h.sizes f p m n
 apply few_of_two (D:=Dented L M)
  (E:=fun i=>imprint G a b=imprint H d c∧Dented L (mirror M) i)
 ·intro i u
  obtain ⟨z,r,g,t|⟨v,t⟩⟩:=h.look f s p l m n u
  ·exact Or.inl ⟨_,_,g,t⟩
  exact Or.inr ⟨v,_,_,g,t⟩
 ·exact fun _ _ a b=>a.one b mn len span
 rintro i j ⟨u,x⟩ ⟨_,y⟩
 have q:L≠mirror M:=fun e=>no (h.attach f.rev u m (e.symm▸(Strip.rev (show Strip H c d M from n))))
 exact x.one y q (by rw [mirror_len,len]) (by rw [span_mirror,span])

lemma few (h:Summit G a b k) (f:Summit H c d k)
  (s:Sole H c d k) (p:Problem G H)
  (m:Strip G a b L) (no:¬ Nonempty (G ≃g H)):FewPlaces L:= by
 by_cases l:imprint G a b=imprint H c d
 ·exact h.two f s p l m no
 by_cases r:imprint G a b=imprint H d c
 ·exact h.two f.rev s.rev p r m no
 apply few_of_two (D:=fun i=>Scar L i (tint H c d)) (E:=fun i=>Scar L i (tint H d c))
 ·intro i u
  obtain ⟨v,j,t,x⟩:=h.pick m u
  obtain ⟨σ,o⟩:=p.deck
  obtain ⟨e,z,w⟩:=extendCard (o v)
  obtain ⟨q,_,k⟩:=h.reveal f (show Card G H v (σ v) e from ⟨z,w⟩) j t
  rcases s _ _ q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact Or.inl ((k.resolve_left (fun i=>l i.1)).1▸x)
  exact Or.inr ((k.resolve_left (fun i=>r i.1)).1▸x)
 ·exact fun _ _ a b=>a.one b
 exact fun _ _ a b=>a.one b
end Summit
end OMA.SP

namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U W X Y:Set V} {e f σ:V≃V}

private def Requests (A B:Frame V) (U W:Set V) :=
 ∀ v∈U,∃ w∈W,A.Copy (U \ {v}) B (W \ {w})
section
omit [Fintype V]

lemma Requests.rev (f:A.Requests B U W):A.flip.Requests B.flip U W:= by
 intro v i
 obtain ⟨w,j,e,h,k⟩:=f v i
 exact ⟨w,j,e,h,k.reverse⟩

lemma Copy.turned (h:A.Only U x) (g:B.Only W y) (p:A.Copy U B W) :
  (A.turn x).Copy (U \ {x}) (B.turn y) (W \ {y}):= by
 obtain ⟨e,rfl,i⟩:=p
 have s:=(g.2 _ (imageMem e h.1)).mp ((i.right _ h.1).mpr ((h.2 _ h.1).mpr rfl))
 subst y
 refine ⟨e,by rw [imgDiff e.injective,imgOne],
  i.edges.mono diffSub,fun _ j=>i.left _ j.1,fun _ j=>i.edges _ h.1 _ j.1⟩

lemma Requests.turned (h:A.Only U x) (g:B.Only W y) (f:A.Requests B U W) :
  (A.turn x).Requests (B.turn y) (U \ {x}) (W \ {y}):= by
 intro v i
 obtain ⟨w,j,p⟩:=f v i.1
 have m:A.Only (U \ {v}) x:=⟨⟨h.1,Ne.symm i.2⟩,fun z k=>h.2 z k.1⟩
 have t:y≠w:= by
  obtain ⟨e,l,r⟩:=p
  have n:=l.subset (imageMem _ m.1)
  exact ((g.2 _ n.1).mp ((r.right _ m.1).mpr ((m.2 _ m.1).mpr rfl)))▸n.2
 have n:B.Only (W \ {w}) y:=⟨⟨g.1,t⟩,fun z k=>g.2 z k.1⟩
 exact ⟨_,⟨j,t.symm⟩,by rw [Set.sdiff_sdiff_comm,Set.sdiff_sdiff_comm (s:=W)];exact p.turned m n⟩
end
end OMA.SP.Frame
namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U W X Y:Set V} {e f σ:V≃V}

lemma Requests.hit (f:A.Requests B U W) (g:B.Requests A W U) (a:A.Big U S) (b:∀ Z⊆W,(B.g.induce Z).Connected→ Z.ncard≤ S.ncard)
  (u:¬ U⊆S) (i:v∈S) (m:A.Copy (U \ {v}) B (W \ {w})) :
  ∃ T,B.Big W T∧w∈T∧A.Copy S B T:= by
 obtain ⟨x,j,k⟩:=notSub.mp u
 obtain ⟨y,_,s⟩:=f x j
 obtain ⟨T,p,c,r⟩:=seen s.total_eq (Set.subset_sdiff_singleton a.sub k) a.conn
 have b':B.Big W T:=⟨p.trans diffSub,c,by rw [← r.card];exact b⟩
 obtain ⟨z,hz⟩:=conn_nonempty c
 obtain ⟨t,_,l⟩:=g z (b'.sub hz)
 have l1:=a.cap (t:=(A,S)) rfl t
 have l2:=b'.hit (t:=(A,S)) hz r.symm
 have l3:=a.hit (t:=(A,S)) i (Copy.refl _ _)
 have j:B.loss W w (A,S)≠0:= by
  unfold loss at *
  rw [l.total_eq] at l2
  rw [m.total_eq] at l3
  linarith
 obtain ⟨X,h,d,k,e⟩:=loss_witness j
 exact ⟨X,⟨d,k,by rw [e.card];exact b⟩,h,e.symm⟩

omit [Fintype V] in
lemma Only.lifted (h:A.Only U x) (g:B.Only W y) (d:B.g.Adj B.a y↔A.g.Adj A.a x)
  (r:(A.turn x).Copy (U \ {x}) (B.turn y) (W \ {y})):A.Copy U B W:= by
 obtain ⟨e,i,t⟩:=r
 obtain ⟨f,l,m⟩:=extend_point e x y (S:=U \ {x}) (fun n=>n.2 rfl)
  (by rw [i];exact fun n=>n.2 rfl)
 have im:f '' U=W:= by
  have p:insert x (U \ {x})=U:= by ext z;by_cases a:z=x <;> simp [a,h.1]
  rw [← p,Set.image_insert_eq,l,Set.image_congr m,i]
  ext z
  by_cases a:z=y <;> simp [a,g.1]
 have near (z) (u:z∈U):B.g.Adj (f x) (f z)↔A.g.Adj x z:= by
  by_cases a:z=x
  ·subst z;simp
  rw [l,m ⟨u,a⟩];exact t.right _ ⟨u,a⟩
 refine ⟨_,im,?_,?_,?_⟩
 ·intro z u v j
  by_cases a:z=x
  ·subst z;exact near _ j
  by_cases b:v=x
  ·subst v;rw [B.g.adj_comm,A.g.adj_comm];exact near _ u
  rw [m ⟨u,a⟩,m ⟨j,b⟩];exact t.edges _ ⟨u,a⟩ _ ⟨j,b⟩
 ·intro z u
  by_cases a:z=x
  ·subst z;rw [l];exact d
  rw [m ⟨u,a⟩];exact t.left _ ⟨u,a⟩
 intro z u
 rw [g.2 _ (im.subset (imageMem _ u)),h.2 _ u,← l,f.injective.eq_iff]

private structure Passage (A:Frame V) (S:Set V):Prop where
 free:¬ OMA.S_mse_23945_c2.HasK4Minor A.g
 conn:Bicon A.g
 ne:A.a≠A.b
 wall:ClosedIn A.g A.out S
 thru:∃ R,Through A.g A.a A.b R∧Disjoint R S
namespace Passage

omit [Fintype V] in
lemma rev (p:A.Passage S):A.flip.Passage S:= by
 obtain ⟨R,g,d⟩:=p.thru
 exact ⟨p.free,p.conn,p.ne.symm,by rw [flip_out];exact p.wall,R,g.flip,d⟩

omit [Fintype V] in
lemma advance (p:A.Passage S) (h:A.Only S x) (c:(A.g.induce S).Connected) :
  (A.turn x).Passage (S \ {x}):= by
 have i:=p.wall.1 h.1
 obtain ⟨T,f,d⟩:=p.thru
 have o:x∉T:=fun l=>disjL.mp d l h.1
 refine ⟨p.free,p.conn,i.1.symm,Only.close (A:=A) ⟨p.wall,c⟩ h,{A.b}∪T,⟨?_,
  f.2.2.2.meet.join (conn_single _ _) f.2.1,f.2.2.1.mono unionR,
  A.b,Or.inl rfl,((h.2 _ h.1).mpr rfl).symm⟩,?_⟩
 ·rintro z (rfl|l)
  ·exact ⟨p.ne.symm,i.2.symm⟩
  exact ⟨(f.1 l).1,fun e=>o ((show z=x from e)▸l)⟩
 apply disjL.mpr
 rintro z (rfl|l) j
 ·exact (p.wall.1 j.1).2 rfl
 exact disjL.mp d l j.1

omit [Fintype V] in
lemma inside (p:A.Passage S) (c:(A.g.induce S).Connected):Through A.g A.a A.b S :=
 piece_through p.conn p.ne ⟨p.wall,c⟩

omit [Fintype V] in
lemma choices (p:A.Passage S) (c:(A.g.induce S).Connected)
  (t:¬ ∃ y,A.Only S y):A.flip.Several S:= by
 obtain ⟨x,i,g⟩:=(p.inside c).2.2.2
 by_contra n
 refine t ⟨x,i,fun y j=>⟨fun f=>?_,fun e=>e.symm▸g⟩⟩
 by_contra e
 exact n ⟨y,j,x,i,e,f,g⟩

lemma bicon (p:A.Passage S) (c:(A.g.induce S).Connected):Bicon A.clipped.g:= by
 obtain ⟨T,f,d⟩:=p.thru
 intro z
 apply snip_connect (p.conn z)
 intro i j
 by_cases h:z∈T
 ·exact snip_path (p.inside c) (fun _ m g=>disjL.mp d h (g▸m)) i j
 exact snip_path f (fun _ m g=>h (g▸m)) i j

omit [Fintype V] in
lemma cut_path (h:Through A.g A.a A.b R):Through A.clipped.g A.a A.b R:= by
 obtain ⟨i,c,⟨x,u,g⟩,y,v,f⟩:=h
 exact ⟨i,(snip_conn i).mpr c,⟨x,u,(snip_edge (i u)).mpr g⟩,y,v,(snip_edge (i v)).mpr f⟩

omit [Fintype V] in
lemma track (p:A.Passage S) (c:(A.g.induce S).Connected) :
  Strand A.clipped.g A.a A.b (A.slab S):= by
 have i:=cut_path (A:=A) (p.inside c)
 refine ⟨Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),p.ne,?_,?_⟩
 ·rw [slab,show ({A.a,A.b}:Set V)={A.a}∪{A.b} by ext;simp [or_comm],Set.union_assoc]
  exact (i.2.2.1.mono unionR).meet.join (conn_single _ _)
   (i.2.2.2.meet.join (conn_single _ _) i.2.1)
 intro x hx u y g
 by_cases m:y∈({A.a,A.b}:Set V)
 ·exact Or.inl m
 exact Or.inr (p.wall.2 _ (hx.resolve_left (fun j=>j.elim u.1 u.2)) _
  ⟨fun e=>m (Or.inl e),fun e=>m (Or.inr e)⟩ g.1)

lemma multi {L:List (Color V)} (p:A.Passage S) (c:(A.g.induce S).Connected)
  (h:A.clipped.Read S L):2≤ L.length:= by
 obtain ⟨T,f,d⟩:=p.thru
 have n:L≠[]:=Chain.nonempty h p.ne
 by_contra! l
 have i:=Chain.length_one h (by have:=List.length_pos_iff.mpr n;omega)
 have j:Disjoint T (A.slab S):= by
  apply disjL.mpr
  intro x hx t
  have u:=f.1 hx
  exact t.elim (fun e=>e.elim u.1 u.2) (disjL.mp d hx)
 have eq:A.slab S∩Away A.a A.b=S :=
  setEq (fun _ u=>u.1.resolve_left (fun g=>g.elim u.2.1 u.2.2))
   (fun _ u=>⟨Or.inr u,p.wall.1 u⟩)
 obtain ⟨x,u,y,v,g⟩:=i.split (snip_free p.free) j (cut_path (A:=A) f)
  (p.track c).left (p.track c).right p.ne (fun g=>g.2 (Or.inl ⟨rfl,rfl⟩))
 rw [show A.clipped.slab S=A.slab S from rfl,eq] at u v g
 exact g (component_in (cut_path (A:=A) (p.inside c)).2.1 subRefl u v)
end Passage
end OMA.SP.Frame
namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U W X Y:Set V} {e f σ:V≃V}
 {L M:List (Color V)}
section
omit [Fintype V]

lemma Read.spun (l:A.clipped.Read U L):A.flip.clipped.Read U (mirror L):= by
 have g:A.flip.clipped=A.clipped.flip:= by
  change Frame.mk (snip A.g A.b A.a) A.b A.a=Frame.mk (snip A.g A.a A.b) A.b A.a
  rw [snip_rev]
 rw [g];exact l.rev

lemma Copy.unclip (f:A.clipped.Copy U B.clipped W) (p:U⊆A.out) (q:W⊆B.out) :
  A.Copy U B W:= by
 obtain ⟨e,i,g⟩:=f
 have m {x} (h:x∈U):=q (i.subset (imageMem _ h))
 refine ⟨_,i,?_,?_,?_⟩
 ·intro x hx y hy
  exact (snip_edge (m hy)).symm.trans ((g.edges _ hx _ hy).trans (snip_edge (p hy)))
 ·intro x hx
  exact (snip_edge (m hx)).symm.trans ((g.left _ hx).trans (snip_edge (p hx)))
 intro x hx
 exact (snip_edge (m hx)).symm.trans ((g.right _ hx).trans (snip_edge (p hx)))
end
end OMA.SP.Frame
namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}

lemma Card.core_iff (m:Card G H v w e):v∈core G↔w∈core H:= by
 rw [← m.at_v];exact core_match m.edges

lemma SamePair.eq_band (p:SamePair a b c d) (G:SimpleGraph V) :
  band G a b=band G c d:= by
 rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·rfl
 exact band_flip

lemma Summit.uncut (h:Summit G a b k) (f:Summit H c d k)
  (m:Card G H v w e) (i:v∈core G) (j:v∉band G a b) :
  ∃ x y,Summit H x y k∧e '' band G a b=band H x y:= by
 have g:=h.solid.image (m.edges.mono (fun _ p q=>j (q▸p)))
 apply f.capture g _ ((cardImg _ e.injective).trans h.count)
 intro r
 have t:=r ((core_match m.edges).mp i)
 exact j (by simpa using t)

lemma Summit.image (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (m:Card G H v w e) (i:v∈core G) (j:v∉band G a b) :
  e '' band G a b=band H c d:= by
 obtain ⟨x,y,q,t⟩:=h.uncut f m i j
 exact t.trans ((s _ _ q).eq_band H)

lemma Summit.hit (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (m:Card G H v c e):v∈({a,b}:Set V):= by
 have g:=m.core_iff.mpr f.link.1
 by_contra l
 have r:=h.image f s m g (fun j=>l (j.resolve_right (fun u=>u.1 g)))
 have t:e v∈band H c d:=Or.inl (Or.inl m.at_v)
 rw [← r] at t
 have d:v∈band G a b:= by simpa using t
 exact l (d.resolve_right (fun u=>u.1 g))

lemma Summit.poles (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (p:Problem G H) :
  Sole G a b k∧((∃ e,Card G H a c e)∧(∃ e,Card G H b d e) ∨
   (∃ e,Card G H a d e)∧∃ e,Card G H b c e):= by
 obtain ⟨σ,o⟩:=p.symm.deck
 obtain ⟨e,i,j⟩:=extendCard (o c)
 obtain ⟨g,r,u⟩:=extendCard (o d)
 have m:=(show Card H G c (σ c) e from ⟨i,j⟩).inverse
 have n:=(show Card H G d (σ d) g from ⟨r,u⟩).inverse
 have q {x y} (l:Summit G x y k):SamePair (σ c) (σ d) x y :=
  pair_mem (σ.injective.ne f.link.2.2.1) (l.hit f s m) (l.hit f.rev s.rev n)
 constructor
 ·intro x y t
  rcases (q h).rev with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact (q t).rev
  exact (q t).rev.swap
 rcases (q h).rev with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact Or.inl ⟨⟨_,m⟩,_,n⟩
 exact Or.inr ⟨⟨_,n⟩,_,m⟩

lemma Summit.showing (h:Summit G a b k) (p:Strip G a b L) (k:Seen L u) :
  ∃ v,Display G a b v u:= by
 obtain ⟨i,t,P,Q,rfl,m⟩:=k
 obtain ⟨v,X,Y,l,r,j,s⟩:=Chain.cut p
 rw [span_append] at t
 have ab:=l.diff (by intro e;rw [m.size,e] at i;change 2≤0 at i;omega)
 have vb:=r.diff (by intro e;rw [m.size,e] at t;change _≤_+0 at t;omega)
 have av:v∈Away a b:=⟨ab.symm,vb⟩
 obtain ⟨e,f,g⟩:=hem_both l r j s av
 have vv:v∈(inside G a b)ᶜ:=s.symm.subset (Or.inl j.fst)
 rw [m.size] at i t
 refine ⟨v,?_,fun w=>w.elim (fun a=>a.elim av.1 av.2) vv,by omega,by omega,?_⟩
 ·rw [← h.marked]
  exact ⟨vv,fun w=>vb (j.cross (e.subset w).1 r.last).symm⟩
 rw [e]
 exact Truncated.agree ⟨_,_,_,_,l,ab,rfl⟩ m

lemma Summit.seen (h:Summit G a b k) (p:Strip G a b L) (d:Display G a b v u) :
  Seen L u:= by
 obtain ⟨k,n,x,y,rfl⟩:=d
 rw [← h.marked] at k
 have s:v∈Away a b:=⟨fun e=>n (Or.inl (Or.inl e)),fun e=>n (Or.inl (Or.inr e))⟩
 obtain ⟨X,Y,l,r,e,j⟩:=h.rail.divide h.bicon ⟨k.1,s⟩ k.2
 obtain ⟨P,g⟩:=l.chain h.bicon
 obtain ⟨Q,f⟩:=r.chain h.bicon
 obtain ⟨w,i,t⟩:=hem_both g f j e s
 have eq:L=P ++ Q:= by apply Chain.unique p;rw [e];exact g.append f j
 change 2≤(hem G a b v).ncard∧(hem G a b v).ncard+2≤ spanLen L∧_
 refine ⟨x,by rw [eq,span_append];omega,P,Q,eq,_,_,_,_,g,l.ne,by rw [w]⟩

lemma Summit.echo (h:Summit G a b k) (f:Summit H c d k) (s':Sole H c d k) (p:Problem G H)
  (l:Strip G a b L) (r:Strip H c d M) :
  Echo (imprint G a b) L (imprint H c d) M:= by
 intro u t
 obtain ⟨v,q⟩:=h.showing l t
 obtain ⟨σ,o⟩:=p.deck
 obtain ⟨e,i,j⟩:=extendCard (o v)
 have m:Card G H v (σ v) e:=⟨i,j⟩
 have s:=h.image f s' m q.1 q.2.1
 have x:=exits_mark m q.2.1 q.2.2.1 s
 have y:=exits_mark m (a:=b) (b:=a) (by rw [band_flip];exact q.2.1) q.2.2.2.1
  (by rw [band_flip];exact s:e '' band G b a=band H c d)
 rcases pair_mem (e.injective.ne h.link.2.2.1) x y with ⟨g,o⟩|⟨g,o⟩
 ·obtain ⟨j,a⟩:=q.across m s g o
  exact Or.inl ⟨j,f.seen r a⟩
 obtain ⟨j,a⟩:=q.across m (c:=d) (d:=c) (by rw [band_flip (G:=H)];exact s) g o
 exact Or.inr ⟨j.trans imprint_rev,f.rev.seen r.rev a⟩
section
omit [Fintype V]

lemma Panel.start (p:Panel G a b S L x y Q M):x∈hinges G a b S:= by
 obtain ⟨P,R,l,r,_,_,_,_,j,_,rfl⟩:=p
 by_cases t:a=x
 ·subst a
  exact hinges_start _ _ (Or.inl j.fst)
 exact ⟨Or.inl j.fst,fun k=>(part_sub (part_rev (j.pass l.first t (Or.inr r.last) k))).2 rfl⟩

lemma Panel.crossing (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y) :
  v∉hinges G a b S:= by
 have j:=p.member i
 exact fun t=>t.2 ⟨_,subRefl,p.survives i,⟨p.word.first,j.2.1.symm⟩,p.word.last,j.2.2.symm⟩

lemma Panel.front (p:Panel G a b S L x y Q M) (i:a∈Q):a=x∧L=[]:= by
 obtain ⟨P,R,l,_,_,_,_,_,j,_⟩:=p
 have t:=j.cross l.first (Or.inl i)
 exact ⟨t,by by_contra k;exact l.diff k t⟩

lemma Panel.enclose (p:Panel G a b S L x y Q M) (s:Solid G T) (u:T⊆S)
  (i:x∈T) (j:y∈T):T⊆Q:= by
 obtain ⟨P,R,_,_,l,r,n,_,f,g,rfl⟩:=p
 have t:=f.rev.no_pass (u.trans_eq (unionSwap _ _)) (s.2 _) (Or.inl r) j n.symm
 exact g.no_pass t (s.2 _) l i n

lemma unchanged (i:¬ (a∈Q∧b∈Q)):OnSet (snip G a b) G (Equiv.refl V) Q:= by
 intro x u y j
 refine ⟨fun m=>⟨m,?_⟩,And.left⟩
 rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
 ·exact i ⟨u,j⟩
 exact i ⟨j,u⟩

lemma Solid.same (s:Solid G Q) (t:OnSet G H (Equiv.refl V) Q):Solid H Q:= by
 simpa only [Equiv.coe_refl,Set.image_id] using s.image t
end

private abbrev RunPanel (G:SimpleGraph V) (a b:V) (L:List (Color V)) (x y:V)
  (Q:Set V) (M:List (Color V)) :=
 Panel (snip G a b) a b (inside G a b)ᶜ L x y Q M

lemma Summit.ends (h:Summit G a b k) (p:RunPanel G a b L x y Q M) :
  x∈core G∧y∈core G∧¬ (a∈Q∧b∈Q):= by
 have t:=p.start
 have u:=p.rev.start
 rw [h.marked] at t
 rw [← snip_rev,← inside_flip,h.rev.marked] at u
 refine ⟨t,u,?_⟩
 rintro ⟨s,r⟩
 have l:=Chain.count_hinges p.word
 rw [h.marked,(p.front s).2] at l
 have e:=mirror_inj ((p.rev.front r).2.trans (show []=mirror ([]:List (Color V)) from rfl))
 rw [e] at l
 have:=h.net.many
 simp at l
 omega

lemma Summit.panel (h:Summit G a b k) (p:RunPanel G a b L x y Q M) :
  Link G x y∧¬ SamePair x y a b∧Q=band G x y ∧
   tag (snip G a b) x y Q=imprint G x y:= by
 obtain ⟨i,j,t⟩:=h.ends p
 have p':=p
 obtain ⟨P,R,_,_,l,r,n,m,_,_,_⟩:=p'
 have nc:¬ SamePair x y a b:= by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  ·exact t ⟨l,r⟩
  exact t ⟨r,l⟩
 have no:¬ (a∈band G x y∧b∈band G x y):=fun z =>
  nc (pair_mem h.link.2.2.1 (z.1.resolve_right (fun u=>u.1 h.link.1))
   (z.2.resolve_right (fun u=>u.1 h.link.2.1))).rev
 have non:band G x y⊆(inside G a b)ᶜ:= by
  rintro z ((w|w)|w) u
  ·exact u.1 (w.symm▸i)
  ·exact u.1 ((show z=y from w).symm▸j)
  exact nc (inside_unique w u)
 have g:Link G x y∧Q⊆band G x y:= by
  by_cases big:3≤ Q.ncard
  ·obtain ⟨z,v,o⟩:=spare_core h.net.many n
   have f:z∉Q:=fun w=>p.crossing ⟨w,o⟩ (by rw [h.marked];exact v)
   obtain ⟨c,d,k,s⟩:=(m.same (unchanged t)).lodged h.net v f big
   have u:=pair_mem n ((s l).resolve_right (fun u=>u.1 i)) ((s r).resolve_right (fun u=>u.1 j))
   rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact ⟨k,s⟩
   exact ⟨k.symm,by rw [band_flip];exact s⟩
  have v:=cardMono (insSub l (oneSub.mpr r))
  rw [cardTwo n] at v
  obtain ⟨f,ad⟩:=edge_pair_of_conn m.1 l r (by omega) n
  exact ⟨⟨i,j,n,Or.inl ad.1⟩,by rw [f];exact unionL⟩
 have u:=(g.1.block h.net.free h.net.conn h.net.many).1
 have e:Q=band G x y:=setEq g.2 (p.enclose
  (u.same (by intro z hz w hw;exact (unchanged no z hz w hw).symm))
   non (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)))
 exact ⟨g.1,nc,e,(tag_eq l r).mpr ⟨Equiv.refl _,rfl,rfl,(Set.image_id _).trans e,unchanged t⟩⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
variable {i j l:ℕ}

lemma Record.same (f:Record u L k) (g:Record u M l) (e:spanLen L=spanLen M)
  (s:Printed L) (t:Printed M):L=M:= by
 apply f.eq g
 have a {P Q:List (Color V)} {v w:ℕ} (i:Record u P v) (j:Record u Q w)
   (p:Printed Q) (q:spanLen P=spanLen Q):Q.length≤ P.length:= by
  by_contra! h
  obtain ⟨r,N,rfl,_⟩:=i.lt j h
  have l:=p.cut.2.least
  rw [List.length_cons] at l
  rw [span_append] at q
  omega
 exact le_antisymm (a g f s e.symm) (a f g t e)

lemma Dented.compare (f:Dented (u :: L) (r :: M) (i+1)) :
  u=r∨u.size< r.size:= by
 obtain ⟨z,j,⟨P,c,Q,e,o,a,_⟩,⟨X,d,Y,h,_,g,_⟩⟩:=f
 cases P with
 | nil=>simp at o
 | cons p P =>
  simp only [List.cons_append,List.cons.injEq] at e
  cases X with
  | nil =>
   simp only [List.nil_append,List.cons.injEq] at h
   obtain ⟨m,N,v,t⟩:=g.lt a (by simp)
   simp only [List.nil_append,List.cons.injEq] at v
   exact Or.inr (by rw [e.1,v.1,h.1];exact t)
  | cons x X =>
   simp only [List.cons_append,List.cons.injEq] at h
   have v:p=x:= by
    rcases lt_trichotomy (p :: P).length (x :: X).length with y|y|y
    ·obtain ⟨_,_,m,_⟩:=a.lt g y
     exact (List.cons.inj m).1.symm
    ·exact (List.cons.inj (a.eq g y)).1
    obtain ⟨_,_,m,_⟩:=g.lt a y
    exact (List.cons.inj m).1
   exact Or.inl (e.1.trans (v.trans h.1.symm))

lemma Dented.paired (s:Printed (u :: L)) (t:Printed (r :: M))
  (e:spanLen (u :: L)=spanLen (r :: M))
  (h:Dented (u :: L) (r :: M) 0) (f:Dented (u :: L) (r :: M) (i+1)) (o':Dented (r :: M) (u :: L) (j+1)):u :: L=r :: M:= by
 obtain ⟨z,j,⟨P,c,Q,o,v,a,b⟩,⟨X,d,Y,m,_,g,l⟩⟩:=h
 have n:P=[]:=List.eq_nil_of_length_eq_zero v
 subst P
 simp only [List.nil_append,List.cons.injEq] at o
 obtain ⟨o₁,o₂⟩:=o
 subst c Q
 cases X with
 | cons x X =>
  obtain ⟨w,R,q,i⟩:=a.lt g (by simp)
  simp only [List.nil_append,List.cons.injEq] at q
  simp only [List.cons_append,List.cons.injEq] at m
  have h:=f.compare
  rw [m.1,q.1] at h
  rcases h with h|h
  ·exact (i.ne (congrArg Color.size h.symm)).elim
  exact (lt_asymm i h).elim
 | nil =>
  simp only [List.nil_append,List.cons.injEq] at m
  obtain ⟨m₁,m₂⟩:=m
  subst d Y
  have k {p:Color V} {L:List (Color V)} (y:Printed (p :: L)):Printed (mirror L) :=
   (Printed.cut (L:=[p]) (M:=L) y).2.rev
  have eq:u=r:= by
   rcases f.compare with v|v
   ·exact v
   rcases o'.compare with w|w
   ·exact w.symm
   exact (lt_asymm v w).elim
  subst r
  change u.size-1+spanLen L=u.size-1+spanLen M at e
  rw [mirror_inj (b.same l (by rw [span_mirror,span_mirror];omega) (k s) (k t))]
end OMA.SP

namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U W X Y:Set V} {e f σ:V≃V}
 {L M:List (Color V)}

private structure Exchange (A B:Frame V) (U W:Set V):Prop where
 size:U.ncard=W.ncard
 forward:A.Requests B U W
 backward:B.Requests A W U
section
omit [Fintype V]

lemma Exchange.symm (f:A.Exchange B U W):B.Exchange A W U :=
 ⟨f.size.symm,f.backward,f.forward⟩

lemma Exchange.rev (f:A.Exchange B U W):A.flip.Exchange B.flip U W :=
 ⟨f.size,f.forward.rev,f.backward.rev⟩

lemma Copy.slab_match (h:A.Copy U B W) (s:U⊆A.out) (t:W⊆B.out)
  (n:A.a≠A.b) (m:B.a≠B.b) (i:B.g.Adj B.a B.b↔A.g.Adj A.a A.b) :
  ∃ e:V≃V,e A.a=B.a∧e A.b=B.b∧e '' A.slab U=B.slab W ∧
   OnSet A.g B.g e (A.slab U):= by
 obtain ⟨f,l,r⟩:=h
 obtain ⟨e,a,b,v⟩:=extend_two f s (l.subset.trans t) n m
 have g:A.Fits B e U:= by
  constructor
  ·intro x u y w
   rw [v u,v w]
   exact r.edges _ u _ w
  ·intro x u
   rw [v u]
   exact r.left _ u
  intro x u
  rw [v u]
  exact r.right _ u
 have q:=stamp_of a b ((Set.image_congr v).trans l) i g
 exact ⟨e,a,b,q.full,q.2.2.2⟩

lemma Copy.clip (h:A.Copy U B W) (s:U⊆A.out) (t:W⊆B.out) :
  A.clipped.Copy U B.clipped W:= by
 obtain ⟨e,rfl,g⟩:=h
 have l {x} (i:x∈U):=t (imageMem e i)
 refine ⟨_,rfl,?_,?_,?_⟩
 ·intro x i y j
  exact (snip_edge (l j)).trans ((g.edges _ i _ j).trans (snip_edge (s j)).symm)
 ·intro x i
  exact (snip_edge (l i)).trans ((g.left _ i).trans (snip_edge (s i)).symm)
 intro x i
 exact (snip_edge (l i)).trans ((g.right _ i).trans (snip_edge (s i)).symm)

lemma slab_delete (i:v∈U) (s:U⊆A.out):A.slab (U \ {v})=A.slab U \ {v}:= by
 rw [slab,slab,Set.union_sdiff_distrib,
  eraseEq (show v∉({A.a,A.b}:Set V) from
   fun h=>h.elim (s i).1 (s i).2)]

lemma Copy.show_clip (h:A.Copy (U \ {v}) B (W \ {w}))
  (p:A.Passage U) (q:B.Passage W) (i:v∈U) (j:w∈W) :
  ∃ e:V≃V,e A.a=B.a∧e A.b=B.b∧e '' (A.slab U \ {v})=B.slab W \ {w} ∧
   OnSet A.clipped.g B.clipped.g e (A.slab U \ {v}):= by
 have l:U \ {v}⊆A.out:=diffSub.trans p.wall.1
 have r:W \ {w}⊆B.out:=diffSub.trans q.wall.1
 rw [← slab_delete i p.wall.1,← slab_delete j q.wall.1]
 exact (h.clip l r).slab_match l r p.ne q.ne (iff_of_false
  (fun g=>g.2 (Or.inl ⟨rfl,rfl⟩)) (fun g=>g.2 (Or.inl ⟨rfl,rfl⟩)))
end

lemma Passage.loose (p:A.Passage U) (f:¬ (A.g.induce U).Connected) (i:v∈U) :
  A.b∈part A.clipped.g (A.slab U \ {v}) A.a:= by
 have k:¬ U⊆part A.g A.out v:= by
  intro s
  have e:=setEq s (p.wall.step i)
  exact f (by rw [e];exact part_conn _ (p.wall.1 i))
 obtain ⟨x,j,n⟩:=notSub.mp k
 have m:=p.wall.1 i
 exact snip_path (piece_through p.conn p.ne (part_piece A.g (p.wall.1 j)))
  (fun _ l=>⟨Or.inr (p.wall.step j l),fun e=>n (part_rev (e▸l))⟩)
  ⟨Or.inl (Or.inl rfl),m.1.symm⟩ ⟨Or.inl (Or.inr rfl),m.2.symm⟩

lemma Requests.conn (f:A.Requests B U W) (p:A.Passage U) (q:B.Passage W)
  (c:(A.g.induce U).Connected):(B.g.induce W).Connected:= by
 obtain ⟨L,l⟩:=(p.track c).chain (p.bicon c)
 have n:=p.multi c (L:=L) l
 have k:=Chain.count_hinges l
 have t:¬ hinges A.clipped.g A.a A.b (A.slab U)⊆{A.a,A.b}:= by
  intro s
  have m:=cardMono s
  rw [cardTwo p.ne] at m
  change (hinges A.clipped.g A.a A.b (A.slab U)).ncard=L.length+1 at k
  omega
 obtain ⟨v,i,j⟩:=notSub.mp t
 have r:=i.1.resolve_left j
 obtain ⟨w,o,h⟩:=f _ r
 obtain ⟨e,ea,eb,d,m⟩:=h.show_clip p q r o
 by_contra no
 have u:=q.loose no o
 rw [← eb,← ea,← d,← part_image m] at u
 exact i.2 (by simpa using u)
end OMA.SP.Frame
namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U W X Y:Set V} {e f σ:V≃V}

lemma Exchange.le (f:A.Exchange B U W)
  (n:¬ (A.g.induce U).Connected) (nn:¬ (B.g.induce W).Connected) (u:U.Nonempty) (t:Test V) :
  A.total U t≤ B.total W t:= by
 obtain ⟨S,a⟩:=big_exists A u
 have b:∀ Z⊆W,(B.g.induce Z).Connected→ Z.ncard≤ S.ncard:= by
  intro Z i c
  obtain ⟨z,d,o⟩:=notSub.mp (show ¬ W⊆Z from fun h=>nn
   (by rw [setEq h i];exact c))
  obtain ⟨x,_,e,j,r⟩:=f.backward z d
  have m:=Set.subset_sdiff_singleton i o
  have k:=a.bound (e '' Z) ((Set.image_mono m).trans (j.subset.trans diffSub))
   ((r.edges.mono m).iso.some.connected_iff.mp c)
  rwa [cardImg _ e.injective] at k
 have l:¬ U⊆S:=fun i=>n ((setEq a.sub i)▸a.conn)
 obtain ⟨v,i,m⟩:=Set.exists_min_image S (fun x=>A.loss S x t) (finSet _)
  (conn_nonempty a.conn)
 obtain ⟨w,_,h⟩:=f.forward v (a.sub i)
 obtain ⟨T,z,j,e,d,r⟩:=f.forward.hit f.backward a b l i h
 obtain ⟨x,hx,rfl⟩:=d.symm.subset j
 have q:=m x hx
 have e1:A.Copy S B T:=⟨_,d,r⟩
 have e2:A.Copy (S \ {x}) B (T \ {e x}) :=
  ⟨e,by rw [imgDiff e.injective,imgOne,d],r.mono diffSub⟩
 have k:A.loss S x t=B.loss W (e x) t:= by
  rw [z.loss j,loss,loss,e1.total_eq,e2.total_eq]
 rw [k,← a.loss i,loss,loss,h.total_eq] at q
 exact sub_le_sub_iff_right _ |>.mp q

lemma Exchange.disconnected (f:A.Exchange B U W) (n:¬ (A.g.induce U).Connected)
  (nn:¬ (B.g.induce W).Connected) (u:U.Nonempty):A.Copy U B W:= by
 have g:W.Nonempty:= by
  obtain ⟨x,h⟩:=u
  obtain ⟨y,j,_⟩:=f.forward x h
  exact ⟨y,j⟩
 have h:∀ t,A.total U t=B.total W t :=
  fun t=>le_antisymm (f.le n nn u t) (f.symm.le nn n g t)
 obtain ⟨m,r⟩:=embed_totals A B _ _ h
 obtain ⟨e,w⟩:=Equiv.Perm.exists_extending_pair (fun x:↥U=>(x:V)) (fun x=>m x)
  Subtype.val_injective (fun x y i=>Subtype.ext (r.inj x.2 y.2 i))
 have d:Set.EqOn e m U:=fun x i=>w ⟨x,i⟩
 have s:e '' U⊆W:=(Set.image_congr d).subset.trans (Set.mapsTo_iff_image_subset.mp r.maps)
 refine ⟨e,eqOfCard s
  (by rw [cardImg U e.injective,f.size]),⟨?_,?_,?_⟩⟩
 ·intro x i y j
  rw [d i,d j]
  exact r.fit.edges _ i _ j
 ·intro x i
  rw [d i]
  exact r.fit.left _ i
 intro x i
 rw [d i]
 exact r.fit.right _ i
section
omit [Fintype V]

lemma Requests.only (h:A.Requests B U W) (p:B.Passage W)
  (d:(B.g.induce W).Connected) (i:A.Only U x):∃ y,B.Only W y:= by
 obtain ⟨y,t,e,u,r⟩:=h x i.1
 have f (z) (j:z∈W) (g:B.g.Adj B.b z):z=y:= by
  by_contra n
  obtain ⟨v,k,rfl⟩:=u.symm.subset ⟨j,n⟩
  exact k.2 ((i.2 _ k.1).mp ((r.right _ k).mp g))
 obtain ⟨w,j,k⟩:=(p.inside d).2.2.2
 exact ⟨_,t,fun z l=>⟨f z l,fun m=>(m.trans (f _ j k).symm).symm▸k⟩⟩

lemma Requests.adj (h:A.Requests B U W) (p:A.Passage U) (q:B.Passage W)
  (c:(A.g.induce U).Connected) (d:(B.g.induce W).Connected)
  (i:A.Only U x) (j:B.Only W y):B.g.Adj B.a y↔A.g.Adj A.a x:= by
 by_cases w:∃ z∈U,z≠x
 ·obtain ⟨z,k,n⟩:=w
  obtain ⟨_,_,e,g,r⟩:=h z k
  have m:x∈U \ {z}:=⟨i.1,n.symm⟩
  have l:=(j.2 _ (g.subset (imageMem _ m)).1).mp
   ((r.right _ m).mpr ((i.2 _ i.1).mpr rfl))
  rw [← l];exact r.left _ m
 obtain ⟨b',_,e,g,_⟩:=h _ i.1
 obtain ⟨z,k,f⟩:=(p.inside c).2.2.1
 obtain ⟨r,l,u⟩:=(q.inside d).2.2.1
 have one {a} (i:a∈U):a=x:= by by_contra n;exact w ⟨_,i,n⟩
 have two {a b} (i:a∈W) (j:b∈W):a=b:= by
  have k {z} (l:z∈W):z=b':= by
   by_contra n
   obtain ⟨_,t,_⟩:=g.symm.subset ⟨l,n⟩
   exact t.2 (one t.1)
  exact (k i).trans (k j).symm
 exact iff_of_true ((two l j.1)▸u) ((one k)▸f)
end

lemma Exchange.turned (h:A.Exchange B U W) (i:A.Only U x) (j:B.Only W y) :
  (A.turn x).Exchange (B.turn y) (U \ {x}) (W \ {y}):= by
 refine ⟨?_,h.forward.turned i j,h.backward.turned j i⟩
 exact Nat.add_right_cancel ((cardErase i.1 (finSet _)).trans
  (h.size.trans (cardErase j.1 (finSet _)).symm))
end OMA.SP.Frame
namespace OMA.SP.Frame
variable {V:Type} [Fintype V] {A B C:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z u:V} {P Q R T S U W X Y:Set V} {e f σ:V≃V}
 {L M N:List (Color V)} {i:ℕ}

lemma Requests.dented (f:A.Requests B U W) (p:A.Passage U) (q:B.Passage W)
  (l:A.clipped.Read U L) (m:B.clipped.Read W M) (h:ActiveAt L i):Dented L M i:= by
 obtain ⟨X,r,Y,rfl,rfl,j⟩:=h
 obtain ⟨x,y,Q,t,rfl⟩:=Chain.panel (G:=A.clipped.g) (a:=A.a) (b:=A.b)
  (S:=A.slab U) l
 have d:¬ Q⊆({x,y}:Set V):= by
  intro s
  have:=(cardMono s).trans (show ({x,y}:Set V).ncard≤2 from erased_size (x,y))
  change 3≤ Q.ncard at j
  omega
 obtain ⟨v,hv,n⟩:=notSub.mp d
 have a:v∈Q∩Away x y:=⟨hv,fun e=>n (Or.inl e),fun e=>n (Or.inr e)⟩
 have r:=t.member a
 have b:v∈U:=r.1.resolve_left (fun z=>z.elim r.2.1 r.2.2)
 obtain ⟨w,g,o⟩:=f _ b
 obtain ⟨e,c,d,h,z⟩:=o.show_clip p q b g
 have k:A.a∈A.slab U \ {v}:=⟨Chain.first l,r.2.1.symm⟩
 have u:A.b∈A.slab U \ {v}:=⟨Chain.last l,r.2.2.symm⟩
 have i:=imageMem e (component_in (t.survives a) subRefl k u)
 rw [part_image z,c,d,h] at i
 obtain ⟨y,s⟩:=Chain.scar (G:=B.clipped.g) (a:=B.a) (b:=B.b)
  (S:=B.slab W) m (Or.inr g) i
 refine ⟨_,y,t.scar a,?_⟩
 rw [(tag_eq (G:=A.clipped.g) (H:=B.clipped.g) k u).mpr ⟨e,c,d,h,z⟩]
 exact s

lemma Passage.high_end (p:A.Passage U) (c:(A.g.induce U).Connected)
  (l:A.clipped.Read U L) (s:¬ ∃ x,A.flip.Only U x) :
  ∃ r N,L=r :: N∧3≤ r.size:= by
 obtain ⟨x,hx,y,hy,xy,i,j⟩:=p.rev.choices c s
 cases L with
 | nil=>exact (Chain.nonempty l p.ne rfl).elim
 | cons r N =>
  have k:=Chain.first_big (L:=[r]) (M:=N) l rfl
   ((snip_edge (p.wall.1 hx)).mpr i) ((snip_edge (p.wall.1 hy)).mpr j)
   (Or.inr hx) (Or.inr hy) xy
  change 2≤ r.size - 1+0 at k
  exact ⟨_,_,rfl,by omega⟩

lemma Passage.high_rear (p:A.Passage U) (c:(A.g.induce U).Connected)
  (l:A.clipped.Read U L) (s:¬ ∃ x,A.Only U x):∃ i,ActiveAt L (i+1):= by
 obtain ⟨r,N,h,v⟩:=p.rev.high_end c l.spun s
 have e:L=mirror N ++ [r.flip]:= by
  rw [← mirror_mirror L,h]
  simp [mirror]
 have b:=p.multi c l
 rw [e,List.length_append,mirror_len,List.length_singleton] at b
 exact ⟨N.length-1,_,_,[],e,by rw [mirror_len];omega,by rw [Color.size_flip];exact v⟩

lemma Passage.slab_ncard (p:A.Passage U):(A.slab U).ncard=2+U.ncard:= by
 rw [slab,Set.ncard_union_eq (disjL.mpr fun _ v i =>
  v.elim (p.wall.1 i).1 (p.wall.1 i).2),cardTwo p.ne]

lemma Exchange.busy (f:A.Exchange B U W) (p:A.Passage U) (q:B.Passage W)
  (c:(A.g.induce U).Connected) (d:(B.g.induce W).Connected)
  (s:¬ ∃ x,A.flip.Only U x) (t:¬ ∃ x,A.Only U x):A.Copy U B W:= by
 obtain ⟨L,l⟩:=(p.track c).chain (p.bicon c)
 obtain ⟨M,m⟩:=(q.track d).chain (q.bicon d)
 obtain ⟨x,R,rfl,h⟩:=p.high_end c (L:=L) l s
 obtain ⟨y,S,rfl,_⟩:=q.high_end d (L:=M) m (by
  rintro ⟨z,i⟩;exact s (f.backward.rev.only p.rev c i))
 obtain ⟨i,a⟩:=p.high_rear c (L:=x :: R) l t
 obtain ⟨j,b⟩:=q.high_rear d (L:=y :: S) m (by
  rintro ⟨z,i⟩;exact t (f.backward.only p c i))
 have eq:spanLen (x :: R)=spanLen (y :: S):=Nat.add_right_cancel
  ((Chain.span l).trans (p.slab_ncard.trans
   ((congrArg (2+·) f.size).trans (q.slab_ncard.symm.trans (Chain.span m).symm))))
 have u:=Dented.paired ⟨_,_,_,_,l⟩ ⟨_,_,_,_,m⟩ eq
  (f.forward.dented p q l m ⟨[],_,_,rfl,rfl,h⟩) (f.forward.dented p q l m a)
  (f.backward.dented q p m l b)
 rw [u] at l
 exact (Read.copy (A:=A.clipped) (B:=B.clipped) l m p.wall.1 q.wall.1).unclip p.wall.1 q.wall.1

theorem Exchange.copy (f:A.Exchange B U W) (p:A.Passage U) (q:B.Passage W) :
  A.Copy U B W:= by
 induction card:U.ncard generalizing A B U W with
 | zero =>
  have m:=f.size.symm.trans card
  rw [Set.ncard_eq_zero] at card m
  rw [card,m]
  exact ⟨Equiv.refl _,Set.image_id _,⟨fun _ h=>h.elim,fun _ h=>h.elim,fun _ h=>h.elim⟩⟩
 | succ n ih =>
  by_cases c:(A.g.induce U).Connected
  ·have d:=f.forward.conn p q c
   have step {C D:Frame V} (i:C.Exchange D U W) (r:C.Passage U) (s:D.Passage W)
     (k:(C.g.induce U).Connected) (b:(D.g.induce W).Connected)
     (t:∃ x,C.Only U x):C.Copy U D W:= by
    obtain ⟨x,h⟩:=t
    obtain ⟨y,g⟩:=i.forward.only s b h
    apply h.lifted g (i.forward.adj r s k b h g)
    apply ih (i.turned h g) (r.advance h k) (s.advance g b)
    have:=cardErase h.1 (finSet _)
    omega
   by_cases t:∃ x,A.Only U x
   ·exact step f p q c d t
   by_cases s:∃ x,A.flip.Only U x
   ·obtain ⟨e,i,m⟩:=step f.rev p.rev q.rev c d s
    exact ⟨_,i,m.reverse⟩
   exact f.busy p q c d s t
  exact f.disconnected c (mt (f.backward.conn q p) c)
   ((cardPos (finSet _)).mp (by omega))
end OMA.SP.Frame
namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}

private def JointAt (G:SimpleGraph V) (a b v:V):=v∈core G∧v∉band G a b

lemma JointAt.rev (j:JointAt G a b v):JointAt G b a v :=
 ⟨j.1,by rw [band_flip];exact j.2⟩

lemma JointAt.away (j:JointAt G a b v):v∈Away a b :=
 ⟨fun i=>j.2 (Or.inl (Or.inl i)),fun i=>j.2 (Or.inl (Or.inr i))⟩

lemma JointAt.pos (j:JointAt G a b v):0<(hem G a b v).ncard :=
 (cardPos (finSet _)).mpr ⟨_,hem_start j.2⟩

private def Tick (L:List (Color V)) (i:ℕ) :=
 ∃ X Y,L=X ++ Y∧spanLen X=i
namespace Summit

lemma ticking (h:Summit G a b k) (p:Strip G a b L) (j:JointAt G a b v) :
  Tick L (hem G a b v).ncard ∧
   spanLen L=(hem G a b v).ncard+(hem G b a v).ncard:= by
 have i:=j.1
 rw [← h.marked] at i
 obtain ⟨X,Y,l,r,e,d⟩:=h.rail.divide h.bicon ⟨i.1,j.away⟩ i.2
 obtain ⟨P,g⟩:=l.chain h.bicon
 obtain ⟨Q,f⟩:=r.chain h.bicon
 obtain ⟨_,m,n⟩:=hem_both g f d e j.away
 have t:L=P ++ Q:= by apply Chain.unique p;rw [e];exact g.append f d
 exact ⟨⟨_,_,t,m.symm⟩,by rw [t,span_append,m,n]⟩

lemma ticking_iff {i:ℕ} (h:Summit G a b k) (p:Strip G a b L) (g:0< i)
  (f:i< spanLen L):Tick L i↔∃ v,JointAt G a b v∧(hem G a b v).ncard=i:= by
 constructor
 ·rintro ⟨X,Y,rfl,rfl⟩
  obtain ⟨v,P,Q,l,r,j,s⟩:=Chain.cut p
  have n:=l.diff (by rintro rfl;exact Nat.lt_irrefl _ g)
  have w:=r.diff (by rintro rfl;rw [List.append_nil] at f;omega)
  have t:v∈(inside G a b)ᶜ:=s.symm.subset (Or.inl j.fst)
  have k:=hem_both l r j s ⟨n.symm,w⟩
  refine ⟨v,⟨?_,fun u=>u.elim (fun a=>a.elim n.symm w) t⟩,k.2.1⟩
  rw [← h.marked]
  exact ⟨t,fun m=>w (j.cross (k.1.subset m).1 r.last).symm⟩
 rintro ⟨v,j,rfl⟩
 exact (h.ticking p j).1

lemma ordered (h:Summit G a b k) (j:JointAt G a b v) (_i:JointAt G a b w)
  (n:w∉hem G a b v) (l:v≠w) :
  (hem G a b v).ncard<(hem G a b w).ncard:= by
 have u:hem G a b v⊆hem G a b w:=component_in
  (part_conn _ (part_sub (hem_start j.2))) (Set.subset_sdiff_singleton
   (part_sub.trans diffSub) n) (hem_start j.2)
 have r:v∈(inside G a b)ᶜ:=fun d=>j.2 (Or.inr d)
 obtain ⟨z,y,o,p,t,g⟩:=part_cross h.rail.conn h.rail.left r (hem_start j.2)
  (fun m=>(part_sub m).2 rfl)
 have e:o=v:= by by_contra k;exact t (part_edge y ⟨p,k⟩ g)
 refine cardLt ⟨u,fun f=>t (f (part_edge (u y) ⟨p,e.symm▸l⟩ g))⟩

lemma inject (h:Summit G a b k) (j:JointAt G a b v) (i:JointAt G a b w)
  (e:(hem G a b v).ncard=(hem G a b w).ncard):v=w:= by
 by_contra l
 have f:=h.ordered j i
 have r:=h.ordered i j
 have y:w∈hem G a b v:= by by_contra n;exact (f n l).ne e
 have z:v∈hem G a b w:= by by_contra n;exact (r n (Ne.symm l)).ne e.symm
 have d:b∉hem G a b v:=(show v∈hinges (snip G a b) a b (inside G a b)ᶜ by
  rw [h.marked];exact j.1).2
 obtain ⟨_,q,t,m,o,g⟩:=part_cross h.rail.conn h.rail.left h.rail.right
  (show a∈hem G a b v∪hem G a b w from Or.inl (hem_start j.2))
  (fun e=>e.elim d (show w∈hinges (snip G a b) a b (inside G a b)ᶜ by
   rw [h.marked];exact i.1).2)
 have u:t≠v:=fun k=>o (Or.inr (k.symm▸z))
 have r:t≠w:=fun k=>o (Or.inl (k.symm▸y))
 exact o (q.imp (fun e=>part_edge e ⟨m,u⟩ g) (fun e=>part_edge e ⟨m,r⟩ g))
end Summit

private def Shows (G:SimpleGraph V) (a b v:V) :=
 2≤(hem G a b v).ncard∧2≤(hem G b a v).ncard

lemma Shows.moves (j:JointAt G a b v) (l:Link G a b)
  (m:Card G H v w e) (r:e '' band G a b=band H c d) (t:Shows G a b v) :
  SamePair (e a) (e b) c d:= by
 exact pair_mem (e.injective.ne l.2.2.1) (exits_mark m j.2 t.1 r)
  (exits_mark m j.rev.2 t.2 (by rw [band_flip];exact r))

lemma hem_match (m:Card G H v w e) (r:e '' band G a b=band H c d)
  (i:e a=c) (j:e b=d) :
  (hem G a b v).ncard=(hem H c d w).ncard:= by
 rw [← hem_image m r i j,cardImg _ e.injective]
namespace Summit

lemma matching (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (p:Problem G H) (q:Strip G a b L) (u:Strip H c d M)
  (m:Card G H v w e) (j:JointAt G a b v) :
  JointAt H c d w∧((hem G a b v).ncard=(hem H c d w).ncard ∨
   (hem G a b v).ncard=(hem H d c w).ncard):= by
 have r:=h.image f s m j.1 j.2
 have l:JointAt H c d w:=⟨m.core_iff.mp j.1,by rw [← r,← m.at_v];simpa using j.2⟩
 refine ⟨l,?_⟩
 have o:e '' band G a b=band H d c:= by rw [band_flip (G:=H)];exact r
 have ha:=(h.ticking q j).2
 have hb:=(f.ticking u l).2
 have k:=(h.sizes f p q u).2
 have g (t:SamePair (e a) (e b) c d) :
   (hem G a b v).ncard=(hem H c d w).ncard ∨
   (hem G a b v).ncard=(hem H d c w).ncard:= by
  rcases t with ⟨x,y⟩|⟨x,y⟩
  ·exact Or.inl (hem_match m r x y)
  exact Or.inr (hem_match m o x y)
 by_cases z:Shows G a b v
 ·exact g (z.moves j h.link m r)
 by_cases t:Shows H c d w
 ·apply g
  rcases t.moves l f.link m.inverse (c:=a) (d:=b) (by rw [← r];simp) with ⟨x,y⟩|⟨x,y⟩
  ·exact Or.inl ⟨(e.symm_apply_eq.mp x).symm,(e.symm_apply_eq.mp y).symm⟩
  exact Or.inr ⟨(e.symm_apply_eq.mp y).symm,(e.symm_apply_eq.mp x).symm⟩
 have:=j.pos
 have:=l.pos
 have:=j.rev.pos
 have:=l.rev.pos
 unfold Shows at z t
 omega

lemma missing {i:ℕ} (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (p:Problem G H) (q:Strip G a b L) (u:Strip H c d M)
  (ip:0< i) (it:i< spanLen L) (g:Tick L i) (n:¬ Tick M i) :
  Tick M (spanLen L - i)∧¬ Tick L (spanLen L - i):= by
 obtain ⟨σ,y⟩:=p.deck
 have z:=(h.sizes f p q u).2
 obtain ⟨v,j,r⟩:=(h.ticking_iff q ip it).mp g
 obtain ⟨e,x,b⟩:=extendCard (y v)
 obtain ⟨l,t⟩:=h.matching f s p q u ⟨x,b⟩ j
 have i':=(f.ticking u l).1
 have ha:=(f.ticking u l).2
 have w:(hem H c d (σ v)).ncard≠i:=fun o=>n (o▸i')
 have k':(hem H c d (σ v)).ncard=spanLen L - i:= by omega
 refine ⟨k'▸i',?_⟩
 intro m
 obtain ⟨o,dd,k⟩:=(h.ticking_iff q (i:=spanLen L - i) (by omega) (by omega)).mp m
 obtain ⟨e',x',b'⟩:=extendCard (y o)
 obtain ⟨l',t'⟩:=h.matching f s p q u ⟨x',b'⟩ dd
 have a':=(f.ticking u l').2
 have w':(hem H c d (σ o)).ncard≠i:=fun y=>n (y▸(f.ticking u l').1)
 have e:=σ.injective (f.inject l l' (by omega))
 subst o
 omega
end Summit
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

private structure Row (G:SimpleGraph V) (a b:V) (S:Set V) (L:List (Color V)) (x:V)
  (P Q:Set V):Prop where
 first:Chain G a x P L
 next:(G.induce Q).Connected
 last:b∈Q
 gap:Joint G x P Q
 all:S=P∪Q
namespace Row
section
omit [Fintype V]

lemma conn (h:Row G a b S L x P Q):(G.induce S).Connected:= by
 rw [h.all]
 exact unionConn h.first.conn.preconnected h.next.preconnected
  ⟨_,h.gap.fst,h.gap.snd⟩

lemma start (h:Row G a b S L x P Q):a∈S :=
 h.all.symm.subset (Or.inl h.first.first)

lemma finish (h:Row G a b S L x P Q):b∈S :=
 h.all.symm.subset (Or.inr h.last)

lemma image (h:Row G a b S L x P Q) (m:OnSet G H e S) :
  Row H (e a) (e b) (e '' S) L (e x) (e '' P) (e '' Q):= by
 have c:=h.all
 subst S
 exact ⟨h.first.image (m.mono unionL),
  (m.mono unionR).iso.some.connected_iff.mp h.next,
  imageMem _ h.last,h.gap.image m,Set.image_union _ _ _⟩

lemma head (h:Row G a b S (u :: L) x P Q) :
  ∃ y X Y,Row G a b S [u] y X Y∧Solid G X∧u=tag G a y X:= by
 obtain ⟨m,n,o,j,s⟩:=h
 cases m with
 | cons i k f g l =>
  have v:=j.glance unionR l.last
  exact ⟨_,_,_,⟨.single i g.fst k f,
   unionConn l.conn.preconnected n.preconnected ⟨_,v.fst,v.snd⟩,
   Or.inr o,g.extend j l.last,by rw [s,Set.union_assoc]⟩,f,rfl⟩

lemma split (h:Row G a b S (L ++ M) x P Q) :
  ∃ y X Y,Row G a b S L y X (Y∪Q)∧Row G y b (Y∪Q) M x Y Q:= by
 obtain ⟨y,X,Y,l,r,j,s⟩:=h.first.cut
 subst P
 have g:=h.gap.glance unionR r.last
 have t:Row G y b (Y∪Q) M x Y Q:=⟨r,h.next,h.last,g,rfl⟩
 exact ⟨_,_,_,⟨l,t.conn,Or.inr h.last,j.extend h.gap r.last,by rw [h.all,Set.union_assoc]⟩,t⟩

lemma ne (h:Row G a b S L x P Q) (i:L≠[]):a≠x:=h.first.diff i

lemma before (h:Row G a b S L x P Q) (g:Row G a b S M y X Y)
  (n:a≠y) (i:y∉P):P ⊂ X:= by
 have m:=h.all.symm.trans g.all
 have t:=g.gap.no_pass (x:=a) (unionL.trans m.subset)
 rw [eraseEq i] at t
 exact ⟨t h.first.conn g.first.first h.first.first n,fun u=>i (u g.gap.fst)⟩

lemma at_same (h:Row G a b S L x P Q) (g:Row G a b S M x X Y)
  (n:a≠x):P=X∧Q=Y∧L=M:= by
 have l:L≠[]:= by rintro rfl;have m:=h.first;cases m;contradiction
 have m:M≠[]:= by rintro rfl;have t:=g.first;cases t;contradiction
 have e:=h.all.symm.trans g.all
 have q:P=X:=setEq
  (g.gap.no_pass (unionL.trans e.subset) (h.first.terminal l)
   g.first.first h.first.first n)
  (h.gap.no_pass (unionL.trans e.symm.subset) (g.first.terminal m)
   h.first.first g.first.first n)
 subst X
 refine ⟨rfl,setEq ?_ ?_,h.first.unique g.first⟩
 ·intro v hv
  rcases e.subset (Or.inr hv) with i|i
  ·exact (h.gap.cross i hv).symm▸g.gap.snd
  exact i
 intro v hv
 rcases e.symm.subset (Or.inr hv) with i|i
 ·exact (g.gap.cross i hv).symm▸h.gap.snd
 exact i
end

lemma eq (h:Row G a b S L x P Q) (g:Row G a b S M y X Y) (s:spanLen L=spanLen M) :
  x=y∧P=X∧Q=Y∧L=M:= by
 by_cases l:L=[]
 ·subst L
  have t:M=[]:=Printed.blank ⟨_,_,_,_,g.first⟩ s.symm
  subst M
  have u:=h.first
  have w:=g.first
  cases u
  cases w
  have m:=h.all.symm.trans g.all
  rw [Set.union_eq_self_of_subset_left (oneSub.mpr h.gap.snd),
   Set.union_eq_self_of_subset_left (oneSub.mpr g.gap.snd)] at m
  exact ⟨rfl,rfl,m,rfl⟩
 have n:=h.ne l
 have k:=g.ne (fun t=>l (Printed.blank ⟨_,_,_,_,h.first⟩ (by rw [s,t];rfl)))
 have v:P.ncard=X.ncard:= by rw [← h.first.span,← g.first.span,s]
 have i:y∈P:= by by_contra t;exact (cardLt (h.before g k t)).ne v
 have j:x∈X:= by by_contra t;exact (cardLt (g.before h n t)).ne v.symm
 have d:x=y:= by
  by_contra m
  have o:y∉Q:=fun t=>m (h.gap.cross i t).symm
  have f:b≠y:=fun t=>o (t▸h.last)
  have e:=h.all.symm.trans g.all
  have r:=g.gap.rev.no_pass (x:=b) (unionR.trans (e.trans (unionSwap X Y)).subset)
  rw [eraseEq o] at r
  exact m (g.gap.cross j (r h.next g.last h.last f h.gap.snd))
 subst y
 exact ⟨rfl,h.at_same g n⟩
end Row
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

lemma Joint.connected (j:Joint G x P Q) (c:(G.induce (P∪Q)).Connected) :
  (G.induce Q).Connected:= by
 apply connected_of_part j.snd
 intro z i
 by_contra n
 obtain ⟨v,u,m,w,o,g⟩:=part_exit c (Or.inr i) (Or.inl j.fst) i (mt part_rev n)
 exact (j.gap _ (u.resolve_right m) (fun e=>m (e.symm▸j.snd))
  _ (part_sub o) (fun e=>n (part_rev (e▸o)))).2 g.symm

omit [Fintype V] in
lemma Row.solid_left (h:Row G a b S [u] x P Q):Solid G P:=h.first.length_one rfl

lemma Row.crop (h:Row G a b S [u] x P Q) (g:Row G b a S M y X Y) (m:a≠y) :
  Row G a y Y [u] x P (Q∩Y):= by
 have s:=h.all.symm.trans g.all
 have t:P⊆Y:=g.gap.rev.no_pass (unionL.trans
  (s.trans (unionSwap _ _)).subset) (h.solid_left.2 _) g.last h.first.first m
 have i:y∈Q:= by
  by_contra n
  have u:=(s.symm.subset (Or.inl g.gap.fst)).resolve_right n
  have l:y≠x:=fun e=>n (e.symm▸h.gap.snd)
  have i:x∉X:=fun o=>l (g.gap.cross o (t h.gap.fst)).symm
  have f:=h.gap.no_pass (x:=y) (unionL.trans s.symm.subset)
  rw [eraseEq i] at f
  exact i ((h.gap.cross (f g.first.conn u g.gap.fst l g.first.first) h.last)▸g.first.first)
 have eq:Y=P∪Q∩Y :=
  setEq (fun _ v=>(s.symm.subset (Or.inr v)).imp_right fun w=>⟨w,v⟩)
   (unionSub t Set.inter_subset_right)
 have j:=(h.gap.rev.glance Set.inter_subset_left ⟨h.gap.snd,t h.gap.fst⟩).rev
 exact ⟨h.first,j.connected (by rw [← eq];exact g.next),⟨i,g.gap.snd⟩,j,eq⟩

lemma Row.same_head (h:Row G a b S [u] x P Q) (g:Row G a b S [r] y X Y):u=r:= by
 have v:=h.all.symm.trans g.all
 have e:P=X:=setEq
  (g.gap.no_pass (unionL.trans v.subset) (h.solid_left.2 _)
   g.first.first h.first.first (g.ne (by simp)))
  (h.gap.no_pass (unionL.trans v.symm.subset) (g.solid_left.2 _)
   h.first.first g.first.first (h.ne (by simp)))
 have q:=h.eq g (Nat.add_right_cancel (h.first.span.trans (e▸g.first.span.symm)))
 exact (List.cons.inj q.2.2.2).1

private def Distant (u:Color V):=∃ (G:SimpleGraph V) (a b:V),∃ S,a∈S∧b∈S∧a≠b∧tag G a b S=u

omit [Fintype V] in
lemma neq_of_distant (h:Distant (tag G a b S)):a≠b:= by
 obtain ⟨H,x,y,T,i,j,n,e⟩:=h
 obtain ⟨f,rfl,rfl,_⟩:=(tag_eq i j).mp e
 exact f.injective.ne n

private def Peel (L:List (Color V)) (u r:Color V) :=
 ∃ (G:SimpleGraph V) (a b:V),∃ S x P Q,Row G a b S L x P Q ∧
  tag G a b S=u∧tag G x b Q=r
namespace Peel
section
omit [Fintype V]

lemma out (h:Peel L (tag G a b S) r) :
  ∃ x P Q,Row G a b S L x P Q∧tag G x b Q=r:= by
 obtain ⟨H,c,d,T,x,P,Q,g,l,rfl⟩:=h
 obtain ⟨e,rfl,rfl,rfl,i⟩:=(tag_eq g.start g.finish).mp l
 exact ⟨_,_,_,g.image i,((tag_eq g.gap.snd g.last).mpr
  ⟨e,rfl,rfl,rfl,i.mono (unionR.trans g.all.symm.subset)⟩).symm⟩

lemma begin_at (h:Peel (u :: L) r t):∃ s,Peel [u] r s:= by
 obtain ⟨G,a,b,S,x,P,Q,g,rfl,_⟩:=h
 obtain ⟨_,_,_,l,_⟩:=g.head
 exact ⟨_,_,_,_,_,_,_,_,l,rfl,rfl⟩

lemma split (h:Peel (L ++ M) u t):∃ r,Peel L u r∧Peel M r t:= by
 obtain ⟨G,a,b,S,x,P,Q,g,rfl,rfl⟩:=h
 obtain ⟨_,_,_,l,m⟩:=g.split
 exact ⟨_,⟨_,_,_,_,_,_,_,l,rfl,rfl⟩,_,_,_,_,_,_,_,m,rfl,rfl⟩
end

lemma equal (h:Peel L u t) (g:Peel M u r) (s:spanLen L=spanLen M) :
  L=M∧t=r:= by
 obtain ⟨G,a,b,S,x,P,Q,f,rfl,rfl⟩:=h
 obtain ⟨y,X,Y,p,rfl⟩:=g.out
 obtain ⟨rfl,rfl,rfl,e⟩:=f.eq p s
 exact ⟨e,rfl⟩

lemma head {v':Color V} (h:Peel (u :: L) t s) (g:Peel (r :: M) t v'):u=r:= by
 obtain ⟨_,G,a,b,S,x,P,Q,f,rfl,_⟩:=h.begin_at
 obtain ⟨_,z⟩:=g.begin_at
 obtain ⟨_,_,_,p,_⟩:=z.out
 exact f.same_head p

lemma crossing (h:Peel (u :: L) t s) (g:Peel M t.flip r) (i:Distant r) :
  ∃ w,Peel [u] r.flip w:= by
 obtain ⟨_,G,a,b,S,x,P,Q,f,rfl,_⟩:=h.begin_at
 rw [tag_rev] at g
 obtain ⟨y,X,Y,p,rfl⟩:=g.out
 have d:a≠y:=Ne.symm (neq_of_distant i)
 exact ⟨_,_,_,_,_,_,_,_,f.crop p d,rfl,rfl⟩
end Peel
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

private def BareRun (L:List (Color V)):=∀ u∈L,u.size=2

omit [Fintype V] in
lemma BareRun.span (l:BareRun L):spanLen L=L.length:= by
 induction L with
 | nil=>rfl
 | cons k K ih =>
  have e:=l k (List.mem_cons_self ..)
  change k.size - 1+spanLen K=K.length+1
  rw [e,ih (fun u h=>l u (List.mem_cons_of_mem _ h))];omega

omit [Fintype V] in
lemma BareRun.rev (l:BareRun L):BareRun (mirror L):= by
 intro u i
 obtain ⟨v,m,rfl⟩:=List.mem_map.mp i
 rw [Color.size_flip];exact l v (List.mem_reverse.mp m)

lemma Chain.no_room (h:Chain G a b S L) (l:BareRun L) (p:Solid G P)
  (s:P⊆S):P.ncard≤2:= by
 induction h with
 | nil =>
  have:=cardMono s
  rw [cardOne] at this
  omega
 | @cons a d b X Y M i n o j g ih =>
  by_cases v:P⊆X
  ·exact (cardMono v).trans_eq (l _ (List.mem_cons_self ..))
  obtain ⟨x,r,t⟩:=notSub.mp v
  exact ih (fun u w=>l u (List.mem_cons_of_mem _ w))
   (j.rev.no_pass (s.trans (unionSwap _ _).subset) (p.2 _) ((s r).resolve_left t)
    r (fun e=>t (e.symm▸j.fst)))

omit [Fintype V] in
lemma Chain.end_piece (h:Chain G a b S (L ++ [u])) :
  ∃ U⊆S,Solid G U∧b∈U∧U.ncard=u.size:= by
 obtain ⟨x,P,Q,l,r,j,e⟩:=h.cut
 have t:u=tag G x b Q :=
  (List.cons.inj (r.unique (.single r.first r.last (r.diff (by simp)) (r.length_one rfl)))).1
 exact ⟨Q,unionR.trans e.symm.subset,r.length_one rfl,r.last,by rw [t];rfl⟩

lemma Row.size (h:Row G a b S L x P Q):S.ncard=spanLen L+Q.ncard:= by
 have e:P∩Q={x}:=setEq (fun _ i=>h.gap.cross i.1 i.2)
  (oneSub.mpr ⟨h.gap.fst,h.gap.snd⟩)
 have n:=Set.ncard_union_add_ncard_inter P Q
 rw [e,cardOne,← h.all,← h.first.span] at n
 omega

lemma Peel.size (h:Peel L u r):u.size=spanLen L+r.size:= by
 obtain ⟨_,_,_,_,_,_,_,g,rfl,rfl⟩:=h
 exact g.size

lemma Peel.bound (h:Peel L u s) (g:Peel (M ++ [r]) u.flip t) (n:BareRun L)
  (d:3≤ r.size):spanLen L+spanLen (M ++ [r])< u.size:= by
 obtain ⟨G,a,b,S,x,P,Q,v,rfl,_⟩:=h
 rw [tag_rev] at g
 obtain ⟨y,X,Y,m,_⟩:=g.out
 obtain ⟨U,o,c,l,e⟩:=m.first.end_piece
 have t:¬ U⊆P:= by
  intro i
  have:=v.first.no_room n c i
  omega
 obtain ⟨z,hz,j⟩:=notSub.mp t
 have w:U⊆Q∪P:=o.trans (unionL.trans
  ((m.all.symm.trans v.all).trans (unionSwap _ _)).subset)
 have p:=v.gap.rev.no_pass w (c.2 _) ((w hz).resolve_right j) hz
  (fun h=>j (h.symm▸v.gap.fst)) l
 have i:P⊆Y:= by
  by_cases ax:a=x
  ·have u:L=[]:= by by_contra f;exact v.ne f ax
   subst L
   have j:=v.first
   cases j
   exact oneSub.mpr m.last
  have u:a≠y:=fun i=>ax (v.gap.cross v.first.first (i.symm▸p))
  apply m.gap.rev.no_pass (unionL.trans
   ((v.all.symm.trans m.all).trans (unionSwap _ _)).subset) _ m.last v.first.first u
  by_cases yP:y∈P
  ·rw [v.gap.cross yP p]
   exact v.first.terminal (Chain.nonempty v.first ax)
  rw [eraseEq yP]
  exact v.first.conn
 have j:=cardMono i
 rw [← v.first.span] at j
 change _< S.ncard
 rw [m.size]
 omega

private def Damage (u t:Color V) :=
 ∃ (G:SimpleGraph V) (a b:V),∃ S v,a∈S∧b∈S∧a≠b∧v∈S∩Away a b ∧
  tag G a b S=u∧tag G a b (S \ {v})=t
section
omit [Fintype V]

lemma Damage.rev (h:Damage u t):Damage u.flip t.flip:= by
 obtain ⟨G,a,b,S,v,i,j,n,g,rfl,rfl⟩:=h
 exact ⟨G,b,a,S,v,j,i,n.symm,⟨g.1,g.2.2,g.2.1⟩,rfl,rfl⟩

lemma Damage.out (h:Damage (tag G a b S) t) :
  ∃ v∈S∩Away a b,tag G a b (S \ {v})=t:= by
 obtain ⟨H,x,y,Q,v,i,j,_,m,g,rfl⟩:=h
 obtain ⟨e,rfl,rfl,rfl,f⟩:=(tag_eq i j).mp g
 refine ⟨e v,⟨imageMem e m.1,e.injective.ne m.2.1,e.injective.ne m.2.2⟩,?_⟩
 exact ((tag_eq (U:=Q \ {v}) ⟨i,m.2.1.symm⟩ ⟨j,m.2.2.symm⟩).mpr
  ⟨e,rfl,rfl,by rw [imgDiff e.injective,imgOne],f.mono diffSub⟩).symm

lemma Frame.slab_out (h:U⊆A.out):A.slab U∩A.out=U :=
 setEq (fun _ i=>i.1.resolve_left (fun e=>e.elim i.2.1 i.2.2))
  (fun _ i=>⟨Or.inr i,h i⟩)

lemma Frame.slab_equal (s:U⊆A.out) (t:W⊆B.out)
  (h:tag A.g A.a A.b (A.slab U)=tag B.g B.a B.b (B.slab W)) :
  A.Copy U B W∧(B.g.Adj B.a B.b↔A.g.Adj A.a A.b):= by
 have i:A.a∈A.slab U:=Or.inl (Or.inl rfl)
 have j:A.b∈A.slab U:=Or.inl (Or.inr rfl)
 obtain ⟨e,a,b,m,g⟩:=(tag_eq i j).mp h
 have u:e '' U=W:= by
  rw [← slab_out s,Set.image_inter e.injective,m,mapped_out (A:=A) (B:=B) (Or.inl ⟨a,b⟩),slab_out t]
 exact ⟨⟨_,u,stamp_fits (A:=A) (B:=B) (Q:=W) ⟨a,b,u,g⟩⟩,by rw [← a,← b];exact g _ i _ j⟩
end

lemma Link.channel (l:Link G a b) (h:Net G) :
  (Frame.mk G a b).Passage (inside G a b):= by
 obtain ⟨v,j,m⟩:=spare_core h.many l.2.2.1
 refine ⟨h.free,h.conn,l.2.2.1,inside_closed,(band G a b)ᶜ,?_,
  disjL.mpr (fun _ i f=>i (Or.inr f))⟩
 rw [l.band_eq h.free h.conn h.many j m,compl_compl]
 exact piece_through h.conn l.2.2.1 (part_piece _ m)

private def Keeps (u r:Color V):Prop:=∀ t,Damage u t→ Damage r t

omit [Fintype V] in
lemma Keeps.copy (p:A.Passage U) (q:B.Passage W)
  (h:Keeps (tag A.g A.a A.b (A.slab U)) (tag B.g B.a B.b (B.slab W)))
  (i:v∈U) :
  ∃ w∈W,A.Copy (U \ {v}) B (W \ {w})∧(B.g.Adj B.a B.b↔A.g.Adj A.a A.b):= by
 obtain ⟨w,j,m⟩:=(h _ ⟨A.g,A.a,A.b,A.slab U,v,Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),
  p.ne,⟨Or.inr i,p.wall.1 i⟩,rfl,rfl⟩).out
 have n:w∈W:=(slab_out q.wall.1).subset j
 rw [← slab_delete i p.wall.1,← slab_delete n q.wall.1] at m
 exact ⟨w,n,slab_equal (diffSub.trans p.wall.1) (diffSub.trans q.wall.1) m.symm⟩

lemma Link.damage (h:Net G) (f:Net H) (l:Link G a b) (g:Link H c d)
  (n:3≤(imprint G a b).size)
  (t:Keeps (imprint G a b) (imprint H c d)) (r:Keeps (imprint H c d) (imprint G a b)) :
  imprint G a b=imprint H c d:= by
 have p:=l.channel h
 have q:=g.channel f
 change 3≤(band G a b).ncard at n
 rw [band_size l.2.2.1] at n
 obtain ⟨v,i⟩:=(cardPos (finSet (inside G a b))).mp (by omega)
 obtain ⟨w,j,o,m⟩:=Keeps.copy p q t i
 have s:=o.card
 have e:(Frame.mk G a b).Exchange (Frame.mk H c d) (inside G a b) (inside H c d):= by
  refine ⟨?_,?_,?_⟩
  ·have:=cardErase i (finSet _)
   have:=cardErase j (finSet _)
   omega
  ·intro z k
   obtain ⟨y,u,a,_⟩:=Keeps.copy p q t k
   exact ⟨_,u,a⟩
  intro z k
  obtain ⟨y,u,a,_⟩:=Keeps.copy q p r k
  exact ⟨_,u,a⟩
 exact (tag_eq (U:=band G a b) (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))).mpr
  ((e.copy p q).slab_match p.wall.1 q.wall.1 p.ne q.ne m)
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

private structure Dent (L:List (Color V)) (u:Color V) (M:List (Color V)) (t r:Color V):Prop where
 hit:Scar (L ++ u :: M) L.length t
 damage:Damage u r
 front:∃ z,Peel L t z∧Distant z∧Peel (mirror M) z.flip r.flip
 back:∃ z,Peel (mirror M) t.flip z

lemma Peel.rebuild (h:Peel L u t) (g:Peel L r t):u=r:= by
 obtain ⟨G,a,b,S,x,P,Q,l,rfl,rfl⟩:=h
 obtain ⟨H,c,d,T,y,X,Y,m,rfl,i⟩:=g
 rw [l.all,m.all]
 exact tags_join l.first.first l.last l.gap m.gap (l.first.match_tag m.first) i.symm

lemma Dent.extract {z':Color V} (h:Dent L u M t r) (g:Dent L s M t z'):r=z':= by
 obtain ⟨_,a,_,b⟩:=h.front
 obtain ⟨_,m,_,d⟩:=g.front
 rw [(a.equal m rfl).2] at b
 have t:=congrArg Color.flip (b.equal d rfl).2
 rwa [Color.flip_flip,Color.flip_flip] at t

lemma Dent.same {v':Color V} (h:Dent L u M t r) (g:Dent N u M v' r) :
  ∃ z,Peel L t z∧Peel N v' z∧Distant z:= by
 obtain ⟨z,a,i,b⟩:=h.front
 obtain ⟨_,m,_,d⟩:=g.front
 have t:=congrArg Color.flip (b.rebuild d)
 rw [Color.flip_flip,Color.flip_flip] at t
 rw [← t] at m
 exact ⟨_,a,m,i⟩
section
omit [Fintype V]

lemma Panel.trim (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y) :
  ∃ z,Peel L (tag G a b (S \ {v})) z∧Distant z ∧
   Peel (mirror M) z.flip (tag G x y (Q \ {v})).flip:= by
 obtain ⟨P,R,l,r,h,j,n,s,f,g,rfl⟩:=p
 have m:v∉P:=fun a=>i.2.1 (f.cross a (Or.inl i.1))
 have o:v∉R:=fun a=>i.2.2 (g.cross i.1 a)
 have d:x∈Q \ {v}:=⟨h,i.2.1.symm⟩
 have u:=g.glance diffSub (show y∈Q \ {v} from ⟨j,i.2.2.symm⟩)
 have w:=(f.rev.glance (Set.union_subset_union diffSub subRefl)
  (Or.inl d)).rev
 let T:=(Q \ {v})∪R
 have c:(G.induce T).Connected:=unionConn (s.2 v).preconnected
  r.conn.preconnected ⟨_,u.fst,u.snd⟩
 have k:x≠b:=fun e=>n (g.cross h (e.symm▸r.last))
 rw [Set.union_sdiff_distrib,Set.union_sdiff_distrib,
  eraseEq m,eraseEq o]
 exact ⟨tag G x b T,⟨G,a,b,_,x,P,T,⟨l,c,Or.inr r.last,w,rfl⟩,rfl,rfl⟩,
  ⟨G,x,b,T,Or.inl d,Or.inr r.last,k,rfl⟩,G,b,x,T,y,R,Q \ {v},
  ⟨r.reverse,s.2 v,d,u.rev,unionSwap _ _⟩,rfl,rfl⟩
end

lemma Panel.dent (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y) :
  Dent L (tag G x y Q) M (tag G a b (S \ {v})) (tag G x y (Q \ {v})):= by
 have o:=p.rev.trim (show v∈Q∩Away y x from ⟨i.1,i.2.2,i.2.1⟩)
 obtain ⟨z,j,_⟩:=o
 refine ⟨p.scar i,?_,p.trim i,_,j⟩
 obtain ⟨_,_,_,_,a,b,n,_⟩:=p
 exact ⟨_,_,_,_,_,a,b,n,i,rfl,rfl⟩

lemma Chain.dent (p:Chain G a b S L) (i:v∈S) (k:b∈part G (S \ {v}) a) :
  ∃ X u Y r,L=X ++ u :: Y∧Dent X u Y (tag G a b (S \ {v})) r:= by
 obtain ⟨X,x,y,Q,Y,p',z⟩:=p.internal i k
 exact ⟨_,_,_,_,p.unique p'.word,p'.dent z⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

private def SafeEnd (r:Color V) :=
 ∀ (G:SimpleGraph V) (x y:V) S,tag G x y S=r→(G.induce (S \ {y})).Connected
section
omit [Fintype V]

lemma safe_end (xS:x∈S) (yS:y∈S) (h:(G.induce (S \ {y})).Connected) :
  SafeEnd (tag G x y S):= by
 intro H a b T i
 obtain ⟨e,rfl,rfl,rfl,s⟩:=(tag_eq xS yS).mp i.symm
 have t:=(s.mono (show S \ {y}⊆S from diffSub)).iso.some.connected_iff.mp h
 rw [imgDiff e.injective,imgOne] at t
 exact t

lemma Panel.usable (p:Panel G a b S L x y Q M) (i:v∈Q∩Away x y)
  (l:L≠[]) (f:M=[]→ SafeEnd (tag G x y (Q \ {v}))) :
  (G.induce ((S∩Away a b) \ {v})).Connected:= by
 obtain ⟨P,R,w,r,h,j,n,s,u,g,rfl⟩:=p
 have ax:=w.diff l
 have o:a∉Q∪R:=fun i=>ax (u.cross w.first i)
 have xb:x≠b:=fun e=>n (g.cross h (e.symm▸r.last))
 have k:b∉P:=fun i=>xb (u.cross i (Or.inr r.last)).symm
 have nv:v∉P:=fun t=>i.2.1 (u.cross t (Or.inl i.1))
 have eq:((P∪(Q∪R))∩Away a b) \ {v} =
   (P \ {a})∪(((Q∪R) \ {v}) \ {b}):= by
  ext z
  simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff,Away,Set.mem_ofPred_eq,Set.mem_singleton_iff]
  grind
 rw [eq]
 have c:(G.induce (((Q∪R) \ {v}) \ {b})).Connected:= by
  by_cases m:M=[]
  ·subst M
   cases r
   rw [Set.union_eq_self_of_subset_right (oneSub.mpr j)]
   exact f rfl _ _ _ _ rfl
  have yb:=r.diff m
  have p:v∉R:=fun u=>i.2.2 (g.cross i.1 u)
  have t:b∉Q \ {v}:=fun u=>yb (g.cross u.1 r.last).symm
  rw [Set.union_sdiff_distrib,eraseEq p,
   Set.union_sdiff_distrib,eraseEq t]
  exact unionConn (s.2 v).preconnected (r.terminal m).preconnected
   ⟨_,⟨j,i.2.2.symm⟩,g.snd,yb⟩
 exact unionConn (w.reverse.terminal (Chain.nonempty w.reverse ax.symm)).preconnected
  c.preconnected ⟨_,⟨u.fst,ax.symm⟩,⟨u.snd,i.2.1.symm⟩,xb⟩
end

lemma Panel.open_end (p:Panel G a b S L x y Q M) (k:3≤ Q.ncard) :
  ∃ r,Damage (tag G x y Q) r∧SafeEnd r:= by
 obtain ⟨_,_,_,_,h,j,n,s,_⟩:=p
 have t:¬ Q⊆({x,y}:Set V):= by
  intro u
  have:=cardMono u
  rw [cardTwo n] at this
  omega
 obtain ⟨z,i,l⟩:=notSub.mp t
 have u:z≠x:=fun v=>l (Or.inl v)
 obtain ⟨v,m,o,d⟩:=pare_conn (s.2 y) ⟨h,n⟩ ⟨i,fun w=>l (Or.inr w)⟩ u.symm
 rw [Set.sdiff_sdiff_comm] at d
 exact ⟨_,⟨_,_,_,_,_,h,j,n,⟨m.1,o,m.2⟩,rfl,rfl⟩,safe_end ⟨h,o.symm⟩ ⟨j,Ne.symm m.2⟩ d⟩

lemma Summit.start_damage (h:Summit G a b k) (p:Strip G a b (L ++ u :: M))
  (l:L≠[]) (d:Damage u r) (f:M=[]→ SafeEnd r) :
  ∃ v∈farSide G a b,Through G a b (farSide G a b \ {v}) ∧
   Dent L u M (traceDrop G a b v) r:= by
 obtain ⟨x,y,Q,t,rfl⟩:=Chain.panel p
 obtain ⟨v,i,rfl⟩:=d.out
 have c:=t.usable i l f
 have g:=t.member i
 have n:=h.link.2.2.1
 have w:¬ (snip G a b).Adj a b:=fun e=>e.2 (Or.inl ⟨rfl,rfl⟩)
 obtain ⟨T,o,q⟩:=middle (t.survives i) ⟨h.rail.left,g.2.1.symm⟩
  ⟨h.rail.right,g.2.2.symm⟩ n w
 rw [farSide_inter] at c g
 have d:T⊆farSide G a b \ {v}:=fun z j =>
  ⟨(farSide_inter G a b).subset ⟨(o j).1,q.1 j⟩,(o j).2⟩
 obtain ⟨r,u,f⟩:=q.2.2.1
 obtain ⟨z,i',j⟩:=q.2.2.2
 have e:farSide G a b \ {v}⊆Away a b:=diffSub.trans h.away.1.1
 exact ⟨v,g,⟨e,(snip_conn e).mp c,⟨r,d u,f.1⟩,z,d i',j.1⟩,t.dent i⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}
section
omit [Fintype V]

lemma BareRun.nil (V:Type):BareRun ([]:List (Color V)):= by simp [BareRun]

lemma BareRun.empty (p:BareRun L) (u:Color V) (s:3≤ u.size):u∉L :=
 fun i=>by have:=p _ i;omega

lemma BareRun.kill (p:BareRun L) (j:ActiveAt L i):False:= by
 obtain ⟨_,_,_,rfl,_,m⟩:=j
 exact p.empty _ m (by simp)

lemma BareRun.split (h:BareRun (L ++ M)):BareRun L∧BareRun M :=
 ⟨fun u i=>h u (List.mem_append_left _ i),fun u i=>h u (List.mem_append_right _ i)⟩

lemma ActiveAt.lim (h:ActiveAt L i):i< L.length:= by
 obtain ⟨X,r,Y,rfl,rfl,_⟩:=h
 simp

lemma ActiveAt.invert (h:ActiveAt L i):ActiveAt (mirror L) (L.length-1-i):= by
 obtain ⟨X,r,Y,rfl,rfl,t⟩:=h
 refine ⟨mirror Y,r.flip,mirror X,by simp [mirror],?_,by rw [Color.size_flip];exact t⟩
 rw [mirror_len,List.length_append,List.length_cons];omega

lemma ActiveAt.split (h:ActiveAt (L ++ u :: M) i) :
  ActiveAt L i∨i=L.length∨∃ j,ActiveAt M j∧i=L.length+1+j:= by
 obtain ⟨P,r,Q,e,rfl,y⟩:=h
 rcases List.append_eq_append_iff.mp e with ⟨X,t,k⟩|⟨X,t,k⟩
 ·subst P
  cases X with
  | nil=>simp
  | cons a X =>
   have l:=(List.cons.inj (show u :: M=a :: (X ++ r :: Q) from k)).2
   exact Or.inr (Or.inr ⟨_,⟨_,_,_,l,rfl,y⟩,by simp;omega⟩)
 subst L
 cases X with
 | nil=>simp
 | cons a X =>
  have v:=List.cons.inj (show r :: Q=a :: (X ++ u :: M) from k)
  exact Or.inl ⟨P,a,X,rfl,rfl,by rw [← v.1];exact y⟩

lemma ActiveAt.single (p:BareRun L) (q:BareRun M) (h:ActiveAt (L ++ u :: M) i) :
  i=L.length:= by
 rcases h.split with j | j | ⟨_,j,_⟩
 ·exact (p.kill j).elim
 ·exact j
 exact (q.kill j).elim

lemma ActiveAt.ident (p:L ++ u :: M=N ++ r :: I) (m:L.length=N.length) :
  L=N∧u=r∧M=I:= by
 obtain ⟨q,k⟩:=List.append_inj p m
 exact ⟨q,List.cons.inj k⟩

private def Diverse (L:List (Color V)):=∃ i j,ActiveAt L i∧ActiveAt L j∧i< j

lemma Diverse.rev (f:Diverse L):Diverse (mirror L):= by
 obtain ⟨i,j,u,v,k⟩:=f
 exact ⟨_,_,v.invert,u.invert,by have:=v.lim;omega⟩

lemma Diverse.apart (f:Diverse (L ++ u :: M)) (p:BareRun L) (q:BareRun M):False:= by
 obtain ⟨i,j,a,b,k⟩:=f
 exact k.ne ((a.single p q).trans (b.single p q).symm)

lemma BareRun.first (p:BareRun L) (q:BareRun N)
  (e:L ++ u :: M=N ++ r :: I) (n:3≤ u.size) (m:3≤ r.size) :
  L=N∧u=r∧M=I:= by
 apply ActiveAt.ident e
 rcases List.append_eq_append_iff.mp e with ⟨X,f,g⟩|⟨X,f,g⟩
 ·subst N
  cases X with
  | nil=>simp
  | cons b X =>
   have h:=(List.cons.inj (show u :: M=b :: (X ++ r :: I) from g)).1
   exact (q.empty _ n (by simp [h])).elim
 subst L
 cases X with
 | nil=>simp
 | cons b X =>
  have h:=(List.cons.inj (show r :: I=b :: (X ++ u :: M) from g)).1
  exact (p.empty _ m (by simp [h])).elim
end

lemma Printed.lower (h:Printed L) (i:u∈L):2≤ u.size:= by
 obtain ⟨P,Q,rfl⟩:=List.append_of_mem i
 have j:=(Printed.cut (L:=[u]) (M:=Q) h.cut.2).1.least
 change 1≤ u.size - 1+0 at j
 omega

lemma Printed.not_bare (h:Printed L) (n:¬ BareRun L):∃ i,ActiveAt L i:= by
 obtain ⟨u,t⟩:=not_forall.mp n
 obtain ⟨i,m⟩:=Classical.not_imp.mp t
 have:=h.lower i
 obtain ⟨P,Q,rfl⟩:=List.append_of_mem i
 exact ⟨_,P,u,Q,rfl,rfl,by omega⟩

lemma Printed.bare_of_span (h:Printed L) (q:spanLen L≤ L.length):BareRun L:= by
 by_contra n
 obtain ⟨_,P,u,Q,rfl,_,j⟩:=h.not_bare n
 have:=h.cut.1.least
 have:=(Printed.cut (L:=[u]) (M:=Q) h.cut.2).2.least
 rw [span_append,List.length_append,List.length_cons] at q
 change _+(u.size-1+spanLen Q)≤_ at q
 omega

lemma Printed.sole (h:Printed (L ++ u :: M)) (n:¬ Diverse (L ++ u :: M)) (k:3≤ u.size) :
  BareRun L∧BareRun M:= by
 have a:ActiveAt (L ++ u :: M) L.length:=⟨_,_,_,rfl,rfl,k⟩
 constructor
 ·by_contra m
  obtain ⟨i,b⟩:=h.cut.1.not_bare m
  have v:=b.lim
  obtain ⟨P,c,Q,rfl,rfl,d⟩:=b
  exact n ⟨_,_,⟨P,c,Q ++ u :: M,by rw [List.append_assoc,List.cons_append],rfl,d⟩,a,v⟩
 by_contra m
 obtain ⟨i,b⟩:=(Printed.cut (L:=[u]) (M:=M) h.cut.2).2.not_bare m
 obtain ⟨P,c,Q,rfl,rfl,d⟩:=b
 exact n ⟨_,_,a,⟨L ++ u :: P,c,Q,by rw [List.append_assoc,List.cons_append],rfl,d⟩,by simp⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

omit [Fintype V] in
lemma edge_iff (h:G.Adj a b) (f:H.Adj c d) :
  tag G a b {a,b}=tag H c d {c,d}:= by
 have s:(Frame.mk G a b).Copy ∅ (Frame.mk H c d) ∅ :=
  ⟨Equiv.refl _,Set.image_empty _,fun _ i=>i.elim,fun _ i=>i.elim,fun _ i=>i.elim⟩
 have m:=s.slab_match (Set.empty_subset _) (Set.empty_subset _) h.ne f.ne (iff_of_true f h)
 simp only [slab,Set.union_empty] at m
 exact (tag_eq (U:={a,b}) (Or.inl rfl) (Or.inr rfl)).mpr m

lemma Printed.pair (h:Printed [u]) (s:u.size=2) :
  ∃ (G:SimpleGraph V) (a b:V),G.Adj a b∧u=tag G a b {a,b}:= by
 obtain ⟨G,a,b,S,l⟩:=h
 have t:=l.length_one rfl
 have n:=l.diff (by simp)
 have v:=(List.cons.inj (l.unique (.single l.first l.last n t))).1
 rw [v] at s
 obtain ⟨e,i⟩:=edge_pair_of_conn t.1 l.first l.last s n
 exact ⟨_,_,_,i,by rw [v,e]⟩

lemma BareRun.agree (f:BareRun L) (g:BareRun M) (p:Printed L) (q:Printed M)
  (e:L.length=M.length):L=M:= by
 induction L generalizing M with
 | nil=>exact (List.eq_nil_of_length_eq_zero e.symm).symm
 | cons u L ih =>
  cases M with
  | nil=>simp at e
  | cons v M =>
   obtain ⟨a,b⟩:=Printed.cut (L:=[u]) (M:=L) p
   obtain ⟨c,d⟩:=Printed.cut (L:=[v]) (M:=M) q
   obtain ⟨_,_,_,h,i⟩:=a.pair (f _ (List.mem_cons_self ..))
   obtain ⟨_,_,_,k,j⟩:=c.pair (g _ (List.mem_cons_self ..))
   exact congrArg₂ List.cons (i.trans ((edge_iff h k).trans j.symm))
    (ih (fun u r=>f u (List.mem_cons_of_mem _ r)) (fun u r=>g u (List.mem_cons_of_mem _ r))
     b d (Nat.succ.inj e))

omit [Fintype V] in
lemma Printed.mid (h:Printed (L ++ u :: M)):Printed L∧Printed [u]∧Printed M :=
 ⟨h.cut.1,Printed.cut (L:=[u]) (M:=M) h.cut.2⟩

lemma Printed.excess (h:Printed L) (f:Diverse L) (i:u∈L) :
  u.size+L.length< spanLen L+2:= by
 obtain ⟨P,Q,rfl⟩:=List.append_of_mem i
 obtain ⟨p,j,q⟩:=h.mid
 have l:=h.lower (u:=u) (by simp)
 rw [List.length_append,List.length_cons,span_append]
 change _< spanLen P+(u.size-1+spanLen Q)+2
 by_contra! e
 have:=p.least
 have:=q.least
 exact f.apart (p.bare_of_span (by omega)) (q.bare_of_span (by omega))

omit [Fintype V] in
lemma Printed.visible (_h:Printed L) (f:Diverse L) :
  ∃ X Y,L=X ++ Y∧2≤ spanLen X∧2≤ spanLen Y:= by
 obtain ⟨_,j,⟨P,u,Q,rfl,rfl,k⟩,v,l⟩:=f
 obtain ⟨z,w,_⟩:=(v.split.resolve_left (fun t=>by have:=t.lim;omega)).resolve_left l.ne'
 obtain ⟨X,r,Y,rfl,rfl,t⟩:=w
 refine ⟨P ++ [u],X ++ r :: Y,by simp,?_,?_⟩
 ·rw [span_append]
  change 2≤_+(u.size-1+0)
  omega
 rw [span_append]
 change 2≤_+(r.size-1+_)
 omega

lemma Fence.two (k:Fence G i a S L):2< i:= by
 induction k with
 | @nil a b P Q h n j v _ =>
  have l:=cardMono (insSub h (oneSub.mpr j.fst))
  rw [cardTwo n] at l
  omega
 | cons _ _ _ _ _ ih=>exact ih

lemma Scar.active (h:Scar L i u):ActiveAt L i:= by
 obtain ⟨X,z,Y,rfl,rfl,⟨_,_,_,_,_,_,q,_⟩,_⟩:=h
 exact ⟨_,_,_,rfl,rfl,q.two⟩

lemma Chain.admits (p:Chain G a b S L) (s:Solid G T) (m:T⊆S) :
  ∃ u∈L,T.ncard≤ u.size:= by
 induction p with
 | nil a =>
  obtain ⟨z,i,n⟩:=s.exists_other a
  exact (n (m i)).elim
 | @cons a d b X Y l i n o j g ih =>
  by_cases v:T⊆X
  ·exact ⟨_,List.mem_cons_self ..,cardMono v⟩
  obtain ⟨x,r,t⟩:=notSub.mp v
  obtain ⟨u,q,h⟩:=ih
   (j.rev.no_pass (m.trans (unionSwap _ _).subset) (s.2 _) ((m r).resolve_left t)
    r (fun e=>t (e.symm▸j.fst)))
  exact ⟨u,List.mem_cons_of_mem _ q,h⟩

omit [Fintype V] in
lemma Panel.spare (p:Panel G a b S L x y Q M) (k:2≤ L.length) :
  ∃ v∈hinges G a b S,v∈Away a b∧v∉Q:= by
 obtain ⟨P,R,l,r,i,j,n,s,h,_,e⟩:=p
 cases l with
 | nil=>simp at k
 | @cons a z x U W K m g o u f =>
  have d:=f.diff (by rintro rfl;simp at k)
  have w:=u.extend h f.last
  have t:z∉Q∪R:=fun l=>d (h.cross (Or.inr u.snd) l)
  rw [e,Set.union_assoc]
  exact ⟨z,⟨Or.inl u.fst,fun l=>(part_sub (part_rev
   (w.pass m g (Or.inr (Or.inr r.last)) l))).2 rfl⟩,
   ⟨g.symm,fun l=>t (Or.inr (l.symm▸r.last))⟩,fun l=>t (Or.inl l)⟩

lemma Summit.admits (h:Summit G a b k) (p:Strip G a b L) (s:Solid G T)
  (m:T.ncard≥3) (g:¬ T⊆band G a b) (l:v∈core G) (n:v∉T) :
  ∃ u∈L,T.ncard≤ u.size:= by
 obtain ⟨x,y,q,i⟩:=s.lodged h.net l n m
 have d:¬ SamePair x y a b:=fun j=>g (i.trans (j.eq_band _).subset)
 have f:¬ (a∈T∧b∈T):=fun z=>d
  (pair_mem h.link.2.2.1 ((i z.1).resolve_right (fun u=>u.1 h.link.1))
   ((i z.2).resolve_right (fun u=>u.1 h.link.2.1))).rev
 have sub:T⊆(inside G a b)ᶜ:= by
  intro z t u
  rcases i t with (w|w)|w
  ·exact u.1 (w.symm▸q.1)
  ·exact u.1 ((show z=y from w).symm▸q.2.1)
  exact d (inside_unique w u)
 exact Chain.admits p (s.same (by intro z hz w hw;exact (unchanged f z hz w hw).symm)) sub

lemma Summit.push (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (p:Problem G H) (l:Strip G a b (L ++ u :: M)) (m:Strip H c d N)
  (i:2≤ L.length) (t:3≤ u.size):∃ r∈N,u.size≤ r.size:= by
 obtain ⟨x,y,Q,q,rfl⟩:=Chain.panel l
 obtain ⟨v,j,g,o⟩:=q.spare i
 rw [h.marked] at j
 have z:v∉band G a b:=fun w=>w.elim (fun u=>u.elim g.1 g.2) (fun i=>i.1 j)
 obtain ⟨σ,bx⟩:=p.deck
 obtain ⟨e,r,y⟩:=extendCard (bx v)
 have eq:=h.image f s ⟨r,y⟩ j z
 have sol:Solid G Q:= by
  obtain ⟨l,_,e,_⟩:=h.panel q
  rw [e];exact (l.block h.net.free h.net.conn h.net.many).1
 have card:=cardImg Q e.injective
 change 3≤ Q.ncard at t
 have k:¬ Q⊆band G a b:= by
  intro d
  have qs:Q⊆(inside G a b)ᶜ:= by
   obtain ⟨_,_,_,_,_,_,_,_,_,_,w⟩:=q
   rw [w];exact unionL.trans unionR
  have m:=cardMono (show Q⊆({a,b}:Set V) from
   fun _ j=>(d j).resolve_right (qs j))
  rw [cardTwo h.link.2.2.1] at m
  omega
 have n:¬ e '' Q⊆band H c d:= by
  rw [← eq]
  exact fun g=>k ((Set.image_subset_image_iff e.injective).mp g)
 obtain ⟨u,w,j⟩:=f.admits m (sol.image (y.mono (fun _ i q=>o (q▸i))))
  (by omega) n ((core_match y).mp j) (by simpa using o)
 exact ⟨_,w,card.symm.le.trans j⟩

private def Battle (L M:List (Color V)):Prop :=
 ∃ (G H:SimpleGraph V) (a b c d:V) (k:ℕ),
  Problem G H∧¬ Nonempty (G ≃g H) ∧
  Summit G a b k∧Summit H c d k∧Sole G a b k∧Sole H c d k ∧
  Strip G a b L∧Strip H c d M
namespace Battle

lemma symm (h:Battle L M):Battle M L:= by
 obtain ⟨_,_,_,_,_,_,_,p,n,a,b,s,t,l,m⟩:=h
 exact ⟨_,_,_,_,_,_,_,p.symm,fun g=>n ⟨g.some.symm⟩,b,a,t,s,m,l⟩

lemma left (h:Battle L M):Battle (mirror L) M:= by
 obtain ⟨_,_,_,_,_,_,_,p,n,a,b,s,t,l,m⟩:=h
 exact ⟨_,_,_,_,_,_,_,p,n,a.rev,b,s.rev,t,l.rev,m⟩

lemma right (h:Battle L M):Battle L (mirror M):=h.symm.left.symm

lemma length (h:Battle L M):L.length=M.length:= by
 obtain ⟨_,_,_,_,_,_,_,p,_,a,b,_,_,l,m⟩:=h
 exact (a.sizes b p l m).1

lemma span (h:Battle L M):spanLen L=spanLen M:= by
 obtain ⟨_,_,_,_,_,_,_,p,_,a,b,_,_,l,m⟩:=h
 exact (a.sizes b p l m).2

lemma print (h:Battle L M):Printed L:= by
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,l,_⟩:=h
 exact ⟨_,_,_,_,l⟩

lemma few (h:Battle L M):FewPlaces L:= by
 obtain ⟨_,_,_,_,_,_,_,p,n,a,b,_,t,l,_⟩:=h
 exact a.few b t p l n

lemma missing (h:Battle L M) (p:0< i) (q:i< spanLen L) (v:Tick L i) (w:¬ Tick M i) :
  Tick M (spanLen L - i)∧¬ Tick L (spanLen L - i):= by
 obtain ⟨_,_,_,_,_,_,_,f,_,a,b,_,t,l,m⟩:=h
 exact a.missing b t f l m p q v w

lemma visible (h:Battle L M) (v:Diverse L):∃ u,Seen M u∨Seen (mirror M) u:= by
 obtain ⟨X,Y,e,i,j⟩:=h.print.visible v
 subst L
 obtain ⟨u,t,_⟩:=h.print.look i j
 obtain ⟨_,_,_,_,_,_,_,p,_,a,b,_,s,l,m⟩:=h
 exact ⟨u,(a.echo b s p l m u t).imp And.right And.right⟩

lemma less (h:Battle (L ++ u :: M) N) (v:Diverse N) (t:3≤ u.size)
  (l:BareRun L) (r:BareRun M):L.length<2:= by
 by_contra! k
 have s:=h.span
 have n:=h.length
 have w:=h.symm.print
 obtain ⟨_,_,_,_,_,_,_,p,_,a,b,_,f,g,m⟩:=h
 obtain ⟨y,i,j⟩:=a.push b f p g m k t
 have d:=w.excess v i
 rw [span_append,l.span] at s
 change _+(u.size-1+spanLen M)=_ at s
 rw [r.span] at s
 rw [List.length_append,List.length_cons] at n
 omega

lemma small (h:Battle (L ++ u :: M) N) (v:Diverse N) (t:3≤ u.size)
  (l:BareRun L) (r:BareRun M):¬ Seen (L ++ u :: M) s:= by
 have i:=h.less v t l r
 have f:=h.left
 rw [show mirror (L ++ u :: M)=mirror M ++ u.flip :: mirror L by simp [mirror]] at f
 have j:=f.less v (by rw [Color.size_flip];exact t) r.rev l.rev
 rw [mirror_len] at j
 rintro ⟨d,q,X,Y,e,g⟩
 have k:=g.size
 have w:2≤ spanLen Y:= by rw [e,span_append] at q;omega
 rcases List.append_eq_append_iff.mp e with ⟨Z,z,m⟩|⟨Z,z,m⟩
 ·subst X
  cases Z with
  | nil=>rw [List.append_nil,l.span] at k;omega
  | cons a Z =>
   have o:=(List.cons.inj (show u :: M=a :: (Z ++ Y) from m)).2
   have p:=r.span
   rw [o,span_append] at p
   rw [o] at j
   omega
 subst L
 have p:=l.span
 rw [span_append] at p
 omega

lemma diverse (h:Battle L M) (v:Diverse L):Diverse M:= by
 by_contra n
 have nb:¬ BareRun M:= by
  intro t
  have e:=h.print.bare_of_span ((h.span.trans (t.span.trans h.length.symm)).le)
  obtain ⟨_,_,i,_⟩:=v
  exact e.kill i
 obtain ⟨_,X,r,Y,rfl,rfl,d⟩:=h.symm.print.not_bare nb
 obtain ⟨l,q⟩:=h.symm.print.sole n d
 obtain ⟨s,i|i⟩:=h.visible v
 ·exact h.symm.small v d l q i
 have w:=h.symm.left
 rw [show mirror (X ++ r :: Y)=mirror Y ++ r.flip :: mirror X by simp [mirror]] at w i
 exact w.small v (by rw [Color.size_flip];exact d) q.rev l.rev i
end Battle
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}
variable {i' j':ℕ}

private def Aligned (L M:List (Color V)) (i j:ℕ):=∃ t,Scar L i t∧Scar M j t
namespace Aligned
omit [Fintype V]

lemma inv (h:Aligned L M i j):Aligned M L j i:= by
 obtain ⟨_,l,r⟩:=h
 exact ⟨_,r,l⟩

lemma rev (h:Aligned L M i j):Aligned (mirror L) (mirror M) (L.length-1-i) (M.length-1-j):= by
 obtain ⟨_,l,r⟩:=h
 exact ⟨_,l.rev,r.rev⟩

lemma turn (h:Aligned L (mirror M) i j) :
  Aligned (mirror L) M (L.length-1-i) (M.length-1-j):= by
 simpa only [mirror_mirror,mirror_len] using h.rev

lemma dented (h:Aligned L M i j):Dented L M i:= by
 obtain ⟨_,l,r⟩:=h
 exact ⟨_,_,l,r⟩
end Aligned

lemma Aligned.active (h:Aligned L M i j):ActiveAt L i:= by
 obtain ⟨_,l,_⟩:=h
 exact l.active

lemma Summit.intact (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (p:Problem G H) (n:¬ Nonempty (G ≃g H)) (l:Strip G a b L) (m:Strip H c d M)
  (v:Diverse L):imprint G a b=imprint H c d:= by
 have t:Printed L:=⟨_,_,_,_,l⟩
 obtain ⟨X,Y,rfl,i,j⟩:=t.visible v
 obtain ⟨u,k,_⟩:=t.look i j
 rcases h.echo f s p l m u k with r|r
 ·exact r.1
 have z:=r.1.trans imprint_rev.symm
 by_contra no
 have x:X ++ Y≠mirror M:=fun q=>n (h.attach f.rev z l (q.symm▸m.rev))
 obtain ⟨le,sp⟩:=h.sizes f.rev p l m.rev
 have d {i:ℕ} (g:ActiveAt (X ++ Y) i):Dented (X ++ Y) (mirror M) i:= by
  obtain ⟨a,b,c,w|w⟩:=h.look f.rev s.rev p z l m.rev g
  ·exact ⟨_,_,c,w⟩
  exact (no w.1).elim
 obtain ⟨_,_,a,b,c⟩:=v
 exact c.ne ((d a).one (d b) x le sp)
namespace Battle

lemma neq (h:Battle L M) (v:Diverse L):L≠M:= by
 rintro rfl
 obtain ⟨_,_,_,_,_,_,_,p,n,a,b,_,t,l,m⟩:=h
 exact n (a.attach b (a.intact b t p n l m v) l m)

lemma one (h:Battle L M) (v:Diverse L)
  (f:Aligned L M i j) (g:Aligned L M i' j'):i=i'∧j=j' :=
 ⟨f.dented.one g.dented (h.neq v) h.length h.span,
  f.inv.dented.one g.inv.dented (h.neq v).symm h.length.symm h.span.symm⟩

lemma answer (h:Battle L M) (v:Diverse L) (i:ℕ) (f:ActiveAt L i) :
  ∃ j,Aligned L M i j∨Aligned L (mirror M) i j:= by
 obtain ⟨_,_,_,_,_,_,_,p,n,a,b,_,t,l,m⟩:=h
 obtain ⟨j,r,q,w|w⟩:=a.look b t p (a.intact b t p n l m v) l m f
 ·exact ⟨j,Or.inl ⟨r,q,w⟩⟩
 exact ⟨j,Or.inr ⟨r,q,w.2⟩⟩
end Battle
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}
variable {i' j':ℕ}

private structure Dispute (L M:List (Color V)) (i j i' j':ℕ):Prop where
 battle:Battle L M
 fst:Aligned L M i i'
 snd:Aligned L (mirror M) j (M.length-1-j')
 lt:i< j
 lt':i'< j'
 in_range:j'< M.length

lemma Dispute.div (d:Dispute L M i j i' j'):Diverse L :=
 ⟨_,_,d.fst.active,d.snd.active,d.lt⟩

lemma Dispute.symm (d:Dispute L M i j i' j'):Dispute M L i' j' i j:= by
 have v:=d.snd.active.lim
 have z:=d.in_range
 exact ⟨d.battle.symm,d.fst.inv,by
  rw [← show M.length-1-(M.length-1-j')=j' by omega]
  exact d.snd.turn.inv,d.lt',d.lt,v⟩

private def Facing (L M:List (Color V)):=∃ i j i' j',Dispute L M i j i' j'∧i≤ i'

lemma Battle.faces (h:Battle L M) (v:Diverse L) (a:Aligned L M i i')
  (b:Aligned L (mirror M) j j') (k:i< j) :
  ∃ L M:List (Color V),Facing L M:= by
 have r:=b.inv.active.lim
 rw [mirror_len] at r
 have t:=b.active.lim
 have u:=a.inv.active.lim
 have g:i'≠M.length-1-j':= by
  obtain ⟨p,q,x,y,z⟩:=h.diverse v
  have f {i} (l:ActiveAt M i):i=i'∨i=M.length-1-j':= by
   obtain ⟨k,e|e⟩:=h.symm.answer (h.diverse v) i l
   ·exact Or.inl (h.one v e.inv a).2
   exact Or.inr (h.left.one v.rev e.inv b.turn).2
  have:=f x
  have:=f y
  omega
 have d {A B:List (Color V)} {i j k l} (m:Dispute A B i j k l) :
   ∃ L M:List (Color V),Facing L M:= by
  rcases le_total i k with e|e
  ·exact ⟨A,B,_,_,_,_,m,e⟩
  exact ⟨B,A,_,_,_,_,m.symm,e⟩
 rcases lt_or_gt_of_ne g with w|w
 ·apply d (i:=i) (j:=j) (k:=i') (l:=M.length-1-j') (A:=L) (B:=M)
  exact ⟨h,a,by rw [show M.length-1-(M.length-1-j')=j' by omega];exact b,k,w,by omega⟩
 exact d (show Dispute (mirror L) M (L.length-1-j) (L.length-1-i) (M.length-1-j') i' from
  ⟨h.left,b.turn,a.rev,by omega,w,u⟩)

lemma Battle.any (h:Battle L M) (v:Diverse L) :
  ∃ L M:List (Color V),Facing L M:= by
 have d:=v
 obtain ⟨i,j,a,b,t⟩:=d
 obtain ⟨x,l|l⟩:=h.answer v i a
 ·obtain ⟨y,r|r⟩:=h.answer v j b
  ·exact (t.ne (h.one v l r).1).elim
  exact h.faces v l r t
 obtain ⟨y,r|r⟩:=h.right.answer v j b
 ·exact (t.ne (h.right.one v l r).1).elim
 exact h.right.faces v l r t
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

 {i' j':ℕ} {O D E F:List (Color V)}
section
omit [Fintype V]

lemma ActiveAt.prev (h:ActiveAt L i):ActiveAt (L ++ u :: M) i:= by
 obtain ⟨P,x,Q,rfl,rfl,y⟩:=h
 exact ⟨P,x,Q ++ u :: M,by rw [List.append_assoc,List.cons_append],rfl,y⟩

lemma ActiveAt.later (h:ActiveAt M i):ActiveAt (L ++ u :: M) (L.length+1+i):= by
 obtain ⟨P,x,Q,rfl,rfl,y⟩:=h
 exact ⟨L ++ u :: P,x,Q,by rw [List.append_assoc,List.cons_append],by simp;omega,y⟩

lemma Scar.where_at (h:Scar (L ++ u :: M) L.length r) :
  Record r L u.size∧Record r.flip (mirror M) u.size:= by
 obtain ⟨P,x,Q,e,t,g⟩:=h
 obtain ⟨rfl,rfl,rfl⟩:=ActiveAt.ident e t.symm
 exact g
end

lemma Printed.twice (h:Printed L) (v:FewPlaces L) (x:ActiveAt L i) (y:ActiveAt L j)
  (m:i< j) :
  ∃ P u Q t R,L=P ++ u :: (Q ++ t :: R)∧i=P.length∧j=P.length+1+Q.length ∧
   3≤ u.size∧3≤ t.size∧BareRun P∧BareRun Q∧BareRun R:= by
 obtain ⟨P,u,M,rfl,rfl,a⟩:=x
 have l:BareRun P:= by
  by_contra n
  obtain ⟨z,k⟩:=h.mid.1.not_bare n
  have:=k.lim
  have:=v _ _ _ (k.prev (u:=u) (M:=M)) ⟨P,u,M,rfl,rfl,a⟩ y
  omega
 obtain ⟨z,k,rfl⟩:=(y.split.resolve_left l.kill).resolve_left m.ne'
 have q:¬ Diverse M:= by
  rintro ⟨p,q,ip,iq,pq⟩
  have:=v _ _ _ ⟨P,u,M,rfl,rfl,a⟩ ip.later iq.later
  omega
 obtain ⟨Q,t,R,rfl,rfl,b⟩:=k
 exact ⟨P,u,Q,t,R,rfl,rfl,rfl,a,b,l,h.mid.2.2.sole q b⟩

lemma Record.sublist {l:ℕ} (h:Record r.flip (mirror M) k)
  (f:Record r.flip (mirror L) l) (e:M.length≤ L.length):∃ X,L=X ++ M:= by
 have q:(mirror M).length≤(mirror L).length:= by rw [mirror_len,mirror_len];exact e
 rcases q.eq_or_lt with t|t
 ·exact ⟨[],(mirror_inj (h.eq f t)).symm⟩
 obtain ⟨u,X,i,_⟩:=h.lt f t
 exact ⟨mirror (u :: X),mirror_inj (by rw [mirror_append,mirror_mirror,i])⟩

omit [Fintype V] in
lemma BareRun.last (p:BareRun M) (q:BareRun I)
  (e:L ++ u :: M=N ++ r :: I) (n:3≤ u.size) (m:3≤ r.size) :
  L=N∧u=r∧M=I:= by
 have a:mirror M ++ u.flip :: mirror L=mirror I ++ r.flip :: mirror N:= by
  simpa only [mirror_append,mirror,List.reverse_append,List.reverse_cons,List.map_append,List.map_cons,
   List.map_singleton,List.append_assoc,List.singleton_append] using congrArg mirror e
 obtain ⟨x,y,z⟩:=p.rev.first q.rev a (by rw [Color.size_flip];exact n)
  (by rw [Color.size_flip];exact m)
 exact ⟨mirror_inj z,by simpa only [Color.flip_flip] using congrArg Color.flip y,mirror_inj x⟩

private structure Comparison (P:List (Color V)) (u:Color V) (Q:List (Color V))
  (X:List (Color V)) (r:Color V) (Y:List (Color V)) (t:Color V) (R:List (Color V)):Prop where
 play:Dispute (P ++ u :: (Q ++ t :: R)) (X ++ r :: (Y ++ t :: R))
  P.length (P.length+1+Q.length) X.length (X.length+1+Y.length)
 ubig:3≤ u.size
 rbig:3≤ r.size
 tbig:3≤ t.size
 Pbare:BareRun P
 Qbare:BareRun Q
 Xbare:BareRun X
 Ybare:BareRun Y
 Rbare:BareRun R

lemma Facing.paired (h:Facing L M) :
  ∃ P u Q X r Y t R,Comparison (V:=V) P u Q X r Y t R∧P.length≤ X.length:= by
 obtain ⟨i,j,i',j',d,s⟩:=h
 obtain ⟨P,u,Q,t,R,rfl,rfl,rfl,a,b,l,q,g⟩:=d.battle.print.twice d.battle.few
  d.fst.active d.snd.active d.lt
 obtain ⟨X,r,Y,z,D,rfl,rfl,rfl,c,e,m,n,y⟩:=d.battle.symm.print.twice d.battle.symm.few
  d.symm.fst.active d.symm.snd.active d.lt'
 obtain ⟨_,o,w⟩:=d.fst
 have len:=d.battle.length
 simp only [List.length_append,List.length_cons] at len
 obtain ⟨Z,h⟩:=w.where_at.2.sublist o.where_at.2 (by
  simp only [List.length_append,List.length_cons];omega)
 rw [← List.append_assoc] at h
 obtain ⟨_,rfl,rfl⟩:=g.last y h b e
 exact ⟨_,_,_,_,_,_,_,_,⟨d,a,c,b,l,q,m,n,g⟩,s⟩
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {S T U:Set V} {e σ:V≃V}
 {L M N I J P Q R X Y Z:List (Color V)} {u r t s o z' g:Color V} {i j i' j':ℕ}

private def Hurt (L:List (Color V)) (t:Color V):=∃ P u Q r,L=P ++ u :: Q∧Dent P u Q t r

lemma Summit.wound (h:Summit G a b k) (_f:Summit H c d k)
  (q:Strip H c d M) (i:v∈farSide G a b) (j:w∈farSide H c d)
  (t:Through G a b (farSide G a b \ {v}))
  (l:traceDrop G a b v=traceDrop H c d w):Hurt M (traceDrop G a b v):= by
 have n:=h.away.1.1 i
 have u:=h.in_trace i t
 obtain ⟨e,ea,eb,eq,s⟩:=(tag_eq (G:=snip G a b)
  (U:=(inside G a b)ᶜ \ {v}) ⟨h.rail.left,n.1.symm⟩ ⟨h.rail.right,n.2.symm⟩).mp l
 have p:d∈part (snip H c d) ((inside H c d)ᶜ \ {w}) c:= by
  have z:=imageMem e u
  rw [part_image s,eq,ea,eb] at z
  exact z
 rw [l]
 exact Chain.dent q (fun t=>j (Or.inr t)) p

lemma Battle.returns (h:Battle (P ++ u :: Q) M) (k:Diverse (P ++ u :: Q))
  (l:P≠[]) (d:Damage u r) (f:Q=[]→ SafeEnd r) :
  ∃ s,Dent P u Q s r∧(Hurt M s∨Hurt (mirror M) s):= by
 obtain ⟨G,H,a,b,c,e,_,p,n,m,y,_,q,g,t⟩:=h
 have z:=m.intact y q p n g t k
 obtain ⟨v,i,o,w⟩:=m.start_damage g l d f
 obtain ⟨x,j,u|u⟩:=m.recover y q p z i o
 ·exact ⟨_,w,Or.inl (m.wound y t i j o u)⟩
 exact ⟨_,w,Or.inr (m.wound y.rev t.rev i (by rw [farSide_flip];exact j) o u.2)⟩

lemma Battle.force (h:Battle (P ++ u :: Q) (X ++ t :: Y)) (k:Diverse (P ++ u :: Q))
  (a:Aligned (P ++ u :: Q) (X ++ t :: Y) P.length X.length)
  (c:Aligned (P ++ u :: Q) (mirror (X ++ t :: Y)) i j)
  (n:i≠P.length)
  (l:P≠[]) (d:Damage u r) (f:Q=[]→ SafeEnd r) :
  ∃ s z,Dent P u Q s r∧Dent X t Y s z:= by
 obtain ⟨s,g,m|m⟩:=h.returns k l d f
 ·obtain ⟨L,v,M,z,e,b⟩:=m
  have hit:Aligned (P ++ u :: Q) (X ++ t :: Y) P.length L.length :=
   ⟨_,g.hit,e.symm▸b.hit⟩
  obtain ⟨rfl,rfl,rfl⟩:=ActiveAt.ident e (h.one k a hit).2
  exact ⟨_,_,g,b⟩
 obtain ⟨L,v,M,z,e,b⟩:=m
 have hit:Aligned (P ++ u :: Q) (mirror (X ++ t :: Y)) P.length L.length :=
  ⟨_,g.hit,e.symm▸b.hit⟩
 exact (n (h.right.one k c hit).1).elim

lemma Battle.by_damage (h:Battle (P ++ u :: Q) (X ++ t :: Y)) (n:3≤ u.size)
  (s:Keeps u t) (m:Keeps t u):u=t:= by
 obtain ⟨_,_,_,_,_,_,_,_,_,a,b,_,_,l,r⟩:=h
 obtain ⟨_,_,_,p,rfl⟩:=Chain.panel l
 obtain ⟨_,_,_,q,rfl⟩:=Chain.panel r
 obtain ⟨i,_,_,f⟩:=a.panel p
 obtain ⟨j,_,_,g⟩:=b.panel q
 rw [f] at n
 rw [f,g] at s m ⊢
 exact i.damage a.net b.net j n s m

lemma Battle.safe (h:Battle (P ++ u :: Q) M) (s:3≤ u.size) :
  ∃ r,Damage u r∧SafeEnd r:= by
 obtain ⟨_,_,_,_,l⟩:=h.print
 obtain ⟨_,_,_,g,rfl⟩:=Chain.panel l
 exact g.open_end s

lemma Battle.opposite (h:Battle (P ++ t :: R) (X ++ t :: R)) (v:Diverse (P ++ t :: R))
  (a:Aligned (P ++ t :: R) (mirror (X ++ t :: R)) P.length R.length)
  (b:Aligned (P ++ t :: R) (X ++ t :: R) i j)
  (n:i≠P.length) (l:P≠[]) (d:Damage t r) (m:SafeEnd r) :
  ∃ s,Dent P t R s r∧∃ y,Peel X s.flip y:= by
 have g:=h.right
 have z:mirror (X ++ t :: R)=mirror R ++ t.flip :: mirror X:= by simp [mirror]
 have f:Aligned (P ++ t :: R) (mirror (mirror (X ++ t :: R))) i j:= by
  rw [mirror_mirror];exact b
 rw [z] at a g f
 rw [← mirror_len R] at a
 obtain ⟨s,w,o,p⟩:=g.force v a f n l d (fun _=>m)
 have u:=p.back
 rw [mirror_mirror] at u
 exact ⟨_,o,u⟩
namespace Comparison

lemma rev (h:Comparison P u Q X r Y t R):Comparison X r Y P u Q t R :=
 ⟨h.play.symm,h.rbig,h.ubig,h.tbig,h.Xbare,h.Ybare,h.Pbare,h.Qbare,h.Rbare⟩

lemma length (h:Comparison P u Q X r Y t R):P.length+Q.length=X.length+Y.length:= by
 have e:=h.play.battle.length
 simp only [List.length_append,List.length_cons] at e
 omega

lemma battle (h:Comparison P u Q X r Y t R) :
  Battle ((P ++ u :: Q) ++ t :: R) ((X ++ r :: Y) ++ t :: R):= by
 rw [List.append_assoc,List.cons_append,List.append_assoc X,List.cons_append]
 exact h.play.battle

lemma opposite (h:Comparison P u Q X r Y t R) (d:Damage t s) (m:SafeEnd s) :
  ∃ z,Dent (P ++ u :: Q) t R z s∧∃ y,Peel (X ++ r :: Y) z.flip y:= by
 have a:=h.play.snd
 have b:=h.play.fst
 have v:=h.play.div
 have e (L N:List (Color V)) (j:Color V) :
   L ++ j :: (N ++ t :: R)=(L ++ j :: N) ++ t :: R:= by
  rw [List.append_assoc,List.cons_append]
 rw [e P Q u,e X Y r] at a b
 rw [e P Q u] at v
 rw [← show (P ++ u :: Q).length=P.length+1+Q.length by
  rw [List.length_append,List.length_cons];omega] at a
 have g:((X ++ r :: Y) ++ t :: R).length-1-(X.length+1+Y.length)=R.length:= by
  simp only [List.length_append,List.length_cons];omega
 rw [g] at a
 exact h.battle.opposite v a b (by simp) (by simp) d m

lemma paired (h:Comparison P u Q X r Y t R) :
  ∃ z,Distant z∧∃ s w c d,Peel (P ++ u :: Q) s z∧Peel (X ++ r :: Y) s.flip c ∧
   Peel (X ++ r :: Y) w z∧Peel (P ++ u :: Q) w.flip d:= by
 obtain ⟨x,d,m⟩:=h.battle.safe h.tbig
 obtain ⟨s,f,c,g⟩:=h.opposite d m
 obtain ⟨w,v,y,i⟩:=h.rev.opposite d m
 obtain ⟨z,p,q,n⟩:=f.same v
 exact ⟨_,n,_,_,_,_,p,g,q,i⟩
end Comparison
section
omit [Fintype V]

lemma Tick.before (h:Tick L i) (M:List (Color V)):Tick (L ++ M) i:= by
 obtain ⟨X,Y,rfl,rfl⟩:=h
 exact ⟨X,Y ++ M,by rw [List.append_assoc],rfl⟩

lemma Tick.after (h:Tick M i) (L:List (Color V)):Tick (L ++ M) (spanLen L+i):= by
 obtain ⟨X,Y,rfl,rfl⟩:=h
 exact ⟨L ++ X,Y,(List.append_assoc _ _ _).symm,span_append _ _⟩

lemma Tick.back (h:Tick (L ++ M) i) (e:spanLen L≤ i):Tick M (i-spanLen L):= by
 obtain ⟨P,Q,g,rfl⟩:=h
 rcases List.append_eq_append_iff.mp g with ⟨X,t,u⟩|⟨X,t,u⟩
 ·exact ⟨X,Q,u,by rw [t,span_append];omega⟩
 rw [t,span_append] at e ⊢
 exact ⟨[],_,rfl,by change 0=_;omega⟩

lemma BareRun.tick (h:BareRun L) (e:i≤ L.length):Tick L i:= by
 have q:L.take i ++ L.drop i=L:=List.take_append_drop i L
 have t:=h
 rw [← q] at t
 exact ⟨_,_,q.symm,by rw [t.split.1.span,List.length_take,min_eq_left e]⟩

lemma BareRun.beyond (h:BareRun M) (s:Tick (P ++ (L ++ Q)) i)
  (a:spanLen P+spanLen L=spanLen X+spanLen M)
  (b:spanLen X≤ i):Tick (X ++ (M ++ Q)) i:= by
 by_cases k:i≤ spanLen X+spanLen M
 ·have z:=h.tick (i:=i - spanLen X) (by rw [h.span] at k;omega)
  have n:=(z.before Q).after X
  rwa [show spanLen X+(i-spanLen X)=i by omega] at n
 rw [← List.append_assoc] at s ⊢
 have t:=(s.back (by rw [span_append];omega)).after (X ++ M)
 rwa [span_append,span_append,show spanLen X+spanLen M +
  (i-(spanLen P+spanLen L))=i by omega] at t

lemma BareRun.miss (h:BareRun P) (s:3≤ u.size) :
  ¬ Tick (P ++ u :: Q) (P.length+1):= by
 intro m
 have k:=m.back (by rw [h.span];omega)
 obtain ⟨X,Y,e,d⟩:=k
 rw [h.span] at d
 cases X with
 | nil=>change 0=_ at d;omega
 | cons w X =>
  have v:=(List.cons.inj e).1
  change w.size-1+spanLen X=_ at d
  rw [← v] at d
  omega
end

lemma Damage.size (h:Damage u r):r.size+1=u.size:= by
 obtain ⟨_,_,_,_,_,_,_,_,g,rfl,rfl⟩:=h
 exact cardErase g.1 (finSet _)

lemma Dent.size (h:Dent P u Q s r):s.size=spanLen (P ++ u :: Q):= by
 obtain ⟨_,a,_,b⟩:=h.front
 have i:=b.size
 rw [span_mirror,Color.size_flip,Color.size_flip] at i
 have n:=h.damage.size
 rw [a.size,span_append]
 change _=_+(u.size-1+spanLen Q)
 omega
namespace Comparison

lemma short (h:Comparison P u Q X r Y t R) :
  P.length+spanLen (X ++ [r])< spanLen (X ++ r :: (Y ++ t :: R)):= by
 obtain ⟨z,d,m⟩:=h.battle.safe h.tbig
 obtain ⟨s,f,c,g⟩:=h.opposite d m
 obtain ⟨_,a,_⟩:=f.front
 obtain ⟨_,b,_⟩:=a.split
 rw [show X ++ r :: Y=(X ++ [r]) ++ Y by simp] at g
 obtain ⟨_,i,_⟩:=g.split
 have n:=b.bound i h.Pbare h.rbig
 rw [h.Pbare.span,f.size,h.battle.span,List.append_assoc X,List.cons_append] at n
 exact n

lemma position (h:Comparison P u Q X r Y t R) (f:P.length≤ X.length) :
  P.length=X.length:= by
 by_contra w
 have a:=h.play.battle
 have b:=h.short
 have q:=(h.Xbare.tick (i:=P.length+1) (by omega)).before (r :: (Y ++ t :: R))
 have n:=h.Pbare.miss (Q:=Q ++ t :: R) h.ubig
 have e:spanLen (P ++ [u])+spanLen Q=spanLen (X ++ [r])+spanLen Y:= by
  have z:=a.span
  rw [show P ++ u :: (Q ++ t :: R)=(P ++ [u]) ++ Q ++ t :: R by simp,
   show X ++ r :: (Y ++ t :: R)=(X ++ [r]) ++ Y ++ t :: R by simp,
   span_append,span_append (X ++ [r] ++ Y),span_append,span_append (X ++ [r])] at z
  omega
 have k:=(Printed.cut (L:=X ++ [r]) (M:=Y ++ t :: R)
  (by simpa using a.symm.print)).1.least
 rw [List.length_append,List.length_singleton] at k
 obtain ⟨g,m⟩:=a.symm.missing (by omega) (by omega) q n
 rw [show P ++ u :: (Q ++ t :: R)=(P ++ [u]) ++ (Q ++ t :: R) by simp] at g
 apply m
 have t':=h.Ybare.beyond g e (by omega)
 simpa using t'
end Comparison
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {S T U:Set V} {e σ:V≃V}
 {L M N I J P Q R X Y Z:List (Color V)} {u r t s o z' g:Color V} {i j i' j':ℕ}
namespace Comparison

lemma at_start (h:Comparison [] u Q [] r Y t R):u=r:= by
 obtain ⟨z,d,s,w,c,e,p,q,i,j⟩:=h.paired
 obtain ⟨_,m⟩:=j.crossing (by rw [Color.flip_flip];exact i:Peel (r :: Y) w.flip.flip z) d
 obtain ⟨_,n⟩:=q.crossing (by rw [Color.flip_flip];exact p:Peel (u :: Q) s.flip.flip z) d
 exact m.head n

lemma responds (h:Comparison P u Q P r Q t R) (f:P≠[]):Keeps u r:= by
 intro z j
 obtain ⟨s,w,g,m⟩:=h.play.battle.force h.play.div h.play.fst h.play.snd h.play.lt.ne'
  f j (by simp)
 rw [g.extract m]
 exact m.damage

lemma impossible (h:Comparison P u Q X r Y t R) (p:P.length≤ X.length):False:= by
 have e:=h.position p
 have P':=h.play.battle.print.mid
 have X':=h.play.battle.symm.print.mid
 have l:=h.Pbare.agree h.Xbare P'.1 X'.1 e
 have r':=h.Qbare.agree h.Ybare P'.2.2.mid.1 X'.2.2.mid.1 (by
  have:=h.length;omega)
 subst X Y
 have g:u=r:= by
  by_cases f:P=[]
  ·subst P
   exact h.at_start
  exact h.play.battle.by_damage h.ubig (h.responds f) (h.rev.responds f)
 exact h.play.battle.neq h.play.div (by rw [g])
end Comparison

theorem Battle.slim (h:Battle L M):¬ Diverse L:= by
 intro v
 obtain ⟨_,_,q⟩:=h.any v
 obtain ⟨_,_,_,_,_,_,_,_,t,g⟩:=q.paired
 exact t.impossible g
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

lemma Chain.inter (h:Chain G a b S L) (n:BareRun L) (k:2≤ L.length) :
  (G.induce (S∩Away a b)).Connected:= by
 cases h with
 | nil=>simp at k
 | @cons a x b X Y M i u o j g =>
  have l:M≠[]:= by rintro rfl;simp at k
  have t:a∉Y:=fun h=>u (j.cross i h)
  obtain ⟨w,_⟩:=edge_pair_of_conn o.1 i j.fst (n _ (List.mem_cons_self ..)) u
  have d:(X∪Y)∩Away a b=Y \ {b}:= by
   rw [w]
   ext z
   simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_sdiff,Away,Set.mem_ofPred_eq]
   have:=j.snd
   grind
  rw [d]
  exact g.terminal l

lemma Chain.short (p:Chain (snip G a b) x y S L)
  (n:BareRun L) (high:NearHigh G)
  (o:∀ z∈S∩Away x y,z∈Away a b)
  (f:∀ z∈S∩Away x y,∀ w,G.Adj z w→ w∈S):L.length≤3:= by
 by_cases k:2≤ L.length
 ·have ne:=p.diff (by intro e;rw [e] at k;simp at k)
  have na:¬ (snip G a b).Adj x y:= by
   intro m
   have t:hinges (snip G a b) x y S=S :=
    eqOfCard (fun _ i=>i.1) (by rw [p.count_hinges,← p.span,n.span])
   have l:¬ S⊆({x,y}:Set V):= by
    intro r
    have u:=cardMono r
    rw [cardTwo ne,← p.span,n.span] at u
    omega
   obtain ⟨z,i,r⟩:=notSub.mp l
   have a:z∈hinges (snip G a b) x y S:=t.symm▸i
   exact a.2 (part_edge (self_part _ ⟨p.first,fun e=>r (Or.inl (Eq.symm e))⟩)
    ⟨p.last,fun e=>r (Or.inr (Eq.symm e))⟩ m)
  have through (T:Set V) (i:T⊆S∩Away x y) (c:(G.induce T).Connected)
    (tx:Touch G x T) (ty:Touch G y T):S∩Away x y⊆T:= by
   have sub:T⊆Away a b:=fun z d=>o z (i d)
   obtain ⟨v,j,g⟩:=tx
   obtain ⟨w,r,t⟩:=ty
   intro z l
   by_contra m
   have q:hinges (snip G a b) x y S=S :=
    eqOfCard (fun _ i=>i.1) (by rw [p.count_hinges,← p.span,n.span])
   have h:z∈hinges (snip G a b) x y S:=q.symm.subset l.1
   have f:T⊆S \ {z}:=Set.subset_sdiff_singleton (i.trans Set.inter_subset_left) m
   exact h.2 (part_edge (part_trans
    (part_edge (self_part _ ⟨p.first,l.2.1.symm⟩) (f j) ((snip_edge (sub j)).mpr g))
    (component_in ((snip_conn sub).mpr c) f j r))
    ⟨p.last,l.2.2.symm⟩ ((snip_edge (sub r)).mpr t).symm)
  obtain ⟨T,d,i⟩:=middle p.conn p.first p.last ne na
  have u:T⊆S∩Away x y:=Set.subset_inter d i.1
  have c:=p.inter n k
  have l:Narrow G x y (S∩Away x y):= by
   refine ⟨⟨Set.inter_subset_right,fun z i w m g=>⟨f _ i w g,m⟩⟩,
    (snip_conn (G:=G) (show S∩Away x y⊆Away a b from fun z r=>o z r)).mp c,?_,?_,through⟩
   ·obtain ⟨v,j,h⟩:=i.2.2.1
    exact ⟨_,u j,h.1⟩
   obtain ⟨v,j,h⟩:=i.2.2.2
   exact ⟨_,u j,h.1⟩
  have m:=(l.one_two high).2
  have z:=cardMono (show S⊆({x,y}:Set V)∪S∩Away x y from by
   intro z h
   by_cases j:z∈({x,y}:Set V)
   ·exact Or.inl j
   exact Or.inr ⟨h,fun e=>j (Or.inl e),fun e=>j (Or.inr e)⟩)
  have w:=Set.ncard_union_le ({x,y}:Set V) (S∩Away x y)
  rw [cardTwo ne] at w
  rw [← p.span,n.span] at z
  omega
 omega

lemma Summit.stem (h:Summit G a b k) (p:Strip G a b (L ++ M))
  (l:BareRun L):L.length≤3:= by
 obtain ⟨x,X,Y,r,f,j,w⟩:=Chain.cut p
 have t (z) (i:z∈X∩Away a x):z∈Away a b :=
  ⟨i.2.1,fun e=>i.2.2 (j.cross i.1 (e.symm▸f.last))⟩
 apply r.short l h.net.high t
 intro z i y g
 have s:(snip G a b).Adj z y:=((snip_edge (t _ i)).mpr g.symm).symm
 have n:=h.rail.wall z (w.symm.subset (Or.inl i.1)) (t _ i) y s
 rcases w.subset n with u|u
 ·exact u
 by_cases a:y=x
 ·exact a.symm▸j.fst
 exact ((j.gap _ i.1 i.2.2 _ u a).2 s).elim

lemma Summit.span (h:Summit G a b k) (p:Strip G a b L) :
  spanLen L+k+1=Fintype.card V∧k+2≤ spanLen L:= by
 have v:=Chain.span p
 have w:=Set.ncard_add_ncard_compl (inside G a b)
 rw [Nat.card_eq_fintype_card,h.size] at w
 have b:=(h.link.block h.net.free h.net.conn h.net.many).2
 rw [h.size] at b
 omega

lemma Solid.small_card (p:Solid G S) (i:a∈S) (j:b∈S) (n:a≠b)
  (c:S.ncard=3) (v:V) (m:v∈S∩Away a b) :
  S \ {v}={a,b}∧G.Adj a b :=
 edge_pair_of_conn (p.2 _) ⟨i,m.2.1.symm⟩ ⟨j,m.2.2.symm⟩
  (by have:=cardErase m.1 (finSet _);omega) n

lemma Link.keeps_small (h:Link G a b) (f:Link H c d) (p:Net G) (q:Net H)
  (i:(imprint G a b).size=3) (j:(imprint H c d).size=3) :
  Keeps (imprint G a b) (imprint H c d):= by
 change (band G a b).ncard=3 at i
 change (band H c d).ncard=3 at j
 have m:0<(inside H c d).ncard:= by rw [band_size f.2.2.1] at j;omega
 obtain ⟨z,v⟩:=(cardPos (finSet _)).mp m
 intro t x
 obtain ⟨y,w,rfl⟩:=Damage.out x
 have sa:=(h.block p.free p.conn p.many).1
 have sb:=(f.block q.free q.conn q.many).1
 have k:z∈band H c d∩Away c d:=⟨Or.inr v,inside_sub v⟩
 obtain ⟨o,l⟩:=sa.small_card (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) h.2.2.1 i y w
 obtain ⟨r,s⟩:=sb.small_card (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) f.2.2.1 j z k
 exact ⟨H,c,d,band H c d,z,Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),f.2.2.1,k,rfl,
  by rw [r,o];exact edge_iff s l⟩

lemma Link.triangle (h:Link G a b) (f:Link H c d) (p:Net G) (q:Net H)
  (i:(imprint G a b).size=3) (j:(imprint H c d).size=3) :
  imprint G a b=imprint H c d :=
 h.damage p q f i.ge (h.keeps_small f p q i j) (f.keeps_small h q p j i)

lemma Summit.only_edges (h:Summit G a b k) (p:Strip G a b L) (g:BareRun L):k=1:= by
 have n:=h.stem (L:=L) (M:=[]) (by rw [List.append_nil];exact p) g
 have j:=(h.span p).2
 rw [g.span] at j
 have:=h.pos
 omega

lemma Battle.active (h:Battle L M):∃ i,ActiveAt L i:= by
 apply h.print.not_bare
 intro l
 have m:=h.symm.print.bare_of_span (by rw [← h.span,l.span,h.length])
 have t:=l.agree m h.print h.symm.print h.length
 subst M
 obtain ⟨_,_,_,_,_,_,_,_,n,a,b,_,_,u,v⟩:=h
 have k:=a.only_edges u l
 apply n
 exact a.attach b (a.link.triangle b.link a.net b.net (a.count.trans (by omega))
  (b.count.trans (by omega))) u v
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {S T U:Set V} {e σ:V≃V}
 {L M N I J P Q R X Y Z:List (Color V)} {u r t s o z' g:Color V} {i j i' j':ℕ}

private structure Belt (G:SimpleGraph V) (a b:V) (k:ℕ) (L:List (Color V))
  (u:Color V) (M:List (Color V)):Prop where
 peak:Summit G a b k
 path:Strip G a b (L ++ u :: M)
 start:BareRun L
 stop:BareRun M
 big:3≤ u.size

omit [Fintype V] in
lemma run_rev (L:List (Color V)) (u:Color V) (M:List (Color V)) :
  mirror (L ++ u :: M)=mirror M ++ u.flip :: mirror L:= by simp [mirror]
namespace Belt

lemma rev (h:Belt G a b k L u M):Belt G b a k (mirror M) u.flip (mirror L) :=
 ⟨h.peak.rev,by rw [← run_rev];exact h.path.rev,h.stop.rev,h.start.rev,
  by rw [Color.size_flip];exact h.big⟩

lemma printed (h:Belt G a b k L u M):Printed (L ++ u :: M):=⟨_,_,_,_,h.path⟩

lemma left (h:Belt G a b k L u M):L.length≤3:=h.peak.stem h.path h.start

lemma span (h:Belt G a b k L u M) :
  spanLen (L ++ u :: M)=L.length+(u.size-1+M.length):= by
 rw [span_append,h.start.span,← h.stop.span]
 rfl

lemma width (h:Belt G a b k L u M) :
  L.length+M.length+u.size+k=Fintype.card V∧k+3≤ L.length+M.length+u.size:= by
 have e:=h.peak.span h.path
 have:=h.big
 rw [h.span] at e
 omega

lemma dim (h:Belt G a b k L u M) (g:Belt H c d k P r Q) (p:Problem G H) :
  L.length+M.length=P.length+Q.length∧u.size=r.size:= by
 have e:=(h.peak.sizes g.peak p h.path g.path).1
 have:=h.width
 have:=g.width
 simp only [List.length_append,List.length_cons] at e
 omega

lemma cap (h:Belt G a b k L u M):u.size≤ k+2:= by
 obtain ⟨x,y,T,p,rfl⟩:=Chain.panel h.path
 obtain ⟨l,_,rfl,_⟩:=h.peak.panel p
 change (band G x y).ncard≤_
 rw [band_size l.2.2.1]
 have:=h.peak.top _ _ l
 omega

lemma lower (h:Belt G a b k L u M) (s:Sole G a b k):u.size< k+2:= by
 have f:=h.cap
 obtain ⟨x,y,T,p,rfl⟩:=Chain.panel h.path
 obtain ⟨l,n,rfl,_⟩:=h.peak.panel p
 by_contra! g
 change k+2≤(band G x y).ncard at g
 change (band G x y).ncard≤_ at f
 rw [band_size l.2.2.1] at f g
 exact n (s x y ⟨h.peak.net,l,h.peak.pos,by omega,h.peak.top⟩)

lemma same_stems (h:Belt G a b k L u M) (g:Belt H c d k P r Q)
  (p:Problem G H) (l:L.length=P.length):L=P∧M=Q :=
 ⟨h.start.agree g.start h.printed.mid.1 g.printed.mid.1 l,
  h.stop.agree g.stop h.printed.mid.2.2 g.printed.mid.2.2 (by have:=(h.dim g p).1;omega)⟩

lemma triangle (h:Belt G a b k L u M) (g:Belt H c d k P r Q)
  (p:Problem G H) (m:u.size=3):u=r:= by
 have y:=(h.dim g p).2.symm.trans m
 obtain ⟨_,_,_,l,rfl⟩:=Chain.panel h.path
 obtain ⟨_,_,_,q,rfl⟩:=Chain.panel g.path
 obtain ⟨a,_,_,e⟩:=h.peak.panel l
 obtain ⟨b,_,_,f⟩:=g.peak.panel q
 rw [e] at m ⊢
 rw [f] at y ⊢
 exact a.triangle b h.peak.net g.peak.net m y
end Belt

lemma Summit.belt (h:Summit G a b k) (f:Summit H c d k) (s:Sole H c d k)
  (p:Problem G H) (n:¬ Nonempty (G ≃g H)) :
  ∃ L u M,Belt G a b k L u M:= by
 obtain ⟨P,l⟩:=h.rail.chain h.bicon
 obtain ⟨Q,m⟩:=f.rail.chain f.bicon
 have b:Battle P Q:=⟨_,_,_,_,_,_,_,p,n,h,f,(h.poles f s p).1,s,l,m⟩
 obtain ⟨_,L,u,M,rfl,rfl,t⟩:=b.active
 obtain ⟨i,j⟩:=b.print.sole b.slim t
 exact ⟨_,_,_,h,l,i,j,t⟩

omit [Fintype V] in
lemma Tick.rev (h:Tick L i):Tick (mirror L) (spanLen L-i):= by
 obtain ⟨P,Q,rfl,rfl⟩:=h
 exact ⟨_,_,mirror_append _ _,by rw [span_append,span_mirror];omega⟩

lemma Seen.tick (h:Seen L t):Tick L t.size:= by
 obtain ⟨_,_,_,_,e,v⟩:=h
 exact ⟨_,_,e,v.size.symm⟩

omit [Fintype V] in
lemma BareRun.gap (h:BareRun L) (m:L.length< i) (n:i+1< L.length+u.size) :
  ¬ Tick (L ++ u :: M) i:= by
 intro f
 obtain ⟨P,Q,w,l⟩:=f.back (by rw [h.span];omega)
 rw [h.span] at l
 cases P with
 | nil=>change 0=_ at l;omega
 | cons r P =>
  change r.size - 1+spanLen P=_ at l
  rw [← (List.cons.inj w).1] at l
  omega
namespace Belt

lemma aligned_le (h:Belt G a b k L u M) (g:Belt H c d k P r Q)
  (p:Problem G H) (s:Sole H c d k) (m:M.length≤ L.length) :
  P.length≤ L.length:= by
 by_contra! f
 have:=(h.dim g p).1
 have t:=(h.stop.rev.tick (i:=Q.length+1) (by rw [mirror_len];omega)).before
  (u.flip :: mirror L)
 have w:=g.stop.rev.miss (u:=r.flip) (Q:=mirror P)
  (by rw [Color.size_flip];exact g.big)
 rw [mirror_len Q] at w
 have n:Q.length+1< spanLen (mirror M ++ u.flip :: mirror L):= by
  rw [h.rev.span,mirror_len,mirror_len,Color.size_flip];have:=h.big;omega
 have v:=(h.peak.rev.missing g.peak.rev s.rev p h.rev.path g.rev.path
  (by omega) n t w).2
 have z:=((h.start.tick (i:=Q.length+1) (by omega)).before (u :: M)).rev
 apply v
 rw [← run_rev,span_mirror]
 exact z

lemma aligned (h:Belt G a b k L u M) (g:Belt H c d k P r Q)
  (p:Problem G H) (s:Sole H c d k) (m:M.length≤ L.length)
  (n:Q.length≤ P.length):P=L∧Q=M:= by
 have f:=(h.peak.poles g.peak s p).1
 exact g.same_stems h p.symm (le_antisymm (h.aligned_le g p s m) (g.aligned_le h p.symm f n))

lemma show_prefix (h:Belt G a b k L u M) (q:2≤ i) (s:i≤ L.length) :
  ∃ w,Seen (L ++ u :: M) w∧w.size=i:= by
 obtain ⟨P,Q,e,t⟩:=(h.start.tick s).before (u :: M)
 have m:Printed (P ++ Q):=e▸h.printed
 have l:=h.span
 have:=h.big
 rw [e,span_append] at l
 rw [e]
 obtain ⟨y,z,o⟩:=m.look (by omega) (by omega)
 exact ⟨y,z,o.trans t⟩

lemma watch (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (p:Problem G H) (s:Sole H c d k) (q:2≤ i) (w:i≤ L.length) :
  imprint G a b=imprint H c d ∨
   (imprint G a b=imprint H d c∧Tick (mirror M ++ r.flip :: mirror L) i):= by
 obtain ⟨y,v,t⟩:=h.show_prefix q w
 rcases h.peak.echo g.peak s p h.path g.path y v with l|l
 ·exact Or.inl l.1
 rw [run_rev] at l
 exact Or.inr ⟨l.1.trans imprint_rev.symm,t▸l.2.tick⟩

lemma imprinted (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (p:Problem G H) (s:Sole H c d k) (n:2≤ L.length)
  (f:M.length< L.length) (j:M≠[]∨4≤ u.size) :
  imprint G a b=imprint H c d:= by
 let i:=max 2 (M.length+1)
 have y:=g.big
 have e:=(h.dim g p).2
 have l:1≤ M.length∨4≤ u.size:=j.imp List.length_pos_iff.mpr id
 rcases h.watch g p s (i:=i) (le_max_left _ _) (by unfold i;omega) with t|t
 ·exact t
 exact (g.stop.rev.gap (by rw [mirror_len];unfold i;omega)
  (by rw [mirror_len,Color.size_flip];unfold i;omega) t.2).elim
end Belt

lemma Hurt.only (j:Hurt (L ++ u :: M) t) (p:BareRun L) (q:BareRun M) :
  ∃ r,Dent L u M t r:= by
 obtain ⟨X,v,Y,r,e,a⟩:=j
 have m:=a.hit.active
 rw [← e] at m
 obtain ⟨rfl,rfl,rfl⟩:=ActiveAt.ident e (m.single p q).symm
 exact ⟨_,a⟩
namespace Belt

lemma close (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (i:imprint G a b=imprint H c d) (j:u=r):Nonempty (G ≃g H):= by
 subst r
 exact h.peak.attach g.peak i h.path g.path

lemma dam (h:Belt G a b k L u M) (g:Belt H c d k X r Y)
  (s:Keeps u r) (m:Keeps r u):u=r:= by
 have n:=h.big
 obtain ⟨_,_,_,l,rfl⟩:=Chain.panel h.path
 obtain ⟨_,_,_,q,rfl⟩:=Chain.panel g.path
 obtain ⟨i,_,_,f⟩:=h.peak.panel l
 obtain ⟨j,_,_,o⟩:=g.peak.panel q
 rw [f] at n
 rw [f,o] at s m ⊢
 exact i.damage h.peak.net g.peak.net j n s m

lemma chase (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (l:L≠[]) (y:M≠[]) (i:imprint G a b=imprint H c d)
  (n:imprint G a b≠imprint H d c) (p:Problem G H) (s:Sole H c d k) :
  Keeps u r:= by
 intro z t
 obtain ⟨v,j,e,f⟩:=h.peak.start_damage h.path l t (fun m=>(y m).elim)
 obtain ⟨w,u,q⟩:=h.peak.recover g.peak s p i j e
 obtain ⟨_,k⟩:=(h.peak.wound g.peak g.path j u e (q.resolve_right (fun m=>n m.1))).only
  g.start g.stop
 rw [f.extract k]
 exact k.damage

lemma reverse_ne (n:imprint G a b≠imprint H d c):imprint H c d≠imprint G b a:= by
 intro w
 apply n
 rw [imprint_rev (G:=H),w,imprint_rev]

lemma chiral (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (l:L≠[]) (y:M≠[]) (i:imprint G a b=imprint H c d)
  (n:imprint G a b≠imprint H d c) (p:Problem G H) (s:Sole H c d k) :
  Nonempty (G ≃g H) :=
 h.close g i (h.dam g (h.chase g l y i n p s)
  (g.chase h l y i.symm (reverse_ne n) p.symm (h.peak.poles g.peak s p).1))

lemma rotate (h:Belt G a b k L u M) (e:L.length=M.length) :
  Belt G b a k L u.flip M:= by
 have v:=h.rev
 have a:=v.start.agree h.start v.printed.mid.1 h.printed.mid.1 (by rw [mirror_len,e])
 have b:=v.stop.agree h.stop v.printed.mid.2.2 h.printed.mid.2.2 (by rw [mirror_len,e])
 rw [a,b] at v
 exact v

lemma balanced (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (n:L≠[]) (e:L.length=M.length)
  (p:Problem G H) (s:Sole H c d k)
  (ae:imprint G a b=imprint H c d∨imprint G a b=imprint H d c)
  (be:u=r∨u=r.flip):Nonempty (G ≃g H):= by
 have m:M≠[]:=fun t=>n (List.eq_nil_of_length_eq_zero (by rw [e,t];rfl))
 rcases ae with i|i
 ·by_cases k:imprint G a b=imprint H d c
  ·exact be.elim (h.close g i) (h.close (g.rotate e) k)
  exact h.chiral g n m i k p s
 by_cases k:imprint G a b=imprint H c d
 ·exact be.elim (h.close g k) (h.close (g.rotate e) i)
 exact h.chiral (g.rotate e) n m i k p s.rev
end Belt
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

lemma Joint.weight (h:Joint G b U W) :
  (U∪W).ncard+1=U.ncard+W.ncard:= by
 have e:U∩W={b}:=setEq (fun _ i=>h.cross i.1 i.2)
  (oneSub.mpr ⟨h.fst,h.snd⟩)
 simpa only [e,cardOne] using Set.ncard_union_add_ncard_inter U W

omit [Fintype V] in
lemma Lead.minus (h:Lead G a S (u :: L)):(G.induce (S \ {a})).Connected:= by
 cases h with
 | @cons a b U W _ p n s j q =>
  have i:a∉W:=fun g=>n (j.cross p g)
  rw [Set.union_sdiff_distrib,eraseEq i]
  exact unionConn (s.2 _).preconnected q.rest.1.preconnected
   ⟨b,⟨j.fst,n.symm⟩,j.snd⟩

lemma Joint.take_tail (j:Joint G d P Q) (g:Joint G b U W)
  (s:Solid G U) (p:a∈U) (i:a∈P) (n:a≠d)
  (c:(G.induce Q).Connected) (k:2≤ Q.ncard)
  (m:U∪W⊆P∪Q) (t:Q⊆U∪W):b∈P∧Q⊆W:= by
 have e:=j.no_pass (unionL.trans m) (s.2 _) i p n
 refine ⟨e g.fst,?_⟩
 by_cases l:b∈Q
 ·have f:=j.cross (e g.fst) l
  intro v hv
  rcases t hv with h|h
  ·exact ((j.cross (e h) hv).trans f.symm).symm▸g.snd
  exact h
 have h:¬ Q⊆({d}:Set V):= by
  intro f
  have:=cardMono f
  rw [cardOne] at this
  omega
 obtain ⟨v,hv,f⟩:=notSub.mp h
 have w:v∈W:=(t hv).resolve_left (fun r=>f (j.cross (e r) hv))
 exact g.rev.no_pass (t.trans (unionSwap _ _).subset)
  (by rw [eraseEq l];exact c) w hv (fun z=>l (z▸hv))

lemma Lead.shed (h:Lead G a S (L ++ [u])) (b:BareRun L) (j:Joint G d P Q)
  (i:a∈P) (c:(G.induce Q).Connected) (k:2≤ Q.ncard)
  (m:S⊆P∪Q) (t:Q⊆S) (n:S.ncard< spanLen (L ++ [u])+Q.ncard) :
  ∃ I X,BareRun I∧Row G a d S I d X Q:= by
 induction L generalizing a S <;> by_cases ad:a=d
 all_goals
  try
   subst a
   have g:(G.induce (S \ {d})).Connected:= by
    exact Lead.minus h
   have f:¬ Q⊆({d}:Set V):= by
    intro l
    have:=cardMono l
    rw [cardOne] at this
    omega
   obtain ⟨v,hv,vd⟩:=notSub.mp f
   have e:=j.rev.no_pass (m.trans (unionSwap _ _).subset) g hv (t hv) vd
   refine ⟨[],{d},.nil _,.nil _,c,j.snd,⟨rfl,j.snd,?_⟩,?_⟩
   ·exact fun _ l f=>(f l).elim
   rw [Set.union_eq_self_of_subset_left (oneSub.mpr j.snd)]
   exact setEq e t
 ·cases h with
  | @cons _ y U W _ p _ s g q =>
   have:=cardMono (j.take_tail g s p i ad c k m t).2
   have:=g.weight
   change (U∪W).ncard< U.ncard - 1+0+Q.ncard at n
   have l:=cardMono (oneSub.mpr p)
   rw [cardOne] at l
   omega
 ·rename_i r L ih
  cases h with
  | @cons _ y U W _ p f s g q =>
   obtain ⟨r,l⟩:=j.take_tail g s p i ad c k m t
   have sz:U.ncard=2:=b (tag G a y U) (by simp)
   have z:W.ncard< spanLen (L ++ [u])+Q.ncard:= by
    change (U∪W).ncard< U.ncard - 1+spanLen (L ++ [u])+Q.ncard at n
    have:=g.weight
    omega
   obtain ⟨I,X,w,o⟩:=ih q (fun v hv=>b v (by simp [hv])) r
    (unionR.trans m) l z
   obtain ⟨e,_,_,a',rfl⟩:=o
   refine ⟨tag G a y U :: I,U∪X,?_,.cons p f s
    (g.rev.glance unionL e.first).rev e,c,j.snd,g.group a' e.first,
    (Set.union_assoc _ _ _).symm⟩
   intro v hv
   rcases List.mem_cons.mp hv with rfl|hv
   ·exact sz
   exact w v hv

private structure Fork (G:SimpleGraph V) (a:V) (S P Q:Set V) (k:ℕ):Prop where
 all:S=P∪Q
 gap:Joint G a P Q
 left:(G.induce P).Connected
 right:(G.induce Q).Connected
 short:P.ncard=k+1
 long:k+1< Q.ncard
 tail:(G.induce (Q \ {a})).Connected
namespace Fork

omit [Fintype V] in
lemma image (h:Fork G a S P Q k) (m:OnSet G H e S) :
  Fork H (e a) (e '' S) (e '' P) (e '' Q) k:= by
 have f:=h.all
 subst S
 refine ⟨Set.image_union _ _ _,h.gap.image m,
  (m.mono unionL).iso.some.connected_iff.mp h.left,
  (m.mono unionR).iso.some.connected_iff.mp h.right,
  (cardImg _ e.injective).trans h.short,
  by rw [cardImg _ e.injective];exact h.long,?_⟩
 have t:=(m.mono (diffSub.trans unionR)).iso.some.connected_iff.mp h.tail
 rwa [imgDiff e.injective,imgOne] at t

lemma equal (h:Fork G a S P Q k) (g:Fork G b S X Y k):Q.ncard=Y.ncard:= by
 have t:=h.gap.weight
 have v:=g.gap.weight
 rw [← h.all,h.short] at t
 rw [← g.all,g.short] at v
 omega

lemma within (h:Fork G a S P Q k) (g:Fork G b S X Y k)
  (l:(G.induce (Q \ {b})).Connected):Q=Y:= by
 have i:¬ Q⊆X:=fun r=>(g.short▸cardMono r:Q.ncard≤ k+1).not_gt h.long
 obtain ⟨v,o,t⟩:=notSub.mp i
 have m:Q⊆X∪Y:=unionR.trans (h.all.symm.trans g.all).subset
 have n:v≠b:=fun f=>t (f.symm▸g.gap.fst)
 exact eqOfCard
  (g.gap.rev.no_pass (m.trans (unionSwap _ _).subset) l ((m o).resolve_left t) o n)
  (h.equal g).ge

lemma opposite (h:Fork G a S P Q k) (g:Fork G b S X Y k):b∈Q:= by
 by_contra w
 exact w ((h.within g (by rw [eraseEq w];exact h.right)).symm▸g.gap.snd)

lemma behind (h:Fork G a S P Q k) (g:Fork G b S X Y k) (n:a≠b):X⊆Q:= by
 have f:a∉X:=fun r=>n (g.gap.cross r (g.opposite h))
 exact h.gap.rev.no_pass
  (unionL.trans ((g.all.symm.trans h.all).trans (unionSwap _ _)).subset)
  (by rw [eraseEq f];exact g.left) (h.opposite g) g.gap.fst n.symm

lemma shared (h:Fork G a S P Q k) (g:Fork G a S X Y k):P=X∧Q=Y:= by
 have e:=h.within g h.tail
 subst Y
 refine ⟨eqOfCard ?_ (by rw [h.short,g.short]),rfl⟩
 intro v hv
 rcases (h.all.symm.trans g.all).subset (Or.inl hv) with t|t
 ·exact t
 exact (h.gap.cross hv t).symm▸g.gap.fst
end Fork

private def Grown (u r:Color V) :=
 ∃ (G:SimpleGraph V) (a b:V),∃ S L P Q,BareRun L∧Row G a b S L b P Q ∧
  tag G a a S=u∧tag G b b Q=r

lemma Grown.same (h:Grown u r) (g:Grown t r) (k:u.size=t.size):u=t:= by
 obtain ⟨G,a,b,S,L,P,Q,l,o,rfl,rfl⟩:=h
 obtain ⟨H,c,d,T,M,X,Y,m,z,rfl,r⟩:=g
 have i:Q.ncard=Y.ncard:=congrArg Color.size r.symm
 change S.ncard=T.ncard at k
 have e:L=M:= by
  rw [o.size,z.size,l.span,m.span,i] at k
  exact l.agree m ⟨_,_,_,_,o.first⟩ ⟨_,_,_,_,z.first⟩ (by omega)
 subst M
 obtain ⟨e,s,v,p,q⟩:=(tag_eq o.first.first o.first.last).mp (o.first.match_tag z.first)
 obtain ⟨f,j,_,w,u⟩:=(tag_eq o.last o.last).mp r.symm
 have a':=z.gap
 rw [← p,← w,← v] at a'
 obtain ⟨t,h,y,n⟩:=o.gap.glue a' (j.trans v.symm) q u
 rw [o.all,z.all]
 have b':t a=c:=(h o.first.first).trans s
 refine (tag_eq (U:=P∪Q) (Or.inl o.first.first) (Or.inl o.first.first)).mpr ⟨t,b',b',?_,n⟩
 rw [Set.image_union,Set.image_congr h,Set.image_congr y,p,w]

private def baseEnd (G:SimpleGraph V) (a b:V):=band G a b \ {a}

private def pathEnd (G:SimpleGraph V) (a b:V):=(inside G a b)ᶜ \ {a}

private def baseView (G:SimpleGraph V) (a b:V):=tag G b b (baseEnd G a b)

private def pathView (G:SimpleGraph V) (a b:V):=tag G b b (pathEnd G a b)
namespace Summit

lemma fork (h:Summit G a b k) :
  Fork G b {x | x≠a} (baseEnd G a b) (pathEnd G a b) k:= by
 have n:=h.link.2.2.1
 have f:{x | x≠a}=baseEnd G a b∪pathEnd G a b:= by
  ext x
  simp only [baseEnd,pathEnd,band,Set.mem_ofPred_eq,Set.mem_union,Set.mem_insert_iff,
   Set.mem_singleton_iff,Set.mem_compl_iff,Set.mem_sdiff]
  tauto
 have i:b∈pathEnd G a b :=
  ⟨fun l=>(inside_sub l).2 rfl,n.symm⟩
 have j:Joint G b (baseEnd G a b) (pathEnd G a b):= by
  refine ⟨⟨Or.inl (Or.inr rfl),n.symm⟩,i,?_⟩
  intro x hx nx y hy ny
  have l:x∈inside G a b:=hx.1.resolve_left (fun t=>t.elim hx.2 nx)
  exact ⟨fun z=>hy.1 (z▸l),fun q=>hy.1 (inside_closed.2 x l y ⟨hy.2,ny⟩ q)⟩
 have t:pathEnd G a b \ {b}=(band G a b)ᶜ:= by
  ext x
  simp [pathEnd,band]
  tauto
 refine ⟨f,j,h.solid.2 a,j.connected (f▸h.net.conn a),?_,?_,by rw [t];exact h.through.2.1⟩
 ·have u:=cardErase (show a∈band G a b from Or.inl (Or.inl rfl))
   (finSet _)
  rw [h.count] at u
  unfold baseEnd
  omega
 have u:=cardErase i (finSet _)
 rw [t] at u
 have:=h.outside
 omega

lemma truncated (h:Summit G a b k) (p:Strip G a b L) :
  Truncated (mirror L) (pathView G a b):= by
 have j:=h.fork.gap.snd
 refine ⟨_,_,_,_,p.rev,h.link.2.2.1.symm,?_⟩
 rw [inside_flip (a:=b) (b:=a)]
 unfold pathView
 exact (tag_eq j j).mpr ⟨Equiv.refl _,rfl,rfl,Set.image_id _,
  unchanged (a:=b) (b:=a) (fun t=>t.2.2 rfl)⟩

lemma base (h:Summit G a b k) (v:imprint G a b=imprint H c d) :
  baseView G a b=baseView H c d:= by
 have i:a∈band G a b:=Or.inl (Or.inl rfl)
 have j:b∈band G a b:=Or.inl (Or.inr rfl)
 obtain ⟨e,m,n,r,t⟩:=(tag_eq i j).mp v
 exact (tag_eq h.fork.gap.fst h.fork.gap.fst).mpr ⟨e,n,n,
  by rw [baseEnd,imgDiff e.injective,r,imgOne,m,baseEnd],
  t.mono diffSub⟩
end Summit

omit [Fintype V] in
lemma Reads.out (h:Reads (tag G a a S) L):Lead G a S L:= by
 obtain ⟨H,c,T,i,m,t⟩:=h
 obtain ⟨f,rfl,_,rfl,n⟩:=(tag_eq i i).mp t
 exact m.image n

lemma Fork.shift (h:Fork G a S P Q k) (g:Fork G b S X Y k)
  (i:0< k) (n:a≠b) (l:Reads (tag G a a Q) (L ++ [u])) (m:BareRun L)
  (s:Q.ncard< spanLen (L ++ [u])+(k+1)) :
  Grown (tag G a a Q) (tag G b b X):= by
 have v:Q⊆Y∪X:=unionR.trans
  ((h.all.symm.trans g.all).trans (unionSwap _ _)).subset
 obtain ⟨I,R,i,r⟩:=l.out.shed m g.gap.rev (g.opposite h) g.left
  (by rw [g.short];omega) v (h.behind g n) (by rw [g.short];exact s)
 exact ⟨_,_,_,_,_,_,_,i,r,rfl,rfl⟩

lemma Summit.pole_card (h:Summit G a b k) (f:Summit H c d k) (o:Card G H a c e)
  (p:Reads (pathView G a b) (L ++ [u])) (s:BareRun L)
  (m:(pathView G a b).size< spanLen (L ++ [u])+(k+1)) :
  (e b=d∧pathView G a b=pathView H c d∧baseView G a b=baseView H c d) ∨
   (e b≠d∧Grown (pathView G a b) (baseView H c d)):= by
 have g:=f.fork.image o.inverse.edges
 rw [o.inverse.remaining] at g
 have x:=f.fork
 have y:=h.fork
 have i:pathView H c d=tag G (e.symm d) (e.symm d) (e.symm '' pathEnd H c d) :=
  (tag_eq x.gap.snd x.gap.snd).mpr ⟨_,rfl,rfl,rfl,
   o.inverse.edges.mono (unionR.trans x.all.symm.subset)⟩
 have j:baseView H c d=tag G (e.symm d) (e.symm d) (e.symm '' baseEnd H c d) :=
  (tag_eq x.gap.fst x.gap.fst).mpr ⟨_,rfl,rfl,rfl,
   o.inverse.edges.mono (unionL.trans x.all.symm.subset)⟩
 by_cases r:e b=d
 ·have n:=e.eq_symm_apply.mpr r
  rw [← n] at i j g
  obtain ⟨v,w⟩:=y.shared g
  rw [← v] at j
  rw [← w] at i
  exact Or.inl ⟨r,i.symm,j.symm⟩
 exact Or.inr ⟨r,j.symm▸y.shift g h.pos (fun l=>r (e.eq_symm_apply.mp l)) p s m⟩
namespace Belt

lemma read (h:Belt G a b k L u M) (n:2≤ L.length) :
  Reads (pathView G a b) (mirror M ++ [u.flip]):= by
 have t:=h.peak.truncated h.path
 rw [run_rev] at t
 have v:Truncated ((mirror M ++ [u.flip]) ++ mirror L) (pathView G a b):= by
  rw [List.append_assoc]
  exact t
 exact v.read (by rw [h.start.rev.span,mirror_len];exact n)

lemma extent (h:Belt G a b k L u M) :
  (pathView G a b).size=L.length+(u.size-1+M.length):= by
 rw [(h.peak.truncated h.path).size,span_mirror,h.span]

lemma shifted (h:Belt G a b k L u M) (f:Summit H c d k) (o:Card G H a c e)
  (n:2≤ L.length) (l:L.length≤ k) :
  (e b=d∧pathView G a b=pathView H c d∧baseView G a b=baseView H c d) ∨
   (e b≠d∧Grown (pathView G a b) (baseView H c d)):= by
 apply h.peak.pole_card f o (h.read n) h.stop.rev
 rw [h.extent,span_append,h.stop.rev.span,mirror_len]
 change _< M.length+(u.flip.size-1+0)+_
 rw [Color.size_flip]
 omega

lemma front (h:Belt G a b k L u M) (f:Belt H c d k L r M) (n:2≤ L.length)
  (m:pathView G a b=pathView H c d):u=r:= by
 have p:=h.read n
 rw [m] at p
 have q:=p.same (f.read n) (by simp)
 have i:=List.cons.inj (List.append_cancel_left q) |>.1
 simpa only [Color.flip_flip] using congrArg Color.flip i

lemma across_pole (h:Belt G a b k L u M) (f:Belt H c d k L r M) (p:Problem G H)
  (o:Card G H a c e) (n:2≤ L.length) (l:L.length≤ k)
  (i:baseView G a b=baseView H c d):u=r:= by
 rcases h.shifted f.peak o n l with m|m
 ·exact h.front f n m.2.1
 rcases f.shifted h.peak o.inverse n l with j|j
 ·exact (m.1 (e.eq_symm_apply.mp j.1.symm)).elim
 apply h.front f n
 rw [i] at j
 exact m.2.same j.2 (by rw [h.extent,f.extent,(h.dim f p).2])
end Belt
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {S T U:Set V} {e σ:V≃V}
 {L M N I J P Q R X Y Z:List (Color V)} {u r t s o z' g:Color V} {i j i' j':ℕ}
namespace Belt

lemma unlike (h:Belt G a b k L u M) (g:Belt H c d k L r M) (n:2≤ L.length)
  (l:M.length< L.length):pathView G a b≠pathView H d c:= by
 intro t
 have v:=h.read n
 rw [t] at v
 have q:Truncated (L ++ r :: M) (pathView H d c):= by
  simpa only [mirror_mirror] using g.peak.rev.truncated g.path.rev
 have i:(mirror M ++ [u.flip]).length≤ L.length:= by simp [mirror_len];omega
 let j:=(mirror M ++ [u.flip]).length
 have q':Truncated (L.take j ++ (L.drop j ++ r :: M)) (pathView H d c):= by
  rwa [← List.append_assoc,List.take_append_drop]
 have f:2≤ spanLen (L.drop j ++ r :: M):= by
  rw [span_append]
  change _≤_+(r.size-1+_)
  have:=g.big
  omega
 have y:mirror M ++ [u.flip]=L.take j :=
  v.same (q'.read f) (by rw [List.length_take,min_eq_left i])
 have m:u.flip∈L:=List.mem_of_mem_take (i:=j) (a:=u.flip) (l:=L) (by rw [← y];simp)
 have w:=h.start _ m
 rw [Color.size_flip] at w
 exact (by have:=h.big;omega)

lemma opposed (h:Belt G a b k L u M) (g:Belt H c d k L r M) (p:Problem G H)
  (n:2≤ L.length) (l:L.length≤ k) (s:M.length< L.length)
  (i:imprint G a b=imprint H c d) (m:Card G H a d e) (q:Card G H b c σ) :
  u=r:= by
 have j:=(h.shifted g.peak.rev m n l).resolve_left (fun t=>h.unlike g n s t.2.1)
 have o:=(g.shifted h.peak.rev q.inverse n l).resolve_left (fun t=>g.unlike h n s t.2.1)
 have v:=h.peak.rev.base (show imprint G b a=imprint H d c by
  rw [imprint_rev,imprint_rev (G:=H),i])
 rw [v] at o
 exact h.front g n (j.2.same o.2 (by rw [h.extent,g.extent,(h.dim g p).2]))

lemma uneven (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (p:Problem G H) (s:Sole H c d k) (n:2≤ L.length)
  (m:M.length< L.length) (j:M≠[]∨4≤ u.size):Nonempty (G ≃g H):= by
 have i:=h.imprinted g p s n m j
 apply h.close g i
 by_cases y:u.size=3
 ·exact h.triangle g p y
 have z:L.length≤ k:= by
  have:=h.lower (h.peak.poles g.peak s p).1
  have:=h.big
  have:=h.left
  omega
 rcases (h.peak.poles g.peak s p).2 with ⟨⟨_,e⟩,_⟩|⟨⟨_,e⟩,⟨_,f⟩⟩
 ·exact h.across_pole g p e n z (h.peak.base i)
 exact h.opposed g p n z m i e f

lemma matched (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (p:Problem G H) (s:Sole H c d k) (n:2≤ L.length)
  (m:L.length=M.length):Nonempty (G ≃g H):= by
 have i:=(h.watch g p s le_rfl n).imp_right And.left
 have o:L≠[]:=fun t=>by rw [t] at n;simp at n
 have f:M≠[]:=fun t=>by rw [m,t] at n;simp at n
 by_cases y:u.size=3
 ·exact h.balanced g o m p s i (Or.inl (h.triangle g p y))
 have z:L.length≤ k:= by
  have:=h.lower (h.peak.poles g.peak s p).1
  have:=h.big
  have:=h.left
  omega
 by_cases l:imprint G a b=imprint H c d
 ·by_cases a':imprint G a b=imprint H d c
  ·rcases (h.peak.poles g.peak s p).2 with ⟨⟨_,e⟩,_⟩|⟨⟨_,e⟩,_⟩
   ·exact h.close g l (h.across_pole g p e n z (h.peak.base l))
   exact h.close (g.rotate m) a' (h.across_pole (g.rotate m) p e n z (h.peak.base a'))
  exact h.chiral g o f l a' p s
 exact h.chiral (g.rotate m) o f (i.resolve_left l) l p s.rev
end Belt
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

omit [Fintype V] in
lemma Lead.truncate (h:Lead G a S (u :: L)):Lead G a S [u]:= by
 cases h with
 | cons p n s j q =>
  obtain ⟨c,_,v,w⟩:=q.rest
  exact .cons p n s j (.nil c j.snd v w)

lemma Grown.no_first (h:Grown u r) (s:2≤ r.size) (n:r.size< u.size)
  (p:Reads u [t]) (v:3≤ t.size):False:= by
 obtain ⟨G,a,b,S,L,P,Q,l,j,rfl,rfl⟩:=h
 change 2≤ Q.ncard at s
 change Q.ncard< S.ncard at n
 rw [j.size,l.span] at n
 have m:¬ Q⊆({b}:Set V):= by
  intro f
  have:=cardMono f
  rw [cardOne] at this
  omega
 obtain ⟨_,i,g⟩:=notSub.mp m
 have y:=j.first.lead j.gap j.next i g
 rw [← j.all] at y
 cases L with
 | nil=>simp at n
 | cons r L =>
  have f:=(List.cons.inj (p.out.unique y.truncate rfl)).1
  exact l.empty _ v (by rw [f];simp)

lemma Summit.low_reflect (h:Summit G a b 2) (m:baseView G a b=baseView G b a) :
  imprint G a b=imprint G b a:= by
 have j:=h.fork
 obtain ⟨e,r,_,s,t⟩:=(tag_eq j.gap.fst j.gap.fst).mp m
 have f:baseEnd G a b \ {b}=inside G a b:= by
  ext x
  constructor
  ·rintro ⟨⟨k,l⟩,v⟩
   exact k.resolve_left (fun y=>y.elim l v)
  intro y
  exact ⟨⟨Or.inr y,(inside_sub y).1⟩,(inside_sub y).2⟩
 have w:baseEnd G b a \ {a}=inside G a b:= by
  rw [baseEnd,band_flip,Set.sdiff_sdiff_comm]
  exact f
 have p:e '' inside G a b=inside G a b:= by
  rw [← f,imgDiff e.injective,imgOne,r,s,w,f]
 have g:inside G a b⊆baseEnd G a b:=f.symm.subset.trans diffSub
 have d:∀ x∈inside G a b,e x∈inside G a b :=
  fun _ y=>p.subset (imageMem _ y)
 have u:∀ x∈inside G a b,e (e x)=x:= by
  intro x y
  by_cases l:x=e x
  ·exact (congrArg e l).symm.trans l.symm
  have z:=eqOfCard
   (insSub y (oneSub.mpr (d x y)))
   (by rw [h.size,cardTwo l])
  have v:=z.symm.subset (d _ (d x y))
  exact v.resolve_right (fun q=>l (e.injective q).symm)
 have y:∀ x∈inside G a b,G.Adj a (e x)↔G.Adj b x:= by
  intro x q
  simpa only [r] using t b j.gap.fst x (g q)
 have o:Copy ⟨G,a,b⟩ (inside G a b) ⟨G,b,a⟩ (inside G a b):= by
  refine ⟨_,p,t.mono g,?_,y⟩
  intro x q
  simpa only [u x q] using (y _ (d x q)).symm
 have n:=h.link.2.2.1
 rw [imprint,imprint,band_flip (a:=b)]
 exact (tag_eq (U:=band G a b) (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))).mpr
  (by simpa only [Frame.slab,band,Set.pair_comm b a] using
   (o.slab_match inside_sub (by rw [Frame.out,away_comm];exact inside_sub) n n.symm
    (Iff.intro SimpleGraph.Adj.symm SimpleGraph.Adj.symm)))
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {S T U:Set V} {e σ:V≃V}
 {L M N I J P Q R X Y Z:List (Color V)} {u r t s o z' g:Color V} {i j i' j':ℕ}

omit [Fintype V] in
lemma Lead.not_solid (h:Lead G a S [u]) (s:Solid G S):False:= by
 cases h with
 | cons p n _ j q =>
  obtain ⟨_,_,y,f⟩:=q.rest
  exact f (j.cross (j.no_pass subRefl (s.2 _) p (Or.inl p) n (Or.inr y)) y)

lemma Seen.full_head (h:Seen (u :: L) r) (j:u.size=r.size) (g:Reads r [t]) :
  False:= by
 obtain ⟨m,_,P,_,s,k⟩:=h
 have z:=k.size
 cases P with
 | nil=>change _=0 at z;omega
 | cons v P =>
  have e:=(List.cons.inj s).1
  subst v
  change _=u.size-1+spanLen P at z
  have y:P≠[]:= by
   intro e
   subst P
   change _=u.size-1+0 at z
   omega
  obtain ⟨G,a,b,S,l,_,rfl⟩:=k
  cases l with
  | @cons _ x _ X Y _ i _ f n p =>
   have t:=p.diff y
   have w:b∉X:=fun e=>t (n.cross e p.last).symm
   change X.ncard=((X∪Y) \ {b}).ncard at j
   have k:X=(X∪Y) \ {b}:=eqOfCard
    (fun _ e=>⟨Or.inl e,fun v=>w (v▸e)⟩) j.ge
   exact g.out.not_solid (k▸f)
namespace Belt

lemma long_tip (h:Belt G a b k L u []) (g:Belt H c d k L r []) (p:Problem G H)
  (s:Sole H c d k) (m:u.size=3) (n:L.length=3):Nonempty (G ≃g H):= by
 have t:=h.triangle g p m
 apply h.close g _ t
 obtain ⟨o,v,l⟩:=h.show_prefix (by decide:2≤3) n.ge
 rcases h.peak.echo g.peak s p h.path g.path o v with f|f
 ·exact f.1
 have y:=f.2
 rw [run_rev] at y
 change Seen (r.flip :: mirror L) o at y
 cases L with
 | nil=>contradiction
 | cons z L =>
  have q:=h.start z (by simp)
  have a:Seen ([z] ++ (L ++ u :: [])) o:=v
  exact (y.full_head (by rw [Color.size_flip,← t,m,l]) (a.read
   (by change z.size-1+0+2≤_;omega))).elim

lemma short_tip (h:Belt G a b 2 L u []) (g:Belt H c d 2 L r []) (p:Problem G H)
  (s:Sole H c d 2) (m:u.size=3) (n:L.length=2):Nonempty (G ≃g H):= by
 apply h.close g _ (h.triangle g p m)
 rcases h.watch g p s le_rfl n.ge with v|v
 ·exact v
 have i:∀ x y,Summit H x y 2→(∃ e,Card G H a x e) →
   pathView G a b=pathView H x y∧baseView G a b=baseView H x y:= by
  rintro x y f ⟨e,q⟩
  rcases h.shifted f q n.ge n.le with t|t
  ·exact t.2
  have j:(baseView H x y).size=3:=f.fork.short
  exact (t.2.no_first (by omega) (by simp [j,h.extent,m,n])
   (h.read n.ge) (by rw [Color.size_flip,m])).elim
 rcases (h.peak.poles g.peak s p).2 with l|l
 ·have w:=(i c d g.peak l.1).2
  have z:=h.peak.base v.1
  exact v.1.trans (g.peak.low_reflect (w.symm.trans z)).symm
 exact (h.unlike g n.ge (by simp [n]) (i d c g.peak.rev l.1).1).elim

theorem stretched (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (p:Problem G H) (s:Sole H c d k) (n:2≤ L.length)
  (m:M.length≤ L.length):Nonempty (G ≃g H):= by
 rcases m.eq_or_lt with i|i
 ·exact h.matched g p s n i.symm
 by_cases j:M≠[]∨4≤ u.size
 ·exact h.uneven g p s n i j
 push Not at j
 obtain ⟨rfl,w⟩:=j
 have:=h.big
 have k':=h.left
 rcases (show L.length=3∨L.length=2 by omega) with l|l
 ·exact h.long_tip g p s (by omega) l
 have:=h.lower (h.peak.poles g.peak s p).1
 have f:=h.width.2
 rw [List.length_nil] at f
 obtain rfl:k=2:= by omega
 exact h.short_tip g p s (by omega) l
end Belt
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

 {z' x' y' a' b':V}
section
omit [Fintype V]

private def Kind (u r:Color V):=u=r∨u=r.flip

lemma Kind.symm (h:Kind u r):Kind r u:= by
 rcases h with rfl|rfl
 ·exact Or.inl rfl
 exact Or.inr (Color.flip_flip _).symm

lemma Kind.rev (h:Kind u r):Kind u.flip r:= by
 rcases h with rfl|rfl
 ·exact Or.inr rfl
 exact Or.inl (Color.flip_flip _)

lemma Kind.trans (h:Kind u r) (g:Kind r t):Kind u t:= by
 rcases h with rfl|rfl
 ·exact g
 exact g.rev
end

lemma band_a (G:SimpleGraph V) (a b:V):a∈band G a b:=Or.inl (Or.inl rfl)

lemma band_b (G:SimpleGraph V) (a b:V):b∈band G a b:=Or.inl (Or.inr rfl)

lemma in_inner (i:v∈band G a b) (n:v∉core G) (l:Link G a b) :
  v∈inside G a b:= by
 refine i.resolve_left ?_
 rintro (rfl|f)
 ·exact n l.1
 exact n (f.symm▸l.2.1)
section
omit [Fintype V]

lemma Kind.solid (h:Kind (tag G a b S) (tag H c d T)) (p:Solid G S)
  (i:a∈S) (j:b∈S):Solid H T:= by
 rcases h with g|g
 ·obtain ⟨e,_,_,rfl,f⟩:=(tag_eq i j).mp g
  exact p.image f
 rw [tag_rev] at g
 obtain ⟨e,_,_,rfl,f⟩:=(tag_eq i j).mp g
 exact p.image f
end

private structure Rect (G:SimpleGraph V) (a b x y:V) (k:ℕ):Prop where
 peak:Summit G a b k
 link:Link G x y
 sides:band G x y=farSide G a b
 start:G.Adj a x
 stop:G.Adj b y

lemma Chain.bare_one (h:Chain G a b S L) (l:BareRun L) (n:L.length=1) :
  S={a,b}∧G.Adj a b:= by
 have q:=h.span
 rw [l.span,n] at q
 exact edge_pair_of_conn h.conn h.first h.last q.symm
  (h.diff (fun e=>by rw [e] at n;contradiction))

lemma Belt.rect (h:Belt G a b k L u M) (l:L.length=1) (m:M.length=1) :
  ∃ x y,Rect G a b x y k∧u=imprint G x y:= by
 obtain ⟨x,y,S,o,rfl⟩:=Chain.panel h.path
 obtain ⟨i,_,rfl,t⟩:=h.peak.panel o
 obtain ⟨P,Q,p,q,j,w,_,_,f,g,e⟩:=o
 obtain ⟨rfl,s⟩:=p.bare_one h.start l
 obtain ⟨rfl,r⟩:=q.bare_one h.stop m
 refine ⟨_,_,⟨h.peak,i,?_,s.1,r.1.symm⟩,t⟩
 rw [← farSide_inter,e]
 have ax:=p.diff (fun v=>by rw [v] at l;contradiction)
 have yb:=q.diff (fun v=>by rw [v] at m;contradiction)
 apply setEq
 ·intro v hv
  refine ⟨Or.inr (Or.inl hv),?_,?_⟩
  ·rintro rfl
   exact ax (f.cross p.first (Or.inl hv))
  rintro rfl
  exact yb (g.cross hv q.last).symm
 rintro v ⟨(o|o|o),n,z⟩
 ·exact (o.resolve_left n).symm▸j
 ·exact o
 exact (o.resolve_right z).symm▸w
namespace Rect

lemma strong (h:Rect G a b x y k):Solid G (band G x y) :=
 (h.link.block h.peak.net.free h.peak.net.conn h.peak.net.many).1

lemma rev (h:Rect G a b x y k):Rect G b a y x k :=
 ⟨h.peak.rev,h.link.symm,by rw [band_flip,farSide_flip,h.sides],h.stop,h.start⟩

lemma through (h:Rect G a b x y k) (v':v∈inside G x y) :
  v∈farSide G a b∧Through G a b (farSide G a b \ {v}):= by
 have e:farSide G a b⊆Away a b:=h.peak.away.1.1
 rw [← h.sides] at e ⊢
 exact ⟨Or.inr v',diffSub.trans e,h.strong.2 _,
  ⟨x,⟨band_a _ _ _,(inside_sub v').1.symm⟩,h.start⟩,
  ⟨y,⟨band_b _ _ _,(inside_sub v').2.symm⟩,h.stop⟩⟩

lemma either (h:Rect G a b x y k) (n:v∉core G) :
  v∈inside G a b∨v∈inside G x y:= by
 by_cases p:v∈band G a b
 ·exact Or.inl (in_inner p n h.peak.link)
 exact Or.inr (in_inner (h.sides.symm.subset p) n h.link)

lemma locate (h:Rect G a b x y k) (f:Rect H c d x' y' k)
  (s:Sole H c d k) (i:v∈inside G x y) (o:Card G H v w e) :
  w∈inside H x' y':= by
 obtain ⟨j,t⟩:=h.through i
 obtain ⟨l,q,_⟩:=h.peak.place f.peak o j t
 have g:=(s _ _ l).eq_band H
 rw [farSide,g] at q
 exact in_inner (f.sides.symm.subset q) (fun a=>i.1 (o.core_iff.mpr a)) f.link

lemma locate_main (h:Rect G a b x y k) (f:Rect H c d x' y' k)
  (s:Sole G a b k) (i:v∈inside G a b) (o:Card G H v w e) :
  w∈inside H c d:= by
 refine (f.either (fun a=>i.1 (o.core_iff.mpr a))).resolve_right (fun t=>?_)
 exact (h.through (f.locate h s t o.inverse)).1 (Or.inr i)
end Rect
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

 {z' x' y' a' b':V}
section
omit [Fintype V]

lemma pair_kind (i:SamePair x y a b):Kind (tag G x y T) (tag G a b T):= by
 rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact Or.inl rfl
 exact Or.inr rfl
end

lemma pair_imprint (i:SamePair x y a b):Kind (imprint G x y) (imprint G a b):= by
 rw [imprint,imprint,i.eq_band G]
 exact pair_kind i
section
omit [Fintype V]

lemma Card.other (o:Card G H v w e) (n:x≠v):e x≠w:= by
 rw [← o.at_v]
 exact e.injective.ne n
end
namespace Rect

lemma avoid (h:Rect G a b x y k) (i:v∈inside G a b):v∉band G x y:= by
 rw [h.sides]
 exact fun t=>t (Or.inr i)

lemma pin (h:Rect G a b x y k) (i:v∈inside G a b) (o:Card G H v w e)
  (m:e '' band G x y=band H c d \ {w}):e x∈({c,d}:Set V):= by
 have n:a≠v:=(inside_sub i).1.symm
 have t:x≠v:=fun z=>h.avoid i (z▸band_a G x y)
 have r:e a∉band H c d:= by
  intro r
  obtain ⟨z,g,l⟩:=m.symm.subset ⟨r,o.other n⟩
  exact h.sides.subset g ((e.injective l).symm▸band_a G a b)
 exact separating_contact (m.subset (imageMem _ (band_a _ _ _))).1
  (T:=farSide H c d) ⟨e a,r,(o.edges _ t _ n).mpr h.start.symm⟩ subRefl

lemma project (h:Rect G a b x y k) (i:v∈inside G a b) (o:Card G H v w e)
  (m:e '' band G x y=band H c d \ {w}) :
  Kind (imprint G x y) (tag H c d (band H c d \ {w})):= by
 have l:=h.pin i o m
 have r:=h.rev.pin (inside_flip.subset i) o (by rw [band_flip];exact m)
 have n:=pair_mem (e.injective.ne h.link.2.2.1) l r
 have j:imprint G x y=tag H (e x) (e y) (band H c d \ {w}) :=
  (tag_eq (band_a _ _ _) (band_b _ _ _)).mpr
   ⟨e,rfl,rfl,m,o.edges.mono (fun _ g z=>h.avoid i (z▸g))⟩
 rw [j]
 exact pair_kind n

lemma missing (h:Rect G a b x y k) (f:Summit H c d k) (i:v∈inside G a b)
  (o:Card G H v w e):¬ core H⊆e '' band G x y:= by
 intro s
 have t:band G a b \ {v}⊆{x | x≠v}:=fun _ l=>l.2
 have g:=(o.edges.mono t).iso.some.connected_iff.mp (h.peak.solid.2 _)
 have n:(e '' (band G a b \ {v})).ncard=k+1:= by
  rw [cardImg _ e.injective]
  have u:=cardErase (show v∈band G a b from Or.inr i)
   (finSet _)
  rw [h.peak.count] at u
  omega
 have m:e '' (band G a b \ {v})⊆(core H)ᶜ:= by
  rintro _ ⟨z,j,rfl⟩ l
  obtain ⟨_,y',w'⟩:=s l
  exact h.sides.subset y' ((e.injective w').symm▸j.1)
 obtain ⟨_,_,q,l⟩:=f.cover g m (by omega)
 rw [l,q.size] at n
 omega

lemma contain (h:Rect G a b x y k) (p:Solid G T) (m:¬ core G⊆T)
  (l:3≤ T.ncard):T⊆band G a b∨T⊆band G x y:= by
 obtain ⟨z,j,d⟩:=notSub.mp m
 obtain ⟨c,f,t,i⟩:=p.lodged h.peak.net j d l
 have n:=cardMono i
 rw [band_size t.2.2.1] at n
 obtain ⟨v,w⟩:=(cardPos (finSet _)).mp
  (show 0<(inside G c f).ncard by omega)
 rcases h.either w.1 with g|g
 ·exact Or.inl (i.trans (SamePair.eq_band (inside_unique w g) _).subset)
 exact Or.inr (i.trans (SamePair.eq_band (inside_unique w g) _).subset)

lemma move (h:Rect G a b x y k) (g:Rect H c d x' y' k)
  (s:Sole G a b k) (i:v∈inside G a b) (o:Card G H v w e)
  (l:2≤ k) (u:(band G x y).ncard=k+1) (r:(band H x' y').ncard=k+1)
  (m:¬ Kind (imprint G x y) (imprint H x' y')) :
  Kind (imprint G x y) (tag H c d (band H c d \ {w})):= by
 have z:=h.locate_main g s i o
 have t:=h.strong.image (o.edges.mono (fun _ v t=>h.avoid i (t▸v)))
 have n:(e '' band G x y).ncard=k+1 :=
  (cardImg _ e.injective).trans u
 rcases g.contain t (h.missing g.peak i o) (by omega) with a'|b'
 ·apply h.project i o
  refine eqOfCard ?_ ?_
  ·rintro _ ⟨v',j,rfl⟩
   exact ⟨a' (imageMem _ j),o.other (fun t=>h.avoid i (t▸j))⟩
  have w':=cardErase (show w∈band H c d from Or.inr z)
   (finSet _)
  rw [g.peak.count] at w'
  omega
 apply False.elim
 apply m
 have f:e '' band G x y=band H x' y' \ {w}:= by
  rw [eraseEq (g.avoid z)]
  exact eqOfCard b' (by omega)
 have d:=h.project i o f
 rw [eraseEq (g.avoid z)] at d
 exact d
end Rect
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {P Q R T S U:Set V} {e σ:V≃V}
 {L M N I J:List (Color V)} {u r:Color V}
 {X Y W:Set V} {t s:Color V} {i j:ℕ}

 {z' x' y' a' b':V}

lemma Summit.frail (h:Summit G a b k) (l:2≤ k) (p:Peel L (tint G a b) t)
  (d:Distant t) (f:BareRun L) (m:L.length=1) :
  ∃ v∈inside G a b,¬ Solid G (band G a b \ {v}):= by
 obtain ⟨x,P,Q,j,rfl⟩:=p.out
 have n:=j.ne (fun v=>by rw [v] at m;contradiction)
 have w:=neq_of_distant d
 obtain ⟨rfl,_⟩:=j.first.bare_one f m
 have i:x∈band G a b:=j.all.symm.subset (Or.inl j.gap.fst)
 have y:x∈inside G a b:=i.resolve_left (fun z=>z.elim n.symm w)
 refine ⟨_,y,?_⟩
 intro s
 let R:=(band G a b \ {x}) \ {b}
 have q:OnSet (snip G a b) G (Equiv.refl V) R:=unchanged (fun g=>g.2.2 rfl)
 have c:((snip G a b).induce R).Connected:=q.iso.some.connected_iff.mpr
  (by
   have eq:Equiv.refl V '' R=R:=Set.image_id _
   rw [eq]
   exact s.2 b)
 have e:R⊆{a,x}∪Q:=(diffSub.trans diffSub).trans j.all.subset
 have cx:x∉R:=fun v=>v.1.2 rfl
 have t:R⊆{a,x}:=j.gap.no_pass e (by rw [eraseEq cx];exact c) j.first.first
  ⟨⟨band_a G a b,n⟩,h.link.2.2.1⟩ n
 have z:inside G a b⊆({x}:Set V):= by
  intro v u
  by_contra g
  exact (t ⟨⟨Or.inr u,g⟩,(inside_sub u).2⟩).elim (inside_sub u).1 g
 have r:=cardMono z
 rw [h.size,cardOne] at r
 omega

omit [Fintype V] in
lemma unsnip (i:OnSet (snip G a b) (snip H c d) e S) (j:e a=c) (n:e b=d)
  (r:G.Adj a b↔H.Adj c d):OnSet G H e S:= by
 subst c d
 intro x u y v
 by_cases f:SamePair x y a b
 ·rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact r.symm
  exact ⟨fun t=>(r.mpr t.symm).symm,fun t=>(r.mp t.symm).symm⟩
 simpa only [snip,show SamePair (e x) (e y) (e a) (e b)↔SamePair x y a b by
  simp [SamePair],f,not_false_eq_true,and_true] using i x u y v

lemma restore_tint (v:tint G a b=tint H c d) (j:G.Adj a b↔H.Adj c d) :
  imprint G a b=imprint H c d:= by
 obtain ⟨e,i,w,m,t⟩:=(tag_eq (band_a _ _ _) (band_b _ _ _)).mp v
 exact (tag_eq (band_a _ _ _) (band_b _ _ _)).mpr ⟨_,i,w,m,unsnip t i w j⟩

lemma Problem.card (p:Problem G H) (v:V):∃ w e,Card G H v w e:= by
 obtain ⟨σ,m⟩:=p.deck
 obtain ⟨_,h,t⟩:=extendCard (m v)
 exact ⟨_,_,h,t⟩

lemma Summit.cross_tint (h:Summit G a b k) (g:Summit H c d k) (p:Problem G H)
  (s:Sole H c d k) (n:¬ Kind (imprint G a b) (imprint H c d))
  (i:v∈farSide G a b) (t:Through G a b (farSide G a b \ {v})) :
  Kind (traceDrop G a b v) (tint H c d)∧(G.Adj a b↔H.Adj c d):= by
 obtain ⟨w,e,m⟩:=p.card v
 obtain ⟨q,_,u⟩:=h.reveal g m i t
 have k:=s _ _ q
 have l:=(u.resolve_left (fun j=>n (j.1.symm▸pair_imprint k))).1
 have f:=h.away.1.1 i
 have r:=m.edges a f.1.symm b f.2.symm
 rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact ⟨Or.inl l,r.symm⟩
 exact ⟨Or.inr (l.trans tint_rev),r.symm.trans ⟨SimpleGraph.Adj.symm,SimpleGraph.Adj.symm⟩⟩

lemma hit_imprint (l:Link G a b) (i:v∈inside G a b) :
  Damage (imprint G a b) (tag G a b (band G a b \ {v})) :=
 ⟨G,a,b,_,v,band_a _ _ _,band_b _ _ _,l.2.2.1,⟨Or.inr i,inside_sub i⟩,rfl,rfl⟩

lemma hit_exists (l:Link G a b) (n:3≤(imprint G a b).size) :
  ∃ t,Damage (imprint G a b) t:= by
 change 3≤(band G a b).ncard at n
 rw [band_size l.2.2.1] at n
 obtain ⟨_,i⟩:=(cardPos (finSet _)).mp
  (show 0<(inside G a b).ncard by omega)
 exact ⟨_,hit_imprint l i⟩

lemma Summit.hit_exists (h:Summit G a b k):∃ t,Damage (imprint G a b) t :=
 SP.hit_exists h.link (show 3≤(band G a b).ncard by rw [h.count];have:=h.pos;omega)

lemma Belt.hit_exists (h:Belt G a b k L u M):∃ t,Damage u t:= by
 have n:=h.big
 obtain ⟨_,_,_,f,rfl⟩:=Chain.panel h.path
 obtain ⟨l,_,_,w⟩:=h.peak.panel f
 rw [w] at n ⊢
 exact SP.hit_exists l n

lemma Rect.absorb (h:Rect G a b x y k) (g:Rect H c d x' y' k) (p:Problem G H)
  (s:Sole H c d k) (l:2≤ k)
  (i:(band G x y).ncard=k+1) (j:(band H x' y').ncard=k+1)
  (m:¬ Kind (imprint G x y) (imprint H x' y')) (d:Damage (imprint G a b) t) :
  Kind (imprint H x' y') t:= by
 obtain ⟨v,w,rfl⟩:=d.out
 have u:v∈inside G a b:=w.1.resolve_left (fun e=>e.elim w.2.1 w.2.2)
 obtain ⟨_,_,o⟩:=p.card v
 exact g.move h s (h.locate_main g (h.peak.poles g.peak s p).1 u o)
  o.inverse l j i (fun t=>m t.symm)

lemma Rect.no_both (h:Rect G a b x y k) (g:Rect H c d x' y' k) (p:Problem G H)
  (s:Sole H c d k) (l:2≤ k)
  (i:(band G x y).ncard=k+1) (j:(band H x' y').ncard=k+1)
  (m:¬ Kind (imprint G x y) (imprint H x' y')) :
  ¬ Kind (imprint G a b) (imprint H c d):= by
 obtain ⟨t,q⟩:=h.peak.hit_exists
 have f:=h.absorb g p s l i j m q
 have r {r} (y₀:Damage (imprint H c d) r):Kind (imprint G x y) r:= by
  exact g.absorb h p.symm (h.peak.poles g.peak s p).1 l j i (fun v=>m v.symm) y₀
 rintro (a|a)
 ·rw [a] at q
  exact m ((r q).trans f.symm)
 have v:=q.rev
 rw [a,Color.flip_flip] at v
 exact m ((r v).trans f.symm.rev)

lemma Rect.tough (h:Rect G a b x y k) (g:Rect H c d x' y' k) (p:Problem G H)
  (s:Sole H c d k) (l:2≤ k)
  (i:(band G x y).ncard=k+1) (j:(band H x' y').ncard=k+1)
  (m:¬ Kind (imprint G x y) (imprint H x' y')) (w:v∈inside H c d) :
  Solid H (band H c d \ {v}):= by
 have r:=g.absorb h p.symm (h.peak.poles g.peak s p).1 l j i (fun v=>m v.symm)
  (hit_imprint g.peak.link w)
 exact r.solid h.strong (band_a _ _ _) (band_b _ _ _)
namespace Belt

lemma square (h:Belt G a b k L u M) (g:Belt H c d k L r M) (p:Problem G H)
  (s:Sole H c d k) (l:L.length=1) (m:M.length=1):Kind u r:= by
 have o:=h.lower (h.peak.poles g.peak s p).1
 have n:=h.width.2
 have q:=h.big
 have e:=(h.dim g p).2
 have i:u.size=k+1:= by omega
 have j:r.size=k+1:= by omega
 have z:2≤ k:= by omega
 obtain ⟨x,y,a',rfl⟩:=h.rect l m
 obtain ⟨x',y',b',rfl⟩:=g.rect l m
 by_contra w
 have t:=a'.no_both b' p s z i j w
 obtain ⟨u,dmg⟩:=h.hit_exists
 obtain ⟨v,f,k',r⟩:=h.peak.start_damage h.path
  (fun e=>by rw [e] at l;contradiction) dmg (fun e=>by rw [e] at m;contradiction)
 have y:=(h.peak.cross_tint g.peak p s t f k').1
 obtain ⟨_,a,n',_⟩:=r.front
 have c' {v} (u:v∈inside H c d):Solid H (band H c d \ {v}) :=
  a'.tough b' p s z i j w u
 rcases y with y|y
 ·rw [y] at a
  obtain ⟨_,i',f'⟩:=g.peak.frail z a n' h.start l
  exact f' (c' i')
 rw [y,← tint_rev] at a
 obtain ⟨_,i',f'⟩:=g.peak.rev.frail z a n' h.start l
 rw [band_flip] at f'
 exact f' (c' (inside_flip.subset i'))

lemma paired (h:Belt G a b k L u M) (g:Belt H c d k L u M) (p:Problem G H)
  (s:Sole H c d k) (l:L≠[]) (m:M≠[]) :
  Kind (imprint G a b) (imprint H c d):= by
 by_contra n
 obtain ⟨t,x⟩:=h.hit_exists
 obtain ⟨v,i,j,p'⟩:=h.peak.start_damage h.path l x (fun e=>(m e).elim)
 obtain ⟨w,q,y,g'⟩:=g.peak.start_damage g.path l x (fun e=>(m e).elim)
 obtain ⟨_,a,b,_⟩:=p'.same g'
 have e:=a.rebuild b
 obtain ⟨r,t⟩:=h.peak.cross_tint g.peak p s n i j
 have o:=(g.peak.cross_tint h.peak p.symm (h.peak.poles g.peak s p).1
  (fun u=>n u.symm) q y).1
 rw [← e] at o
 apply n
 rcases o.symm.trans r with z|z
 ·exact Or.inl (restore_tint z t)
 rw [← tint_rev] at z
 exact Or.inr ((restore_tint z (t.trans
  ⟨SimpleGraph.Adj.symm,SimpleGraph.Adj.symm⟩)).trans imprint_rev)

theorem normal (h:Belt G a b k L u M) (g:Belt H c d k L r M)
  (p:Problem G H) (s:Sole H c d k) (l:M.length≤ L.length) :
  Nonempty (G ≃g H):= by
 by_cases n:2≤ L.length
 ·exact h.stretched g p s n l
 have i:=h.lower (h.peak.poles g.peak s p).1
 have j:=h.width.2
 have e:L.length=1:= by omega
 have f:M.length=1:= by omega
 have m:L≠[]:=List.length_pos_iff.mp (by omega)
 have o:M≠[]:=List.length_pos_iff.mp (by omega)
 rcases h.square g p s e f with q|q
 ·subst r
  have t:=h.paired g p s m o
  unfold Kind at t
  rw [← imprint_rev] at t
  exact h.balanced g m (by omega) p s t (Or.inl rfl)
 have y:=g.rotate (by omega)
 rw [← q] at y
 have t:=h.paired y p s.rev m o
 unfold Kind at t
 rw [← imprint_rev] at t
 exact h.balanced y m (by omega) p s.rev t (Or.inl rfl)

lemma face (h:Belt G a b k L u M) (g:Belt H c d k I r J)
  (p:Problem G H) (s:Sole H c d k) (l:M.length≤ L.length)
  (m:J.length≤ I.length):Nonempty (G ≃g H):= by
 obtain ⟨rfl,rfl⟩:=h.aligned g p s l m
 exact h.normal g p s l

lemma solve (h:Belt G a b k L u M) (g:Belt H c d k I r J)
  (p:Problem G H) (s:Sole H c d k) (l:M.length≤ L.length) :
  Nonempty (G ≃g H):= by
 rcases le_total J.length I.length with i|i
 ·exact h.face g p s l i
 exact h.face g.rev p s.rev l (by simpa only [mirror_len] using i)
end Belt

theorem Summit.unique_peak (h:Summit G a b k) (g:Summit H c d k)
  (p:Problem G H) (s:Sole H c d k):Nonempty (G ≃g H):= by
 by_contra n
 obtain ⟨L,_,M,l⟩:=h.belt g s p n
 obtain ⟨_,_,_,r⟩:=g.belt h (h.poles g s p).1 p.symm (fun t=>n ⟨t.some.symm⟩)
 rcases le_total M.length L.length with i|i
 ·exact n (l.solve r p s i)
 exact n (l.rev.solve r p s (by simpa only [mirror_len] using i))
section
omit [Fintype V]

lemma Chain.identical (p:Chain G a b S L) (m:OnSet G H (Equiv.refl V) S) :
  Chain H a b S L:= by
 have z:Equiv.refl V '' S=S:=Set.image_id _
 have t:=p.image m
 rw [z] at t
 exact t

lemma Chain.recut (p:Chain (snip G a b) c d S L) (j:¬ (a∈S∧b∈S))
  (q:¬ (x∈S∧y∈S)):Chain (snip G x y) c d S L:= by
 have t:=p.identical (unchanged j)
 exact t.identical (fun _ u _ v=>(unchanged q _ u _ v).symm)

lemma rim_gap (h:Joint (snip G a b) x P (U∪R)) (j:Joint (snip G a b) y U R)
  (i:x∈U) (n:x≠y) (s:v∈P) (t:w∈R) :
  v≠w∧(¬ SamePair v w a b→¬ (snip G x y).Adj v w):= by
 have z:w≠x:=fun m=>n (j.cross i (m▸t))
 by_cases f:v=x
 ·subst v
  refine ⟨z.symm,?_⟩
  intro e g
  exact (j.gap _ i n _ t (fun a=>g.2 (Or.inl ⟨rfl,a⟩))).2 ⟨g.1,e⟩
 have u:=h.gap _ s f _ (Or.inr t) z
 exact ⟨u.1,fun l g=>u.2 ⟨g.1,l⟩⟩
end

lemma rim_joint (s:a∈P) (t:b∈R) (p:P⊆(inside G a b)ᶜ)
  (q:R⊆(inside G a b)ᶜ)
  (g:∀ v∈P,∀ w∈R,v≠w∧(¬ SamePair v w a b→¬ (snip G x y).Adj v w)) :
  Joint (snip G x y) a P (band G a b∪R)∧Joint (snip G x y) b (band G a b) R:= by
 have i {v} (l:v∈P) (n:v≠a):v∉band G a b:= by
  rintro (e|e)
  ·exact e.elim n (g _ l _ t).1
  exact p l e
 have j {w} (l:w∈R) (n:w≠b):w∉band G a b:= by
  rintro (e|e)
  ·exact e.elim (g _ s _ l).1.symm n
  exact q l e
 constructor
 ·refine ⟨s,Or.inl (band_a _ _ _),?_⟩
  rintro v l n w (m|m) d
  ·refine ⟨fun z=>i l n (z.symm▸m),?_⟩
   intro y'
   rcases m with m|m
   ·have f:w=b:=m.resolve_left d
    subst w
    exact (g v l b t).2 (fun f=>f.elim (fun u=>n u.1)
     (fun u=>(g v l b t).1 u.1)) y'
   exact i l n (inside_neighbor m y'.1.symm)
  exact ⟨(g _ l _ m).1,(g _ l _ m).2 (fun f=>f.elim (fun u=>n u.1) (fun u=>d u.2))⟩
 refine ⟨band_b _ _ _,t,?_⟩
 intro v l n w m d
 refine ⟨fun z=>j m d (z▸l),?_⟩
 intro y'
 rcases l with l|l
 ·have f:v=a:=l.resolve_right n
  subst v
  exact (g a s w m).2 (fun f=>f.elim (fun u=>d u.2)
   (fun u=>(g a s w m).1 u.2.symm)) y'
 exact j m d (inside_neighbor l y'.1)

lemma Summit.shuttle (h:Summit G a b k)
  (p:RunPanel G a b L x y (band G x y) M) :
  Strip G x y (mirror L ++ imprint G a b :: mirror M):= by
 obtain ⟨l,e,_,_⟩:=h.panel p
 have m:¬ (x∈band G a b∧y∈band G a b):= by
  rintro ⟨i,j⟩
  exact e (pair_mem l.2.2.1 (i.resolve_right (fun u=>u.1 l.1))
   (j.resolve_right (fun u=>u.1 l.2.1)))
 obtain ⟨P,R,u,v,i,j,n,_,f,g,z⟩:=p
 have w:=fun c (s:c∈P) d (t:d∈R)=>rim_gap f g i n s t
 have o:P⊆(inside G a b)ᶜ:=unionL.trans z.symm.subset
 have q:R⊆(inside G a b)ᶜ :=
  unionR.trans (unionR.trans z.symm.subset)
 obtain ⟨r,t⟩:=rim_joint u.first v.last o q w
 have a':Chain (snip G x y) x a P (mirror L) :=
  (u.recut (fun p=>(w b p.2 b v.last).1 rfl) (fun p=>(w y p.2 y v.first).1 rfl)).reverse
 have b':Chain (snip G x y) b y R (mirror M) :=
  (v.recut (fun p=>(w a u.first a p.1).1 rfl) (fun p=>(w x u.last x p.1).1 rfl)).reverse
 have p':(inside G x y)ᶜ=P∪(band G a b∪R):= by
  apply setEq
  ·intro c hc
   by_cases d:c∈inside G a b
   ·exact Or.inr (Or.inl (Or.inr d))
   rcases z.subset d with s|s|s
   ·exact Or.inl s
   ·rcases s.resolve_right hc with h|h
    ·exact Or.inl (h.symm▸u.last)
    exact Or.inr (Or.inr (h.symm▸v.first))
   exact Or.inr (Or.inr s)
  rintro c (s|s|s) d
  ·exact (inside_sub d).1 (f.cross s (Or.inl (Or.inr d)))
  ·rcases s with s|s
   ·exact d.1 (s.elim (fun l=>l.symm▸h.link.1) (fun l=>l.symm▸h.link.2.1))
   exact e (inside_unique d s)
  exact (inside_sub d).2 (g.cross (Or.inr d) s)
 have a'':Chain (snip G x y) a b (band G a b) [imprint G a b] :=
  (Chain.single (band_a G a b) (band_b _ _ _) h.link.2.2.1 h.solid).identical
   (fun _ i _ j=>(unchanged m _ i _ j).symm)
 unfold Strip
 rw [p']
 exact a'.append (a''.append b' t) r
end OMA.SP

namespace OMA.SP
open OMA.SP.Frame
variable {V:Type} [Fintype V] {A B:Frame V} {G H:SimpleGraph V} {k:ℕ}
 {a b c d v w x y z:V} {S T U:Set V} {e σ:V≃V}
 {L M N I J P Q R X Y Z:List (Color V)} {u r t s o z' g:Color V} {i j i' j':ℕ}

private def Stage (G:SimpleGraph V) (k:ℕ) (u:Color V) (L:List (Color V)) :=
 ∃ a b,Summit G a b k∧imprint G a b=u∧Strip G a b L

private def Faces (u:Color V) (L:List (Color V)) (r:Color V) (M:List (Color V)) :=
 (r=u∧M=L)∨(r=u.flip∧M=mirror L)

lemma Summit.faced (p:Strip G a b L) (l:Strip G c d M) (i:SamePair c d a b) :
  Faces (imprint G a b) L (imprint G c d) M:= by
 rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact Or.inl ⟨rfl,Chain.unique l p⟩
 exact Or.inr ⟨imprint_rev,Chain.unique l p.rev⟩

lemma Summit.around (h:Summit G a b k) (f:Summit G c d k) (p:Strip G a b L)
  (l:Strip G c d M) (i:¬ SamePair c d a b) :
  ∃ P t Q,L=P ++ t :: Q∧t.size=k+2 ∧
   Faces t (mirror P ++ imprint G a b :: mirror Q) (imprint G c d) M:= by
 obtain ⟨v,g⟩:=(cardPos (finSet _)).mp (f.size.symm▸f.pos :
  0<(inside G c d).ncard)
 have t:v∈(inside G a b)ᶜ:=fun j=>i (inside_unique g j)
 have m:b∈part (snip G a b) ((inside G a b)ᶜ \ {v}) a:= by
  by_contra n
  exact g.1 (h.marked.subset ⟨t,n⟩)
 obtain ⟨P,x,y,S,Q,o,j⟩:=Chain.internal p t m
 obtain ⟨_,_,rfl,e⟩:=h.panel o
 have z:v∈inside G x y:=j.1.resolve_left (fun u=>u.elim j.2.1 j.2.2)
 have r:SamePair c d x y:=inside_unique g z
 have s:=f.on_pair r.rev
 refine ⟨_,imprint G x y,_,?_,s.count,faced (h.shuttle o) l r⟩
 rw [← e]
 exact Chain.unique p o.word

lemma Summit.another (h:Summit G a b k) (n:¬ Sole G a b k) (p:Strip G a b L) :
  ∃ P t Q,L=P ++ t :: Q∧t.size=k+2:= by
 unfold Sole at n
 push Not at n
 obtain ⟨_,_,f,i⟩:=n
 obtain ⟨_,l⟩:=f.rail.chain f.bicon
 obtain ⟨_,_,_,e,s,_⟩:=h.around f p l i
 exact ⟨_,_,_,e,s⟩
namespace Stage

lemma rev (h:Stage G k u L):Stage G k u.flip (mirror L):= by
 obtain ⟨a,b,g,rfl,m⟩:=h
 exact ⟨_,_,g.rev,imprint_rev,m.rev⟩

lemma iso (h:Stage G k u L) (g:Stage H k u L):Nonempty (G ≃g H):= by
 obtain ⟨_,_,m,rfl,p⟩:=h
 obtain ⟨_,_,n,t,q⟩:=g
 exact m.attach n t.symm p q

lemma size (h:Stage G k u L):u.size=k+2:= by
 obtain ⟨_,_,m,rfl,_⟩:=h
 exact m.count

lemma pos (h:Stage G k u L):0< k:= by
 obtain ⟨_,_,m,_,_⟩:=h
 exact m.pos

lemma print (h:Stage G k u L):Printed L:= by
 obtain ⟨_,_,_,_,p⟩:=h
 exact ⟨_,_,_,_,p⟩

lemma span (h:Stage G k u L):spanLen L+k+1=Fintype.card V:= by
 obtain ⟨_,_,m,_,p⟩:=h
 exact (m.span p).1

lemma length (h:Stage G k u L):L.length+1=(core G).ncard:= by
 obtain ⟨_,_,m,_,p⟩:=h
 exact (Chain.count_hinges p).symm.trans (congrArg Set.ncard m.marked)

lemma count (h:Stage G k u L) (g:Stage H k r M) (p:Problem G H) :
  L.length=M.length:=Nat.succ.inj (h.length.trans ((core_size p.deck).trans g.length.symm))

lemma another (h:Stage G k u L) (p:Problem G H) (n:¬ Nonempty (G ≃g H)) :
  ∃ P t Q,L=P ++ t :: Q∧t.size=k+2:= by
 obtain ⟨_,_,m,_,q⟩:=h
 obtain ⟨_,_,f⟩:=m.across p
 exact m.another (fun s=>n ⟨(f.unique_peak m p.symm s).some.symm⟩) q

lemma turn (h:Stage G k u (L ++ r :: M)) (v:r.size=k+2) :
  Stage G k r (mirror L ++ u :: mirror M):= by
 obtain ⟨_,_,a,rfl,p⟩:=h
 obtain ⟨x,y,_,o,rfl⟩:=Chain.panel p
 obtain ⟨f,_,rfl,e⟩:=a.panel o
 rw [e] at v ⊢
 change (band G x y).ncard=k+2 at v
 rw [band_size f.2.2.1] at v
 exact ⟨_,_,⟨a.net,f,a.pos,by omega,a.top⟩,rfl,a.shuttle o⟩

lemma list (h:Stage G k u L) (g:Stage G k r M) :
  Faces u L r M∨∃ P t Q,L=P ++ t :: Q∧t.size=k+2 ∧
   Faces t (mirror P ++ u :: mirror Q) r M:= by
 obtain ⟨a,b,m,rfl,p⟩:=h
 obtain ⟨c,d,n,rfl,q⟩:=g
 by_cases f:SamePair c d a b
 ·exact Or.inl (Summit.faced p q f)
 exact Or.inr (m.around n p q f)
end Stage
namespace Stage

lemma seen (h:Stage G k u L) (p:Problem G H) (v':Seen L t) :
  ∃ M,Stage H k u M∧Seen M t:= by
 obtain ⟨a,b,g,rfl,l⟩:=h
 obtain ⟨_,_,f⟩:=g.across p
 obtain ⟨v,q⟩:=g.showing l v'
 obtain ⟨w,e,m⟩:=p.card v
 obtain ⟨c,d,r,s⟩:=g.uncut f m q.1 q.2.1
 obtain ⟨M,u⟩:=r.rail.chain r.bicon
 have x:=exits_mark m q.2.1 q.2.2.1 s
 have y:=exits_mark m (a:=b) (b:=a) (by rw [band_flip];exact q.2.1) q.2.2.2.1
  (by rw [band_flip];exact s:e '' band G b a=band H c d)
 rcases pair_mem (e.injective.ne g.link.2.2.1) x y with ⟨i,j⟩|⟨i,j⟩
 ·obtain ⟨a,t⟩:=q.across m s i j
  exact ⟨_,⟨_,_,r,a.symm,u⟩,r.seen u t⟩
 obtain ⟨a,t⟩:=q.across m (c:=d) (d:=c) (by rw [band_flip (G:=H)];exact s) i j
 exact ⟨_,⟨_,_,r.rev,a.symm,Strip.rev u⟩,r.rev.seen (Strip.rev u) t⟩

lemma tick (h:Stage G k u L) (p:Problem G H) (v:Tick L i)
  (l:2≤ i) (m:i+2≤ spanLen L) :
  ∃ M,Stage H k u M∧Tick M i:= by
 obtain ⟨P,Q,rfl,rfl⟩:=v
 rw [span_append] at m
 obtain ⟨_,q,y⟩:=h.print.look l (by omega)
 obtain ⟨_,r,s⟩:=h.seen p q
 exact ⟨_,r,y▸s.tick⟩

lemma wound (h:Stage G k u L) (p:Problem G H) (l:k+3≤ spanLen L)
  (i:Damage t s) (m:L=P ++ t :: Q)
  (v:P≠[]) (w:Q=[]→ SafeEnd s) :
  ∃ M r,Stage H k u M∧Dent P t Q r s∧Hurt M r:= by
 subst L
 obtain ⟨a,b,g,rfl,o⟩:=h
 obtain ⟨_,_,f⟩:=g.across p
 obtain ⟨x,j,r,z⟩:=g.start_damage o v i w
 obtain ⟨y,e,c⟩:=p.card x
 obtain ⟨q,y',u⟩:=g.reveal f c j r
 obtain ⟨M,d⟩:=q.rail.chain q.bicon
 rcases u with u|u
 ·exact ⟨M,_,⟨_,_,q,u.1.symm,d⟩,z,g.wound q d j y' r u.2⟩
 have t:=z.size
 rw [u.1] at t
 have n:(tint H (e a) (e b)).size=k+2:=q.count
 omega

lemma triangle (h:Stage G k u L) (g:Stage H k r M)
  (m:k=1):u=r:= by
 have q:=h.size
 have n:=g.size
 obtain ⟨a,b,j,rfl,_⟩:=h
 obtain ⟨c,d,o,rfl,_⟩:=g
 exact j.link.triangle o.link j.net o.net (by omega) (by omega)

lemma damage (h:Stage G k u L) (g:Stage H k r M)
  (f:Keeps u r) (q:Keeps r u):u=r:= by
 have t:=h.size
 have i:=h.pos
 obtain ⟨a,b,j,rfl,_⟩:=h
 obtain ⟨c,d,o,rfl,_⟩:=g
 exact j.link.damage j.net o.net o.link (by omega) f q
end Stage

private structure Brace (G:SimpleGraph V) (k:ℕ) (u:Color V) (L:List (Color V))
  (r:Color V) (M:List (Color V)):Prop where
 stage:Stage G k u (L ++ r :: M)
 size:r.size=k+2
 start:BareRun L
 stop:BareRun M
namespace Brace

lemma out (h:Brace G k u L r M) :
  ∃ a b,Belt G a b k L r M∧imprint G a b=u:= by
 have i:=h.stage.pos
 obtain ⟨⟨_,_,g,j,p⟩,s,t,m⟩:=h
 exact ⟨_,_,⟨g,p,t,m,by omega⟩,j⟩

lemma rev (h:Brace G k u L r M):Brace G k u.flip (mirror M) r.flip (mirror L):= by
 refine ⟨?_,by rw [Color.size_flip,h.size],h.stop.rev,h.start.rev⟩
 rw [← run_rev]
 exact h.stage.rev

lemma turn (h:Brace G k u L r M):Brace G k r (mirror L) u (mirror M) :=
 ⟨h.stage.turn h.size,h.stage.size,h.start.rev,h.stop.rev⟩

lemma dual (h:Brace G k u L r M) (v:Stage G k s X) :
  Faces u (L ++ r :: M) s X∨Faces r (mirror L ++ u :: mirror M) s X:= by
 rcases h.stage.list v with x|⟨P,o,Q,t,i,j⟩
 ·exact Or.inl x
 have k:=h.stage.pos
 have y:ActiveAt (L ++ r :: M) P.length:=⟨_,_,_,t,rfl,by omega⟩
 obtain ⟨rfl,rfl,rfl⟩:=ActiveAt.ident t (y.single h.start h.stop).symm
 exact Or.inr j

lemma even (h:Brace G k u L r M) (g:Brace H k t X s Y) (p:Problem G H) :
  L.length+M.length=X.length+Y.length:= by
 have i:=h.stage.count g.stage p
 simp only [List.length_append,List.length_cons] at i
 omega

lemma width (h:Brace G k u L r M):Fintype.card V=2*k+L.length+M.length+2:= by
 have n:=h.stage.span
 rw [span_append,h.start.span] at n
 change _+(r.size-1+spanLen M)+k+1=_ at n
 rw [h.stop.span,h.size] at n
 omega

lemma swap (h:Brace G k u L r M):Brace G k r L u M:= by
 have y:=h.turn
 have i:=y.start.agree h.start y.stage.print.mid.1 h.stage.print.mid.1 (mirror_len _)
 have j:=y.stop.agree h.stop y.stage.print.mid.2.2 h.stage.print.mid.2.2 (mirror_len _)
 rw [i,j] at y
 exact y

lemma faces (h:Brace G k u L r M) (v:Stage G k s X) :
  Faces u (L ++ r :: M) s X∨Faces r (L ++ u :: M) s X:= by
 have y:=h.turn
 have i:=y.start.agree h.start y.stage.print.mid.1 h.stage.print.mid.1 (mirror_len _)
 have j:=y.stop.agree h.stop y.stage.print.mid.2.2 h.stage.print.mid.2.2 (mirror_len _)
 simpa only [i,j] using h.dual v
end Brace

private def Common (G:SimpleGraph V) (k:ℕ) :=
 ∃ v∈core G,∀ a b,Summit G a b k→ v∈band G a b

lemma Common.same (h:Common G k) (p:Problem G H) (f:Stage G k u L) :
  Common H k:= by
 obtain ⟨v,i,j⟩:=h
 obtain ⟨_,_,t,_,_⟩:=f
 obtain ⟨w,e,q⟩:=p.card v
 refine ⟨_,q.core_iff.mp i,?_⟩
 intro a b g
 by_contra n
 obtain ⟨x,y,s,d⟩:=g.uncut t q.inverse (q.core_iff.mp i) n
 obtain ⟨_,r,l⟩:=d.symm.subset (j _ _ s)
 exact n (((e.symm_apply_eq.mp l).trans q.at_v)▸r)

lemma Belt.common (h:Belt G a b k L u []):Common G k:= by
 refine ⟨b,h.peak.link.2.1,?_⟩
 intro c d f
 by_cases i:SamePair c d a b
 ·rw [i.eq_band G]
  exact band_b _ _ _
 obtain ⟨v,g⟩:=(cardPos (finSet _)).mp (f.size.symm▸f.pos :
  0<(inside G c d).ncard)
 have t:v∈(inside G a b)ᶜ:=fun j=>i (inside_unique g j)
 have m:b∈part (snip G a b) ((inside G a b)ᶜ \ {v}) a:= by
  by_contra n
  exact g.1 (h.peak.marked.subset ⟨t,n⟩)
 obtain ⟨P,x,y,S,Q,o,j⟩:=Chain.internal h.path t m
 obtain ⟨_,_,rfl,e⟩:=h.peak.panel o
 have z:v∈inside G x y:=j.1.resolve_left (fun u=>u.elim j.2.1 j.2.2)
 have r:SamePair c d x y:=inside_unique g z
 rw [r.eq_band G]
 have q:=Chain.unique h.path o.word
 have a:ActiveAt (L ++ u :: []) P.length :=
  ⟨_,_,_,q,rfl,by
   rw [e]
   change 3≤(band G x y).ncard
   rw [(f.on_pair r.rev).count]
   have:=f.pos
   omega⟩
 have y':=(ActiveAt.ident q (a.single h.start h.stop).symm).2.2
 subst Q
 obtain ⟨_,_,_,t,_,i,_⟩:=o
 cases t
 exact i

lemma Brace.separated (h:Brace G k u L r M) (i:L≠[]) (j:M≠[]):¬ Common G k:= by
 rintro ⟨v,w,m⟩
 obtain ⟨a,b,q,_⟩:=h.out
 have t:=h.size
 obtain ⟨x,y,_,o,rfl⟩:=Chain.panel q.path
 obtain ⟨l,_,rfl,e⟩:=q.peak.panel o
 rw [e] at t
 change (band G x y).ncard=k+2 at t
 rw [band_size l.2.2.1] at t
 have p:=m x y ⟨q.peak.net,l,q.peak.pos,by omega,q.peak.top⟩
 rcases (m a b q.peak).resolve_right (fun l=>l.1 w) with rfl|rfl
 ·exact i (o.front p).2
 exact j (mirror_inj (o.rev.front p).2)

lemma Brace.end_shared (h:Brace G k u L r M) (m:M=[]):Common G k:= by
 obtain ⟨_,_,p,_⟩:=h.out
 subst M
 exact p.common
namespace Brace

lemma reach (h:Brace G k u L r M) (p:Problem G H) (n:2≤ i) (l:i≤ L.length) :
  ∃ X,Stage H k u X∧Tick X i:= by
 apply h.stage.tick p ((h.start.tick l).before _) n
 rw [span_append,h.start.span]
 change _≤ L.length+(r.size-1+spanLen M)
 have:=h.size
 have:=h.stage.pos
 omega

lemma align (h:Brace G k u L r M) (v:Stage G k t X) (g:Tick X i)
  (n:M.length< i) (m:i≤ M.length+k) :
  (t=u∨t=r)∧i≤ L.length∨L.length+k< i:= by
 have z {c:Color V} (j:c.size=k+2) :
   ¬ Tick (mirror M ++ c.flip :: mirror L) i :=
  h.stop.rev.gap (by rw [mirror_len];omega) (by rw [mirror_len,Color.size_flip];omega)
 have y {c:Color V} (j:c.size=k+2) (f:Tick (L ++ c :: M) i) :
   i≤ L.length∨L.length+k< i:= by
  by_cases q:i≤ L.length
  ·exact Or.inl q
  exact Or.inr (by by_contra! w;exact h.start.gap (by omega) (by omega) f)
 rcases h.faces v with (⟨rfl,rfl⟩|⟨_,rfl⟩)|(⟨rfl,rfl⟩|⟨_,rfl⟩)
 ·exact (y h.size g).imp_left (fun i=>⟨Or.inl rfl,i⟩)
 ·rw [run_rev] at g
  exact (z h.size g).elim
 ·exact (y h.stage.size g).imp_left (fun i=>⟨Or.inr rfl,i⟩)
 rw [run_rev] at g
 exact (z h.stage.size g).elim

lemma bound (h:Brace G k u L r M) (g:Brace H k t X s Y) (p:Problem G H)
  (m:Y.length≤ X.length):L.length≤ X.length:= by
 by_contra! w
 obtain ⟨_,_,a,_⟩:=h.out
 have:=a.left
 have:=h.even g p
 have:=h.stage.pos
 have n:1≤ Y.length:= by omega
 have l:X.length+1≤ Y.length+k:= by
  by_contra! j
  have z:=h.end_shared (List.eq_nil_of_length_eq_zero (by omega))
  exact g.separated (List.length_pos_iff.mp (by omega)) (List.length_pos_iff.mp n)
   (z.same p h.stage)
 obtain ⟨_,i,j⟩:=h.reach p (by omega:2≤ X.length+1) w
 rcases g.align i j (by omega) l with z|z
 ·exact (Nat.lt_irrefl _ z.2).elim
 omega

lemma lined (h:Brace G k u L r M) (g:Brace H k t X s Y) (p:Problem G H)
  (l:M.length≤ L.length) (m:Y.length≤ X.length):L=X∧M=Y:= by
 have v:=le_antisymm (h.bound g p m) (g.bound h p.symm l)
 exact ⟨h.start.agree g.start h.stage.print.mid.1 g.stage.print.mid.1 v,
  h.stop.agree g.stop h.stage.print.mid.2.2 g.stage.print.mid.2.2 (by have:=h.even g p;omega)⟩

lemma enters (h:Brace G k u L r M) (g:Brace H k t L s M) (p:Problem G H)
  (l:M.length< L.length) (q:2≤ L.length):u=t∨u=s:= by
 have:=h.stage.pos
 by_cases a:k=1
 ·exact Or.inl (h.stage.triangle g.stage a)
 let i:=max 2 (M.length+1)
 have n:i≤ L.length:= by unfold i;omega
 obtain ⟨_,j,z⟩:=h.reach p (le_max_left _ _) n
 exact ((g.align j z (by omega) (by omega)).resolve_right (by omega)).1

lemma asymmetric (h:Brace G k u L r M) (g:Brace H k t L s M) (p:Problem G H)
  (l:M.length< L.length) (q:2≤ L.length):Nonempty (G ≃g H):= by
 have f:=h.enters g p l q
 have i:=h.swap.enters g p l q
 have j:=g.enters h p.symm l q
 have k:=g.swap.enters h p.symm l q
 have a:(u=t∧r=s)∨(u=s∧r=t):= by grind
 rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact h.stage.iso g.stage
 exact h.stage.iso g.swap.stage
end Brace
namespace Brace

lemma mirrors (h:Brace G k u L r M) (m:L.length=M.length) :
  mirror M=L∧mirror L=M:= by
 have q:=h.rev
 exact ⟨q.start.agree h.start q.stage.print.mid.1 h.stage.print.mid.1 (by rw [mirror_len,m]),
  q.stop.agree h.stop q.stage.print.mid.2.2 h.stage.print.mid.2.2 (by rw [mirror_len,m])⟩

lemma rot (h:Brace G k u L r M) (m:L.length=M.length) :
  Brace G k u.flip L r.flip M:= by
 have q:=h.rev
 rw [(h.mirrors m).1,(h.mirrors m).2] at q
 exact q

lemma forms (h:Brace G k u L r M) (m:L.length=M.length) (g:Stage G k t X) :
  (t=u∧X=L ++ r :: M)∨(t=u.flip∧X=L ++ r.flip :: M) ∨
  (t=r∧X=L ++ u :: M)∨(t=r.flip∧X=L ++ u.flip :: M):= by
 have y:=h.faces g
 unfold Faces at y
 rw [run_rev,run_rev,(h.mirrors m).1,(h.mirrors m).2] at y
 tauto

lemma partner (h:Brace G k u L r M) (m:L.length=M.length)
  (g:Brace G k u L t M) (j:u≠u.flip):r=t:= by
 rcases h.forms m g.stage with ⟨_,e⟩|⟨v,_⟩|⟨v,e⟩|⟨v,e⟩
 ·exact (List.cons.inj (List.append_cancel_left e)).1.symm
 ·exact (j v).elim
 ·exact v.symm.trans (List.cons.inj (List.append_cancel_left e)).1.symm
 have w:=(List.cons.inj (List.append_cancel_left e)).1
 rw [w,v,Color.flip_flip]

lemma respond (h:Brace G k u L r M) (g:Brace H k t L s M) (p:Problem G H)
  (m:L.length=M.length) (l:L≠[]) (d:Damage r o) :
  ∃ a,Brace H k u L a M∧Damage a o:= by
 have i:M≠[]:=fun e=>l (List.eq_nil_of_length_eq_zero (by rw [m,e];rfl))
 have n:k+3≤ spanLen (L ++ r :: M):= by
  rw [span_append,h.start.span]
  change _≤ L.length+(r.size-1+spanLen M)
  rw [h.stop.span,h.size]
  have:=List.length_pos_iff.mpr l
  omega
 obtain ⟨X,_,v,y,q⟩:=h.stage.wound p n d rfl l (fun f=>(i f).elim)
 have z:∃ a,X=L ++ a :: M∧a.size=k+2:= by
  rcases g.forms m v with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  ·exact ⟨_,e,g.size⟩
  ·exact ⟨_,e,(Color.size_flip _).trans g.size⟩
  ·exact ⟨_,e,g.stage.size⟩
  exact ⟨_,e,(Color.size_flip _).trans g.stage.size⟩
 obtain ⟨a,rfl,f⟩:=z
 obtain ⟨_,c⟩:=q.only g.start g.stop
 exact ⟨_,⟨v,f,g.start,g.stop⟩,(y.extract c).symm▸c.damage⟩

lemma aim (h:Brace G k u L r M) (g:Brace H k t L s M) (p:Problem G H)
  (m:L.length=M.length) (l:L≠[]):∃ a,Brace H k u L a M:= by
 obtain ⟨_,_,v,_⟩:=h.out
 obtain ⟨_,d⟩:=v.hit_exists
 obtain ⟨_,q,_⟩:=h.respond g p m l d
 exact ⟨_,q⟩

lemma keeps (h:Brace G k u L r M) (g:Brace H k u L s M) (p:Problem G H)
  (m:L.length=M.length) (l:L≠[]) (i:u≠u.flip):Keeps r s:= by
 intro o d
 obtain ⟨_,a,f⟩:=h.respond g p m l d
 exact a.partner m g i▸f

lemma near (h:Brace G k u L r M) (g:Brace H k u L s M) (p:Problem G H)
  (m:L.length=M.length) (l:L≠[]) (i:u=u.flip):r=u∨Kind r s:= by
 obtain ⟨_,a⟩:=h.swap.aim g p m l
 rcases g.forms m a.stage with j|j|j|j
 ·exact Or.inl j.1
 ·exact Or.inl (j.1.trans i.symm)
 ·exact Or.inr (Or.inl j.1)
 exact Or.inr (Or.inr j.1)

lemma equal (h:Brace G k u L r M) (g:Brace H k t L s M) (p:Problem G H)
  (m:L.length=M.length) (l:L≠[]):Nonempty (G ≃g H):= by
 obtain ⟨y,q⟩:=h.aim g p m l
 by_cases i:u=u.flip
 ·have z:Kind r y:= by
   rcases h.near q p m l i with rfl|j
   ·rcases q.near h p.symm m l i with rfl|a
    ·exact Or.inl rfl
    exact a.symm
   exact j
  rcases z with rfl|rfl
  ·exact h.stage.iso q.stage
  have f:=q.rot m
  rw [← i] at f
  exact h.stage.iso f.stage
 have w:=h.swap.stage.damage q.swap.stage (h.keeps q p m l i) (q.keeps h p.symm m l i)
 subst y
 exact h.stage.iso q.stage
end Brace
namespace Brace

lemma normal (h:Brace G k u L r M) (g:Brace H k t X s Y)
  (p:Problem G H) (n:¬ Nonempty (G ≃g H)) (l:M.length≤ L.length) (m:Y.length≤ X.length) :
  Fintype.card V=2*k+3∧2≤ k:= by
 obtain ⟨rfl,rfl⟩:=h.lined g p l m
 have i:=h.width
 have q:=h.stage.pos
 have y:0< L.length:= by
  obtain ⟨_,_,f,_⟩:=h.out
  have a:=f.peak.net.many
  have b:=h.stage.length
  simp only [List.length_append,List.length_cons] at b
  omega
 have k':k≠1:= by
  intro w
  have s:=h.stage.triangle g.stage w
  have t:=h.swap.stage.triangle g.swap.stage w
  subst_vars
  exact n (h.stage.iso g.stage)
 rcases l.eq_or_lt with e|e
 ·exact (n (h.equal g p e.symm (List.length_pos_iff.mp y))).elim
 by_cases z:2≤ L.length
 ·exact (n (h.asymmetric g p e z)).elim
 omega

lemma forced (h:Brace G k u L r M) (g:Brace H k t X s Y)
  (p:Problem G H) (n:¬ Nonempty (G ≃g H)) :
  Fintype.card V=2*k+3∧2≤ k:= by
 rcases le_total M.length L.length with l|l <;> rcases le_total Y.length X.length with m|m
 ·exact h.normal g p n l m
 ·exact h.normal g.rev p n l (by simpa only [mirror_len] using m)
 ·exact h.rev.normal g p n (by simpa only [mirror_len] using l) m
 exact h.rev.normal g.rev p n (by simpa only [mirror_len] using l)
  (by simpa only [mirror_len] using m)
end Brace
namespace Stage

lemma brace (h:Stage G k u L) (p:Problem G H) (n:¬ Nonempty (G ≃g H))
  (s:Fintype.card V≤2*k+(core G).ncard):∃ P t Q,Brace G k u P t Q:= by
 obtain ⟨P,t,Q,rfl,m⟩:=h.another p n
 have e:=h.span
 have i:=h.length
 rw [span_append] at e
 change spanLen P+(t.size - 1+spanLen Q)+k+1=_ at e
 rw [List.length_append,List.length_cons] at i
 obtain ⟨l,_,r⟩:=h.print.mid
 have:=l.least
 have:=r.least
 exact ⟨_,_,_,h,m,l.bare_of_span (by omega),r.bare_of_span (by omega)⟩

lemma light (h:Stage G k u L) (s:DoubleBand G):Fintype.card V≤2*k+(core G).ncard:= by
 obtain ⟨_,_,_,_,a,b,c,d,m,n,t,_⟩:=s
 obtain ⟨_,_,l,_,_⟩:=h
 have v:=l.top a b m.1
 have w:=l.top c d n.1.1
 have e:=Set.ncard_add_ncard_compl (core G)
 rw [t,Nat.card_eq_fintype_card] at e
 have:=Set.ncard_union_le (inside G a b) (inside G c d)
 omega

lemma heavy (h:Stage G k u L) (s:Heavy G):Fintype.card V≤2*k+5:= by
 obtain ⟨_,a,b,P,_,m,_,_,_,_,sub,_,_,_,_,i,_⟩:=s
 obtain ⟨_,_,l,_,_⟩:=h
 have:=cardMono sub
 have:=l.top a b m.1
 omega
end Stage
end OMA.SP
end

namespace OMA.R_mse_23945_c2_R1_H2_R1
open OMA.SP OMA.S_mse_23945_c2

/- The core is the intersection of induced subgraphs that stay connected
after any one deletion and have more than (n+1)/2 vertices. For a core
of order at least three its links form a cycle. A band consists of a
link's two endpoints and the components attached to just those endpoints.
Its weight is the number of vertices other than the endpoints. -/

private def Tied {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :=
  ∃ a b c d, Summit G a b k ∧ Summit G c d k ∧ ¬ SamePair a b c d

-- Two core vertices with marked pole deletions.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
  let admissible := fun F : SimpleGraph V =>
    ¬ HasK4Minor F ∧ F.Connected ∧ (∀ v, (F.induce {x | x ≠ v}).Connected) ∧
    (∀ v, ∃ u w, F.Adj v u ∧ w ≠ v ∧ ¬ F.Adj v w ∧
      (F.neighborSet w).ncard + 1 = (F.neighborSet u).ncard) ∧
    (∀ v, 2 ≤ (F.neighborSet v).ncard) ∧ (∃ v, (F.neighborSet v).ncard = 2)
  let C := fun F : SimpleGraph V => {x | ∀ S : Set V, ((F.induce S).Connected ∧
    ∀ v, (F.induce (S \ {v})).Connected) ∧ Fintype.card V + 1 < 2*S.ncard → x ∈ S}
  let away := fun a b : V => {x | x ≠ a ∧ x ≠ b}
  let agrees := fun (e : V ≃ V) (S : Set V) =>
    ∀ x ∈ S, ∀ y ∈ S, H.Adj (e x) (e y) ↔ G.Adj x y
  let thin := fun (F : SimpleGraph V) (a b : V) (k : ℕ) =>
    ∀ S ⊆ away a b, (F.induce S).Connected → S.ncard ≤ k
  5 ≤ Fintype.card V → admissible G → admissible H → SameDeck G H →
  ∀ (a b c d : V) (σ : V ≃ V) (k : ℕ), a ≠ b → c ≠ d →
  C G = {a,b} → C H = {c,d} → σ a = c → σ b = d → (H.Adj c d ↔ G.Adj a b) →
  (∀ v, ∃ e : V ≃ V, e v = σ v ∧ agrees e {x | x ≠ v}) →
  (∃ e : V ≃ V, e '' away a b = away c d ∧ agrees e (away a b)) →
  (∃ e : V ≃ V, e a = c ∧ e b = d ∧ agrees e {x | x ≠ a}) →
  (∃ e : V ≃ V, e b = d ∧ e a = c ∧ agrees e {x | x ≠ b}) →
  2 ≤ k → (Fintype.card V = 2*k+2 ∨ Fintype.card V = 2*k+3) →
  thin G a b k → thin H c d k → Nonempty (G ≃g H)

-- Two maximum bands on a triangle with a bare third edge.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
  let admissible := fun F : SimpleGraph V =>
    ¬ HasK4Minor F ∧ F.Connected ∧ (∀ v, (F.induce {x | x ≠ v}).Connected) ∧
    (∀ v, ∃ u w, F.Adj v u ∧ w ≠ v ∧ ¬ F.Adj v w ∧
      (F.neighborSet w).ncard + 1 = (F.neighborSet u).ncard) ∧
    (∀ v, 2 ≤ (F.neighborSet v).ncard) ∧ (∃ v, (F.neighborSet v).ncard = 2)
  let C := fun F : SimpleGraph V => {x | ∀ S : Set V, ((F.induce S).Connected ∧
    ∀ v, (F.induce (S \ {v})).Connected) ∧ Fintype.card V + 1 < 2*S.ncard → x ∈ S}
  let W := fun (F : SimpleGraph V) (a b : V) => {x | x ∉ C F ∧
    let S := {y | ∃ R ⊆ (C F)ᶜ, (F.induce R).Connected ∧ x ∈ R ∧ y ∈ R}
    let touches := fun z => ∃ y ∈ S, F.Adj z y
    a ≠ b ∧ S ⊆ {y | y ≠ a ∧ y ≠ b} ∧ touches a ∧ touches b ∧
    ∀ z ∉ S, touches z → z = a ∨ z = b}
  let tied := fun (F : SimpleGraph V) (k : ℕ) =>
    ∃ a ∈ C F, ∃ b ∈ C F, ∃ c ∈ C F, ∃ d ∈ C F,
    a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (W F a b).ncard = k ∧ (W F c d).ncard = k ∧
    ∀ x ∈ C F, ∀ y ∈ C F, x ≠ y → (W F x y).ncard ≤ k
  5 ≤ Fintype.card V → admissible G → admissible H → SameDeck G H →
  ∀ k : ℕ, 2 ≤ k → Fintype.card V = 2*k+3 →
  (C G).ncard = 3 → (C H).ncard = 3 →
  tied G k → tied H k → Nonempty (G ≃g H)

-- The third band of a triangle has one or two interior vertices.
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
  let admissible := fun F : SimpleGraph V =>
    ¬ HasK4Minor F ∧ F.Connected ∧ (∀ v, (F.induce {x | x ≠ v}).Connected) ∧
    (∀ v, ∃ u w, F.Adj v u ∧ w ≠ v ∧ ¬ F.Adj v w ∧
      (F.neighborSet w).ncard + 1 = (F.neighborSet u).ncard) ∧
    (∀ v, 2 ≤ (F.neighborSet v).ncard) ∧ (∃ v, (F.neighborSet v).ncard = 2)
  let C := fun F : SimpleGraph V => {x | ∀ S : Set V, ((F.induce S).Connected ∧
    ∀ v, (F.induce (S \ {v})).Connected) ∧ Fintype.card V + 1 < 2*S.ncard → x ∈ S}
  let W := fun (F : SimpleGraph V) (a b : V) => {x | x ∉ C F ∧
    let S := {y | ∃ R ⊆ (C F)ᶜ, (F.induce R).Connected ∧ x ∈ R ∧ y ∈ R}
    let touches := fun z => ∃ y ∈ S, F.Adj z y
    a ≠ b ∧ S ⊆ {y | y ≠ a ∧ y ≠ b} ∧ touches a ∧ touches b ∧
    ∀ z ∉ S, touches z → z = a ∨ z = b}
  let tied := fun (F : SimpleGraph V) (k : ℕ) =>
    ∃ a ∈ C F, ∃ b ∈ C F, ∃ c ∈ C F, ∃ d ∈ C F,
    a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (W F a b).ncard = k ∧ (W F c d).ncard = k ∧
    ∀ x ∈ C F, ∀ y ∈ C F, x ≠ y → (W F x y).ncard ≤ k
  5 ≤ Fintype.card V → admissible G → admissible H → SameDeck G H →
  ∀ k : ℕ, 0 < k → (Fintype.card V = 2*k+4 ∨ Fintype.card V = 2*k+5) →
  (C G).ncard = 3 → (C H).ncard = 3 →
  (∃ a ∈ C G, ∃ b ∈ C G, G.Adj a b ∧ ∃ S ⊆ (C G)ᶜ,
    S.ncard = k ∧ (G.induce S).Connected ∧
    (∃ x ∈ S, G.Adj a x) ∧ (∃ x ∈ S, G.Adj b x) ∧
    ∀ z ∉ S, (∃ x ∈ S, G.Adj z x) → z = a ∨ z = b) →
  tied G k → tied H k → Nonempty (G ≃g H)

-- A four-cycle with two maximum bands and one other interior vertex.
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
  let admissible := fun F : SimpleGraph V =>
    ¬ HasK4Minor F ∧ F.Connected ∧ (∀ v, (F.induce {x | x ≠ v}).Connected) ∧
    (∀ v, ∃ u w, F.Adj v u ∧ w ≠ v ∧ ¬ F.Adj v w ∧
      (F.neighborSet w).ncard + 1 = (F.neighborSet u).ncard) ∧
    (∀ v, 2 ≤ (F.neighborSet v).ncard) ∧ (∃ v, (F.neighborSet v).ncard = 2)
  let C := fun F : SimpleGraph V => {x | ∀ S : Set V, ((F.induce S).Connected ∧
    ∀ v, (F.induce (S \ {v})).Connected) ∧ Fintype.card V + 1 < 2*S.ncard → x ∈ S}
  let W := fun (F : SimpleGraph V) (a b : V) => {x | x ∉ C F ∧
    let S := {y | ∃ R ⊆ (C F)ᶜ, (F.induce R).Connected ∧ x ∈ R ∧ y ∈ R}
    let touches := fun z => ∃ y ∈ S, F.Adj z y
    a ≠ b ∧ S ⊆ {y | y ≠ a ∧ y ≠ b} ∧ touches a ∧ touches b ∧
    ∀ z ∉ S, touches z → z = a ∨ z = b}
  let tied := fun (F : SimpleGraph V) (k : ℕ) =>
    ∃ a ∈ C F, ∃ b ∈ C F, ∃ c ∈ C F, ∃ d ∈ C F,
    a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (W F a b).ncard = k ∧ (W F c d).ncard = k ∧
    ∀ x ∈ C F, ∀ y ∈ C F, x ≠ y → (W F x y).ncard ≤ k
  5 ≤ Fintype.card V → admissible G → admissible H → SameDeck G H →
  ∀ k : ℕ, 0 < k → Fintype.card V = 2*k+5 →
  (C G).ncard = 4 → (C H).ncard = 4 →
  (∃ a ∈ C G, ∃ b ∈ C G, G.Adj a b ∧ ∃ S ⊆ (C G)ᶜ,
    S.ncard = k ∧ (G.induce S).Connected ∧
    (∃ x ∈ S, G.Adj a x) ∧ (∃ x ∈ S, G.Adj b x) ∧
    ∀ z ∉ S, (∃ x ∈ S, G.Adj z x) → z = a ∨ z = b) →
  tied G k → tied H k → Nonempty (G ≃g H)

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {k : ℕ}

omit [Fintype V] in
lemma admissible {F : SimpleGraph V} (p : Profile F) :
    ¬ HasK4Minor F ∧ F.Connected ∧ Bicon F ∧ Unforced F ∧
    (∀ v, 2 ≤ (F.neighborSet v).ncard) ∧ (∃ v, (F.neighborSet v).ncard = 2) :=
  ⟨p.free,p.cg,p.conn,p.loose,p.min,p.low⟩

lemma exhibit (h : Tied G k) :
  let W := fun (F : SimpleGraph V) (a b : V) => {x | x ∉ core F ∧
    let S := {y | ∃ R ⊆ (core F)ᶜ, (F.induce R).Connected ∧ x ∈ R ∧ y ∈ R}
    let touches := fun z => ∃ y ∈ S, F.Adj z y
    a ≠ b ∧ S ⊆ {y | y ≠ a ∧ y ≠ b} ∧ touches a ∧ touches b ∧
    ∀ z ∉ S, touches z → z = a ∨ z = b}
  let tied := fun (F : SimpleGraph V) (k : ℕ) =>
    ∃ a ∈ core F, ∃ b ∈ core F, ∃ c ∈ core F, ∃ d ∈ core F,
    a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (W F a b).ncard = k ∧ (W F c d).ncard = k ∧
    ∀ x ∈ core F, ∀ y ∈ core F, x ≠ y → (W F x y).ncard ≤ k
  tied G k := by
  intro W tied
  obtain ⟨a,b,c,d,l,r,i⟩ := h
  have eq (x y : V) : W G x y = inside G x y := by
    ext v
    change v ∉ core G ∧ _ ↔ v ∉ core G ∧ _
    apply and_congr_right
    intro _
    exact ⟨fun ⟨u,v,w,z,j⟩ => ⟨u,v,w,z,j⟩,fun ⟨u,v,w,z,j⟩ => ⟨u,v,w,z,j⟩⟩
  refine ⟨_,l.link.1,_,l.link.2.1,_,r.link.1,_,r.link.2.1,l.link.2.2.1,r.link.2.2.1,i,
    by rw [eq,l.size],by rw [eq,r.size],?_⟩
  intro x u y w f
  rw [eq]
  by_cases z : (inside G x y).Nonempty
  · obtain ⟨v,t⟩ := z
    exact l.top _ _ ⟨u,w,f,Or.inr ⟨_,part_piece G t.1,t.2⟩⟩
  rw [Set.not_nonempty_iff_eq_empty.mp z,Set.ncard_empty]
  exact Nat.zero_le _

lemma large_piece (h : Heavy G) (t : Tied G k) (l : 2*k+4 ≤ Fintype.card V) :
    ∃ a ∈ core G, ∃ b ∈ core G, G.Adj a b ∧ ∃ S ⊆ (core G)ᶜ,
    S.ncard = k ∧ (G.induce S).Connected ∧
    (∃ x ∈ S, G.Adj a x) ∧ (∃ x ∈ S, G.Adj b x) ∧
    ∀ z ∉ S, (∃ x ∈ S, G.Adj z x) → z = a ∨ z = b := by
  obtain ⟨_,a,b,P,_,d,i,r,_,_,s,_,_,f,_,n,_⟩ := h
  obtain ⟨_,_,_,_,g,_⟩ := t
  have j := g.top a b d.1
  have u := Set.ncard_le_ncard s
  have e : inside G a b = P := (Set.eq_of_subset_of_ncard_le s (by omega)).symm
  exact ⟨a,d.1.1,b,d.1.2.1,f e,P,i.1.1,by omega,i.2,r.left,r.right,r.ends⟩

lemma peaks (p : Problem G H) (n : ¬ Nonempty (G ≃g H)) {a b : V}
    (h : Summit G a b k) : Tied G k := by
  obtain ⟨_,_,g⟩ := h.across p
  have l : ¬ Sole G a b k := fun s => n ⟨(g.unique_peak h p.symm s).some.symm⟩
  unfold Sole at l
  push Not at l
  obtain ⟨_,_,f,i⟩ := l
  exact ⟨_,_,_,_,f,h,i⟩

lemma extra (h3 : H3) (h4 : H4) (p : Problem G H) (l : 3 ≤ (core G).ncard)
    (t : Tied G k) (u : Tied H k) (v : Heavy G)
    (i : 2*k + (core G).ncard < Fintype.card V) : Nonempty (G ≃g H) := by
  have t' := t
  obtain ⟨_,_,_,_,a,_⟩ := t'
  obtain ⟨_,q⟩ := a.rail.chain a.bicon
  have r := Stage.heavy ⟨_,_,a,rfl,q⟩ v
  have w := core_size p.deck
  by_cases z : (core G).ncard = 3
  · exact h3 V G H p.size (admissible p.left) (admissible p.right) p.deck k a.pos (by omega) z
      (show (core H).ncard = 3 by omega) (large_piece v t (by omega)) (exhibit t) (exhibit u)
  exact h4 V G H p.size (admissible p.left) (admissible p.right) p.deck k a.pos (by omega)
    (show (core G).ncard = 4 by omega) (show (core H).ncard = 4 by omega)
    (large_piece v t (by omega)) (exhibit t) (exhibit u)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_23945_c2_R1.H2 := by
  intro h1 h2 h3 h4
  apply by_problems
  intro V _ G H p
  rcases (large_core p.left.free p.left.conn p.size).eq_or_lt with i|i
  · obtain ⟨a,b,ab,f⟩ := Set.ncard_eq_two.mp i.symm
    obtain ⟨c,d,σ,g,j⟩ := joint p.hV p.left.free p.right.free p.left.conn p.right.conn p.deck ab f
    let k := (Fintype.card V - 2)/2
    have y := p.size
    have s := core_pair_bound p.left.free p.left.conn f k (by unfold k; omega)
    exact h1 V G H p.size (admissible p.left) (admissible p.right) p.deck a b c d σ k ab j.links.cd f g j.left j.right j.sameEdge
      j.links.cards j.links.same j.one j.two (p.left.not_singletons ab s)
      (by unfold k; omega) s (j.links.thin s)
  by_contra n
  have m : ¬ Nonempty (H ≃g G) := fun e => n ⟨e.some.symm⟩
  obtain ⟨a,b,k,h⟩ := (p.left.net i).summit
  obtain ⟨c,d,r⟩ := h.across p
  obtain ⟨L,l⟩ := h.rail.chain h.bicon
  obtain ⟨M,s⟩ := r.rail.chain r.bicon
  have x : Stage G k (imprint G a b) L := ⟨_,_,h,rfl,l⟩
  have y : Stage H k (imprint H c d) M := ⟨_,_,r,rfl,s⟩
  have v := core_size p.deck
  have e := peaks p n h
  have f := peaks p.symm m r
  by_cases z : Fintype.card V ≤ 2*k + (core G).ncard
  · obtain ⟨_,_,_,q⟩ := x.brace p n z
    obtain ⟨_,_,_,t⟩ := y.brace p.symm m (by omega)
    obtain ⟨w,o⟩ := q.forced t p n
    have a' := q.width
    have b' := q.stage.length
    simp only [List.length_append,List.length_cons] at b'
    exact n (h2 V G H p.size (admissible p.left) (admissible p.right) p.deck k o w
      (show (core G).ncard = 3 by omega) (show (core H).ncard = 3 by omega)
       (exhibit e) (exhibit f))
  rcases p.cyclic i n with t|t|t
  · exact n (extra h3 h4 p i e f t (by omega))
  · exact m (extra h3 h4 p.symm (by omega) f e t (by omega))
  exact z (x.light t.1)

end OMA.R_mse_23945_c2_R1_H2_R1
