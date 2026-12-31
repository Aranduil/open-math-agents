import OMAReductions.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H2_R1

-- Credit: @Deldor14
/-!
The small case of the partitioning problem. The planar result of Li and
Mohar (arXiv:1606.06114, Corollary 1.3) provides context. Here we use
only local degree conditions and the order bound, without a drawing.
An acyclic set is handled as a set with no nonempty successor-closed
subset. A vertex left uncoloured is blocked in both colours, by the
lemma of the imported reduction.
-/
namespace TenPartition
open Finset OMA.S_opg_partitioning_planar_digraphs OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1
open scoped Classical
variable {V : Type} {G : Digraph V} {R : V → V → Prop} {X : Set V} {S A B : Finset V}

def Clean (G : Digraph V) (X : Set V) : Prop :=
  ∀ T ⊆ X, (∀ u ∈ T, ∃ a ∈ T, G.Adj u a) → ∀ u ∈ T, False

lemma Clean.join {Y : Set V} (g : Clean G X) (k : Clean G Y)
    (sep : ∀ b ∈ Y, ∀ a ∈ X, ¬ G.Adj b a) : Clean G (X ∪ Y) := by
  intro T s n u hu
  have no : ∀ w ∈ T, w ∉ Y := fun w hw wy => k (T ∩ Y) Set.inter_subset_right (fun v hv => by
    obtain ⟨a,ha,e⟩ := n v hv.1
    exact ⟨a,⟨ha,(s ha).resolve_left (sep v hv.2 a · e)⟩,e⟩) w ⟨hw,wy⟩
  exact g T (fun w hw => (s hw).resolve_right (no w hw)) n u hu

lemma Clean.acyc (g : Clean G X) : IsAcyclicOn G X := by
  intro v hv c
  refine g {u | u ∈ X ∧ Relation.TransGen (fun a b => a ∈ X ∧ b ∈ X ∧ G.Adj a b) u u}
    (fun _ h => h.1) (fun u h => ?_) v ⟨hv,c⟩
  obtain ⟨a,e,q⟩ := Relation.TransGen.head'_iff.mp h.2
  exact ⟨a,⟨e.2.1,.tail' q e⟩,e.2.2⟩

structure Sparse (R : V → V → Prop) : Prop where
  o : ∀ a b, R a b → ¬ R b a
  t : ∀ a b c, R a b → R b c → ¬ R c a

lemma Sparse.flip (h : Sparse R) : Sparse (flip R) :=
  ⟨fun _ _ => h.o _ _,fun _ _ _ e f => h.t _ _ _ f e⟩

lemma Sparse.ne (h : Sparse R) {x y} (e : R x y) : x ≠ y := fun q => h.o _ _ e (q ▸ e)

lemma Sparse.skip (h : Sparse R) {x y z} (e : R x y) (f : R y z) : x ≠ z :=
  fun q => h.o _ _ e (q ▸ f)

lemma Sparse.small (h : Sparse G.Adj) (hc : A.card ≤ 3) : Clean G A := by
  intro T s n a ha
  obtain ⟨b,hb,ab⟩ := n a ha
  obtain ⟨c,hc',bc⟩ := n b hb
  obtain ⟨d,hd,cd⟩ := n c hc'
  have ad : a ≠ d := fun q => h.t _ _ _ ab bc (q ▸ cd)
  exact hc.not_gt (three_lt_card.mpr
    ⟨a,s ha,b,s hb,c,s hc',d,s hd,h.ne ab,h.skip ab bc,ad,h.ne bc,h.skip bc cd,h.ne cd⟩)

structure Tight (R : V → V → Prop) (B : Finset V) : Prop where
  small : B.card ≤ 4
  post : ∀ b ∈ B, ∃ x ∈ B, R b x
  pre : ∀ b ∈ B, ∃ x ∈ B, R x b

lemma Tight.flip (q : Tight R B) : Tight (flip R) B := ⟨q.small,q.pre,q.post⟩

lemma atMostOne (q : Tight R B) (h : Sparse R) {b x y : V} (hb : b ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (ex : R x b) (ey : R y b) : x = y := by
  obtain ⟨c,hc,bc⟩ := q.post b hb
  obtain ⟨d,hd,cd⟩ := q.post c hc
  have last {i} (ib : R i b) : i ≠ d := fun e => h.t _ _ _ bc cd (e ▸ ib)
  by_contra xy
  have m : 3 < (B.erase b).card := three_lt_card.mpr
    ⟨x,mem_erase.mpr ⟨h.ne ex,hx⟩,y,mem_erase.mpr ⟨h.ne ey,hy⟩,
     c,mem_erase.mpr ⟨(h.ne bc).symm,hc⟩,d,mem_erase.mpr ⟨(h.skip bc cd).symm,hd⟩,
     xy,h.skip ex bc,last ex,h.skip ey bc,last ey,h.ne cd⟩
  rw [card_erase_of_mem hb] at m
  have := q.small
  omega

lemma fresh {b x z : V} (hz : z ∈ S \ A) (zb : z ≠ b) : z ∈ S \ insert b (A.erase x) := by
  simp_all

/-- Exchanging b for x, the new vertex x takes over the successors of b. -/
lemma copy (h : Sparse R) {b x z : V} (q : Tight R (S \ A))
    (q1 : Tight R (S \ insert b (A.erase x)))
    (hz : z ∈ S \ A) (hb : b ∈ S \ A) (bz : R b z) : R x z := by
  obtain ⟨c,hc,cz⟩ := q1.pre z (fresh hz (h.ne bz).symm)
  rw [mem_sdiff] at hc
  by_cases cA : c ∈ A
  · have : c = x := by_contra fun e => hc.2 (mem_insert_of_mem (mem_erase.mpr ⟨e,cA⟩))
    exact this ▸ cz
  · have := atMostOne q h hz (mem_sdiff.mpr ⟨hc.1,cA⟩) hb cz bz
    exact (hc.2 (this ▸ mem_insert_self _ _)).elim

/-- The unique external neighbour x of b copies b. The same holds for y,
so x would have two successors in the set where x replaces y. -/
lemma swapped (h : Sparse R) {b x y z w : V}
    (q : Tight R (S \ A)) (q1 : Tight R (S \ insert b (A.erase x)))
    (q2 : Tight R (S \ insert y (A.erase w)))
    (hb : b ∈ S \ A) (hy : y ∈ S \ A) (hz : z ∈ S \ A) (yb : R y b) (bz : R b z)
    (xb : R x b) (u : ∀ c ∈ A, R c b → c = x) (wA : w ∈ A) (wS : w ∈ S) : False := by
  have xz := copy h q q1 hz hb bz
  obtain rfl := u w wA (copy h q q2 hb hy yb)
  exact h.ne bz (atMostOne q2.flip h.flip (b := w)
    (by simp [wS,ne_of_mem_of_not_mem wA (mem_sdiff.mp hy).2]) (fresh hb (h.ne yb).symm)
    (fresh hz (h.skip yb bz).symm) xb xz)

lemma split (h : Sparse G.Adj) (g : Clean G A) {T : Finset V} (h3 : T.card ≤ 3)
    (cov : ∀ w ∈ X, w ∉ A → w ∈ T) (i : Fin 2) :
    IsAcyclicOn G {w | w ∈ X ∧ (if w ∈ A then (0:Fin 2) else 1) = i} := by
  apply Clean.acyc
  fin_cases i
  · exact fun U s => g U fun w hw => by_contra fun m => by simpa [show w ∉ A from m] using (s hw).2
  · exact fun U s => h.small h3 U fun w hw => cov w (s hw).1 fun m => by simpa [m] using (s hw).2

/-- The selected predecessors, centre and successors form three layers. -/
lemma layers (h : Sparse G.Adj) {v : V} (hv : v ∈ S) {I O : Finset V} (hi : I ⊆ S) (ho : O ⊆ S)
    (i3 : I.card ≤ 3) (o3 : O.card ≤ 3)
    (ei : ∀ x ∈ I, G.Adj x v) (eo : ∀ x ∈ O, G.Adj v x) :
    ∃ U ⊆ S, Clean G U ∧ U.card = I.card + O.card + 1 := by
  have dv : v ∉ I ∪ O := fun m =>
    (mem_union.mp m).elim (fun a => h.ne (ei v a) rfl) fun b => h.ne (eo v b) rfl
  have dis : Disjoint I O := disjoint_left.mpr fun x a b => h.o _ _ (ei x a) (eo x b)
  refine ⟨insert v (I ∪ O), insert_subset hv (union_subset hi ho), ?_,
    by rw [card_insert_of_notMem dv,card_union_of_disjoint dis]⟩
  rw [coe_insert,coe_union,Set.insert_eq,← Set.union_assoc,Set.union_comm {v}]
  have one : Clean G {v} := by simpa using h.small (A := {v}) (by simp)
  refine ((h.small i3).join one ?_).join (h.small o3) ?_
  · rintro _ rfl a ha
    exact h.o _ _ (ei a ha)
  · rintro b hb a (ha | rfl) e
    · exact h.t _ _ _ (eo b hb) e (ei a ha)
    · exact h.o _ _ (eo b hb) e

lemma three {y p c : V} (yA : y ∉ A) (pA : p ∈ A) (cA : c ∈ A) (cp : c ≠ p) :
    ({y,p,c} : Finset V).card = 3 :=
  card_eq_three.mpr ⟨_,_,_,(ne_of_mem_of_not_mem pA yA).symm,
    (ne_of_mem_of_not_mem cA yA).symm,cp.symm,rfl⟩

lemma noSix (h : Sparse G.Adj)
    (bad : ¬ ∃ f : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ (S : Set V) ∧ f w = i})
    (ten : S.card ≤ 10) (ha : A ⊆ S) (ca : Clean G A) (six : 6 ≤ A.card) : False := by
  have big (U : Finset V) (g : Clean G U) (h3 : (S \ U).card ≤ 3) : False :=
    bad ⟨_,split h g h3 fun w hw m => mem_sdiff.mpr ⟨hw,m⟩⟩
  have key (C : Finset V) (g : Clean G C) (h4 : (S \ C).card ≤ 4) (b) (hb : b ∈ S \ C) :=
    blocked (v := b) bad h.o (split h g (X := ↑S \ {b}) (T := (S \ C).erase b)
      (by rw [card_erase_of_mem hb]; omega)
      fun w hw m => mem_erase.mpr ⟨hw.2,mem_sdiff.mpr ⟨hw.1,m⟩⟩)
  have tight (C : Finset V) (g : Clean G C) (h4 : (S \ C).card ≤ 4) : Tight G.Adj (S \ C) :=
    ⟨h4,fun b hb => (key C g h4 b hb 1).1.imp fun _ ⟨w,e,f⟩ => ⟨mem_sdiff.mpr ⟨w,by simpa using f⟩,e⟩,
      fun b hb => (key C g h4 b hb 1).2.imp fun _ ⟨w,e,f⟩ => ⟨mem_sdiff.mpr ⟨w,by simpa using f⟩,e⟩⟩
  have b4 : (S \ A).card ≤ 4 := by
    rw [card_sdiff_of_subset ha]
    omega
  have q := tight A ca b4
  have swap (b) (hb : b ∈ S \ A) : ∃ x ∈ A, Tight G.Adj (S \ insert b (A.erase x)) ∧
      ((G.Adj x b ∧ ∀ w ∈ A, G.Adj w b → w = x) ∨
        (G.Adj b x ∧ ∀ w ∈ A, G.Adj b w → w = x)) := by
    obtain ⟨y,hy,yb⟩ := q.pre b hb
    obtain ⟨z,hz,bz⟩ := q.post b hb
    obtain ⟨⟨s,_,bs,es⟩,p,_,pb,ep⟩ := key A ca b4 b hb 0
    have sA : s ∈ A := by simpa using es
    have pA : p ∈ A := by simpa using ep
    obtain ⟨bS,bA⟩ := mem_sdiff.mp hb
    have new (x) (hx : x ∈ A)
        (f : (∀ w ∈ A, G.Adj b w → w = x) ∨ (∀ w ∈ A, G.Adj w b → w = x)) :
        Tight G.Adj (S \ insert b (A.erase x)) := by
      have bx : b ∉ A.erase x := fun m => bA (mem_of_mem_erase m)
      apply tight
      · rw [coe_insert,Set.insert_eq]
        have g : Clean G (A.erase x) := fun T t => ca T (t.trans (coe_subset.mpr (erase_subset x A)))
        have one : Clean G {b} := by simpa using h.small (A := {b}) (by simp)
        rcases f with f | f
        · rw [Set.union_comm]
          exact g.join one fun _ q a m e => (mem_erase.mp m).1 (f a (mem_of_mem_erase m) (q ▸ e))
        · exact one.join g fun c m _ q e => (mem_erase.mp m).1 (f c (mem_of_mem_erase m) (q ▸ e))
      · rw [card_sdiff_of_subset (insert_subset bS ((erase_subset _ _).trans ha)),
          card_insert_of_notMem bx,card_erase_add_one hx]
        omega
    have one : (∀ w ∈ A, G.Adj w b → w = p) ∨ (∀ w ∈ A, G.Adj b w → w = s) := by
      by_contra! ⟨⟨c,cA,cb,cp⟩,d,dA,bd,ds⟩
      obtain ⟨yS,yA⟩ := mem_sdiff.mp hy
      obtain ⟨zS,zA⟩ := mem_sdiff.mp hz
      obtain ⟨U,hU,g,e⟩ := layers h bS (I := {y,p,c}) (O := {z,s,d})
        (by simp [insert_subset_iff,yS,ha pA,ha cA]) (by simp [insert_subset_iff,zS,ha sA,ha dA])
        card_le_three card_le_three (by simp [yb,pb,cb]) (by simp [bz,bs,bd])
      rw [three yA pA cA cp,three zA sA dA ds] at e
      exact big U g (by rw [card_sdiff_of_subset hU]; omega)
    rcases one with u | u
    · exact ⟨p,pA,new p pA (.inr u),.inl ⟨pb,u⟩⟩
    · exact ⟨s,sA,new s sA (.inl u),.inr ⟨bs,u⟩⟩
  obtain ⟨b,hb⟩ : (S \ A).Nonempty := nonempty_iff_ne_empty.mpr fun e => big A ca (by simp [e])
  obtain ⟨y,hy,yb⟩ := q.pre b hb
  obtain ⟨z,hz,bz⟩ := q.post b hb
  obtain ⟨x,_,q1,side⟩ := swap b hb
  rcases side with ⟨e,u⟩ | ⟨e,u⟩
  · obtain ⟨w,hw,q2,_⟩ := swap y hy
    exact swapped h q q1 q2 hb hy hz yb bz e u hw (ha hw)
  · obtain ⟨w,hw,q2,_⟩ := swap z hz
    exact swapped h.flip q.flip q1.flip q2.flip hb hz hy bz yb e u hw (ha hw)

end TenPartition

open TenPartition Finset OMA.S_opg_partitioning_planar_digraphs in
theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V _ G hn ori _ tri S outs ins config force
  obtain ⟨S,rfl⟩ := S.toFinite.exists_finset_coe
  simp only [mem_coe] at *
  obtain ⟨x,hx,y,hy,z,hz,xy,yz,xz⟩ := config
  by_contra bad
  have h : Sparse G.Adj := ⟨ori,fun a b c d e f => tri a b c ⟨d,e,f⟩⟩
  have ten := (card_le_univ S).trans hn
  have no (v) (hv : v ∈ S) : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (G.Adj v a → G.Adj v b → G.Adj v c → False) ∧
      (G.Adj a v → G.Adj b v → G.Adj c v → False) := by
    intro a ha b hb c hc ab ac bc
    have deg (I O : Finset V) (hi : I ⊆ S) (ho : O ⊆ S) (i3 : I.card ≤ 3) (o3 : O.card ≤ 3)
        (ei : ∀ x ∈ I, G.Adj x v) (eo : ∀ x ∈ O, G.Adj v x) (five : 5 ≤ I.card + O.card) : False := by
      obtain ⟨U,hu,g,e⟩ := layers h hv hi ho i3 o3 ei eo
      exact noSix h bad ten hu g (by omega)
    have t3 : ({a,b,c} : Finset V).card = 3 := card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩
    have s3 : {a,b,c} ⊆ S := by simp [insert_subset_iff,ha,hb,hc]
    constructor
    · intro p q r
      obtain ⟨d,hd,e,he,de,dv,ev⟩ := ins v hv
      exact deg {d,e} {a,b,c} (by simp [insert_subset_iff,hd,he]) s3
        (card_le_two.trans (by omega)) card_le_three (by simp [dv,ev]) (by simp [p,q,r])
        (by rw [card_pair de,t3])
    · intro p q r
      obtain ⟨d,hd,e,he,de,vd,ve⟩ := outs v hv
      exact deg {a,b,c} {d,e} s3 (by simp [insert_subset_iff,hd,he])
        card_le_three (card_le_two.trans (by omega)) (by simp [p,q,r]) (by simp [vd,ve])
        (by rw [card_pair de,t3])
  obtain ⟨⟨a,ha,b,hb,ab,az,bz,ya,yb⟩,_⟩ := force x hx y hy z hz xy yz xz
    (fun w hw e => by
      by_contra! q
      exact (no x hx w hw y hy z hz q.1 q.2 (h.ne yz)).1 e xy xz)
    (fun w hw e => by
      by_contra! q
      exact (no z hz w hw x hx y hy q.1 q.2 (h.ne xy)).2 e xz yz)
  exact (no y hy a ha b hb z hz ab az bz).1 ya yb yz
