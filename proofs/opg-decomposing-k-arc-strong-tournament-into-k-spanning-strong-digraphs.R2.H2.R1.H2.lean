import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2_H2_R1

-- Credit: @kumagi
-- Source: Open Problem Garden, Bang-Jensen and Yeo. Step of PR #285765.
-- The packing argument uses the tight-set proof of Edmonds' branching theorem.
-- Uses the cut and reversal lemmas of @Air-crypto (#156346)
-- and the minimum cut and score results of @zxcipo753 (#285765).
/-!
Deleting one vertex v preserves minimum semidegree but creates
a cut of size t < k. Choose a minimum cut A → B after deletion.
On each side reserve just k−t additional connections through v.
Pair these to complement the t direct arcs. This gives k distinct
colors with one specified port per color on each side.

Pack in-branchings on A to their ports and out-branchings from
the corresponding ports on B. The unused arcs from B back to A
supply an incoming arc at each vertex of A and an outgoing arc
at each vertex of B in every color. Complete the colors at v
with spare arcs. Thus the construction does not require any
hypothesis about deleting other vertices.
-/
open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs
open OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2
open OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2_H2_R1
open Finset Relation
open scoped Classical
namespace ShorePacking

variable {V I : Type} [DecidableEq V] [Fintype I]

def bd (E : Finset (V × V)) (X : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ X ∧ e.2 ∉ X

def miss (R : I → Finset V) (X : Finset V) : Finset I :=
  univ.filter fun i => Disjoint X (R i)

lemma bd_sub (E : Finset (V × V)) (X Y : Finset V) :
    (bd E (X ∪ Y)).card + (bd E (X ∩ Y)).card ≤ (bd E X).card + (bd E Y).card := by
  rw [← card_union_add_card_inter, ← card_union_add_card_inter (bd E X)]
  apply Nat.add_le_add <;> apply card_le_card <;> intro a ha <;>
    simp only [bd, mem_union, mem_inter, mem_filter] at * <;> tauto

lemma miss_mem (R : I → Finset V) (X : Finset V) (i : I) :
    i ∈ miss R X ↔ ∀ x ∈ X, x ∉ R i := by
  simp [miss, disjoint_left]

/-- Each reserved arc through the deleted vertex has its own color.
Extend to all colors using previously unassigned incident arcs. -/
lemma wire [Nonempty I] {T : Finset (V × V)} {L N : Finset V}
    (e : I ≃ (↥T ⊕ ↥L)) (h : L ⊆ N) (hc : Fintype.card I ≤ N.card) :
    ∃ col : V → I, (∀ i, ∃ x ∈ N, col x = i) ∧
      ∀ i l, e i = Sum.inr l → col l.val = i := by
  have ht := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at ht
  have hb : Fintype.card ↥T ≤ Fintype.card ↥(N \ L) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset h]
    omega
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hb
  let f : ↥T ⊕ ↥L → V := Sum.elim (fun t => (b t).val) Subtype.val
  have hf : Function.Injective f := by
    rintro (t|l) (u|m) he
    · exact congrArg Sum.inl (b.injective (Subtype.ext he))
    · exact ((mem_sdiff.mp (b t).property).2
        ((show (b t).val = m.val from he).symm ▸ m.property)).elim
    · exact ((mem_sdiff.mp (b u).property).2
        ((show l.val = (b u).val from he) ▸ l.property)).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have hn : ∀ z, f z ∈ N := by
    rintro (t|l)
    · exact (mem_sdiff.mp (b t).property).1
    · exact h l.property
  have he := Function.leftInverse_invFun (hf.comp e.injective)
  refine ⟨Function.invFun (f ∘ e),fun i => ⟨_,hn (e i),he i⟩,?_⟩
  intro i l hi
  have hh := he i
  simp only [Function.comp_apply,hi] at hh
  exact hh

variable [DecidableEq I]

/-- Every nonempty subset of the shore can still send one arc
for each color whose current root set it misses. -/
def safe (E : Finset (V × V)) (A : Finset V) (R : I → Finset V) :=
  ∀ X ⊆ A, X.Nonempty → (miss R X).card ≤ (bd E X).card

def tight (E : Finset (V × V)) (R : I → Finset V) (X : Finset V) :=
  (miss R X).card = (bd E X).card

variable {A : Finset V} {E : Finset (V × V)} {R : I → Finset V}

lemma uncross (h : safe E A R) {X Y : Finset V}
    (hx : X ⊆ A) (hy : Y ⊆ A) (ht : tight E R X) (hu : tight E R Y)
    (hne : (X ∩ Y).Nonempty) :
    tight E R (X ∩ Y) ∧ miss R (X ∩ Y) = miss R X ∪ miss R Y := by
  have sub : miss R X ∪ miss R Y ⊆ miss R (X ∩ Y) := by
    intro i hi
    rw [miss_mem]
    intro x hxy
    rcases mem_union.mp hi with hl | hr
    · exact (miss_mem _ _ _).mp hl x (mem_inter.mp hxy).1
    · exact (miss_mem _ _ _).mp hr x (mem_inter.mp hxy).2
  have he : miss R (X ∪ Y) = miss R X ∩ miss R Y := by
    ext i
    simp [miss, disjoint_union_left]
  have a := h (X ∩ Y) (inter_subset_left.trans hx) hne
  have b := h (X ∪ Y) (union_subset hx hy) (hne.mono (inter_subset_left.trans subset_union_left))
  rw [he] at b
  have c := card_union_add_card_inter (miss R X) (miss R Y)
  have d := bd_sub E X Y
  have e := card_le_card sub
  unfold tight at *
  exact ⟨by omega,(eq_of_subset_of_card_le sub (by omega)).symm⟩

set_option maxHeartbeats 800000 in
/-- Grow a prescribed color across an edge which crosses no tight
cut that already meets that color. -/
lemma grow (h : safe E A R) (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A)
    (i : I) (x : V) (hx : x ∈ A) (hx' : x ∉ R i) :
    ∃ e ∈ E, e.1 ∉ R i ∧ e.2 ∈ R i ∧
      safe (E.erase e) A (fun j => if j = i then insert e.1 (R j) else R j) := by
  have hn : A.Nonempty := ⟨x,hx⟩
  have hb : bd E A = ∅ := by
    ext e
    simp only [bd,mem_filter,notMem_empty,iff_false]
    exact fun he => he.2.2 (hE e he.1).2
  have hm := h A Subset.rfl hn
  rw [hb,card_empty] at hm
  have hma := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
  let C := A.powerset.filter fun X =>
    tight E R X ∧ i ∉ miss R X ∧ ∃ u ∈ X, u ∉ R i
  have hc : A ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    by unfold tight; simp only [hb,hma,card_empty], by simp [hma],x,hx,hx'⟩
  obtain ⟨X,hX,hmin⟩ := exists_min_image C Finset.card ⟨_,hc⟩
  obtain ⟨hXA,ht,hi,z,hz,hz'⟩ := mem_filter.mp hX
  have hsub := mem_powerset.mp hXA
  let Z := X \ R i
  have hzX : Z ⊆ X := sdiff_subset
  have hlt : miss R X ⊂ miss R Z := by
    refine ⟨fun j hj => (miss_mem _ _ _).mpr fun w hw =>
      (miss_mem _ _ _).mp hj w (hzX hw), fun h' => hi (h' ?_)⟩
    exact (miss_mem _ _ _).mpr fun w hw => (mem_sdiff.mp hw).2
  have hmore := lt_of_lt_of_le (card_lt_card hlt)
    (h Z (hzX.trans hsub) ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩⟩)
  rw [show (miss R X).card = _ from ht] at hmore
  obtain ⟨e,he,hout⟩ := exists_mem_notMem_of_card_lt_card hmore
  obtain ⟨heE,hu,hv⟩ := mem_filter.mp he
  obtain ⟨huX,hui⟩ := mem_sdiff.mp hu
  have hvX : e.2 ∈ X := by
    by_contra hh
    exact hout (mem_filter.mpr ⟨heE,huX,hh⟩)
  have hvi : e.2 ∈ R i := by
    by_contra hh
    exact hv (mem_sdiff.mpr ⟨hvX,hh⟩)
  refine ⟨e,heE,hui,hvi,?_⟩
  let R' := fun j => if j = i then insert e.1 (R j) else R j
  intro Y hy hne
  change (miss R' Y).card ≤ _
  have hyc := h Y hy hne
  have hs : miss R' Y ⊆ miss R Y := by
    intro j hj
    refine (miss_mem _ _ _).mpr fun w hw hw' => (miss_mem _ _ _).mp hj w hw ?_
    unfold R'
    split <;> simp [hw']
  have hcard := card_le_card hs
  have heq : bd (E.erase e) Y = (bd E Y).erase e := by
    ext a
    simp [bd,and_assoc]
  rw [heq]
  by_cases heY : e ∈ bd E Y
  · rw [card_erase_of_mem heY]
    by_cases hty : tight E R Y
    · obtain ⟨_,huY,hvY⟩ := mem_filter.mp heY
      have hiY : i ∈ miss R Y := by
        by_contra hnY
        obtain ⟨hit,hit'⟩ := uncross h hsub hy ht hty ⟨e.1,mem_inter.mpr ⟨huX,huY⟩⟩
        have hj : X ∩ Y ∈ C := mem_filter.mpr ⟨mem_powerset.mpr
          (inter_subset_left.trans hsub),hit,by rw [hit']; simp [hi,hnY],
          e.1,mem_inter.mpr ⟨huX,huY⟩,hui⟩
        exact (not_lt.mpr (hmin _ hj)) (card_lt_card
          ⟨inter_subset_left,fun f => hvY (mem_inter.mp (f hvX)).2⟩)
      have hsl : miss R' Y ⊂ miss R Y := by
        refine ⟨hs,fun hh => (miss_mem _ _ _).mp (hh hiY) e.1 huY ?_⟩
        simp [R']
      have := card_lt_card hsl
      omega
    · unfold tight at hty
      omega
  · rw [erase_eq_of_notMem heY]; exact hcard.trans hyc

lemma carry {α β : Type} {s : α → α → Prop} {t : β → β → Prop}
    (f : α → β) (h : ∀ a b, s a b → t (f a) (f b)) {x y : α}
    (hp : ReflTransGen s x y) : ReflTransGen t (f x) (f y) := by
  induction hp with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (h _ _ he)

/-- Rooted reachability packing. Recurse on the unused arcs,
then append the selected arc to paths ending at the new root. -/
lemma packing [Nonempty I] (h : safe E A R)
    (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A) :
    ∃ c : V → V → I, ∀ i : I, ∀ x ∈ A, ∃ y ∈ R i,
      ReflTransGen (fun u v => (u,v) ∈ E ∧ c u v = i) x y := by
  induction E using Finset.strongInductionOn generalizing R with
  | _ E ih =>
    by_cases hh : ∀ i : I, ∀ x ∈ A, x ∈ R i
    · exact ⟨fun _ _ => Classical.arbitrary I,fun i x hx => ⟨x,hh i x hx,.refl⟩⟩
    push Not at hh
    obtain ⟨i,x,hx,hx'⟩ := hh
    obtain ⟨e,he,_,hv,hnew⟩ := grow h hE i x hx hx'
    obtain ⟨c,hc⟩ := ih (E.erase e) (erase_ssubset he) hnew
      (fun p hp => hE p (mem_of_mem_erase hp))
    let d : V → V → I := fun a b => if (a,b) = e then i else c a b
    refine ⟨d,?_⟩
    intro j u hu
    obtain ⟨y,hy,hp⟩ := hc j u hu
    have path : ReflTransGen (fun a b => (a,b) ∈ E ∧ d a b = j) u y := by
      refine carry id ?_ hp
      intro a b hab
      obtain ⟨hne,hm⟩ := mem_erase.mp hab.1
      exact ⟨hm,by simpa [d,hne] using hab.2⟩
    by_cases hj : j = i
    · subst j
      simp only [if_true,mem_insert] at hy
      rcases hy with rfl | hy
      · exact ⟨e.2,hv,path.tail ⟨by simpa using he,by simp [d]⟩⟩
      · exact ⟨y,hy,path⟩
    · exact ⟨y,by simpa [hj] using hy,path⟩

def cost (E : Finset (V × V)) (L X : Finset V) :=
  (bd E X).card + (X ∩ L).card

lemma cost_sub (E : Finset (V × V)) (L X Y : Finset V) :
    cost E L (X ∪ Y) + cost E L (X ∩ Y) ≤ cost E L X + cost E L Y := by
  have a := card_union_add_card_inter (X ∩ L) (Y ∩ L)
  rw [show X ∩ L ∪ Y ∩ L = (X ∪ Y) ∩ L by ext; simp; tauto,
      show X ∩ L ∩ (Y ∩ L) = X ∩ Y ∩ L by ext; simp] at a
  have b := bd_sub E X Y
  unfold cost
  omega

def inside (E : Finset (V × V)) (A : Finset V) :=
  E.filter fun e => e.1 ∈ A ∧ e.2 ∈ A

def port {T : Finset (V × V)} {L : Finset V} (e : I ≃ (↥T ⊕ ↥L)) (i : I) : V :=
  Sum.elim (fun a => a.val.1) (fun a => a.val) (e i)

set_option maxHeartbeats 900000 in
lemma rooted [Nonempty I] (A L : Finset V) (E : Finset (V × V))
    (e : I ≃ (↥(bd E A) ⊕ ↥L))
    (ok : ∀ X ⊆ A, X.Nonempty → Fintype.card I ≤ cost E L X) :
    ∃ c : V → V → I, ∀ i : I, ∀ x ∈ A,
      ReflTransGen (fun u v => (u,v) ∈ inside E A ∧ c u v = i) x (port e i) := by
  let R := fun i => ({port e i} : Finset V)
  have hs : safe (inside E A) A R := by
    intro X hx hn
    let T := (bd E A).filter fun p => p.1 ∈ X
    have cut : bd E X ⊆ bd (inside E A) X ∪ T := by
      intro a ha
      obtain ⟨he,hu,hv⟩ := mem_filter.mp ha
      by_cases hv' : a.2 ∈ A
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,hx hu,hv'⟩,hu,hv⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,hx hu,hv'⟩,hu⟩)
    have b := (card_le_card cut).trans (card_union_le _ _)
    have a := ok X hx hn
    unfold cost at a
    let f : I → (V × V) ⊕ V := fun i =>
      Sum.map (fun a => a.val) (fun a => a.val) (e i)
    have hle : (miss R X).card ≤ ((bd E A \ T).disjSum (L \ X)).card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro i hi
        have hmi : port e i ∉ X := fun hm =>
          (miss_mem R X i).mp hi _ hm (mem_singleton_self _)
        unfold f
        unfold port at hmi
        cases he : e i with
        | inl p =>
          rw [he] at hmi
          exact inl_mem_disjSum.mpr (mem_sdiff.mpr ⟨p.property,
            fun h => hmi (mem_filter.mp h).2⟩)
        | inr x =>
          rw [he] at hmi
          exact inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨x.property,hmi⟩)
      · intro i _ j _ hij
        apply e.injective
        unfold f at hij
        cases hi : e i <;> cases hj : e j <;> simp only [hi,hj,Sum.map_inl,Sum.map_inr,
          Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Subtype.val_inj] at hij ⊢ <;> assumption
    rw [card_disjSum, card_sdiff_of_subset (show T ⊆ bd E A from filter_subset _ _)] at hle
    have hl := card_sdiff_add_card_inter L X
    rw [inter_comm L X] at hl
    have he := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at he
    have ht : T.card ≤ (bd E A).card := card_le_card (filter_subset _ _)
    omega
  obtain ⟨c,hc⟩ := packing hs (fun _ h => (mem_filter.mp h).2)
  refine ⟨c,fun i x hx => ?_⟩
  obtain ⟨y,hy,hp⟩ := hc i x hx
  rw [show y = port e i from mem_singleton.mp hy] at hp
  exact hp

variable [Fintype V]

def edges (G : Digraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2

lemma bd_eq (G : Digraph V) [DecidableRel G.Adj] (X : Finset V) :
    bd (edges G) X = ((X ×ˢ Xᶜ).filter fun p => G.Adj p.1 p.2) := by
  ext e
  simp [bd,edges,and_assoc,and_comm]

lemma overlap (G : Digraph V) [DecidableRel G.Adj] (ht : IsTournament G)
    {k : ℕ} (lo : ∀ x, k ≤ (univ.filter (G.Adj x)).card)
    {X Y : Finset V} (hx : X.Nonempty) (hy : Y.Nonempty)
    (bx : (bd (edges G) X).card < k) (by' : (bd (edges G) Y).card < k) :
    (X ∩ Y).Nonempty := by
  rw [bd_eq] at bx by'
  have a := shore G ht lo X hx bx
  have b := shore G ht lo Y hy by'
  by_contra h
  have hd : Disjoint X Y := disjoint_left.mpr fun x h1 h2 => h ⟨x,mem_inter.mpr ⟨h1,h2⟩⟩
  have hu := score_sum G ht (X ∪ Y)
  rw [sum_union hd, card_union_of_disjoint hd] at hu
  have m := Nat.mul_le_mul a b
  nlinarith [score_sum G ht X, score_sum G ht Y]

set_option maxHeartbeats 900000 in
/-- Thin the arcs going through the deleted vertex, preserving
all cut inequalities on one shore. Each essential arc belongs to
a tight set, and those tight sets can be united. -/
lemma trim_exits (G : Digraph V) [DecidableRel G.Adj] (ht : IsTournament G)
    {k : ℕ} (lo : ∀ x, k ≤ (univ.filter (G.Adj x)).card)
    (A N : Finset V) (ha : A.Nonempty) (bad : (bd (edges G) A).card < k)
    (minc : ∀ X ⊆ A, X.Nonempty → (bd (edges G) A).card ≤ (bd (edges G) X).card)
    (ok : ∀ X ⊆ A, X.Nonempty → k ≤ cost (edges G) N X) :
    ∃ L ⊆ A ∩ N, (bd (edges G) A).card + L.card = k ∧
      ∀ X ⊆ A, X.Nonempty → k ≤ cost (edges G) L X := by
  let F := (A ∩ N).powerset.filter fun L =>
    ∀ X ⊆ A, X.Nonempty → k ≤ cost (edges G) L X
  have hf : A ∩ N ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩
    intro X hX hne
    unfold cost
    rw [← inter_assoc,inter_eq_left.mpr hX]
    exact ok X hX hne
  obtain ⟨L,hL,hmin⟩ := exists_min_image F Finset.card ⟨_,hf⟩
  obtain ⟨hs,hgood⟩ := mem_filter.mp hL
  have hsub := mem_powerset.mp hs
  have hin : L ⊆ A := hsub.trans inter_subset_left
  have hlow := hgood A Subset.rfl ha
  unfold cost at hlow
  rw [inter_eq_right.mpr hin] at hlow
  have crucial (x : V) (hx : x ∈ L) :
      ∃ X ⊆ A, x ∈ X ∧ cost (edges G) L X = k := by
    have hn : L.erase x ∉ F :=
      fun he => (not_lt.mpr (hmin _ he)) (card_erase_lt_of_mem hx)
    have he := mt (fun ho => show L.erase x ∈ F from mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),ho⟩) hn
    push Not at he
    obtain ⟨X,hX,hne,hbad⟩ := he
    have hb := hgood X hX hne
    unfold cost at hbad hb
    rw [show X ∩ L.erase x = (X ∩ L).erase x by ext; simp; tauto] at hbad
    by_cases hm : x ∈ X
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hm,hx⟩)] at hbad
      exact ⟨X,hX,hm,by unfold cost; omega⟩
    · rw [erase_eq_of_notMem (show x ∉ X ∩ L by simp [hm])] at hbad
      omega
  have hn : L.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨Z,hZ,hxz,hz⟩ := crucial x hx
  let T := A.powerset.filter fun X => x ∈ X ∧ cost (edges G) L X = k
  obtain ⟨X,hX,hm⟩ := exists_max_image T Finset.card
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr hZ,hxz,hz⟩⟩
  obtain ⟨hXA,hxX,htX⟩ := mem_filter.mp hX
  have sub := mem_powerset.mp hXA
  have small (Y : Finset V) (y : V) (hyl : y ∈ L) (hy : y ∈ Y)
      (hyc : cost (edges G) L Y = k) : (bd (edges G) Y).card < k := by
    have hp : 0 < (Y ∩ L).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hyl⟩⟩
    unfold cost at hyc
    omega
  have hall : L ⊆ X := by
    intro y hy
    obtain ⟨Y,hY,hyY,htY⟩ := crucial y hy
    have hi := overlap G ht lo ⟨x,hxX⟩ ⟨y,hyY⟩
      (small X x hx hxX htX) (small Y y hy hyY htY)
    have h1 := hgood (X ∩ Y) (inter_subset_left.trans sub) hi
    have h2 := hgood (X ∪ Y) (union_subset sub hY) ⟨x,mem_union_left _ hxX⟩
    have h3 := cost_sub (edges G) L X Y
    have hu : X ∪ Y ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub hY),
      mem_union_left _ hxX,by omega⟩
    have he := eq_of_subset_of_card_le subset_union_left (hm _ hu)
    rw [he]
    exact mem_union_right _ hyY
  have bound := minc X sub ⟨x,hxX⟩
  unfold cost at htX
  rw [inter_eq_right.mpr hall] at htX
  exact ⟨L,hsub,by omega,hgood⟩

/-- At least k vertices on each side avoid every forward cut arc.
Label these vertices surjectively and add their labels modulo k. -/
lemma back {k : ℕ} [NeZero k] (G : Digraph V) [DecidableRel G.Adj] (ht : IsTournament G)
    (A : Finset V) (ha : 2*k+1 ≤ A.card) (hb : 2*k+1 ≤ (Aᶜ : Finset V).card)
    (hc : (bd (edges G) A).card < k) :
    ∃ c : V → V → Fin k, ∀ i,
      (∀ x ∈ A, ∃ y ∈ Aᶜ, G.Adj y x ∧ c y x = i) ∧
      (∀ y ∈ Aᶜ, ∃ x ∈ A, G.Adj y x ∧ c y x = i) := by
  let T := bd (edges G) A
  have pick (X : Finset V) (hX : 2*k+1 ≤ X.card) (g : V × V → V) :
      ∃ f : V → Fin k, ∀ i, ∃ x ∈ X, x ∉ T.image g ∧ f x = i := by
    have hs : Fintype.card (Fin k) ≤ Fintype.card ↥(X \ T.image g) := by
      rw [Fintype.card_fin,Fintype.card_coe]
      have h₁ := card_le_card (show X ∩ T.image g ⊆ T.image g from inter_subset_right)
      have h₂ := card_image_le (s := T) (f := g)
      have h₃ := card_sdiff_add_card_inter X (T.image g)
      change T.card < k at hc
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
    let u := fun i => (e i).val
    have hu : Function.Injective u := fun _ _ he => e.injective (Subtype.ext he)
    refine ⟨Function.invFun u,fun i => ?_⟩
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (e i).property
    exact ⟨_,h1,h2,Function.leftInverse_invFun hu i⟩
  obtain ⟨f,hf⟩ := pick A ha Prod.fst
  obtain ⟨g,hg⟩ := pick Aᶜ hb Prod.snd
  have key (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ Aᶜ) (h : ¬ G.Adj y x) :
      (x,y) ∈ T := by
    have hne : x ≠ y := fun he => (mem_compl.mp hy) (he ▸ hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(ht.2 x y hne).mpr h⟩,hx,mem_compl.mp hy⟩
  refine ⟨fun y x => g y + f x,fun i => ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,hny,hgy⟩ := hg (i - f x)
    exact ⟨y,hy,Classical.byContradiction fun h => hny (mem_image_of_mem Prod.snd (key x hx y hy h)),
      by dsimp; rw [hgy,sub_add_cancel]⟩
  · intro y hy
    obtain ⟨x,hx,hnx,hfx⟩ := hf (i - g y)
    exact ⟨x,hx,Classical.byContradiction fun h => hnx (mem_image_of_mem Prod.fst (key x hx y hy h)),
      by dsimp; rw [hfx,add_comm,sub_add_cancel]⟩

abbrev rev (D : Digraph V) : Digraph V := ⟨fun x y => D.Adj y x⟩
abbrev dropV (D : Digraph V) (v : V) : Digraph {x : V // x ≠ v} :=
  ⟨fun x y => D.Adj x.val y.val⟩

variable {W : Type} [Fintype W] [DecidableEq W]

def feeds (D : Digraph W) [DecidableRel D.Adj] (v : W) : Finset {x : W // x ≠ v} :=
  univ.filter fun x => D.Adj x.val v

lemma lift_cost (D : Digraph W) [DecidableRel D.Adj] {k : ℕ} (hs : IsKArcStrong D k)
    (v : W) (X : Finset {x : W // x ≠ v}) (hne : X.Nonempty) :
    k ≤ cost (edges (dropV D v)) (feeds D v) X := by
  let U := {x : W // x ≠ v}
  let S : Finset W := X.image Subtype.val
  have nv : v ∉ S := by
    intro h
    obtain ⟨x,_,hx⟩ := mem_image.mp h
    exact x.property hx
  have h := strong_iff_cut.mp hs S (hne.image _) (fun he => nv (by rw [he]; simp))
  let F : U × U → W × W := fun p => (p.1.val,p.2.val)
  let J : U → W × W := fun x => (x.val,v)
  let B := bd (edges (dropV D v)) X
  let L := X ∩ feeds D v
  have sub : ((S ×ˢ Sᶜ).filter fun p => D.Adj p.1 p.2) ⊆ B.image F ∪ L.image J := by
    rintro ⟨x,y⟩ he
    obtain ⟨hp,ha⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (show x ∈ S from h1)
    by_cases hv : y = v
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨u,mem_inter.mpr
        ⟨hu,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,rfl⟩)
    · let w : U := ⟨y,hv⟩
      have hw : w ∉ X := fun hm => (mem_compl.mp h2) (mem_image.mpr ⟨w,hm,rfl⟩)
      exact mem_union_left _ (mem_image.mpr ⟨(u,w),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hu,hw⟩,rfl⟩)
  exact h.trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)))

lemma feed_count (D : Digraph W) [DecidableRel D.Adj] {k : ℕ}
    (ht : IsTournament D) (hs : IsKArcStrong D k) (v w : W) (hne : v ≠ w) :
    k ≤ (feeds D v).card := by
  have h := degree_lower (rev D) (reverse_strong D hs) v w hne
  have sub : univ.filter ((rev D).Adj v) ⊆ (feeds D v).image Subtype.val := by
    intro x hx
    have ha : D.Adj x v := (mem_filter.mp hx).2
    have hv : x ≠ v := fun he => ht.1 v (he ▸ ha)
    exact mem_image.mpr ⟨⟨x,hv⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  exact h.trans ((card_le_card sub).trans card_image_le)

lemma flip_bd (G : Digraph V) [DecidableRel G.Adj] (A : Finset V) :
    (bd (edges (rev G)) Aᶜ).card = (bd (edges G) A).card := by
  rw [bd_eq,bd_eq]
  exact reverse_boundary G A

def flipPort (G : Digraph V) [DecidableRel G.Adj] (A : Finset V) :
    ↥(bd (edges G) A) ≃ ↥(bd (edges (rev G)) Aᶜ) where
  toFun p := ⟨(p.val.2,p.val.1),by
    obtain ⟨he,hx,hy⟩ := mem_filter.mp p.property
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,
      mem_compl.mpr hy,fun hn => mem_compl.mp hn hx⟩⟩
  invFun p := ⟨(p.val.2,p.val.1),by
    obtain ⟨he,hx,hy⟩ := mem_filter.mp p.property
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,
      Classical.byContradiction (fun hn => hy (mem_compl.mpr hn)),mem_compl.mp hx⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma backwards {α β : Type} {s : α → α → Prop} {t : β → β → Prop}
    (f : α → β) (h : ∀ a b, s a b → t (f b) (f a)) {x y : α}
    (hp : ReflTransGen s x y) : ReflTransGen t (f y) (f x) := by
  induction hp with
  | refl => exact .refl
  | tail _ he ih => exact ih.head (h _ _ he)

lemma connect (s : W → W → Prop) (v : W) (a b : {x : W // x ≠ v})
    (A : Finset {x : W // x ≠ v})
    (left : ∀ x ∈ A, ReflTransGen s x.val a.val)
    (right : ∀ x ∈ Aᶜ, ReflTransGen s b.val x.val)
    (into : ∀ x ∈ A, ∃ y ∈ Aᶜ, s y.val x.val)
    (out : ∀ y ∈ Aᶜ, ∃ x ∈ A, s y.val x.val)
    (bridge : ReflTransGen s a.val b.val)
    (vin : ∃ x : {x : W // x ≠ v}, s x.val v)
    (vout : ∃ x : {x : W // x ≠ v}, s v x.val) :
    ∀ x y, ReflTransGen s x y := by
  have toA (x : {x : W // x ≠ v}) : ReflTransGen s x.val a.val := by
    by_cases h : x ∈ A
    · exact left x h
    obtain ⟨u,hu,he⟩ := out x (mem_compl.mpr h)
    exact (left u hu).head he
  have fromB (x : {x : W // x ≠ v}) : ReflTransGen s b.val x.val := by
    by_cases h : x ∈ A
    · obtain ⟨u,hu,he⟩ := into x h
      exact (right u hu).tail he
    exact right x (mem_compl.mpr h)
  intro x y
  have hx : ReflTransGen s x a.val := by
    by_cases h : x = v
    · subst x
      obtain ⟨u,hu⟩ := vout
      exact (toA u).head hu
    exact toA ⟨x,h⟩
  have hy : ReflTransGen s b.val y := by
    by_cases h : y = v
    · subst y
      obtain ⟨u,hu⟩ := vin
      exact (fromB u).tail hu
    exact fromB ⟨y,h⟩
  exact (hx.trans bridge).trans hy

set_option maxHeartbeats 2000000 in
lemma assemble (D : Digraph W) [DecidableRel D.Adj] (v : W) {k : ℕ} [NeZero k]
    (A L M : Finset {x : W // x ≠ v})
    (ha : 2*k+1 ≤ A.card) (hb : 2*k+1 ≤ (Aᶜ : Finset _).card)
    (ht : IsTournament (dropV D v))
    (bad : (bd (edges (dropV D v)) A).card < k)
    (hl : L ⊆ feeds D v) (hm : M ⊆ feeds (rev D) v)
    (nl : k ≤ (feeds D v).card) (nm : k ≤ (feeds (rev D) v).card)
    (cl : (bd (edges (dropV D v)) A).card + L.card = k) (cm : L.card = M.card)
    (ql : ∀ X ⊆ A, X.Nonempty → k ≤ cost (edges (dropV D v)) L X)
    (qm : ∀ X ⊆ Aᶜ, X.Nonempty → k ≤ cost (edges (rev (dropV D v))) M X) :
    ∃ col : W → W → Fin k, ∀ i : Fin k,
      IsStrong ({Adj := fun u w => D.Adj u w ∧ col u w = i} : Digraph W) := by
  let U := {x : W // x ≠ v}
  let G := dropV D v
  let T := bd (edges G) A
  let e : Fin k ≃ (↥T ⊕ ↥L) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    exact cl.symm)
  let f : ↥L ≃ ↥M := Fintype.equivOfCardEq (by simpa using cm)
  let d := e.trans (Equiv.sumCongr (flipPort G A) f)
  obtain ⟨ca,pa⟩ := rooted A L (edges G) e (by rw [Fintype.card_fin]; exact ql)
  obtain ⟨cb,pb⟩ := rooted Aᶜ M (edges (rev G)) d (by rw [Fintype.card_fin]; exact qm)
  obtain ⟨clv,hclv,fl⟩ := wire e hl (by simpa using nl)
  obtain ⟨cvm,hcvm,fm⟩ := wire d hm (by simpa using nm)
  obtain ⟨cr,hcr⟩ := back G ht A ha hb bad
  let c : U → U → Fin k := fun x y =>
    if x ∈ A then
      if y ∈ A then ca x y
      else if h : (x,y) ∈ T then e.symm (Sum.inl ⟨(x,y),h⟩) else 0
    else if y ∈ A then cr x y else cb y x
  let col : W → W → Fin k := fun x y =>
    if hx : x ≠ v then
      if hy : y ≠ v then c ⟨x,hx⟩ ⟨y,hy⟩ else clv ⟨x,hx⟩
    else if hy : y ≠ v then cvm ⟨y,hy⟩ else 0
  have eqc (x y : U) : col x.val y.val = c x y := by
    simp [col,x.property,y.property]
  have eql (x : U) : col x.val v = clv x := by simp [col,x.property]
  have eqm (x : U) : col v x.val = cvm x := by simp [col,x.property]
  refine ⟨col,?_⟩
  intro i
  let s := fun x y => D.Adj x y ∧ col x y = i
  have be (x y : U) (hx : x ∈ A) (hy : y ∈ Aᶜ)
      (h : G.Adj y x ∧ cr y x = i) : s y.val x.val :=
    ⟨h.1,by rw [eqc]; simp [c,mem_compl.mp hy,hx,h.2]⟩
  apply connect s v (port e i) (port d i) A
  · intro x hx
    refine carry Subtype.val ?_ (pa i x hx)
    intro y z hyz
    obtain ⟨h1,h2⟩ := hyz
    obtain ⟨he,hy,hz⟩ := mem_filter.mp h1
    exact ⟨(mem_filter.mp he).2, by rw [eqc]; simp [c,hy,hz,h2]⟩
  · intro y hy
    refine backwards Subtype.val ?_ (pb i y hy)
    intro x z hxz
    obtain ⟨h1,h2⟩ := hxz
    obtain ⟨he,hx,hz⟩ := mem_filter.mp h1
    exact ⟨(mem_filter.mp he).2, by rw [eqc]; simp [c,mem_compl.mp hx,mem_compl.mp hz,h2]⟩
  · intro x hx
    obtain ⟨y,hy,h⟩ := (hcr i).1 x hx
    exact ⟨y,hy,be x y hx hy h⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := (hcr i).2 y hy
    exact ⟨x,hx,be x y hx hy h⟩
  · cases hi : e i with
    | inl p =>
      have hd : d i = Sum.inl (flipPort G A p) := by simp [d,hi]
      have h1 : port e i = p.val.1 := by simp [port,hi]
      have h2 : port d i = p.val.2 := by simp [port,hd,flipPort]
      rw [h1,h2]
      apply ReflTransGen.single
      obtain ⟨he,hx,hy⟩ := mem_filter.mp p.property
      refine ⟨(mem_filter.mp he).2,?_⟩
      rw [eqc]
      have hp : (p.val.1,p.val.2) ∈ T := p.property
      simp only [c, if_pos hx, if_neg hy, dif_pos hp]
      exact e.symm_apply_eq.mpr hi.symm
    | inr l =>
      have hd : d i = Sum.inr (f l) := by simp [d,hi]
      have h1 : port e i = l.val := by simp [port,hi]
      have h2 : port d i = (f l).val := by simp [port,hd]
      rw [h1,h2]
      have hv : s l.val.val v :=
        ⟨(mem_filter.mp (hl l.property)).2,(eql _).trans (fl i l hi)⟩
      exact (ReflTransGen.single hv).tail
        ⟨(mem_filter.mp (hm (f l).property)).2,(eqm _).trans (fm i _ hd)⟩
  · obtain ⟨u,hu,hue⟩ := hclv i
    exact ⟨u,(mem_filter.mp hu).2,(eql _).trans hue⟩
  · obtain ⟨u,hu,hue⟩ := hcvm i
    exact ⟨u,(mem_filter.mp hu).2,(eqm _).trans hue⟩

set_option maxHeartbeats 2000000 in
/-- One deletion preserving semidegree and destroying arc connectivity suffices. -/
theorem deletion (D : Digraph W) [DecidableRel D.Adj] (r : ℕ)
    (hr : 1 ≤ r) (ht : IsTournament D) (hs : IsKArcStrong D r) (v : W)
    (lo : ∀ x, r ≤ (univ.filter ((dropV D v).Adj x)).card ∧
      r ≤ (univ.filter (fun y => (dropV D v).Adj y x)).card)
    (bad : ¬ IsKArcStrong (dropV D v) r) :
    ∃ col : W → W → Fin r, ∀ i : Fin r,
      IsStrong ({Adj := fun u w => D.Adj u w ∧ col u w = i} : Digraph W) := by
  let _ : NeZero r := ⟨by omega⟩
  let U := {x : W // x ≠ v}
  let G := dropV D v
  have tg : IsTournament G :=
    ⟨fun x => ht.1 x.val, fun x y h => ht.2 x.val y.val (fun e => h (Subtype.ext e))⟩
  obtain ⟨A,ha,hb,hbad,_,hmin⟩ := deficient G tg lo bad
  have tr : IsTournament (rev G) := ⟨tg.1,fun x y h => tg.2 y x h.symm⟩
  have tn : IsTournament (rev D) := ⟨ht.1,fun x y h => ht.2 y x h.symm⟩
  have ha' : A.Nonempty := card_pos.mp (by omega)
  have hb' : (Aᶜ : Finset U).Nonempty := card_pos.mp (by omega)
  have hcA : (bd (edges G) A).card < r := by rw [bd_eq]; exact hbad
  have hcB : (bd (edges (rev G)) Aᶜ).card < r := by rw [flip_bd]; exact hcA
  have lower (X : Finset U) (hX : X.Nonempty) (hcX : (Xᶜ : Finset U).Nonempty) :
      (bd (edges G) A).card ≤ (bd (edges G) X).card := by
    rw [bd_eq,bd_eq]
    apply hmin X hX
    obtain ⟨x,hx⟩ := hcX
    exact fun e => mem_compl.mp hx (by rw [e]; exact mem_univ _)
  have minA : ∀ X ⊆ A, X.Nonempty → (bd (edges G) A).card ≤ (bd (edges G) X).card :=
    fun X hX hne => lower X hne (hb'.mono (compl_le_compl hX))
  have minB : ∀ X ⊆ Aᶜ, X.Nonempty →
      (bd (edges (rev G)) Aᶜ).card ≤ (bd (edges (rev G)) X).card := by
    intro X hX hne
    have hX' : (Xᶜ : Finset U).Nonempty := ha'.mono (by
      intro x hx
      exact mem_compl.mpr fun h => mem_compl.mp (hX h) hx)
    have he := flip_bd G Xᶜ
    rw [compl_compl] at he
    rw [flip_bd,he]
    exact lower _ hX' (by rwa [compl_compl])
  have hs' := reverse_strong D hs
  obtain ⟨L,hL,cl,ql⟩ := trim_exits G tg (k := r) (fun x => (lo x).1)
    A (feeds D v) ha' hcA minA (fun X _ hne => lift_cost D hs v X hne)
  obtain ⟨M,hM,cm,qm⟩ := trim_exits (rev G) tr (k := r) (fun x => (lo x).2)
    Aᶜ (feeds (rev D) v) hb' hcB minB (fun X _ hne => lift_cost (rev D) hs' v X hne)
  rw [flip_bd] at cm
  obtain ⟨u,_⟩ := ha'
  exact assemble D v A L M ha hb tg hcA (hL.trans inter_subset_right)
    (hM.trans inter_subset_right) (feed_count D ht hs v u.val u.property.symm)
    (feed_count (rev D) tn hs' v u.val u.property.symm) cl (by omega) ql qm

/-- Consequently a vertex-critical counterexample has quadratic order.
Use the coverage estimate from the parent reduction in both directions. -/
theorem critical_bound (D : Digraph W) [DecidableRel D.Adj] (r : ℕ)
    (hr : 1 ≤ r) (ht : IsTournament D) (hs : IsKArcStrong D r)
    (hc : ∀ v, ¬ IsKArcStrong (dropV D v) r)
    (bad : ¬ ∃ col : W → W → Fin r, ∀ i : Fin r,
      IsStrong ({Adj := fun u w => D.Adj u w ∧ col u w = i} : Digraph W)) :
    Fintype.card W ≤ (r+1)*(r+2) := by
  let P (G : Digraph W) [DecidableRel G.Adj] (v : W) :=
    ∃ u, (univ.filter (G.Adj u)).card = r ∧ (u = v ∨ G.Adj u v)
  have sub : univ ⊆ univ.filter (P D) ∪ univ.filter (P (rev D)) := by
    intro v hv
    by_cases h1 : P D v
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h1⟩)
    by_cases h2 : P (rev D) v
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,h2⟩)
    exact (bad (deletion D r hr ht hs v (fun x =>
      ⟨survives D hs v h1 x,survives (rev D) (reverse_strong D hs) v h2 x⟩) (hc v))).elim
  have tr : IsTournament (rev D) := ⟨ht.1,fun x y h => ht.2 y x h.symm⟩
  have a := coverage D ht r (P D) (fun _ h => h)
  have b := coverage (rev D) tr r (P (rev D)) (fun _ h => h)
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at c
  omega

end ShorePacking
open ShorePacking

theorem OMA.solution : OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2_H2_R1.H2 := by
  intro W _ _ D _ r hr ht hs _ hc hw
  obtain ⟨v,lo,_⟩ := hw
  exact deletion D r hr ht hs v lo (hc v)
