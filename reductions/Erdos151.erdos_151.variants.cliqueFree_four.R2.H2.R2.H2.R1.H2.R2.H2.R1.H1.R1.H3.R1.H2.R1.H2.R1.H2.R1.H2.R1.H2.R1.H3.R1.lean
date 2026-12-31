import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400528
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/dfb33eb27e2e5d092456589328d0e41b4f6b6b87
-- Source: https://arxiv.org/abs/2608.18769
-- Source: https://doi.org/10.2307/2316101
-- Source: https://lefttosolve.com/r/175742
-- Source: https://lefttosolve.com/r/175772
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404567

/-!
# Erdős 151, K₄-free case. The pure triangle branch through H(n) = 33

Put k = H(n). The two residual steps concern k = 34 at orders 247 to 259
and k ≥ 35 with explicit order and independence bounds. All other
hypotheses of the parent are retained.

The Ramsey construction in @liwenbo92's #400528 and @huurou's earlier
work suggests using five labels. We take two copies of the 25-vertex
Grünbaum graph and a third block. Each label is distinct on each closed
neighbourhood. A new joint count of occupied and full fibres saves one
in the independence bound. With three identical blocks, witness225 gives
R(3,31) ≥ 226. The matrix bits are indexed by m*x+y, starting at zero.
For the 25-vertex block, vertex 5i+j is the word ij. Centres ii see the
four ij with j ≠ i. Two noncentres ij and ab are adjacent when ijab
extends to an even permutation of 01234.

On the transversal side, extend the exchange and cut in receipts 175742
and 175772. For k up to 32 the eleven-round bound suffices. For 33,
grow a triangle-free set by one point and count the edges which can
no longer be included. Summing over the next point cancels the sums
of squared marked degrees. The resulting potential excludes the last
possibilities. The proof uses the local link inequality from the parent
and adapts finite counting identities from @jasperg619, PR #404567.
The parent and prior work also credit @Brian-Otten for link estimates.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open SimpleGraph Finset
open scoped Classical
/-
The branching test follows the independence check used by @huurou
and by @liwenbo92 in #400528. A selected head forbids its neighbours.
Descending fuel makes an early stop conservative, using the list length.
-/
lemma enum_bound (edge : ℕ → ℕ → Bool) (m k : ℕ)
    (ok : Nat.rec (motive := fun _ => List ℕ → ℕ → Bool)
        (fun xs t => Nat.blt xs.length t)
        (fun _ prev xs t => List.casesOn xs (Nat.blt 0 t) fun a ys =>
          Nat.blt (ys.length + 1) t ||
            (Nat.blt 0 t && prev ys t && prev (ys.filter fun b => !(edge a b)) (t-1)))
        m (List.range m) k = true)
    (S : Finset ℕ) (inside : ∀ x ∈ S, x < m)
    (apart : ∀ x ∈ S, ∀ y ∈ S, edge x y = false) :
    S.card < k := by
  let go : ℕ → List ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => List ℕ → ℕ → Bool)
        (fun xs t => Nat.blt xs.length t)
        (fun _ prev xs t => List.casesOn xs (Nat.blt 0 t) fun a ys =>
          Nat.blt (ys.length + 1) t ||
            (Nat.blt 0 t && prev ys t && prev (ys.filter fun b => !(edge a b)) (t-1)))
  change go m (List.range m) k = true at ok
  let sel : ℕ → Bool := fun i => decide (i ∈ S)
  have hi (a b : ℕ) (ha : sel a = true) (hb : sel b = true) : edge a b = false :=
    apart a (of_decide_eq_true ha) b (of_decide_eq_true hb)
  have bound : ∀ r xs t, go r xs t = true → (xs.filter sel).length < t := by
    intro r
    induction r with
    | zero =>
      intro xs t hc
      change Nat.blt xs.length t = true at hc
      exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (Nat.blt_eq.mp hc)
    | succ r ih =>
      intro xs t hc
      cases xs with
      | nil =>
        change Nat.blt 0 t = true at hc
        exact Nat.blt_eq.mp hc
      | cons a xs =>
        change (Nat.blt (xs.length+1) t ||
          (Nat.blt 0 t && go r xs t && go r (xs.filter fun b => !(edge a b)) (t-1))) = true at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hc
        rcases hc with hc | ⟨⟨hk, hs⟩, ht⟩
        · exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hc
        cases ha : sel a with
        | false =>
          simpa only [List.filter_cons, ha, Bool.false_eq_true, if_false] using ih xs t hs
        | true =>
          have hh : (xs.filter fun b => !(edge a b)).filter sel = xs.filter sel := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro b _
            cases hb : sel b with
            | false => rfl
            | true => simp only [hi a b ha hb, Bool.not_false, Bool.and_self]
          have hb := ih _ _ ht
          rw [hh] at hb
          simp only [List.filter_cons, ha, if_true, List.length_cons]
          omega
  have all : S = ((List.range m).filter sel).toFinset := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,sel,decide_eq_true_eq]
    exact ⟨fun h => ⟨inside i h,h⟩, And.right⟩
  rw [all]
  exact lt_of_le_of_lt (List.toFinset_card_le _) (bound m _ k ok)

/-
An extra independent point for each absent label converts the
five-label bound to a second ordinary independence check. Bits in
row-major order describe the adjacency of the unaugmented block.
-/
set_option maxHeartbeats 1000000 in
lemma certified_block (m k mask : ℕ)
    (h : let edge : ℕ → ℕ → Bool := fun x y =>
      bif Nat.blt x m then
        bif Nat.blt y m then Nat.testBit mask (m*x+y)
        else Nat.beq y (m + x%5)
      else Nat.blt y m && Nat.beq x (m + y%5)
    let go := Nat.rec (motive := fun _ => List ℕ → ℕ → Bool)
        (fun xs t => Nat.blt xs.length t)
        (fun _ prev xs t => List.casesOn xs (Nat.blt 0 t) fun a ys =>
          Nat.blt (ys.length + 1) t ||
            (Nat.blt 0 t && prev ys t && prev (ys.filter fun b => !(edge a b)) (t-1)))
    (∀ a b : Fin m, edge a.val b.val = true →
       edge b.val a.val = true ∧ a.val%5 ≠ b.val%5 ∧
       ∀ c : Fin m, edge a.val c.val = true →
         (b.val%5 = c.val%5 → b = c) ∧ edge b.val c.val = false) ∧
    go m (List.range m) (k+1) = true ∧
    go (m+5) (List.range (m+5)) (k+2) = true) :
    ∃ (G : SimpleGraph (Fin m)) (l : (Fin m) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Fin m), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ k ∧ S.card + 5 ≤ k + 1 + (S.image l).card) := by
  let edge : ℕ → ℕ → Bool := fun x y =>
      bif Nat.blt x m then
        bif Nat.blt y m then Nat.testBit mask (m*x+y)
        else Nat.beq y (m + x%5)
      else Nat.blt y m && Nat.beq x (m + y%5)
  let l (x : Fin m) : Fin 5 := ⟨x.val%5, Nat.mod_lt _ (by decide)⟩
  have diag (x y : Fin m) (a : edge x.val y.val = true) : l x ≠ l y :=
    fun he => (h.1 x y a).2.1 (congrArg Fin.val he)
  let G : SimpleGraph (Fin m) := {
    Adj x y := edge x.val y.val = true
    symm := ⟨fun x y ha => (h.1 x y ha).1⟩
    loopless := ⟨fun x ha => diag x x ha rfl⟩ }
  refine ⟨G,l,?_,?_⟩
  · intro x y he
    refine ⟨diag _ _ he, ?_⟩
    intro z hz
    have q := (h.1 x y he).2.2 z hz
    exact ⟨fun e => q.1 (congrArg Fin.val e), fun a => Bool.noConfusion (q.2.symm.trans a)⟩
  intro S ind
  let U := S.image Fin.val
  let L := S.image l
  let P := Lᶜ.image (fun j : Fin 5 => m+j.val)
  have ucard : U.card = S.card := card_image_of_injective _ Fin.val_injective
  have pcard : P.card = 5 - L.card := by
    have inj : Function.Injective (fun j : Fin 5 => m+j.val) :=
      fun i j h => Fin.ext (Nat.add_left_cancel h)
    dsimp only [P]
    rw [card_image_of_injective _ inj,card_compl,Fintype.card_fin]
  have sub : ∀ x ∈ U, x < m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.isLt
  have high (x) (hx : x ∈ P) : m ≤ x ∧ x < m+5 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    omega
  have skip (x) (hx : x ∈ U) (y) (hy : y ∈ P) : y ≠ m+x%5 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    intro e
    have eq : l i = j := Fin.ext (Nat.add_left_cancel e.symm)
    exact (mem_compl.mp hj) (mem_image.mpr ⟨i,hi,eq⟩)

  have hi : ∀ x ∈ U, ∀ y ∈ U, edge x y = false := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact Bool.eq_false_iff.mpr (ind i hi j hj)
  have ord := enum_bound edge m (k+1) h.2.1 U sub hi
  have dj : Disjoint U P :=
    disjoint_left.mpr fun x hx hy => (not_le_of_gt (sub x hx)) (high x hy).1
  have both : (U ∪ P).card < k+2 := by
    apply enum_bound edge (m+5) (k+2) h.2.2
    · intro x hx
      rcases mem_union.mp hx with q | q
      · have := sub x q
        omega
      · exact (high x q).2
    · have below (x) (hx : x ∈ U) : Nat.blt x m = true := Nat.blt_eq.mpr (sub x hx)
      have above (x) (hx : x ∈ P) : Nat.blt x m = false :=
        Bool.eq_false_iff.mpr (fun e => Nat.not_lt.mpr (high x hx).1 (Nat.blt_eq.mp e))
      have none (x) (hx : x ∈ U) (y) (hy : y ∈ P) : Nat.beq y (m+x%5) = false :=
        Bool.eq_false_iff.mpr (fun e => skip x hx y hy (Nat.eq_of_beq_eq_true e))
      intro x hx y hy
      rcases mem_union.mp hx with p | p <;> rcases mem_union.mp hy with q | q
      · exact hi x p y q
      · simp [edge,below x p,above y q,none x p y q]
      · simp [edge,above x p,below y q,none y q x p]
      · simp [edge,above x p,above y q]
  rw [card_union_of_disjoint dj,ucard,pcard] at both
  change S.card ≤ k ∧ S.card + 5 ≤ k + 1 + L.card
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma block15 : ∃ (G : SimpleGraph (Fin 15)) (l : (Fin 15) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Fin 15), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ 6 ∧ S.card + 5 ≤ 6 + 1 + (S.image l).card) := by
  apply certified_block 15 6 5068385500091358818885084312940829647181895527839875068772185286784
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma block20 : ∃ (G : SimpleGraph (Fin 20)) (l : (Fin 20) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Fin 20), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ 7 ∧ S.card + 5 ≤ 7 + 1 + (S.image l).card) := by
  apply certified_block 20 7 585041003639494371694421029669040041640227200987085261150585903821123202130181747625451529492494566914058408559406022800
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma block25 : ∃ (G : SimpleGraph (Fin 25)) (l : (Fin 25) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Fin 25), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ 8 ∧ S.card + 5 ≤ 8 + 1 + (S.image l).card) := by
  apply certified_block 25 8 65266238632339905760127937763872610243504356523120957910076344438855869375802489955064926090028052521811615802117241485881571681222552013876232806294351147812632987384443217263866696171550
  decide +kernel

lemma labels_sum {X Y : Type} (P : SimpleGraph X) (Q : SimpleGraph Y)
    (l : X → Fin 5) (r : Y → Fin 5)
    (hp : (∀ a b, P.Adj a b → l a ≠ l b ∧
       ∀ c, P.Adj a c → (l b = l c → b = c) ∧ ¬ P.Adj b c))
    (hq : (∀ a b, Q.Adj a b → r a ≠ r b ∧
       ∀ c, Q.Adj a c → (r b = r c → b = c) ∧ ¬ Q.Adj b c)) :
    (∀ a b, (P ⊕g Q).Adj a b → (Sum.elim l r) a ≠ (Sum.elim l r) b ∧
       ∀ c, (P ⊕g Q).Adj a c → ((Sum.elim l r) b = (Sum.elim l r) c → b = c) ∧ ¬ (P ⊕g Q).Adj b c) := by
  rintro (a|a) (b|b) h
  · have e := hp a b (sum_adj_inl.mp h)
    refine ⟨e.1, ?_⟩
    rintro (c|c) f
    · have t := e.2 c (sum_adj_inl.mp f)
      exact ⟨fun eq => congrArg Sum.inl (t.1 eq), fun g => t.2 (sum_adj_inl.mp g)⟩
    · simp at f
  · simp at h
  · simp at h
  · have e := hq a b (sum_adj_inr.mp h)
    refine ⟨e.1, ?_⟩
    rintro (c|c) f
    · simp at f
    · have t := e.2 c (sum_adj_inr.mp f)
      exact ⟨fun eq => congrArg Sum.inr (t.1 eq), fun g => t.2 (sum_adj_inr.mp g)⟩

-- Full fibres use private labels. Only the ones in this part may
-- contribute a label to its support.
lemma part_bound {X Y : Type} {k : ℕ} (S F : Finset X) (s p : Finset Y)
    (f : Y → X) (L : X → Fin 5) (u : Y → Fin 5)
    (sub : F ⊆ S) (excl : ∀ x ∈ F, ∀ y ∈ S, L x = L y → x = y)
    (lab : ∀ y, L (f y) = u y)
    (hs : ∀ y ∈ s, f y ∈ S) (hf : ∀ y, f y ∈ F → y ∈ p)
    (prof : s.card ≤ k ∧ s.card + 5 ≤ k + 1 + (s.image u).card) :
    s.card ≤ k ∧ s.card + F.card ≤ k + 1 + p.card := by
  have same : (F.image L).card = F.card :=
    card_image_of_injOn (fun x hx y hy => excl x hx y (sub hy))
  have hsub : F.image L ∩ s.image u ⊆ p.image u := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    obtain ⟨x,hx,hxz⟩ := mem_image.mp hx
    obtain ⟨y,hy,hyz⟩ := mem_image.mp hy
    have eq : x = f y := excl x hx (f y) (hs y hy) (by rw [lab,hxz,hyz])
    exact mem_image.mpr ⟨y,hf y (eq ▸ hx),hyz⟩
  have c := card_union_add_card_inter (F.image L) (s.image u)
  have b := (card_le_card hsub).trans card_image_le
  have a := card_le_univ (F.image L ∪ s.image u)
  rw [Fintype.card_fin] at a
  omega

lemma triple_bound {X Y : Type} {k : ℕ} (P : SimpleGraph X) (Q : SimpleGraph Y)
    (l : X → Fin 5) (r : Y → Fin 5)
    (hp : (∀ S : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) →
       S.card ≤ 8 ∧ S.card + 5 ≤ 8 + 1 + (S.image l).card))
    (hq : (∀ S : Finset (Y), (∀ x ∈ S, ∀ y ∈ S, ¬ Q.Adj x y) →
       S.card ≤ k ∧ S.card + 5 ≤ k + 1 + (S.image r).card)) :
    (∀ S F : Finset ((X ⊕ X) ⊕ Y), (∀ x ∈ S, ∀ y ∈ S, ¬ ((P ⊕g P) ⊕g Q).Adj x y) → F ⊆ S →
       (∀ x ∈ F, ∀ y ∈ S, (Sum.elim (Sum.elim l l) r) x = (Sum.elim (Sum.elim l l) r) y → x = y) →
       S.card + F.card ≤ 17 + k) := by
  intro S F ind sub excl
  have a := part_bound S F S.toLeft.toLeft F.toLeft.toLeft
    (fun x => Sum.inl (Sum.inl x)) _ l sub excl (fun _ => rfl)
    (fun _ h => mem_toLeft.mp (mem_toLeft.mp h))
    (fun _ h => mem_toLeft.mpr (mem_toLeft.mpr h))
    (hp _ fun _ hx _ hy h => ind _ (mem_toLeft.mp (mem_toLeft.mp hx)) _
      (mem_toLeft.mp (mem_toLeft.mp hy)) (sum_adj_inl.mpr (sum_adj_inl.mpr h)))
  have b := part_bound S F S.toLeft.toRight F.toLeft.toRight
    (fun x => Sum.inl (Sum.inr x)) _ l sub excl (fun _ => rfl)
    (fun _ h => mem_toLeft.mp (mem_toRight.mp h))
    (fun _ h => mem_toRight.mpr (mem_toLeft.mpr h))
    (hp _ fun _ hx _ hy h => ind _ (mem_toLeft.mp (mem_toRight.mp hx)) _
      (mem_toLeft.mp (mem_toRight.mp hy)) (sum_adj_inl.mpr (sum_adj_inr.mpr h)))
  have c := part_bound S F S.toRight F.toRight Sum.inr _ r sub excl (fun _ => rfl)
    (fun _ h => mem_toRight.mp h) (fun _ h => mem_toRight.mpr h)
    (hq _ fun _ hx _ hy h => ind _ (mem_toRight.mp hx) _
      (mem_toRight.mp hy) (sum_adj_inr.mpr h))
  have d := card_toLeft_add_card_toRight (u := S)
  have e := card_toLeft_add_card_toRight (u := S.toLeft)
  have f := card_toLeft_add_card_toRight (u := F)
  have g := card_toLeft_add_card_toRight (u := F.toLeft)
  omega

-- The restriction argument below follows @liwenbo92, PR #400528.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400528
lemma transfer_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (α : ℕ)
    (hα : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ α)
    {n : ℕ} (hn : n ≤ Fintype.card V) : Erdos151.H n ≤ α := by
  let e1 : Fin n ↪ Fin (Fintype.card V) := Fin.castLEEmb hn
  let e2 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let emb : Fin n ↪ V := e1.trans e2.toEmbedding
  let F : SimpleGraph (Fin n) := G.comap emb
  have hF : F.CliqueFree 3 := by
    intro s hs
    apply hG (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun G' _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hI⟩ := hk F hF
    have hi : G.IsIndepSet ((s.map emb : Finset V) : Set V) := by
      intro x hx y hy hne hab
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hI.isIndepSet hu hv (fun h => hne (congrArg emb h)) hab
    simpa [hI.card_eq] using hα (s.map emb) hi


-- The three-sheet construction follows @huurou and @liwenbo92.
-- Within each label, a base order orients the cyclic matchings.
set_option maxHeartbeats 1200000 in
lemma lift_triangle {X : Type} (P : SimpleGraph X) (l : X → Fin 5)
    (rank : X → ℕ)
    (good : (∀ a b, P.Adj a b → l a ≠ l b ∧
       ∀ c, P.Adj a c → (l b = l c → b = c) ∧ ¬ P.Adj b c))
    (R : SimpleGraph (X × Fin 3))
    (adj : ∀ x y, R.Adj x y ↔ P.Adj x.1 y.1 ∨
        l x.1 = l y.1 ∧
          (rank x.1 < rank y.1 ∧ y.2.val = (x.2.val+1)%3 ∨
           rank y.1 < rank x.1 ∧ x.2.val = (y.2.val+1)%3)) :
    R.CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨x, y, z, hxyne, hxzne, hyzne, rfl⟩ := card_eq_three.mp ht.2
  have hxy := (adj x y).mp (ht.1 (by simp) (by simp) hxyne)
  have hxz := (adj x z).mp (ht.1 (by simp) (by simp) hxzne)
  have hyz := (adj y z).mp (ht.1 (by simp) (by simp) hyzne)
  rcases hxy with a | a <;> rcases hxz with b | b <;> rcases hyz with c | c
  · exact ((good _ _ a).2 _ b).2 c
  · have eq := congrArg rank (((good _ _ a).2 _ b).1 c.1)
    rcases c.2 with h | h <;> omega
  · have eq := congrArg rank (((good _ _ a.symm).2 _ c).1 b.1)
    rcases b.2 with h | h <;> omega
  · exact (good _ _ a).1 (b.1.trans c.1.symm)
  · have eq := congrArg rank (((good _ _ b.symm).2 _ c.symm).1 a.1)
    rcases a.2 with h | h <;> omega
  · exact (good _ _ b).1 (a.1.trans c.1)
  · exact (good _ _ c).1 (a.1.symm.trans b.1)
  · rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;>
      rcases c.2 with hc | hc <;> omega

-- Adapted from the fibre count in #400528. The profile controls the
-- support and the full fibres jointly, saving one in the final bound.
set_option maxHeartbeats 1200000 in
lemma lift_weight {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (P : SimpleGraph X) (l : X → Fin 5)
    (rank : X → ℕ) (inj : Function.Injective rank)
    (prof : (∀ S F : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) → F ⊆ S →
       (∀ x ∈ F, ∀ y ∈ S, l x = l y → x = y) →
       S.card + F.card ≤ k))
    (R : SimpleGraph (X × Fin 3))
    (adj : ∀ x y, R.Adj x y ↔ P.Adj x.1 y.1 ∨
        l x.1 = l y.1 ∧
          (rank x.1 < rank y.1 ∧ y.2.val = (x.2.val+1)%3 ∨
           rank y.1 < rank x.1 ∧ x.2.val = (y.2.val+1)%3))
    (I : Finset (X × Fin 3)) (hi : R.IsIndepSet (I : Set (X × Fin 3))) :
    I.card ≤ k + 5 := by
  let T (a : X) := univ.filter fun j : Fin 3 => (a,j) ∈ I
  have inn {a : X} {j : Fin 3} : j ∈ T a ↔ (a,j) ∈ I := by simp [T]
  let succ : Fin 3 → Fin 3 := fun j => ⟨(j.val+1)%3, Nat.mod_lt _ (by decide)⟩
  have si : Function.Injective succ := by
    intro a b h
    have he : (a.val+1)%3 = (b.val+1)%3 := congrArg Fin.val h
    apply Fin.ext
    omega
  have ord {a b : X} (hlt : rank a < rank b) (eq : l a = l b) :
      (T a).card + (T b).card ≤ 3 := by
    have hd : Disjoint ((T a).image succ) (T b) := by
      apply Finset.disjoint_left.mpr
      intro j hj hb
      obtain ⟨i,ha,rfl⟩ := mem_image.mp hj
      have ne : (a,i) ≠ (b,succ i) :=
        fun e => (ne_of_lt hlt) (congrArg rank (congrArg Prod.fst e))
      exact hi (inn.mp ha) (inn.mp hb) ne
        ((adj _ _).mpr (Or.inr ⟨eq, Or.inl ⟨hlt,rfl⟩⟩))
    have bd := card_le_univ ((T a).image succ ∪ T b)
    rw [card_union_of_disjoint hd,card_image_of_injective _ si,Fintype.card_fin] at bd
    exact bd
  have pair {a b : X} (ne : a ≠ b) (eq : l a = l b) :
      (T a).card + (T b).card ≤ 3 := by
    rcases lt_or_gt_of_ne (inj.ne ne) with h | h
    · exact ord h eq
    · rw [Nat.add_comm]
      exact ord h eq.symm
  let S := univ.filter (fun a => 0 < (T a).card)
  let D := univ.filter (fun a => 2 ≤ (T a).card)
  let F := univ.filter (fun a => 3 ≤ (T a).card)
  have count : I.card ≤ S.card + D.card + F.card := by
    have hI : (univ.filter fun z => z ∈ I) = I := by ext; simp
    have e : I.card = ∑ a, (T a).card := by
      calc
        _ = (univ.filter fun z => z ∈ I).card := congrArg card hI.symm
        _ = _ := by rw [card_filter,Fintype.sum_prod_type]; simp only [T,card_filter]
    dsimp only [S,D,F]
    rw [e,card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    have lim := card_le_univ (T a)
    rw [Fintype.card_fin] at lim
    split_ifs <;> omega
  have d : D.card ≤ 5 := by
    have uniq : Set.InjOn l (D : Set X) := by
      intro x hx y hy eq
      by_contra ne
      have e := pair ne eq
      have a : 2 ≤ (T x).card := (mem_filter.mp hx).2
      have b : 2 ≤ (T y).card := (mem_filter.mp hy).2
      omega
    have dd := card_le_univ (D.image l)
    rw [card_image_of_injOn uniq,Fintype.card_fin] at dd
    exact dd
  have ind : ∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y := by
    intro x hx y hy h
    obtain ⟨a,ha⟩ := card_pos.mp (mem_filter.mp hx).2
    obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp hy).2
    have ne : (x,a) ≠ (y,b) := fun e => h.ne (congrArg Prod.fst e)
    exact hi (inn.mp ha) (inn.mp hb) ne ((adj _ _).mpr (Or.inl h))
  have sub : F ⊆ S := by
    intro x hx
    have a := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have ex : ∀ x ∈ F, ∀ y ∈ S, l x = l y → x = y := by
    intro x hx y hy eq
    by_contra ne
    have e := pair ne eq
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    omega
  have w := prof S F ind sub ex
  omega

lemma lift_H {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (P : SimpleGraph X) (l : X → Fin 5)
    (good : (∀ a b, P.Adj a b → l a ≠ l b ∧
       ∀ c, P.Adj a c → (l b = l c → b = c) ∧ ¬ P.Adj b c))
    (prof : (∀ S F : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) → F ⊆ S →
       (∀ x ∈ F, ∀ y ∈ S, l x = l y → x = y) →
       S.card + F.card ≤ k))
    {n : ℕ} (hn : n ≤ Fintype.card X * 3) : Erdos151.H n ≤ k + 5 := by
  let rank (a : X) := (Fintype.equivFin X a).val
  have inj : Function.Injective rank :=
    Fin.val_injective.comp (Fintype.equivFin X).injective
  let R : SimpleGraph (X × Fin 3) := {
    Adj x y := P.Adj x.1 y.1 ∨
        l x.1 = l y.1 ∧
          (rank x.1 < rank y.1 ∧ y.2.val = (x.2.val+1)%3 ∨
           rank y.1 < rank x.1 ∧ x.2.val = (y.2.val+1)%3)
    symm := ⟨by
      intro x y h
      rcases h with h | ⟨e,g⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨e.symm,g.symm⟩⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨_,⟨h,_⟩|⟨h,_⟩⟩
      · exact h.ne rfl
      · exact (lt_irrefl _) h
      · exact (lt_irrefl _) h⟩ }
  apply transfer_bound R (lift_triangle P l rank good R (fun _ _ => Iff.rfl))
    (k+5) (lift_weight P l rank inj prof R (fun _ _ => Iff.rfl))
  simpa only [Fintype.card_prod,Fintype.card_fin] using hn

lemma three_blocks {X : Type} [Fintype X] {k n : ℕ}
    (block : ∃ (G : SimpleGraph (X)) (l : (X) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ k ∧ S.card + 5 ≤ k + 1 + (S.image l).card))
    (hn : n ≤ (50+Fintype.card X)*3) : Erdos151.H n ≤ 22 + k := by
  obtain ⟨P,l,good,prof⟩ := block25
  obtain ⟨Q,r,good',prof'⟩ := block
  have u := labels_sum P P l l good good
  have v := labels_sum _ Q _ r u good'
  have w := triple_bound P Q l r prof prof'
  rw [show 22 + k = 17 + k + 5 by omega]
  apply lift_H _ _ v w
  simp only [Fintype.card_sum,Fintype.card_fin]
  exact hn

/-- The 225-vertex construction gives the Ramsey bound R(3,31) ≥ 226. -/
theorem witness225 : Erdos151.H 225 ≤ 30 :=
  three_blocks block25 (by simp)

lemma append_block {X Y : Type} {k t : ℕ}
    (left : ∃ (G : SimpleGraph (X)) (l : (X) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ k ∧ S.card + 5 ≤ k + 1 + (S.image l).card))
    (right : ∃ (G : SimpleGraph (Y)) (l : (Y) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Y), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ t)) :
    ∃ (G : SimpleGraph (X ⊕ Y)) (l : (X ⊕ Y) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (X ⊕ Y), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ (k+t) ∧ S.card + 5 ≤ (k+t) + 1 + (S.image l).card) := by
  obtain ⟨P,l,g,b⟩ := left
  obtain ⟨Q,r,h,d⟩ := right
  refine ⟨P ⊕g Q, Sum.elim l r, labels_sum P Q l r g h, ?_⟩
  intro S ind
  have a := b S.toLeft fun _ hx _ hy H =>
    ind _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy) (sum_adj_inl.mpr H)
  have c := d S.toRight fun _ hx _ hy H =>
    ind _ (mem_toRight.mp hx) _ (mem_toRight.mp hy) (sum_adj_inr.mpr H)
  have m : S.toLeft.image l ⊆ S.image (Sum.elim l r) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨Sum.inl y, mem_toLeft.mp hy,rfl⟩
  have y := card_le_card m
  have z := card_toLeft_add_card_toRight (u := S)
  omega

lemma ordinary_block {X : Type} {k : ℕ} (h : ∃ (G : SimpleGraph (X)) (l : (X) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ k ∧ S.card + 5 ≤ k + 1 + (S.image l).card)) :
    ∃ (G : SimpleGraph (X)) (l : (X) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ k) := by
  obtain ⟨P,l,g,b⟩ := h
  exact ⟨P,l,g,fun s hs => (b s hs).1⟩

set_option maxHeartbeats 1000000 in
lemma short2 : ∃ (G : SimpleGraph (Fin 2)) (l : (Fin 2) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Fin 2), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ 1) := by
  let P : SimpleGraph (Fin 2) := {
    Adj x y := Nat.testBit 6 (2*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let l (x : Fin 2) : Fin 5 := ⟨x.val,by omega⟩
  refine ⟨P,l,?_,?_⟩
  · dsimp [P,l]
    decide +kernel
  · intro S h
    have e : (S.image Fin.val).card < 2 := by
      apply enum_bound (fun x y => Nat.testBit 6 (2*x+y)) 2 2
      · decide +kernel
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact i.isLt
      · intro x hx y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact Bool.eq_false_iff.mpr (h i hi j hj)
    rw [card_image_of_injective _ Fin.val_injective] at e
    omega

set_option maxHeartbeats 1000000 in
lemma short5 : ∃ (G : SimpleGraph (Fin 5)) (l : (Fin 5) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Fin 5), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ 2) := by
  let P : SimpleGraph (Fin 5) := {
    Adj x y := Nat.testBit 10102962 (5*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let l (x : Fin 5) : Fin 5 := ⟨x.val,by omega⟩
  refine ⟨P,l,?_,?_⟩
  · dsimp [P,l]
    decide +kernel
  · intro S h
    have e : (S.image Fin.val).card < 3 := by
      apply enum_bound (fun x y => Nat.testBit 10102962 (5*x+y)) 5 3
      · decide +kernel
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact i.isLt
      · intro x hx y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact Bool.eq_false_iff.mpr (h i hi j hj)
    rw [card_image_of_injective _ Fin.val_injective] at e
    omega

-- Keep the option to add disjoint small blocks before lifting.
set_option maxHeartbeats 1600000 in
lemma grow {X : Type} [Fintype X] {k n : ℕ}
    (b : ∃ (G : SimpleGraph (X)) (l : (X) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (X), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
       S.card ≤ k ∧ S.card + 5 ≤ k + 1 + (S.image l).card))
    (q s u v : ℕ)
    (hn : n ≤ (50 + Fintype.card X)*3 + 75*q + 60*s + 15*u + 6*v) :
    Erdos151.H n ≤ 22 + k + 8*q + 7*s + 2*u + v := by
  induction v generalizing X k with
  | succ v ih =>
    have c := ih (append_block b short2) (by
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega)
    omega
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
    induction u generalizing X k with
    | succ u ih =>
      have c := ih (append_block b short5) (by
        simp only [Fintype.card_sum,Fintype.card_fin]
        omega)
      omega
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
      induction s generalizing X k with
      | succ s ih =>
        have c := ih (append_block b (ordinary_block block20)) (by
          simp only [Fintype.card_sum,Fintype.card_fin]
          omega)
        omega
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
        induction q generalizing X k with
        | succ q ih =>
          have c := ih (append_block b (ordinary_block block25)) (by
            simp only [Fintype.card_sum,Fintype.card_fin]
            omega)
          omega
        | zero =>
          simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
          exact three_blocks b hn

theorem order_cut {k n : ℕ} (hk : k ≤ Erdos151.H n)
    (q s u v : ℕ) (lt : 30 + 8*q + 7*s + 2*u + v < k) :
    225 + 75*q + 60*s + 15*u + 6*v < n := by
  by_contra! h
  have g := grow block25 (n := n) q s u v (by
    rw [Fintype.card_fin]
    exact h)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1.H2.R1.H1.R1.lean#L334-L400 (via LTS Wiki)
private lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
    (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    2 * (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card ^ 2 := by
  let d : Fin m → ℕ := fun a => (N.filter (G.Adj a)).card
  let E : ℕ := ∑ a ∈ N, d a
  by_cases hE0 : E = 0
  · simp only [E, d] at hE0 ⊢; omega
  have hpair : ∀ a ∈ N, ∀ b ∈ N.filter (G.Adj a), d a + d b ≤ N.card := by
    intro a ha b hb
    have hbN := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2
    have hdisj : Disjoint (N.filter (G.Adj a)) (N.filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact h3 a ha b hbN c (mem_filter.mp hca).1 ⟨hab, (mem_filter.mp hca).2, (mem_filter.mp hcb).2⟩
    have hunion : N.filter (G.Adj a) ∪ N.filter (G.Adj b) ⊆ N :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc d a + d b
        = (N.filter (G.Adj a) ∪ N.filter (G.Adj b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ N.card := Finset.card_le_card hunion
  have hsum_pair : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) ≤ E * N.card := by
    calc ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b)
        ≤ ∑ a ∈ N, ∑ _b ∈ N.filter (G.Adj a), N.card :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a ha b hb
      _ = ∑ a ∈ N, d a * N.card := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_const, smul_eq_mul]
      _ = E * N.card := by rw [← Finset.sum_mul]
  have hsum_eq : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) = 2 * ∑ a ∈ N, d a ^ 2 := by
    have h1 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d a = ∑ a ∈ N, d a ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, sq]
    have h2 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d b = ∑ a ∈ N, d a ^ 2 := by
      trans (∑ a ∈ N, ∑ b ∈ N, if G.Adj a b then d b else 0)
      · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have hsym : (∑ a ∈ N, if G.Adj a b then d b else 0) =
            ∑ a ∈ N.filter (G.Adj b), d b := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, h']
        rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, two_mul]
  have hcs : E ^ 2 ≤ N.card * ∑ a ∈ N, d a ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 =
        2 * (N.card : ℤ) * (∑ a ∈ N, (d a : ℤ) ^ 2) - 2 * (∑ a ∈ N, (d a : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    have hle : (∑ a ∈ N, (d a : ℤ)) ^ 2 ≤ (N.card : ℤ) * ∑ a ∈ N, (d a : ℤ) ^ 2 := by linarith
    exact_mod_cast hle
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos


-- The elementary R(3,s+1) recursion on a neighbourhood.
lemma small_link {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ)
    (N : Finset (Fin n)) (tri : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (cap : ∀ J ⊆ N, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ s) :
    2*N.card ≤ s*(s+3) ∧ (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card*s := by
  have bound (v) (hv : v ∈ N) : (N.filter (G.Adj v)).card ≤ s := by
    apply cap _ (filter_subset _ _)
    intro x hx y hy adj
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact tri v hv x a y c ⟨b,d,adj⟩
  refine ⟨?_, by simpa only [sum_const,smul_eq_mul] using sum_le_sum bound⟩
  clear bound
  induction s generalizing N with
  | zero =>
    by_cases h : N.Nonempty
    · obtain ⟨x,hx⟩ := h
      have c := cap {x} (singleton_subset_iff.mpr hx) (by simp)
      simp at c
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ s ih =>
    rcases N.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · simp
    let D := N.filter (G.Adj v)
    let B := (N.erase v) \ D
    have sub : B ⊆ N := sdiff_subset.trans (erase_subset _ _)
    have outside (x) (hx : x ∈ B) : x ≠ v ∧ ¬ G.Adj v x := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact ⟨(mem_erase.mp a).1, fun h => b (mem_filter.mpr ⟨sub hx,h⟩)⟩
    have a : D.card ≤ s+1 := by
      apply cap _ (filter_subset _ _)
      intro x hx y hy adj
      obtain ⟨p,q⟩ := mem_filter.mp hx
      obtain ⟨r,t⟩ := mem_filter.mp hy
      exact tri v hv x p y r ⟨q,t,adj⟩
    have b : 2*B.card ≤ s*(s+3) := by
      refine ih B (fun _ hx _ hy _ hz => tri _ (sub hx) _ (sub hy) _ (sub hz)) ?_
      intro J hj ind
      have f := cap (insert v J) (insert_subset hv (hj.trans sub)) (by
        intro x hx y hy e
        rcases mem_insert.mp hx with rfl | p <;> rcases mem_insert.mp hy with rfl | q
        · exact e.ne rfl
        · exact (outside _ (hj q)).2 e
        · exact (outside _ (hj p)).2 e.symm
        · exact ind _ p _ q e)
      have hvj : v ∉ J := fun j => (outside v (hj j)).1 rfl
      rw [card_insert_of_notMem hvj] at f
      omega
    have inc : D ⊆ N.erase v := by
      intro x hx
      obtain ⟨p,q⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨q.ne.symm,p⟩
    have c : B.card + D.card = (N.erase v).card := card_sdiff_add_card_eq_card inc
    have e := card_erase_add_one hv
    nlinarith only [a,b,c,e]

-- Work with ordered edge counts. A linear potential of slope 52 uses
-- the six small allowances below, then 564 for every further step.
set_option maxHeartbeats 1200000 in
lemma step_cost (s h t g : ℕ)
    (low : 2*(h+t) ≤ (s+1)*(s+1+3)) (lim : g ≤ (h+t)*(s+1))
    (budget : g + 3*h + t ≤ 224) (man : 2*g ≤ h^2+t^2) :
    let b := fun s : ℕ =>
    if s = 0 then 0 else if s = 1 then 150 else if s = 2 then 422
    else if s = 3 then 808 else if s = 4 then 1254 else if s = 5 then 1744
    else 564*s - 1088
    52*(h+1)+g + b s ≤ 2*(h*h) + b (s+1) := by
  have base : 52*(h+1) ≤ 2*(h*h) + 390 := by nlinarith [sq_nonneg ((h:ℤ) - 13)]
  intro b
  by_cases small : s ≤ 5
  · dsimp only [b]
    interval_cases s
    · norm_num at low lim ⊢
      have f : h ≤ 2 := by omega
      interval_cases h <;> omega
    · norm_num at low lim ⊢
      have f : h ≤ 5 := by omega
      interval_cases h <;> omega
    · norm_num at low lim ⊢
      have f : h ≤ 9 := by omega
      interval_cases h <;> omega
    all_goals (norm_num at low lim ⊢; omega)
  have bnd : 52*(h+1) + g ≤ 2*(h*h) + 564 := by
    by_cases big : 12 ≤ t
    · rcases le_or_gt h 12 with f | f
      · nlinarith [show 0 ≤ ((h:ℤ) - 12)^2 from sq_nonneg _]
      · have hh : 13 ≤ h := f
        have prod : 2*(h*h) + 312 ≥ 49*h := by
          nlinarith [show (0:ℤ) ≤ ((h:ℤ)-12)*((h:ℤ)-13) by
            apply mul_nonneg <;> omega]
        omega
    · have sq : t^2 ≤ 121 := by nlinarith
      nlinarith [show 0 ≤ (3*(h:ℤ)-52)^2 from sq_nonneg _]
  have carry : b s + 564 = b (s+1) := by
    unfold b
    simp only [if_neg (show s ≠ 0 by omega), if_neg (show s ≠ 1 by omega),
      if_neg (show s ≠ 2 by omega), if_neg (show s ≠ 3 by omega),
      if_neg (show s ≠ 4 by omega), if_neg (show s ≠ 5 by omega),
      if_neg (show s+1 ≠ 0 by omega), if_neg (show s+1 ≠ 1 by omega),
      if_neg (show s+1 ≠ 2 by omega), if_neg (show s+1 ≠ 3 by omega),
      if_neg (show s+1 ≠ 4 by omega), if_neg (show s+1 ≠ 5 by omega)]
    omega
  omega

-- Start with an independent I. As the anchor A grows we charge only
-- edges which already close a triangle with a vertex of A.
set_option maxHeartbeats 6500000 in
theorem marked_budget {n : ℕ} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (link : ∀ v, (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 224)
    (tiny : ∀ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) → S.card ≤ 32)
    (I : Finset (Fin n)) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (small : I.card ≤ 15) :
    52*(n-I.card) + 1088 ≤
      (∑ u ∈ I, ∑ y ∈ univ.filter (G.Adj u), ((univ.filter (G.Adj u)).filter (G.Adj y)).card)
        + 564*(32-I.card) := by
  let nb (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := S.filter (G.Adj v)
  let deg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := (nb G S v).card
  let cnt (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) := ∑ x ∈ S, deg G S x

  let Apart (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

  let NoTri (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

  let marked (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : SimpleGraph (Fin n) := {
    Adj x y := G.Adj x y ∧ ∃ u ∈ I, G.Adj u x ∧ G.Adj u y
    symm := ⟨by
      rintro x y ⟨h,u,hu,hx,hy⟩
      exact ⟨h.symm,u,hu,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }

  have get_nb (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n)
      (hy : y ∈ nb H S x) : y ∈ S ∧ H.Adj x y := Finset.mem_filter.mp hy
  have cost_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) (x : (Fin n)) :
      deg G (A ∪ B) x = deg G A x + deg G B x := by
    unfold deg nb
    rw [filter_union, card_union_of_disjoint]
    exact h.mono (filter_subset _ _) (filter_subset _ _)

  have cut_symm (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
      (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
    simp only [deg, nb, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    exact if_congr (G.adj_comm x y) rfl rfl

  have count_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) :
      cnt G (A ∪ B) = cnt G A + cnt G B + 2 * (∑ x ∈ A, deg G B x) := by
    unfold cnt
    rw [sum_union h]
    simp only [cost_join G h, sum_add_distrib]
    rw [cut_symm G B A]
    omega


  have put_nb (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n)
      (hy : y ∈ S) (e : F.Adj x y) : y ∈ nb F S x := mem_filter.mpr ⟨hy,e⟩
  have nb_sub (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
      nb F S x ⊆ S := filter_subset _ _

  have mono {P Q : SimpleGraph (Fin n)} (e : P ≤ Q) {A B : Finset (Fin n)} (h : A ⊆ B) :
      cnt P A ≤ cnt Q B := by
    refine le_trans (b := ∑ x ∈ A, deg Q B x) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
    intro x _
    apply card_le_card
    intro y hy
    obtain ⟨a,b⟩ := get_nb P A x y hy
    exact mem_filter.mpr ⟨h a,e b⟩

  have split (M : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (h : H ⊆ S) :
      cnt M (S \ H) + 2*(∑ x ∈ H, deg M S x) = cnt M S + cnt M H := by
    have dj : Disjoint H (S \ H) := disjoint_sdiff_self_right
    have eq : H ∪ (S \ H) = S := union_sdiff_of_subset h
    have c := count_join M dj
    rw [eq] at c
    have m : (∑ x ∈ H, deg M S x) = cnt M H + ∑ x ∈ H, deg M (S \ H) x := by
      unfold cnt
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [← cost_join M dj,eq]
    omega
  have squares (M : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
      (∑ v ∈ S, ∑ x ∈ nb M S v, deg M S x) =
      ∑ x ∈ S, deg M S x * deg M S x := by
    unfold nb
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have eq (v) : (if M.Adj v x then deg M S x else 0) =
        (if M.Adj x v then deg M S x else 0) := if_congr (M.adj_comm v x) rfl rfl
    simp_rw [eq]
    rw [← sum_filter,sum_const,smul_eq_mul]

  have mono_tri {D E : Finset (Fin n)} (sub : D ⊆ E) (h : NoTri G E) : NoTri G D :=
    fun _ x _ y _ z => h _ (sub x) _ (sub y) _ (sub z)
  have safe {A J : Finset (Fin n)} (h : NoTri G A) (extend : ∀ x ∈ J, NoTri G (insert x A))
      (indep : Apart G J) : NoTri G (A ∪ J) := by
    rintro x hx y hy z hz ⟨a,b,c⟩
    rcases mem_union.mp hx with p | p <;>
      rcases mem_union.mp hy with q | q <;> rcases mem_union.mp hz with r | r
    · exact h x p y q z r ⟨a,b,c⟩
    · exact extend z r _ (mem_insert_of_mem p) _ (mem_insert_of_mem q)
        _ (mem_insert_self _ _) ⟨a,b,c⟩
    · exact extend y q _ (mem_insert_of_mem p) _ (mem_insert_self _ _)
        _ (mem_insert_of_mem r) ⟨a,b,c⟩
    · exact indep _ q _ r c
    · exact extend x p _ (mem_insert_self _ _) _ (mem_insert_of_mem q)
        _ (mem_insert_of_mem r) ⟨a,b,c⟩
    · exact indep _ p _ r b
    · exact indep _ p _ q a
    · exact indep _ p _ q a

  have add_free {A : Finset (Fin n)} {x : Fin n} (free : NoTri G A)
      (hn : ∀ u ∈ A, ∀ v ∈ A, ¬ (G.Adj x u ∧ G.Adj x v ∧ G.Adj u v)) :
      NoTri G (insert x A) := by
    rintro a ha b hb c hc ⟨p,q,r⟩
    rcases mem_insert.mp ha with rfl | a <;>
      rcases mem_insert.mp hb with rfl | b <;> rcases mem_insert.mp hc with rfl | c
    · exact p.ne rfl
    · exact p.ne rfl
    · exact q.ne rfl
    · exact hn _ b _ c ⟨p,q,r⟩
    · exact r.ne rfl
    · exact hn _ a _ c ⟨p.symm,r,q⟩
    · exact hn _ a _ b ⟨q.symm,r.symm,p⟩
    · exact free _ a _ b _ c ⟨p,q,r⟩
  have two_free {A : Finset (Fin n)} {v x : Fin n} (hx : NoTri G (insert x A))
      (hv : NoTri G (insert v A)) (good : ¬ (marked G A).Adj v x) :
      NoTri G (insert x (insert v A)) := by
    refine add_free hv ?_
    rintro a ha b hb ⟨xa,xb,ab⟩
    rcases mem_insert.mp ha with rfl | pa <;> rcases mem_insert.mp hb with rfl | pb
    · exact ab.ne rfl
    · exact good ⟨xa.symm,_,pb,ab.symm,xb.symm⟩
    · exact good ⟨xb.symm,_,pa,ab,xa.symm⟩
    · exact hx _ (mem_insert_self _ _) _ (mem_insert_of_mem pa)
        _ (mem_insert_of_mem pb) ⟨xa,xb,ab⟩

  -- Charge the old marks removed with H, then the new ones inside T.
  have change_marks (A S : Finset (Fin n)) (v : Fin n) (C : Finset (Fin n))
      (sub : C ⊆ S \ nb (marked G A) S v) :
      let M := marked G A
      let H := nb M S v
      let T := nb G S v \ H
      cnt (marked G (insert v A)) C + 2*(∑ x ∈ H, deg M S x) ≤
        cnt M S + cnt G H + cnt G T := by
    intro M H T
    have le : M ≤ G := fun _ _ e => e.1
    have ch (x) (hx : x ∈ C) (adj : G.Adj v x) : x ∈ T :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (sub hx)).1,adj⟩,
        (mem_sdiff.mp (sub hx)).2⟩
    have step (x) (hx : x ∈ C) :
        deg (marked G (insert v A)) C x ≤
        deg M C x + if x ∈ T then deg G T x else 0 := by
      let Y := if x ∈ T then nb G T x else ∅
      have y : Y.card = if x ∈ T then deg G T x else 0 := by
        by_cases c : x ∈ T <;> simp [Y,c,deg]
      rw [← y]
      refine le_trans (b := (nb M C x ∪ Y).card) (card_le_card ?_) (card_union_le _ _)
      intro y hy
      obtain ⟨yc,e,u,hu,ux,uy⟩ := get_nb (marked G (insert v A)) C x y hy
      rcases mem_insert.mp hu with eu | uA
      · subst u
        apply mem_union_right
        rw [show Y = nb G T x from if_pos (ch x hx ux)]
        exact mem_filter.mpr ⟨ch _ yc uy,e⟩
      · apply mem_union_left
        have edge : M.Adj x y := ⟨e,u,uA,ux,uy⟩
        exact put_nb M C x y yc edge
    have sm := sum_le_sum step
    rw [sum_add_distrib,← sum_filter] at sm
    have extra : (∑ x ∈ C.filter (· ∈ T), deg G T x) ≤ cnt G T :=
      sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
        (fun _ _ _ => Nat.zero_le _)
    have bd : cnt (marked G (insert v A)) C ≤ cnt M C + cnt G T :=
      sm.trans (Nat.add_le_add_left extra _)
    have l := mono (le_refl M) sub
    have u := mono le (Subset.refl H)
    have hs : H ⊆ S := nb_sub M S v
    have p := split M H S hs
    change cnt M C ≤ cnt M (S \ H) at l
    omega

  -- A marked neighbour contributes a link edge to an outside witness.
  have local_budget (A S : Finset (Fin n)) (ds : Disjoint A S) (v : Fin n) :
      let H := nb (marked G A) S v
      let L := nb G S v
      let T := L \ H
      cnt G H + cnt G T ≤ cnt G L ∧
      cnt G H + cnt G T + 3*H.card + T.card ≤ 224 := by
    intro H L T
    let U := nb G univ v
    let O := U \ L
    have sub : H ⊆ L := by
      intro x hx
      obtain ⟨xs,e,_⟩ := get_nb (marked G A) S v x hx
      exact mem_filter.mpr ⟨xs,e⟩
    have lu : L ⊆ U := filter_subset_filter _ (subset_univ _)
    have gl := count_join G (show Disjoint L O from disjoint_sdiff_self_right)
    rw [show L ∪ O = U from union_sdiff_of_subset lu] at gl
    have gc := count_join G (show Disjoint H T from disjoint_sdiff_self_right)
    rw [show H ∪ T = L from union_sdiff_of_subset sub] at gc
    have at_least (x) (hx : x ∈ H) : 1 ≤ deg G O x := by
      obtain ⟨_,_,y,ya,vy,yx⟩ := get_nb (marked G A) S v x hx
      have out : y ∉ L :=
        fun yl => Finset.disjoint_left.mp ds ya (get_nb G S v y yl).1
      have yo : y ∈ O := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vy.symm⟩,out⟩
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨yo,yx.symm⟩⟩
    have pay : H.card ≤ ∑ x ∈ L, deg G O x := by
      have sm := sum_le_sum at_least
      rw [sum_const,smul_eq_mul,mul_one] at sm
      exact sm.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    have cap : U.card + cnt G U ≤ 224 := link v
    have cl := card_le_card lu
    have ct : T.card + H.card = L.card := card_sdiff_add_card_eq_card sub
    omega

  have local_cost (s : ℕ) (A S : Finset (Fin n)) (ds : Disjoint A S)
      (fa : NoTri G A) (ext : ∀ x ∈ S, NoTri G (insert x A))
      (a : A.card + (s+1) = 32) (v : Fin n) :
      let b := fun s : ℕ =>
      if s = 0 then 0 else if s = 1 then 150 else if s = 2 then 422
      else if s = 3 then 808 else if s = 4 then 1254 else if s = 5 then 1744
      else 564*s - 1088
      let H := nb (marked G A) S v
      let T := nb G S v \ H
      52*(H.card+1) + (cnt G H + cnt G T) + b s ≤ 2*(H.card*H.card) + b (s+1) := by
    intro b H T
    let L := nb G S v
    have sub : H ⊆ L := by
      intro x hx
      obtain ⟨xs,e,_⟩ := get_nb (marked G A) S v x hx
      exact mem_filter.mpr ⟨xs,e⟩
    have tl : T ⊆ L := sdiff_subset
    have cl : H.card + T.card = L.card := by
      rw [Nat.add_comm]
      exact card_sdiff_add_card_eq_card sub
    have tri : NoTri G L := by
      rintro x hx y hy z hz ⟨p,q,r⟩
      have t : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨p,q,r⟩
      apply h4 (insert v {x,y,z}) (t.insert ?_)
      intro w hw
      have all : {x,y,z} ⊆ L := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
      exact (get_nb G S v w (all hw)).2
    have cap : ∀ J ⊆ L, Apart G J → J.card ≤ s+1 := by
      intro J js ij
      have hjs : J ⊆ S := js.trans (filter_subset _ _)
      have f := safe fa (fun x hx => ext x (hjs hx)) ij
      have sm := tiny _ f
      rw [card_union_of_disjoint (ds.mono_right hjs)] at sm
      omega
    have sz := small_link G (s+1) L tri cap
    have hm : 2*cnt G H ≤ H.card^2 := mantel_ordered_edges G H (mono_tri sub tri)
    have tm : 2*cnt G T ≤ T.card^2 := mantel_ordered_edges G T (mono_tri tl tri)
    have q : cnt G H + cnt G T ≤ cnt G L ∧
        cnt G H + cnt G T + 3*H.card + T.card ≤ 224 := local_budget A S ds v
    exact step_cost s H.card T.card (cnt G H + cnt G T)
      (by rw [cl]; exact sz.1) (by rw [cl]; exact q.1.trans sz.2) q.2 (by omega)

  let b : ℕ → ℕ := fun s : ℕ =>
    if s = 0 then 0 else if s = 1 then 150 else if s = 2 then 422
    else if s = 3 then 808 else if s = 4 then 1254 else if s = 5 then 1744
    else 564*s - 1088
  have pay (s : ℕ) (A S : Finset (Fin n)) (ds : Disjoint A S)
      (fa : NoTri G A) (ext : ∀ x ∈ S, NoTri G (insert x A))
      (a : A.card + s = 32) :
      52*S.card ≤ cnt (marked G A) S + b s := by
    induction s generalizing A S with
    | zero =>
      rcases S.eq_empty_or_nonempty with h | ⟨v,hv⟩
      · simp [h]
      · have m := tiny _ (ext v hv)
        rw [card_insert_of_notMem (fun e => Finset.disjoint_left.mp ds e hv)] at m
        omega
    | succ s ih =>
      rcases S.eq_empty_or_nonempty with h | ns
      · simp [h]
      let M := marked G A
      have step (v) (hv : v ∈ S) :
          52*S.card + 2*(∑ x ∈ nb M S v, deg M S x) ≤
            cnt M S + 2*(deg M S v * deg M S v) + b (s+1) := by
        let H := nb M S v
        let T := nb G S v \ H
        let C := (S \ H).erase v
        have sub : C ⊆ S \ H := erase_subset _ _
        have free (x) (hx : x ∈ C) : NoTri G (insert x (insert v A)) := by
          obtain ⟨xs,hn⟩ := mem_sdiff.mp (sub hx)
          exact two_free (ext x xs) (ext v hv) (fun e => hn (put_nb M S v x xs e))
        have ds' : Disjoint (insert v A) C := by
          apply Finset.disjoint_left.mpr
          intro x hx cx
          rcases mem_insert.mp hx with e | ax
          · exact (mem_erase.mp cx).1 e
          · exact Finset.disjoint_left.mp ds ax (mem_sdiff.mp (sub cx)).1
        have mv : v ∉ A := fun e => Finset.disjoint_left.mp ds e hv
        have size : (insert v A).card + s = 32 := by rw [card_insert_of_notMem mv]; omega
        have c := ih _ _ ds' (ext v hv) free size
        have hv' : v ∈ S \ H := mem_sdiff.mpr ⟨hv,fun e => (get_nb M S v v e).2.ne rfl⟩
        have eq : C.card+1+H.card = S.card := by
          rw [show C.card+1 = (S \ H).card from card_erase_add_one hv']
          exact card_sdiff_add_card_eq_card (nb_sub M S v)
        have cost : 52*(H.card+1) + (cnt G H + cnt G T) + b s ≤
            2*(H.card*H.card) + b (s+1) := local_cost s A S ds fa ext a v
        have price : cnt (marked G (insert v A)) C + 2*(∑ x ∈ H, deg M S x) ≤
            cnt M S + cnt G H + cnt G T := change_marks A S v C sub
        change 52*S.card + 2*(∑ x ∈ H, deg M S x) ≤
          cnt M S + 2*(H.card * H.card) + b (s+1)
        omega
      have q := sum_le_sum step
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,sum_const,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_sum,← mul_sum,squares] at q
      change 52*S.card ≤ cnt M S + b (s+1)
      apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ns)
      rw [mul_add]
      omega
  have marks_cost (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) {A S : Finset (Fin n)} (sub : A ⊆ S) :
      cnt (marked G I) A ≤ ∑ u ∈ I, cnt G (nb G S u) := by
    let F (x u : (Fin n)) := if G.Adj u x then nb G (nb G S u) x else ∅
    have cost (x : (Fin n)) : deg (marked G I) A x ≤ ∑ u ∈ I, (F x u).card := by
      refine le_trans (b := (I.biUnion (F x)).card) (card_le_card ?_) card_biUnion_le
      intro y hy
      obtain ⟨ya,xy,u,ui,ux,uy⟩ := get_nb (marked G I) A x y hy
      refine mem_biUnion.mpr ⟨u,ui,?_⟩
      rw [show F x u = nb G (nb G S u) x from if_pos ux]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub ya,uy⟩,xy⟩
    refine (sum_le_sum (s := A) (fun x _ => cost x)).trans ?_
    rw [sum_comm]
    refine sum_le_sum ?_
    intro u _
    have ht : A.filter (G.Adj u) ⊆ nb G S u := filter_subset_filter _ sub
    calc
      (∑ x ∈ A, (F x u).card) = ∑ x ∈ A.filter (G.Adj u), deg G (nb G S u) x := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro x _
        by_cases h : G.Adj u x <;> simp [F, h, deg]
      _ ≤ cnt G (nb G S u) := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)


  let S := univ \ I
  have no : NoTri G I := by
    rintro x hx y hy z _ ⟨e,_⟩
    exact ind x hx y hy e
  have ext (v) (_ : v ∈ S) : NoTri G (insert v I) := by
    refine add_free no ?_
    rintro x hx y hy ⟨_,_,e⟩
    exact ind x hx y hy e
  have h := pay (32-I.card) I S disjoint_sdiff_self_right no ext (by omega)
  have q := marks_cost G I (show S ⊆ univ from subset_univ _)
  have c : S.card = n - I.card := by
    rw [show S = univ \ I from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have val : b (32-I.card) = 564*(32-I.card) - 1088 := by
    unfold b
    split_ifs <;> omega
  rw [c,val] at h
  change 52*(n-I.card) + 1088 ≤ (∑ u ∈ I, cnt G (nb G univ u)) + 564*(32-I.card)
  omega

/-
The local counting identities and complement argument adapt @jasperg619's
#404567 (Apache-2.0). The exchange and greedy cut extend our H1 and H2
proofs for #400528, receipts 175742 and 175772. We keep the number of
rounds arbitrary, the true independence number and the variable link cost.
-/
set_option maxHeartbeats 6000000 in
theorem cut_necessary {n k : ℕ} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (hk : 1 ≤ k)
    (hd : ∀ x, (univ.filter (G.Adj x)).card < k)
    (ht : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (link : ∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card)
        ≤ k*k + 3*k)
    (bad : ¬ cliqueTransversalNumber G ≤ n-k) :
    ∃ I : Finset (Fin n),
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      (∀ J : Finset (Fin n), (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ I.card) ∧
      I.card ≤ k - 1 ∧ 2*n ≤ I.card * (k+3) ∧
      (k = 33 → 241 ≤ n → I.card ≤ 15 → False) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*I.card + 4*n*I.card ≤
        n*(k-1) + (k*k + 3*k + 12)*I.card + 8*l*I.card + 4*l*(l+3)*(k-1) := by
  let nb (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := S.filter (G.Adj v)
  let deg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := (nb G S v).card
  let cnt (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) := ∑ x ∈ S, deg G S x

  let Apart (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

  let MaxI (G : SimpleGraph (Fin n)) (S I : Finset (Fin n)) : Prop :=
    I ⊆ S ∧ Apart G I ∧ ∀ T ⊆ S, Apart G T → T.card ≤ I.card

  let NoTri (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

  have choose_max (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ∃ I, MaxI G S I := by
    let A := S.powerset.filter (Apart G)
    have h : A.Nonempty := ⟨∅, by simp [A, Apart]⟩
    obtain ⟨I, hi, mx⟩ := exists_max_image A Finset.card h
    obtain ⟨sub, ind⟩ := mem_filter.mp hi
    exact ⟨I, mem_powerset.mp sub, ind, fun T ht hT =>
      mx T (mem_filter.mpr ⟨mem_powerset.mpr ht, hT⟩)⟩

  have extend {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} {v : (Fin n)}
      (hi : Apart G I) (hn : ∀ y ∈ I, ¬ G.Adj v y) : Apart G (insert v I) := by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl | hxi
    · rcases mem_insert.mp hy with rfl | hyi
      · exact e.ne rfl
      · exact hn y hyi e
    rcases mem_insert.mp hy with rfl | hyi
    · exact hn x hxi e.symm
    · exact hi x hxi y hyi e

  have cost_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) (x : (Fin n)) :
      deg G (A ∪ B) x = deg G A x + deg G B x := by
    unfold deg nb
    rw [filter_union, card_union_of_disjoint]
    exact h.mono (filter_subset _ _) (filter_subset _ _)

  have cut_symm (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
      (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
    simp only [deg, nb, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    exact if_congr (G.adj_comm x y) rfl rfl

  have count_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) :
      cnt G (A ∪ B) = cnt G A + cnt G B + 2 * (∑ x ∈ A, deg G B x) := by
    unfold cnt
    rw [sum_union h]
    simp only [cost_join G h, sum_add_distrib]
    rw [cut_symm G B A]
    omega

  have split_I {G : SimpleGraph (Fin n)} {S I : Finset (Fin n)} (h : MaxI G S I) :
      cnt G S = cnt G (S \ I) + 2 * (∑ x ∈ I, deg G S x) := by
    have hz (x) (hx : x ∈ I) : deg G I x = 0 := by
      apply Finset.card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr (h.2.1 x hx)
    have dz : cnt G I = 0 := sum_eq_zero hz
    have hd : Disjoint I (S \ I) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    have eq : I ∪ (S \ I) = S := union_sdiff_of_subset h.1
    have q := count_join G hd
    rw [eq, dz, zero_add] at q
    rw [q]
    congr 2
    refine sum_congr rfl fun x hx => ?_
    have p := cost_join G hd x
    rw [eq, hz x hx, zero_add] at p
    exact p.symm
  /- Two vertices seeing just the same point of I must be adjacent. -/
  have exchange {G : SimpleGraph (Fin n)} {S I : Finset (Fin n)} (h : MaxI G S I)
      {j x y : (Fin n)} (hj : j ∈ I) (hx : x ∈ S \ I) (hy : y ∈ S \ I)
      (ex : nb G I x = {j}) (ey : nb G I y = {j}) (ne : x ≠ y) : G.Adj x y := by
    by_contra hn
    let J := I.erase j
    have e0 : Apart G J :=
      fun _ ha _ hb => h.2.1 _ (erase_subset _ _ ha) _ (erase_subset _ _ hb)
    have av {a : (Fin n)} (he : nb G I a = {j}) : ∀ z ∈ J, ¬ G.Adj a z := by
      intro z hz haz
      have hm : z ∈ nb G I a := mem_filter.mpr ⟨(mem_erase.mp hz).2, haz⟩
      rw [he, mem_singleton] at hm
      exact (mem_erase.mp hz).1 hm
    have e1 : Apart G (insert x (insert y J)) := by
      refine extend (extend e0 (av ey)) ?_
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hn
      · exact av ex z hz
    obtain ⟨xs, xi⟩ := mem_sdiff.mp hx
    obtain ⟨ys, yi⟩ := mem_sdiff.mp hy
    have sh : J ⊆ S := (erase_subset _ _).trans h.1
    have hc := h.2.2 _ (insert_subset xs (insert_subset ys sh)) e1
    have yn : y ∉ J := fun m => yi (mem_erase.mp m).2
    have xn : x ∉ insert y J := fun m => xi (mem_erase.mp ((mem_insert.mp m).resolve_left ne)).2
    rw [card_insert_of_notMem xn, card_insert_of_notMem yn, show J = I.erase j from rfl,
      card_erase_of_mem hj] at hc
    omega

  have independent_cost {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
      {S I : Finset (Fin n)} (h : MaxI G S I) :
      2 * S.card ≤ (∑ x ∈ I, deg G S x) + 4 * I.card := by
    let A := S \ I
    let U (j : (Fin n)) := A.filter fun x => nb G I x = {j}
    have few (j) (hj : j ∈ I) : (U j).card ≤ 2 := by
      have pair {x y : (Fin n)} (hx : x ∈ U j) (hy : y ∈ U j) (ne : x ≠ y) : G.Adj x y :=
        exchange h hj (mem_filter.mp hx).1 (mem_filter.mp hy).1
          (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne
      have adjacent {x : (Fin n)} (hx : x ∈ U j) : G.Adj j x := by
        have m : j ∈ nb G I x := by rw [(mem_filter.mp hx).2]; exact mem_singleton_self j
        exact (mem_filter.mp m).2.symm
      by_contra! many
      obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp many
      have ct : G.IsNClique 3 {x,y,z} :=
        is3Clique_triple_iff.mpr ⟨pair hx hy xy, pair hx hz xz, pair hy hz yz⟩
      refine h4 (insert j {x,y,z}) (ct.insert ?_)
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact adjacent hx
      · exact adjacent hy
      · exact adjacent hz
    have one : (A.filter (fun x => deg G I x = 1)).card ≤ I.card * 2 := by
      refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul I U 2 few)
      intro x hx
      obtain ⟨ha,he⟩ := mem_filter.mp hx
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (nb G I x).card = 1 from he)
      have m : j ∈ nb G I x := by rw [hj]; exact mem_singleton_self j
      exact mem_biUnion.mpr ⟨j, (mem_filter.mp m).1, mem_filter.mpr ⟨ha,hj⟩⟩
    have pos (x) (hx : x ∈ A) : 0 < deg G I x := by
      obtain ⟨xs,xi⟩ := mem_sdiff.mp hx
      by_contra! hn
      have e : Apart G (insert x I) := by
        refine extend h.2.1 ?_
        intro z hz a
        have f : 0 < deg G I x := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,a⟩⟩
        omega
      have c := h.2.2 _ (insert_subset xs h.1) e
      rw [card_insert_of_notMem xi] at c
      omega
    have hh (x) (hx : x ∈ A) :
        2 ≤ deg G I x + (if deg G I x = 1 then (1 : ℕ) else 0) := by
      have := pos x hx
      split <;> omega
    have sm := sum_le_sum hh
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← card_filter, cut_symm G A I] at sm
    have sub : A ⊆ S := sdiff_subset
    have mo : (∑ x ∈ I, deg G A x) ≤ ∑ x ∈ I, deg G S x :=
      sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
    have ca : A.card = S.card - I.card := card_sdiff_of_subset h.1
    have := card_le_card h.1
    omega

  /- Strip maximum independent sets successively, keeping the same bound q. -/
  have iterated {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) (l q : ℕ) (S : Finset (Fin n))
      (small : ∀ T ⊆ S, Apart G T → T.card ≤ q) :
      4 * l * S.card ≤ cnt G S + 2 * l * (l + 3) * q := by
    induction l generalizing S with
    | zero => simp
    | succ l ih =>
      obtain ⟨I,hi⟩ := choose_max G S
      have cross := independent_cost h4 hi
      have hq := small I hi.1 hi.2.1
      have recu := ih (S \ I) (fun T hT => small T (hT.trans sdiff_subset))
      have card : S.card = (S \ I).card + I.card := (card_sdiff_add_card_eq_card hi.1).symm
      rw [split_I hi]
      nlinarith only [recu, cross, Nat.mul_le_mul_left (4*l+8) hq,
        congrArg (fun z : ℕ => 4*l*z) card]
  /- Edges with a common neighbour in I. -/
  let marked (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : SimpleGraph (Fin n) := {
    Adj x y := G.Adj x y ∧ ∃ u ∈ I, G.Adj u x ∧ G.Adj u y
    symm := ⟨by
      rintro x y ⟨h,u,hu,hx,hy⟩
      exact ⟨h.symm,u,hu,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }

  let aux (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (c : (Fin n) → Bool) : SimpleGraph (Fin n) := {
    Adj x y := G.Adj x y ∧ (c x = c y ∨ ∃ u ∈ I, G.Adj u x ∧ G.Adj u y)
    symm := ⟨by
      rintro x y ⟨h,m⟩
      refine ⟨h.symm, ?_⟩
      rcases m with e | ⟨u,hu,hx,hy⟩
      · exact Or.inl e.symm
      · exact Or.inr ⟨u,hu,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }

  have count_insert (G : SimpleGraph (Fin n)) {A : Finset (Fin n)} {x : (Fin n)} (hx : x ∉ A) :
      cnt G (insert x A) = cnt G A + 2 * deg G A x := by
    have h : Disjoint ({x} : Finset (Fin n)) A := disjoint_singleton_left.mpr hx
    have z : cnt G {x} = 0 := by
      unfold cnt
      rw [sum_singleton]
      simp [deg, nb]
    simpa only [singleton_union, z, zero_add, sum_singleton] using count_join G h

  have best_cut (G : SimpleGraph (Fin n)) (I A : Finset (Fin n)) :
      ∃ c : (Fin n) → Bool, 2 * cnt (aux G I c) A ≤ cnt G A + cnt (marked G I) A := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => false, by simp [cnt]⟩
    | @insert x A hx ih =>
      obtain ⟨c,hc⟩ := ih
      let f (b : Bool) (y : (Fin n)) := if y = x then b else c y
      have old (b) : cnt (aux G I (f b)) A = cnt (aux G I c) A := by
        unfold cnt
        refine sum_congr rfl ?_
        intro u hu
        have un : u ≠ x := fun e => hx (e ▸ hu)
        apply congrArg Finset.card
        ext v
        simp only [nb,mem_filter]
        refine and_congr_right fun hv => ?_
        have vn : v ≠ x := fun e => hx (e ▸ hv)
        simp only [aux, f, if_neg un, if_neg vn]
      have add : deg (aux G I (f true)) A x + deg (aux G I (f false)) A x =
          deg G A x + deg (marked G I) A x := by
        simp only [deg, nb, card_filter]
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl ?_
        intro y hy
        have ne : y ≠ x := fun e => hx (e ▸ hy)
        by_cases e : G.Adj x y
        · by_cases m : ∃ u ∈ I, G.Adj u x ∧ G.Adj u y
          · simp [aux, marked, e, m]
          · cases h : c y <;> simp [aux, marked, e, m, f, h, ne]
        · simp [aux, marked, e]
      have take (b : Bool) (h : 2 * deg (aux G I (f b)) A x ≤
          deg G A x + deg (marked G I) A x) :
          2 * cnt (aux G I (f b)) (insert x A) ≤ cnt G (insert x A) +
            cnt (marked G I) (insert x A) := by
        rw [count_insert _ hx, count_insert _ hx, count_insert _ hx, old b]
        omega
      rcases le_total (deg (aux G I (f true)) A x) (deg (aux G I (f false)) A x) with h | h
      · exact ⟨f true, take true (by omega)⟩
      · exact ⟨f false, take false (by omega)⟩
  /- Charge a marked edge to a common neighbour. Multiple witnesses are allowed. -/
  have get_nb (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n)
      (hy : y ∈ nb H S x) : y ∈ S ∧ H.Adj x y := Finset.mem_filter.mp hy
  have marks_cost (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) {A S : Finset (Fin n)} (sub : A ⊆ S) :
      cnt (marked G I) A ≤ ∑ u ∈ I, cnt G (nb G S u) := by
    let F (x u : (Fin n)) := if G.Adj u x then nb G (nb G S u) x else ∅
    have cost (x : (Fin n)) : deg (marked G I) A x ≤ ∑ u ∈ I, (F x u).card := by
      refine le_trans (b := (I.biUnion (F x)).card) (card_le_card ?_) card_biUnion_le
      intro y hy
      obtain ⟨ya,xy,u,ui,ux,uy⟩ := get_nb (marked G I) A x y hy
      refine mem_biUnion.mpr ⟨u,ui,?_⟩
      rw [show F x u = nb G (nb G S u) x from if_pos ux]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub ya,uy⟩,xy⟩
    refine (sum_le_sum (s := A) (fun x _ => cost x)).trans ?_
    rw [sum_comm]
    refine sum_le_sum ?_
    intro u _
    have ht : A.filter (G.Adj u) ⊆ nb G S u := filter_subset_filter _ sub
    calc
      (∑ x ∈ A, (F x u).card) = ∑ x ∈ A.filter (G.Adj u), deg G (nb G S u) x := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro x _
        by_cases h : G.Adj u x <;> simp [F, h, deg]
      _ ≤ cnt G (nb G S u) := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)

  have lift_set {G : SimpleGraph (Fin n)} {I J : Finset (Fin n)} {c : (Fin n) → Bool}
      (hi : Apart G I) (hj : Apart (aux G I c) J) : NoTri G (I ∪ J) := by
    have bad {u x y : (Fin n)} (hu : u ∈ I) (hx : x ∈ J) (hy : y ∈ J)
        (ux : G.Adj u x) (uy : G.Adj u y) (xy : G.Adj x y) : False :=
      hj x hx y hy ⟨xy, Or.inr ⟨u,hu,ux,uy⟩⟩
    have diff {x y : (Fin n)} (hx : x ∈ J) (hy : y ∈ J) (xy : G.Adj x y) : c x ≠ c y :=
      fun e => hj x hx y hy ⟨xy,Or.inl e⟩
    rintro x hx y hy z hz ⟨xy,xz,yz⟩
    rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with b | b <;>
      rcases mem_union.mp hz with d | d
    · exact hi x a y b xy
    · exact hi x a y b xy
    · exact hi x a z d xz
    · exact bad a b d xy xz yz
    · exact hi y b z d yz
    · exact bad b a d xy.symm yz xz
    · exact bad d a b xz.symm yz.symm xy
    · have p := diff a b xy
      have q := diff a d xz
      have r := diff b d yz
      have pigeon : ∀ a b d : Bool, a ≠ b → a ≠ d → b ≠ d → False := by decide
      exact pigeon _ _ _ p q r
  have complement (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
      (ht : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
      (hf : NoTri G T) : cliqueTransversalNumber G ≤ n - T.card := by
    have h : G.IsCliqueTransversal Tᶜ := by
      intro s hs
      by_contra! miss
      have sub : s ⊆ T := fun x hx => by simpa using miss x hx
      obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp hs.2
      have cl : G.IsClique (s : Set (Fin n)) := hs.1.1
      have ab := cl ha hb ne
      obtain ⟨z, za, zb⟩ := ht a b ab
      have big : G.IsClique (↑(insert z s) : Set (Fin n)) := by
        rw [coe_insert]
        apply cl.insert
        intro x hx _
        by_cases xa : x = a
        · exact xa.symm ▸ za
        by_cases xb : x = b
        · exact xb.symm ▸ zb
        exact (hf x (sub hx) a (sub ha) b (sub hb) ⟨cl hx ha xa, cl hx hb xb, ab⟩).elim
      have mem : z ∈ s := hs.1.2 big (subset_insert z s) (mem_insert_self z s)
      exact hf z (sub mem) a (sub ha) b (sub hb) ⟨za, zb, ab⟩
    apply Nat.sInf_le
    exact ⟨Tᶜ, h, by rw [card_compl, Fintype.card_fin]⟩
  have small : ∀ T ⊆ univ, NoTri G T → T.card ≤ k-1 := by
    intro T _ hf
    have := complement G T ht hf
    omega
  obtain ⟨I, hi⟩ := choose_max G univ
  let A := univ \ I
  have sub : A ⊆ univ := sdiff_subset
  have size : A.card + I.card = n := by
    simpa only [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card hi.1
  have hI : I.card ≤ k-1 := small I hi.1 (by
    rintro x hx y hy z hz ⟨xy,_⟩
    exact hi.2.1 x hx y hy xy)
  have cross := independent_cost h4 hi
  rw [card_univ,Fintype.card_fin] at cross
  have cap (x) : deg G univ x ≤ k-1 := Nat.le_sub_one_of_lt (hd x)
  have upper := sum_le_sum (s := I) (fun x _ => cap x)
  rw [sum_const,smul_eq_mul] at upper
  have ic : 2*n ≤ I.card * (k+3) := by
    have id : k+3 = k-1+4 := by omega
    rw [id,mul_add, mul_comm I.card 4]
    omega
  have total : cnt G univ ≤ n*(k-1) := by
    simpa only [cnt, sum_const, smul_eq_mul,card_univ,Fintype.card_fin] using
      sum_le_sum (s := univ) (fun x _ => cap x)
  have localCost (x) : 4*n + deg G univ x + cnt G (nb G univ x) ≤ k*k+3*k := link x

  have reject33 (e : k = 33) (high : 241 ≤ n) (tiny : I.card ≤ 15) : False := by
    have local33 (x) : deg G univ x + cnt G (nb G univ x) ≤ 224 := by
      have h := localCost x
      rw [e] at h
      omega
    have sm : ∀ S : Finset (Fin n), NoTri G S → S.card ≤ 32 := by
      intro S t
      have x := small S (subset_univ _) t
      omega
    have y : 52*(n-I.card) + 1088 ≤
        (∑ u ∈ I, cnt G (nb G univ u)) + 564*(32-I.card) :=
      marked_budget G h4 local33 sm I hi.2.1 tiny
    have x := sum_le_sum (s := I) (fun v _ => local33 v)
    rw [sum_add_distrib,sum_const,smul_eq_mul] at x
    have i33 := ic
    rw [e] at i33
    omega
  refine ⟨I, hi.2.1, fun J hJ => hi.2.2 J (subset_univ _) hJ, hI, ic, reject33, ?_⟩
  have bound := sum_le_sum (s := I) (fun x _ => localCost x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bound
  have price := marks_cost G I sub
  have part : cnt G univ = cnt G A + 2 * (∑ x ∈ I, deg G univ x) := split_I hi
  obtain ⟨c,hc⟩ := best_cut G I A
  have le : aux G I c ≤ G := fun _ _ ha => ha.1
  have tiny (J : Finset (Fin n)) (hj : J ⊆ A) (ind : Apart (aux G I c) J) :
      J.card ≤ (k-1) - I.card := by
    have dis : Disjoint I J := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (hj y)).2 x
    have p := small (I ∪ J) (subset_univ _) (lift_set hi.2.1 ind)
    rw [card_union_of_disjoint dis] at p
    omega
  intro l
  have lo := iterated (CliqueFree.anti le h4) l ((k-1)-I.card) A tiny
  have nom := congrArg (fun z : ℕ => 8*l*z) size
  have rd := congrArg (fun z : ℕ => 4*l*(l+3)*z) (Nat.sub_add_cancel hI)
  linarith only [nom,rd,lo,part,hc,price,bound,total,cross]

-- All four length bounds contradict the same eleven-round cut.
lemma cut_range {n k i : ℕ} (h : (i ≤ k - 1 ∧ 2*n ≤ i * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*i + 4*n*i ≤
        n*(k-1) + (k*k + 3*k + 12)*i + 8*l*i + 4*l*(l+3)*(k-1)))
    (hk : 29 ≤ k)
    (a : 196 ≤ n)
    (b : 30 ≤ k → 211 ≤ n)
    (c : 31 ≤ k → 226 ≤ n)
    (d : 32 ≤ k → 232 ≤ n) :
    33 ≤ k := by
  by_contra! ht
  interval_cases k
  · have f := h.2.2 11
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i a
    omega
  · have f := h.2.2 11
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i (b (by decide))
    omega
  · have f := h.2.2 11
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i (c (by decide))
    omega
  · have f := h.2.2 11
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i (d (by decide))
    omega

lemma range33 {n k i : ℕ} (hk : k = 33) (a : 241 ≤ n)
    (h : (i ≤ k - 1 ∧ 2*n ≤ i * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*i + 4*n*i ≤
        n*(k-1) + (k*k + 3*k + 12)*i + 8*l*i + 4*l*(l+3)*(k-1))) :
    n ≤ 246 ∧ (i = 14 ∨ (i = 15 ∧ n ≤ 243)) := by
  subst k
  have nb : n ≤ 246 := by
    by_contra! H
    have f := h.2.2 11
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i H
    omega
  have ib : i ≤ 15 := by
    have f := h.2.2 13
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i a
    omega
  have opt : 244 ≤ n → i ≤ 14 := by
    intro hn
    have f := h.2.2 12
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i hn
    omega
  omega

lemma range34 {n k i : ℕ} (hk : k = 34) (a : 247 ≤ n)
    (h : (i ≤ k - 1 ∧ 2*n ≤ i * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*i + 4*n*i ≤
        n*(k-1) + (k*k + 3*k + 12)*i + 8*l*i + 4*l*(l+3)*(k-1))) :
    n ≤ 259 ∧ (14 ≤ i ∧ i ≤ 18 ∧ (250 ≤ n → i ≤ 17) ∧ (253 ≤ n → i ≤ 16)) := by
  subst k
  have nb : n ≤ 259 := by
    by_contra! H
    have f := h.2.2 12
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i H
    omega
  have ib : i ≤ 18 := by
    have f := h.2.2 15
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i a
    omega
  have opt : 250 ≤ n → i ≤ 17 := by
    intro hn
    have f := h.2.2 14
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i hn
    omega
  have top : 253 ≤ n → i ≤ 16 := by
    intro hn
    have f := h.2.2 13
    rw [Nat.mul_assoc 4 n i] at f
    have g := Nat.mul_le_mul_right i hn
    omega
  omega

def H1 : Prop :=
  ∀ n k : ℕ, Erdos151.H n = k → k = 34 → 247 ≤ n → n ≤ 259 →
    ∀ G : SimpleGraph (Fin n), let i := G.indepNum
    (14 ≤ i ∧ i ≤ 18 ∧ (250 ≤ n → i ≤ 17) ∧ (253 ≤ n → i ≤ 16)) →
    (i ≤ k - 1 ∧ 2*n ≤ i * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*i + 4*n*i ≤
        n*(k-1) + (k*k + 3*k + 12)*i + 8*l*i + 4*l*(l+3)*(k-1)) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < k) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = k → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (k - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (4 * n ≤ k * k + k + 2) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        k * k + 3 * k) →
    (4 * n * n + (∑ v : Fin n, (univ.filter (G.Adj v)).card * (k - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * (k * k + 3 * k)) →
    (4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * (k + 1) * (k + 1)) →
    ((13 * k + 27) * (n - 1) * (n - 2) +
      4 * n * ((2 * k) * (2 * k - 1) * (2 * k - 2)) ≤
        (k + 1) * (k + 1) *
          ((2 * k) * (2 * k - 1) * (2 * k - 2))) →
    ((n : ℝ) * ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1) ≤
      (k : ℝ) * ((k : ℝ) - 1) ^ 2) →
    cliqueTransversalNumber G ≤ n - k

def H2 : Prop :=
  ∀ n k : ℕ, Erdos151.H n = k → 35 ≤ k →
    (∀ q s u v : ℕ, 30 + 8*q + 7*s + 2*u + v < k →
      225 + 75*q + 60*s + 15*u + 6*v < n) →
    ∀ G : SimpleGraph (Fin n), let i := G.indepNum
    (i ≤ k - 1 ∧ 2*n ≤ i * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*i + 4*n*i ≤
        n*(k-1) + (k*k + 3*k + 12)*i + 8*l*i + 4*l*(l+3)*(k-1)) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < k) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = k → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (k - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (4 * n ≤ k * k + k + 2) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        k * k + 3 * k) →
    (4 * n * n + (∑ v : Fin n, (univ.filter (G.Adj v)).card * (k - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * (k * k + 3 * k)) →
    (4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * (k + 1) * (k + 1)) →
    ((13 * k + 27) * (n - 1) * (n - 2) +
      4 * n * ((2 * k) * (2 * k - 1) * (2 * k - 2)) ≤
        (k + 1) * (k + 1) *
          ((2 * k) * (2 * k - 1) * (2 * k - 2))) →
    ((n : ℝ) * ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1) ≤
      (k : ℝ) * ((k : ℝ) - 1) ^ 2) →
    cliqueTransversalNumber G ≤ n - k

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n low G h4 hd book cover nor nor' tri quad link glob glob' poly lg
  by_contra bad
  let k := Erdos151.H n
  have hk : 29 ≤ k := low
  have eq : Erdos151.H n = k := rfl
  obtain ⟨I,ind,maxi,p,q,no33,r⟩ := cut_necessary G h4 (k := k) (by omega) hd cover link bad
  have size : I.card = G.indepNum := by
    apply G.maximumIndepSet_card_eq_indepNum
    refine ⟨fun x hx y hy _ => ind x hx y hy, ?_⟩
    intro J hJ
    refine maxi J (fun x hx y hy e => ?_)
    exact hJ hx hy e.ne e
  rw [size] at p q no33 r
  have ic : (G.indepNum ≤ k - 1 ∧ 2*n ≤ G.indepNum * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*G.indepNum + 4*n*G.indepNum ≤
        n*(k-1) + (k*k + 3*k + 12)*G.indepNum + 8*l*G.indepNum + 4*l*(l+3)*(k-1)) := ⟨p,q,r⟩
  have a : 196 ≤ n := by
    by_contra! hu
    have q := three_blocks block15 (n := n) (by rw [Fintype.card_fin]; omega)
    omega
  have b : 30 ≤ k → 211 ≤ n := by
    intro b
    by_contra! hu
    have q := three_blocks block20 (n := n) (by rw [Fintype.card_fin]; omega)
    omega
  have o : (∀ q s u v : ℕ, 30 + 8*q + 7*s + 2*u + v < k →
      225 + 75*q + 60*s + 15*u + 6*v < n) := order_cut (n := n) (k := k) (le_of_eq eq.symm)
  have c : 31 ≤ k → 226 ≤ n := fun z => o 0 0 0 0 (by omega)
  have d : 32 ≤ k → 232 ≤ n := fun z => o 0 0 0 1 (by omega)
  have big := cut_range ic hk a b c d
  apply bad
  by_cases s : k = 33
  · have hn : 241 ≤ n := o 0 0 1 0 (by omega)
    have sm := (range33 s hn ic).2
    exact (no33 s hn (by omega)).elim
  by_cases t : k = 34
  · have hn : 247 ≤ n := o 0 0 1 1 (by omega)
    obtain ⟨up,small⟩ := range34 t hn ic
    exact h1 n k eq t hn up G small ic h4 hd book cover nor nor' tri quad link glob glob' poly lg
  exact h2 n k eq (by omega) o G ic h4 hd book cover nor nor' tri quad link glob glob' poly lg

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

