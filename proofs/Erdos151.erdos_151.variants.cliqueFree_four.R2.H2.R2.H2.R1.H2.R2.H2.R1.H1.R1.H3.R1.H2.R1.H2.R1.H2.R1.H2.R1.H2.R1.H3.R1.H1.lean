import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404567
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396664
-- Source: https://lefttosolve.com/r/175742
-- Source: https://lefttosolve.com/r/175772
/-!
# Erdős 151, K₄-free case. The pure triangle branch at H(n) = 34

Prove H1 of receipt 176238. A triangle-free witness excludes n ≤ 247.
At larger orders the local hypothesis bounds the degree plus twice
the number of link edges by 266. It forces independence at least 15
by averaging over induced subgraphs. Start at a maximum independent
set and try to enlarge it to 34 vertices without creating a triangle.
Each adjacent pair with a common neighbour in our chosen set is marked.
If extension fails, count the edges E and the marked edges M among
the remaining vertices. Charging repeated marks bounds E + 4M from
above. Averaging over the next choice gives a conflicting lower bound.
The complement of a triangle-free 34-set meets every maximal clique
of size at least two, since each edge lies in a triangle.

The argument uses the link bounds of @Brian-Otten and @liwenbo92,
the finite graph counts adapted from @jasperg619, and the previous
exchange and marked-edge estimates in the parent. This handles one
finite step. The remaining hypothesis H2 has k ≥ 35.
-/

-- Source: https://lefttosolve.com/r/176238
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400528
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/dfb33eb27e2e5d092456589328d0e41b4f6b6b87
-- Source: https://arxiv.org/abs/2608.18769
-- Source: https://doi.org/10.2307/2316101
/-
The 247-vertex graph extends the three-block witness in receipt 176238.
The lift there adapts @liwenbo92 and @huurou. Its 25-vertex block is the
Grünbaum graph. We now add a fourth component with seven tagged positions
and one untagged vertex. Its two paths are 2–0–6–7 and 3–1–5–4, with all
four joins between their pairs of endpoints. Vertex 7 has just one copy.
-/
namespace Witness34
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- The second mask adds edges incident to the three neighbours of 7.
-- Whenever 7 is selected their tags are absent, so these additions
-- preserve independence. The smaller cap pays for vertex 7.
-- The two finite checks use the parent's short5 and enum_bound method.
set_option maxHeartbeats 1200000 in
lemma tail7 :
    ∃ (P Q : SimpleGraph (Fin 7)) (l : Fin 7 → Fin 5) (D : Fin 7 → Prop),
    (∀ a b, P.Adj a b → l a ≠ l b ∧
      ∀ c, P.Adj a c → (l b = l c → b = c) ∧ ¬ P.Adj b c) ∧
    (∀ x y, D x → D y → ¬ P.Adj x y ∧ (l x = l y → x = y)) ∧
    (∀ x y, Q.Adj x y → P.Adj x y ∨ D x ∨ D y) ∧
    (∀ S : Finset (Fin 7), (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) → S.card ≤ 3) ∧
    (∀ S : Finset (Fin 7), (∀ x ∈ S, ∀ y ∈ S, ¬ Q.Adj x y) → S.card ≤ 2) := by
  let P : SimpleGraph (Fin 7) := {
    Adj x y := Nat.testBit 5026198475844 (7*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let Q : SimpleGraph (Fin 7) := {
    Adj x y := Nat.testBit 280199354023004 (7*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let l (x : Fin 7) : Fin 5 := ⟨x.val%5,Nat.mod_lt _ (by decide)⟩
  let D (x : Fin 7) := x.val = 3 ∨ x.val = 4 ∨ x.val = 6
  refine ⟨P,Q,l,D,?_,?_,?_,?_,?_⟩
  · dsimp [P,l]
    decide +kernel
  · dsimp [P,l,D]
    decide +kernel
  · dsimp [P,Q,D]
    decide +kernel
  · intro S h
    have e : (S.image Fin.val).card < 4 := by
      apply enum_bound (fun x y => Nat.testBit 5026198475844 (7*x+y)) 7 4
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
  · intro S h
    have e : (S.image Fin.val).card < 3 := by
      apply enum_bound (fun x y => Nat.testBit 280199354023004 (7*x+y)) 7 3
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

-- Only the independence estimate is needed from the extra component
-- in the profile part of the parent's append_block.
lemma profile_sum {X Y : Type} {k t : ℕ} (P : SimpleGraph X) (Q : SimpleGraph Y)
    (l : X → Fin 5) (r : Y → Fin 5)
    (p : ∀ S : Finset X, (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) →
      S.card ≤ k ∧ S.card + 5 ≤ k + 1 + (S.image l).card)
    (q : ∀ S : Finset Y, (∀ x ∈ S, ∀ y ∈ S, ¬ Q.Adj x y) → S.card ≤ t) :
    ∀ S : Finset (X ⊕ Y), (∀ x ∈ S, ∀ y ∈ S, ¬ (P ⊕g Q).Adj x y) →
      S.card ≤ k+t ∧ S.card + 5 ≤ k+t+1 + (S.image (Sum.elim l r)).card := by
  intro S ind
  have a := p S.toLeft fun _ hx _ hy H =>
    ind _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy) (sum_adj_inl.mpr H)
  have b := q S.toRight fun _ hx _ hy H =>
    ind _ (mem_toRight.mp hx) _ (mem_toRight.mp hy) (sum_adj_inr.mpr H)
  have sub : S.toLeft.image l ⊆ S.image (Sum.elim l r) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨Sum.inl y,mem_toLeft.mp hy,rfl⟩
  have d := card_le_card sub
  have e := card_toLeft_add_card_toRight (u := S)
  omega

lemma keep_right {X Y : Type} (G : SimpleGraph X) (P Q : SimpleGraph Y)
    (g : X → Fin 5) (l : Y → Fin 5) (D : Y → Prop)
    (sep : ∀ x y, D x → D y → ¬ P.Adj x y ∧ (l x = l y → x = y))
    (cut : ∀ x y, Q.Adj x y → P.Adj x y ∨ D x ∨ D y) :
    let B := Sum.elim (fun _ : X => False) D
    let L := Sum.elim g l
    (∀ x y, B x → B y → ¬ (G ⊕g P).Adj x y ∧ (L x = L y → x = y)) ∧
    (∀ x y, (G ⊕g Q).Adj x y → (G ⊕g P).Adj x y ∨ B x ∨ B y) := by
  constructor
  · rintro (x|x) (y|y) hx hy
    · exact False.elim hx
    · exact False.elim hx
    · exact False.elim hy
    · have a := sep x y hx hy
      exact ⟨fun h => a.1 (sum_adj_inr.mp h),fun e => congrArg Sum.inr (a.2 e)⟩
  · rintro (x|x) (y|y) h
    · exact Or.inl (sum_adj_inl.mpr (sum_adj_inl.mp h))
    · simp at h
    · simp at h
    · rcases cut x y (sum_adj_inr.mp h) with a | a | a
      · exact Or.inl (sum_adj_inr.mpr a)
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr a)

-- Lift the tagged bases as in lift_H of receipt 176238 and then add one
-- vertex joined exactly to tags over D. Only P defines the witness graph.
-- The auxiliary graph Q is used solely in the independent-set estimate.
set_option maxHeartbeats 1600000 in
lemma plus_point {X : Type} [Fintype X] [DecidableEq X]
    (P Q : SimpleGraph X) (l : X → Fin 5) (D : X → Prop)
    (good : ∀ a b, P.Adj a b → l a ≠ l b ∧
      ∀ c, P.Adj a c → (l b = l c → b = c) ∧ ¬ P.Adj b c)
    (sep : ∀ x y, D x → D y → ¬ P.Adj x y ∧ (l x = l y → x = y))
    (cut : ∀ x y, Q.Adj x y → P.Adj x y ∨ D x ∨ D y)
    (prof : ∀ S F : Finset X, (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) → F ⊆ S →
      (∀ x ∈ F, ∀ y ∈ S, l x = l y → x = y) → S.card + F.card ≤ 28)
    (prof' : ∀ S F : Finset X, (∀ x ∈ S, ∀ y ∈ S, ¬ Q.Adj x y) → F ⊆ S →
      (∀ x ∈ F, ∀ y ∈ S, l x = l y → x = y) → S.card + F.card ≤ 27)
    {n : ℕ} (hn : n ≤ Fintype.card X * 3 + 1) : Erdos151.H n ≤ 33 := by
  let rank (a : X) := (Fintype.equivFin X a).val
  have inj : Function.Injective rank :=
    Fin.val_injective.comp (Fintype.equivFin X).injective
  let R (G : SimpleGraph X) : SimpleGraph (X × Fin 3) := {
    Adj x y := G.Adj x.1 y.1 ∨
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
  let A : SimpleGraph ((X × Fin 3) ⊕ Unit) := {
    Adj x y := match x,y with
      | .inl a,.inl b => (R P).Adj a b
      | .inl a,.inr _ => D a.1
      | .inr _,.inl b => D b.1
      | .inr _,.inr _ => False
    symm := ⟨by
      rintro (a|a) (b|b) h
      · exact (show (R P).Adj a b from h).symm
      · exact h
      · exact h
      · exact h⟩
    loopless := ⟨by
      rintro (a|a) h
      · exact (show (R P).Adj a a from h).ne rfl
      · exact h⟩ }
  have no : ∀ x y : X × Fin 3, D x.1 → D y.1 → ¬ (R P).Adj x y := by
    intro x y hx hy h
    have e := sep x.1 y.1 hx hy
    rcases h with h | ⟨h,g⟩
    · exact e.1 h
    · have eq := congrArg rank (e.2 h)
      rcases g with g|g <;> omega
  have tri : A.CliqueFree 3 := by
    have core := lift_triangle P l rank good (R P) (fun _ _ => Iff.rfl)
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
    · exact core {a,b,c} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    · exact no a b ac bc ab
    · exact no a c ab bc ac
    · exact bc
    · exact no b c ab ac bc
    · exact ac
    · exact ab
    · exact ab
  apply transfer_bound A tri 33
  · intro I hi
    have left : (R P).IsIndepSet (I.toLeft : Set (X × Fin 3)) := by
      intro x hx y hy hne h
      exact hi (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun e => hne (Sum.inl.inj e)) h
    have card := card_toLeft_add_card_toRight (u := I)
    by_cases occurs : I.toRight.Nonempty
    · obtain ⟨u,hu⟩ := occurs
      have avoid (x : X × Fin 3) (hx : x ∈ I.toLeft) : ¬ D x.1 :=
        fun h => hi (mem_toLeft.mp hx) (mem_toRight.mp hu) (by simp) h
      have left' : (R Q).IsIndepSet (I.toLeft : Set (X × Fin 3)) := by
        intro x hx y hy hne h
        rcases h with h | h
        · rcases cut x.1 y.1 h with a|a|a
          · exact left hx hy hne (Or.inl a)
          · exact avoid x hx a
          · exact avoid y hy a
        · exact left hx hy hne (Or.inr h)
      have w := lift_weight Q l rank inj prof' (R Q) (fun _ _ => Iff.rfl) I.toLeft left'
      have ucard := card_le_univ I.toRight
      rw [Fintype.card_unit] at ucard
      omega
    · have w := lift_weight P l rank inj prof (R P) (fun _ _ => Iff.rfl) I.toLeft left
      rw [not_nonempty_iff_eq_empty.mp occurs,card_empty] at card
      omega
  · simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] using hn

/-- The final singleton raises the order to 247 without exceeding 33. -/
theorem within247 {n : ℕ} (hn : n ≤ 247) : Erdos151.H n ≤ 33 := by
  obtain ⟨G,g,hg,bg⟩ := block25
  obtain ⟨P,Q,l,D,hp,sep,cut,p,q⟩ := tail7
  have u := labels_sum G G g g hg hg
  have v := labels_sum G P g l hg hp
  have good := labels_sum _ _ _ _ u v
  have a := keep_right G P Q g l D sep cut
  have b := keep_right (G ⊕g G) (G ⊕g P) (G ⊕g Q) (Sum.elim g g)
    (Sum.elim g l) (Sum.elim (fun _ : Fin 25 => False) D) a.1 a.2
  have s := triple_bound G (G ⊕g P) g (Sum.elim g l) bg (profile_sum G P g l bg p)
  have t := triple_bound G (G ⊕g Q) g (Sum.elim g l) bg (profile_sum G Q g l bg q)
  apply plus_point _ _ _ _ good b.1 b.2 s t
  simpa only [Fintype.card_sum,Fintype.card_fin] using hn

end Witness34

/- An induced-set bound for the ordinary independence number at order 248. -/
namespace Alpha34
open SimpleGraph Finset
open scoped Classical

/- Order and degree bounds for induced subgraphs with small independence number.
   All edge counts in this section count ordered pairs. -/
variable {n : ℕ}

private noncomputable def nb (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
  S.filter (G.Adj v)

private noncomputable def deg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
  (nb G S v).card

private noncomputable def cnt (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ∑ v ∈ S, deg G S v

private noncomputable def rest (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
  S \ insert v (nb G S v)

private def Cap (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (j : ℕ) : Prop :=
  ∀ J ⊆ S, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ j

private def NoTri (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bef1012e776036bc39043545138ad421ee628c4c/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean#L885-L941 (via LTS Wiki)
-- Adapted from the parent's ordered-edge accounting in marked_budget.
private lemma cost_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
    (h : Disjoint A B) (x : Fin n) : deg G (A ∪ B) x = deg G A x + deg G B x := by
  unfold deg nb
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

private lemma cut_symm (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
  simp only [deg, nb, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  exact if_congr (G.adj_comm x y) rfl rfl

private lemma count_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
    (h : Disjoint A B) :
    cnt G (A ∪ B) = cnt G A + cnt G B + 2 * (∑ x ∈ A, deg G B x) := by
  unfold cnt
  rw [sum_union h]
  simp only [cost_join G h, sum_add_distrib]
  rw [cut_symm G B A]
  omega

private lemma cnt_mono (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (st : S ⊆ T) :
    cnt G S ≤ cnt G T := by
  refine le_trans (b := ∑ x ∈ S, deg G T x) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg st (fun _ _ _ => Nat.zero_le _))
  intro x _
  exact card_le_card (filter_subset_filter _ st)

private lemma remove_set (G : SimpleGraph (Fin n)) {H S : Finset (Fin n)} (h : H ⊆ S) :
    cnt G (S \ H) + 2*(∑ x ∈ H, deg G S x) = cnt G S + cnt G H := by
  have dj : Disjoint H (S \ H) := disjoint_sdiff_self_right
  have eq : H ∪ (S \ H) = S := union_sdiff_of_subset h
  have c := count_join G dj
  rw [eq] at c
  have m : (∑ x ∈ H, deg G S x) = cnt G H + ∑ x ∈ H, deg G (S \ H) x := by
    unfold cnt
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← cost_join G dj,eq]
  omega

private lemma squares (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ v ∈ S, ∑ x ∈ nb G S v, deg G S x) =
    ∑ x ∈ S, deg G S x * deg G S x := by
  unfold nb
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have eq (v) : (if G.Adj v x then deg G S x else 0) =
      (if G.Adj x v then deg G S x else 0) := if_congr (G.adj_comm v x) rfl rfl
  simp_rw [eq]
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

private lemma root_out (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    v ∉ nb G S v := fun h => (mem_filter.mp h).2.ne rfl

private lemma cnt_insert (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ S) : cnt G (insert v S) = cnt G S + 2 * deg G S v := by
  have c := count_join G (show Disjoint {v} S from disjoint_singleton_left.mpr hv)
  have z : cnt G {v} = 0 := by simp [cnt, deg, nb]
  simpa only [z, zero_add, sum_singleton, singleton_union] using c

private lemma cnt_even (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2 ∣ cnt G S := by
  induction S using Finset.induction_on with
  | empty => simp [cnt]
  | @insert v S hv ih =>
    rw [cnt_insert G S v hv]
    omega

private lemma size_rest (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
    (hv : v ∈ S) : (rest G S v).card + (deg G S v + 1) = S.card := by
  have t := card_sdiff_add_card_eq_card (insert_subset hv (show nb G S v ⊆ S from filter_subset _ _))
  rw [card_insert_of_notMem (root_out G S v)] at t
  exact t

private lemma cap_rest (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {j : ℕ}
    (h : Cap G S (j+1)) (v : Fin n) (hv : v ∈ S) : Cap G (rest G S v) j := by
  intro J sub ind
  have ex (x) (hx : x ∈ J) : x ∉ insert v (nb G S v) := (mem_sdiff.mp (sub hx)).2
  have inc : J ⊆ S := sub.trans sdiff_subset
  have miss : v ∉ J := fun hv' => ex v hv' (mem_insert_self _ _)
  have non (x) (hx : x ∈ J) : ¬ G.Adj v x :=
    fun e => ex x hx (mem_insert_of_mem (mem_filter.mpr ⟨inc hx, e⟩))
  have b := h (insert v J) (insert_subset hv inc) (by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl | hxi
    · rcases mem_insert.mp hy with rfl | hyi
      · exact e.ne rfl
      · exact non _ hyi e
    rcases mem_insert.mp hy with rfl | hyi
    · exact non _ hxi e.symm
    · exact ind _ hxi _ hyi e)
  rw [card_insert_of_notMem miss] at b
  omega

private lemma degree_of_tri (G : SimpleGraph (Fin n)) {A : Finset (Fin n)}
    {j : ℕ} (ht : NoTri G A) (h : Cap G A j) (v : Fin n) (hv : v ∈ A) :
    deg G A v ≤ j := by
  apply h (nb G A v) (filter_subset _ _)
  intro x hx y hy e
  obtain ⟨xs,vx⟩ := mem_filter.mp hx
  obtain ⟨ys,vy⟩ := mem_filter.mp hy
  exact ht _ hv _ xs _ ys ⟨vx,vy,e⟩

private lemma tri_step (G : SimpleGraph (Fin n)) (j b : ℕ)
    (ih : ∀ S, NoTri G S → Cap G S j → S.card ≤ b) (A : Finset (Fin n))
    (ht : NoTri G A) (h : Cap G A (j+1)) : A.card ≤ b + (j+1) + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
  · simp
  have sub : rest G A v ⊆ A := sdiff_subset
  have t := ih (rest G A v) (fun _ x _ y _ z => ht _ (sub x) _ (sub y) _ (sub z))
    (cap_rest G h v hv)
  have d := degree_of_tri G ht h v hv
  have z := size_rest G A v hv
  omega

/-- The triangle-free form of R(3,4) ≤ 9, on an arbitrary induced set. -/
theorem ramsey {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ht : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z))
    (h : ∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 3) : A.card ≤ 8 := by
  have zero (S : Finset (Fin n)) (_ : NoTri G S) (hz : Cap G S 0) : S.card ≤ 0 := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · simp
    have b := hz {v} (singleton_subset_iff.mpr hv) (by simp)
    simp at b
  have one := tri_step G 0 0 zero
  have two := tri_step G 1 2 one
  have nine := tri_step G 2 5 two A ht h
  by_contra! bad
  have order : A.card = 9 := by omega
  have reg (v) (hv : v ∈ A) : deg G A v = 3 := by
    have sub : rest G A v ⊆ A := sdiff_subset
    have t := two (rest G A v) (fun _ x _ y _ z => ht _ (sub x) _ (sub y) _ (sub z))
      (cap_rest G (j := 2) h v hv)
    have d := degree_of_tri G ht h v hv
    have z := size_rest G A v hv
    omega
  have parity := cnt_even G A
  have size : cnt G A = 27 := by
    calc cnt G A = ∑ _v ∈ A, 3 := sum_congr rfl reg
         _ = 27 := by rw [sum_const, smul_eq_mul, order]
  omega

/-- The complementary R(4,3) bound. -/
theorem small {n : ℕ} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (A : Finset (Fin n))
    (h : ∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 2) : A.card ≤ 8 := by
  apply ramsey Gᶜ A
  · intro x hx y hy z hz tri
    have ct : Gᶜ.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr tri
    have ind : G.IsNIndepSet 3 {x,y,z} := by simpa only [isNClique_compl] using ct
    have b := h {x,y,z} (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
      (fun a ha b hb e => ind.isIndepSet ha hb e.ne e)
    rw [ind.card_eq] at b
    omega
  · intro J _ ind
    have cl : G.IsClique (J : Set (Fin n)) := by
      rw [← isIndepSet_compl]
      exact fun x hx y hy _ => ind x hx y hy
    by_contra! bad
    exact (CliqueFree.mono (show 4 ≤ J.card by omega) h4) J ⟨cl,rfl⟩

private lemma remove_vertex (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
    (hv : v ∈ S) :
    cnt G (rest G S v) + 2*(∑ x ∈ nb G S v, deg G S x) = cnt G S + cnt G (nb G S v) := by
  unfold rest
  have b := remove_set G (insert_subset hv (show nb G S v ⊆ S from filter_subset _ _))
  rw [sum_insert (root_out G S v), cnt_insert _ _ _ (root_out G S v)] at b
  have d : deg G (nb G S v) v = deg G S v := by
    unfold deg nb
    rw [filter_filter]
    simp
  rw [d] at b
  omega

private lemma total_remove (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ v ∈ S, cnt G (rest G S v)) + 2*(∑ v ∈ S, deg G S v * deg G S v) =
      S.card * cnt G S + ∑ v ∈ S, cnt G (nb G S v) := by
  have b := sum_congr (show S = S from rfl) (remove_vertex G S)
  simp only [sum_add_distrib, ← mul_sum, squares, sum_const, smul_eq_mul] at b
  exact b

private lemma link_tri (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (S : Finset (Fin n)) (v : Fin n) : NoTri G (nb G S v) := by
  intro x hx y hy z hz tri
  have t : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr tri
  apply h4 (insert v {x,y,z}) (t.insert ?_)
  intro w hw
  have all : {x,y,z} ⊆ nb G S v :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  exact (mem_filter.mp (all hw)).2

private lemma link_cap (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    {S : Finset (Fin n)} {j : ℕ} (h : Cap G S j) (v : Fin n) :
    cnt G (nb G S v) ≤ deg G S v * j := by
  have sub : nb G S v ⊆ S := filter_subset _ _
  have cap : Cap G (nb G S v) j := fun J st => h J (st.trans sub)
  calc cnt G (nb G S v) ≤ ∑ _ ∈ nb G S v, j :=
         sum_le_sum (degree_of_tri G (link_tri G h4 S v) cap)
       _ = deg G S v * j := by rw [sum_const, smul_eq_mul]; rfl

/- Set d to the number of ordered edges and r to the order. A row at cap j
   bounds 4r² by b r + a d for every induced graph of independence at most j.
   The children at v omit the whole closed neighbourhood of v. We sum the
   preceding row over them and use Cauchy–Schwarz on both remaining orders
   and degrees. This keeps every calculation integral, even for empty sets. -/
private def Row (G : SimpleGraph (Fin n)) (j a b : ℕ) : Prop :=
  ∀ S, Cap G S j → 4 * S.card * S.card ≤ b * S.card + a * cnt G S

private lemma initial (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) : Row G 3 4 36 := by
  intro S h
  have b (v : Fin n) (hv : v ∈ S) : 4 * S.card ≤ 36 + 4 * deg G S v := by
    have t := small G h4 (rest G S v) (cap_rest G (j := 2) h v hv)
    have z := size_rest G S v hv
    omega
  have y := sum_le_sum (s := S) b
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at y
  unfold cnt
  linarith only [y]

private lemma sq_sum (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ v ∈ S, f v) * (∑ v ∈ S, f v) ≤ S.card * (∑ v ∈ S, f v * f v) := by
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,sq] using
    sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f

private lemma moments (G : SimpleGraph (Fin n)) {j a b : ℕ} (prev : Row G j a b)
    (S : Finset (Fin n)) (h : Cap G S (j+1)) :
    let r := S.card
    let d := cnt G S
    let l := ∑ v ∈ S, (rest G S v).card
    let y := ∑ v ∈ S, cnt G (nb G S v)
    l + d + r = r*r ∧ 4*l*l + 2*a*d*d ≤ b*r*l + a*(r*r*d + r*y) := by
  let f (v) := (rest G S v).card
  let l := ∑ v ∈ S, f v
  let d := cnt G S
  let r := S.card
  let y := ∑ v ∈ S, cnt G (nb G S v)
  let p := ∑ v ∈ S, f v * f v
  let q := ∑ v ∈ S, deg G S v * deg G S v
  let e := ∑ v ∈ S, cnt G (rest G S v)
  have tot : e + 2*q = r*d + y := total_remove G S
  have cs1 : l*l ≤ r*p := sq_sum S f
  have cs2 : d*d ≤ r*q := sq_sum S (deg G S)
  have base : 4*p ≤ b*l + a*e := by
    unfold p l e
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_assoc]
    exact prev _ (cap_rest G h v hv)
  constructor
  · have eq := sum_congr (show S = S from rfl) (size_rest G S)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at eq
    change l + d + r = r*r
    rw [add_assoc]
    exact eq
  · calc 4*l*l + 2*a*d*d = 4*(l*l) + (2*a)*(d*d) := by ring
         _ ≤ 4*(r*p) + (2*a)*(r*q) :=
           Nat.add_le_add (Nat.mul_le_mul_left _ cs1) (Nat.mul_le_mul_left _ cs2)
         _ = r*(4*p) + (2*a)*(r*q) := by ring
         _ ≤ r*(b*l + a*e) + (2*a)*(r*q) :=
           Nat.add_le_add_right (Nat.mul_le_mul_left _ base) _
         _ = b*r*l + a*r*(e+2*q) := by ring
         _ = b*r*l + a*(r*r*d + r*y) := by rw [tot]; ring

/-- The scalar form uses total degree d, total link count y, and four times
    the sum of the orders remaining after deletion, z. -/
private def Test (j a b A B : ℤ) : Prop :=
  ∀ r d y z : ℤ, 0 < r → 0 ≤ d → d ≤ r*33 → y+d ≤ r*266 → y ≤ d*j →
    z*z - (b*r+a*d)*z + 4*a*(d*d-r*d-r*y) ≤ 0 →
      z < (B-4)*r + (A-4)*d

private lemma apply_test {j a b A B r d y l : ℕ}
    (t : Test j a b A B) (hr : 0 < r) (hd : d ≤ r*33)
    (hy : y+d ≤ r*266) (hjy : y ≤ d*j)
    (eq : l+d+r = r*r)
    (ineq : 4*l*l + 2*a*d*d ≤ b*r*l + a*(r*r*d + r*y)) :
    4*r*r < B*r + A*d := by
  have e : (l : ℤ)+d+r = (r : ℤ)*r := by exact_mod_cast eq
  have m : 4*(l : ℤ)*l + 2*(a : ℤ)*d*d ≤
      (b : ℤ)*r*l + (a : ℤ)*((r : ℤ)*r*d + (r : ℤ)*y) := by exact_mod_cast ineq
  have f := t r d y (4*(l : ℤ)) (by exact_mod_cast hr) (by omega)
    (by exact_mod_cast hd) (by exact_mod_cast hy) (by exact_mod_cast hjy) (by
      have aux := congrArg (fun x : ℤ => (a : ℤ)*d*x) e
      linarith only [m,aux])
  have h : 4*(r : ℤ)*r < (B : ℤ)*r + (A : ℤ)*d := by
    linarith only [f,e]
  exact_mod_cast h

private def Limits (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S v, deg G S v ≤ 33 ∧ deg G S v + cnt G (nb G S v) ≤ 266

private lemma strict (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (lim : Limits G) {j a b A B : ℕ}
    (prev : Row G j a b) (t : Test (j+1 : ℕ) a b A B)
    (S : Finset (Fin n)) (ne : S.Nonempty) (h : Cap G S (j+1)) :
    4*S.card*S.card < B*S.card + A*cnt G S := by
  have m := moments G prev S h
  have d : cnt G S ≤ S.card * 33 := by
    have z := sum_le_sum (s := S) (fun v _ => (lim S v).1)
    rw [sum_const, smul_eq_mul] at z
    exact z
  have y : (∑ v ∈ S, cnt G (nb G S v)) + cnt G S ≤ S.card * 266 := by
    have z := sum_le_sum (s := S) (fun v _ => (lim S v).2)
    rw [sum_add_distrib, sum_const, smul_eq_mul, add_comm] at z
    exact z
  have yj : (∑ v ∈ S, cnt G (nb G S v)) ≤ cnt G S * (j+1) := by
    have z := sum_le_sum (s := S) (fun v _ => link_cap G h4 h v)
    rw [← sum_mul] at z
    exact z
  exact apply_test t (card_pos.mpr ne) d y yj m.1 m.2

private lemma advance (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (lim : Limits G) {j a b A B : ℕ}
    (prev : Row G j a b) (t : Test (j+1 : ℕ) a b A B) :
    Row G (j+1) A B := by
  intro S h
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  exact (strict G h4 lim prev t S ne h).le

/- To establish each new row, suppose z is at least w = (B−4)r + (A−4)d.
   The first product compares the polynomial in Test at z and at w. The last
   square completes the square in d, using y ≤ j d through j = 10, then
   y + d ≤ 266 r. At j = 14 we expand instead about the endpoint d = 33 r.
   The final row has slope zero, hence gives an upper bound on the order. -/
private lemma row4 : Test 4 4 36 6 51 := by
  intro r d y z hr _hd hd _hy hjy h
  by_contra! big
  have inc : 0 ≤ (z - (47*r+2*d)) * (z + (47*r+2*d) - (36*r+4*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
    sq_nonneg (24*d-152*r)]

private lemma row5 : Test 5 6 51 7 76 := by
  intro r d y z hr _hd hd _hy hjy h
  by_contra! big
  have inc : 0 ≤ (z - (72*r+3*d)) * (z + (72*r+3*d) - (51*r+6*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
    sq_nonneg (30*d-297*r)]

private lemma row6 : Test 6 7 76 8 105 := by
  intro r d y z hr _hd hd _hy hjy h
  by_contra! big
  have inc : 0 ≤ (z - (101*r+4*d)) * (z + (101*r+4*d) - (76*r+7*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
    sq_nonneg (32*d-399*r)]

private lemma row7 : Test 7 8 105 9 138 := by
  intro r d y z hr _hd hd _hy hjy h
  by_contra! big
  have inc : 0 ≤ (z - (134*r+5*d)) * (z + (134*r+5*d) - (105*r+8*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
    sq_nonneg (34*d-513*r)]

private lemma row8 : Test 8 9 138 10 176 := by
  intro r d y z hr _hd hd _hy hjy h
  by_contra! big
  have inc : 0 ≤ (z - (172*r+6*d)) * (z + (172*r+6*d) - (138*r+9*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
    sq_nonneg (36*d-636*r)]

private lemma row9 : Test 9 10 176 11 218 := by
  intro r d y z hr _hd hd _hy hjy h
  by_contra! big
  have inc : 0 ≤ (z - (214*r+7*d)) * (z + (214*r+7*d) - (176*r+10*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
    sq_nonneg (38*d-776*r)]

private lemma row10 : Test 10 11 218 12 264 := by
  intro r d y z hr _hd hd _hy hjy h
  by_contra! big
  have inc : 0 ≤ (z - (260*r+8*d)) * (z + (260*r+8*d) - (218*r+11*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
    sq_nonneg (40*d-928*r)]

private lemma row11 : Test 11 12 264 12 336 := by
  intro r d y z hr _hd hd hy _hjy h
  by_contra! big
  have inc : 0 ≤ (z - (332*r+8*d)) * (z + (332*r+8*d) - (264*r+12*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
    sq_nonneg (32*d-784*r)]

private lemma row12 : Test 12 12 336 12 414 := by
  intro r d y z hr _hd hd hy _hjy h
  by_contra! big
  have inc : 0 ≤ (z - (410*r+8*d)) * (z + (410*r+8*d) - (336*r+12*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
    sq_nonneg (32*d-1048*r)]

private lemma row13 : Test 13 12 414 12 500 := by
  intro r d y z hr _hd hd hy _hjy h
  by_contra! big
  have inc : 0 ≤ (z - (496*r+8*d)) * (z + (496*r+8*d) - (414*r+12*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
    sq_nonneg (32*d-1328*r)]

private lemma row14 : Test 14 12 500 0 992 := by
  intro r d y z hr _hd hd hy _hjy h
  by_contra! big
  have inc : 0 ≤ (z - (988*r-4*d)) * (z + (988*r-4*d) - (500*r+12*d)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
    sq_nonneg (d-33*r),
    mul_le_mul_of_nonneg_left hd hr.le]

/-- The degree and link budgets on 248 or more vertices force an independent
    set of at least 15 vertices. -/
theorem large {n : ℕ} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) (hn : 248 ≤ n)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 33)
    (link : ∀ v, (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 266) :
    15 ≤ G.indepNum := by
  have lim : Limits G := by
    intro S v
    have sub : nb G S v ⊆ nb G univ v := filter_subset_filter _ (subset_univ _)
    have d : deg G S v ≤ deg G univ v := card_le_card sub
    exact ⟨d.trans (hd v), (Nat.add_le_add d (cnt_mono G sub)).trans (link v)⟩
  have h3row := initial G h4
  have h4row : Row G 4 6 51 := advance G h4 lim h3row row4
  have h5row : Row G 5 7 76 := advance G h4 lim h4row row5
  have h6row : Row G 6 8 105 := advance G h4 lim h5row row6
  have h7row : Row G 7 9 138 := advance G h4 lim h6row row7
  have h8row : Row G 8 10 176 := advance G h4 lim h7row row8
  have h9row : Row G 9 11 218 := advance G h4 lim h8row row9
  have h10row : Row G 10 12 264 := advance G h4 lim h9row row10
  have h11row : Row G 11 12 336 := advance G h4 lim h10row row11
  have h12row : Row G 12 12 414 := advance G h4 lim h11row row12
  have h13row : Row G 13 12 500 := advance G h4 lim h12row row13
  by_contra! smallInd
  have cap : Cap G univ 14 := by
    intro J _ ind
    have t : G.IsIndepSet (J : Set (Fin n)) := fun x hx y hy _ => ind x hx y hy
    exact t.card_le_indepNum.trans (by omega)
  have ne : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by
    rw [card_univ,Fintype.card_fin]
    omega)
  have bad := strict G h4 lim h13row (A := 0) (B := 992) row14 univ ne cap
  rw [card_univ, Fintype.card_fin, zero_mul, add_zero] at bad
  exact (not_lt_of_ge (Nat.mul_le_mul_right n (show 992 ≤ 4*n by omega))) bad

end Alpha34

namespace Cost34

/- P measures four times E + 4M, with E and M the numbers of unordered
edges and marked edges.  The local edge counts f and g below are ordered.
The ratio a / b is the coefficient of the deletion identity. -/
def P (s r : ℕ) : ℤ :=
  if s = 3 then 10 * (r : ℤ) * (r - 9 : ℤ)
  else if s = 4 then 4 * (r : ℤ)^2 + 136 * r - 3850
  else if s = 5 then (r : ℤ)^2 + 372 * r - 11402
  else if s = 6 then 480 * (r : ℤ) - 18204
  else 480 * (r : ℤ) - 4320 * s + 7776

def a (s : ℕ) : ℤ :=
  if s = 4 then 2 else if s = 5 then 3 else if s = 6 then 12 else 1

def b (s : ℕ) : ℤ :=
  if s = 5 then 2 else if s = 6 then 11 else 1

lemma a_pos (s : ℕ) : 0 < a s := by
  unfold a
  split_ifs <;> decide

lemma b_pos (s : ℕ) : 0 < b s := by
  unfold b
  split_ifs <;> decide

lemma empty (s : ℕ) (hs : 3 ≤ s) : P s 0 ≤ 0 := by
  unfold P
  split_ifs <;> norm_num
  omega

lemma tail_eq (s r : ℕ) (hs : 7 ≤ s) :
    P s r = 480 * (r : ℤ) - 4320 * s + 7776 := by
  unfold P
  split_ifs <;> omega

lemma base_eq (r : ℕ) : P 3 r = 10 * (r : ℤ) * ((r : ℤ) - 9) := by
  rfl

-- A concave quadratic is bounded below by its smaller endpoint value.
lemma endpoints (A B C t u : ℤ) (ha : 0 ≤ A) (ht : 0 ≤ t) (hu : t ≤ u)
    (hc : 0 ≤ C) (he : 0 ≤ C + B * u - A * u^2) :
    0 ≤ C + B * t - A * t^2 := by
  by_cases hb : 0 ≤ B - A * t
  · linarith only [hc, mul_nonneg ht hb]
  have hk : 0 ≤ A * t + A * u - B := by
    linarith only [hb, mul_nonneg ha (ht.trans hu)]
  linarith only [he, mul_nonneg (sub_nonneg.mpr hu) hk]

-- Complete two squares, retaining integral coefficients in the certificate.
set_option maxHeartbeats 800000 in
lemma quadratic (A B C D E K r h : ℤ) (ha : 0 < A) (hd : 0 < 4*A*C - B^2)
    (hk : 0 ≤ (4*A*C - B^2)*K - C*D^2 + B*D*E - A*E^2) :
    0 ≤ A*r^2 + B*r*h + C*h^2 + D*r + E*h + K := by
  have hp : 0 < 4*A := mul_pos (by decide) ha
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos hp hd)
  calc
    0 ≤ (4*A*C - B^2) * (2*A*r + B*h + D)^2 +
        ((4*A*C - B^2)*h + 2*A*E - B*D)^2 +
        4*A*((4*A*C - B^2)*K - C*D^2 + B*D*E - A*E^2) :=
      add_nonneg (add_nonneg (mul_nonneg hd.le (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg hp.le hk)
    _ = _ := by ring

-- The three degree caps give two positive quadratic forms each.
set_option maxHeartbeats 800000 in
lemma four (r h t f g : ℤ) (ht : 0 ≤ t) (hd : h + t ≤ 13)
    (hf : f ≤ 4*h) (hg : 2*g ≤ 2*f + t*t) :
    1 * (4*r^2 + 136*r - 3850) + 2 * (2*f + 8*g) + (2-1)*2*r*(5*h+t) ≤
      2 * (10*(r-1-h)*(r-1-h-9) + 20*h*h + 4*(h+1)*t) := by
  have h0 := quadratic 8 (-25) 30 (-178) 70 2025 r h (by decide) (by decide) (by decide)
  have h1 := quadratic 8 (-24) 22 (-191) 222 1401 r h (by decide) (by decide) (by decide)
  have hx := endpoints 8 (8*(h+1) - 2*r)
    (2*(8*r^2 - 25*r*h + 30*h^2 - 178*r + 70*h + 2025))
    t (13-h) (by decide) ht (by omega) (by linarith only [h0]) (by linarith only [h1])
  linarith only [hf, hg, hx]

set_option maxHeartbeats 800000 in
lemma five (r h t f g : ℤ) (ht : 0 ≤ t) (hd : h + t ≤ 19)
    (hf : f ≤ 5*h) (hg : 2*g ≤ 2*f + t*t) :
    2 * (r^2 + 372*r - 11402) + 3 * (2*f + 8*g) + (3-2)*2*r*(5*h+t) ≤
      3 * (4*(r-1-h)^2 + 136*(r-1-h) - 3850 + 20*h*h + 4*(h+1)*t) := by
  have h0 := quadratic 5 (-17) 36 (-180) (-267) 5429 r h (by decide) (by decide) (by decide)
  have h1 := quadratic 5 (-16) 24 (-199) 69 3377 r h (by decide) (by decide) (by decide)
  have hx := endpoints 12 (12*(h+1) - 2*r)
    (2*(5*r^2 - 17*r*h + 36*h^2 - 180*r - 267*h + 5429))
    t (19-h) (by decide) ht (by omega) (by linarith only [h0]) (by linarith only [h1])
  linarith only [hf, hg, hx]

set_option maxHeartbeats 800000 in
lemma six (r h t f g : ℤ) (ht : 0 ≤ t) (hd : h + t ≤ 26)
    (hf : f ≤ 6*h) (hg : g ≤ 6*(h+t)) :
    11 * (480*r - 18204) + 12 * (2*f + 8*g) + (12-11)*2*r*(5*h+t) ≤
      12 * ((r-1-h)^2 + 372*(r-1-h) - 11402 + 20*h*h + 4*(h+1)*t) := by
  have h0 := quadratic 6 (-17) 126 (-420) (-2580) 29484 r h (by decide) (by decide) (by decide)
  have h1 := quadratic 3 (-8) 51 (-223) (-846) 11310 r h (by decide) (by decide) (by decide)
  have hx := endpoints 0 (48*(h+1) - 2*r - 576)
    (2*(6*r^2 - 17*r*h + 126*h^2 - 420*r - 2580*h + 29484))
    t (26-h) (by decide) ht (by omega) (by linarith only [h0]) (by linarith only [h1])
  linarith only [hf, hg, hx]

-- At the transition from six to seven the allowable cost is 4*1065.
-- Parity of the ordered edge count f gives the last rounding step.
set_option maxHeartbeats 800000 in
lemma seven (h t f g : ℤ) (ht : 0 ≤ t) (hd : h + t ≤ 32)
    (hf : f ≤ 7*h) (hm : 2*f ≤ h*h) (hg : g ≤ 7*(h+t)) (he : Even f) :
    480*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g ≤ 4260 := by
  have hx : 480*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g < 4264 := by
    by_cases hb : 13 ≤ h
    · linarith only [hf, hg, sq_nonneg (4*h-55), mul_nonneg (sub_nonneg.mpr hb) ht]
    · have hprod := mul_nonneg (show 0 ≤ 13-h by omega) (show 0 ≤ 32-h-t by omega)
      linarith only [hm, hg, sq_nonneg (15*h-178), hprod]
  obtain ⟨k, hk⟩ := he
  have heq : 480*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g =
      4*(120*(h+1) - 5*h*h - (h+1)*t + k + 2*g) := by
    rw [hk]
    ring
  omega

-- For all subsequent caps split according to the total residual degree.
set_option maxHeartbeats 800000 in
lemma later (h t f g : ℤ) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hm : 2*f ≤ h*h) (hg : 2*g ≤ 2*f + t*t) (hB : g + 3*h + t ≤ 265) :
    480*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g ≤ 4320 := by
  by_cases hd : h + t ≤ 28
  · have hx := endpoints 4 (4*(h+1)) (3840 - 480*h + 15*h^2)
      t (28-h) (by decide) ht (by omega)
      (by linarith only [sq_nonneg (h-16)])
      (by linarith only [sq_nonneg (7*h-74)])
    linarith only [hm, hg, hx]
  · have hx := mul_nonneg (show 0 ≤ h+3 by omega) (show 0 ≤ t+h-29 by omega)
    linarith only [hm, hB, hx, sq_nonneg (15*h-176)]

set_option maxHeartbeats 1000000 in
lemma step (s r h t f g : ℕ) (hs : 4 ≤ s) (hr : h+1 ≤ r) (hd : h+t ≤ 32)
    (h4 : s=4 → h+t ≤ 13) (h5 : s=5 → h+t ≤ 19) (h6 : s=6 → h+t ≤ 26)
    (hf : f ≤ s*h) (hm : 2*f ≤ h*h) (hg : g ≤ s*(h+t)) (ht : 2*g ≤ 2*f+t*t)
    (hB : g+3*h+t ≤ 265) (he : Even f) :
    b s * P s r + a s * (2*(f:ℤ) + 8*g) + (a s - b s) * 2*r*(5*(h:ℤ)+t) ≤
      a s * (P (s-1) (r-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t) := by
  have hr' : ((r-1-h : ℕ) : ℤ) = (r : ℤ) - 1 - h := by omega
  have ht' : 0 ≤ (t : ℤ) := by omega
  zify at hd hf hm hg ht hB
  rcases show s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 8 ≤ s by omega with
    rfl | rfl | rfl | rfl | hs8
  · have hx := four r h t f g ht' (by omega) hf ht
    rw [← hr'] at hx
    exact hx
  · have hx := five r h t f g ht' (by omega) hf ht
    rw [← hr'] at hx
    exact hx
  · have hx := six r h t f g ht' (by omega) hf hg
    rw [← hr'] at hx
    exact hx
  · have he' : Even (f : ℤ) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k, by omega⟩
    have hx := seven h t f g ht' hd hf hm hg he'
    change 1 * (480 * (r : ℤ) - 4320 * 7 + 7776) + 1 * (2*(f:ℤ) + 8*g) +
      (1-1) * 2*r*(5*(h:ℤ)+t) ≤
      1 * (480 * ((r-1-h : ℕ) : ℤ) - 18204 + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t)
    rw [hr']
    linarith only [hx]
  · have ha : a s = 1 := by unfold a; split_ifs <;> omega
    have hb : b s = 1 := by unfold b; split_ifs <;> omega
    have hs' : ((s-1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    have hx := later h t f g (by omega) ht' hm ht hB
    rw [ha, hb, tail_eq s r (by omega), tail_eq (s-1) (r-1-h) (by omega), hs', hr']
    linarith only [hx]

-- Compare the upper bound for the maximum independent set with the
-- deletion potential. The strict inequality already holds at n = 248.
set_option maxHeartbeats 500000 in
lemma root (n i E M : ℕ) (hn : 248 ≤ n) (hi : 15 ≤ i) (hj : i ≤ 33)
    (hu : E + 4*M + 4*i*i ≤ 13*n + 1240*i) :
    2 * (E : ℤ) + 8 * M < P (max 7 (33-i)) (n-i) := by
  have he : ((n-i : ℕ) : ℤ) = (n : ℤ) - i := by omega
  rw [tail_eq _ _ (le_max_left _ _), he]
  zify at hn hi hj hu
  by_cases hc : i ≤ 26
  · have hs : ((max 7 (33-i) : ℕ) : ℤ) = 33 - (i : ℤ) := by omega
    have hsq := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 15) hi
    rw [hs]
    linarith only [hu, hn, hi, hsq]
  · have hs : ((max 7 (33-i) : ℕ) : ℤ) = 7 := by omega
    rw [hs]
    linarith only [hu, hn, hj, sq_nonneg ((i : ℤ) - 33)]

end Cost34

namespace Mark34
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bef1012e776036bc39043545138ad421ee628c4c/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean
-- Reuse the counting conventions in marked_budget and cut_necessary.
-- The count of a set is the number of ordered adjacent pairs in it.
variable {n : ℕ}

noncomputable abbrev nb (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := S.filter (G.Adj v)
noncomputable abbrev deg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := (nb G S v).card
noncomputable abbrev cnt (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) := ∑ x ∈ S, deg G S x

noncomputable abbrev Apart (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

noncomputable abbrev NoTri (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

noncomputable abbrev marked (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : SimpleGraph (Fin n) := {
  Adj x y := G.Adj x y ∧ ∃ u ∈ I, G.Adj u x ∧ G.Adj u y
  symm := ⟨by
    rintro x y ⟨h,u,hu,hx,hy⟩
    exact ⟨h.symm,u,hu,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩ }
noncomputable abbrev MaxI (G : SimpleGraph (Fin n)) (S I : Finset (Fin n)) : Prop :=
  I ⊆ S ∧ Apart G I ∧ ∀ T ⊆ S, Apart G T → T.card ≤ I.card

lemma get_nb (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n)
    (hy : y ∈ nb H S x) : y ∈ S ∧ H.Adj x y := Finset.mem_filter.mp hy
lemma cost_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) (x : (Fin n)) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  unfold deg nb
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

lemma cut_symm (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
  simp only [deg, nb, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  exact if_congr (G.adj_comm x y) rfl rfl

lemma count_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) :
    cnt G (A ∪ B) = cnt G A + cnt G B + 2 * (∑ x ∈ A, deg G B x) := by
  unfold cnt
  rw [sum_union h]
  simp only [cost_join G h, sum_add_distrib]
  rw [cut_symm G B A]
  omega

lemma put_nb (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n)
    (hy : y ∈ S) (e : F.Adj x y) : y ∈ nb F S x := mem_filter.mpr ⟨hy,e⟩
lemma nb_sub (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    nb F S x ⊆ S := filter_subset _ _

lemma count_mono {P Q : SimpleGraph (Fin n)} (e : P ≤ Q) {A B : Finset (Fin n)} (h : A ⊆ B) :
    cnt P A ≤ cnt Q B := by
  refine le_trans (b := ∑ x ∈ A, deg Q B x) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
  intro x _
  apply card_le_card
  intro y hy
  obtain ⟨a,b⟩ := get_nb P A x y hy
  exact mem_filter.mpr ⟨h a,e b⟩

lemma count_split (M : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (h : H ⊆ S) :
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
lemma count_insert (G : SimpleGraph (Fin n)) {A : Finset (Fin n)} {x : (Fin n)} (hx : x ∉ A) :
    cnt G (insert x A) = cnt G A + 2 * deg G A x := by
  have h : Disjoint ({x} : Finset (Fin n)) A := disjoint_singleton_left.mpr hx
  have z : cnt G {x} = 0 := by
    unfold cnt
    rw [sum_singleton]
    simp [deg, nb]
  simpa only [singleton_union, z, zero_add, sum_singleton] using count_join G h

lemma mono_tri {G : SimpleGraph (Fin n)} {D E : Finset (Fin n)} (sub : D ⊆ E) (h : NoTri G E) : NoTri G D :=
  fun _ x _ y _ z => h _ (sub x) _ (sub y) _ (sub z)
lemma combine_free {G : SimpleGraph (Fin n)} {A J : Finset (Fin n)} (h : NoTri G A) (insert_apart : ∀ x ∈ J, NoTri G (insert x A))
    (indep : Apart G J) : NoTri G (A ∪ J) := by
  rintro x hx y hy z hz ⟨a,b,c⟩
  rcases mem_union.mp hx with p | p <;>
    rcases mem_union.mp hy with q | q <;> rcases mem_union.mp hz with r | r
  · exact h x p y q z r ⟨a,b,c⟩
  · exact insert_apart z r _ (mem_insert_of_mem p) _ (mem_insert_of_mem q)
      _ (mem_insert_self _ _) ⟨a,b,c⟩
  · exact insert_apart y q _ (mem_insert_of_mem p) _ (mem_insert_self _ _)
      _ (mem_insert_of_mem r) ⟨a,b,c⟩
  · exact indep _ q _ r c
  · exact insert_apart x p _ (mem_insert_self _ _) _ (mem_insert_of_mem q)
      _ (mem_insert_of_mem r) ⟨a,b,c⟩
  · exact indep _ p _ r b
  · exact indep _ p _ q a
  · exact indep _ p _ q a

lemma add_free {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x : Fin n} (free : NoTri G A)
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
lemma two_free {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {v x : Fin n} (hx : NoTri G (insert x A))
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
lemma choose_max (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ∃ I, MaxI G S I := by
  let A := S.powerset.filter (Apart G)
  have h : A.Nonempty := ⟨∅, by simp [A, Apart]⟩
  obtain ⟨I, hi, mx⟩ := exists_max_image A Finset.card h
  obtain ⟨sub, ind⟩ := mem_filter.mp hi
  exact ⟨I, mem_powerset.mp sub, ind, fun T ht hT =>
    mx T (mem_filter.mpr ⟨mem_powerset.mpr ht, hT⟩)⟩

lemma insert_apart {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} {v : (Fin n)}
    (hi : Apart G I) (hn : ∀ y ∈ I, ¬ G.Adj v y) : Apart G (insert v I) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hxi
  · rcases mem_insert.mp hy with rfl | hyi
    · exact e.ne rfl
    · exact hn y hyi e
  rcases mem_insert.mp hy with rfl | hyi
  · exact hn x hxi e.symm
  · exact hi x hxi y hyi e

lemma split_I {G : SimpleGraph (Fin n)} {S I : Finset (Fin n)} (h : MaxI G S I) :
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
lemma exchange {G : SimpleGraph (Fin n)} {S I : Finset (Fin n)} (h : MaxI G S I)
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
    refine insert_apart (insert_apart e0 (av ey)) ?_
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

lemma independent_cost {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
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
      refine insert_apart h.2.1 ?_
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

lemma to_transversal (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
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
-- Charge the old marks removed with H, then the new ones inside T.
lemma change_marks (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) (v : Fin n) (C : Finset (Fin n))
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
  have l := count_mono (le_refl M) sub
  have u := count_mono le (Subset.refl H)
  have hs : H ⊆ S := nb_sub M S v
  have p := count_split M H S hs
  change cnt M C ≤ cnt M (S \ H) at l
  omega

/-- Deleting a single vertex charges both orientations of at least one edge. -/
lemma avoid (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∃ T ⊆ S, Apart F T ∧ 2 * S.card ≤ 2 * T.card + cnt F S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Apart F S
    · exact ⟨S,Subset.rfl,h,Nat.le_add_right _ _⟩
    unfold Apart at h
    push Not at h
    obtain ⟨x,hx,y,hy,e⟩ := h
    obtain ⟨T,ts,it,c⟩ := ih _ (erase_ssubset hx)
    have eq := count_insert F (notMem_erase x S)
    rw [insert_erase hx] at eq
    have pos : 0 < deg F (S.erase x) x :=
      card_pos.mpr ⟨y,put_nb F _ _ _ (mem_erase.mpr ⟨e.ne.symm,hy⟩) e⟩
    have := card_erase_add_one hx
    exact ⟨T,ts.trans (erase_subset _ _),it,by omega⟩

lemma even_count (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Even (cnt F S) := by
  induction S using Finset.induction_on with
  | empty => simp [cnt]
  | @insert x A h ih =>
    rw [count_insert F h]
    exact ih.add (even_two_mul _)

/-- The edges of a link, written on the same vertex set in every summand. -/
lemma on_link (G F : SimpleGraph (Fin n)) (v : Fin n) :
    cnt F (nb G univ v) = ∑ x : Fin n, ∑ y : Fin n,
      if F.Adj x y ∧ G.Adj v x ∧ G.Adj v y then (1 : ℕ) else 0 := by
  unfold cnt deg nb
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases vx : G.Adj v x
  · rw [if_pos vx, filter_filter, card_filter]
    refine sum_congr rfl fun y _ => ?_
    exact if_congr (by simp only [vx, true_and, and_comm]) rfl rfl
  · simp [vx]

/-- If an edge is seen from m labels, its repeats cost at most 2(m−1). -/
lemma overlap_pair (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (x y : Fin n) :
    (∑ i ∈ I, if (marked G (I.erase i)).Adj x y ∧ G.Adj i x ∧ G.Adj i y
      then (1 : ℕ) else 0) + 2 * (if (marked G I).Adj x y then 1 else 0) ≤
    2 * ∑ i ∈ I, if G.Adj x y ∧ G.Adj i x ∧ G.Adj i y then 1 else 0 := by
  rw [← card_filter, ← card_filter]
  let D := I.filter fun i => (marked G (I.erase i)).Adj x y ∧ G.Adj i x ∧ G.Adj i y
  let S := I.filter fun i => G.Adj x y ∧ G.Adj i x ∧ G.Adj i y
  have ds : D ⊆ S := by
    intro i hi
    obtain ⟨a,b,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,b.1,c⟩
  have le := card_le_card ds
  change D.card + 2 * (if (marked G I).Adj x y then 1 else 0) ≤ 2 * S.card
  split
  next e =>
    obtain ⟨p,u,ui,q,r⟩ := e
    have pos : 0 < S.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨ui,p,q,r⟩⟩
    rcases D.eq_empty_or_nonempty with h | ⟨i,hi⟩
    · rw [h,card_empty]; omega
    obtain ⟨_,⟨_,j,hj,a,b⟩,_⟩ := mem_filter.mp hi
    have many : 1 < S.card := one_lt_card.mpr
      ⟨j,mem_filter.mpr ⟨(mem_erase.mp hj).2,p,a,b⟩,i,ds hi,(mem_erase.mp hj).1⟩
    omega
  next => omega

lemma swap_sum (I : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℕ) :
    (∑ i ∈ I, ∑ x, ∑ y, f i x y) = ∑ x, ∑ y, ∑ i ∈ I, f i x y := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma overlap (G : SimpleGraph (Fin n)) (I A : Finset (Fin n)) :
    (∑ i ∈ I, cnt (marked G (I.erase i)) (nb G univ i)) + 2 * cnt (marked G I) A ≤
    2 * ∑ i ∈ I, cnt G (nb G univ i) := by
  have m := count_mono (le_refl (marked G I)) (subset_univ A)
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 m) _) ?_
  have cm : cnt (marked G I) univ =
      ∑ x, ∑ y, if (marked G I).Adj x y then (1 : ℕ) else 0 := by
    simp only [cnt, deg, nb, card_filter]
  rw [cm]
  simp_rw [on_link]
  rw [swap_sum, swap_sum I (fun i x y =>
    if G.Adj x y ∧ G.Adj i x ∧ G.Adj i y then (1 : ℕ) else 0)]
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans (le_of_eq ?_) (overlap_pair G I x y)
  apply congrArg (fun t : ℕ => t + 2 * if (marked G I).Adj x y then 1 else 0)
  refine sum_congr rfl fun i _ => ?_
  split <;> rfl

lemma neighbourhood (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (S : Finset (Fin n)) (v : Fin n) : NoTri G (nb G S v) := by
  let L := nb G S v
  rintro x hx y hy z hz ⟨p,q,r⟩
  have t : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨p,q,r⟩
  apply h4 (insert v {x,y,z}) (t.insert ?_)
  intro w hw
  have all : {x,y,z} ⊆ L := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  exact (get_nb G S v w (all hw)).2

lemma duplicate_charge (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (tiny : ∀ T, NoTri G T → T.card ≤ 33) (I : Finset (Fin n)) (ind : Apart G I)
    (x : Fin n) (hx : x ∈ I) :
    2 * deg G univ x + 2 * I.card ≤ 68 + cnt (marked G (I.erase x)) (nb G univ x) := by
  obtain ⟨T,ts,it,pay⟩ := avoid (marked G (I.erase x)) (nb G univ x)
  have tf := mono_tri ts (neighbourhood G h4 univ x)
  have ext (y) (hy : y ∈ I.erase x) : NoTri G (insert y T) := by
    refine add_free tf ?_
    rintro a ha b hb ⟨ya,yb,ab⟩
    exact it a ha b hb ⟨ab,y,hy,ya,yb⟩
  have sep : Disjoint T (I.erase x) := disjoint_left.mpr fun y h hy =>
    ind x hx y (mem_erase.mp hy).2 (get_nb G univ x y (ts h)).2
  have size := tiny _ (combine_free tf ext
    (fun y hy z hz => ind y (mem_erase.mp hy).2 z (mem_erase.mp hz).2))
  rw [card_union_of_disjoint sep] at size
  have := card_erase_add_one hx
  change 2 * (nb G univ x).card + _ ≤ _
  omega

/-- Upper bound for the weighted edge count at a maximum independent set.
The overlap inequality charges every repeated mark before using the link budgets. -/
lemma upper (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (hd : ∀ v, deg G univ v ≤ 33)
    (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ 266)
    (tiny : ∀ T, NoTri G T → T.card ≤ 33) (I : Finset (Fin n)) (hi : MaxI G univ I) :
    cnt G (univ \ I) + 4 * cnt (marked G I) (univ \ I) + 4 * I.card * I.card ≤
      13 * n + 1240 * I.card := by
  have charge := sum_le_sum (s := I) (duplicate_charge G h4 tiny I hi.2.1)
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,
      sum_add_distrib, sum_const, smul_eq_mul] at charge
  have both := overlap G I (univ \ I)
  have links := sum_le_sum (s := I) (fun x _ => link x)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at links
  have total : cnt G univ ≤ n*33 := by
    simpa only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] using
      sum_le_sum (s := univ) (fun x _ => hd x)
  have cross := independent_cost h4 hi
  rw [card_univ, Fintype.card_fin] at cross
  have part := split_I hi
  linarith only [charge, both, links, total, cross, part]

/-- Each old degree appears once per marked neighbour in the deletion sum. -/
lemma reindex (M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (w : Fin n → ℕ) :
    (∑ v ∈ S, ∑ x ∈ nb M S v, w x) = ∑ x ∈ S, deg M S x * w x := by
  unfold nb
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have eq (v) : (if M.Adj v x then w x else 0) =
      (if M.Adj x v then w x else 0) := if_congr (M.adj_comm v x) rfl rfl
  simp_rw [eq]
  rw [← sum_filter, sum_const, smul_eq_mul]

lemma lost_edges (G M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
    (hv : v ∈ S) :
    let H := nb M S v
    let T := nb G S v \ H
    cnt G ((S \ H).erase v) + 2 * (∑ x ∈ H, deg G S x) + 2 * T.card =
      cnt G S + cnt G H := by
  intro H T
  have hv' : v ∈ S \ H := mem_sdiff.mpr ⟨hv,fun e => (get_nb M S v v e).2.ne rfl⟩
  have adj : nb G ((S \ H).erase v) v = T := by
    ext x
    simp only [nb, T, mem_filter, mem_erase, mem_sdiff]
    exact ⟨fun ⟨⟨_,a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨c.ne.symm,a,b⟩,c⟩⟩
  have e := count_insert G (notMem_erase v (S \ H))
  rw [insert_erase hv', deg, adj] at e
  have d := count_split G H S (nb_sub M S v)
  omega

/-- The two counts of the weighted degrees in the marked neighbourhoods
cancel. The extra term with coefficient a−b cancels against the total weight. -/
lemma average (M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (w : Fin n → ℕ)
    (ns : S.Nonempty) (P a b : ℤ) (bp : 0 < b)
    (one : ∀ v ∈ S, b * P + ((a-b)*2*S.card)*(w v) +
        4*a*(↑(∑ x ∈ nb M S v, w x) : ℤ) ≤
      a*(2*(↑(∑ x ∈ S, w x) : ℤ)) + 4*a*(↑(deg M S v * w v) : ℤ)) :
    P ≤ 2*(↑(∑ x ∈ S, w x) : ℤ) := by
  have q := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, reindex] at q
  have pos : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr ns
  apply le_of_mul_le_mul_left _ (mul_pos pos bp)
  linarith only [q]

/-- Weighted cost of a single child. All edge counts f and g are ordered. -/
lemma child_cost (a b P Q : ℤ) (ha : 0 < a) (r h t f g E M E' M' U V : ℕ)
    (point : b*P + a*(2*(f:ℤ) + 8*g) + (a-b)*2*r*(5*(h:ℤ)+t) ≤
      a*(Q + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t))
    (sm : Q ≤ 2*(↑(E' + 4*M') : ℤ))
    (e : E' + 2*U + 2*t = E + f)
    (m : M' + 2*V ≤ M + g) :
    b*P + ((a-b)*2*r)*(↑(h+t+4*h) : ℤ) + 4*a*(↑(U+4*V) : ℤ) ≤
      a*(2*(↑(E+4*M) : ℤ)) + 4*a*(↑(h*(h+t+4*h)) : ℤ) := by
  have e' : (E' : ℤ) + 2*U + 2*t = E + (f:ℤ) := by exact_mod_cast e
  have m' : (M' : ℤ) + 2*V ≤ M + (g:ℤ) := by exact_mod_cast m
  push_cast at sm ⊢
  linarith only [point, mul_le_mul_of_nonneg_left sm ha.le,
    congrArg (fun z : ℤ => a*z) e', mul_le_mul_of_nonneg_left m' ha.le]

/-- A is already chosen. S consists of candidates for the next point.
Every candidate still has a neighbour in the original independent set. -/
def Ready (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) (s : ℕ) : Prop :=
  Disjoint A S ∧ NoTri G A ∧ (∀ v ∈ S, NoTri G (insert v A)) ∧
    (∀ v ∈ S, ∃ w ∈ A, G.Adj v w) ∧ A.card + s = 33

lemma initial (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hi : MaxI G univ I) (m : I.card ≤ 33) :
    Ready G I (univ \ I) (33-I.card) := by
  have no : NoTri G I := by
    rintro x hx y hy z hz ⟨e,_⟩
    exact hi.2.1 x hx y hy e
  refine ⟨disjoint_sdiff_self_right,no,?_,?_,Nat.add_sub_of_le m⟩
  · intro v _
    refine add_free no ?_
    rintro x hx y hy ⟨_,_,e⟩
    exact hi.2.1 x hx y hy e
  · intro v hv
    by_contra! h
    have mx := hi.2.2 _ (subset_univ _) (insert_apart hi.2.1 h)
    rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at mx
    omega

lemma card_eq (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (hi : MaxI G univ I) :
    I.card = G.indepNum := by
  refine G.maximumIndepSet_card_eq_indepNum I ⟨?_,?_⟩
  · intro x hx y hy _
    exact hi.2.1 x hx y hy
  · intro J hj
    refine hi.2.2 J (subset_univ _) ?_
    intro x hx y hy e
    exact hj hx hy e.ne e

lemma cap {G : SimpleGraph (Fin n)} {s : ℕ} {A S : Finset (Fin n)}
    (tiny : ∀ T, NoTri G T → T.card ≤ 33) (q : Ready G A S s) :
    ∀ J ⊆ S, Apart G J → J.card ≤ s := by
  obtain ⟨ds,fa,ext,_,size⟩ := q
  intro J hjs ij
  have sm := tiny _ (combine_free fa (fun x hx => ext x (hjs hx)) ij)
  rw [card_union_of_disjoint (ds.mono_right hjs)] at sm
  omega

lemma child {G : SimpleGraph (Fin n)} {s : ℕ} {A S : Finset (Fin n)}
    (q : Ready G A S (s+1)) {v : Fin n} (hv : v ∈ S) :
    let H := nb (marked G A) S v
    let C := (S \ H).erase v
    Ready G (insert v A) C s ∧ C.card + 1 + H.card = S.card := by
  intro H C
  let M := marked G A
  obtain ⟨ds,_,ext,out,size⟩ := q
  have sub : C ⊆ S \ H := erase_subset _ _
  have mv : v ∉ A := fun e => Finset.disjoint_left.mp ds e hv
  refine ⟨⟨?_,ext v hv,?_,?_,?_⟩,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx cx
    rcases mem_insert.mp hx with e | ax
    · exact (mem_erase.mp cx).1 e
    · exact Finset.disjoint_left.mp ds ax (mem_sdiff.mp (sub cx)).1
  · intro x hx
    obtain ⟨xs,hn⟩ := mem_sdiff.mp (sub hx)
    exact two_free (ext x xs) (ext v hv) (fun e => hn (put_nb M S v x xs e))
  · intro x hx
    obtain ⟨w,hw,e⟩ := out x (mem_sdiff.mp (sub hx)).1
    exact ⟨w,mem_insert_of_mem hw,e⟩
  · rw [card_insert_of_notMem mv]; omega
  · have hv' : v ∈ S \ H := mem_sdiff.mpr ⟨hv,fun e => (get_nb M S v v e).2.ne rfl⟩
    rw [show C.card+1 = (S \ H).card from card_erase_add_one hv']
    exact card_sdiff_add_card_eq_card (nb_sub M S v)

-- Source: https://lefttosolve.com/r/176238
-- Adapt small_link using the sharper base case R(3,4) ≤ 9.
lemma link_order (G : SimpleGraph (Fin n))
    (ramsey : ∀ N : Finset (Fin n), NoTri G N →
      (∀ J ⊆ N, Apart G J → J.card ≤ 3) → N.card ≤ 8) (s : ℕ) :
    ∀ N : Finset (Fin n), NoTri G N →
      (∀ J ⊆ N, Apart G J → J.card ≤ s) → 3 ≤ s →
      2 * N.card + 2 ≤ s * (s+3) := by
  induction s with
  | zero => intro N tri cap hs; omega
  | succ s ih =>
    intro N tri cap hs
    by_cases first : s = 2
    · subst s
      have b := ramsey N tri cap
      omega
    have lim : 3 ≤ s := by omega
    rcases N.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · rw [card_empty]
      nlinarith
    let D := nb G N v
    let B := (N.erase v) \ D
    have sub : B ⊆ N := sdiff_subset.trans (erase_subset _ _)
    have outside (x) (hx : x ∈ B) : x ≠ v ∧ ¬ G.Adj v x := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact ⟨(mem_erase.mp a).1,fun h => b (put_nb G N v x (sub hx) h)⟩
    have a : D.card ≤ s+1 := by
      apply cap _ (nb_sub G N v)
      intro x hx y hy e
      obtain ⟨p,q⟩ := get_nb G N v x hx
      obtain ⟨r,t⟩ := get_nb G N v y hy
      exact tri v hv x p y r ⟨q,t,e⟩
    have nextCap : ∀ J ⊆ B, Apart G J → J.card ≤ s := by
      intro J hj ind
      have ind' : Apart G (insert v J) :=
        insert_apart ind (fun x hx => (outside x (hj hx)).2)
      have f := cap (insert v J) (insert_subset hv (hj.trans sub)) ind'
      have hvj : v ∉ J := fun j => (outside v (hj j)).1 rfl
      rw [card_insert_of_notMem hvj] at f
      omega
    have b := ih B (mono_tri sub tri) nextCap lim
    have inc : D ⊆ N.erase v := by
      intro x hx
      obtain ⟨p,q⟩ := get_nb G N v x hx
      exact mem_erase.mpr ⟨q.ne.symm,p⟩
    have c : B.card + D.card = (N.erase v).card := card_sdiff_add_card_eq_card inc
    have e := card_erase_add_one hv
    nlinarith only [a,b,c,e]

-- The private ordered-edge estimate in receipt 176238, using Mathlib's
-- Cauchy-Schwarz inequality for the last degree sum.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1.H2.R1.H1.R1.lean#L334-L400 (via LTS Wiki)
lemma link_mantel {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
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
    simpa only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq N (fun _ => (1 : ℕ)) d
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos

-- Source: https://lefttosolve.com/r/176238
-- In local_budget one outside neighbour now pays one unit of degree
-- in addition to the edge to an outside witness for every marked neighbour.
set_option maxHeartbeats 1400000 in
lemma local_bounds (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (ramsey : ∀ N : Finset (Fin n), NoTri G N →
      (∀ J ⊆ N, Apart G J → J.card ≤ 3) → N.card ≤ 8)
    (hd : ∀ v, deg G univ v ≤ 33)
    (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ 266)
    (s : ℕ) (hs : 4 ≤ s) (A S : Finset (Fin n)) (ds : Disjoint A S)
    (v : Fin n) (out : ∃ w ∈ A, G.Adj v w)
    (cap : ∀ J ⊆ S, Apart G J → J.card ≤ s) :
    let H := nb (marked G A) S v
    let T := nb G S v \ H
    let h := H.card
    let t := T.card
    let f := cnt G H
    let g := cnt G H + cnt G T
    h+t ≤ 32 ∧ (s=4 → h+t ≤ 13) ∧ (s=5 → h+t ≤ 19) ∧ (s=6 → h+t ≤ 26) ∧
      f ≤ s*h ∧ 2*f ≤ h*h ∧ g ≤ s*(h+t) ∧ 2*g ≤ 2*f+t*t ∧ g+3*h+t ≤ 265 := by
  intro H T h t f g
  let L := nb G S v
  let U := nb G univ v
  let O := U \ L
  have sub : H ⊆ L := by
    intro x hx
    obtain ⟨xs,e,_⟩ := get_nb (marked G A) S v x hx
    exact put_nb G S v x xs e
  have tl : T ⊆ L := sdiff_subset
  have ls : L ⊆ S := nb_sub G S v
  have lu : L ⊆ U := filter_subset_filter _ (subset_univ _)
  have cl : h+t = L.card := by
    rw [Nat.add_comm]
    exact card_sdiff_add_card_eq_card sub
  have extra : L.card + 1 ≤ U.card := by
    obtain ⟨w,wa,vw⟩ := out
    have wout : w ∉ L := fun hw => Finset.disjoint_left.mp ds wa (ls hw)
    rw [← card_insert_of_notMem wout]
    exact card_le_card (insert_subset (put_nb G univ v w (mem_univ w) vw) lu)
  have gl := count_join G (show Disjoint L O from disjoint_sdiff_self_right)
  rw [show L ∪ O = U from union_sdiff_of_subset lu] at gl
  have gc := count_join G (show Disjoint H T from disjoint_sdiff_self_right)
  rw [show H ∪ T = L from union_sdiff_of_subset sub] at gc
  have at_least (x) (hx : x ∈ H) : 1 ≤ deg G O x := by
    obtain ⟨_,_,y,ya,vy,yx⟩ := get_nb (marked G A) S v x hx
    have yout : y ∉ L := fun yl => Finset.disjoint_left.mp ds ya (ls yl)
    have yo : y ∈ O := mem_sdiff.mpr ⟨put_nb G univ v y (mem_univ y) vy.symm,yout⟩
    exact card_pos.mpr ⟨y,put_nb G O x y yo yx.symm⟩
  have pay : h ≤ ∑ x ∈ L, deg G O x := by
    have sm := sum_le_sum at_least
    rw [sum_const,smul_eq_mul,mul_one] at sm
    exact sm.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  have limD : U.card ≤ 33 := hd v
  have limU : U.card + cnt G U ≤ 266 := link v
  have limG : g ≤ cnt G L := by
    rw [gc]
    exact Nat.le_add_right _ _
  have paid : g + 3*h + t ≤ 265 := by omega
  have tri : NoTri G L := by
    rintro x hx y hy z hz ⟨p,q,r⟩
    have c : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨p,q,r⟩
    apply h4 (insert v {x,y,z}) (c.insert ?_)
    intro w hw
    have all : {x,y,z} ⊆ L := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    exact (get_nb G S v w (all hw)).2
  have capL : ∀ J ⊆ L, Apart G J → J.card ≤ s :=
    fun J hj => cap J (hj.trans ls)
  have capH : ∀ J ⊆ H, Apart G J → J.card ≤ s :=
    fun J hj => capL J (hj.trans sub)
  have ord := link_order G ramsey s L tri capL (by omega)
  have lh : f ≤ s*h := by
    rw [Nat.mul_comm s h]
    exact (small_link G s H (mono_tri sub tri) capH).2
  have lg : g ≤ s*(h+t) := by
    rw [cl,Nat.mul_comm]
    exact limG.trans (small_link G s L tri capL).2
  have mh : 2*f ≤ h*h := by
    rw [← sq]
    exact link_mantel G H (mono_tri sub tri)
  have mt : 2*cnt G T ≤ t*t := by
    rw [← sq]
    exact link_mantel G T (mono_tri tl tri)
  refine ⟨by omega,?_,?_,?_,lh,mh,lg,?_,paid⟩
  · intro e; rw [e] at ord; omega
  · intro e; rw [e] at ord; omega
  · intro e; rw [e] at ord; omega
  · change 2*(f + cnt G T) ≤ 2*f + t*t
    omega

noncomputable abbrev wt (G M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
  deg G S v + 4 * deg M S v

lemma total_wt (G M : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ v ∈ S, wt G M S v) = cnt G S + 4 * cnt M S := by
  simp only [wt, cnt, sum_add_distrib, mul_sum]

lemma split_neighbours (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) (v : Fin n) :
    let H := nb (marked G A) S v
    let T := nb G S v \ H
    deg G S v = H.card + T.card := by
  intro H T
  have sub : H ⊆ nb G S v := by
    intro x hx
    obtain ⟨xs,e,_⟩ := get_nb (marked G A) S v x hx
    exact mem_filter.mpr ⟨xs,e⟩
  rw [Nat.add_comm]
  exact (card_sdiff_add_card_eq_card sub).symm

/-- At cap three, a single deletion leaves at most eight vertices. -/
lemma floor_three (G : SimpleGraph (Fin n))
    (small : ∀ N : Finset (Fin n), (∀ J ⊆ N, Apart G J → J.card ≤ 2) → N.card ≤ 8)
    (tiny : ∀ T, NoTri G T → T.card ≤ 33)
    (A S : Finset (Fin n)) (q : Ready G A S 3) :
    Cost34.P 3 S.card ≤ 2*(↑(cnt G S + 4 * cnt (marked G A) S) : ℤ) := by
  have lb (v) (hv : v ∈ S) : 5 * S.card ≤ wt G (marked G A) S v + 45 := by
    obtain ⟨hc,eq⟩ := child (s := 2) q hv
    have c := small _ (cap tiny hc)
    have sz := split_neighbours G A S v
    unfold wt
    change 5 * S.card ≤ deg G S v + 4 * (nb (marked G A) S v).card + 45
    omega
  have sm := sum_le_sum lb
  rw [sum_const,smul_eq_mul,sum_add_distrib,total_wt,sum_const,smul_eq_mul] at sm
  rw [Cost34.base_eq]
  zify at sm
  push_cast
  linarith only [sm]

open Cost34

/-- Average the inequalities after deleting one vertex and its marked neighbours.
The old marks on the remaining graph persist. A new mark has both ends in T. -/
lemma lower (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (hd : ∀ v, deg G univ v ≤ 33)
    (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ 266)
    (tiny : ∀ T, NoTri G T → T.card ≤ 33)
    (s : ℕ) (hs : 3 ≤ s) (A S : Finset (Fin n)) (q : Ready G A S s) :
    P s S.card ≤ 2 * (↑(cnt G S + 4 * cnt (marked G A) S) : ℤ) := by
  induction s, hs using Nat.le_induction generalizing A S with
  | base => exact floor_three G (Alpha34.small G h4) tiny A S q
  | succ s hs ih =>
    rcases S.eq_empty_or_nonempty with rfl | ns
    · simpa only [card_empty, cnt, sum_empty, mul_zero, add_zero, Nat.cast_zero] using
        Cost34.empty (s+1) (by omega)
    let M := marked G A
    rw [← total_wt]
    apply average M S (wt G M S) ns _ (a (s+1)) (b (s+1)) (b_pos _)
    intro v hv
    let H := nb M S v
    let T := nb G S v \ H
    let C := (S \ H).erase v
    have ch : Ready G (insert v A) C s ∧ C.card + 1 + H.card = S.card := child q hv
    have cost := ih (insert v A) C ch.1
    have eq := ch.2
    have size : S.card - 1 - H.card = C.card := by omega
    have room : H.card + 1 ≤ S.card := by omega
    have ss : 4 ≤ s+1 := by omega
    obtain ⟨d,d4,d5,d6,f1,f2,g1,g2,g3⟩ :=
      local_bounds G h4 (Alpha34.ramsey G) hd link (s+1) ss A S q.1 v
        (q.2.2.2.1 v hv) (cap tiny q)
    have price := Cost34.step (s+1) S.card H.card T.card (cnt G H) (cnt G H + cnt G T)
      ss room d d4 d5 d6 f1 f2 g1 g2 g3 (even_count G H)
    rw [Nat.add_sub_cancel, size] at price
    have m : cnt (marked G (insert v A)) C + 2*(∑ x ∈ H, deg M S x) ≤
        cnt M S + (cnt G H + cnt G T) := by
      rw [← Nat.add_assoc]
      exact change_marks G A S v C (erase_subset _ _)
    have e : cnt G C + 2*(∑ x ∈ H, deg G S x) + 2*T.card = cnt G S + cnt G H :=
      lost_edges G M S v hv
    have localSum : (∑ x ∈ H, wt G M S x) =
        (∑ x ∈ H, deg G S x) + 4 * ∑ x ∈ H, deg M S x := by
      simp only [wt, sum_add_distrib, mul_sum]
    have val : wt G M S v = H.card + T.card + 4 * H.card := by
      unfold wt
      rw [split_neighbours G A S v]
    rw [total_wt, val, localSum]
    exact child_cost _ _ _ _ (a_pos _) _ _ _ _ _ _ _ _ _ _ _ price cost e m

/-- An independent set of size 15 already makes the deletion bound too
expensive. At n = 248 and i = 15 the gap in E + 4M is two. -/
theorem transversal (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) (hn : 248 ≤ n)
    (hi18 : G.indepNum ≤ 18)
    (hd : ∀ v, deg G univ v ≤ 33)
    (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ 266)
    (ht : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) :
    cliqueTransversalNumber G ≤ n - 34 := by
  by_contra bad
  have tiny (T) (hT : NoTri G T) : T.card ≤ 33 := by
    have := to_transversal G T ht hT
    omega
  obtain ⟨I, hi⟩ := choose_max G univ
  have sz := card_eq G I hi
  have i15 : 15 ≤ I.card := sz.symm ▸ Alpha34.large G h4 hn hd link
  have i18 : I.card ≤ 18 := sz.symm ▸ hi18
  have up := upper G h4 hd link tiny I hi
  have pay := lower G h4 hd link tiny (33-I.card) (by omega) I (univ \ I)
      (initial G I hi (by omega))
  have t : (univ \ I).card = n - I.card := by
    rw [card_sdiff_of_subset hi.1, card_univ, Fintype.card_fin]
  rw [t] at pay
  have strict := Cost34.root n I.card _ _ hn i15 (by omega) up
  rw [max_eq_right (show 7 ≤ 33 - I.card by omega)] at strict
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at pay
  linarith only [pay,strict]

end Mark34

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n k h hk _ _ G
  rw [hk] at h ⊢
  dsimp only
  intro sizes _ h4 hd _ ht _ _ _ _ link _ _ _ _
  have hn : 248 ≤ n := by
    by_contra! e
    have := Witness34.within247 (n := n) (by omega)
    omega
  refine Mark34.transversal G h4 hn sizes.2.1 (fun v => Nat.le_of_lt_succ (hd v)) ?_ ht
  intro v
  have cost := link v
  rw [Nat.add_assoc] at cost
  change 4*n + (Mark34.deg G univ v + Mark34.cnt G (Mark34.nb G univ v)) ≤ 34*34 + 3*34 at cost
  omega
