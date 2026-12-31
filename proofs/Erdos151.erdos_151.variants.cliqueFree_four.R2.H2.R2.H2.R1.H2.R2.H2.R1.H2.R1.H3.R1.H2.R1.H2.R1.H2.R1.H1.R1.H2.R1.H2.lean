import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @sturdy4days
-- Source: https://github.com/jasperg619/open-math-agents/blob/415776a6f5d339ed43c4f2ba9a663efecb7faf6f/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.lean#L3-L813
-- Adapted from @jasperg619's retained-neighbour argument and rows through 18
-- (Left to Solve #404567, Apache-2.0). This file adds the row for 19,
-- extends the induction through order 144 and applies it to #401906, H2.

/-!
# A clique transversal for four-clique-free graphs on at least 144 vertices

A set of vertices is free if it contains no triangle and each of its
edges has a common neighbour in the ambient graph. Its complement hits
every maximal clique of size at least two.

We adapt the Graver–Yackel edge-count recurrence to free sets. Keep the
ambient graph fixed throughout. For v in a set S write N for its neighbours
in S and take u of largest degree t inside N. In addition to the vertices
outside the closed neighbourhood of v, retain all t common neighbours of
u and v. These are independent, since the graph is four-clique-free, and
any free set on the retained vertices can be extended by v. When N is
empty we simply remove v. The gain in order offsets the loss from edges
inside N in the degree-sum estimate.

The new final row rules out 144 vertices with no free set of size 19.
Indeed, the line 1243 + 3d forces 138e ≥ 144 · 1243, hence e ≥ 1297,
whereas the maximum degree of 18 allows only 1296 edges. Any larger
counterexample would have a 144-vertex subset with the same obstruction,
using common neighbours in the original ambient graph throughout.
The required order 146 follows without the extra hypotheses.

References:
* J. E. Graver and J. Yackel, Some graph theoretic results associated
  with Ramsey's theorem, J. Combin. Theory 4 (1968), 125–175.
* @bdolan02's Lean degree-sum certificate for order 156 in this repository
  (blob b7b119140acae056f26dcdba9f3ae52a1bbfb6af, Apache-2.0).
  The certificate and recurrence here are modified for retained neighbours.
* @liwenbo92's reductions #401957 and #401906 and the free-set formulation in the
  preceding reductions by @Exten298, @volcase and collaborators.
-/

namespace FreeGY19
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V]

noncomputable def nb (G : SimpleGraph V) (S : Finset V) (v : V) := S.filter (G.Adj v)

noncomputable def deg (G : SimpleGraph V) (S : Finset V) (v : V) := (nb G S v).card

noncomputable def adjCount (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ S, deg G S x

def Free (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))

def Small (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ T ⊆ S, Free G T → T.card < k

noncomputable def rest (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S \ insert v (nb G S v)

noncomputable def keep (G : SimpleGraph V) (S : Finset V) (v u : V) :=
  rest G S v ∪ nb G (nb G S v) u

theorem nb_free (G : SimpleGraph V) (h4 : G.CliqueFree 4) (S : Finset V) (v : V) :
    Free G (nb G S v) := by
  constructor
  · intro a ha b hb _
    exact ⟨v, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
  · intro a ha b hb c hc habc
    have h3 : G.IsNClique 3 {a,b,c} := is3Clique_triple_iff.mpr habc
    refine h4 (insert v {a,b,c}) (h3.insert ?_)
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2

private theorem keep_restore (G : SimpleGraph V) (S : Finset V) (v u : V)
    (hu : u ∈ nb G S v ∨ nb G S v = ∅)
    (hi : ∀ x ∈ nb G (nb G S v) u, ∀ y ∈ nb G (nb G S v) u, ¬ G.Adj x y)
    (T : Finset V) (hT : T ⊆ keep G S v u) (hf : Free G T) : Free G (insert v T) := by
  have to_link {x : V} (hx : x ∈ T) (hvx : G.Adj v x) : x ∈ nb G (nb G S v) u := by
    rcases mem_union.mp (hT hx) with hr | hj
    · obtain ⟨hs, hn⟩ := mem_sdiff.mp hr
      exact (hn (mem_insert_of_mem (mem_filter.mpr ⟨hs,hvx⟩))).elim
    · exact hj
  have common {x : V} (hx : x ∈ insert v T) (hvx : G.Adj v x) :
      G.Adj u v ∧ G.Adj u x := by
    have hj := to_link ((mem_insert.mp hx).resolve_left hvx.ne.symm) hvx
    obtain ⟨hn, hux⟩ := mem_filter.mp hj
    have hum : u ∈ nb G S v := hu.resolve_right fun he =>
      Finset.notMem_empty x (he ▸ hn)
    exact ⟨(mem_filter.mp hum).2.symm, hux⟩
  have no_tri {x y : V} (hx : x ∈ insert v T) (hy : y ∈ insert v T)
      (hvx : G.Adj v x) (hvy : G.Adj v y) : ¬ G.Adj x y :=
    hi x (to_link ((mem_insert.mp hx).resolve_left hvx.ne.symm) hvx)
      y (to_link ((mem_insert.mp hy).resolve_left hvy.ne.symm) hvy)
  constructor
  · intro a ha b hb hab
    rcases mem_insert.mp ha with h | ha'
    · subst a
      exact ⟨u, common hb hab⟩
    rcases mem_insert.mp hb with h | hb'
    · subst b
      exact ⟨u, (common ha hab.symm).symm⟩
    exact hf.1 a ha' b hb' hab
  · intro a ha b hb c hc ht
    rcases mem_insert.mp ha with h | ha'
    · subst a
      exact no_tri hb hc ht.1 ht.2.1 ht.2.2
    rcases mem_insert.mp hb with h | hb'
    · subst b
      exact no_tri ha hc ht.1.symm ht.2.2 ht.2.1
    rcases mem_insert.mp hc with h | hc'
    · subst c
      exact no_tri ha hb ht.2.1.symm ht.2.2.symm ht.1
    exact hf.2 a ha' b hb' c hc' ht

theorem choose_link (G : SimpleGraph V) (h4 : G.CliqueFree 4) (S : Finset V) {k : ℕ}
    (hk : 3 ≤ k) (hs : Small G S k) {v : V} (hv : v ∈ S) :
    ∃ u : V, (u ∈ nb G S v ∨ nb G S v = ∅) ∧
      (∀ x ∈ nb G S v, deg G (nb G S v) x ≤ deg G (nb G S v) u) ∧
      (∀ x ∈ nb G (nb G S v) u, ∀ y ∈ nb G (nb G S v) u, ¬ G.Adj x y) ∧
      Small G (keep G S v u) (k-1) ∧
      (keep G S v u).card = S.card - 1 - deg G S v + deg G (nb G S v) u := by
  obtain ⟨u, hu, hmax⟩ : ∃ u : V, (u ∈ nb G S v ∨ nb G S v = ∅) ∧
      (∀ x ∈ nb G S v, deg G (nb G S v) x ≤ deg G (nb G S v) u) := by
    by_cases he : (nb G S v).Nonempty
    · obtain ⟨u, hu, hm⟩ := exists_max_image (nb G S v) (deg G (nb G S v)) he
      exact ⟨u, Or.inl hu, hm⟩
    · exact ⟨v, Or.inr (not_nonempty_iff_eq_empty.mp he), fun x hx => (he ⟨x,hx⟩).elim⟩
  have hi : ∀ x ∈ nb G (nb G S v) u, ∀ y ∈ nb G (nb G S v) u, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxn,hux⟩ := mem_filter.mp hx
    obtain ⟨hyn,huy⟩ := mem_filter.mp hy
    have hum : u ∈ nb G S v := hu.resolve_right fun he =>
      Finset.notMem_empty x (he ▸ hxn)
    exact (nb_free G h4 S v).2 u hum x hxn y hyn ⟨hux,huy,hxy⟩
  have hn : v ∉ nb G S v := fun h => (mem_filter.mp h).2.ne rfl
  have hsub : nb G (nb G S v) u ⊆ nb G S v := filter_subset _ _
  refine ⟨u, hu, hmax, hi, ?_, ?_⟩
  · intro T hT hf
    have hTS : T ⊆ S := by
      intro x hx
      rcases mem_union.mp (hT hx) with hr | hj
      · exact (mem_sdiff.mp hr).1
      · exact (mem_filter.mp (hsub hj)).1
    have hvt : v ∉ T := by
      intro h
      rcases mem_union.mp (hT h) with hr | hj
      · exact (mem_sdiff.mp hr).2 (mem_insert_self _ _)
      · exact hn (hsub hj)
    have ht := hs (insert v T) (insert_subset hv hTS) (keep_restore G S v u hu hi T hT hf)
    rw [card_insert_of_notMem hvt] at ht
    omega
  · have hd : Disjoint (rest G S v) (nb G (nb G S v) u) := by
      exact Finset.disjoint_left.mpr fun x hr hj =>
        (mem_sdiff.mp hr).2 (mem_insert_of_mem (hsub hj))
    have hvs : insert v (nb G S v) ⊆ S := insert_subset hv (filter_subset _ _)
    rw [keep, card_union_of_disjoint hd, rest, card_sdiff_of_subset hvs,
      card_insert_of_notMem hn, deg, deg]
    omega

private theorem gy_degree_join (G : SimpleGraph V) {A B : Finset V}
    (h : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  unfold deg nb
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

private theorem gy_cut_symm {W : Type} (G : SimpleGraph W) (A B : Finset W) :
    (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
  simp only [deg, nb, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  exact if_congr (G.adj_comm x y) rfl rfl

private theorem gy_count_join (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) :
    adjCount G (A ∪ B) =
      adjCount G A + adjCount G B + 2 * (∑ x ∈ A, deg G B x) := by
  unfold adjCount
  rw [sum_union h]
  simp only [gy_degree_join G h, sum_add_distrib]
  rw [gy_cut_symm G B A]
  omega

private theorem gy_count_mono {W : Type} (G : SimpleGraph W) {A B : Finset W} (h : A ⊆ B) :
    adjCount G A ≤ adjCount G B := by
  refine le_trans (b := ∑ x ∈ A, deg G B x) ?_ ?_
  · exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ h)
  · exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem keep_loss (G : SimpleGraph V) (S : Finset V) {k : ℕ} (hk : 3 ≤ k)
    (hd : ∀ x ∈ S, deg G S x ≤ k - 1) {v u : V} (hv : v ∈ S)
    (hu : u ∈ nb G S v ∨ nb G S v = ∅)
    (hm : ∀ x ∈ nb G S v, deg G (nb G S v) x ≤ deg G (nb G S v) u)
    (hi : ∀ x ∈ nb G (nb G S v) u, ∀ y ∈ nb G (nb G S v) u, ¬ G.Adj x y) :
    adjCount G (keep G S v u) + 2 * (∑ x ∈ nb G S v, deg G S x) ≤
      adjCount G S + (2 * (k - 3) + deg G S v) * deg G (nb G S v) u := by
  let N := nb G S v
  let J := nb G N u
  let R := rest G S v
  let B := S \ N
  have hN : N ⊆ S := filter_subset _ _
  have hJ : J ⊆ N := filter_subset _ _
  have hR : R ⊆ B := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hs,fun h => hn (mem_insert_of_mem h)⟩
  have hNB : Disjoint N B := disjoint_left.mpr fun _ hx hb => (mem_sdiff.mp hb).2 hx
  have hJR : Disjoint J R := hNB.mono hJ hR
  have hpart : N ∪ B = S := union_sdiff_of_subset hN
  have splitS := gy_count_join G hNB
  rw [hpart] at splitS
  have cross : (∑ x ∈ N, deg G S x) = adjCount G N + ∑ x ∈ N, deg G B x := by
    unfold adjCount
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← gy_degree_join G hNB, hpart]
  have internal : adjCount G N ≤ deg G S v * deg G N u := by
    have q := sum_le_sum hm
    rw [sum_const, smul_eq_mul] at q
    exact q
  have independent : adjCount G J = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro y hy
    exact hi x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have saved : ∀ x ∈ J, deg G R x ≤ k - 3 := by
    intro x hx
    have xn := hJ hx
    have xs := hN xn
    have un : u ∈ N := hu.resolve_right fun h => (nonempty_iff_ne_empty.mp ⟨x,xn⟩) h
    have vu : G.Adj v u := (mem_filter.mp un).2
    have vx : G.Adj v x := (mem_filter.mp xn).2
    have ux : G.Adj u x := (mem_filter.mp hx).2
    have sub : insert v (insert u (nb G R x)) ⊆ nb G S x := by
      refine insert_subset (mem_filter.mpr ⟨hv,vx.symm⟩)
        (insert_subset (mem_filter.mpr ⟨hN un,ux.symm⟩) ?_)
      exact filter_subset_filter _ sdiff_subset
    have nu : u ∉ nb G R x := by
      intro h
      exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_of_mem un)
    have nv : v ∉ insert u (nb G R x) := by
      intro h
      have vr := (mem_filter.mp ((mem_insert.mp h).resolve_left vu.ne)).1
      exact (mem_sdiff.mp vr).2 (mem_insert_self _ _)
    have bound := card_le_card sub
    rw [card_insert_of_notMem nv, card_insert_of_notMem nu] at bound
    have low := hd x xs
    unfold deg at low ⊢
    omega
  have total : (∑ x ∈ J, deg G R x) ≤ deg G N u * (k - 3) := by
    have q := sum_le_sum saved
    rw [sum_const, smul_eq_mul] at q
    exact q
  have splitJ := gy_count_join G hJR
  rw [independent, zero_add, union_comm] at splitJ
  have cut := gy_count_mono G hR
  change adjCount G (R ∪ J) + 2 * (∑ x ∈ N, deg G S x) ≤
    adjCount G S + (2 * (k - 3) + deg G S v) * deg G N u
  rw [add_mul, mul_assoc, mul_comm (k - 3) (deg G N u)]
  omega

theorem adj_even (G : SimpleGraph V) (S : Finset V) :
    ∃ e : ℕ, adjCount G S = 2 * e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [adjCount]⟩
  | @insert a T ha ih =>
    obtain ⟨e, he⟩ := ih
    have hdeg (v : V) :
        deg G (insert a T) v = deg G T v + (if G.Adj a v then 1 else 0) := by
      unfold deg nb
      rw [filter_insert]
      by_cases h : G.Adj a v
      · rw [if_pos h.symm, if_pos h, card_insert_of_notMem]
        exact fun hm => ha (mem_filter.mp hm).1
      · rw [if_neg (fun h' => h h'.symm), if_neg h, Nat.add_zero]
    have hsum : (∑ v ∈ T, if G.Adj a v then 1 else 0) = deg G T a := by
      rw [← sum_filter]
      simp [deg, nb]
    refine ⟨e + deg G T a, ?_⟩
    unfold adjCount at he ⊢
    rw [sum_insert ha]
    simp_rw [hdeg]
    rw [sum_add_distrib, he, hsum, if_neg (show ¬ G.Adj a a from fun h => h.ne rfl)]
    omega

theorem neighbor_degree_sum {W : Type} (G : SimpleGraph W) (S : Finset W) :
    (∑ v ∈ S, ∑ x ∈ nb G S v, deg G S x) = ∑ v ∈ S, deg G S v * deg G S v := by
  simp only [nb, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  have rev : S.filter (fun v => G.Adj v x) = nb G S x := by
    ext v
    simp only [nb, mem_filter]
    exact and_congr_right fun _ => ⟨fun h => h.symm, fun h => h.symm⟩
  rw [← sum_filter, rev, sum_const, smul_eq_mul]
  rfl

/-
The form of this numerical certificate is inspired by the Graver–Yackel
degree-sum argument and @bdolan02's order-156 proof on Left to Solve.
We check an additional inequality for each possible size of the retained
common neighbourhood. A tuple (a,b,val) certifies the edge bound val at
one order using the affine lower bound b + a*d in the degree d.
-/

def LineOK (k : ℕ) (prev : List ℕ) (n a b : ℕ) : Prop :=
  ∀ d, n - prev.length ≤ d → d ≤ min (k - 1) (n - 1) →
  ∀ t, t ≤ d → n - 1 - d + t < prev.length →
    2 * (b + a * d) + (2 * (k - 3) + d) * t ≤
      2 * (d * d + prev.getD (n - 1 - d + t) 0)

def BoundOK (k : ℕ) (prev : List ℕ) (n val : ℕ) : Prop :=
  val = 0 ∨ ∃ a b : ℕ, 2*a < n ∧ LineOK k prev n a b ∧ (n-2*a)*(val-1) < n*b

private def checkLine (k : ℕ) (prev : List ℕ) (n a b : ℕ) : Bool :=
  (List.range (k + 1)).all fun d =>
    decide (d < n - prev.length) || decide (min (k - 1) (n - 1) < d) ||
    (List.range (d + 1)).all fun t =>
      decide (prev.length ≤ n - 1 - d + t) ||
      decide (2 * (b + a * d) + (2 * (k - 3) + d) * t ≤
        2 * (d * d + prev.getD (n - 1 - d + t) 0))

private theorem checkLine_sound {k : ℕ} {prev : List ℕ} {n a b : ℕ}
    (h : checkLine k prev n a b = true) : LineOK k prev n a b := by
  simp only [checkLine, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  intro d dlo dhi t ht hm
  have hdk := (le_min_iff.mp dhi).1
  have hrow := (h d (by omega)).resolve_left (by omega)
  exact (hrow t (by omega)).resolve_left (by omega)

private def checkBound (k : ℕ) (prev : List ℕ) (n a b val : ℕ) : Bool :=
  decide (val = 0) ||
    (decide (2*a < n) && checkLine k prev n a b && decide ((n-2*a)*(val-1) < n*b))

private theorem checkBound_sound {k : ℕ} {prev : List ℕ} {n a b val : ℕ}
    (h : checkBound k prev n a b val = true) : BoundOK k prev n val := by
  simp only [checkBound, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨ha, hl⟩, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, ha, checkLine_sound hl, hb⟩

private def values : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | (_, _, v) :: xs => v :: values xs

private def checkEntries (k : ℕ) (prev : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (a, b, v) :: xs => checkBound k prev n a b v && checkEntries k prev (n+1) xs

private theorem checkEntries_sound {k : ℕ} {prev : List ℕ} :
    ∀ (n : ℕ) (xs : List (ℕ × ℕ × ℕ)), checkEntries k prev n xs = true →
      ∀ i < (values xs).length, BoundOK k prev (n+i) ((values xs).getD i 0)
  | _, [], _, _, hi => by simp [values] at hi
  | n, (a,b,v) :: xs, h, 0, _ => by
    simp only [checkEntries, Bool.and_eq_true] at h
    simpa [values, List.getD] using checkBound_sound h.1
  | n, (a,b,v) :: xs, h, i + 1, hi => by
    simp only [checkEntries, Bool.and_eq_true] at h
    have hrec := checkEntries_sound (n+1) xs h.2 i (by simpa [values] using hi)
    simpa [values, List.getD, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private def checkTable (k : ℕ) (prev : List ℕ) (xs : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool :=
  let n := (values xs).length
  decide (0 < n) && checkEntries k prev 0 xs && checkBound k prev n a b (n*(k-1)/2+1)

private theorem fromTable {P : ℕ → List ℕ → Prop}
    (step : ∀ k : ℕ, 3 ≤ k → ∀ prev row : List ℕ, P (k-1) prev → 0 < row.length →
      (∀ n < row.length, BoundOK k prev n (row.getD n 0)) →
      BoundOK k prev row.length (row.length * (k-1) / 2 + 1) → P k row)
    {k : ℕ} {prev : List ℕ} {xs : List (ℕ × ℕ × ℕ)} {a b : ℕ}
    (h : checkTable k prev xs a b = true) (hk : 3 ≤ k) (hp : P (k-1) prev) :
    P k (values xs) := by
  simp only [checkTable, Bool.and_eq_true, decide_eq_true_eq] at h
  refine step k hk prev (values xs) hp h.1.1 ?_ (checkBound_sound h.2)
  intro n hn
  simpa only [Nat.zero_add] using checkEntries_sound 0 xs h.1.2 n hn

private def cert3 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,5,5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked3 : checkTable 3 [0,0,1] cert3 0 7 = true := by
  decide +kernel

private def cert4 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,3,3),
  (0,6,6),(1,7,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked4 : checkTable 4 (values cert3) cert4 4 2 = true := by
  decide +kernel

private def cert5 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,1,1),(0,4,4),(0,7,7),(0,10,10),(1,12,15),(1,16,20),(0,26,26)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked5 : checkTable 5 (values cert4) cert5 0 29 = true := by
  decide +kernel

private def cert6 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,2,2),(0,5,5),(0,10,10),(0,14,14),
  (0,19,19),(1,21,25),(2,23,31),(3,24,38),(3,30,45)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked6 : checkTable 6 (values cert5) cert6 9 6 = true := by
  decide +kernel

private def cert7 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,2,2),
  (0,6,6),(0,11,11),(0,17,17),(0,22,22),(1,25,29),(1,31,35),(1,37,42),
  (2,39,49),(2,46,57),(4,43,66)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked7 : checkTable 7 (values cert6) cert7 11 8 = true := by
  decide +kernel

private def cert8 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,4,4),(0,9,9),(0,16,16),(0,22,22),
  (0,29,29),(0,36,36),(0,44,44),(0,51,51),(1,54,59),(1,61,67),(2,64,76),
  (3,67,86),(4,69,96)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked8 : checkTable 8 (values cert7) cert8 14 8 = true := by
  decide +kernel

private def cert9 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,4,4),(0,11,11),(0,18,18),(0,26,26),(0,33,33),(0,41,41),(0,49,49),
  (0,58,58),(0,66,66),(0,75,75),(1,78,84),(2,82,94),(2,91,104),(3,94,115),
  (3,104,126),(5,100,139)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked9 : checkTable 9 (values cert8) cert9 18 6 = true := by
  decide +kernel

private def cert10 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,8,8),(0,16,16),
  (0,24,24),(0,33,33),(0,41,41),(0,50,50),(0,59,59),(0,69,69),(0,79,79),
  (0,90,90),(0,99,99),(1,104,110),(1,114,121),(2,118,132),(2,128,143),(4,125,156),
  (4,136,168),(5,139,182),(5,150,195)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked10 : checkTable 10 (values cert9) cert10 22 9 = true := by
  decide +kernel

private def cert11 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,1,1),(0,9,9),(0,18,18),(0,27,27),(0,37,37),
  (0,47,47),(0,58,58),(0,67,67),(0,78,78),(0,89,89),(0,100,100),(0,111,111),
  (0,123,123),(0,134,134),(0,146,146),(0,157,157),(1,162,170),(3,159,183),(3,171,196),
  (4,175,210),(4,188,224),(4,200,238),(6,195,254)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked11 : checkTable 11 (values cert10) cert11 26 8 = true := by
  decide +kernel

private def cert12 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,6,6),(0,17,17),(0,26,26),(0,37,37),(0,48,48),(0,59,59),
  (0,70,70),(0,82,82),(0,93,93),(0,105,105),(0,116,116),(0,129,129),(0,142,142),
  (0,155,155),(0,168,168),(0,181,181),(1,186,194),(1,199,207),(2,205,222),(2,218,236),
  (3,223,250),(4,227,265),(4,241,280),(5,246,297),(5,260,312),(6,264,329)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked12 : checkTable 12 (values cert11) cert12 30 14 = true := by
  decide +kernel

private def cert13 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,9,9),(0,20,20),(0,32,32),(0,43,43),(0,55,55),(0,66,66),(0,79,79),
  (0,92,92),(0,105,105),(0,118,118),(0,131,131),(0,144,144),(0,157,157),(0,172,172),
  (0,186,186),(0,200,200),(0,215,215),(0,229,229),(1,235,244),(1,249,258),(2,255,273),
  (1,278,288),(3,275,304),(3,289,319),(4,295,336),(4,310,353),(5,315,370),(6,319,387),
  (6,335,405),(7,340,424)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked13 : checkTable 13 (values cert12) cert13 35 20 = true := by
  decide +kernel

private def cert14 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,5,5),
  (0,18,18),(0,31,31),(0,44,44),(0,57,57),(0,70,70),(0,83,83),(0,96,96),
  (0,111,111),(0,125,125),(0,139,139),(0,154,154),(0,168,168),(0,183,183),(0,197,197),
  (0,212,212),(0,227,227),(0,243,243),(0,258,258),(0,275,275),(0,291,291),(0,307,307),
  (1,313,323),(1,329,339),(2,335,355),(2,351,372),(3,357,389),(4,363,407),(4,379,424),
  (5,385,443),(5,402,462),(6,408,482),(6,425,500),(7,430,520)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked14 : checkTable 14 (values cert13) cert14 40 18 = true := by
  decide +kernel

private def cert15 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,11,11),
  (0,24,24),(0,39,39),(0,53,53),(0,67,67),(0,82,82),(0,96,96),(0,111,111),
  (0,125,125),(0,140,140),(0,155,155),(0,171,171),(0,186,186),(0,203,203),(0,219,219),
  (0,235,235),(0,251,251),(0,267,267),(0,283,283),(0,300,300),(0,317,317),(0,335,335),
  (0,352,352),(0,370,370),(0,386,386),(1,394,405),(1,410,421),(2,418,440),(2,435,458),
  (3,442,476),(4,448,495),(4,466,514),(5,472,534),(6,478,554),(6,496,574),(6,515,595),
  (8,508,617),(8,527,638)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked15 : checkTable 15 (values cert14) cert15 46 14 = true := by
  decide +kernel

private def cert16 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,11,11),
  (0,26,26),(0,40,40),(0,55,55),(0,70,70),(0,86,86),(0,101,101),(0,118,118),
  (0,134,134),(0,150,150),(0,166,166),(0,182,182),(0,198,198),(0,215,215),(0,232,232),
  (0,250,250),(0,267,267),(0,285,285),(0,301,301),(0,320,320),(0,336,336),(0,355,355),
  (0,373,373),(0,391,391),(0,410,410),(0,429,429),(0,449,449),(0,467,467),(1,475,486),
  (1,493,505),(2,501,524),(2,519,543),(3,527,563),(4,533,583),(4,553,604),(4,572,624),
  (5,579,645),(5,598,666),(6,605,688),(7,612,711),(7,632,733),(8,638,756),(8,658,778)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked16 : checkTable 16 (values cert15) cert16 52 19 = true := by
  decide +kernel

private def cert17 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,3,3),
  (0,20,20),(0,36,36),(0,52,52),(0,68,68),(0,84,84),(0,100,100),(0,117,117),
  (0,134,134),(0,152,152),(0,169,169),(0,187,187),(0,203,203),(0,222,222),(0,238,238),
  (0,257,257),(0,275,275),(0,293,293),(0,312,312),(0,331,331),(0,351,351),(0,369,369),
  (0,388,388),(0,407,407),(0,426,426),(0,445,445),(0,465,465),(0,485,485),(0,506,506),
  (0,526,526),(0,547,547),(0,566,566),(1,575,587),(1,594,606),(2,603,628),(2,622,647),
  (3,631,670),(3,651,691),(4,659,713),(4,679,734),(5,687,757),(5,707,778),(6,715,802),
  (6,736,825),(7,743,849),(8,749,872),(9,756,897),(9,778,921)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked17 : checkTable 17 (values cert16) cert17 58 16 = true := by
  decide +kernel

private def cert18 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,4,4),(0,21,21),(0,39,39),(0,56,56),(0,74,74),(0,90,90),(0,109,109),
  (0,125,125),(0,144,144),(0,162,162),(0,180,180),(0,199,199),(0,218,218),(0,238,238),
  (0,256,256),(0,275,275),(0,294,294),(0,313,313),(0,332,332),(0,352,352),(0,372,372),
  (0,393,393),(0,413,413),(0,434,434),(0,453,453),(0,474,474),(0,493,493),(0,515,515),
  (0,534,534),(0,557,557),(0,578,578),(0,600,600),(0,621,621),(0,644,644),(0,665,665),
  (0,686,686),(1,695,708),(1,716,729),(2,725,752),(2,746,773),(3,755,796),(3,777,819),
  (3,799,842),(4,808,866),(5,815,889),(5,838,913),(5,860,937),(7,853,962),(8,860,987),
  (8,883,1012),(7,922,1037),(9,914,1064),(9,937,1089)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked18 : checkTable 18 (values cert17) cert18 64 26 = true := by
  decide +kernel

/- At order n the entry (a,b,L) uses the supporting line b + ad.
For a fixed slope a one can take b to be the minimum over admissible
d and t of d² + L₁₈(n-1-d+t) - ad - ⌈(32+d)t/2⌉ when nonnegative.
The proof only requires feasibility, checked inside the kernel. -/
private def cert19 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
  (0,0,0),(0,0,0),(0,16,16),(0,34,34),(0,52,52),(0,71,71),(0,90,90),
  (0,110,110),(0,128,128),(0,147,147),(0,166,166),(0,185,185),(0,204,204),(0,224,224),
  (0,244,244),(0,265,265),(0,285,285),(0,306,306),(0,325,325),(0,346,346),(0,365,365),
  (0,387,387),(0,406,406),(0,429,429),(0,450,450),(0,472,472),(0,493,493),(0,516,516),
  (0,537,537),(0,558,558),(0,580,580),(0,601,601),(0,624,624),(0,645,645),(0,668,668),
  (0,691,691),(0,714,714),(0,738,738),(0,761,761),(0,784,784),(0,807,807),(1,816,830),
  (1,839,853),(2,848,876),(2,871,900),(3,880,923),(3,903,947),(4,913,973),(4,936,997),
  (5,945,1022),(5,968,1047),(6,977,1073),(6,1000,1097),(7,1009,1124),(7,1033,1150),(8,1041,1177),
  (8,1065,1203),(9,1073,1231),(10,1081,1259),(10,1106,1286)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked19 : checkTable 19 (values cert18) cert19 3 1243 = true := by
  decide +kernel

theorem certified (P : ℕ → List ℕ → Prop) (base : P 2 [0,0,1])
    (step : ∀ k : ℕ, 3 ≤ k → ∀ prev row : List ℕ, P (k-1) prev → 0 < row.length →
      (∀ n < row.length, BoundOK k prev n (row.getD n 0)) →
      BoundOK k prev row.length (row.length * (k-1) / 2 + 1) → P k row) :
    ∃ row : List ℕ, P 19 row ∧ row.length = 144 := by
  have h3 := fromTable step checked3 (by decide) base
  have h4 := fromTable step checked4 (by decide) h3
  have h5 := fromTable step checked5 (by decide) h4
  have h6 := fromTable step checked6 (by decide) h5
  have h7 := fromTable step checked7 (by decide) h6
  have h8 := fromTable step checked8 (by decide) h7
  have h9 := fromTable step checked9 (by decide) h8
  have h10 := fromTable step checked10 (by decide) h9
  have h11 := fromTable step checked11 (by decide) h10
  have h12 := fromTable step checked12 (by decide) h11
  have h13 := fromTable step checked13 (by decide) h12
  have h14 := fromTable step checked14 (by decide) h13
  have h15 := fromTable step checked15 (by decide) h14
  have h16 := fromTable step checked16 (by decide) h15
  have h17 := fromTable step checked17 (by decide) h16
  have h18 := fromTable step checked18 (by decide) h17
  have h19 := fromTable step checked19 (by decide) h18
  exact ⟨(values cert19), h19, by decide +kernel⟩

/-- Throughout, all sets are considered in the same ambient graph.
A common neighbour that witnesses that an edge is not maximal need not
belong to the set currently being counted. -/
def Sound (G : SimpleGraph V) (k : ℕ) (row : List ℕ) : Prop :=
  ∀ S : Finset V, Small G S k →
    S.card < row.length ∧ 2 * row.getD S.card 0 ≤ adjCount G S

private theorem small_degrees (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (S : Finset V) {k : ℕ} (hs : Small G S k) : ∀ x ∈ S, deg G S x ≤ k - 1 := by
  intro x _
  exact Nat.le_sub_one_of_lt (hs _ (filter_subset _ _) (nb_free G h4 S x))

private theorem base_row (G : SimpleGraph V) (h4 : G.CliqueFree 4) :
    Sound G 2 [0,0,1] := by
  intro S hs
  have pair (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (ne : y ≠ x) : G.Adj x y := by
    by_contra hn
    have hn' : ∀ a ∈ ({x,y} : Finset V), ∀ b ∈ ({x,y} : Finset V), ¬ G.Adj a b := by
      intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact fun h => h.ne rfl
      · exact hn
      · exact fun h => hn h.symm
      · exact fun h => h.ne rfl
    have hf : Free G {x,y} :=
      ⟨fun a ha b hb h => (hn' a ha b hb h).elim,
       fun a ha b hb _ _ h => hn' a ha b hb h.1⟩
    have p := hs _ (insert_subset hx (singleton_subset_iff.mpr hy)) hf
    rw [card_pair ne.symm] at p
    omega
  have lo : ∀ x ∈ S, S.card - 1 ≤ deg G S x := by
    intro x hx
    have inc : S.erase x ⊆ nb G S x := by
      intro y hy
      obtain ⟨ne, ys⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨ys, pair x hx y ys ne⟩
    have p := card_le_card inc
    rwa [card_erase_of_mem hx] at p
  have hn : S.card ≤ 2 := by
    by_cases h : S.Nonempty
    · obtain ⟨x, hx⟩ := h
      have := lo x hx
      have := small_degrees G h4 S hs x hx
      omega
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      decide
  constructor
  · simpa only [List.length_cons, List.length_nil] using Nat.lt_succ_of_le hn
  · have hsum := sum_le_sum lo
    rw [sum_const, smul_eq_mul] at hsum
    refine le_trans ?_ hsum
    interval_cases h : S.card <;> decide

/-- Use the maximum degree in the neighbourhood of v for the retained set.
The error term pays for all internal edges of the neighbourhood and all
edges from the retained set into the remainder. -/
private theorem point_charge (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (S : Finset V) {k a b : ℕ} {prev : List ℕ} (hk : 3 ≤ k)
    (hp : Sound G (k-1) prev) (hs : Small G S k)
    (line : LineOK k prev S.card a b) (v : V) (hv : v ∈ S) :
    2 * (b + a * deg G S v) + 2 * (∑ x ∈ nb G S v, deg G S x) ≤
      2 * (deg G S v * deg G S v) + adjCount G S := by
  have hd := small_degrees G h4 S hs
  obtain ⟨u, hu, hm, hi, hr, size⟩ := choose_link G h4 S hk hs hv
  have hcost := keep_loss G S hk hd hv hu hm hi
  obtain ⟨len, count⟩ := hp _ hr
  rw [size] at len count
  have hlt : deg G S v < S.card := by
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h =>
      (mem_filter.mp (show v ∈ nb G S v by rw [h]; exact hv)).2.ne rfl⟩
  have ht : deg G (nb G S v) u ≤ deg G S v := card_le_card (filter_subset _ _)
  have q := line (deg G S v) (by omega) (le_min (hd v hv) (by omega))
    (deg G (nb G S v) u) ht len
  rw [mul_add 2 (deg G S v * deg G S v)] at q
  omega

/-- Summing over the centres cancels the two sums of squared degrees. -/
private theorem degree_charge (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (S : Finset V) {k a b e : ℕ} {prev : List ℕ} (hk : 3 ≤ k)
    (hp : Sound G (k-1) prev) (hs : Small G S k)
    (line : LineOK k prev S.card a b)
    (edges : adjCount G S = 2 * e) :
    S.card * b ≤ (S.card - 2 * a) * e := by
  have sum := sum_le_sum (point_charge G h4 S hk hp hs line)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum,
      sum_const, smul_eq_mul, neighbor_degree_sum,
      sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at sum
  have h : 2 * (S.card * b + a * adjCount G S) ≤ S.card * adjCount G S := by
    exact le_of_add_le_add_right (by rw [add_comm (S.card * adjCount G S)]; exact sum :
      2 * (S.card * b + a * adjCount G S) + 2 * (∑ v ∈ S, deg G S v * deg G S v) ≤
      S.card * adjCount G S + 2 * (∑ v ∈ S, deg G S v * deg G S v))
  rw [edges, mul_left_comm S.card 2] at h
  have h' := Nat.le_of_mul_le_mul_left h (by decide : 0 < 2)
  rw [Nat.sub_mul]
  rw [← mul_assoc a 2, mul_comm a 2] at h'
  omega

private theorem bound_applies (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (S : Finset V) {k val : ℕ} {prev : List ℕ} (hk : 3 ≤ k)
    (hp : Sound G (k-1) prev) (hs : Small G S k)
    (h : BoundOK k prev S.card val) : 2 * val ≤ adjCount G S := by
  rcases h with hz | ⟨a,b,_,line,strict⟩
  · rw [hz]; simp
  obtain ⟨e, he⟩ := adj_even G S
  have q := degree_charge G h4 S hk hp hs line he
  have v : val - 1 < e := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le strict q)
  omega

private theorem next_row (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (k : ℕ) (hk : 3 ≤ k) (prev row : List ℕ) (hp : Sound G (k-1) prev)
    (_ : 0 < row.length) (entries : ∀ n < row.length, BoundOK k prev n (row.getD n 0))
    (stop : BoundOK k prev row.length (row.length * (k-1) / 2 + 1)) :
    Sound G k row := by
  intro S hs
  have lt : S.card < row.length := by
    by_contra! ge
    obtain ⟨T, sub, sz⟩ := Finset.exists_subset_card_eq ge
    have st : Small G T k := fun U hU => hs U (hU.trans sub)
    have low := bound_applies G h4 T hk hp st (by rw [sz]; exact stop :
        BoundOK k prev T.card (row.length * (k-1) / 2 + 1))
    have upper := sum_le_sum (small_degrees G h4 T st)
    rw [sum_const, smul_eq_mul, sz] at upper
    change adjCount G T ≤ row.length * (k-1) at upper
    omega
  exact ⟨lt, bound_applies G h4 S hk hp hs (entries _ lt)⟩

/-- A free subset contains no maximal clique of size at least two.
An edge in it can be extended, and it has no triangles. -/
theorem free_bound {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (hf : Free G T) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro s hs
    by_contra! miss
    have sub : s ⊆ T := fun x hx => by simpa using miss x hx
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp hs.2
    have cl : G.IsClique (s : Set (Fin n)) := hs.1.1
    have ab := cl ha hb ne
    obtain ⟨z, za, zb⟩ := hf.1 a (sub ha) b (sub hb) ab
    have big : G.IsClique (↑(insert z s) : Set (Fin n)) := by
      rw [coe_insert]
      apply cl.insert
      intro x hx _
      by_cases xa : x = a
      · exact xa.symm ▸ za
      by_cases xb : x = b
      · exact xb.symm ▸ zb
      exact (hf.2 x (sub hx) a (sub ha) b (sub hb) ⟨cl hx ha xa, cl hx hb xb, ab⟩).elim
    have mem : z ∈ s := hs.1.2 big (subset_insert z s) (mem_insert_self z s)
    exact hf.2 z (sub mem) a (sub ha) b (sub hb) ⟨za, zb, ab⟩
  apply Nat.sInf_le
  exact ⟨Tᶜ, ht, by rw [card_compl, Fintype.card_fin]⟩

theorem free_nineteen {n : ℕ} (hn : 144 ≤ n)
    (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) :
    cliqueTransversalNumber G ≤ n - 19 := by
  obtain ⟨row, hs, sz⟩ := certified (Sound G) (base_row G h4) (next_row G h4)
  by_contra! fail
  have sm : Small G univ 19 := by
    intro T _ hf
    have := free_bound G T hf
    omega
  have len := (hs univ sm).1
  rw [card_univ, Fintype.card_fin] at len
  omega

end FreeGY19

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro G _ h4 _ _ _ _ _ _ _
  exact FreeGY19.free_nineteen (by decide) G h4
