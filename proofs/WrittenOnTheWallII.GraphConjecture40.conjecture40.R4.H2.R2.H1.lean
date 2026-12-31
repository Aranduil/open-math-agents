import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R2
import Mathlib

/-!
# A short cycle-cover proof through order seven

This proves the finite step of @s618392's reduction. The order-six statement
also occurs in R4 by @babababalllla. The earlier solution of R4.H1 by
@EHRobinson (PR #397580) uses a verified resolution certificate.
This proof uses no finite search or certificate. It gives the stronger
order-seven conclusion and proves a separate sufficient condition.
The idea of using Hall to get a cycle cover occurs in R4.H2.R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc99eb6ee7fb381e4acc562f00172853c3563a08/reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R4.H2.R2.lean
-- Credit: @s618392
-- Related: https://github.com/lefttosolve2/open-math-agents/pull/397580
-- Credit: @EHRobinson
-- Credit: @babababalllla

A set S of at least two rows of the split adjacency matrix must have
at least |S| columns with at least two entries among those rows. Otherwise,
take all the lighter columns and at most one heavier column to get a large
induced forest. This gives Hall even with the diagonal deleted. It also
forces both pair intersection properties of the closed matrix.

Color by cycles of a factor f. An arc x to f y permits the complete cycle
ending at x to be followed by the complete cycle starting at f y.
There are at most three colors. When there are three, each has size at
most three. The two pair intersection properties force a path visiting
all three colors, as proved in external and cross below.
-/

namespace ShortFactor

open SimpleGraph Finset Equiv Equiv.Perm

variable {V : Type}


/-- When the split graph has no induced forest larger than n+1, any
set S of at least two rows has at least |S| columns with two entries in S.
The argument works with either choice of rows. -/
lemma expansion [Fintype V] [DecidableEq V] (G : SimpleGraph (V ⊕ V))
    (hf : G.largestInducedForestSize ≤ Fintype.card V + 1)
    (L R : V ↪ (V ⊕ V)) (hd : ∀ i j, L i ≠ R j)
    (hl : ∀ i j, ¬ G.Adj (L i) (L j)) (hr : ∀ i j, ¬ G.Adj (R i) (R j))
    (S M : Finset V) (hs : 2 ≤ S.card)
    (hm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k, G.Adj (L i) (R k) → G.Adj (L j) (R k) → k ∈ M) :
    S.card ≤ M.card := by
  let T := if h : M.Nonempty then insert h.choose Mᶜ else Mᶜ
  have uniq : ∀ a ∈ T, ∀ b ∈ T, a ∈ M → b ∈ M → a = b := by
    unfold T
    split <;> simp only [mem_insert, mem_compl] <;> grind
  let U := S.map L ∪ T.map R
  let H := G.induce (U : Set (V ⊕ V))
  have part : ∀ x : (U : Set (V ⊕ V)), (∃ i ∈ S, x.val = L i) ∨ (∃ j ∈ T, x.val = R j) := by
    intro x
    have hx : x.val ∈ U := x.property
    simpa only [U, mem_union, mem_map, eq_comm] using hx
  have ac : H.IsAcyclic := by
    intro u p hp
    let D := p.toSubgraph.spanningCoe
    have le : D ≤ H := p.toSubgraph.spanningCoe_le
    have other := hp.isCycles_spanningCoe_toSubgraph
    have edge : D.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
    have hit : ∀ {x y}, D.Adj x y → ∀ i ∈ S, x.val = L i → ∃ k ∈ T, y.val = R k ∧ k ∈ M := by
      intro x y h i hi ex
      have hxy : G.Adj x.val y.val := le h
      rw [ex] at hxy
      rcases part y with ⟨j, _, ey⟩ | ⟨k, hk, ey⟩
      · rw [ey] at hxy
        exact (hl _ _ hxy).elim
      rw [ey] at hxy
      obtain ⟨z, hn, hyz⟩ := other.other_adj_of_adj h.symm
      have hzy : G.Adj z.val y.val := le hyz.symm
      rw [ey] at hzy
      rcases part z with ⟨j, hj, ez⟩ | ⟨r, _, ez⟩
      · rw [ez] at hzy
        exact ⟨k, hk, ey, hm i hi j hj (fun h => hn (Subtype.ext (by rw [ex, ez, h]))) k hxy hzy⟩
      · rw [ez] at hzy
        exact (hr _ _ hzy).elim
    have no : ∀ {x y}, D.Adj x y → ∀ i ∈ S, x.val = L i → False := by
      intro x y h i hi ex
      obtain ⟨z, hn, hxz⟩ := other.other_adj_of_adj h
      obtain ⟨j, hj, ey, jm⟩ := hit h i hi ex
      obtain ⟨k, hk, ez, km⟩ := hit hxz i hi ex
      exact hn (Subtype.ext (by rw [ey, ez, uniq j hj k hk jm km]))
    rcases part u with ⟨i, hi, e⟩ | ⟨i, _, e⟩
    · exact no edge i hi e
    rcases part p.snd with ⟨j, hj, f⟩ | ⟨j, _, f⟩
    · exact no edge.symm j hj f
    have h : G.Adj u.val p.snd.val := le edge
    rw [e, f] at h
    exact hr i j h
  have bound : U.card ≤ G.largestInducedForestSize :=
    le_csSup ⟨Fintype.card (V ⊕ V), fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨U, ac, rfl⟩
  have dis : Disjoint (S.map L) (T.map R) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    obtain ⟨j, -, e⟩ := mem_map.mp hy
    exact hd i j e.symm
  unfold U at bound
  rw [card_union_of_disjoint dis, card_map, card_map] at bound
  unfold T at bound
  split at bound
  · rename_i h
    rw [card_insert_of_notMem (by simpa using h.choose_spec), card_compl] at bound
    omega
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h] at bound
    simp only [compl_empty, card_univ] at bound
    omega


def Pairs (E : V → V → Prop) : Prop :=
  ∀ a b, a ≠ b → ∃ x y, x ≠ y ∧ E a x ∧ E b x ∧ E a y ∧ E b y

lemma pairs_of_bound [Fintype V] [DecidableEq V] (G : SimpleGraph (V ⊕ V))
    (hf : G.largestInducedForestSize ≤ Fintype.card V + 1)
    (L R : V ↪ (V ⊕ V)) (hd : ∀ i j, L i ≠ R j)
    (hl : ∀ i j, ¬ G.Adj (L i) (L j)) (hr : ∀ i j, ¬ G.Adj (R i) (R j)) :
    Pairs (fun a b => G.Adj (L a) (R b)) := by
  classical
  intro a b hab
  let M := univ.filter fun k => G.Adj (L a) (R k) ∧ G.Adj (L b) (R k)
  have hc : 1 < M.card := by
    apply lt_of_lt_of_le (b := ({a, b} : Finset V).card) (by rw [card_pair hab]; decide)
    apply expansion G hf L R hd hl hr _ _ (by rw [card_pair hab])
    intro i hi j hj hij k hx hy
    simp only [mem_insert, mem_singleton] at hi hj
    simp only [M, mem_filter, mem_univ, true_and]
    grind
  obtain ⟨x, y, hx, hy, h⟩ := one_lt_card_iff.mp hc
  exact ⟨x, y, h, (mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2, (mem_filter.mp hy).2⟩

def splitGraph (D : V → V → Prop) := SimpleGraph.fromRel (fun x y : V ⊕ V =>
    ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ D u v))

def closed (D : V → V → Prop) (u v : V) := u = v ∨ D u v

lemma factor [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (hn : 2 ≤ Fintype.card V) (hf : (splitGraph D).largestInducedForestSize ≤ Fintype.card V + 1) :
    (∃ f : Perm V, ∀ i, D i (f i)) ∧ Pairs (closed D) ∧ Pairs (fun a b => closed D b a) := by
  let G := splitGraph D
  let L : V ↪ (V ⊕ V) := Function.Embedding.inl
  let R : V ↪ (V ⊕ V) := Function.Embedding.inr
  have hl : ∀ i j, ¬ G.Adj (L i) (L j) := by simp [G, splitGraph, fromRel_adj, L]
  have hr : ∀ i j, ¬ G.Adj (R i) (R j) := by simp [G, splitGraph, fromRel_adj, R]
  have hd : ∀ i j, L i ≠ R j := fun _ _ => Sum.inl_ne_inr
  have he : ∀ i j, G.Adj (L i) (R j) ↔ closed D i j := by
    simp [G, splitGraph, fromRel_adj, L, R, closed]
  have hP : Pairs (closed D) := by
    simpa only [Pairs, he] using pairs_of_bound G hf L R hd hl hr
  refine ⟨?_, hP, ?_⟩
  · let t := fun i => univ.filter (fun j => D i j)
    have hh : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := by
      intro S
      rcases lt_trichotomy S.card 1 with h|h|h
      · omega
      · obtain ⟨i, rfl⟩ := card_eq_one.mp h
        obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
          by_contra! heq
          have hle : (univ : Finset V).card ≤ 1 :=
            Finset.card_le_one.mpr (fun a _ b _ => (heq a).symm.trans (heq b))
          rw [card_univ] at hle
          omega
        obtain ⟨x, y, hxy, hx, _, hy, _⟩ := hP i j hij
        rw [card_singleton, singleton_biUnion]
        apply card_pos.mpr
        rcases hx with e|a
        · exact ⟨y, mem_filter.mpr ⟨mem_univ _, hy.resolve_left (by grind)⟩⟩
        · exact ⟨x, mem_filter.mpr ⟨mem_univ _, a⟩⟩
      · apply expansion G hf L R hd hl hr _ _ h
        intro i hi j hj hij k hx hy
        apply mem_biUnion.mpr
        have hx' := (he i k).mp hx
        have hy' := (he j k).mp hy
        rcases hx' with e|a
        · exact ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hy'.resolve_left (by grind)⟩⟩
        · exact ⟨i, hi, mem_filter.mpr ⟨mem_univ _, a⟩⟩
    obtain ⟨f, fi, ft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hh
    exact ⟨Equiv.ofBijective f ⟨fi, Finite.injective_iff_surjective.mp fi⟩,
      fun i => (mem_filter.mp (ft i)).2⟩
  · have he' : ∀ i j, G.Adj (R i) (L j) ↔ closed D j i :=
      fun i j => ⟨fun h => (he j i).mp h.symm, fun h => ((he j i).mpr h).symm⟩
    simpa only [Pairs, he'] using pairs_of_bound G hf R L (fun i j => (hd j i).symm) hr hl


section Colors
variable {K : Type} (c : V → K) (E : V → V → Prop)

/-- There is no directed two-edge path meeting three different colors. -/
def Blocked : Prop := ∀ a b d, E a b → E b d → c a ≠ c b → c b ≠ c d → c a = c d

/-- Every color has at most three vertices. -/
def Small : Prop := ∀ x y z w, c x = c y → c x = c z → c x = c w →
    x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w → False

def Third : Prop := ∀ x y, ∃ z, c x ≠ c z ∧ c y ≠ c z

/-- A vertex with no outgoing edge of another color forces all cross
edges through its own color. Two vertices in the other two colors
then need two common predecessors and two common successors there.
These four vertices are distinct. -/
lemma external (sm : Small c) (many : Third c) (out : Pairs E)
    (inc : Pairs (fun a b => E b a)) (h : Blocked c E) (v : V) :
    ∃ w, E v w ∧ c v ≠ c w := by
  by_contra! none
  obtain ⟨b, hb, -⟩ := many v v
  obtain ⟨d, hd, hbd⟩ := many v b
  have touch : ∀ i j, E i j → c i ≠ c j → c j ≠ c v → c i = c v := by
    intro i j e hij hj
    obtain ⟨k, _, _, ej, ev, -⟩ := out j v (by grind)
    exact (h i j k e ej hij (by rw [← none k ev]; exact hj)).trans (none k ev).symm
  have ne : b ≠ d := by grind
  obtain ⟨x, y, xy, bx, dx, by', dy⟩ := out b d ne
  obtain ⟨z, w, zw, zb, zd, wb, wd⟩ := inc b d ne
  have ends : ∀ i, E b i → E d i → c i = c v := by
    intro i bi di
    by_contra hi
    by_cases he : c b = c i
    · exact hd (touch d i di (by grind) hi).symm
    · exact hb (touch b i bi he hi).symm
  have starts : ∀ i, E i b → E i d → c i = c v := by
    intro i ib id
    by_cases he : c i = c b
    · exact touch _ _ id (by grind) hd.symm
    · exact touch _ _ ib he hb.symm
  have X := ends x bx dx
  have Y := ends y by' dy
  have Z := starts z zb zd
  have W := starts w wb wd
  have sep : ∀ i j, E b i → c i = c v → E j d → i ≠ j := by
    intro i j bi ei jd e
    subst j
    exact hbd (h _ _ _ bi jd (by grind) (by grind))
  exact sm x y z w (X.trans Y.symm) (X.trans Z.symm) (X.trans W.symm)
    xy (sep _ _ bx X zd) (sep _ _ bx X wd) (sep _ _ by' Y zd) (sep _ _ by' Y wd) zw

lemma cross [Nonempty V] (sm : Small c) (many : Third c) (out : Pairs E)
    (inc : Pairs (fun a b => E b a)) :
    ∃ a b d, E a b ∧ E b d ∧ c a ≠ c b ∧ c b ≠ c d ∧ c a ≠ c d := by
  by_contra! h
  have go := external c E sm many out inc h
  have back := external c (fun i j => E j i) sm many inc out
    (fun a b d ba db ab bd => (h d b a db ba bd.symm ab.symm).symm)
  have collect : ∀ i j k, E i j → c i ≠ c j → c i ≠ c k → c j ≠ c k →
      ∃ l, E k l ∧ c l = c j := by
    intro i j k ij ci ik jk
    obtain ⟨l, _, _, jl, kl, -⟩ := out j k (by grind)
    refine ⟨l, kl, ?_⟩
    by_contra ne
    have il := h i j l ij jl ci (Ne.symm ne)
    obtain ⟨m, lm, cl⟩ := go l
    exact jk ((h j l m jl lm (Ne.symm ne) cl).trans (h k l m kl lm (by grind) cl).symm)
  obtain ⟨a⟩ := (inferInstance : Nonempty V)
  obtain ⟨b, ab, ca⟩ := go a
  obtain ⟨k, ak, bk⟩ := many a b
  obtain ⟨t, ta, ct⟩ := back a
  have tb := h t a b ta ab ct.symm ca
  obtain ⟨l, kl, cl⟩ := collect a b k ab ca ak bk
  obtain ⟨m, km, cm⟩ := collect t a k ta ct.symm (by grind) ak
  obtain ⟨u, uk, cu⟩ := back k
  have ul := h u k l uk kl cu.symm (by grind)
  have um := h u k m uk km cu.symm (by grind)
  grind

end Colors


variable {K : Type}

/-- Two distinct colors account for at least four vertices, leaving
at most three. In particular there cannot be two further colors. -/
lemma remaining [Fintype V] (c : V → K) (f : V → V)
    (fix : ∀ v, f v ≠ v) (same : ∀ v, c (f v) = c v)
    (hn : Fintype.card V ≤ 7) {a b : V} (ab : c a ≠ c b)
    {x y z w : V} (hx : c x ≠ c a ∧ c x ≠ c b) (hy : c y ≠ c a ∧ c y ≠ c b)
    (hz : c z ≠ c a ∧ c z ≠ c b) (hw : c w ≠ c a ∧ c w ≠ c b)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    False := by
  classical
  let T : Finset V := {a, f a, b, f b}
  have ea := same a
  have eb := same b
  have ha := fix a
  have hb := fix b
  have count : 3 < T.card := by
    apply three_lt_card.mpr
    exact ⟨a, by simp [T], f a, by simp [T], b, by simp [T], f b, by simp [T], by grind⟩
  have mem : ∀ i, c i ≠ c a ∧ c i ≠ c b → i ∈ Tᶜ := by
    intro i h
    simp only [T, mem_compl, mem_insert, mem_singleton]
    grind
  have big : 3 < Tᶜ.card :=
    three_lt_card.mpr ⟨x, mem x hx, y, mem y hy, z, mem z hz, w, mem w hw, xy,xz,xw,yz,yw,zw⟩
  rw [card_compl] at big
  omega

/-- One, two or three colors can be visited in order. Only in the last
case are two common neighbors needed. -/
lemma itinerary [Fintype V] [Nonempty V] (c : V → K) (f : V → V)
    (fix : ∀ v, f v ≠ v) (same : ∀ v, c (f v) = c v)
    (hn : Fintype.card V ≤ 7) (E : V → V → Prop) (out : Pairs E)
    (inc : Pairs (fun i j => E j i)) :
    (∃ a, ∀ v, c v = c a) ∨
    (∃ a b, c a ≠ c b ∧ E a b ∧ ∀ v, c v = c a ∨ c v = c b) ∨
    (∃ a b d, c a ≠ c b ∧ c a ≠ c d ∧ c b ≠ c d ∧ E a b ∧ E b d ∧
      ∀ v, c v = c a ∨ c v = c b ∨ c v = c d) := by
  by_cases many : Third c
  · right; right
    have sm : Small c := by
      intro x y z w ey ez ew
      obtain ⟨a, xa, _⟩ := many x x
      obtain ⟨b, xb, ab⟩ := many x a
      exact remaining c f fix same hn ab (x := x) (y := y) (z := z) (w := w)
        ⟨xa, xb⟩ (by grind) (by grind) (by grind)
    obtain ⟨a, b, d, e, g, ab, bd, ad⟩ := cross c E sm many out inc
    refine ⟨a, b, d, ab, ad, bd, e, g, ?_⟩
    intro v
    by_contra! h
    have hv := same v
    have hd := same d
    exact remaining c f fix same hn ab (x := d) (y := f d) (z := v) (w := f v)
      (by grind) (by grind) (by grind) (by grind) (fix d).symm (by grind) (by grind)
      (by grind) (by grind) (fix v).symm
  · unfold Third at many
    push Not at many
    obtain ⟨a, b, cover⟩ := many
    by_cases ab : c a = c b
    · exact Or.inl ⟨a, fun v => by have := cover v; grind⟩
    right; left
    obtain ⟨w, _, _, aw, bw, -⟩ := out a b (by grind)
    by_cases h : c w = c b
    · exact ⟨a, w, by grind, aw, fun v => by have := cover v; grind⟩
    · have := cover w
      exact ⟨b, w, by grind, bw, fun v => by have := cover v; grind⟩


section Lists
variable [Fintype V] [DecidableEq V] (f : Perm V) (D : V → V → Prop)

/-- Cut just after x, so a whole cycle starts at f x and ends at x. -/
def piece (x : V) := f.toList (f x)

lemma trace (good : ∀ v, D v (f v)) (x : V) : (piece f x).IsChain D := by
  unfold piece
  apply List.isChain_iff_getElem.mpr
  intro i hi
  rw [getElem_toList, getElem_toList, pow_succ', mul_apply]
  exact good _

lemma endpoints (fix : ∀ v, f v ≠ v) (x : V) :
    (piece f x).head? = some (f x) ∧ (piece f x).getLast? = some x := by
  have start : ∀ u, (f.toList u).head? = some u := by
    intro u
    have hs : u ∈ f.support := mem_support.mpr (fix u)
    have hne : f.toList u ≠ [] := fun e => (toList_eq_nil_iff.mp e) hs
    rw [List.head?_eq_some_head hne, List.head_eq_getElem, toList_getElem_zero f u hs]
  refine ⟨start (f x), ?_⟩
  have rot : piece f x = (f.toList x).rotate 1 := by
    simpa [piece] using toList_pow_apply_eq_rotate f x 1
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (start x)
  rw [rot, hl, List.rotate_cons_succ, List.rotate_zero, List.getLast?_concat]

lemma perm_path [Nonempty V] (loop : ∀ i, ¬ D i i) (good : ∀ i, D i (f i))
    (hn : Fintype.card V ≤ 7) (out : Pairs (closed D)) (inc : Pairs (fun i j => closed D j i)) :
    ∃ P : List V, P.Nodup ∧ P.IsChain D ∧ ∀ v, v ∈ P := by
  let c : V → Quotient (SameCycle.setoid f) := Quotient.mk (SameCycle.setoid f)
  have fix : ∀ i, f i ≠ i := by intro i e; exact loop i (by simpa only [e] using good i)
  have same : ∀ i, c (f i) = c i := fun i =>
    Quotient.sound (show f.SameCycle (f i) i from (SameCycle.refl f i).apply_left)
  have mem : ∀ i v, v ∈ piece f i ↔ c v = c i := by
    intro i v
    rw [← same i]
    exact mem_toList_iff.trans ⟨fun h => Quotient.sound h.1.symm,
      fun h => ⟨(show f.SameCycle v (f i) from Quotient.exact h).symm, mem_support.mpr (fix _)⟩⟩
  let E := fun i j => closed D i (f j)
  have out' : Pairs E := by
    intro i j hij
    obtain ⟨x, y, hxy, xx, yx, xy, yy⟩ := out i j hij
    refine ⟨f.symm x, f.symm y, f.symm.injective.ne hxy, ?_⟩
    simpa only [E, f.apply_symm_apply] using And.intro xx (And.intro yx (And.intro xy yy))
  have inc' : Pairs (fun i j => E j i) := fun a b ab => inc (f a) (f b) (f.injective.ne ab)
  have crossEdge : ∀ a b, c a ≠ c b → E a b →
      ∀ x ∈ (piece f a).getLast?, ∀ y ∈ (piece f b).head?, D x y := by
    intro a b ab e
    have step : D a (f b) := e.resolve_left (fun h => ab ((congrArg c h).trans (same b)))
    simpa only [(endpoints f fix a).2, (endpoints f fix b).1, Option.mem_some_iff,
      forall_eq, forall_eq'] using step
  have nd : ∀ i, (piece f i).Nodup := fun _ => nodup_toList _ _
  have ch := trace f D good
  rcases itinerary c f fix same hn E out' inc' with ⟨a, ha⟩ | ⟨a,b,ab,e,cov⟩ |
      ⟨a,b,d,ab,ad,bd,e,g,cov⟩
  · exact ⟨piece f a, nd a, ch a, fun v => (mem a v).mpr (ha v)⟩
  · refine ⟨piece f a ++ piece f b, ?_, (ch a).append (ch b) (crossEdge a b ab e), ?_⟩
    · simp only [List.nodup_append, nd, mem]; grind
    · simpa only [List.mem_append, mem] using cov
  · refine ⟨(piece f a ++ piece f b) ++ piece f d, ?_, ?_, ?_⟩
    · simp only [List.nodup_append, nd, List.mem_append, mem]; grind
    · apply ((ch a).append (ch b) (crossEdge a b ab e)).append (ch d)
      simpa only [List.getLast?_append, (endpoints f fix b).2, Option.some_or] using crossEdge b d bd g
    · simpa only [List.mem_append, mem, or_assoc] using cov

end Lists


/-- Traceability through order seven, with no prior degree assumption. -/
theorem through_seven [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (loop : ∀ i, ¬ D i i) (lo : 1 ≤ Fintype.card V) (hi : Fintype.card V ≤ 7)
    (hf : (splitGraph D).largestInducedForestSize ≤ Fintype.card V + 1) :
    ∃ P : List V, P.Nodup ∧ P.IsChain D ∧ ∀ v, v ∈ P := by
  let : Nonempty V := Fintype.card_pos_iff.mp lo
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨⟨f, good⟩, out, inc⟩ := factor D hn hf
    exact perm_path f D loop good hi out inc
  · obtain ⟨x⟩ := (inferInstance : Nonempty V)
    have ss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨[x], by simp, by simp, fun v => by simp [Subsingleton.elim v x]⟩

end ShortFactor

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R2.H1 := by
  intro V _ _ adj _ hlo hn h6 hf
  exact ShortFactor.through_seven adj hlo hn (by omega) hf
