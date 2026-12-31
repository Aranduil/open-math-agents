import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2_H1_R1
import Mathlib
/-!
# Orientations of subcubic trees with many vertices of degree two

The statement proved is H1 of the imported split. Let T be a tree of maximum degree at
most three that is not a star. If T is a path, or if T has at least 65 b + 28 vertices
of degree two, where b is the number of its vertices of degree three, then T has an
orientation D such that every tournament G in which some in- or out-degree is above half
the order has homomorphism density of D at most (1/2) to the number of edges of T.

Scope. The other trees of maximum degree three that are not stars are H2 of the split.
This file does not settle H2 or the conjecture, although some of those trees are known.
The constants 65 and 28 are not best possible.

Credit. Related cases are known, among them paths directed one way (Sah, Sawhney and
Zhao, Paths of given length in tournaments), which cover the path case here, paths with
few changes of direction (Chen and Lin, arXiv 2609.14655) and three-legged spiders
(Chen, Clemen and Noel, arXiv 2605.14138). Bounding the operator of a tournament along a
chain is the method of Chen and Lin; the estimates used here are elementary averages. No
priority is claimed.

Outline. Root T at a leaf and orient every chain in one direction and the two branches
at each vertex of degree three in opposite directions. The homomorphism density times 2
to the number of edges is at most the average of a function that is passed up the tree.
Each long chain lowers a cost that the branch vertices raise by a bounded amount, so
enough vertices of degree two give the bound.
-/

open SimpleGraph
namespace OMA.ChainTree
noncomputable section
open scoped Classical
variable {V W : Type}

inductive Shape
  | tip
  | up (t : Shape)
  | fork (l r : Shape)

def Shape.unary : Shape → ℕ
  | .tip => 0
  | .up t => t.unary + 1
  | .fork l r => l.unary + r.unary

def Shape.forks : Shape → ℕ
  | .tip => 0
  | .up t => t.forks
  | .fork l r => l.forks + r.forks + 1

def Shape.slots : Shape → ℕ → ℕ
  | .tip, j => min j 2
  | .up t, j => t.slots (j + 1)
  | .fork l r, j => min j 2 + l.slots 0 + r.slots 0

def Shape.edges (t : Shape) := t.unary + 2 * t.forks

def Fits (t : Shape) : Prop :=
  64 * t.forks + 130 * t.slots 0 ≤ 9 * t.unary

def price (t : Shape) (j : ℕ) : ℝ :=
  (64 * (t.forks : ℝ) + 130 * t.slots j - 9 * ((t.unary : ℝ) + j)) / 18

def toll (j : ℕ) : ℝ := (130 * (min j 2 : ℕ) - 9 * (j : ℝ)) / 18

section
variable [DecidableEq V] (T : SimpleGraph V)

inductive Layout : V → Finset V → Shape → Prop
  | tip (r : V) : Layout r {r} .tip
  | up {r a : V} {s : Finset V} {t : Shape} :
      T.Adj r a → r ∉ s → Layout a s t → Layout r (insert r s) (.up t)
  | fork {r a b : V} {s u : Finset V} {l t : Shape} :
      T.Adj r a → T.Adj r b → r ∉ s → r ∉ u → Disjoint s u →
      Layout a s l → Layout b u t → Layout r (insert r (s ∪ u)) (.fork l t)

variable [Fintype V] [DecidableRel T.Adj]

def side (p r : V) : Finset V :=
  Finset.univ.filter (fun v => (T.deleteEdges {s(p, r)}).Reachable r v)

def num (k : ℕ) (s : Finset V) : ℕ := (s.filter fun v => T.degree v = k).card

def Many : Prop := 65 * num T 3 Finset.univ + 28 ≤ num T 2 Finset.univ

def Eligible : Prop :=
  Many T ∨ num T 3 Finset.univ = 0 ∨
    ∃ (r : V) (t : Shape), T.degree r = 1 ∧
      Layout T r Finset.univ (.up t) ∧ Fits (.up t)

end

def HA : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) → T.maxDegree ≤ 3 →
    Eligible T →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament →
          (∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
                Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card) →
          Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

structure Skew (W : Type) where
  c : W → W → ℝ
  flip : ∀ i j, c i j = -c j i
  small : ∀ i j, (c i j) ^ 2 ≤ 1

def Skew.rev (A : Skew W) : Skew W where
  c i j := A.c j i
  flip i j := A.flip j i
  small i j := A.small j i

def signK (A : Skew W) (b : Bool) : Skew W := if b then A else A.rev

def completed (G : Digraph W) [DecidableRel G.Adj] : Skew W where
  c i j := (if G.Adj i j then 1 else 0) - (if G.Adj j i then 1 else 0)
  flip i j := (neg_sub _ _).symm
  small i j := by split_ifs <;> norm_num

variable [Fintype W]

def av (f : W → ℝ) : ℝ := Finset.univ.expect f
def dot (f g : W → ℝ) := av (fun i => f i * g i)
def sqn (f : W → ℝ) := dot f f
def ctr (f : W → ℝ) := fun i => f i - av f
def C (A : Skew W) (f : W → ℝ) := fun i => dot (A.c i) f
def K (A : Skew W) (f : W → ℝ) := fun i => av (fun j => (1 + A.c i j) * f j)
def d (A : Skew W) := C A 1
def delta (A : Skew W) := sqn (d A)
def Q (A : Skew W) (f : W → ℝ) := sqn f - 2 * av f * dot (d A) f

def B (A : Skew W) (f : W → ℝ) := ctr (C A (ctr f))
def moment4 (A : Skew W) := av (fun i => av (fun j => dot (A.c i) (A.c j) ^ 2))

def scale (A : Skew W) (x : W → ℝ) (j : ℕ) :=
  Real.exp ((9 - (j : ℝ)) * delta A / 2 + sqn x)

def source (A : Skew W) (x : W → ℝ) (j : ℕ) :=
  (K A)^[j] (1 + x)

def driven (A : Skew W) (x : W → ℝ) : ℕ → W → ℝ
  | 0 => 0
  | j + 1 => fun i => av (source A x j) * d A i + B A (driven A x j) i

def Cost (f : W → ℝ) (L : ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ ∃ (m : ℝ) (x : W → ℝ), 0 < m ∧ av x = 0 ∧
    (∀ i, f i ≤ m * (1 + x i)) ∧ Real.log m + 73 / 20 * sqn x ≤ L

def msg (A : Skew W) : Shape → Bool → W → ℝ
  | .tip, _ => 1
  | .up t, b => K (signK A b) (msg A t b)
  | .fork l r, _ => K A (msg A l true) * K A.rev (msg A r false)

def Message := ∀ {U : Type} [Fintype U], Skew U → U → ℝ

def value (t : Shape) (b : Bool) : Message := fun A => msg A t b

def graft (F H : Message) (b : Bool) : Message :=
  fun A => F A * K (signK A b) (H A)

def Maps (R : Digraph V) (G : Digraph W) (f : V → W) : Prop :=
  ∀ i j, R.Adj i j → G.Adj (f i) (f j)

def mass (R : Digraph V) (G : Digraph W) (k : ℕ) (f : V → W) : ℝ :=
  if Maps R G f then 2 ^ k else 0

def Outside (s : Finset V) (H : (V → W) → W → ℝ) : Prop :=
  ∀ f g, (∀ i, i ∉ s → f i = g i) → H f = H g

def PartialDir (T : SimpleGraph V) (s : Finset V) (R : Digraph V) : Prop :=
  ∀ i j, R.Adj i j → i ∈ s ∧ j ∈ s ∧ T.Adj i j ∧ ¬ R.Adj j i

def attach (R S : Digraph V) (r a : V) (b : Bool) : Digraph V :=
  ⟨fun i j => R.Adj i j ∨ S.Adj i j ∨
    if b then i = r ∧ j = a else i = a ∧ j = r⟩

variable [Fintype V] [DecidableEq V]

def Bound (R : Digraph V) (s : Finset V) (r : V) (k : ℕ) (F : Message) : Prop :=
  ∀ {U : Type} [Fintype U] [Nonempty U] (G : Digraph U) [DecidableRel G.Adj],
    G.IsTournament → ∀ H : (V → U) → U → ℝ, Outside s H → (∀ f i, 0 ≤ H f i) →
      av (fun f => mass R G k f * H f (f r)) ≤
        av (fun f => av (fun i => F (completed G) i * H f i))

def Realizes (T : SimpleGraph V) (s : Finset V) (r : V) (k : ℕ) (F : Message) : Prop :=
  r ∈ s ∧ ∃ R : Digraph V, PartialDir T s R ∧ Bound R s r k F

end
end OMA.ChainTree

open SimpleGraph

namespace OMA.ChainTree
noncomputable section
open scoped Classical
variable {V W : Type}

section Graph
variable [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

private theorem pg_num_insert {r : V} {s : Finset V} (hr : r ∉ s) (k : ℕ) :
    num T k (insert r s) = num T k s + (if T.degree r = k then 1 else 0) := by
  unfold num
  rw [Finset.filter_insert]
  by_cases h : T.degree r = k
  · have hn : r ∉ s.filter (fun v => T.degree v = k) :=
      fun hx => hr (Finset.mem_filter.mp hx).1
    simp only [if_pos h, Finset.card_insert_of_notMem hn]
  · simp only [if_neg h, Nat.add_zero]

private theorem pg_num_union {s u : Finset V} (h : Disjoint s u) (k : ℕ) :
    num T k (s ∪ u) = num T k s + num T k u := by
  unfold num
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)

theorem side_layout (ht : T.IsTree) (hd : T.maxDegree ≤ 3) {p r : V} (e : T.Adj p r)
    (hparts : ∀ {i j : V}, T.Adj i j →
      let ch := (T.neighborFinset j).erase i
      side T i j = insert j (ch.biUnion (side T j)) ∧
      (∀ a ∈ ch, j ∉ side T j a) ∧
      (∀ a ∈ ch, ∀ b ∈ ch, a ≠ b → Disjoint (side T j a) (side T j b))) :
    ∃ t : Shape, Layout T r (side T p r) t ∧
      t.forks = num T 3 (side T p r) ∧ t.unary = num T 2 (side T p r) := by
  induction hs : side T p r using Finset.strongInductionOn generalizing p r with | _ s ih
  subst s
  let ch := (T.neighborFinset r).erase p
  have part : side T p r = insert r (ch.biUnion (side T r)) := (hparts e).1
  have adj (a : V) (ha : a ∈ ch) : T.Adj r a :=
    (T.mem_neighborFinset r a).mp (Finset.mem_erase.mp ha).2
  have fresh (a : V) (ha : a ∈ ch) : r ∉ side T r a := (hparts e).2.1 a ha
  have child (a : V) (ha : a ∈ ch) :
      ∃ t : Shape, Layout T a (side T r a) t ∧
        t.forks = num T 3 (side T r a) ∧ t.unary = num T 2 (side T r a) := by
    have hlt : side T r a ⊂ side T p r := by
      rw [part]
      exact Finset.ssubset_iff.mpr ⟨r, fresh a ha,
        Finset.insert_subset_insert r (Finset.subset_biUnion_of_mem _ ha)⟩
    exact ih _ hlt (p := r) (r := a) (adj a ha) rfl
  have hdeg : ch.card + 1 = T.degree r :=
    Finset.card_erase_add_one ((T.mem_neighborFinset r p).mpr e.symm)
  have hcases : ch.card = 0 ∨ ch.card = 1 ∨ ch.card = 2 := by
    have := (T.degree_le_maxDegree r).trans hd
    omega
  rcases hcases with h | h | h
  · have hr : T.degree r = 1 := by omega
    rw [part, Finset.card_eq_zero.mp h, Finset.biUnion_empty, insert_empty_eq]
    refine ⟨.tip, Layout.tip _, ?_, ?_⟩ <;>
      simp [Shape.forks, Shape.unary, num, Finset.filter_singleton, hr]
  · have hr : T.degree r = 2 := by omega
    obtain ⟨a, hch⟩ := Finset.card_eq_one.mp h
    have ha : a ∈ ch := hch.symm ▸ Finset.mem_singleton_self a
    obtain ⟨t, ht, hf, hu⟩ := child a ha
    rw [part, hch, Finset.singleton_biUnion]
    refine ⟨.up t, Layout.up (adj a ha) (fresh a ha) ht, ?_, ?_⟩ <;>
      simp [Shape.forks, Shape.unary, pg_num_insert T (fresh a ha), hr, hf, hu]
  · have hr : T.degree r = 3 := by omega
    obtain ⟨a, b, hab, hch⟩ := Finset.card_eq_two.mp h
    have ha : a ∈ ch := by simp [hch]
    have hb : b ∈ ch := by simp [hch]
    obtain ⟨l, hl, hlf, hlu⟩ := child a ha
    obtain ⟨t, ht, htf, htu⟩ := child b hb
    have hdis := (hparts e).2.2 a ha b hb hab
    have hn : r ∉ side T r a ∪ side T r b := by simp [fresh a ha, fresh b hb]
    rw [part, hch, Finset.biUnion_insert, Finset.singleton_biUnion]
    refine ⟨.fork l t, Layout.fork (adj a ha) (adj b hb) (fresh a ha) (fresh b hb)
      hdis hl ht, ?_, ?_⟩ <;>
      simp [Shape.forks, Shape.unary, pg_num_insert T hn, pg_num_union T hdis, hr,
        hlf, hlu, htf, htu]

theorem leaf_layout (ht : T.IsTree) (hd : T.maxDegree ≤ 3)
    {p : V} (hp : T.degree p = 1)
    (hside : ∀ {i j : V}, T.Adj i j →
      j ∈ side T i j ∧ i ∉ side T i j ∧
      (∀ u v, u ∈ side T i j → T.Adj u v → v ∉ side T i j → u = j ∧ v = i) ∧
      (∀ s : Finset V, j ∈ s →
        (∀ u v, u ∈ s → T.Adj u v → (u ≠ j ∨ v ≠ i) → v ∈ s) → side T i j ⊆ s))
    (hbuild : ∀ {i j : V}, T.Adj i j → ∃ t : Shape, Layout T j (side T i j) t ∧
      t.forks = num T 3 (side T i j) ∧ t.unary = num T 2 (side T i j)) :
    ∃ t : Shape, Layout T p Finset.univ (.up t) ∧
      t.forks = num T 3 Finset.univ ∧ t.unary = num T 2 Finset.univ := by
  obtain ⟨r, e, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hp
  obtain ⟨hr, hn, exitSide, _⟩ := hside e
  have full : insert p (side T p r) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    have hv := (reachable_iff_reflTransGen p v).mp (ht.connected p v)
    induction hv with
    | refl => exact Finset.mem_insert_self _ _
    | @tail i j _ hij ih =>
      apply Finset.mem_insert.mpr
      rcases Finset.mem_insert.mp ih with h | h
      · subst i
        exact Or.inr ((uniq j hij).symm ▸ hr)
      · by_cases hj : j ∈ side T p r
        · exact Or.inr hj
        · exact Or.inl (exitSide i j h hij hj).2
  obtain ⟨t, hl, hf, hu⟩ := hbuild e
  rw [← full]
  refine ⟨t, Layout.up e hn hl, ?_, ?_⟩ <;> simp [pg_num_insert T hn, hp, hf, hu]

theorem slot_bound (t : Shape) (j : ℕ) : t.slots j ≤ 4 * t.forks + 2 := by
  induction t generalizing j with
  | tip => simp [Shape.slots, Shape.forks]
  | up t ih => exact ih (j + 1)
  | fork l r hl hr =>
    have := hl 0
    have := hr 0
    simp only [Shape.slots, Shape.forks]
    omega

end Graph
end
end OMA.ChainTree

open SimpleGraph

namespace OMA.ChainTree
noncomputable section
open scoped Classical
variable {V W : Type}

section Graph
variable [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

theorem side_properties (ht : T.IsTree) {p r : V} (e : T.Adj p r) :
    r ∈ side T p r ∧ p ∉ side T p r ∧
    (∀ i j, i ∈ side T p r → T.Adj i j → j ∉ side T p r → i = r ∧ j = p) ∧
    (∀ s : Finset V, r ∈ s →
      (∀ i j, i ∈ s → T.Adj i j → (i ≠ r ∨ j ≠ p) → j ∈ s) → side T p r ⊆ s) := by
  have memSide (i : V) : i ∈ side T p r ↔ (T.deleteEdges {s(p, r)}).Reachable r i := by
    simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
  have hp : p ∉ side T p r := by
    intro h
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic e)
      ((memSide p).mp h).symm
  refine ⟨(memSide r).mpr Reachable.rfl, hp, ?_, ?_⟩
  · intro i j hi hij hj
    have he : s(i, j) = s(p, r) := by
      by_contra hne
      have hs : (T.deleteEdges {s(p, r)}).Adj i j :=
        deleteEdges_adj.mpr ⟨hij, fun h => hne (Set.mem_singleton_iff.mp h)⟩
      exact hj ((memSide j).mpr (((memSide i).mp hi).trans hs.reachable))
    rcases Sym2.eq_iff.mp he with ⟨hip, _⟩ | h
    · subst i
      exact (hp hi).elim
    · exact h
  · intro S hr step v hv
    have walk := (reachable_iff_reflTransGen r v).mp ((memSide v).mp hv)
    clear hv
    induction walk with
    | refl => exact hr
    | @tail i j _ hij ih =>
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hij
      refine step i j ih hadj ?_
      by_cases hi : i = r
      · exact Or.inr fun hj => hne (Set.mem_singleton_iff.mpr
          (Sym2.eq_iff.mpr (Or.inr ⟨hi, hj⟩)))
      · exact Or.inl hi

theorem side_partition (ht : T.IsTree) {p r : V} (e : T.Adj p r)
    (hside : ∀ {i j : V}, T.Adj i j →
      j ∈ side T i j ∧ i ∉ side T i j ∧
      (∀ u v, u ∈ side T i j → T.Adj u v → v ∉ side T i j → u = j ∧ v = i) ∧
      (∀ s : Finset V, j ∈ s →
        (∀ u v, u ∈ s → T.Adj u v → (u ≠ j ∨ v ≠ i) → v ∈ s) → side T i j ⊆ s)) :
    let ch := (T.neighborFinset r).erase p
    side T p r = insert r (ch.biUnion (side T r)) ∧
    (∀ a ∈ ch, r ∉ side T r a) ∧
    (∀ a ∈ ch, ∀ b ∈ ch, a ≠ b → Disjoint (side T r a) (side T r b)) := by
  intro ch
  obtain ⟨hr, _, exitSide, minimal⟩ := hside e
  have adj (a : V) (ha : a ∈ ch) : T.Adj r a :=
    (T.mem_neighborFinset r a).mp (Finset.mem_erase.mp ha).2
  have fresh (a : V) (ha : a ∈ ch) : r ∉ side T r a := (hside (adj a ha)).2.1
  have propagate (a : V) (ha : a ∈ ch) (P : V → Prop) (start : P a)
      (step : ∀ i j, i ≠ r → P i → T.Adj i j → P j) :
      ∀ x ∈ side T r a, P x := by
    obtain ⟨ha', _, exitChild, minimalChild⟩ := hside (adj a ha)
    have sub : side T r a ⊆ (side T r a).filter P := by
      refine minimalChild _ (Finset.mem_filter.mpr ⟨ha', start⟩) ?_
      intro i j hi hij hne
      obtain ⟨hi, hpi⟩ := Finset.mem_filter.mp hi
      have hir : i ≠ r := by
        intro h
        subst i
        exact fresh a ha hi
      refine Finset.mem_filter.mpr ⟨?_, step i j hir hpi hij⟩
      by_contra hj
      obtain ⟨hia, hjr⟩ := exitChild i j hi hij hj
      exact hne.elim (fun h => h hia) (fun h => h hjr)
    exact fun x hx => (Finset.mem_filter.mp (sub hx)).2
  refine ⟨Finset.Subset.antisymm ?_ ?_, fresh, ?_⟩
  · refine minimal _ (Finset.mem_insert_self _ _) ?_
    intro i j hi hij hne
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      have hj : j ∈ ch := Finset.mem_erase.mpr
        ⟨hne.resolve_left (fun h => h rfl), (T.mem_neighborFinset r j).mpr hij⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, (hside hij).1⟩)
    · obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp h
      by_cases hj : j ∈ side T r a
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, hj⟩)
      · exact Finset.mem_insert.mpr (Or.inl ((hside (adj a ha)).2.2.1 i j hia hij hj).2)
  · intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h.symm ▸ hr
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp h
    refine propagate a ha (fun i => i ∈ side T p r) ?_ ?_ x hxa
    · by_contra h
      exact (Finset.mem_erase.mp ha).1 (exitSide r a hr (adj a ha) h).2
    · intro i j hir hi hij
      by_contra hj
      exact hir (exitSide i j hi hij hj).1
  · intro a ha b hb hab
    obtain ⟨_, hrb, exitB, _⟩ := hside (adj b hb)
    apply Finset.disjoint_left.mpr
    intro x hx
    refine propagate a ha (fun i => i ∉ side T r b) ?_ ?_ x hx
    · intro h
      exact hab (exitB a r h (adj a ha).symm hrb).1
    · intro i j hir hi hij hj
      exact hir (exitB j i hj hij.symm hi).2

theorem choose_layout (ht : T.IsTree) (hn : ¬ ∃ c, ∀ i j, T.Adj i j → i = c ∨ j = c)
    (hd : T.maxDegree ≤ 3) (he : Eligible T) :
    ∃ (r : V) (t : Shape), Layout T r Finset.univ t ∧ (Fits t ∨ t.forks = 0) := by
  have : Nontrivial V := by
    obtain ⟨v⟩ := ht.connected.nonempty
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact hn ⟨v, fun i _ _ => Or.inl (Subsingleton.elim i v)⟩
  obtain ⟨p, hp⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨t, hl, hf, hu⟩ :=
    leaf_layout T ht hd hp (fun {_ _} e => side_properties T ht e)
      (fun {_ _} e => side_layout T ht hd e (fun {_ _} f => side_partition T ht f
        (fun {_ _} g => side_properties T ht g)))
  rcases he with h | h | ⟨q, u, _, hq, hfit⟩
  · refine ⟨p, .up t, hl, Or.inl ?_⟩
    have hs := slot_bound (.up t) 0
    unfold Many at h
    unfold Fits
    simp only [Shape.forks, Shape.unary] at hs ⊢
    omega
  · exact ⟨p, .up t, hl, Or.inr (hf.trans h)⟩
  · exact ⟨q, .up u, hq, Or.inl hfit⟩

end Graph
end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W]
theorem sqn_nonneg (x : W → ℝ) : 0 ≤ sqn x :=
  Finset.expect_nonneg fun _ _ => mul_self_nonneg _

theorem delta_nonneg (A : Skew W) : 0 ≤ delta A := sqn_nonneg _

theorem delta_rev (A : Skew W) : delta A.rev = delta A := by
  have h (i : W) : d A.rev i = -d A i := by
    simp only [d, C, dot, av, Skew.rev, Pi.one_apply, mul_one]
    rw [← Finset.expect_neg_distrib]
    exact Finset.expect_congr rfl fun j _ => A.flip j i
  simp only [delta, sqn, dot, h, neg_mul_neg]

theorem delta_sign (A : Skew W) (b : Bool) : delta (signK A b) = delta A := by
  cases b <;> simp [signK, delta_rev]

theorem av_add (x y : W → ℝ) : av (x + y) = av x + av y :=
  Finset.expect_add_distrib _ x y

theorem av_sub (x y : W → ℝ) : av (x - y) = av x - av y :=
  Finset.expect_sub_distrib _ x y

theorem av_smul (a : ℝ) (x : W → ℝ) : av (a • x) = a * av x :=
  (Finset.mul_expect _ x a).symm

theorem av_zero : av (0 : W → ℝ) = 0 := by simp [av]

theorem dot_comm (x y : W → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dot_self (x : W → ℝ) : dot x x = sqn x := rfl

theorem dot_one_right (x : W → ℝ) : dot x 1 = av x := by simp [dot]

theorem dot_one_left (x : W → ℝ) : dot 1 x = av x := by simp [dot]

theorem dot_add_left (x y z : W → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, av, Pi.add_apply, add_mul, Finset.expect_add_distrib]

theorem dot_add_right (x y z : W → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, av, Pi.add_apply, mul_add, Finset.expect_add_distrib]

theorem dot_sub_left (x y z : W → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, av, Pi.sub_apply, sub_mul, Finset.expect_sub_distrib]

theorem dot_sub_right (x y z : W → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, av, Pi.sub_apply, mul_sub, Finset.expect_sub_distrib]

theorem dot_smul_left (a : ℝ) (x y : W → ℝ) : dot (a • x) y = a * dot x y := by
  simp only [dot, av, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_expect]

theorem dot_smul_right (a : ℝ) (x y : W → ℝ) : dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm y]

theorem dot_cs (x y : W → ℝ) : dot x y ^ 2 ≤ sqn x * sqn y := by
  simpa only [sqn, dot, av, sq] using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ x y

theorem sqn_add (x y : W → ℝ) : sqn (x + y) = sqn x + 2 * dot x y + sqn y := by
  rw [sqn, dot_add_left, dot_add_right, dot_add_right, dot_comm y x, dot_self, dot_self]
  ring

theorem sqn_sub (x y : W → ℝ) : sqn (x - y) = sqn x - 2 * dot x y + sqn y := by
  rw [sqn, dot_sub_left, dot_sub_right, dot_sub_right, dot_comm y x, dot_self, dot_self]
  ring

theorem sqn_smul (a : ℝ) (x : W → ℝ) : sqn (a • x) = a ^ 2 * sqn x := by
  rw [sqn, dot_smul_left, dot_smul_right, dot_self, sq, mul_assoc]

theorem sqn_zero : sqn (0 : W → ℝ) = 0 := by simp [sqn, dot, av]

theorem ctr_add (x y : W → ℝ) : ctr (x + y) = ctr x + ctr y := by
  funext i
  simp only [ctr, av_add, Pi.add_apply]
  ring

theorem ctr_smul (a : ℝ) (x : W → ℝ) : ctr (a • x) = a • ctr x := by
  funext i
  simp only [ctr, av_smul, Pi.smul_apply, smul_eq_mul, mul_sub]

theorem dot_ctr_left (x y : W → ℝ) : dot (ctr x) y = dot x y - av x * av y := by
  simp only [dot, ctr, av, sub_mul, Finset.expect_sub_distrib, Finset.mul_expect]

theorem dot_ctr_right (x y : W → ℝ) : dot x (ctr y) = dot x y - av x * av y := by
  rw [dot_comm, dot_ctr_left, dot_comm y, mul_comm]

theorem ctr_adjoint (x y : W → ℝ) : dot x (ctr y) = dot (ctr x) y := by
  rw [dot_ctr_left, dot_ctr_right]

variable (A : Skew W)

theorem C_add (x y : W → ℝ) : C A (x + y) = C A x + C A y :=
  funext fun i => dot_add_right (A.c i) x y

theorem C_sub (x y : W → ℝ) : C A (x - y) = C A x - C A y :=
  funext fun i => dot_sub_right (A.c i) x y

theorem C_smul (a : ℝ) (x : W → ℝ) : C A (a • x) = a • C A x :=
  funext fun i => dot_smul_right a (A.c i) x

theorem C_rev (x : W → ℝ) : C A.rev x = -C A x := by
  funext i
  simp only [C, dot, av, Skew.rev, Pi.neg_apply, ← Finset.expect_neg_distrib]
  apply Finset.expect_congr rfl
  intro j _
  rw [A.flip j i, neg_mul]

theorem K_apply (f : W → ℝ) (i : W) : K A f i = av f + C A f i := by
  simp only [K, av, C, dot, add_mul, one_mul, Finset.expect_add_distrib]

theorem C_skew (x y : W → ℝ) : dot x (C A y) = -dot (C A x) y := by
  simp only [C, dot, av, Finset.mul_expect, Finset.expect_mul, ← Finset.expect_neg_distrib]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  rw [A.flip j i]
  ring

theorem dot_C_self (x : W → ℝ) : dot x (C A x) = 0 := by
  have h := C_skew A x x
  rw [dot_comm (C A x)] at h
  linarith

theorem av_C (x : W → ℝ) : av (C A x) = -dot (d A) x := by
  rw [← dot_one_left, C_skew, d]

theorem av_d : av (d A) = 0 := by
  rw [d, ← dot_one_left, dot_C_self]

theorem B_skew (x y : W → ℝ) : dot x (B A y) = -dot (B A x) y := by
  rw [B, B, ctr_adjoint, C_skew, ctr_adjoint]

theorem dot_B_self (x : W → ℝ) : dot x (B A x) = 0 := by
  have h := B_skew A x x
  rw [dot_comm (B A x)] at h
  linarith

theorem B_add (x y : W → ℝ) : B A (x + y) = B A x + B A y := by
  rw [B, ctr_add, C_add, ctr_add]
  rfl

theorem B_smul (a : ℝ) (x : W → ℝ) : B A (a • x) = a • B A x := by
  rw [B, ctr_smul, C_smul, ctr_smul]
  rfl

theorem B_zero : B A 0 = 0 := by
  simpa using B_smul A 0 0

variable [Nonempty W]

theorem av_const (a : ℝ) : av (fun _ : W => a) = a := Fintype.expect_const _

theorem av_one : av (1 : W → ℝ) = 1 := av_const 1

theorem sqn_one : sqn (1 : W → ℝ) = 1 := by rw [sqn, dot_one_left, av_one]

theorem av_ctr (x : W → ℝ) : av (ctr x) = 0 := by
  change av (x - fun _ => av x) = 0
  rw [av_sub, av_const, sub_self]

theorem ctr_ctr (x : W → ℝ) : ctr (ctr x) = ctr x := by
  funext i
  rw [ctr, av_ctr, sub_zero]

theorem sqn_ctr (x : W → ℝ) : sqn (ctr x) = sqn x - av x ^ 2 := by
  rw [sqn, dot_ctr_left, av_ctr, mul_zero, sub_zero, dot_ctr_right, dot_self, sq]

theorem sqn_ctr_le (x : W → ℝ) : sqn (ctr x) ≤ sqn x := by
  rw [sqn_ctr]
  exact sub_le_self _ (sq_nonneg _)

theorem av_K (x : W → ℝ) : av (K A x) = av x - dot (d A) x := by
  have h : K A x = (fun _ => av x) + C A x := funext (K_apply A x)
  rw [h, av_add, av_const, av_C, sub_eq_add_neg]

theorem C_row_bound (x : W → ℝ) (i : W) : C A x i ^ 2 ≤ sqn x := by
  have h : sqn (A.c i) ≤ 1 := by
    refine le_trans ?_ (av_const (W := W) 1).le
    exact Finset.expect_le_expect fun j _ => by simpa only [sq] using A.small i j
  exact (dot_cs (A.c i) x).trans (mul_le_of_le_one_left (sqn_nonneg x) h)

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W]

private def pfTensor (x : W → ℝ) (p : W × W) := x p.1 * x p.2

private def pfGram (A : Skew W) (p : W × W) := dot (A.c p.1) (A.c p.2)

private theorem pf_av_pair (f : W × W → ℝ) :
    av f = av (fun i => av (fun j => f (i, j))) :=
  Finset.expect_product Finset.univ Finset.univ f

private theorem pf_dot_tensor (x y : W → ℝ) :
    dot (pfTensor x) (pfTensor y) = dot x y ^ 2 := by
  rw [dot, pf_av_pair, sq, dot]
  unfold av
  rw [Finset.expect_mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  exact mul_mul_mul_comm _ _ _ _

private theorem pf_sqn_tensor (x : W → ℝ) : sqn (pfTensor x) = sqn x ^ 2 :=
  pf_dot_tensor x x

private theorem pf_sqn_gram (A : Skew W) : sqn (pfGram A) = moment4 A := by
  rw [sqn, dot, pf_av_pair]
  simp only [pfGram, moment4, sq]

private theorem pf_pairing (A : Skew W) (v : W → ℝ) :
    dot (pfGram A) (pfTensor v) = sqn (C A v) := by
  have h (i : W) : av (fun j => pfGram A (i, j) * pfTensor v (i, j)) =
      -(v i * C A (C A v) i) := by
    change _ = -(v i * dot (A.c i) (C A v))
    rw [C_skew, mul_neg, neg_neg]
    change _ = v i * av (fun j => C A (A.c i) j * v j)
    unfold av
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro j _
    change dot (A.c i) (A.c j) * (v i * v j) = v i * (dot (A.c j) (A.c i) * v j)
    rw [dot_comm (A.c i), mul_left_comm]
  rw [dot, pf_av_pair]
  calc
    _ = av (fun i => -(v i * C A (C A v) i)) := Finset.expect_congr rfl fun i _ => h i
    _ = -dot v (C A (C A v)) := Finset.expect_neg_distrib _ (fun i => v i * C A (C A v) i)
    _ = _ := by rw [C_skew, neg_neg, dot_self]

private theorem pf_test_norm (x y : W → ℝ) (h : dot x y = 0) :
    sqn (sqn y • pfTensor x + sqn x • pfTensor y) = 2 * sqn y ^ 2 * sqn x ^ 2 := by
  rw [sqn_add, sqn_smul, sqn_smul, dot_smul_left, dot_smul_right, pf_dot_tensor,
    h, pf_sqn_tensor, pf_sqn_tensor]
  ring

theorem plane_bound (A : Skew W) (x : W → ℝ) :
    2 * sqn (C A x) ^ 2 ≤ moment4 A * sqn x ^ 2 := by
  let y := C A x
  let u := sqn y • pfTensor x + sqn x • pfTensor y
  have hu : 2 * sqn y ^ 2 ≤ dot (pfGram A) u := by
    have h := dot_cs x (C A y)
    rw [C_skew, neg_sq] at h
    change dot y y ^ 2 ≤ _ at h
    rw [dot_self] at h
    unfold u
    rw [dot_add_right, dot_smul_right, dot_smul_right, pf_pairing, pf_pairing]
    change _ ≤ sqn y * sqn y + sqn x * sqn (C A y)
    linarith only [h]
  change 2 * sqn y ^ 2 ≤ _
  rcases (sqn_nonneg y).eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : 2 ≠ 0), mul_zero, ← pf_sqn_gram]
    exact mul_nonneg (sqn_nonneg _) (sq_nonneg _)
  have h := (pow_le_pow_left₀ (by positivity) hu 2).trans (dot_cs (pfGram A) u)
  unfold u at h
  rw [pf_sqn_gram, pf_test_norm x y (dot_C_self A x)] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * sqn y ^ 2 by positivity)
  linarith only [h]

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W] [Nonempty W]

theorem cost_lift {f H : W → ℝ} {m M L : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hm : 0 < m) (hM : 0 < M) (hmaj : ∀ i, f i ≤ m * H i) (hav : av H ≤ M)
    (hc : Real.log m + (Real.log M + 73 / 20 * sqn (ctr H) / M ^ 2) ≤ L) :
    Cost f L := by
  refine ⟨hf, m * M, M⁻¹ • ctr H, mul_pos hm hM, ?_, ?_, ?_⟩
  · rw [av_smul, av_ctr, mul_zero]
  · intro i
    refine (hmaj i).trans ?_
    rw [mul_assoc, Pi.smul_apply, smul_eq_mul, mul_add, mul_one, ← mul_assoc,
      mul_inv_cancel₀ hM.ne', one_mul]
    apply mul_le_mul_of_nonneg_left _ hm.le
    change H i ≤ M + (H i - av H)
    linarith only [hav]
  · rw [Real.log_mul hm.ne' hM.ne', add_assoc, sqn_smul, inv_pow,
      mul_comm ((M ^ 2)⁻¹), ← mul_assoc, ← div_eq_mul_inv]
    exact hc

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section

private theorem pt_three {x y z : ℝ} (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1)
    (hz : z ^ 2 ≤ 1) : -(x * y) - y * z - z * x ≤ 1 := by
  have hp : 0 ≤ (1 + x) * (1 + y) * (1 + z) :=
    mul_nonneg (mul_nonneg (by nlinarith only [hx]) (by nlinarith only [hy]))
      (by nlinarith only [hz])
  have hm : 0 ≤ (1 - x) * (1 - y) * (1 - z) :=
    mul_nonneg (mul_nonneg (by nlinarith only [hx]) (by nlinarith only [hy]))
      (by nlinarith only [hz])
  linarith only [hp, hm]

private theorem pt_prod {x y : ℝ} (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) :
    (x * y) ^ 2 ≤ 1 := by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hx (sq_nonneg y)).trans (by simpa using hy)

variable {W : Type} [Fintype W] [Nonempty W]

private theorem pt_average (f : W → W → W → ℝ)
    (h : ∀ i j k, f i j k + f j i k + f k i j ≤ 1) :
    av (fun i => av (fun j => av (fun k => f i j k))) ≤ 1 / 3 := by
  have hs : av (fun i => av (fun j => av (fun k => f j i k))) =
      av (fun i => av (fun j => av (fun k => f i j k))) :=
    Finset.expect_comm _ _ (fun i j => av (fun k => f j i k))
  have hr : av (fun i => av (fun j => av (fun k => f k i j))) =
      av (fun i => av (fun j => av (fun k => f i j k))) := by
    calc
      _ = av (fun i => av (fun k => av (fun j => f k i j))) :=
        Finset.expect_congr rfl fun i _ => Finset.expect_comm _ _ (fun j k => f k i j)
      _ = _ := Finset.expect_comm _ _ (fun i k => av (fun j => f k i j))
  have ht : av (fun i => av (fun j => av (fun k =>
      f i j k + f j i k + f k i j))) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun i _ =>
      Finset.expect_le Finset.univ_nonempty fun j _ =>
        Finset.expect_le Finset.univ_nonempty fun k _ => h i j k
  simp only [av, Finset.expect_add_distrib] at ht hs hr ⊢
  rw [hs, hr] at ht
  linarith only [ht]

theorem delta_bound (A : Skew W) : delta A ≤ 1 / 3 := by
  have h := pt_average (fun i j k => A.c i j * A.c i k) (by
    intro i j k
    rw [A.flip i k, A.flip j i, A.flip k j]
    convert pt_three (A.small i j) (A.small j k) (A.small k i) using 1
    ring)
  simpa only [delta, sqn, dot, d, C, av, Pi.one_apply, mul_one,
    Fintype.expect_mul_expect] using h

theorem fourth_bound (A : Skew W) : moment4 A ≤ 1 / 3 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro i _
  have h := pt_average (fun j k l =>
      A.c i k * A.c j k * (A.c i l * A.c j l)) (by
    intro j k l
    rw [A.flip k j, A.flip l j, A.flip l k]
    have hy : (-(A.c i k * A.c j l)) ^ 2 ≤ 1 := by
      rw [neg_sq]
      exact pt_prod (A.small i k) (A.small j l)
    convert pt_three (pt_prod (A.small i j) (A.small k l)) hy
      (pt_prod (A.small i l) (A.small j k)) using 1
    ring)
  simpa only [dot, av, sq, Fintype.expect_mul_expect] using h

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W] [Nonempty W]

theorem Q_id (A : Skew W) (f : W → ℝ) :
    Q A (K A f) = (1 - delta A) * (Q A f - sqn (ctr f)) +
      Q A (C A (ctr f)) := by
  have hk : K A f = av f • (1 : W → ℝ) + C A f := by
    funext i
    simp only [K_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have hc : C A (ctr f) = C A f - av f • d A := by
    have he : ctr f = f - av f • (1 : W → ℝ) := by
      funext i
      simp only [ctr, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [he, C_sub, C_smul, d]
  unfold Q
  rw [av_K, hk, hc]
  simp only [sqn_add, sqn_sub, sqn_smul, sqn_one, sqn_ctr, dot_add_right,
    dot_sub_right, dot_smul_left, dot_smul_right, dot_one_left, dot_one_right,
    dot_self, av_sub, av_smul, av_C, av_d, delta]
  rw [dot_comm (C A f) (d A)]
  ring

theorem Q_bounds (A : Skew W) (f : W → ℝ) :
    av (K A f) ^ 2 ≤ Q A f ∧ Q A f ≤ 8 / 5 * sqn f := by
  have hc := (dot_cs (d A) (ctr f)).trans
    (mul_le_mul_of_nonneg_right (delta_bound A) (sqn_nonneg (ctr f)))
  rw [dot_ctr_right, av_d, zero_mul, sub_zero, sqn_ctr] at hc
  rw [av_K, Q]
  constructor
  · linarith only [hc, sq_nonneg (dot (d A) f)]
  · linarith only [hc, sq_nonneg (3 * av f + 5 * dot (d A) f),
      sq_nonneg (dot (d A) f)]

theorem mean_decay (A : Skew W) (x : W → ℝ) (hx : av x = 0)
    (hx' : ∀ i, 0 ≤ 1 + x i) (j : ℕ)
    (hδ : delta A ≤ 1 / 3)
    (hQ : ∀ f, av (K A f) ^ 2 ≤ Q A f)
    (hstep : ∀ f, Q A (K A f) ≤ (1 - delta A) * Q A f) :
    0 ≤ av (source A x j) ∧
    av (source A x j) ≤ Real.exp ((2 - (j : ℝ)) * delta A / 2 + sqn x) := by
  have hs (i : ℕ) : source A x (i + 1) = K A (source A x i) :=
    Function.iterate_succ_apply' (K A) i (1 + x)
  constructor
  · have hp (i : ℕ) : ∀ k, 0 ≤ source A x i k := by
      induction i with
      | zero => exact hx'
      | succ i ih =>
        rw [hs]
        intro k
        apply Finset.expect_nonneg
        intro l _
        exact mul_nonneg (by nlinarith only [A.small k l]) (ih l)
    exact Finset.expect_nonneg fun k _ => hp j k
  have he (i : ℕ) : Q A (source A x i) ≤
      Real.exp ((1 - (i : ℝ)) * delta A + 2 * sqn x) := by
    induction i with
    | zero =>
      refine le_trans ?_ (Real.add_one_le_exp _)
      have hh := sqn_nonneg (d A + x)
      rw [sqn_add] at hh
      change Q A (1 + x) ≤ _
      rw [Q, sqn_add, sqn_one, dot_one_left, av_add, av_one, hx,
        dot_add_right, dot_one_right, av_d, Nat.cast_zero, delta]
      linarith only [hh]
    | succ i ih =>
      rw [hs]
      refine (hstep _).trans ((mul_le_mul_of_nonneg_left ih
        (by linarith only [hδ])).trans ?_)
      refine (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Nat.cast_succ]
      apply le_of_eq
      congr 1
      ring
  cases j with
  | zero =>
    change av (1 + x) ≤ _
    rw [av_add, av_one, hx, add_zero, Real.one_le_exp_iff, Nat.cast_zero]
    linarith only [delta_nonneg A, sqn_nonneg x]
  | succ i =>
    rw [hs]
    refine le_of_sq_le_sq (((hQ _).trans (he i)).trans ?_) (Real.exp_pos _).le
    rw [sq, ← Real.exp_add, Nat.cast_succ]
    apply le_of_eq
    congr 1
    ring

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W] [Nonempty W]

theorem skew_bound (A : Skew W) (x : W → ℝ) :
    sqn (C A x) ≤ 41 / 100 * sqn x := by
  have h := (plane_bound A x).trans
    (mul_le_mul_of_nonneg_right (fourth_bound A) (sq_nonneg (sqn x)))
  nlinarith [sqn_nonneg x, sqn_nonneg (C A x)]

theorem Q_contract (A : Skew W) (f : W → ℝ) :
    Q A (K A f) ≤ (1 - delta A) * Q A f := by
  rw [Q_id]
  have h := (Q_bounds A (C A (ctr f))).2
  nlinarith [skew_bound A (ctr f), sqn_nonneg (ctr f),
    mul_le_mul_of_nonneg_right (delta_bound A) (sqn_nonneg (ctr f))]

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W]

private theorem PB.pair (A : Skew W) (v : W → ℝ) {a c M : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hc : 0 ≤ c ∧ c ≤ M)
    (hB : ∀ f, sqn (B A f) ≤ 41 / 100 * sqn f) :
    sqn (a • v + c • B A (B A v)) ≤ M ^ 2 * sqn v := by
  have ht (u : W → ℝ) : sqn (B A u) ≤ sqn u :=
    (hB u).trans (mul_le_of_le_one_left (sqn_nonneg u) (by norm_num))
  have hac : (a - c) ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith only [ha.1, hc.2]) (by linarith only [ha.2, hc.1])
  rw [sqn_add, sqn_smul, sqn_smul, dot_smul_left, dot_smul_right, B_skew, dot_self]
  calc
    _ ≤ a ^ 2 * (sqn v - sqn (B A v)) + (a - c) ^ 2 * sqn (B A v) := by
      linarith only [mul_le_mul_of_nonneg_left (ht (B A v)) (sq_nonneg c)]
    _ ≤ M ^ 2 * (sqn v - sqn (B A v)) + M ^ 2 * sqn (B A v) :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 ha.2 2)
        (sub_nonneg.mpr (ht v))) (mul_le_mul_of_nonneg_right hac (sqn_nonneg _))
    _ = _ := by ring

private theorem PB.cross (A : Skew W) (v : W → ℝ) (a b c e : ℝ) :
    dot (a • v + c • B A (B A v)) (b • B A v + e • B A (B A (B A v))) = 0 := by
  have ho : dot v (B A (B A (B A v))) = 0 := by
    rw [B_skew, dot_B_self, neg_zero]
  have hp : dot (B A (B A v)) (B A v) = 0 := by rw [dot_comm, dot_B_self]
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_B_self,
    ho, hp, mul_zero, add_zero]

section
variable [Nonempty W]

theorem block_four (A : Skew W) (v : W → ℝ) {a b c e M : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M)
    (hc : 0 ≤ c ∧ c ≤ M) (he : 0 ≤ e ∧ e ≤ M)
    (hB : ∀ f, sqn (B A f) ≤ 41 / 100 * sqn f) :
    sqn (fun i => a * v i + b * B A v i + c * B A (B A v) i +
      e * B A (B A (B A v)) i) ≤ 141 / 100 * M ^ 2 * sqn v := by
  have hs : (fun i => a * v i + b * B A v i + c * B A (B A v) i +
      e * B A (B A (B A v)) i) =
      (a • v + c • B A (B A v)) + (b • B A v + e • B A (B A (B A v))) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hs, sqn_add, PB.cross, mul_zero, add_zero]
  refine (add_le_add (PB.pair A v ha hc hB) (PB.pair A (B A v) hb he hB)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hB v) (sq_nonneg M)]

end

private def PB.coeff (A : Skew W) (x : W → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => av (source A x k)

private theorem PB.peel (A : Skew W) (x : W → ℝ) (k : ℕ) :
    driven A x k = PB.coeff A x k • d A + B A (driven A x (k - 1)) := by
  cases k with
  | zero => simp [driven, PB.coeff, B_zero]
  | succ k => rfl

variable [Nonempty W]

theorem driven_step (A : Skew W) (x : W → ℝ) (hx : av x = 0)
    (hx' : ∀ i, 0 ≤ 1 + x i) (j : ℕ)
    (havg : ∀ i : ℕ, 0 ≤ av (source A x i) ∧
      av (source A x i) ≤ Real.exp ((2 - (i : ℝ)) * delta A / 2 + sqn x))
    (hfour : ∀ {a b c e M : ℝ}, (0 ≤ a ∧ a ≤ M) → (0 ≤ b ∧ b ≤ M) →
      (0 ≤ c ∧ c ≤ M) → (0 ≤ e ∧ e ≤ M) →
      sqn (fun i => a * d A i + b * B A (d A) i + c * B A (B A (d A)) i +
        e * B A (B A (B A (d A))) i) ≤ 141 / 100 * M ^ 2 * sqn (d A)) :
    sqn (driven A x j - (B A)^[4] (driven A x (j - 4))) ≤
      141 / 100 * (Real.exp (-(3 * delta A / 2)) * scale A x j) ^ 2 * delta A := by
  have hm (k : ℕ) (hk : j ≤ k + 3) :
      0 ≤ PB.coeff A x k ∧
      PB.coeff A x k ≤ Real.exp (-(3 * delta A / 2)) * scale A x j := by
    cases k with
    | zero =>
      rw [PB.coeff]
      exact ⟨le_rfl, mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le⟩
    | succ k =>
      rw [PB.coeff]
      refine ⟨(havg k).1, (havg k).2.trans ?_⟩
      unfold scale
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk' : (j : ℝ) ≤ (k : ℝ) + 4 := by
        exact_mod_cast (show j ≤ k + 4 by omega)
      linarith only [mul_le_mul_of_nonneg_right hk' (delta_nonneg A)]
  refine le_trans ?_ (hfour (hm j (by omega)) (hm (j - 1) (by omega))
    (hm (j - 2) (by omega)) (hm (j - 3) (by omega)))
  apply le_of_eq
  apply congrArg sqn
  have h4 (u : W → ℝ) : (B A)^[4] u = B A (B A (B A (B A u))) := rfl
  rw [PB.peel A x j, PB.peel A x (j - 1), Nat.sub_sub,
    PB.peel A x (j - 2), Nat.sub_sub, PB.peel A x (j - 3), Nat.sub_sub, h4]
  simp only [B_add, B_smul]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W]

namespace PB

theorem nonneg (x : W → ℝ) : 0 ≤ sqn x :=
  Finset.expect_nonneg fun _ _ => mul_self_nonneg _

theorem weighted (u v : W → ℝ) (q : ℝ) :
    q * (1 - q) * sqn (u + v) ≤ q * sqn u + (1 - q) * sqn v := by
  simp only [sqn, dot, av, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro i _
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (q * u i - (1 - q) * v i)]

private theorem combine_sq (z v : W → ℝ) {q D : ℝ} (hp : 0 < q) (hq : q < 1)
    (hu : sqn (z - v) ≤ (1 - q) ^ 2 * D) (hv : sqn v ≤ q ^ 2 * D) :
    sqn z ≤ D := by
  have hq' := sub_pos.mpr hq
  apply le_of_mul_le_mul_left _ (mul_pos hp hq')
  have h := weighted (z - v) v q
  rw [sub_add_cancel] at h
  refine h.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hu hp.le)
    (mul_le_mul_of_nonneg_left hv hq'.le)).trans_eq ?_
  ring

private theorem iterate_sq (A : Skew W)
    (hB : ∀ f, sqn (B A f) ≤ 41 / 100 * sqn f) (f : W → ℝ) (n : ℕ) :
    sqn ((B A)^[n] f) ≤ (41 / 100) ^ n * sqn f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hB _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private theorem scale_four (A : Skew W) (x : W → ℝ) (j : ℕ) :
    scale A x (j - 4) ≤ Real.exp (2 * delta A) * scale A x j := by
  unfold scale
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hj : (j : ℝ) ≤ ((j - 4 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (show j ≤ j - 4 + 4 by omega)
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ delta A from nonneg _)]

private theorem older (A : Skew W) (x v : W → ℝ) (j : ℕ)
    (hB : ∀ f, sqn (B A f) ≤ 41 / 100 * sqn f)
    {q : ℝ} (hq : (41 / 100) ^ 2 * Real.exp (2 * delta A) ≤ q)
    (hv : sqn v ≤ 205 / 100 * delta A * scale A x (j - 4) ^ 2) :
    sqn ((B A)^[4] v) ≤ q ^ 2 * (205 / 100 * delta A * scale A x j ^ 2) := by
  have hd : 0 ≤ delta A := nonneg _
  have hs : 0 ≤ scale A x (j - 4) := (Real.exp_pos _).le
  have h := pow_le_pow_left₀ hs (scale_four A x j) 2
  calc
    _ ≤ (41 / 100) ^ 4 * sqn v := iterate_sq A hB v 4
    _ ≤ (41 / 100) ^ 4 *
        (205 / 100 * delta A * (Real.exp (2 * delta A) * scale A x j) ^ 2) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left h (by positivity)))
        (by positivity)
    _ = ((41 / 100) ^ 2 * Real.exp (2 * delta A)) ^ 2 *
        (205 / 100 * delta A * scale A x j ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2)
      (by positivity)

end PB

variable [Nonempty W]

theorem driven_bound (A : Skew W) (x : W → ℝ) (hx : av x = 0)
    (hx' : ∀ i, 0 ≤ 1 + x i) (j : ℕ)
    (hB : ∀ f, sqn (B A f) ≤ 41 / 100 * sqn f)
    (hδ : delta A ≤ 1 / 3)
    (hsc : let q := 17 / 100 + 64 / 100 * delta A
           0 ≤ q ∧ q ≤ 1 ∧ (41 / 100) ^ 2 * Real.exp (2 * delta A) ≤ q ∧
             141 / 100 * Real.exp (-(3 * delta A / 2)) ^ 2 ≤ 205 / 100 * (1 - q) ^ 2)
    (hsteps : ∀ i, sqn (driven A x i - (B A)^[4] (driven A x (i - 4))) ≤
      141 / 100 * (Real.exp (-(3 * delta A / 2)) * scale A x i) ^ 2 * delta A) :
    sqn (driven A x j) ≤ 205 / 100 * delta A * scale A x j ^ 2 := by
  let q := 17 / 100 + 64 / 100 * delta A
  have hd : 0 ≤ delta A := PB.nonneg _
  have hq : 0 < q := by unfold q; linarith only [hd]
  have hq' : q < 1 := by unfold q; linarith only [hδ]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · subst j
      have hz : sqn (driven A x 0) = 0 := by simp [driven, sqn, dot, av]
      rw [hz]
      positivity
    apply PB.combine_sq _ ((B A)^[4] (driven A x (j - 4))) hq hq'
    · refine (hsteps j).trans ?_
      have h := mul_le_mul_of_nonneg_right hsc.2.2.2
        (mul_nonneg hd (sq_nonneg (scale A x j)))
      dsimp only [q]
      linarith only [h]
    · exact PB.older A x _ j hB hsc.2.2.1 (ih (j - 4) (by omega))

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W]

private theorem PB.scale_succ (A : Skew W) (x : W → ℝ) (j : ℕ)
    (hδ : delta A ≤ 1 / 3) :
    41 / 100 * scale A x j ^ 2 ≤ scale A x (j + 1) ^ 2 := by
  have h : 41 / 100 ≤ Real.exp (-delta A) :=
    le_trans (by linarith only [hδ]) (Real.one_sub_le_exp_neg _)
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  unfold scale
  rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

variable [Nonempty W]

theorem tail_bound (A : Skew W) (x : W → ℝ) (j : ℕ) (hj : 2 ≤ j)
    (hB : ∀ f, sqn (B A f) ≤ 41 / 100 * sqn f)
    (hδ : delta A ≤ 1 / 3) :
    sqn ((B A)^[j] x) ≤ (41 / 100) ^ 2 * sqn x * scale A x j ^ 2 := by
  have hn : 0 ≤ (41 / 100) ^ 2 * sqn x := mul_nonneg (sq_nonneg _) (sqn_nonneg x)
  induction j, hj using Nat.le_induction with
  | base =>
    have hs : 1 ≤ scale A x 2 := by
      apply Real.one_le_exp_iff.mpr
      norm_num
      linarith only [delta_nonneg A, sqn_nonneg x]
    have h := (hB (B A x)).trans (mul_le_mul_of_nonneg_left (hB x) (by norm_num))
    rw [← mul_assoc, ← sq] at h
    exact h.trans (le_mul_of_one_le_right hn (one_le_pow₀ hs))
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    refine (hB _).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (PB.scale_succ A x j hδ) hn

theorem long_variance (A : Skew W) (x : W → ℝ) (hx : av x = 0)
    (hx' : ∀ i, 0 ≤ 1 + x i) (j : ℕ) (hj : 2 ≤ j)
    (hctr : ctr (source A x j) = driven A x j + (B A)^[j] x)
    (hdr : sqn (driven A x j) ≤ 205 / 100 * delta A * scale A x j ^ 2)
    (htail : sqn ((B A)^[j] x) ≤ (41 / 100) ^ 2 * sqn x * scale A x j ^ 2) :
    Real.log (scale A x j) + 73 / 20 * sqn (ctr (source A x j)) / scale A x j ^ 2 ≤
      73 / 20 * sqn x + toll j * delta A := by
  rw [hctr]
  have hw := PB.weighted (driven A x j) ((B A)^[j] x) (235 / 1000)
  have hs : 0 < scale A x j ^ 2 := pow_pos (Real.exp_pos _) _
  have hp : 73 / 20 * sqn (driven A x j + (B A)^[j] x) / scale A x j ^ 2 ≤
      (260 / 18 - 9 / 2) * delta A + (73 / 20 - 1) * sqn x := by
    apply (div_le_iff₀ hs).mpr
    linarith only [hw, hdr, htail, mul_nonneg (delta_nonneg A) hs.le,
      mul_nonneg (sqn_nonneg x) hs.le]
  have hm : Real.log (scale A x j) = (9 - (j : ℝ)) * delta A / 2 + sqn x :=
    Real.log_exp _
  rw [hm, toll, min_eq_right hj]
  norm_num
  linarith only [hp]

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W] [Nonempty W]

private theorem pc_ctr_K (A : Skew W) (f : W → ℝ) :
    ctr (K A f) = av f • d A + B A (ctr f) := by
  have hk : ctr (K A f) = ctr (C A f) := by
    funext i
    change K A f i - av (K A f) = C A f i - av (C A f)
    rw [K_apply, av_K, av_C]
    ring
  have hc : C A f = av f • d A + C A (ctr f) := by
    calc
      _ = C A (av f • (1 : W → ℝ) + ctr f) := by
        apply congrArg (C A)
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, ctr]
        ring
      _ = _ := by rw [C_add, C_smul, d]
  have hd : ctr (d A) = d A := by
    funext i
    simp only [ctr, av_d, sub_zero]
  rw [hk, hc, ctr_add, ctr_smul, hd, B, ctr_ctr]

theorem centered_step (A : Skew W) (x : W → ℝ) (hx : av x = 0) (j : ℕ) :
    ctr (source A x j) = driven A x j + (B A)^[j] x := by
  induction j with
  | zero =>
    change ctr (1 + x) = driven A x 0 + x
    rw [driven, zero_add]
    funext i
    change 1 + x i - av (1 + x) = x i
    rw [av_add, av_one, hx]
    ring
  | succ j ih =>
    have hs : source A x (j + 1) = K A (source A x j) := by
      unfold source
      rw [Function.iterate_succ_apply']
    rw [hs, pc_ctr_K, ih, B_add, driven, Function.iterate_succ_apply', ← add_assoc]
    rfl

theorem centered_bound (A : Skew W) (x : W → ℝ)
    (hC : ∀ f, sqn (C A f) ≤ 41 / 100 * sqn f) :
    sqn (B A x) ≤ 41 / 100 * sqn x := by
  exact (sqn_ctr_le (C A (ctr x))).trans ((hC (ctr x)).trans
    (mul_le_mul_of_nonneg_left (sqn_ctr_le x) (by norm_num)))

end
end OMA.ChainTree

namespace OMA.ChainTree
noncomputable section
variable {W : Type} [Fintype W] [Nonempty W]

private theorem pc_charge (H w : W → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, H i = 1 + c + w i) :
    let M := max 1 (av H)
    ∃ e : ℝ, e ^ 2 ≤ 1 ∧
      Real.log M + 73 / 20 * sqn (ctr H) / M ^ 2 ≤ c + e * av w + 73 / 20 * sqn w := by
  let M := max 1 (av H)
  have hm : 1 ≤ M := le_max_left _ _
  have hav : av H = 1 + c + av w := by
    rw [show H = (fun _ => 1 + c) + w from funext h, av_add, av_const]
  have hctr : ctr H = ctr w := by
    funext i
    change H i - av H = w i - av w
    rw [h i, hav]
    ring
  have hv : 73 / 20 * sqn (ctr H) / M ^ 2 ≤ 73 / 20 * sqn w := by
    rw [hctr]
    exact (div_le_self (mul_nonneg (by norm_num) (sqn_nonneg _))
      (one_le_pow₀ hm)).trans (mul_le_mul_of_nonneg_left (sqn_ctr_le w) (by norm_num))
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hm)
  rcases le_total (av H) 1 with hm' | hm'
  · refine ⟨0, by norm_num, add_le_add (hl.trans ?_) hv⟩
    unfold M
    rw [max_eq_left hm', sub_self, zero_mul, add_zero]
    exact hc
  · refine ⟨1, by norm_num, add_le_add (hl.trans ?_) hv⟩
    unfold M
    rw [max_eq_right hm', hav, one_mul]
    exact le_of_eq (by ring)

private theorem pc_K_one (A : Skew W) (x : W → ℝ) (hx : av x = 0) (i : W) :
    K A (1 + x) i = 1 + (d A i + C A x i) := by
  rw [K_apply, av_add, av_one, hx, add_zero, C_add]
  rfl

omit [Nonempty W] in
private theorem pc_one_estimate (A : Skew W) (x : W → ℝ)
    (hC : ∀ f, sqn (C A f) ≤ 41 / 100 * sqn f) (e : ℝ) (he : e ^ 2 ≤ 1) :
    e * av (d A + C A x) + 73 / 20 * sqn (d A + C A x) ≤
      73 / 20 * sqn x + toll 1 * delta A := by
  have hs := sqn_nonneg (e • d A + (73 / 10 : ℝ) • C A (d A) + (4 : ℝ) • x)
  simp only [sqn_add, sqn_smul, dot_add_left, dot_smul_left, dot_smul_right,
    dot_C_self] at hs
  have hε := mul_le_mul_of_nonneg_right he (sqn_nonneg (d A))
  have ht : toll 1 = 121 / 18 := by norm_num [toll]
  rw [av_add, av_d, av_C, sqn_add, C_skew, ht, delta]
  linarith only [hs, hε, hC (d A), hC x, sqn_nonneg (d A), sqn_nonneg x]

theorem one_variance (A : Skew W) (x : W → ℝ) (hx : av x = 0)
    (hC : ∀ f, sqn (C A f) ≤ 41 / 100 * sqn f) :
    let M := max 1 (av (source A x 1))
    Real.log M + 73 / 20 * sqn (ctr (source A x 1)) / M ^ 2 ≤
      73 / 20 * sqn x + toll 1 * delta A := by
  obtain ⟨e, he, h⟩ := pc_charge (source A x 1) (d A + C A x) 0 le_rfl (by
    intro i
    rw [add_zero]
    exact pc_K_one A x hx i)
  rw [zero_add] at h
  exact h.trans (pc_one_estimate A x hC e he)

private theorem pc_product (A : Skew W) (x y : W → ℝ)
    (hx : av x = 0) (hy : av y = 0) (i : W) :
    K A (1 + x) i * K A.rev (1 + y) i ≤ 1 + C A (x - y) i + sqn (x - y) / 4 := by
  have he : K A (1 + x) i + K A.rev (1 + y) i = 2 + C A (x - y) i := by
    rw [pc_K_one A x hx, pc_K_one A.rev y hy]
    simp only [d, C_rev, C_sub, Pi.sub_apply, Pi.neg_apply]
    ring
  calc
    _ ≤ (K A (1 + x) i + K A.rev (1 + y) i) ^ 2 / 4 := by
      linarith only [sq_nonneg (K A (1 + x) i - K A.rev (1 + y) i)]
    _ ≤ _ := by
      rw [he]
      linarith only [C_row_bound A (x - y) i]

omit [Nonempty W] in
private theorem pc_branch_estimate (A : Skew W) (w : W → ℝ)
    (hC : ∀ f, sqn (C A f) ≤ 41 / 100 * sqn f) (e : ℝ) (he : e ^ 2 ≤ 1) :
    sqn w / 4 + e * av (C A w) + 73 / 20 * sqn (C A w) ≤
      73 / 40 * sqn w + 64 / 18 * delta A := by
  have hs := sqn_nonneg (e • d A + (3 / 20 : ℝ) • w)
  rw [sqn_add, sqn_smul, sqn_smul, dot_smul_left, dot_smul_right] at hs
  have hε := mul_le_mul_of_nonneg_right he (sqn_nonneg (d A))
  rw [av_C, delta]
  linarith only [hs, hε, hC w, sqn_nonneg (d A), sqn_nonneg w]

theorem branch_majorant (A : Skew W) (x y : W → ℝ) (hx : av x = 0) (hy : av y = 0)
    (hC : ∀ f, sqn (C A f) ≤ 41 / 100 * sqn f) :
    let H := fun i => 1 + C A (x - y) i + sqn (x - y) / 4
    let M := max 1 (av H)
    (∀ i, K A (1 + x) i * K A.rev (1 + y) i ≤ H i) ∧
      Real.log M + 73 / 20 * sqn (ctr H) / M ^ 2 ≤
        73 / 20 * sqn x + 73 / 20 * sqn y + 64 / 18 * delta A := by
  intro H M
  refine ⟨pc_product A x y hx hy, ?_⟩
  obtain ⟨e, he, h⟩ := pc_charge H (C A (x - y)) (sqn (x - y) / 4)
    (div_nonneg (sqn_nonneg _) (by norm_num)) (fun i => add_right_comm _ _ _)
  refine (h.trans (pc_branch_estimate A (x - y) hC e he)).trans ?_
  have hs := sqn_nonneg (x + y)
  rw [sqn_add] at hs
  rw [sqn_sub]
  linarith only [hs]

end
end OMA.ChainTree

open SimpleGraph
namespace OMA.ChainTree
noncomputable section
open scoped Classical
variable {V W : Type}

private theorem pnJ_entry (A : Skew W) (i j : W) : 0 ≤ 1 + A.c i j := by
  nlinarith [A.small i j]

private theorem pnJ_positive [Fintype W] (A : Skew W) {f : W → ℝ}
    (hf : ∀ i, 0 ≤ f i) (i : W) : 0 ≤ K A f i :=
  Finset.expect_nonneg (fun j _ => mul_nonneg (pnJ_entry A i j) (hf j))

private theorem pnJ_msg [Fintype W] (A : Skew W) (t : Shape) (b : Bool) :
    ∀ i, 0 ≤ msg A t b i := by
  induction t generalizing b with
  | tip => exact fun _ => zero_le_one
  | up t ih => exact pnJ_positive _ (ih b)
  | fork l r il ir =>
    intro i
    exact mul_nonneg (pnJ_positive A (il true) i) (pnJ_positive A.rev (ir false) i)

private theorem pnJ_arc (G : Digraph W) [DecidableRel G.Adj] (hg : G.IsTournament)
    {i j : W} (h : G.Adj i j) : 1 + (completed G).c i j = 2 := by
  have hne : i ≠ j := by
    rintro rfl
    exact hg.1 i h
  have hn := (hg.2 i j hne).mp h
  norm_num [completed, h, hn]

private theorem pnJ_mass_nonneg (R : Digraph V) (G : Digraph W) (k : ℕ) (f : V → W) :
    0 ≤ mass R G k f := by
  unfold mass
  split <;> positivity

private theorem pnJ_mass (R S : Digraph V) (r a : V) (b : Bool)
    (G : Digraph W) [DecidableRel G.Adj] (hg : G.IsTournament)
    (k n : ℕ) (f : V → W) {x : ℝ} (hx : 0 ≤ x) :
    mass (attach R S r a b) G (k + n + 1) f * x ≤
      mass S G n f * (mass R G k f * (x * (1 + (signK (completed G) b).c (f r) (f a)))) := by
  by_cases hf : Maps (attach R S r a b) G f
  · have hR : Maps R G f := fun i j e => hf i j (Or.inl e)
    have hS : Maps S G f := fun i j e => hf i j (Or.inr (Or.inl e))
    have hL : 1 + (signK (completed G) b).c (f r) (f a) = 2 := by
      cases b
      · exact pnJ_arc G hg (hf a r (Or.inr (Or.inr (by simp))))
      · exact pnJ_arc G hg (hf r a (Or.inr (Or.inr (by simp))))
    rw [hL, mass, if_pos hf, mass, if_pos hS, mass, if_pos hR, pow_succ, pow_add]
    exact le_of_eq (by ring)
  · rw [mass, if_neg hf, zero_mul]
    exact mul_nonneg (pnJ_mass_nonneg _ _ _ _)
      (mul_nonneg (pnJ_mass_nonneg _ _ _ _) (mul_nonneg hx (pnJ_entry _ _ _)))

private theorem pnJ_mass_congr {T : SimpleGraph V} {s : Finset V} {R : Digraph V}
    (hR : PartialDir T s R) (G : Digraph W) (k : ℕ) (f g : V → W)
    (hfg : ∀ i ∈ s, f i = g i) : mass R G k f = mass R G k g := by
  have he : Maps R G f ↔ Maps R G g := by
    constructor
    · intro h i j e
      obtain ⟨hi, hj, _⟩ := hR i j e
      rw [← hfg i hi, ← hfg j hj]
      exact h i j e
    · intro h i j e
      obtain ⟨hi, hj, _⟩ := hR i j e
      rw [hfg i hi, hfg j hj]
      exact h i j e
  simp only [mass, he]

section Counting
variable [Fintype V] [DecidableEq V] {T : SimpleGraph V}

theorem attach_partial {s u : Finset V} {r a : V} {R S : Digraph V}
    (hr : r ∈ s) (ha : a ∈ u) (hd : Disjoint s u) (e : T.Adj r a)
    (hR : PartialDir T s R) (hS : PartialDir T u S) (b : Bool) :
    PartialDir T (s ∪ u) (attach R S r a b) := by
  have sep := Finset.disjoint_left.mp hd
  have cross (i j : V) (hij : if b then i = r ∧ j = a else i = a ∧ j = r) :
      T.Adj i j ∧ ((i ∈ s ∧ j ∈ u) ∨ (i ∈ u ∧ j ∈ s)) ∧
      ¬ (if b then j = r ∧ i = a else j = a ∧ i = r) := by
    cases b
    · change i = a ∧ j = r at hij
      obtain ⟨rfl, rfl⟩ := hij
      exact ⟨e.symm, Or.inr ⟨ha, hr⟩, fun h => e.ne h.1⟩
    · change i = r ∧ j = a at hij
      obtain ⟨rfl, rfl⟩ := hij
      exact ⟨e, Or.inl ⟨hr, ha⟩, fun h => e.ne h.2⟩
  intro i j hij
  rcases hij with he | he | he
  · obtain ⟨hi, hj, ht, hn⟩ := hR i j he
    refine ⟨Finset.mem_union_left _ hi, Finset.mem_union_left _ hj, ht, ?_⟩
    rintro (hji | hji | hji)
    · exact hn hji
    · exact sep hj (hS j i hji).1
    · exact (cross j i hji).2.1.elim (fun h => sep hi h.2) (fun h => sep hj h.1)
  · obtain ⟨hi, hj, ht, hn⟩ := hS i j he
    refine ⟨Finset.mem_union_right _ hi, Finset.mem_union_right _ hj, ht, ?_⟩
    rintro (hji | hji | hji)
    · exact sep (hR j i hji).1 hj
    · exact hn hji
    · exact (cross j i hji).2.1.elim (fun h => sep h.1 hj) (fun h => sep h.2 hi)
  · obtain ⟨ht, hmem, hn⟩ := cross i j he
    rcases hmem with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · refine ⟨Finset.mem_union_left _ hi, Finset.mem_union_right _ hj, ht, ?_⟩
      rintro (hji | hji | hji)
      · exact sep (hR j i hji).1 hj
      · exact sep hi (hS j i hji).2.1
      · exact hn hji
    · refine ⟨Finset.mem_union_right _ hi, Finset.mem_union_left _ hj, ht, ?_⟩
      rintro (hji | hji | hji)
      · exact sep (hR j i hji).2.1 hi
      · exact sep hj (hS j i hji).1
      · exact hn hji

theorem attach_bound {s u : Finset V} {r a : V} {R S : Digraph V}
    {k n : ℕ} {F : Message} {t : Shape} {b : Bool}
    (hr : r ∈ s) (ha : a ∈ u) (hd : Disjoint s u)
    (hR : PartialDir T s R) (hS : PartialDir T u S)
    (h : Bound R s r k F) (h' : Bound S u a n (value t b)) :
    Bound (attach R S r a b) (s ∪ u) r (k + n + 1) (graft F (value t b) b) := by
  intro U _ _ G _ hg H ho hp
  let A := signK (completed G) b
  let Y := K A (msg (completed G) t b)
  let J := fun (f : V → U) (j : U) =>
    mass R G k f * (H f (f r) * (1 + A.c (f r) j))
  have jo : Outside u J := by
    intro f g hfg
    have hs (i) (hi : i ∈ s) := hfg i (Finset.disjoint_left.mp hd hi)
    have he := ho f g (fun i hi => hfg i (fun hu => hi (Finset.mem_union_right _ hu)))
    funext j
    dsimp only [J]
    rw [pnJ_mass_congr hR G k f g hs, he, hs r hr]
  have jp (f) (j) : 0 ≤ J f j :=
    mul_nonneg (pnJ_mass_nonneg _ _ _ _) (mul_nonneg (hp _ _) (pnJ_entry _ _ _))
  let I := fun (f : V → U) (i : U) => H f i * Y i
  have io : Outside s I := by
    intro f g hfg
    have he := ho f g (fun i hi => hfg i (fun hs => hi (Finset.mem_union_left _ hs)))
    funext i
    dsimp only [I]
    rw [he]
  have ip (f) (i) : 0 ≤ I f i :=
    mul_nonneg (hp _ _) (pnJ_positive A (pnJ_msg _ _ _) i)
  refine le_trans ?_ ((h' G hg J jo jp).trans ?_)
  · exact Finset.expect_le_expect fun f _ => pnJ_mass R S r a b G hg k n f (hp f (f r))
  refine le_trans (le_of_eq ?_) ((h G hg I io ip).trans (le_of_eq ?_))
  · apply Finset.expect_congr rfl
    intro f _
    simp only [I, J, Y, value, K, av, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro j _
    ring
  · apply Finset.expect_congr rfl
    intro f _
    apply Finset.expect_congr rfl
    intro i _
    simp only [I, Y, A, graft, value, Pi.mul_apply]
    ring

end Counting
end
end OMA.ChainTree

open SimpleGraph
namespace OMA.ChainTree
noncomputable section
open scoped Classical
variable {V W : Type}

section Counting
variable [Fintype V] [DecidableEq V] {T : SimpleGraph V}

private theorem pn_resample [Fintype W] [Nonempty W] (r : V)
    (H : (V → W) → W → ℝ) (ho : Outside {r} H) :
    av (fun f => H f (f r)) = av (fun f => av (H f)) := by
  let sw : (V → W) × W → (V → W) × W :=
    fun p => (fun i => if i = r then p.2 else p.1 i, p.1 r)
  have inv : Function.Involutive sw := by
    intro p
    apply Prod.ext
    · funext i
      by_cases hi : i = r <;> simp [sw, hi]
    · simp [sw]
  let e : (V → W) × W ≃ (V → W) × W := ⟨sw, sw, inv, inv⟩
  have h (p : (V → W) × W) : H p.1 (p.1 r) = H (e p).1 (e p).2 := by
    have hs : H p.1 = H (sw p).1 := by
      apply ho
      intro i hi
      have hne : i ≠ r := by simpa using hi
      simp only [sw, if_neg hne]
    exact congrFun hs (p.1 r)
  have he := Fintype.expect_equiv e (fun p => H p.1 (p.1 r)) (fun p => H p.1 p.2) h
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at he
  simpa only [av, Fintype.expect_const] using he

theorem single_realizes (T : SimpleGraph V) (r : V) :
    Realizes T {r} r 0 (value .tip true) := by
  let R : Digraph V := ⟨fun _ _ => False⟩
  refine ⟨Finset.mem_singleton_self _, R, fun _ _ h => False.elim h, ?_⟩
  intro U _ _ G _ _ H ho _
  have hm (f : V → U) : mass R G 0 f = 1 := by
    have hf : Maps R G f := fun _ _ h => False.elim h
    rw [mass, if_pos hf, pow_zero]
  simpa only [hm, one_mul, value, msg, Pi.one_apply] using (pn_resample r H ho).le

theorem extend_partial {R : Digraph V} (h : PartialDir T Finset.univ R) :
    ∃ D : Digraph V, D.IsOrientation T ∧ (∀ i j, R.Adj i j → D.Adj i j) := by
  let e := Fintype.equivFin V
  let D : Digraph V :=
    ⟨fun i j => T.Adj i j ∧ (R.Adj i j ∨ ¬ R.Adj j i ∧ e i < e j)⟩
  refine ⟨D, ⟨fun _ _ hij => hij.1, ?_⟩, fun i j hij => ⟨(h i j hij).2.2.1, Or.inl hij⟩⟩
  intro i j hij
  constructor
  · rintro ⟨_, hr | ⟨hn, hl⟩⟩ ⟨_, hr' | ⟨hn', hl'⟩⟩
    · exact (h i j hr).2.2.2 hr'
    · exact hn' hr
    · exact hn hr'
    · exact (not_lt_of_ge hl.le) hl'
  · intro hn
    refine ⟨hij, ?_⟩
    by_cases hr : R.Adj i j
    · exact Or.inl hr
    refine Or.inr ⟨fun hr' => hn ⟨hij.symm, Or.inl hr'⟩, ?_⟩
    exact lt_of_le_of_ne (le_of_not_gt fun hl => hn ⟨hij.symm, Or.inr ⟨hr, hl⟩⟩)
      (fun he => hij.ne (e.injective he))

theorem density_mass (R D : Digraph V) [DecidableRel D.Adj]
    (he : ∀ i j, R.Adj i j → D.Adj i j) (k : ℕ)
    [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj] :
    Digraph.homDensity D G * 2 ^ k ≤ av (mass R G k) := by
  let s := Finset.univ.filter (Maps R G)
  let encode (f : Digraph.Hom D G) : ↥s :=
    ⟨f.toFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i j hij => f.map_adj' (he i j hij)⟩⟩
  have hinj : Function.Injective encode := by
    intro f g h
    have heq : f.toFun = g.toFun := congrArg Subtype.val h
    cases f
    cases g
    congr
  have hcount : Digraph.homCount D G ≤ s.card := by
    simpa only [Digraph.homCount, Fintype.card_coe] using Fintype.card_le_of_injective encode hinj
  have hsum : (∑ f : V → W, mass R G k f) = (s.card : ℝ) * 2 ^ k := by
    unfold mass
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Digraph.homDensity, av, Fintype.expect_eq_sum_div_card, hsum,
    Fintype.card_fun, Nat.cast_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)) (by positivity)

end Counting
end
end OMA.ChainTree

open SimpleGraph

namespace OMA.ChainTree
noncomputable section
open scoped Classical
variable {V W : Type}

section Graph
variable [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

end Graph

section Estimates
variable [Fintype W] [Nonempty W]

theorem basic_K (A : Skew W) {f g : W → ℝ} (h : ∀ i, f i ≤ g i) :
    ∀ i, K A f i ≤ K A g i := by
  intro i
  apply Finset.expect_le_expect
  intro j _
  exact mul_le_mul_of_nonneg_left (h j) (by nlinarith [A.small i j])

theorem K_nonneg (A : Skew W) {f : W → ℝ} (h : ∀ i, 0 ≤ f i) :
    ∀ i, 0 ≤ K A f i := by
  intro i
  apply Finset.expect_nonneg
  intro j _
  exact mul_nonneg (by nlinarith [A.small i j]) (h j)

theorem block_scale {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 3) :
    let q := 17 / 100 + 64 / 100 * z
    0 ≤ q ∧ q ≤ 1 ∧ (41 / 100) ^ 2 * Real.exp (2 * z) ≤ q ∧
      141 / 100 * Real.exp (-(3 * z / 2)) ^ 2 ≤ 205 / 100 * (1 - q) ^ 2 := by
  dsimp only
  have he : (1 - z) ^ 2 * Real.exp (2 * z) ≤ 1 := by
    rw [show 2 * z = z + z by ring, Real.exp_add, ← sq, ← mul_pow]
    have ha := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg z) (Real.exp_pos z).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ha
    nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith) (Real.exp_pos z).le]
  have he' : Real.exp (2 * z) ≤ 1 + 15 * z / 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (1 - z)^2 by
      exact pow_pos (by linarith) _)
    nlinarith only [he, mul_nonneg (mul_nonneg hz (show 0 ≤ 1 - 3*z by linarith))
      (show 0 ≤ 7 - 5*z by linarith)]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hq : 0 ≤ 1 - (17 / 100 + 64 / 100 * z) := by linarith
  have hh : 83 / 100 ≤ (1 - (17 / 100 + 64 / 100 * z)) * Real.exp (3 * z / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hq)
    nlinarith
  have hu := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(3*z/2))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hu
  have ht := pow_le_pow_left₀ (by positivity) hu 2
  nlinarith only [ht, sq_nonneg (Real.exp (-(3*z/2)))]

theorem step_majorize (A : Skew W) {f g : W → ℝ} {m : ℝ}
    (hf : ∀ i, f i ≤ m * g i) (j : ℕ) :
    ∀ i, (K A)^[j] f i ≤ m * (K A)^[j] g i := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro i
    refine (basic_K A ih i).trans (le_of_eq ?_)
    simp only [K, av, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intros
    ring

theorem pos_iter (A : Skew W) {f : W → ℝ} (h : ∀ i, 0 ≤ f i) (j : ℕ) :
    ∀ i, 0 ≤ (K A)^[j] f i := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact K_nonneg A ih

theorem cost_chain (A : Skew W) {f : W → ℝ} {L : ℝ} (h : Cost f L) (j : ℕ) :
    Cost ((K A)^[j] f) (L + toll j * delta A) := by
  by_cases hj : j = 0
  · subst j
    simpa [toll] using h
  obtain ⟨hf, m, x, hm, hx, hmaj, hc⟩ := h
  have hx' (i : W) : 0 ≤ 1 + x i :=
    nonneg_of_mul_nonneg_right ((hf i).trans (hmaj i)) hm
  have hsrc : ∀ i, (K A)^[j] f i ≤ m * source A x j i :=
    step_majorize A (g := 1 + x) hmaj j
  by_cases hj' : j = 1
  · subst j
    apply cost_lift (pos_iter A hf 1) hm (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      hsrc (le_max_right _ _)
    linarith only [hc, one_variance A x hx (skew_bound A)]
  · have hδ := delta_bound A
    have hmean (i : ℕ) := mean_decay A x hx hx' i hδ (fun g => (Q_bounds A g).1) (Q_contract A)
    have hB (g : W → ℝ) := centered_bound A g (skew_bound A)
    have hsteps (i : ℕ) := driven_step A x hx hx' i hmean
      (fun {_ _ _ _ _} ha hb hc he => block_four A (d A) ha hb hc he hB)
    have hdr := driven_bound A x hx hx' j hB hδ (block_scale (delta_nonneg A) hδ) hsteps
    have hj2 : 2 ≤ j := by omega
    have hv := long_variance A x hx hx' j hj2 (centered_step A x hx j) hdr
      (tail_bound A x j hj2 hB hδ)
    have hM : av (source A x j) ≤ scale A x j := by
      refine (hmean j).2.trans (Real.exp_le_exp.mpr ?_)
      linarith [delta_nonneg A]
    have hpos : 0 < scale A x j := Real.exp_pos _
    apply cost_lift (pos_iter A hf j) hm hpos hsrc hM
    linarith only [hc, hv]

theorem cost_fork (A : Skew W) {f g : W → ℝ} {L R : ℝ} (hf : Cost f L) (hg : Cost g R) :
    Cost (K A f * K A.rev g) (L + R + 64 / 18 * delta A) := by
  obtain ⟨hf, m, x, hm, hx, hf', hL⟩ := hf
  obtain ⟨hg, n, y, hn, hy, hg', hR⟩ := hg
  have ha := step_majorize A (g := 1 + x) hf' 1
  have hb := step_majorize A.rev (g := 1 + y) hg' 1
  obtain ⟨hv, hc⟩ := branch_majorant A x y hx hy (skew_bound A)
  let H := fun i => 1 + C A (x - y) i + sqn (x - y) / 4
  have hmaj (i : W) : (K A f * K A.rev g) i ≤ m * n * H i := by
    refine (mul_le_mul (ha i) (hb i) (K_nonneg _ hg i)
      ((K_nonneg _ hf i).trans (ha i))).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (hv i) (mul_pos hm hn).le
  apply cost_lift (fun i => mul_nonneg (K_nonneg _ hf i) (K_nonneg _ hg i))
    (mul_pos hm hn) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmaj (le_max_right _ _)
  rw [Real.log_mul hm.ne' hn.ne']
  dsimp [H] at *
  linarith only [hL, hR, hc]

theorem cost_one : Cost (1 : W → ℝ) 0 := by
  refine ⟨fun _ => le_rfl.trans zero_le_one, 1, 0, zero_lt_one, ?_, ?_, ?_⟩
  · simp [av]
  · simp
  · simp [sqn, dot, av]

theorem cost_final {f : W → ℝ} {L : ℝ} (h : Cost f L) (hl : L ≤ 0) : av f ≤ 1 := by
  obtain ⟨_, m, x, hm, hx, hf, hc⟩ := h
  have hm' : m ≤ 1 := (Real.log_nonpos_iff hm.le).mp (by nlinarith [sqn_nonneg x])
  have hv : av f ≤ av (fun i => m * (1 + x i)) :=
    Finset.expect_le_expect (fun i _ => hf i)
  unfold av at hv hx
  rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const, hx] at hv
  exact hv.trans (by simpa using hm')

theorem msg_cost (A : Skew W) (t : Shape) (b : Bool) (j : ℕ) :
    Cost ((K (signK A b))^[j] (msg A t b)) (price t j * delta A) := by
  induction t generalizing b j with
  | tip =>
    have h := cost_chain (signK A b) cost_one j
    rw [delta_sign, zero_add] at h
    simpa [msg, price, Shape.forks, Shape.slots, Shape.unary, toll] using h
  | up u ih =>
    rw [msg, ← Function.iterate_succ_apply]
    convert ih b (j + 1) using 2
    simp only [price, Shape.forks, Shape.slots, Shape.unary, Nat.cast_add, Nat.cast_one]
    ring
  | fork l r il ir =>
    have hc := cost_fork A (il true 0) (ir false 0)
    have h := cost_chain (signK A b) hc j
    rw [delta_sign] at h
    rw [msg]
    have he : price (.fork l r) j * delta A =
        price l 0 * delta A + price r 0 * delta A + 64 / 18 * delta A + toll j * delta A := by
      simp only [price, toll, Shape.forks, Shape.slots, Shape.unary,
        Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      ring
    rw [he]
    exact h

theorem path_bound (A : Skew W) (t : Shape) (b : Bool) (h : t.forks = 0) :
    av (msg A t b) ≤ 1 := by
  have hpath : msg A t b = (K (signK A b))^[t.unary] 1 := by
    induction t with
    | tip => rfl
    | up u ih =>
      rw [msg, Shape.unary, Function.iterate_succ_apply', ih h]
    | fork l r _ _ => simp [Shape.forks] at h
  rw [hpath]
  let S := signK A b
  have hq (j : ℕ) : Q S ((K S)^[j] 1) ≤ 1 := by
    induction j with
    | zero =>
      have hd : av (d S) = 0 := by
        have hd' : av (d S) = -av (d S) := by
          change Finset.univ.expect (fun i => d S i) = -Finset.univ.expect (fun i => d S i)
          simp only [d, C, dot, av, Pi.one_apply, mul_one]
          refine (Finset.expect_comm Finset.univ Finset.univ S.c).trans ?_
          rw [← Finset.expect_neg_distrib]
          apply Finset.expect_congr rfl
          intro i _
          rw [← Finset.expect_neg_distrib]
          exact Finset.expect_congr rfl fun j _ => S.flip j i
        linarith
      change Q S 1 ≤ 1
      have hd'' : dot (d S) 1 = 0 := by simpa [dot] using hd
      rw [Q, hd'']
      simp [sqn, dot, av]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (Q_contract S _).trans ?_
      have hd := delta_bound S
      nlinarith [delta_nonneg S]
  generalize t.unary = j
  change av ((K S)^[j] 1) ≤ 1
  cases j with
  | zero => simp [av]
  | succ j =>
    rw [Function.iterate_succ_apply']
    have hh := (Q_bounds S ((K S)^[j] 1)).1.trans (hq j)
    nlinarith

theorem msg_bound (A : Skew W) (t : Shape) (b : Bool) (h : Fits t ∨ t.forks = 0) :
    av (msg A t b) ≤ 1 := by
  rcases h with h | h
  · apply cost_final (msg_cost A t b 0)
    apply mul_nonpos_of_nonpos_of_nonneg _ (delta_nonneg A)
    have hh : 64 * (t.forks : ℝ) + 130 * t.slots 0 ≤ 9 * (t.unary : ℝ) := by
      unfold Fits at h
      exact_mod_cast h
    simp only [price, Nat.cast_zero]
    linarith
  · exact path_bound A t b h

end Estimates
section Counting
variable [Fintype V] [DecidableEq V] {T : SimpleGraph V}

theorem combine {s u : Finset V} {r a : V} {k n : ℕ} {F : Message} {t : Shape} {b : Bool}
    (h : Realizes T s r k F) (h' : Realizes T u a n (value t b))
    (hd : Disjoint s u) (e : T.Adj r a) :
    Realizes T (s ∪ u) r (k + n + 1) (graft F (value t b) b) := by
  obtain ⟨hr, R, hR, h⟩ := h
  obtain ⟨ha, S, hS, h'⟩ := h'
  exact ⟨Finset.mem_union_left _ hr, _, attach_partial hr ha hd e hR hS b,
    attach_bound hr ha hd hR hS h h'⟩

theorem layout_realizes {s : Finset V} {r : V} {t : Shape}
    (h : Layout T r s t) (b : Bool) : Realizes T s r t.edges (value t b) := by
  induction h generalizing b with
  | tip r => exact single_realizes T r
  | @up r a s t e hn _ ih =>
    have h := combine (single_realizes T r) (ih b) (by simpa using hn) e
    have he : (Shape.up t).edges = 0 + t.edges + 1 := by
      simp only [Shape.edges, Shape.unary, Shape.forks]
      omega
    have hv : @Eq Message (value (.up t) b) (graft (value .tip true) (value t b) b) := by
      funext U inst A
      simp [graft, value, msg]
    rw [he, hv]
    simpa only [Finset.singleton_union] using h
  | @fork r a c s u l t e e' hn hn' hd _ _ il ir =>
    have h := combine (single_realizes T r) (il true) (by simpa using hn) e
    have h' := combine h (ir false) (by simp [hd, hn']) e'
    have he : (Shape.fork l t).edges = 0 + l.edges + 1 + t.edges + 1 := by
      simp only [Shape.edges, Shape.unary, Shape.forks]
      omega
    have hv : @Eq Message (value (.fork l t) b)
        (graft (graft (value .tip true) (value l true) true) (value t false) false) := by
      funext U inst A
      simp [graft, value, msg, signK]
    rw [he, hv]
    rw [Finset.union_assoc, Finset.singleton_union] at h'
    exact h'

theorem layout_card {s : Finset V} {r : V} {t : Shape}
    (h : Layout T r s t) : t.edges + 1 = s.card := by
  induction h with
  | tip => simp [Shape.edges, Shape.unary, Shape.forks]
  | up _ hn _ ih =>
    rw [Finset.card_insert_of_notMem hn]
    simp only [Shape.edges, Shape.unary, Shape.forks] at *
    omega
  | fork _ _ hn hn' hd _ _ il ir =>
    rw [Finset.card_insert_of_notMem (by simp [hn, hn']), Finset.card_union_of_disjoint hd]
    simp only [Shape.edges, Shape.unary, Shape.forks] at *
    omega

theorem proveHA : HA := by
  intro V _ _ T _ ht hn hd he
  obtain ⟨r, t, hl, hf⟩ := choose_layout T ht hn hd he
  obtain ⟨_, R, hR, hr⟩ := layout_realizes hl true
  obtain ⟨D, ho, hsub⟩ := extend_partial hR
  refine ⟨D, ho, ?_⟩
  intro W _ _ _ G _ hg _
  have hc := layout_card hl
  rw [Finset.card_univ, ← ht.card_edgeFinset] at hc
  have hu := hr G hg (fun _ _ => 1) (fun _ _ _ => rfl) (fun _ _ => zero_le_one)
  have hmass : av (mass R G t.edges) ≤ av (msg (completed G) t true) := by
    simpa only [value, av, mul_one, Fintype.expect_const] using hu
  have h := (density_mass R D hsub t.edges G).trans
    (hmass.trans (msg_bound _ _ _ hf))
  rw [← Nat.succ.inj hc, div_pow, one_pow]
  exact (le_div_iff₀ (by positivity)).mpr h

end Counting
end
end OMA.ChainTree

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro V _ _ T _ ht hs hd h
  refine OMA.ChainTree.proveHA T ht hs hd ?_
  rcases h with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
