import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/r/175742
-- This applies the cut lemma from our H1 proof to the H2 window of #400528.
-- Source: https://github.com/jasperg619/open-math-agents/blob/415776a6f5d339ed43c4f2ba9a663efecb7faf6f/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.lean
-- Adapted the elementary cut-counting identities and final complement argument
-- from @jasperg619's #404567 (Apache-2.0), also used in receipt 175661.
-- The local link hypothesis is from @liwenbo92's #400528, building on
-- @Brian-Otten's #378027 and #396664.

/-
# A triangle-free set by extending an independent set

Fix a maximum independent set I. On its complement keep every edge with
a common neighbour in I, and keep the monochromatic edges of a suitable
two-colouring. An independent set of this new graph extends I to a set
inducing no triangles. The marked edges are paid for by the local bounds
at vertices of I, and a cut saves half of the other edges.

In any induced subgraph, exchanging one vertex of a maximum independent
set for two shows that the vertices with a unique neighbour in the set
come in groups of at most two. Iterating the resulting count ten times
in the new graph gives the required lower bound. We count oriented edges.
-/

namespace PureCut151
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

noncomputable def nb (G : SimpleGraph V) (S : Finset V) (v : V) := S.filter (G.Adj v)
noncomputable def deg (G : SimpleGraph V) (S : Finset V) (v : V) := (nb G S v).card
noncomputable def cnt (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ S, deg G S x

def Apart (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def MaxI (G : SimpleGraph V) (S I : Finset V) : Prop :=
  I ⊆ S ∧ Apart G I ∧ ∀ T ⊆ S, Apart G T → T.card ≤ I.card

def NoTri (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

omit [DecidableEq V] in
theorem choose_max (G : SimpleGraph V) (S : Finset V) : ∃ I, MaxI G S I := by
  let A := S.powerset.filter (Apart G)
  have h : A.Nonempty := ⟨∅, by simp [A, Apart]⟩
  obtain ⟨I, hi, mx⟩ := exists_max_image A Finset.card h
  obtain ⟨sub, ind⟩ := mem_filter.mp hi
  exact ⟨I, mem_powerset.mp sub, ind, fun T ht hT =>
    mx T (mem_filter.mpr ⟨mem_powerset.mpr ht, hT⟩)⟩

theorem extend {G : SimpleGraph V} {I : Finset V} {v : V}
    (hi : Apart G I) (hn : ∀ y ∈ I, ¬ G.Adj v y) : Apart G (insert v I) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hxi
  · rcases mem_insert.mp hy with rfl | hyi
    · exact e.ne rfl
    · exact hn y hyi e
  rcases mem_insert.mp hy with rfl | hyi
  · exact hn x hxi e.symm
  · exact hi x hxi y hyi e

theorem cost_join (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  unfold deg nb
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

omit [DecidableEq V] in
theorem cut_symm (G : SimpleGraph V) (A B : Finset V) :
    (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
  simp only [deg, nb, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  exact if_congr (G.adj_comm x y) rfl rfl

theorem count_join (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) :
    cnt G (A ∪ B) = cnt G A + cnt G B + 2 * (∑ x ∈ A, deg G B x) := by
  unfold cnt
  rw [sum_union h]
  simp only [cost_join G h, sum_add_distrib]
  rw [cut_symm G B A]
  omega

theorem split_I {G : SimpleGraph V} {S I : Finset V} (h : MaxI G S I) :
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
/-- Two vertices seeing just the same point of I must be adjacent. -/
theorem exchange {G : SimpleGraph V} {S I : Finset V} (h : MaxI G S I)
    {j x y : V} (hj : j ∈ I) (hx : x ∈ S \ I) (hy : y ∈ S \ I)
    (ex : nb G I x = {j}) (ey : nb G I y = {j}) (ne : x ≠ y) : G.Adj x y := by
  by_contra hn
  let J := I.erase j
  have e0 : Apart G J :=
    fun _ ha _ hb => h.2.1 _ (erase_subset _ _ ha) _ (erase_subset _ _ hb)
  have av {a : V} (he : nb G I a = {j}) : ∀ z ∈ J, ¬ G.Adj a z := by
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

theorem independent_cost {G : SimpleGraph V} (h4 : G.CliqueFree 4)
    {S I : Finset V} (h : MaxI G S I) :
    2 * S.card ≤ (∑ x ∈ I, deg G S x) + 4 * I.card := by
  let A := S \ I
  let U (j : V) := A.filter fun x => nb G I x = {j}
  have few (j) (hj : j ∈ I) : (U j).card ≤ 2 := by
    have pair {x y : V} (hx : x ∈ U j) (hy : y ∈ U j) (ne : x ≠ y) : G.Adj x y :=
      exchange h hj (mem_filter.mp hx).1 (mem_filter.mp hy).1
        (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne
    have adjacent {x : V} (hx : x ∈ U j) : G.Adj j x := by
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

/-- Strip maximum independent sets successively, keeping the same bound q. -/
theorem iterated {G : SimpleGraph V} (h4 : G.CliqueFree 4) (l q : ℕ) (S : Finset V)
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
/-- Edges with a common neighbour in I. -/
def marked (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ u ∈ I, G.Adj u x ∧ G.Adj u y
  symm := ⟨by
    rintro x y ⟨h,u,hu,hx,hy⟩
    exact ⟨h.symm,u,hu,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def aux (G : SimpleGraph V) (I : Finset V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (c x = c y ∨ ∃ u ∈ I, G.Adj u x ∧ G.Adj u y)
  symm := ⟨by
    rintro x y ⟨h,m⟩
    refine ⟨h.symm, ?_⟩
    rcases m with e | ⟨u,hu,hx,hy⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨u,hu,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem count_insert (G : SimpleGraph V) {A : Finset V} {x : V} (hx : x ∉ A) :
    cnt G (insert x A) = cnt G A + 2 * deg G A x := by
  have h : Disjoint ({x} : Finset V) A := disjoint_singleton_left.mpr hx
  have z : cnt G {x} = 0 := by
    rw [cnt,sum_singleton]
    simp [deg, nb]
  simpa only [singleton_union, z, zero_add, sum_singleton] using count_join G h

theorem best_cut (G : SimpleGraph V) (I A : Finset V) :
    ∃ c : V → Bool, 2 * cnt (aux G I c) A ≤ cnt G A + cnt (marked G I) A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp [cnt]⟩
  | @insert x A hx ih =>
    obtain ⟨c,hc⟩ := ih
    let f (b : Bool) (y : V) := if y = x then b else c y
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
/-- Charge a marked edge to a common neighbour. Multiple witnesses are allowed. -/
theorem marks_cost (G : SimpleGraph V) (I : Finset V) {A S : Finset V} (sub : A ⊆ S) :
    cnt (marked G I) A ≤ ∑ u ∈ I, cnt G (nb G S u) := by
  let F (x u : V) := if G.Adj u x then nb G (nb G S u) x else ∅
  have cost (x : V) : deg (marked G I) A x ≤ ∑ u ∈ I, (F x u).card := by
    refine le_trans (b := (I.biUnion (F x)).card) (card_le_card ?_) card_biUnion_le
    intro y hy
    obtain ⟨ya,xy,u,ui,ux,uy⟩ := mem_filter.mp hy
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

theorem lift_set {G : SimpleGraph V} {I J : Finset V} {c : V → Bool}
    (hi : Apart G I) (hj : Apart (aux G I c) J) : NoTri G (I ∪ J) := by
  have bad {u x y : V} (hu : u ∈ I) (hx : x ∈ J) (hy : y ∈ J)
      (ux : G.Adj u x) (uy : G.Adj u y) (xy : G.Adj x y) : False :=
    hj x hx y hy ⟨xy, Or.inr ⟨u,hu,ux,uy⟩⟩
  have diff {x y : V} (hx : x ∈ J) (hy : y ∈ J) (xy : G.Adj x y) : c x ≠ c y :=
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
/-- Convert the local link budget into a lower bound for the largest
triangle-free induced subgraph. -/
theorem pure_bound (G : SimpleGraph V) (h4 : G.CliqueFree 4) (S : Finset V)
    (hn : 172 ≤ S.card)
    (hd : ∀ x ∈ S, deg G S x ≤ 27)
    (link : ∀ x ∈ S, deg G S x + cnt G (nb G S x) ≤ 144) (r : ℕ)
    (small : ∀ T ⊆ S, NoTri G T → T.card ≤ r) :
    59 * S.card + 3408 ≤ 520 * r := by
  obtain ⟨I,hi⟩ := choose_max G S
  let A := S \ I
  have sub : A ⊆ S := sdiff_subset
  have size : A.card + I.card = S.card := card_sdiff_add_card_eq_card hi.1
  have hI : I.card ≤ r := small I hi.1 (by
    rintro x hx y hy z hz ⟨xy,_⟩
    exact hi.2.1 x hx y hy xy)
  have cross := independent_cost h4 hi
  have upper := sum_le_sum (s := I) (fun x hx => hd x (hi.1 hx))
  rw [sum_const,smul_eq_mul] at upper
  have large : 12 ≤ I.card := by omega
  have total : cnt G S ≤ S.card * 27 := by
    simpa only [cnt, sum_const, smul_eq_mul] using sum_le_sum hd
  have bound := sum_le_sum (s := I) (fun x hx => link x (hi.1 hx))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at bound
  have price := marks_cost G I sub
  have part : cnt G S = cnt G A + 2 * (∑ x ∈ I, deg G S x) := split_I hi
  obtain ⟨c,hc⟩ := best_cut G I A
  have up : 2 * cnt (aux G I c) A ≤ 21 * S.card + 156 * I.card := by omega
  have le : aux G I c ≤ G := fun _ _ ha => ha.1
  have tiny (J : Finset V) (hj : J ⊆ A) (ind : Apart (aux G I c) J) :
      J.card ≤ r - I.card := by
    have dis : Disjoint I J := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (hj y)).2 x
    have p := small (I ∪ J) (union_subset hi.1 (hj.trans sub)) (lift_set hi.2.1 ind)
    rw [card_union_of_disjoint dis] at p
    omega
  have lo := iterated (CliqueFree.anti le h4) 10 (r-I.card) A tiny
  omega

theorem complement {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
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

theorem transversal {n k : ℕ} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (hn : 172 ≤ n) (hk : 520 * (k-1) < 59 * n + 3408)
    (ht : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (hd : ∀ x, deg G univ x ≤ 27)
    (link : ∀ x, deg G univ x + cnt G (nb G univ x) ≤ 144) :
    cliqueTransversalNumber G ≤ n - k := by
  by_contra! h
  have small : ∀ T ⊆ univ, NoTri G T → T.card ≤ k-1 := by
    intro T _ hf
    have := complement G T ht hf
    omega
  have b := pure_bound G h4 univ (by simpa using hn) (fun x _ => hd x) (fun x _ => link x) _ small
  rw [card_univ,Fintype.card_fin] at b
  omega

end PureCut151

open Finset PureCut151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n _ lo _ G h4 hd _ ht _ _ _ hloc _ _
  apply PureCut151.transversal G h4 (by omega) (by omega) ht
  · intro v
    have hv : deg G univ v < 28 := hd v
    omega
  · intro v
    have hv : 4 * n + deg G univ v + cnt G (nb G univ v) ≤ 868 := hloc v
    omega
