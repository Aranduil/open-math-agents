import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1_H2_R1

-- Step opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.R1.H2.R1.H1: Hajos conjecture for connected Eulerian graphs on 7 <= n <= 10 vertices with a cut vertex
-- Credit: @PythonProgrammer77
-- Source: Reuses HajosJ (Granville-Moisiadis Delta <= 4 cycle decomposition) from main proofs/opg-decomposing-an-eulerian-graph-into-cycles.R1.H1.lean (Apache-2.0, adapted from PR #188847 by @irreg).
-- Source: Reuses GallaiLovaszR2H2R1H1 (Lovasz 1968 path-and-cycle decomposition theorem) from main proofs/opg-decomposing-a-connected-graph-into-paths.R2.H2.R1.H1.lean (by Xavier Butler).

namespace HajosJ

open Finset

variable {V : Type} [DecidableEq V]

/-- cycle edge sets, walks taken in the complete graph -/
def IsCyc (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (c : (⊤ : SimpleGraph V).Walk v v), c.IsCycle ∧ c.edges.toFinset = S

/-- open a cycle at one of its edges -/
lemma cyc_open {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V} (hxy : s(x, y) ∈ S) :
    ∃ p : (⊤ : SimpleGraph V).Walk y x, p.IsPath ∧ s(x, y) ∉ p.edges ∧
      p.edges.toFinset = S.erase s(x, y) := by
  obtain ⟨v, c, hc, rfl⟩ := hS
  have hxe : s(x, y) ∈ c.edges := by simpa using hxy
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hxe
  set c1 := c.rotate x hx with hc1
  have hc1c : c1.IsCycle := hc.rotate hx
  have he1 : c1.edges.toFinset = c.edges.toFinset := by
    ext e; simp only [List.mem_toFinset]
    exact (c.rotate_edges x hx).mem_iff
  have hxe1 : s(x, y) ∈ c1.edges := by
    rw [← List.mem_toFinset, he1, List.mem_toFinset]; exact hxe
  -- get a cycle at x whose second vertex is y with the same edges
  obtain ⟨c2, hc2, hsnd, he2⟩ : ∃ c2 : (⊤ : SimpleGraph V).Walk x x, c2.IsCycle ∧ c2.snd = y ∧
      c2.edges.toFinset = c1.edges.toFinset := by
    have hadj : c1.toSubgraph.Adj x y := by
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]; exact hxe1
    have : y ∈ c1.toSubgraph.neighborSet x := hadj
    rw [hc1c.neighborSet_toSubgraph_endpoint] at this
    rcases this with hl | hr
    · exact ⟨c1, hc1c, hl.symm, rfl⟩
    · refine ⟨c1.reverse, hc1c.reverse, ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hr
        rw [hr, SimpleGraph.Walk.penultimate, ← SimpleGraph.Walk.getVert_reverse]
      · ext e; simp
  cases c2 with
  | nil => exact absurd hc2 SimpleGraph.Walk.not_isCycle_nil
  | cons h p =>
    rename_i z
    have hz : z = y := by simpa using hsnd
    subst hz
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc2
    refine ⟨p, hc2.1, hc2.2, ?_⟩
    rw [← he1, ← he2]
    simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    rw [Finset.erase_insert (by simpa using hc2.2)]


lemma top_ne_of_mem_edges {u v x y : V} {p : (⊤ : SimpleGraph V).Walk u v}
    (h : s(x, y) ∈ p.edges) : x ≠ y := by
  have := p.edges_subset_edgeSet h
  simpa using this

/-- close a path into a cycle -/
lemma cyc_close {x y : V} (p : (⊤ : SimpleGraph V).Walk y x) (hp : p.IsPath)
    (hne : x ≠ y) (hxy : s(x, y) ∉ p.edges) :
    IsCyc (insert s(x, y) p.edges.toFinset) := by
  have hadj : (⊤ : SimpleGraph V).Adj x y := by simpa using hne
  refine ⟨x, SimpleGraph.Walk.cons hadj p, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]; exact ⟨hp, hxy⟩
  · simp

lemma cyc_ne_of_mem {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V} (h : s(x, y) ∈ S) : x ≠ y := by
  obtain ⟨v, c, _, rfl⟩ := hS
  exact top_ne_of_mem_edges (by simpa using h)

/-- subdivide the edge xy of a cycle by a vertex w not on the cycle -/
lemma cyc_subdivide {S : Finset (Sym2 V)} (hS : IsCyc S) {x y w : V} (hxy : s(x, y) ∈ S)
    (hw : ∀ e ∈ S, w ∉ e) :
    IsCyc (insert s(x, w) (insert s(w, y) (S.erase s(x, y)))) := by
  obtain ⟨p, hp, hxyp, hpe⟩ := cyc_open hS hxy
  have hxy' : x ≠ y := cyc_ne_of_mem hS hxy
  have hwx : w ≠ x := fun h => hw _ hxy (by simp [h])
  have hwy : w ≠ y := fun h => hw _ hxy (by simp [h])
  have hwp : w ∉ p.support := by
    intro hmem
    have hnil : ¬ p.Nil := by
      intro hn; exact hxy' (hn.eq).symm
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil] at hmem
    obtain ⟨e, he, hwe⟩ := hmem
    have : e ∈ S.erase s(x, y) := by rw [← hpe]; simpa using he
    exact hw e (Finset.mem_of_mem_erase this) hwe
  have hadj : (⊤ : SimpleGraph V).Adj w y := by simpa using hwy
  set q := SimpleGraph.Walk.cons hadj p with hq
  have hqp : q.IsPath := by rw [hq, SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hp, hwp⟩
  have hxwq : s(x, w) ∉ q.edges := by
    rw [hq, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwx h1.symm
      · exact hxy' h1
    · exact hwp (p.snd_mem_support_of_mem_edges h)
  have := cyc_close q hqp hwx.symm hxwq
  convert this using 1
  rw [hq, SimpleGraph.Walk.edges_cons, List.toFinset_cons, ← hpe]


/-- contract the path x-w-y of a cycle to an edge xy -/
lemma cyc_contract {S : Finset (Sym2 V)} (hS : IsCyc S) {x y w : V} (hxw : s(x, w) ∈ S)
    (hwy : s(w, y) ∈ S) (hxy : x ≠ y) (hxyS : s(x, y) ∉ S) :
    IsCyc (insert s(x, y) ((S.erase s(x, w)).erase s(w, y))) ∧
      ∀ e ∈ insert s(x, y) ((S.erase s(x, w)).erase s(w, y)), w ∉ e := by
  obtain ⟨p, hp, hxwp, hpe⟩ := cyc_open hS hxw
  have hwx : w ≠ x := (cyc_ne_of_mem hS hxw).symm
  have hwy' : w ≠ y := cyc_ne_of_mem hS hwy
  have hne : s(w, y) ≠ s(x, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hwx h1
    · exact hxy h2.symm
  have hwyp : s(w, y) ∈ p.edges := by
    rw [← List.mem_toFinset, hpe]; exact Finset.mem_erase.mpr ⟨hne, hwy⟩
  cases p with
  | nil => exact absurd rfl hwx
  | cons h q =>
    rename_i z
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hz : y = z := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hwyp
      rcases hwyp with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
        · exact h2
        · exact (hwy' h3.symm).elim
      · exact (hp.2 (q.fst_mem_support_of_mem_edges h1)).elim
    subst hz
    have hqS : ∀ e ∈ q.edges, e ∈ S := by
      intro e he
      have : e ∈ S.erase s(x, w) := by rw [← hpe]; simp [he]
      exact Finset.mem_of_mem_erase this
    have hxyq : s(x, y) ∉ q.edges := fun h => hxyS (hqS _ h)
    have hqe : q.edges.toFinset = (S.erase s(x, w)).erase s(w, y) := by
      rw [← hpe, SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.erase_insert]
      intro h; exact hp.2 (q.fst_mem_support_of_mem_edges (by simpa using h))
    refine ⟨?_, ?_⟩
    · rw [← hqe]; exact cyc_close q hp.1 hxy hxyq
    · intro e he hwe
      rw [← hqe, Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [Sym2.mem_iff] at hwe
        rcases hwe with h1 | h1
        · exact hwx h1
        · exact hwy' h1
      · have hnil : ¬ q.Nil := by intro hn; exact hxy hn.eq.symm
        exact hp.2 ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mpr
          ⟨e, by simpa using he, hwe⟩)

variable [Fintype V]

/-- neighbours of v in an edge set -/
def nbrs (E : Finset (Sym2 V)) (v : V) : Finset V := univ.filter (fun w => s(v, w) ∈ E)

@[simp] lemma mem_nbrs {E : Finset (Sym2 V)} {v w : V} : w ∈ nbrs E v ↔ s(v, w) ∈ E := by
  simp [nbrs]

lemma cyc_deg {S : Finset (Sym2 V)} (hS : IsCyc S) (v : V) :
    (nbrs S v).card = 0 ∨ (nbrs S v).card = 2 := by
  obtain ⟨u, c, hc, rfl⟩ := hS
  by_cases hv : v ∈ c.support
  · right
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hv
    have hset : (c.toSubgraph.neighborSet v) = ((nbrs c.edges.toFinset v : Finset V) : Set V) := by
      ext w
      simp [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
    rw [hset, Set.ncard_coe_finset] at h2
    exact h2
  · left
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_nbrs, List.mem_toFinset] at hw
    exact hv (c.fst_mem_support_of_mem_edges hw)


lemma cyc_nonempty {S : Finset (Sym2 V)} (hS : IsCyc S) : S.Nonempty := by
  obtain ⟨u, c, hc, rfl⟩ := hS
  cases c with
  | nil => exact absurd hc SimpleGraph.Walk.not_isCycle_nil
  | cons h p => simp

/-- D is a decomposition of E into cycles -/
def IsDecomp (D : Finset (Finset (Sym2 V))) (E : Finset (Sym2 V)) : Prop :=
  (∀ S ∈ D, IsCyc S) ∧ (∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T) ∧ D.sup id = E

lemma decomp_mem {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} : e ∈ E ↔ ∃ S ∈ D, e ∈ S := by
  rw [← hD.2.2, Finset.mem_sup]; simp

lemma decomp_subset {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {S : Finset (Sym2 V)} (hS : S ∈ D) : S ⊆ E := by
  intro e he; exact (decomp_mem hD).mpr ⟨S, hS, he⟩

lemma decomp_empty : IsDecomp (∅ : Finset (Finset (Sym2 V))) ∅ := by
  refine ⟨by simp, by simp, by simp⟩

lemma decomp_single {S : Finset (Sym2 V)} (hS : IsCyc S) : IsDecomp {S} S := by
  refine ⟨by simpa using hS, by simp, by simp⟩

lemma decomp_union {D1 D2 : Finset (Finset (Sym2 V))} {E1 E2 : Finset (Sym2 V)}
    (h1 : IsDecomp D1 E1) (h2 : IsDecomp D2 E2) (hE : Disjoint E1 E2) :
    IsDecomp (D1 ∪ D2) (E1 ∪ E2) ∧ (D1 ∪ D2).card = D1.card + D2.card := by
  have hDD : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨e, he⟩ := cyc_nonempty (h1.1 S hS1)
    exact Finset.disjoint_left.mp hE (decomp_subset h1 hS1 he) (decomp_subset h2 hS2 he)
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_union_of_disjoint hDD⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · exact h1.1 S h
    · exact h2.1 S h
  · intro S hS T hT hST
    rcases Finset.mem_union.mp hS with hS' | hS' <;> rcases Finset.mem_union.mp hT with hT' | hT'
    · exact h1.2.1 S hS' T hT' hST
    · exact hE.mono (decomp_subset h1 hS') (decomp_subset h2 hT')
    · exact hE.symm.mono (decomp_subset h2 hS') (decomp_subset h1 hT')
    · exact h2.2.1 S hS' T hT' hST
  · rw [Finset.sup_union, h1.2.2, h2.2.2]; rfl

/-- remove a subfamily -/
lemma decomp_sdiff {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    (A : Finset (Finset (Sym2 V))) (hA : A ⊆ D) :
    IsDecomp (D \ A) (E \ A.sup id) := by
  refine ⟨fun S hS => hD.1 S (Finset.mem_sdiff.mp hS).1,
    fun S hS T hT hST => hD.2.1 S (Finset.mem_sdiff.mp hS).1 T (Finset.mem_sdiff.mp hT).1 hST, ?_⟩
  ext e
  simp only [Finset.mem_sup, Finset.mem_sdiff, id]
  constructor
  · rintro ⟨S, ⟨hSD, hSA⟩, heS⟩
    refine ⟨(decomp_mem hD).mpr ⟨S, hSD, heS⟩, ?_⟩
    rintro ⟨T, hTA, heT⟩
    have hST : S ≠ T := fun h => hSA (h ▸ hTA)
    exact Finset.disjoint_left.mp (hD.2.1 S hSD T (hA hTA) hST) heS heT
  · rintro ⟨heE, hnot⟩
    obtain ⟨S, hSD, heS⟩ := (decomp_mem hD).mp heE
    refine ⟨S, ⟨hSD, fun hSA => hnot ⟨S, hSA, heS⟩⟩, heS⟩

/-- replace a subfamily A of D by a decomposition B of a set disjoint from the rest -/
lemma decomp_replace {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    (A : Finset (Finset (Sym2 V))) (hA : A ⊆ D) (B : Finset (Finset (Sym2 V))) (F : Finset (Sym2 V))
    (hB : IsDecomp B F) (hF : Disjoint (E \ A.sup id) F) :
    IsDecomp ((D \ A) ∪ B) ((E \ A.sup id) ∪ F) ∧
      ((D \ A) ∪ B).card = D.card - A.card + B.card := by
  obtain ⟨h1, h2⟩ := decomp_union (decomp_sdiff hD A hA) hB hF
  refine ⟨h1, ?_⟩
  rw [h2, Finset.card_sdiff_of_subset hA]

lemma decomp_exists_mem {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} (he : e ∈ E) : ∃ S ∈ D, e ∈ S := (decomp_mem hD).mp he

lemma decomp_unique {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} {S T : Finset (Sym2 V)} (hS : S ∈ D) (hT : T ∈ D) (heS : e ∈ S) (heT : e ∈ T) :
    S = T := by
  by_contra h
  exact Finset.disjoint_left.mp (hD.2.1 S hS T hT h) heS heT


/-- a cycle containing a triangle is that triangle -/
lemma cyc_triangle {S : Finset (Sym2 V)} (hS : IsCyc S) {a b c : V} (hab : s(a, b) ∈ S)
    (hbc : s(b, c) ∈ S) (hca : s(c, a) ∈ S) {e : Sym2 V} (he : e ∈ S) :
    e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) := by
  have hab' : a ≠ b := cyc_ne_of_mem hS hab
  have hbc' : b ≠ c := cyc_ne_of_mem hS hbc
  have hca' : c ≠ a := cyc_ne_of_mem hS hca
  obtain ⟨p, hp, habp, hpe⟩ := cyc_open hS hab
  have hmem : ∀ f, f ∈ S → f ≠ s(a, b) → f ∈ p.edges := by
    intro f hf hne
    rw [← List.mem_toFinset, hpe]; exact Finset.mem_erase.mpr ⟨hne, hf⟩
  have hbcp := hmem _ hbc (by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab' h1.symm
    · exact hca' h2)
  have hcap := hmem _ hca (by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca' h1
    · exact hbc' h1.symm)
  cases p with
  | nil => exact absurd rfl hab'
  | cons h q =>
    rename_i z
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hz : c = z := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hbcp
      rcases hbcp with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
        · exact h2
        · exact (hbc' h3.symm).elim
      · exact (hp.2 (q.fst_mem_support_of_mem_edges h1)).elim
    subst hz
    have hcaq : s(c, a) ∈ q.edges := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hcap
      rcases hcap with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩
        · exact (hbc' h2.symm).elim
        · exact (hab' h2).elim
      · exact h1
    have hq := hp.1
    cases q with
    | nil => exact absurd rfl hca'
    | cons h' r =>
      rename_i z'
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      have hz' : a = z' := by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hcaq
        rcases hcaq with h1 | h1
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
          · exact h2
          · exact (hca' h3.symm).elim
        · exact (hq.2 (r.fst_mem_support_of_mem_edges h1)).elim
      subst hz'
      have hr : r = SimpleGraph.Walk.nil := SimpleGraph.Walk.isPath_iff_eq_nil.mp hq.1
      subst hr
      by_cases h0 : e = s(a, b)
      · exact Or.inl h0
      · have : e ∈ S.erase s(a, b) := Finset.mem_erase.mpr ⟨h0, he⟩
        rw [← hpe] at this
        simp at this
        rcases this with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)


/-- split off the pair vx, vy at v, replacing it by xy -/
def SO (E : Finset (Sym2 V)) (v x y : V) : Finset (Sym2 V) :=
  insert s(x, y) ((E.erase s(v, x)).erase s(v, y))

lemma mem_SO {E : Finset (Sym2 V)} {v x y : V} {e : Sym2 V} :
    e ∈ SO E v x y ↔ e = s(x, y) ∨ (e ≠ s(v, y) ∧ e ≠ s(v, x) ∧ e ∈ E) := by
  simp [SO]

/-- lift through the split-off when v carries no edge of the smaller set -/
lemma lift_SO_iso {E : Finset (Sym2 V)} {v x y : V} (hvx : s(v, x) ∈ E) (hvy : s(v, y) ∈ E)
    (hxyE : s(x, y) ∉ E) (hvxne : v ≠ x) (hvyne : v ≠ y)
    (hiso : ∀ e ∈ SO E v x y, v ∉ e)
    {D' : Finset (Finset (Sym2 V))} (hD' : IsDecomp D' (SO E v x y)) :
    ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hxyE' : s(x, y) ∈ SO E v x y := by simp [SO]
  obtain ⟨S0, hS0, hxyS0⟩ := decomp_exists_mem hD' hxyE'
  have hS0E := decomp_subset hD' hS0
  have hvS0 : ∀ e ∈ S0, v ∉ e := fun e he => hiso e (hS0E he)
  have hS0' := cyc_subdivide (hD'.1 S0 hS0) hxyS0 hvS0
  set T := insert s(x, v) (insert s(v, y) (S0.erase s(x, y))) with hT
  have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
  have hdisj : Disjoint (SO E v x y \ ({S0} : Finset (Finset (Sym2 V))).sup id) T := by
    rw [Finset.disjoint_left]
    intro e he heT
    simp only [Finset.sup_singleton, id, Finset.mem_sdiff] at he
    rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at heT
    rcases heT with rfl | rfl | ⟨_, h⟩
    · exact hiso _ he.1 (by simp)
    · exact hiso _ he.1 (by simp)
    · exact he.2 h
  obtain ⟨h1, h2⟩ := decomp_replace hD' {S0} (by simpa using hS0) {T} T (decomp_single hS0') hdisj
  refine ⟨D' \ {S0} ∪ {T}, ?_, ?_⟩
  · convert h1 using 1
    ext e
    simp only [Finset.sup_singleton, id, Finset.mem_union, Finset.mem_sdiff, hT,
      Finset.mem_insert, Finset.mem_erase, mem_SO]
    constructor
    · intro he
      by_cases h1 : e = s(v, x)
      · right; left; rw [h1, hxv]
      by_cases h2 : e = s(v, y)
      · right; right; left; exact h2
      by_cases h3 : e ∈ S0
      · right; right; right; exact ⟨fun h => hxyE (h ▸ he), h3⟩
      · left; exact ⟨Or.inr ⟨h2, h1, he⟩, h3⟩
    · rintro (⟨h | ⟨_, _, h⟩, hn⟩ | h | h | ⟨hne, h⟩)
      · exact absurd (h ▸ hxyS0) hn
      · exact h
      · rw [h, hxv]; exact hvx
      · rw [h]; exact hvy
      · rcases (mem_SO.mp (hS0E h)) with h' | ⟨_, _, h'⟩
        · exact absurd h' hne
        · exact h'
  · have := Finset.card_pos.mpr ⟨S0, hS0⟩
    rw [h2]; simp; omega


lemma decomp_pair {A B : Finset (Sym2 V)} (hA : IsCyc A) (hB : IsCyc B) (hAB : Disjoint A B) :
    IsDecomp {A, B} (A ∪ B) ∧ ({A, B} : Finset (Finset (Sym2 V))).card = 2 := by
  have hne : A ≠ B := by
    intro h; subst h
    obtain ⟨e, he⟩ := cyc_nonempty hA
    exact Finset.disjoint_left.mp hAB he he
  obtain ⟨h1, h2⟩ := decomp_union (decomp_single hA) (decomp_single hB) hAB
  have : ({A} : Finset (Finset (Sym2 V))) ∪ {B} = {A, B} := by ext; simp
  rw [this] at h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- lift through the split-off, Granville-Moisiadis swap case -/
lemma lift_SO_swap {E : Finset (Sym2 V)} {v x y x1 x2 : V} (hvx : s(v, x) ∈ E)
    (hvy : s(v, y) ∈ E) (hxyE : s(x, y) ∉ E) (hvxne : v ≠ x) (hvyne : v ≠ y)
    (hx1 : v ≠ x1) (hx2 : v ≠ x2) (hx12 : x1 ≠ x2) (hx12E : s(x1, x2) ∈ E)
    (hxx1 : x ≠ x1) (hxx2 : x ≠ x2) (hyx1 : y ≠ x1) (hyx2 : y ≠ x2)
    (hv1 : s(v, x1) ∈ E) (hv2 : s(v, x2) ∈ E)
    (hvE : ∀ e ∈ SO E v x y, v ∈ e → e = s(v, x1) ∨ e = s(v, x2))
    {D' : Finset (Finset (Sym2 V))} (hD' : IsDecomp D' (SO E v x y)) :
    ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hxyE' : s(x, y) ∈ SO E v x y := by simp [SO]
  have hne_vx1 : s(v, x1) ≠ s(v, x) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxx1 h.symm
    · exact hvxne h
  have hne_vx2 : s(v, x2) ≠ s(v, x) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxx2 h.symm
    · exact hvxne h
  have hne_vy1 : s(v, x1) ≠ s(v, y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyx1 h.symm
    · exact hvyne h
  have hne_vy2 : s(v, x2) ≠ s(v, y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyx2 h.symm
    · exact hvyne h
  have hv1' : s(v, x1) ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hne_vy1, hne_vx1, hv1⟩)
  have hv2' : s(v, x2) ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hne_vy2, hne_vx2, hv2⟩)
  have hx12ne_xy : s(x1, x2) ≠ s(x, y) := fun h => hxyE (h ▸ hx12E)
  have hx12' : s(x1, x2) ∈ SO E v x y := by
    refine mem_SO.mpr (Or.inr ⟨?_, ?_, hx12E⟩)
    · intro h; have : v ∈ s(x1, x2) := h ▸ Sym2.mem_mk_left v y
      rw [Sym2.mem_iff] at this; rcases this with h | h
      · exact hx1 h
      · exact hx2 h
    · intro h; have : v ∈ s(x1, x2) := h ▸ Sym2.mem_mk_left v x
      rw [Sym2.mem_iff] at this; rcases this with h | h
      · exact hx1 h
      · exact hx2 h
  obtain ⟨S0, hS0, hxyS0⟩ := decomp_exists_mem hD' hxyE'
  have hS0E := decomp_subset hD' hS0
  have hS0c := hD'.1 S0 hS0
  by_cases hvS0 : ∀ e ∈ S0, v ∉ e
  · -- same as the isolated case
    have hS0' := cyc_subdivide hS0c hxyS0 hvS0
    set T := insert s(x, v) (insert s(v, y) (S0.erase s(x, y))) with hT
    have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
    have hxvSO : s(x, v) ∉ SO E v x y := by
      rw [hxv]; intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vx1 h'.symm
      · exact hne_vx2 h'.symm
    have hvySO : s(v, y) ∉ SO E v x y := by
      intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vy1 h'.symm
      · exact hne_vy2 h'.symm
    have hdisj : Disjoint (SO E v x y \ ({S0} : Finset (Finset (Sym2 V))).sup id) T := by
      rw [Finset.disjoint_left]
      intro e he heT
      simp only [Finset.sup_singleton, id, Finset.mem_sdiff] at he
      rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at heT
      rcases heT with rfl | rfl | ⟨_, h⟩
      · exact hxvSO he.1
      · exact hvySO he.1
      · exact he.2 h
    obtain ⟨h1, h2⟩ := decomp_replace hD' {S0} (by simpa using hS0) {T} T (decomp_single hS0') hdisj
    refine ⟨D' \ {S0} ∪ {T}, ?_, ?_⟩
    · convert h1 using 1
      ext e
      simp only [Finset.sup_singleton, id, Finset.mem_union, Finset.mem_sdiff, hT,
        Finset.mem_insert, Finset.mem_erase, mem_SO]
      constructor
      · intro he
        by_cases h1 : e = s(v, x)
        · right; left; rw [h1, hxv]
        by_cases h2 : e = s(v, y)
        · right; right; left; exact h2
        by_cases h3 : e ∈ S0
        · right; right; right; exact ⟨fun h => hxyE (h ▸ he), h3⟩
        · left; exact ⟨Or.inr ⟨h2, h1, he⟩, h3⟩
      · rintro (⟨h | ⟨_, _, h⟩, hn⟩ | h | h | ⟨hne, h⟩)
        · exact absurd (h ▸ hxyS0) hn
        · exact h
        · rw [h, hxv]; exact hvx
        · rw [h]; exact hvy
        · rcases (mem_SO.mp (hS0E h)) with h' | ⟨_, _, h'⟩
          · exact absurd h' hne
          · exact h'
    · have := Finset.card_pos.mpr ⟨S0, hS0⟩
      rw [h2]; simp; omega
  · push Not at hvS0
    obtain ⟨e0, he0S0, hve0⟩ := hvS0
    -- v has both SO-edges in S0
    have hsub : nbrs S0 v ⊆ {x1, x2} := by
      intro w hw
      rw [mem_nbrs] at hw
      rcases hvE _ (hS0E hw) (Sym2.mem_mk_left _ _) with h | h
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · simp [h]
        · exact absurd h hx1
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · simp [h]
        · exact absurd h hx2
    have hnz : (nbrs S0 v).Nonempty := by
      rcases hvE _ (hS0E he0S0) hve0 with h | h
      · exact ⟨x1, by rw [mem_nbrs]; exact h ▸ he0S0⟩
      · exact ⟨x2, by rw [mem_nbrs]; exact h ▸ he0S0⟩
    have hcard : (nbrs S0 v).card = 2 := by
      rcases cyc_deg hS0c v with h | h
      · exact absurd (Finset.card_pos.mpr hnz) (by omega)
      · exact h
    have heq : nbrs S0 v = {x1, x2} := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard, Finset.card_pair hx12]
    have hv1S0 : s(v, x1) ∈ S0 := by
      have : x1 ∈ nbrs S0 v := by rw [heq]; simp
      simpa using this
    have hv2S0 : s(v, x2) ∈ S0 := by
      have : x2 ∈ nbrs S0 v := by rw [heq]; simp
      simpa using this
    have hv1S0' : s(x1, v) ∈ S0 := by rw [Sym2.eq_swap]; exact hv1S0
    obtain ⟨C2, hC2, hx12C2⟩ := decomp_exists_mem hD' hx12'
    have hC2E := decomp_subset hD' hC2
    have hC2c := hD'.1 C2 hC2
    have hC2ne : C2 ≠ S0 := by
      intro h
      rw [h] at hx12C2
      rcases cyc_triangle hS0c hv1S0 hx12C2 (by rw [Sym2.eq_swap]; exact hv2S0) hxyS0 with
        h' | h' | h'
      · have : v ∈ s(x, y) := h' ▸ Sym2.mem_mk_left v x1
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
      · exact hx12ne_xy h'.symm
      · have : v ∈ s(x, y) := h' ▸ Sym2.mem_mk_right x2 v
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
    have hdisj02 : Disjoint S0 C2 := hD'.2.1 S0 hS0 C2 hC2 hC2ne.symm
    have hx12S0 : s(x1, x2) ∉ S0 := fun h => Finset.disjoint_left.mp hdisj02 h hx12C2
    -- contract S0 at x1 - v - x2
    obtain ⟨hK, hvK⟩ := cyc_contract hS0c (x := x1) (w := v) (y := x2)
      (by rw [Sym2.eq_swap]; exact hv1S0) hv2S0 hx12 hx12S0
    set K := insert s(x1, x2) ((S0.erase s(x1, v)).erase s(v, x2)) with hKdef
    have hxyK : s(x, y) ∈ K := by
      rw [hKdef, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
      right
      refine ⟨?_, ?_, hxyS0⟩
      · intro h; have : v ∈ s(x, y) := h ▸ Sym2.mem_mk_left v x2
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
      · intro h; have : v ∈ s(x, y) := h ▸ Sym2.mem_mk_right x1 v
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
    have hK' := cyc_subdivide hK hxyK hvK
    set K' := insert s(x, v) (insert s(v, y) (K.erase s(x, y))) with hK'def
    have hvC2 : ∀ e ∈ C2, v ∉ e := by
      intro e he hve
      rcases hvE _ (hC2E he) hve with h | h
      · exact Finset.disjoint_left.mp hdisj02 hv1S0 (h ▸ he)
      · exact Finset.disjoint_left.mp hdisj02 hv2S0 (h ▸ he)
    have hC3 := cyc_subdivide hC2c hx12C2 hvC2
    set C3 := insert s(x1, v) (insert s(v, x2) (C2.erase s(x1, x2))) with hC3def
    have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
    have hx1v : s(x1, v) = s(v, x1) := Sym2.eq_swap
    have hxvSO : s(x, v) ∉ SO E v x y := by
      rw [hxv]; intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vx1 h'.symm
      · exact hne_vx2 h'.symm
    have hvySO : s(v, y) ∉ SO E v x y := by
      intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vy1 h'.symm
      · exact hne_vy2 h'.symm
    have hxv_ne1 : s(x, v) ≠ s(x1, v) := by
      rw [hxv, hx1v]; exact hne_vx1.symm
    have hxv_ne2 : s(x, v) ≠ s(v, x2) := by
      rw [hxv]; exact hne_vx2.symm
    have hvy_ne1 : s(v, y) ≠ s(x1, v) := by
      rw [hx1v]; exact hne_vy1.symm
    have hvy_ne2 : s(v, y) ≠ s(v, x2) := hne_vy2.symm
    have hdKC : Disjoint K' C3 := by
      rw [Finset.disjoint_left]
      intro e heK heC
      rw [hK'def, hKdef] at heK
      rw [hC3def] at heC
      simp only [Finset.mem_insert, Finset.mem_erase] at heK heC
      rcases heC with rfl | rfl | ⟨hne3, he3⟩
      · rcases heK with h | h | ⟨_, h | ⟨_, h1, _⟩⟩
        · exact hxv_ne1 h.symm
        · exact hvy_ne1 h.symm
        · have h' : v = x2 ∨ (x1 = x2 ∧ v = x1) := by simpa using h
          rcases h' with h' | ⟨_, h'⟩
          · exact hx2 h'
          · exact hx1 h'
        · exact h1 rfl
      · rcases heK with h | h | ⟨_, h | ⟨h1, _, _⟩⟩
        · exact hxv_ne2 h.symm
        · exact hvy_ne2 h.symm
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h4, _⟩ | ⟨h4, _⟩
          · exact hx1 h4
          · exact hx2 h4
        · exact h1 rfl
      · rcases heK with rfl | rfl | ⟨_, h | ⟨_, _, h⟩⟩
        · exact hxvSO (hC2E he3)
        · exact hvySO (hC2E he3)
        · exact hne3 h
        · exact Finset.disjoint_left.mp hdisj02 h he3
    obtain ⟨hB, hBc⟩ := decomp_pair hK' hC3 hdKC
    have hA : ({S0, C2} : Finset (Finset (Sym2 V))) ⊆ D' := by
      intro T hT; simp at hT; rcases hT with rfl | rfl
      · exact hS0
      · exact hC2
    have hAc : ({S0, C2} : Finset (Finset (Sym2 V))).card = 2 := Finset.card_pair hC2ne.symm
    have hsupA : ({S0, C2} : Finset (Finset (Sym2 V))).sup id = S0 ∪ C2 := by simp
    have hdisj : Disjoint (SO E v x y \ ({S0, C2} : Finset (Finset (Sym2 V))).sup id) (K' ∪ C3) := by
      rw [hsupA, Finset.disjoint_left]
      intro e he heF
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at he
      rw [Finset.mem_union, hK'def, hKdef, hC3def] at heF
      simp only [Finset.mem_insert, Finset.mem_erase] at heF
      rcases heF with (rfl | rfl | ⟨_, rfl | ⟨_, _, h⟩⟩) | (rfl | rfl | ⟨_, h⟩)
      · exact hxvSO he.1
      · exact hvySO he.1
      · exact he.2.2 hx12C2
      · exact he.2.1 h
      · exact he.2.1 hv1S0' |>.elim
      · exact he.2.1 hv2S0
      · exact he.2.2 h
    obtain ⟨h1, h2⟩ := decomp_replace hD' {S0, C2} hA {K', C3} (K' ∪ C3) hB hdisj
    refine ⟨D' \ {S0, C2} ∪ {K', C3}, ?_, ?_⟩
    · convert h1 using 1
      rw [hsupA]
      ext e
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, hK'def, hKdef, hC3def]
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro he
        by_cases ha : e = s(v, x)
        · right; left; left; rw [ha, hxv]
        by_cases hb : e = s(v, y)
        · right; left; right; left; exact hb
        have heSO : e ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hb, ha, he⟩)
        have hexy : e ≠ s(x, y) := fun h => hxyE (h ▸ he)
        by_cases hc : e ∈ S0
        · by_cases hd : e = s(x1, v)
          · right; right; left; exact hd
          by_cases hf : e = s(v, x2)
          · right; right; right; left; exact hf
          · right; left; right; right; exact ⟨hexy, Or.inr ⟨hf, hd, hc⟩⟩
        by_cases hg : e ∈ C2
        · by_cases hh : e = s(x1, x2)
          · right; left; right; right; exact ⟨hexy, Or.inl hh⟩
          · right; right; right; right; exact ⟨hh, hg⟩
        · left; exact ⟨heSO, fun h => h.elim hc hg⟩
      · have hSOE : ∀ f, f ∈ SO E v x y → f ≠ s(x, y) → f ∈ E := by
          intro f hf hne
          rcases mem_SO.mp hf with h | ⟨_, _, h⟩
          · exact absurd h hne
          · exact h
        have hxyC2 : s(x, y) ∉ C2 := fun h => Finset.disjoint_left.mp hdisj02 hxyS0 h
        rintro (⟨heSO, hn⟩ | (h | h | ⟨hne, h | ⟨_, _, h⟩⟩) | (h | h | ⟨_, h⟩))
        · exact hSOE e heSO (fun h => hn (Or.inl (h ▸ hxyS0)))
        · rw [h, hxv]; exact hvx
        · rw [h]; exact hvy
        · rw [h]; exact hx12E
        · exact hSOE e (hS0E h) hne
        · rw [h, hx1v]; exact hv1
        · rw [h]; exact hv2
        · exact hSOE e (hC2E h) (fun h' => hxyC2 (h' ▸ h))
    · rw [h2, hAc, hBc]
      have : 2 ≤ D'.card := hAc ▸ Finset.card_le_card hA
      omega


/-! ## degrees, support, goodness -/

lemma nbrs_SO_other {E : Finset (Sym2 V)} {v x y w : V} (hwv : w ≠ v) (hwx : w ≠ x) (hwy : w ≠ y) :
    nbrs (SO E v x y) w = nbrs E w := by
  ext t; simp only [mem_nbrs, mem_SO]; grind

lemma nbrs_SO_left {E : Finset (Sym2 V)} {v x y : V} (hxv : x ≠ v) (hxy : x ≠ y) :
    nbrs (SO E v x y) x = insert y ((nbrs E x).erase v) := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_insert, Finset.mem_erase]; grind

lemma nbrs_SO_right {E : Finset (Sym2 V)} {v x y : V} (hyv : y ≠ v) (hxy : x ≠ y) :
    nbrs (SO E v x y) y = insert x ((nbrs E y).erase v) := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_insert, Finset.mem_erase]; grind

lemma nbrs_SO_self {E : Finset (Sym2 V)} {v x y : V} (hxv : x ≠ v) (hyv : y ≠ v) :
    nbrs (SO E v x y) v = ((nbrs E v).erase x).erase y := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_erase]; grind

lemma nbrs_sdiff {E C : Finset (Sym2 V)} (w : V) : nbrs (E \ C) w = nbrs E w \ nbrs C w := by
  ext t; simp

lemma nbrs_mono {E C : Finset (Sym2 V)} (h : C ⊆ E) (w : V) : nbrs C w ⊆ nbrs E w := by
  intro t; simp only [mem_nbrs]; exact fun ht => h ht

def Good (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧
    ∀ v, (nbrs E v).card = 0 ∨ (nbrs E v).card = 2 ∨ (nbrs E v).card = 4

def supp (E : Finset (Sym2 V)) : Finset V := univ.filter (fun v => (nbrs E v).Nonempty)

@[simp] lemma mem_supp {E : Finset (Sym2 V)} {v : V} : v ∈ supp E ↔ (nbrs E v).Nonempty := by
  simp [supp]

def nv (E : Finset (Sym2 V)) : ℕ := (supp E).card

def Claim (E : Finset (Sym2 V)) : Prop := ∃ D, IsDecomp D E ∧ 2 * D.card + 1 ≤ nv E

def IHfor (E : Finset (Sym2 V)) : Prop :=
  ∀ E' : Finset (Sym2 V), E'.card < E.card → Good E' → E'.Nonempty → Claim E'

lemma not_mem_nbrs_self {E : Finset (Sym2 V)} (hE : Good E) (v : V) : v ∉ nbrs E v := by
  intro h; rw [mem_nbrs] at h; exact hE.1 _ h (Sym2.mk_isDiag_iff.mpr rfl)

lemma good_SO {E : Finset (Sym2 V)} (hE : Good E) {v x y : V} (hvx : s(v, x) ∈ E)
    (hvy : s(v, y) ∈ E) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) :
    Good (SO E v x y) ∧ (SO E v x y).card + 1 = E.card ∧ supp (SO E v x y) ⊆ supp E := by
  have hxv : x ≠ v := fun h => hE.1 _ hvx (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hyv : y ≠ v := fun h => hE.1 _ hvy (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hvxE : v ∈ nbrs E x := by rw [mem_nbrs, Sym2.eq_swap]; exact hvx
  have hvyE : v ∈ nbrs E y := by rw [mem_nbrs, Sym2.eq_swap]; exact hvy
  have hyx : y ∉ nbrs E x := by rw [mem_nbrs]; exact hxyE
  have hxy' : x ∉ nbrs E y := by rw [mem_nbrs, Sym2.eq_swap]; exact hxyE
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_SO.mp he with rfl | ⟨_, _, h⟩
    · simpa using hxy
    · exact hE.1 e h
  · intro w
    by_cases hwv : w = v
    · subst hwv
      rw [nbrs_SO_self hxv hyv]
      have hx : x ∈ nbrs E w := by simpa using hvx
      have hy : y ∈ (nbrs E w).erase x := by simp [hxy.symm, hvy]
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
      have h2 : 2 ≤ (nbrs E w).card := by
        have : ({x, y} : Finset V) ⊆ nbrs E w := by
          intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact hx
          · simpa using hvy
        simpa [Finset.card_pair hxy] using Finset.card_le_card this
      rcases hE.2 w with h | h | h <;> omega
    by_cases hwx : w = x
    · subst hwx
      rw [nbrs_SO_left hxv hxy, Finset.card_insert_of_notMem (by simp [hyx]),
        Finset.card_erase_of_mem hvxE]
      have := Finset.card_pos.mpr ⟨v, hvxE⟩
      rcases hE.2 w with h | h | h <;> omega
    by_cases hwy : w = y
    · subst hwy
      rw [nbrs_SO_right hyv hxy, Finset.card_insert_of_notMem (by simp [hxy']),
        Finset.card_erase_of_mem hvyE]
      have := Finset.card_pos.mpr ⟨v, hvyE⟩
      rcases hE.2 w with h | h | h <;> omega
    rw [nbrs_SO_other hwv hwx hwy]; exact hE.2 w
  · have hne : s(v, y) ≠ s(v, x) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hxy h.symm
      · exact hxv h.symm |>.elim
    have h1 : s(v, y) ∈ E.erase s(v, x) := Finset.mem_erase.mpr ⟨hne, hvy⟩
    have h2 : s(x, y) ∉ (E.erase s(v, x)).erase s(v, y) := by
      intro h; exact hxyE (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [SO, Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem hvx]
    have : 2 ≤ E.card := by
      have : ({s(v, x), s(v, y)} : Finset (Sym2 V)) ⊆ E := by
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · exact hvx
        · exact hvy
      have := Finset.card_le_card this
      rwa [Finset.card_pair hne.symm] at this
    omega
  · intro w hw
    rw [mem_supp] at hw ⊢
    by_cases hwv : w = v
    · subst hwv; rw [nbrs_SO_self hxv hyv] at hw
      obtain ⟨t, ht⟩ := hw; exact ⟨t, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)⟩
    by_cases hwx : w = x
    · subst hwx; exact ⟨v, hvxE⟩
    by_cases hwy : w = y
    · subst hwy; exact ⟨v, hvyE⟩
    rwa [nbrs_SO_other hwv hwx hwy] at hw

lemma good_sdiff {E C : Finset (Sym2 V)} (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C) :
    Good (E \ C) ∧ supp (E \ C) ⊆ supp E := by
  refine ⟨⟨fun e he => hE.1 e (Finset.mem_sdiff.mp he).1, ?_⟩, ?_⟩
  · intro w
    rw [nbrs_sdiff, Finset.card_sdiff_of_subset (nbrs_mono hCE w)]
    have hle := Finset.card_le_card (nbrs_mono hCE w)
    rcases hE.2 w with h | h | h <;> rcases cyc_deg hC w with h' | h' <;> omega
  · intro w hw
    rw [mem_supp] at hw ⊢
    obtain ⟨t, ht⟩ := hw
    rw [nbrs_sdiff] at ht
    exact ⟨t, (Finset.mem_sdiff.mp ht).1⟩

lemma isolated_iff {E : Finset (Sym2 V)} {v : V} : nbrs E v = ∅ ↔ ∀ e ∈ E, v ∉ e := by
  constructor
  · intro h e he hve
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have : t ∈ nbrs E v := by simpa using he
    rw [h] at this; simp at this
  · intro h
    ext t; simp only [mem_nbrs, Finset.notMem_empty, iff_false]
    intro ht; exact h _ ht (Sym2.mem_mk_left _ _)


lemma card_add_two_le {S T : Finset V} {a b : V} (hST : S ⊆ T) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    (haT : a ∈ T) (hbT : b ∈ T) : S.card + 2 ≤ T.card := by
  have h1 : S ⊆ (T.erase a).erase b := by
    intro t ht
    refine Finset.mem_erase.mpr ⟨fun h => hb (h ▸ ht), Finset.mem_erase.mpr ⟨fun h => ha (h ▸ ht), hST ht⟩⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbT⟩), Finset.card_erase_of_mem haT] at h2
  have : 2 ≤ T.card := by
    have : ({a, b} : Finset V) ⊆ T := by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact haT
      · exact hbT
    simpa [Finset.card_pair hab] using Finset.card_le_card this
  omega

lemma decomp_add_cycle {E C : Finset (Sym2 V)} {D0 : Finset (Finset (Sym2 V))}
    (hD0 : IsDecomp D0 (E \ C)) (hCE : C ⊆ E) (hC : IsCyc C) :
    IsDecomp (D0 ∪ {C}) E ∧ (D0 ∪ {C}).card = D0.card + 1 := by
  obtain ⟨h1, h2⟩ := decomp_union hD0 (decomp_single hC) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hCE] at h1
  exact ⟨h1, by simpa using h2⟩

lemma claim_R1 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) : Claim E := by
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hvx hvy hxy hxyE
  obtain ⟨D', hD', hb⟩ := IH _ (by omega) hG' ⟨s(x, y), by simp [SO]⟩
  have hiso : ∀ e ∈ SO E v x y, v ∉ e := by
    rw [← isolated_iff, nbrs_SO_self (Ne.symm hvxne) (Ne.symm hvyne), hv]
    ext t; simp; grind
  obtain ⟨D, hD, hc⟩ := lift_SO_iso hvx hvy hxyE hvxne hvyne hiso hD'
  refine ⟨D, hD, ?_⟩
  have := Finset.card_le_card hsupp
  unfold nv at hb ⊢
  omega

lemma claim_R2 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u x1 x2 x3 x4 : V}
    (hu : nbrs E u = {x1, x2, x3, x4}) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (he12 : s(x1, x2) ∈ E) (he34 : s(x3, x4) ∉ E) : Claim E := by
  have hmem : ∀ t, t ∈ ({x1, x2, x3, x4} : Finset V) → s(u, t) ∈ E := by
    intro t ht; rw [← mem_nbrs, hu]; exact ht
  have hu1 := hmem x1 (by simp)
  have hu2 := hmem x2 (by simp)
  have hu3 := hmem x3 (by simp)
  have hu4 := hmem x4 (by simp)
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hux1 : u ≠ x1 := fun h => huu (by simp [h])
  have hux2 : u ≠ x2 := fun h => huu (by simp [h])
  have hux3 : u ≠ x3 := fun h => huu (by simp [h])
  have hux4 : u ≠ x4 := fun h => huu (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hu3 hu4 h34 he34
  obtain ⟨D', hD', hb⟩ := IH _ (by omega) hG' ⟨s(x3, x4), by simp [SO]⟩
  have hvE : ∀ e ∈ SO E u x3 x4, u ∈ e → e = s(u, x1) ∨ e = s(u, x2) := by
    intro e he hue
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hue
    have ht : t ∈ nbrs (SO E u x3 x4) u := by simpa using he
    rw [nbrs_SO_self (Ne.symm hux3) (Ne.symm hux4), hu] at ht
    simp at ht
    rcases ht with ⟨_, _, h⟩
    rcases h with rfl | rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · grind
    · grind
  obtain ⟨D, hD, hc⟩ := lift_SO_swap hu3 hu4 he34 hux3 hux4 hux1 hux2 h12 he12
    (Ne.symm h13) (Ne.symm h23) (Ne.symm h14) (Ne.symm h24) hu1 hu2 hvE hD'
  refine ⟨D, hD, ?_⟩
  have := Finset.card_le_card hsupp
  unfold nv at hb ⊢
  omega

/-- remove a cycle that leaves two vertices isolated -/
lemma claim_cyc0 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {w1 w2 : V} (hw : w1 ≠ w2) (hw1 : w1 ∈ supp E) (hw2 : w2 ∈ supp E)
    (hi1 : nbrs (E \ C) w1 = ∅) (hi2 : nbrs (E \ C) w2 = ∅)
    (hempty : E \ C = ∅ → 3 ≤ nv E) : Claim E := by
  by_cases h0 : E \ C = ∅
  · have hEC : E = C := by
      apply le_antisymm _ hCE
      intro e he; by_contra h; have : e ∈ E \ C := Finset.mem_sdiff.mpr ⟨he, h⟩
      rw [h0] at this; simp at this
    refine ⟨{C}, by rw [hEC]; exact decomp_single hC, ?_⟩
    have := hempty h0; simp; omega
  · obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
    have hlt : (E \ C).card < E.card := by
      obtain ⟨e, he⟩ := cyc_nonempty hC
      exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
    obtain ⟨D0, hD0, hb⟩ := IH _ hlt hG0 (Finset.nonempty_iff_ne_empty.mpr h0)
    obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
    refine ⟨_, hD, ?_⟩
    have : nv (E \ C) + 2 ≤ nv E := by
      apply card_add_two_le hs0 _ _ hw hw1 hw2
      · rw [mem_supp, hi1]; simp
      · rw [mem_supp, hi2]; simp
    omega


/-- one suppression step, packaged -/
lemma suppress {E : Finset (Sym2 V)} (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) :
    Good (SO E v x y) ∧ (SO E v x y).card + 1 = E.card ∧ supp (SO E v x y) ⊆ supp E ∧
      v ∉ supp (SO E v x y) ∧ v ∈ supp E ∧ (SO E v x y).Nonempty ∧
      ∀ D', IsDecomp D' (SO E v x y) → ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hvx hvy hxy hxyE
  have hiso0 : nbrs (SO E v x y) v = ∅ := by
    rw [nbrs_SO_self (Ne.symm hvxne) (Ne.symm hvyne), hv]
    ext t; simp; grind
  have hiso : ∀ e ∈ SO E v x y, v ∉ e := isolated_iff.mp hiso0
  refine ⟨hG', hcard, hsupp, ?_, ?_, ⟨s(x, y), by simp [SO]⟩, ?_⟩
  · rw [mem_supp, hiso0]; simp
  · rw [mem_supp, hv]; simp
  · intro D' hD'
    exact lift_SO_iso hvx hvy hxyE hvxne hvyne hiso hD'

/-- remove a cycle, then suppress two vertices -/
lemma claim_cyc2 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {u y z a r t : V}
    (hu : nbrs (E \ C) u = {y, z}) (hyz : y ≠ z) (hyzE : s(y, z) ∉ E \ C)
    (ha : nbrs (SO (E \ C) u y z) a = {r, t}) (hrt : r ≠ t) (hrtE : s(r, t) ∉ SO (E \ C) u y z)
    (hua : u ≠ a) : Claim E := by
  obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
  obtain ⟨hG1, hc1, hs1, hu1, hu0, _, hl1⟩ := suppress hG0 hu hyz hyzE
  obtain ⟨hG2, hc2, hs2, ha2, ha1, hne2, hl2⟩ := suppress hG1 ha hrt hrtE
  have hc0 : (E \ C).card < E.card := by
    obtain ⟨e, he⟩ := cyc_nonempty hC
    exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
  obtain ⟨D2, hD2, hb⟩ := IH _ (by omega) hG2 hne2
  obtain ⟨D1, hD1, hd1⟩ := hl2 D2 hD2
  obtain ⟨D0, hD0, hd0⟩ := hl1 D1 hD1
  obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
  refine ⟨_, hD, ?_⟩
  have : nv (SO (SO (E \ C) u y z) a r t) + 2 ≤ nv E := by
    apply card_add_two_le (hs2.trans (hs1.trans hs0)) (fun h => hu1 (hs2 h)) ha2 hua
      (hs0 hu0) (hs0 (hs1 ha1))
  omega

/-- remove a cycle that isolates one vertex, then suppress one vertex -/
lemma claim_cyc1 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {u y z w : V}
    (hu : nbrs (E \ C) u = {y, z}) (hyz : y ≠ z) (hyzE : s(y, z) ∉ E \ C)
    (hw : nbrs (E \ C) w = ∅) (hwE : w ∈ supp E) (huw : u ≠ w) : Claim E := by
  obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
  obtain ⟨hG1, hc1, hs1, hu1, hu0, hne1, hl1⟩ := suppress hG0 hu hyz hyzE
  have hc0 : (E \ C).card < E.card := by
    obtain ⟨e, he⟩ := cyc_nonempty hC
    exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
  obtain ⟨D1, hD1, hb⟩ := IH _ (by omega) hG1 hne1
  obtain ⟨D0, hD0, hd0⟩ := hl1 D1 hD1
  obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
  refine ⟨_, hD, ?_⟩
  have : nv (SO (E \ C) u y z) + 2 ≤ nv E := by
    apply card_add_two_le (hs1.trans hs0) hu1 (fun h => by
      have := hs1 h; rw [mem_supp, hw] at this; simp at this) huw (hs0 hu0) hwE
  omega

/-- split into two edge-disjoint parts sharing at most one vertex -/
lemma claim_split {E E1 E2 : Finset (Sym2 V)} (IH : IHfor E) (hE : E = E1 ∪ E2)
    (hdisj : Disjoint E1 E2) (hG1 : Good E1) (hG2 : Good E2) (hn1 : E1.Nonempty) (hn2 : E2.Nonempty)
    (hcount : nv E1 + nv E2 ≤ nv E + 1) : Claim E := by
  have hc1 : E1.card < E.card := by
    rw [hE, Finset.card_union_of_disjoint hdisj]; have := Finset.card_pos.mpr hn2; omega
  have hc2 : E2.card < E.card := by
    rw [hE, Finset.card_union_of_disjoint hdisj]; have := Finset.card_pos.mpr hn1; omega
  obtain ⟨D1, hD1, hb1⟩ := IH _ hc1 hG1 hn1
  obtain ⟨D2, hD2, hb2⟩ := IH _ hc2 hG2 hn2
  obtain ⟨hD, hc⟩ := decomp_union hD1 hD2 hdisj
  refine ⟨_, hE ▸ hD, ?_⟩
  omega


/-- handshake inside a vertex set -/
lemma even_inner {E : Finset (Sym2 V)} (hE : Good E) (L : Finset V) :
    Even (∑ x ∈ L, ((nbrs E x).filter (· ∈ L)).card) := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromRel (fun x t => x ∈ L ∧ t ∈ L ∧ s(x, t) ∈ E)
  have hdeg : ∀ x, H.degree x = if x ∈ L then ((nbrs E x).filter (· ∈ L)).card else 0 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hx
    · congr 1
      ext t
      simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.fromRel_adj, Finset.mem_filter,
        mem_nbrs]
      constructor
      · rintro ⟨_, ⟨_, ht, h⟩ | ⟨ht, _, h⟩⟩
        · exact ⟨h, ht⟩
        · exact ⟨by rw [Sym2.eq_swap]; exact h, ht⟩
      · rintro ⟨h, ht⟩
        refine ⟨?_, Or.inl ⟨hx, ht, h⟩⟩
        rintro rfl; exact hE.1 _ h (Sym2.mk_isDiag_iff.mpr rfl)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.fromRel_adj] at ht
      rcases ht with ⟨_, ⟨h, _⟩ | ⟨_, h, _⟩⟩ <;> exact hx h
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  rw [Finset.sum_ite_mem, Finset.univ_inter] at hsum
  rw [hsum]; exact even_two_mul _

lemma even_card_nbrs {E : Finset (Sym2 V)} (hE : Good E) (v : V) : Even (nbrs E v).card := by
  rcases hE.2 v with h | h | h <;> rw [h] <;> decide

/-- cut along a vertex set closed except for one boundary vertex -/
lemma claim_cut {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (L : Finset V) (s : V)
    (hsL : s ∉ L) (hcl : ∀ x ∈ L, ∀ w, s(x, w) ∈ E → w ∈ L ∨ w = s)
    (hin : ∃ x ∈ L, (nbrs E x).Nonempty) (hout : ∃ e ∈ E, ∀ x ∈ L, x ∉ e) : Claim E := by
  classical
  set E1 := E.filter (fun e => ∃ x ∈ L, x ∈ e) with hE1
  set E2 := E.filter (fun e => ¬ ∃ x ∈ L, x ∈ e) with hE2
  have hU : E = E1 ∪ E2 := (Finset.filter_union_filter_not_eq _ E).symm
  have hD : Disjoint E1 E2 := Finset.disjoint_filter_filter_not _ _ _
  -- edge at w with other end in L forces w in L or w = s
  have hfar : ∀ w t, s(w, t) ∈ E → t ∈ L → w ∈ L ∨ w = s := by
    intro w t h ht; exact hcl t ht w (by rw [Sym2.eq_swap]; exact h)
  have n1L : ∀ w ∈ L, nbrs E1 w = nbrs E w := by
    intro w hw; ext t; simp only [mem_nbrs, hE1, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, w, hw, Sym2.mem_mk_left _ _⟩⟩
  have n2L : ∀ w ∈ L, nbrs E2 w = ∅ := by
    intro w hw; ext t; simp only [mem_nbrs, hE2, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => h.2 ⟨w, hw, Sym2.mem_mk_left _ _⟩
  have n1o : ∀ w, w ∉ L → w ≠ s → nbrs E1 w = ∅ := by
    intro w hw hws; ext t; simp only [mem_nbrs, hE1, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨h, x, hx, hxe⟩
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hw hx
    · rcases hfar w x h hx with h' | h'
      · exact hw h'
      · exact hws h'
  have n2o : ∀ w, w ∉ L → w ≠ s → nbrs E2 w = nbrs E w := by
    intro w hw hws; ext t; simp only [mem_nbrs, hE2, Finset.mem_filter]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro ⟨x, hx, hxe⟩
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hw hx
    · rcases hfar w x h hx with h' | h'
      · exact hw h'
      · exact hws h'
  have n1s : nbrs E1 s = (nbrs E s).filter (· ∈ L) := by
    ext t; simp only [mem_nbrs, hE1, Finset.mem_filter]
    constructor
    · rintro ⟨h, x, hx, hxe⟩
      refine ⟨h, ?_⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact absurd hx hsL
      · exact hx
    · rintro ⟨h, ht⟩; exact ⟨h, t, ht, Sym2.mem_mk_right _ _⟩
  have n2s : nbrs E2 s = (nbrs E s).filter (· ∉ L) := by
    ext t; simp only [mem_nbrs, hE2, Finset.mem_filter]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ht => hn ⟨t, ht, Sym2.mem_mk_right _ _⟩⟩
    · rintro ⟨h, ht⟩
      refine ⟨h, ?_⟩
      rintro ⟨x, hx, hxe⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hsL hx
      · exact ht hx
  -- parity of the number of edges from s into L
  have hpar : Even ((nbrs E s).filter (· ∈ L)).card := by
    have h1 : ∀ x ∈ L, (nbrs E x).card = ((nbrs E x).filter (· ∈ L)).card +
        (if x ∈ nbrs E s then 1 else 0) := by
      intro x hx
      rw [← Finset.card_filter_add_card_filter_not (p := (· ∈ L))]
      congr 1
      split_ifs with hxs
      · rw [Finset.card_eq_one]; refine ⟨s, ?_⟩
        ext t; simp only [Finset.mem_filter, mem_nbrs, Finset.mem_singleton]
        constructor
        · rintro ⟨h, ht⟩
          rcases hcl x hx t h with h' | h'
          · exact absurd h' ht
          · exact h'
        · rintro rfl; exact ⟨by rw [Sym2.eq_swap]; simpa using hxs, hsL⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht
        simp only [Finset.mem_filter, mem_nbrs] at ht
        rcases hcl x hx t ht.1 with h' | rfl
        · exact ht.2 h'
        · exact hxs (by rw [mem_nbrs, Sym2.eq_swap]; exact ht.1)
    have h2 : ∑ x ∈ L, (nbrs E x).card = ∑ x ∈ L, ((nbrs E x).filter (· ∈ L)).card +
        ∑ x ∈ L, (if x ∈ nbrs E s then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl h1
    have h3 : ∑ x ∈ L, (if x ∈ nbrs E s then 1 else 0) = ((nbrs E s).filter (· ∈ L)).card := by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext t; simp [and_comm]
    have h4 : Even (∑ x ∈ L, (nbrs E x).card) :=
      Finset.even_sum _ (fun x _ => even_card_nbrs hE x)
    rw [h2, h3] at h4
    exact (Nat.even_add.mp h4).mp (even_inner hE L)
  have hs4 : (nbrs E s).card ≤ 4 := by rcases hE.2 s with h | h | h <;> omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := nbrs E s) (p := (· ∈ L))
  have hparE := even_card_nbrs hE s
  have hG1 : Good E1 := by
    refine ⟨fun e he => hE.1 e (Finset.mem_filter.mp he).1, fun w => ?_⟩
    by_cases hw : w ∈ L
    · rw [n1L w hw]; exact hE.2 w
    by_cases hws : w = s
    · subst hws; rw [n1s]
      obtain ⟨k, hk⟩ := hpar
      omega
    · rw [n1o w hw hws]; simp
  have hG2 : Good E2 := by
    refine ⟨fun e he => hE.1 e (Finset.mem_filter.mp he).1, fun w => ?_⟩
    by_cases hw : w ∈ L
    · rw [n2L w hw]; simp
    by_cases hws : w = s
    · subst hws; rw [n2s]
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨m, hm⟩ := hparE
      omega
    · rw [n2o w hw hws]; exact hE.2 w
  have hn1 : E1.Nonempty := by
    obtain ⟨x, hx, t, ht⟩ := hin
    exact ⟨s(x, t), Finset.mem_filter.mpr ⟨by simpa using ht, x, hx, Sym2.mem_mk_left _ _⟩⟩
  have hn2 : E2.Nonempty := by
    obtain ⟨e, he, hn⟩ := hout
    exact ⟨e, Finset.mem_filter.mpr ⟨he, fun ⟨x, hx, hxe⟩ => hn x hx hxe⟩⟩
  refine claim_split IH hU hD hG1 hG2 hn1 hn2 ?_
  -- counting
  have hs1 : supp E1 ⊆ supp E := by
    intro w hw; rw [mem_supp] at hw ⊢; obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simp only [mem_nbrs] at ht ⊢; exact (Finset.mem_filter.mp ht).1⟩
  have hs2 : supp E2 ⊆ supp E := by
    intro w hw; rw [mem_supp] at hw ⊢; obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simp only [mem_nbrs] at ht ⊢; exact (Finset.mem_filter.mp ht).1⟩
  have hinter : supp E1 ∩ supp E2 ⊆ {s} := by
    intro w hw
    rw [Finset.mem_inter, mem_supp, mem_supp] at hw
    by_cases hwL : w ∈ L
    · rw [n2L w hwL] at hw; simp at hw
    by_cases hws : w = s
    · simp [hws]
    · rw [n1o w hwL hws] at hw; simp at hw
  have := Finset.card_union_add_card_inter (supp E1) (supp E2)
  have h5 := Finset.card_le_card (Finset.union_subset hs1 hs2)
  have h6 := Finset.card_le_card hinter
  simp at h6
  unfold nv
  omega


/-! ## reachability avoiding a set, and cycles through a path -/

open Classical in
/-- vertices reachable from p by E-walks avoiding X -/
noncomputable def reach (E : Finset (Sym2 V)) (X : Finset V) (p : V) : Finset V :=
  univ.filter (fun q => ∃ W : (⊤ : SimpleGraph V).Walk p q,
    (∀ e ∈ W.edges, e ∈ E) ∧ ∀ z ∈ W.support, z ∉ X)

lemma mem_reach_self {E : Finset (Sym2 V)} {X : Finset V} {p : V} (hp : p ∉ X) :
    p ∈ reach E X p := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨SimpleGraph.Walk.nil, by simp, by simpa using hp⟩

lemma reach_not_mem {E : Finset (Sym2 V)} {X : Finset V} {p q : V} (hq : q ∈ reach E X p) :
    q ∉ X := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨W, _, hW⟩ := hq
  exact hW q W.end_mem_support

lemma reach_closed {E : Finset (Sym2 V)} (hE : Good E) {X : Finset V} {p q w : V}
    (hq : q ∈ reach E X p) (hqw : s(q, w) ∈ E) (hw : w ∉ X) : w ∈ reach E X p := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨W, hWE, hWX⟩ := hq
  have hne : q ≠ w := by
    rintro rfl; exact hE.1 _ hqw (Sym2.mk_isDiag_iff.mpr rfl)
  have hadj : (⊤ : SimpleGraph V).Adj q w := by simpa using hne
  refine ⟨W.concat hadj, ?_, ?_⟩
  · intro e he
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · exact hWE e he
    · exact hqw
  · intro z hz
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hWX z hz
    · exact hw

lemma reach_path {E : Finset (Sym2 V)} {X : Finset V} {p q : V} (hq : q ∈ reach E X p) :
    ∃ P : (⊤ : SimpleGraph V).Walk p q, P.IsPath ∧ (∀ e ∈ P.edges, e ∈ E) ∧
      ∀ z ∈ P.support, z ∉ X := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨W, hWE, hWX⟩ := hq
  refine ⟨W.bypass, W.bypass_isPath, fun e he => hWE e (W.edges_bypass_subset_edges he),
    fun z hz => hWX z (W.support_bypass_subset_support hz)⟩

/-- the cycle a → b → c ⇝ d → a -/
lemma cyc_of_path {a b c d : V} (P : (⊤ : SimpleGraph V).Walk c d) (hP : P.IsPath)
    (ha : a ∉ P.support) (hb : b ∉ P.support) (hab : a ≠ b) :
    IsCyc (insert s(a, b) (insert s(b, c) (insert s(d, a) P.edges.toFinset))) := by
  have hbc : b ≠ c := fun h => hb (h ▸ P.start_mem_support)
  have hda : d ≠ a := fun h => ha (h ▸ P.end_mem_support)
  have hadj1 : (⊤ : SimpleGraph V).Adj b c := by simpa using hbc
  have hadj2 : (⊤ : SimpleGraph V).Adj d a := by simpa using hda
  set Q := SimpleGraph.Walk.cons hadj1 P with hQ
  have hQp : Q.IsPath := by rw [hQ, SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hP, hb⟩
  set R := Q.concat hadj2 with hR
  have haQ : a ∉ Q.support := by
    rw [hQ, SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (h | h)
    · exact hab h
    · exact ha h
  have hRp : R.IsPath := hQp.concat haQ hadj2
  have habR : s(a, b) ∉ R.edges := by
    rw [hR, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton, hQ, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro ((h | h) | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact ha (by rw [h1]; exact P.start_mem_support)
    · exact ha (P.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact hab h1.symm
      · exact hb (by rw [h1]; exact P.end_mem_support)
  have := cyc_close R hRp hab habR
  convert this using 1
  ext e
  simp [hR, hQ, SimpleGraph.Walk.edges_concat]


lemma nbrs_two {E : Finset (Sym2 V)} (hE : Good E) {v x y : V} (hx : s(v, x) ∈ E) (hy : s(v, y) ∈ E)
    (hxy : x ≠ y) (h2 : (nbrs E v).card = 2) : nbrs E v = {x, y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> simpa
  · rw [h2, Finset.card_pair hxy]

/-- the four neighbours of a degree-4 vertex, two of them prescribed -/
lemma nbrs_four {E : Finset (Sym2 V)} {v x y : V} (hx : s(v, x) ∈ E) (hy : s(v, y) ∈ E)
    (hxy : x ≠ y) (h4 : (nbrs E v).card = 4) :
    ∃ x3 x4, x3 ≠ x4 ∧ x3 ≠ x ∧ x3 ≠ y ∧ x4 ≠ x ∧ x4 ≠ y ∧ nbrs E v = {x, y, x3, x4} := by
  have hxm : x ∈ nbrs E v := by simpa using hx
  have hym : y ∈ (nbrs E v).erase x := by simp [hxy.symm, hy]
  have hc : (((nbrs E v).erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hxm, h4]
  obtain ⟨x3, x4, h34, heq⟩ := Finset.card_eq_two.mp hc
  have h3 : x3 ∈ ((nbrs E v).erase x).erase y := by rw [heq]; simp
  have h4' : x4 ∈ ((nbrs E v).erase x).erase y := by rw [heq]; simp
  simp only [Finset.mem_erase] at h3 h4'
  refine ⟨x3, x4, h34, h3.2.1, h3.1, h4'.2.1, h4'.1, ?_⟩
  ext t
  constructor
  · intro ht
    by_cases htx : t = x
    · simp [htx]
    by_cases hty : t = y
    · simp [hty]
    have : t ∈ ((nbrs E v).erase x).erase y := by simp [htx, hty, ht]
    rw [heq] at this; simp at this; simp; tauto
  · intro ht; simp at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hxm
    · simpa using hy
    · exact h3.2.2
    · exact h4'.2.2

lemma mem_cyc_of_path {a b c d : V} {P : (⊤ : SimpleGraph V).Walk c d} {e : Sym2 V} :
    e ∈ (insert s(a, b) (insert s(b, c) (insert s(d, a) P.edges.toFinset))) ↔
      e = s(a, b) ∨ e = s(b, c) ∨ e = s(d, a) ∨ e ∈ P.edges := by
  simp

lemma not_mem_edge_of_not_support {c d z : V} {P : (⊤ : SimpleGraph V).Walk c d}
    (hz : z ∉ P.support) : ∀ e ∈ P.edges, z ∉ e := by
  intro e he hze
  exact hz ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges).mpr (Or.inr ⟨e, he, hze⟩))

/-! ## the case of a degree-2 vertex -/

lemma claim_deg2 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) : Claim E := by
  by_cases hxyE : s(x, y) ∈ E
  swap
  · exact claim_R1 IH hE hv hxy hxyE
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  have hxv : s(x, v) ∈ E := by rw [Sym2.eq_swap]; exact hvx
  have hyv : s(y, v) ∈ E := by rw [Sym2.eq_swap]; exact hvy
  have hvs : v ∈ supp E := by rw [mem_supp, hv]; simp
  have hxs : x ∈ supp E := by rw [mem_supp]; exact ⟨v, by simpa using hxv⟩
  have hys : y ∈ supp E := by rw [mem_supp]; exact ⟨v, by simpa using hyv⟩
  by_cases hx2 : (nbrs E x).card = 2
  · -- triangle with two degree-2 vertices
    have hnx : nbrs E x = {v, y} := nbrs_two hE hxv hxyE hvyne hx2
    have hT := cyc_of_path (SimpleGraph.Walk.nil : (⊤ : SimpleGraph V).Walk y y)
      SimpleGraph.Walk.IsPath.nil (a := v) (b := x) (by simpa using hvyne) (by simpa using hxy) hvxne
    set T := insert s(v, x) (insert s(x, y) (insert s(y, v)
      (SimpleGraph.Walk.nil : (⊤ : SimpleGraph V).Walk y y).edges.toFinset)) with hTdef
    have hTE : T ⊆ E := by
      intro e he; rw [hTdef, mem_cyc_of_path] at he
      rcases he with rfl | rfl | rfl | he
      · exact hvx
      · exact hxyE
      · exact hyv
      · simp at he
    refine claim_cyc0 IH hE hTE hT hvxne hvs hxs ?_ ?_ ?_
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hv]
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [hTdef, Sym2.eq_swap]
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hnx]
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [hTdef, Sym2.eq_swap]
    · intro _
      have : ({v, x, y} : Finset V) ⊆ supp E := by
        intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> assumption
      have h3 := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [hvxne, hvyne]), Finset.card_pair hxy] at h3
      exact h3
  -- x has degree 4
  have hx4 : (nbrs E x).card = 4 := by
    rcases hE.2 x with h | h | h
    · exact absurd h (Finset.card_ne_zero.mpr ⟨v, by simpa using hxv⟩)
    · exact absurd h hx2
    · exact h
  obtain ⟨x3, x4, h34, h3v, h3y, h4v, h4y, hnx⟩ := nbrs_four hxv hxyE hvyne hx4
  have hxx := not_mem_nbrs_self hE x
  rw [hnx] at hxx
  have h3x : x3 ≠ x := fun h => hxx (by simp [h])
  have h4x : x4 ≠ x := fun h => hxx (by simp [h])
  have hx3 : s(x, x3) ∈ E := by rw [← mem_nbrs, hnx]; simp
  have hx4' : s(x, x4) ∈ E := by rw [← mem_nbrs, hnx]; simp
  have hv3 : s(v, x3) ∉ E := by
    rw [← mem_nbrs, hv]; simp [h3x, h3y]
  by_cases hy4 : s(y, x4) ∈ E
  · -- Granville-Moisiadis swap at x with pairing (y x4 | v x3)
    exact claim_R2 IH hE (x1 := y) (x2 := x4) (x3 := v) (x4 := x3)
      (by rw [hnx]; ext t; simp; tauto) h4y.symm hvyne.symm h3y.symm h4v h34.symm h3v.symm hy4 hv3
  set X : Finset V := {v, x} with hX
  have h3X : x3 ∉ X := by simp [hX, h3v, h3x]
  have hvX : v ∈ X := by simp [hX]
  have hxX : x ∈ X := by simp [hX]
  set K := reach E X x3 with hK
  by_cases hyK : y ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hyK
    have hvP : v ∉ P.support := fun h => hPX v h hvX
    have hxP : x ∉ P.support := fun h => hPX x h hxX
    have hC := cyc_of_path P hP hvP hxP hvxne
    set C := insert s(v, x) (insert s(x, x3) (insert s(y, v) P.edges.toFinset)) with hCdef
    have hCE : C ⊆ E := by
      intro e he; rw [hCdef, mem_cyc_of_path] at he
      rcases he with rfl | rfl | rfl | he
      · exact hvx
      · exact hx3
      · exact hyv
      · exact hPE e he
    have hxPe := not_mem_edge_of_not_support hxP
    refine claim_cyc1 IH hE hCE hC (u := x) (y := y) (z := x4) (w := v) ?_ h4y.symm
      (fun h => hy4 (Finset.mem_sdiff.mp h).1) ?_ hvs hvxne.symm
    · ext t
      have key : s(x, t) ∉ P.edges := fun h => hxPe _ h (Sym2.mem_mk_left _ _)
      have ht : t ∈ nbrs E x ↔ t = v ∨ t = y ∨ t = x3 ∨ t = x4 := by rw [hnx]; simp
      rw [nbrs_sdiff, Finset.mem_sdiff, ht, mem_nbrs, hCdef, mem_cyc_of_path]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      grind
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hv]
      intro t ht; simp at ht
      rw [mem_nbrs, hCdef, mem_cyc_of_path]
      rcases ht with rfl | rfl
      · left; rfl
      · right; right; left; exact Sym2.eq_swap
  · have hxK : x ∉ K := fun h => reach_not_mem h hxX
    refine claim_cut IH hE K x hxK ?_ ⟨x3, mem_reach_self h3X, x, by
      rw [mem_nbrs, Sym2.eq_swap]; exact hx3⟩ ⟨s(v, x), hvx, ?_⟩
    · intro z hz w hzw
      by_cases hwX : w ∈ X
      · rw [hX] at hwX; simp at hwX
        rcases hwX with rfl | rfl
        · exfalso
          have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
          rw [hv] at this; simp at this
          rcases this with rfl | rfl
          · exact reach_not_mem hz hxX
          · exact hyK hz
        · right; rfl
      · left; exact reach_closed hE hz hzw hwX
    · intro z hz hze
      rw [Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact reach_not_mem hz hvX
      · exact reach_not_mem hz hxX


/-! ## the degree-4 cases -/

/-- cycle u → a → a1 ⇝ t → u, then suppress u (other neighbours p q) and a (others r1 r2) -/
lemma claim_ua {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a a1 t p q r1 r2 : V}
    (P : (⊤ : SimpleGraph V).Walk a1 t) (hP : P.IsPath) (hPE : ∀ e ∈ P.edges, e ∈ E)
    (huP : u ∉ P.support) (haP : a ∉ P.support)
    (hnu : nbrs E u = {a, t, p, q}) (hna : nbrs E a = {u, a1, r1, r2})
    (hua : u ≠ a) (hat : a ≠ t) (hap : a ≠ p) (haq : a ≠ q) (htp : t ≠ p) (htq : t ≠ q)
    (hpq : p ≠ q) (hr12 : r1 ≠ r2) (hr1u : r1 ≠ u) (hr1a : r1 ≠ a1) (hr2u : r2 ≠ u) (hr2a : r2 ≠ a1)
    (hpqE : s(p, q) ∉ E) (hrE : s(r1, r2) ∉ E) (hrpq : s(r1, r2) ≠ s(p, q)) : Claim E := by
  have hua1 : u ≠ a1 := fun h => huP (h ▸ P.start_mem_support)
  have hut : u ≠ t := fun h => huP (h ▸ P.end_mem_support)
  have haa1 : a ≠ a1 := fun h => haP (h ▸ P.start_mem_support)
  have hC := cyc_of_path P hP huP haP hua
  set C := insert s(u, a) (insert s(a, a1) (insert s(t, u) P.edges.toFinset)) with hCdef
  have hCE : C ⊆ E := by
    intro e he; rw [hCdef, mem_cyc_of_path] at he
    rcases he with rfl | rfl | rfl | he
    · rw [← mem_nbrs, hnu]; simp
    · rw [← mem_nbrs, hna]; simp
    · rw [Sym2.eq_swap, ← mem_nbrs, hnu]; simp
    · exact hPE e he
  have huPe := not_mem_edge_of_not_support huP
  have haPe := not_mem_edge_of_not_support haP
  have hnu' : nbrs (E \ C) u = {p, q} := by
    ext w
    have key : s(u, w) ∉ P.edges := fun h => huPe _ h (Sym2.mem_mk_left _ _)
    have hw : w ∈ nbrs E u ↔ w = a ∨ w = t ∨ w = p ∨ w = q := by rw [hnu]; simp
    rw [nbrs_sdiff, Finset.mem_sdiff, hw, mem_nbrs, hCdef, mem_cyc_of_path]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  have hna' : nbrs (SO (E \ C) u p q) a = {r1, r2} := by
    rw [nbrs_SO_other hua.symm hap haq]
    ext w
    have key : s(a, w) ∉ P.edges := fun h => haPe _ h (Sym2.mem_mk_left _ _)
    have hw : w ∈ nbrs E a ↔ w = u ∨ w = a1 ∨ w = r1 ∨ w = r2 := by rw [hna]; simp
    rw [nbrs_sdiff, Finset.mem_sdiff, hw, mem_nbrs, hCdef, mem_cyc_of_path]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  refine claim_cyc2 IH hE hCE hC hnu' hpq (fun h => hpqE (Finset.mem_sdiff.mp h).1) hna' hr12 ?_ hua
  intro h
  rcases mem_SO.mp h with h | ⟨_, _, h⟩
  · exact hrpq h
  · exact hrE (Finset.mem_sdiff.mp h).1


lemma deg_four {E : Finset (Sym2 V)} (hE : Good E) (hno2 : ∀ w, (nbrs E w).card ≠ 2) {w t : V}
    (h : s(w, t) ∈ E) : (nbrs E w).card = 4 := by
  rcases hE.2 w with h' | h' | h'
  · exact absurd h' (Finset.card_ne_zero.mpr ⟨t, by simpa using h⟩)
  · exact absurd h' (hno2 w)
  · exact h'

/-- u's neighbourhood is a perfect matching ab, cd -/
lemma claim_PM {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hcd : s(c, d) ∈ E) (hac : s(a, c) ∉ E) (had : s(a, d) ∉ E)
    (hbc : s(b, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have ha4 := deg_four hE hno2 hau
  obtain ⟨a1, a2, h12, h1u, h1b, h2u, h2b, hna⟩ := nbrs_four hau hab hub ha4
  have hma : ∀ t, s(a, t) ∈ E ↔ t = u ∨ t = b ∨ t = a1 ∨ t = a2 := by
    intro t; rw [← mem_nbrs, hna]; simp
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have h1a : a1 ≠ a := fun h => haa (by simp [h])
  have h2a : a2 ≠ a := fun h => haa (by simp [h])
  have h1c : a1 ≠ c := fun h => hac (by rw [hma]; simp [h])
  have h1d : a1 ≠ d := fun h => had (by rw [hma]; simp [h])
  have h2c : a2 ≠ c := fun h => hac (by rw [hma]; simp [h])
  have h2d : a2 ≠ d := fun h => had (by rw [hma]; simp [h])
  have hua1 : s(u, a1) ∉ E := by rw [hmu]; simp [h1a, h1b, h1c, h1d]
  by_cases hba2 : s(b, a2) ∈ E
  · have e0 : nbrs E a = {b, a2, u, a1} := by
      rw [hna]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_R2 IH hE e0 h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      (fun h => h1u h.symm) hba2 hua1
  have hub' : s(u, b) ∈ E := by rw [hmu]; simp
  by_cases ha12 : s(a1, a2) ∉ E
  · exact claim_R2 IH hE (x1 := u) (x2 := b) (x3 := a1) (x4 := a2)
      (by rw [hna]) hub (fun h => h1u h.symm) (fun h => h2u h.symm) (fun h => h1b h.symm)
      (fun h => h2b h.symm) h12 hub' ha12
  push Not at ha12
  set X : Finset V := {u, a} with hX
  have h1X : a1 ∉ X := by simp [hX, h1u, h1a]
  have huX : u ∈ X := by simp [hX]
  have haX : a ∈ X := by simp [hX]
  set K := reach E X a1 with hK
  have hcutK : ∀ z ∈ K, ∀ w, s(z, w) ∈ E → w ∈ K ∨ w = u ∨ w = a := by
    intro z hz w hzw
    by_cases hwX : w ∈ X
    · rw [hX] at hwX; simp at hwX; right; exact hwX
    · left; exact reach_closed hE hz hzw hwX
  by_cases hcK : c ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hcK
    have e1 : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
    have e2 : nbrs E a = {u, a1, b, a2} := by rw [hna, Finset.insert_comm b a1]
    have e3 : s(b, a2) ≠ s(b, d) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h2d h
      · exact hbd' h
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 e2
      hua hac' hab' had' hbc'.symm hcd' hbd' h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      hbd hba2 e3
  by_cases hdK : d ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hdK
    have e1 : nbrs E u = {a, d, b, c} := by
      rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    have e2 : nbrs E a = {u, a1, b, a2} := by rw [hna, Finset.insert_comm b a1]
    have e3 : s(b, a2) ≠ s(b, c) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h2c h
      · exact hbc' h
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 e2
      hua had' hab' hac' hbd'.symm hcd'.symm hbc' h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      hbc hba2 e3
  have hnotK : ∀ z ∈ K, z ≠ u ∧ z ≠ a := by
    intro z hz; exact ⟨fun h => reach_not_mem hz (h ▸ huX), fun h => reach_not_mem hz (h ▸ haX)⟩
  have h1K : a1 ∈ K := mem_reach_self h1X
  have hout : ∃ e ∈ E, ∀ x ∈ K, x ∉ e := ⟨s(u, c), by rw [hmu]; simp, by
    intro z hz hze; rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hnotK _ hz).1 rfl
    · exact hcK hz⟩
  by_cases hbK : b ∈ K
  · -- cut at u, with L = K ∪ {a}
    have h2K : a2 ∈ K := reach_closed hE h1K ha12 (by simp [hX, h2u, h2a])
    have huK : u ∉ K := fun h => (hnotK u h).1 rfl
    refine claim_cut IH hE (insert a K) u (by simp [hua, huK]) ?_
      ⟨a, by simp, u, by rw [mem_nbrs]; exact hau⟩ ?_
    · intro z hz w hzw
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · rw [hma] at hzw
        rcases hzw with rfl | rfl | rfl | rfl
        · right; rfl
        · left; simp [hbK]
        · left; simp [h1K]
        · left; simp [h2K]
      · rcases hcutK z hz w hzw with h | h | h
        · left; simp [h]
        · right; exact h
        · left; simp [h]
    · obtain ⟨e, he, hK'⟩ := hout
      refine ⟨s(u, c), by rw [hmu]; simp, ?_⟩
      intro z hz hze
      rw [Finset.mem_insert] at hz
      rw [Sym2.mem_iff] at hze
      rcases hz with rfl | hz <;> rcases hze with rfl | rfl
      · exact hua rfl
      · exact hac' rfl
      · exact (hnotK _ hz).1 rfl
      · exact hcK hz
  · -- cut at a
    refine claim_cut IH hE K a (fun h => (hnotK a h).2 rfl) ?_
      ⟨a1, h1K, a, by rw [mem_nbrs, Sym2.eq_swap, hma]; simp⟩ hout
    intro z hz w hzw
    rcases hcutK z hz w hzw with h | rfl | h
    · left; exact h
    · exfalso
      have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
      rw [hu] at this; simp at this
      rcases this with rfl | rfl | rfl | rfl
      · exact (hnotK _ hz).2 rfl
      · exact hbK hz
      · exact hcK hz
      · exact hdK hz
    · right; exact h


/-- u's neighbourhood is independent -/
lemma claim_EMPTY {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∉ E) (hcd : s(c, d) ∉ E) (hac : s(a, c) ∉ E) (had : s(a, d) ∉ E)
    (hbc : s(b, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have ha4 := deg_four hE hno2 hau
  have hum : u ∈ nbrs E a := by simpa using hau
  have h3 : ((nbrs E a).erase u).card = 3 := by rw [Finset.card_erase_of_mem hum, ha4]
  obtain ⟨a1, a2, a3, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp h3
  have hna : nbrs E a = {u, a1, a2, a3} := by
    rw [← heq, Finset.insert_erase hum]
  have hm1 : a1 ∈ (nbrs E a).erase u := by rw [heq]; simp
  have hm2 : a2 ∈ (nbrs E a).erase u := by rw [heq]; simp
  have hm3 : a3 ∈ (nbrs E a).erase u := by rw [heq]; simp
  simp only [Finset.mem_erase, mem_nbrs] at hm1 hm2 hm3
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have h1a : a1 ≠ a := fun h => haa (by simp [h])
  have h2a : a2 ≠ a := fun h => haa (by simp [h])
  have h3a : a3 ≠ a := fun h => haa (by simp [h])
  have hfar : ∀ t, s(a, t) ∈ E → t ≠ b ∧ t ≠ c ∧ t ≠ d := by
    intro t ht
    refine ⟨fun h => hab (h ▸ ht), fun h => hac (h ▸ ht), fun h => had (h ▸ ht)⟩
  obtain ⟨h1b, h1c, h1d⟩ := hfar a1 hm1.2
  obtain ⟨h2b, h2c, h2d⟩ := hfar a2 hm2.2
  obtain ⟨h3b, h3c, h3d⟩ := hfar a3 hm3.2
  have hua1 : s(u, a1) ∉ E := by rw [hmu]; simp [h1a, h1b, h1c, h1d]
  by_cases h23E : s(a2, a3) ∈ E
  · have e0 : nbrs E a = {a2, a3, u, a1} := by
      rw [hna]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_R2 IH hE e0 h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13) (Ne.symm hm1.1)
      h23E hua1
  set X : Finset V := {u, a} with hX
  have h1X : a1 ∉ X := by simp [hX, hm1.1, h1a]
  have huX : u ∈ X := by simp [hX]
  have haX : a ∈ X := by simp [hX]
  set K := reach E X a1 with hK
  have hnotK : ∀ z ∈ K, z ≠ u ∧ z ≠ a := by
    intro z hz; exact ⟨fun h => reach_not_mem hz (h ▸ huX), fun h => reach_not_mem hz (h ▸ haX)⟩
  have hrpq : ∀ p q, p ≠ a2 → q ≠ a2 → s(a2, a3) ≠ s(p, q) := by
    intro p q hp hq h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hp h.symm
    · exact hq h.symm
  by_cases hbK : b ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hbK
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) hu hna
      hua hab' hac' had' hbc' hbd' hcd' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hcd h23E (hrpq c d (Ne.symm h2c) (Ne.symm h2d))
  by_cases hcK : c ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hcK
    have e1 : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 hna
      hua hac' hab' had' hbc'.symm hcd' hbd' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hbd h23E (hrpq b d (Ne.symm h2b) (Ne.symm h2d))
  by_cases hdK : d ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hdK
    have e1 : nbrs E u = {a, d, b, c} := by
      rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 hna
      hua had' hab' hac' hbd'.symm hcd'.symm hbc' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hbc h23E (hrpq b c (Ne.symm h2b) (Ne.symm h2c))
  have h1K : a1 ∈ K := mem_reach_self h1X
  refine claim_cut IH hE K a (fun h => (hnotK a h).2 rfl) ?_
    ⟨a1, h1K, a, by rw [mem_nbrs, Sym2.eq_swap]; exact hm1.2⟩ ⟨s(u, b), by rw [hmu]; simp, ?_⟩
  · intro z hz w hzw
    by_cases hwX : w ∈ X
    · rw [hX] at hwX; simp at hwX
      rcases hwX with rfl | rfl
      · exfalso
        have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
        rw [hu] at this; simp at this
        rcases this with rfl | rfl | rfl | rfl
        · exact (hnotK _ hz).2 rfl
        · exact hbK hz
        · exact hcK hz
        · exact hdK hz
      · right; rfl
    · left; exact reach_closed hE hz hzw hwX
  · intro z hz hze; rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hnotK _ hz).1 rfl
    · exact hbK hz


/-! ## closed components -/

lemma claim_closed {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (S : Finset V)
    (hS : S ⊆ supp E) (hcl : ∀ x ∈ S, ∀ w, s(x, w) ∈ E → w ∈ S)
    {D : Finset (Finset (Sym2 V))} (hD : IsDecomp D (E.filter (fun e => ∃ x ∈ S, x ∈ e)))
    (hb : 2 * D.card + 1 ≤ S.card) : Claim E := by
  classical
  set F := E.filter (fun e => ∃ x ∈ S, x ∈ e) with hF
  have hFE : F ⊆ E := Finset.filter_subset _ _
  have hnvS : S.card ≤ nv E := Finset.card_le_card hS
  by_cases h0 : E \ F = ∅
  · have : E = F := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0) hFE
    refine ⟨D, this ▸ hD, by omega⟩
  -- the rest
  have hfar : ∀ x t, s(x, t) ∈ E → t ∈ S → x ∈ S := by
    intro x t h ht; exact hcl t ht x (by rw [Sym2.eq_swap]; exact h)
  have hnS : ∀ x ∈ S, nbrs (E \ F) x = ∅ := by
    intro x hx; ext t
    simp only [mem_nbrs, Finset.mem_sdiff, hF, Finset.mem_filter, Finset.notMem_empty, iff_false,
      not_and]
    intro h h'; exact h' h ⟨x, hx, Sym2.mem_mk_left _ _⟩
  have hnO : ∀ x, x ∉ S → nbrs (E \ F) x = nbrs E x := by
    intro x hx; ext t
    simp only [mem_nbrs, Finset.mem_sdiff, hF, Finset.mem_filter, not_and]
    refine ⟨fun h => h.1, fun h => ⟨h, fun _ => ?_⟩⟩
    rintro ⟨z, hz, hze⟩
    rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact hx hz
    · exact hx (hfar x z h hz)
  have hG : Good (E \ F) := by
    refine ⟨fun e he => hE.1 e (Finset.mem_sdiff.mp he).1, fun x => ?_⟩
    by_cases hx : x ∈ S
    · rw [hnS x hx]; simp
    · rw [hnO x hx]; exact hE.2 x
  have hlt : (E \ F).card < E.card := by
    have : F.Nonempty := by
      obtain ⟨x, hx⟩ : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨t, ht⟩ := (mem_supp.mp (hS hx))
      exact ⟨s(x, t), Finset.mem_filter.mpr ⟨by simpa using ht, x, hx, Sym2.mem_mk_left _ _⟩⟩
    obtain ⟨e, he⟩ := this
    exact Finset.card_lt_card (Finset.sdiff_ssubset hFE ⟨e, he⟩)
  obtain ⟨D2, hD2, hb2⟩ := IH _ hlt hG (Finset.nonempty_iff_ne_empty.mpr h0)
  obtain ⟨hU, hc⟩ := decomp_union hD hD2 Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hFE] at hU
  refine ⟨_, hU, ?_⟩
  have hs : supp (E \ F) ⊆ supp E \ S := by
    intro x hx
    rw [mem_supp] at hx
    rw [Finset.mem_sdiff, mem_supp]
    by_cases hxS : x ∈ S
    · rw [hnS x hxS] at hx; simp at hx
    · rw [hnO x hxS] at hx; exact ⟨hx, hxS⟩
  have h1 := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hS] at h1
  unfold nv at hb2 hnvS ⊢
  omega


lemma path3_isPath {p q r : V} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) :
    (SimpleGraph.Walk.cons (by simpa using h1 : (⊤ : SimpleGraph V).Adj p q)
      (SimpleGraph.Walk.cons (by simpa using h2 : (⊤ : SimpleGraph V).Adj q r)
        SimpleGraph.Walk.nil)).IsPath := by
  simp [SimpleGraph.Walk.cons_isPath_iff, h1, h2, h3]

lemma path4_isPath {p q r w : V} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : r ≠ w) (h4 : p ≠ r) (h5 : p ≠ w)
    (h6 : q ≠ w) :
    (SimpleGraph.Walk.cons (by simpa using h1 : (⊤ : SimpleGraph V).Adj p q)
      (SimpleGraph.Walk.cons (by simpa using h2 : (⊤ : SimpleGraph V).Adj q r)
        (SimpleGraph.Walk.cons (by simpa using h3 : (⊤ : SimpleGraph V).Adj r w)
        SimpleGraph.Walk.nil))).IsPath := by
  simp [SimpleGraph.Walk.cons_isPath_iff, h1, h2, h3, h4, h5, h6]

/-- K5 component -/
lemma claim_K5 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d : V}
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnu : nbrs E u = {a, b, c, d}) (hna : nbrs E a = {u, b, c, d}) (hnb : nbrs E b = {u, a, c, d})
    (hnc : nbrs E c = {u, a, b, d}) (hnd : nbrs E d = {u, a, b, c}) : Claim E := by
  classical
  have hm : ∀ x t, s(x, t) ∈ E ↔ t ∈ nbrs E x := fun x t => by simp
  set S : Finset V := {u, a, b, c, d} with hSdef
  have hcl : ∀ x ∈ S, ∀ w, s(x, w) ∈ E → w ∈ S := by
    intro x hx w hw
    rw [hm] at hw
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hna] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnb] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnc] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnd] at hw; simp at hw; simp [hSdef]; tauto
  have hS : S ⊆ supp E := by
    intro x hx
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_supp]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu]; simp
    · rw [hna]; simp
    · rw [hnb]; simp
    · rw [hnc]; simp
    · rw [hnd]; simp
  have hP1 := path3_isPath hbc hcd hbd
  have hC1 := cyc_of_path _ hP1 (a := u) (b := a) (by simp [hub, huc, hud]) (by simp [hab, hac, had]) hua
  have hP2 := path3_isPath had.symm hac hcd.symm
  have hC2 := cyc_of_path _ hP2 (a := u) (b := b) (by simp [hua, huc, hud]) (by simp [hab.symm, hbc, hbd]) hub
  set C1 := insert s(u, a) (insert s(a, b) (insert s(d, u)
    (SimpleGraph.Walk.cons (by simpa using hbc : (⊤ : SimpleGraph V).Adj b c)
      (SimpleGraph.Walk.cons (by simpa using hcd : (⊤ : SimpleGraph V).Adj c d)
        SimpleGraph.Walk.nil)).edges.toFinset)) with hC1def
  set C2 := insert s(u, b) (insert s(b, d) (insert s(c, u)
    (SimpleGraph.Walk.cons (by simpa using had.symm : (⊤ : SimpleGraph V).Adj d a)
      (SimpleGraph.Walk.cons (by simpa using hac : (⊤ : SimpleGraph V).Adj a c)
        SimpleGraph.Walk.nil)).edges.toFinset)) with hC2def
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [hC1def, hC2def, Finset.mem_insert, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sym2.eq_iff] at h2 <;> grind
  obtain ⟨hD, hc⟩ := decomp_pair hC1 hC2 hdisj
  refine claim_closed IH hE S hS hcl (D := {C1, C2}) ?_ (by rw [hc]; simp [hSdef, hua, hub, huc,
    hud, hab, hac, had, hbc, hbd, hcd])
  convert hD using 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, hC1def, hC2def, Finset.mem_insert,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    rw [hm] at he
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hna] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnb] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnc] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnd] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
  · intro h
    have hmem : e ∈ E := by
      rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
      all_goals first
        | (rw [hm, hnu]; simp) | (rw [hm, hna]; simp) | (rw [hm, hnb]; simp)
        | (rw [hm, hnc]; simp) | (rw [hm, hnd]; simp)
    refine ⟨hmem, ?_⟩
    rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact ⟨_, by simp [hSdef], Sym2.mem_mk_left _ _⟩


/-- octahedron component -/
lemma claim_OCT {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d w : V}
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (huw : u ≠ w) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (haw : a ≠ w) (hbc : b ≠ c) (hbd : b ≠ d) (hbw : b ≠ w)
    (hcd : c ≠ d) (hcw : c ≠ w) (hdw : d ≠ w)
    (hnu : nbrs E u = {a, b, c, d}) (hna : nbrs E a = {u, b, d, w}) (hnb : nbrs E b = {u, a, c, w})
    (hnc : nbrs E c = {u, b, d, w}) (hnd : nbrs E d = {u, a, c, w})
    (hnw : nbrs E w = {a, b, c, d}) : Claim E := by
  classical
  have hm : ∀ x t, s(x, t) ∈ E ↔ t ∈ nbrs E x := fun x t => by simp
  set S : Finset V := {u, a, b, c, d, w} with hSdef
  have hcl : ∀ x ∈ S, ∀ y, s(x, y) ∈ E → y ∈ S := by
    intro x hx y hy
    rw [hm] at hy
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hna] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnb] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnc] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnd] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnw] at hy; simp at hy; simp [hSdef]; tauto
  have hS : S ⊆ supp E := by
    intro x hx
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_supp]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu]; simp
    · rw [hna]; simp
    · rw [hnb]; simp
    · rw [hnc]; simp
    · rw [hnd]; simp
    · rw [hnw]; simp
  have hP1 := path4_isPath hbc hcw hdw.symm hbw hbd hcd
  have hC1 := cyc_of_path _ hP1 (a := u) (b := a) (by simp [hub, huc, hud, huw])
    (by simp [hab, hac, had, haw]) hua
  have hP2 := path4_isPath haw.symm had hcd.symm hdw.symm hcw.symm hac
  have hC2 := cyc_of_path _ hP2 (a := u) (b := b) (by simp [hua, huc, hud, huw])
    (by simp [hab.symm, hbc, hbd, hbw]) hub
  set C1 := insert s(u, a) (insert s(a, b) (insert s(d, u)
    (SimpleGraph.Walk.cons (by simpa using hbc : (⊤ : SimpleGraph V).Adj b c)
      (SimpleGraph.Walk.cons (by simpa using hcw : (⊤ : SimpleGraph V).Adj c w)
        (SimpleGraph.Walk.cons (by simpa using hdw.symm : (⊤ : SimpleGraph V).Adj w d)
        SimpleGraph.Walk.nil))).edges.toFinset)) with hC1def
  set C2 := insert s(u, b) (insert s(b, w) (insert s(c, u)
    (SimpleGraph.Walk.cons (by simpa using haw.symm : (⊤ : SimpleGraph V).Adj w a)
      (SimpleGraph.Walk.cons (by simpa using had : (⊤ : SimpleGraph V).Adj a d)
        (SimpleGraph.Walk.cons (by simpa using hcd.symm : (⊤ : SimpleGraph V).Adj d c)
        SimpleGraph.Walk.nil))).edges.toFinset)) with hC2def
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [hC1def, hC2def, Finset.mem_insert, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sym2.eq_iff] at h2 <;> grind
  obtain ⟨hD, hc⟩ := decomp_pair hC1 hC2 hdisj
  refine claim_closed IH hE S hS hcl (D := {C1, C2}) ?_ (by rw [hc]; simp [hSdef, hua, hub, huc,
    hud, huw, hab, hac, had, haw, hbc, hbd, hbw, hcd, hcw, hdw])
  convert hD using 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, hC1def, hC2def, Finset.mem_insert,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    rw [hm] at he
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hna] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnb] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnc] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnd] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnw] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
  · intro h
    have hmem : e ∈ E := by
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals first
        | (rw [hm, hnu]; simp) | (rw [hm, hna]; simp) | (rw [hm, hnb]; simp)
        | (rw [hm, hnc]; simp) | (rw [hm, hnd]; simp) | (rw [hm, hnw]; simp)
    refine ⟨hmem, ?_⟩
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact ⟨_, by simp [hSdef], Sym2.mem_mk_left _ _⟩


lemma nbrs_eq_four {E : Finset (Sym2 V)} (hE : Good E) {x p q r t : V}
    (hp : s(x, p) ∈ E) (hq : s(x, q) ∈ E) (hr : s(x, r) ∈ E) (ht : s(x, t) ∈ E)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) :
    nbrs E x = {p, q, r, t} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simpa
  · have : ({p, q, r, t} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hpt]),
        Finset.card_insert_of_notMem (by simp [hqr, hqt]), Finset.card_pair hrt]
    rw [this]
    rcases hE.2 x with h | h | h <;> omega

lemma claim_K4 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d : V}
    (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hac : s(a, c) ∈ E) (had : s(a, d) ∈ E) (hbc : s(b, c) ∈ E)
    (hbd : s(b, d) ∈ E) (hcd : s(c, d) ∈ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hbu : s(b, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hcu : s(c, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hdu : s(d, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  exact claim_K5 IH hE hua hub huc hud hab' hac' had' hbc' hbd' hcd' hu
    (nbrs_eq_four hE hau hab hac had hub huc hud hbc' hbd' hcd')
    (nbrs_eq_four hE hbu (sw _ _ hab) hbc hbd hua huc hud hac' had' hcd')
    (nbrs_eq_four hE hcu (sw _ _ hac) (sw _ _ hbc) hcd hua hub hud hab' had' hbd')
    (nbrs_eq_four hE hdu (sw _ _ had) (sw _ _ hbd) (sw _ _ hcd) hua hub huc hab' hac' hbc')

lemma claim_C4 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hbc : s(b, c) ∈ E) (hcd : s(c, d) ∈ E) (hda : s(d, a) ∈ E)
    (hac : s(a, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hua' : s(u, a) ∈ E := by rw [hmu]; simp
  have hub' : s(u, b) ∈ E := by rw [hmu]; simp
  have huc' : s(u, c) ∈ E := by rw [hmu]; simp
  have hud' : s(u, d) ∈ E := by rw [hmu]; simp
  -- the fourth neighbour w of a
  have ha4 := deg_four hE hno2 (sw _ _ hua')
  obtain ⟨x3, x4, h34, h3u, h3b, h4u, h4b, hna0⟩ := nbrs_four (sw _ _ hua') hab hub ha4
  have hdm : d ∈ nbrs E a := by simpa using sw _ _ hda
  rw [hna0] at hdm; simp only [Finset.mem_insert, Finset.mem_singleton] at hdm
  obtain ⟨w, hna, hwu, hwb, hwd⟩ : ∃ w, nbrs E a = {u, b, d, w} ∧ w ≠ u ∧ w ≠ b ∧ w ≠ d := by
    rcases hdm with h | h | h | h
    · exact absurd h hud.symm
    · exact absurd h hbd'.symm
    · subst h; exact ⟨x4, by rw [hna0], h4u, h4b, h34.symm⟩
    · subst h; refine ⟨x3, by rw [hna0, Finset.pair_comm], h3u, h3b, h34⟩
  have hma : ∀ t, s(a, t) ∈ E ↔ t = u ∨ t = b ∨ t = d ∨ t = w := by
    intro t; rw [← mem_nbrs, hna]; simp
  have haw : s(a, w) ∈ E := by rw [hma]; simp
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have hwa : w ≠ a := fun h => haa (by simp [h])
  have hwc : w ≠ c := fun h => hac (by rw [hma]; simp [h])
  by_cases hdw : s(d, w) ∉ E
  · exact claim_R2 IH hE hna hub hud (Ne.symm hwu) hbd' (Ne.symm hwb) (Ne.symm hwd) hub' hdw
  push Not at hdw
  by_cases hbw : s(b, w) ∉ E
  · have e0 : nbrs E a = {u, d, b, w} := by rw [hna, Finset.insert_comm b d]
    exact claim_R2 IH hE e0 hud hub (Ne.symm hwu) hbd'.symm (Ne.symm hwd) (Ne.symm hwb) hud' hbw
  push Not at hbw
  have hnb := nbrs_eq_four hE (sw _ _ hub') (sw _ _ hab) hbc hbw hua huc (Ne.symm hwu) hac'
    (Ne.symm hwa) (Ne.symm hwc)
  have hnd := nbrs_eq_four hE (sw _ _ hud') hda (sw _ _ hcd) hdw hua huc (Ne.symm hwu) hac'
    (Ne.symm hwa) (Ne.symm hwc)
  -- the fourth neighbour z of w
  have hw4 := deg_four hE hno2 (sw _ _ haw)
  obtain ⟨y3, y4, h34', h3a, h3b', h4a, h4b', hnw0⟩ := nbrs_four (sw _ _ haw) (sw _ _ hbw) hab' hw4
  have hdm' : d ∈ nbrs E w := by simpa using sw _ _ hdw
  rw [hnw0] at hdm'; simp only [Finset.mem_insert, Finset.mem_singleton] at hdm'
  obtain ⟨z, hnw, hza, hzb, hzd⟩ : ∃ z, nbrs E w = {a, b, d, z} ∧ z ≠ a ∧ z ≠ b ∧ z ≠ d := by
    rcases hdm' with h | h | h | h
    · exact absurd h had'.symm
    · exact absurd h hbd'.symm
    · subst h; exact ⟨y4, by rw [hnw0], h4a, h4b', h34'.symm⟩
    · subst h; refine ⟨y3, by rw [hnw0, Finset.pair_comm], h3a, h3b', h34'⟩
  by_cases hdz : s(d, z) ∉ E
  · exact claim_R2 IH hE hnw hab' had' (Ne.symm hza) hbd' (Ne.symm hzb) (Ne.symm hzd) hab hdz
  push Not at hdz
  have hz : z = c := by
    have : z ∈ nbrs E d := by simpa using hdz
    rw [hnd] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h
    · exfalso
      have : w ∈ nbrs E u := by
        rw [mem_nbrs, Sym2.eq_swap, ← mem_nbrs, hnw, h]; simp
      rw [hu] at this; simp at this
      rcases this with h' | h' | h' | h'
      · exact hwa h'
      · exact hwb h'
      · exact hwc h'
      · exact hwd h'
    · exact absurd h hza
    · exact h
    · exfalso
      have := not_mem_nbrs_self hE w
      rw [hnw, h] at this; simp at this
  subst hz
  have hwz : s(w, z) ∈ E := by rw [← mem_nbrs, hnw]; simp
  have hnc := nbrs_eq_four hE (sw _ _ huc') (sw _ _ hbc) hcd (sw _ _ hwz) hub hud hwu.symm hbd'
    hwb.symm hwd.symm
  exact claim_OCT IH hE hua hub huc hud hwu.symm hab' hac' had' hwa.symm hbc' hbd' hwb.symm hcd'
    hwc.symm hwd.symm hu hna hnb hnc hnd (by rw [hnw, Finset.pair_comm])


/-! ## dispatch and induction -/

lemma claim_reg {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d) :
    Claim E := by
  have e_acbd : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
  have e_adbc : nbrs E u = {a, d, b, c} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_cdab : nbrs E u = {c, d, a, b} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_bdac : nbrs E u = {b, d, a, c} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_bcad : nbrs E u = {b, c, a, d} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_abdc : nbrs E u = {a, b, d, c} := by rw [hu, Finset.pair_comm]
  have e_acdb : nbrs E u = {a, c, d, b} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  have swn : ∀ x y, s(x, y) ∉ E → s(y, x) ∉ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  -- pairing ab | cd
  by_cases h1 : s(a, b) ∈ E ∧ s(c, d) ∉ E
  · exact claim_R2 IH hE hu hab' hac' had' hbc' hbd' hcd' h1.1 h1.2
  by_cases h1' : s(c, d) ∈ E ∧ s(a, b) ∉ E
  · exact claim_R2 IH hE e_cdab hcd' hac'.symm hbc'.symm had'.symm hbd'.symm hab' h1'.1 h1'.2
  -- pairing ac | bd
  by_cases h2 : s(a, c) ∈ E ∧ s(b, d) ∉ E
  · exact claim_R2 IH hE e_acbd hac' hab' had' hbc'.symm hcd' hbd' h2.1 h2.2
  by_cases h2' : s(b, d) ∈ E ∧ s(a, c) ∉ E
  · exact claim_R2 IH hE e_bdac hbd' hab'.symm hbc' had'.symm hcd'.symm hac' h2'.1 h2'.2
  -- pairing ad | bc
  by_cases h3 : s(a, d) ∈ E ∧ s(b, c) ∉ E
  · exact claim_R2 IH hE e_adbc had' hab' hac' hbd'.symm hcd'.symm hbc' h3.1 h3.2
  by_cases h3' : s(b, c) ∈ E ∧ s(a, d) ∉ E
  · exact claim_R2 IH hE e_bcad hbc' hab'.symm hbd' hac'.symm hcd' had' h3'.1 h3'.2
  have q1 : s(a, b) ∈ E ↔ s(c, d) ∈ E := by clear * - h1 h1'; tauto
  have q2 : s(a, c) ∈ E ↔ s(b, d) ∈ E := by clear * - h2 h2'; tauto
  have q3 : s(a, d) ∈ E ↔ s(b, c) ∈ E := by clear * - h3 h3'; tauto
  by_cases hab : s(a, b) ∈ E <;> by_cases hac : s(a, c) ∈ E <;> by_cases had : s(a, d) ∈ E
  · exact claim_K4 IH hE hu hab' hac' had' hbc' hbd' hcd' hab hac had (q3.mp had) (q2.mp hac)
      (q1.mp hab)
  · -- ab, cd, ac, bd edges; ad, bc not: C4 a-b-d-c
    exact claim_C4 IH hE hno2 e_abdc hab' had' hac' hbd' hbc' hcd'.symm hab (q2.mp hac)
      (sw _ _ (q1.mp hab)) (sw _ _ hac) had (fun h => had (q3.mpr h))
  · -- ab, cd, ad, bc edges; ac, bd not: C4 a-b-c-d
    exact claim_C4 IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (q3.mp had) (q1.mp hab)
      (sw _ _ had) hac (fun h => hac (q2.mpr h))
  · -- PM ab | cd
    exact claim_PM IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (q1.mp hab) hac had
      (fun h => had (q3.mpr h)) (fun h => hac (q2.mpr h))
  · -- ac, bd, ad, bc edges; ab, cd not: C4 a-c-b-d
    exact claim_C4 IH hE hno2 e_acbd hac' hab' had' hbc'.symm hcd' hbd' hac (sw _ _ (q3.mp had))
      (q2.mp hac) (sw _ _ had) hab (fun h => hab (q1.mpr h))
  · -- PM ac | bd
    exact claim_PM IH hE hno2 e_acbd hac' hab' had' hbc'.symm hcd' hbd' hac (q2.mp hac) hab had
      (fun h => had (q3.mpr (sw _ _ h))) (fun h => hab (q1.mpr h))
  · -- PM ad | bc
    exact claim_PM IH hE hno2 e_adbc had' hab' hac' hbd'.symm hcd'.symm hbc' had
      (q3.mp had) hab hac (fun h => hac (q2.mpr (sw _ _ h)))
      (fun h => hab (q1.mpr (sw _ _ h)))
  · exact claim_EMPTY IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (fun h => hab (q1.mpr h))
      hac had (fun h => had (q3.mpr h)) (fun h => hac (q2.mpr h))

lemma claim_step {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hne : E.Nonempty) :
    Claim E := by
  by_cases h2 : ∃ v, (nbrs E v).card = 2
  · obtain ⟨v, hv⟩ := h2
    obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp hv
    exact claim_deg2 IH hE hxy' hxy
  push Not at h2
  obtain ⟨e, he⟩ := hne
  obtain ⟨p, q⟩ := e
  have hpq : s(p, q) ∈ E := he
  have h4 := deg_four hE h2 hpq
  have hpm : q ∈ nbrs E p := by simpa using hpq
  have h3 : ((nbrs E p).erase q).card = 3 := by rw [Finset.card_erase_of_mem hpm, h4]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.mp h3
  have hnp : nbrs E p = {q, b, c, d} := by rw [← heq, Finset.insert_erase hpm]
  have hb : b ∈ (nbrs E p).erase q := by rw [heq]; simp
  have hc : c ∈ (nbrs E p).erase q := by rw [heq]; simp
  have hd : d ∈ (nbrs E p).erase q := by rw [heq]; simp
  simp only [Finset.mem_erase] at hb hc hd
  exact claim_reg IH hE h2 hnp (Ne.symm hb.1) (Ne.symm hc.1) (Ne.symm hd.1) hbc hbd hcd

theorem claim_all : ∀ (n : ℕ) (E : Finset (Sym2 V)), E.card = n → Good E → E.Nonempty →
    Claim E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hE hne
    refine claim_step ?_ hE hne
    intro E' hlt hG' hne'
    exact ih _ (hn ▸ hlt) E' rfl hG' hne'

end HajosJ

namespace GallaiLovaszR2H2R1H1

open scoped Sym2 Classical

section ListPathsAndCycles

variable {V : Type}

/-- Consecutive undirected edges along a vertex list. -/
def pathEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: pathEdges (b :: t)

/-- Edges of a closed cycle represented by its distinct vertex list `[v₀, ..., v_{k-1}]`. -/
def cycleEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => pathEdges (a :: b :: t) ++ [s((a :: b :: t).getLast (by simp), a)]

/-- A list represents a simple path (of length ≥ 1) in `G`. -/
def IsLPath (G : SimpleGraph V) (p : List V) : Prop :=
  2 ≤ p.length ∧ p.Nodup ∧ ∀ e ∈ pathEdges p, e ∈ G.edgeSet

/-- A list represents a simple cycle (of length ≥ 3) in `G`. -/
def IsLCycle (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ ∀ e ∈ cycleEdges c, e ∈ G.edgeSet

/-- All edges appearing in a decomposition `(P, C)` as a list. -/
def decompEdgeList (P C : List (List V)) : List (Sym2 V) :=
  P.flatMap pathEdges ++ C.flatMap cycleEdges

/-- `(P, C)` is a valid path-and-cycle edge decomposition of `G`. -/
def IsDecomp [Fintype V] (G : SimpleGraph V) (P C : List (List V)) : Prop :=
  (∀ p ∈ P, IsLPath G p) ∧
  (∀ c ∈ C, IsLCycle G c) ∧
  ((decompEdgeList P C : List (Sym2 V)) : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val

lemma pathEdges_nil : pathEdges ([] : List V) = [] := rfl
lemma pathEdges_singleton (a : V) : pathEdges [a] = [] := rfl
lemma pathEdges_cons_cons (a b : V) (t : List V) :
    pathEdges (a :: b :: t) = s(a, b) :: pathEdges (b :: t) := rfl

lemma pathEdges_length (l : List V) : (pathEdges l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [pathEdges_cons_cons, List.length_cons, ih]
      omega

lemma pathEdges_append_cons (l : List V) (a : V) (r : List V) :
    pathEdges (l ++ a :: r) = pathEdges (l ++ [a]) ++ pathEdges (a :: r) := by
  induction l with
  | nil => simp [pathEdges]
  | cons x t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons y rest =>
      change s(x, y) :: pathEdges ((y :: rest) ++ a :: r) =
        s(x, y) :: (pathEdges ((y :: rest) ++ [a]) ++ pathEdges (a :: r))
      rw [ih]

lemma pathEdges_snoc (l : List V) (hl : l ≠ []) (b : V) :
    pathEdges (l ++ [b]) = pathEdges l ++ [s(l.getLast hl, b)] := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons y rest =>
      change s(x, y) :: pathEdges ((y :: rest) ++ [b]) =
        s(x, y) :: (pathEdges (y :: rest) ++ [s((x :: y :: rest).getLast hl, b)])
      rw [List.getLast_cons (List.cons_ne_nil y rest), ih (List.cons_ne_nil y rest)]

lemma pathEdges_reverse (l : List V) :
    pathEdges l.reverse = (pathEdges l).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have hne : (b :: r).reverse ≠ [] := by simp
      rw [List.reverse_cons, pathEdges_snoc _ hne a, ih, pathEdges_cons_cons]
      have hlast : (b :: r).reverse.getLast hne = b := by simp
      rw [hlast, Sym2.eq_swap, List.reverse_cons]

private lemma pathEdges_reverse_perm (l : List V) :
    (pathEdges l.reverse).Perm (pathEdges l) := by
  rw [pathEdges_reverse]
  exact List.reverse_perm _

private lemma mem_pathEdges_iff_exists_adj (l : List V) (e : Sym2 V) :
    e ∈ pathEdges l ↔ ∃ i : ℕ, ∃ h : i + 1 < l.length,
      e = s(l[i]'(by omega), l[i + 1]'h) := by
  induction l with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b r =>
      rw [pathEdges_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, h, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using Nat.succ_lt_succ h, rfl⟩
      · rintro ⟨i, h, rfl⟩
        cases i with
        | zero => left; rfl
        | succ j =>
          right
          exact ⟨j, by simpa using Nat.lt_of_succ_lt_succ h, rfl⟩

private lemma mem_support_of_mem_pathEdges {l : List V} {u v : V}
    (h : s(u, v) ∈ pathEdges l) : u ∈ l ∧ v ∈ l := by
  rw [mem_pathEdges_iff_exists_adj] at h
  rcases h with ⟨i, hi, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩

private lemma mem_support_of_mem_cycleEdges {c : List V} {u v : V}
    (h : s(u, v) ∈ cycleEdges c) : u ∈ c ∧ v ∈ c := by
  cases c with
  | nil => simp [cycleEdges] at h
  | cons a t =>
    cases t with
    | nil => simp [cycleEdges] at h
    | cons b r =>
      simp only [cycleEdges, List.mem_append, List.mem_singleton] at h
      rcases h with h1 | h2
      · exact mem_support_of_mem_pathEdges h1
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.getLast_mem _, List.mem_cons_self⟩
        · exact ⟨List.mem_cons_self, List.getLast_mem _⟩

/- Bridge from `IsLPath` / `IsLCycle` to `SimpleGraph.Path` and `SimpleGraph.Walk.IsCycle`. -/

private def listToWalk (G : SimpleGraph V) :
    (l : List V) → (hl : l ≠ []) → (∀ e ∈ pathEdges l, e ∈ G.edgeSet) →
      G.Walk (l.head hl) (l.getLast hl)
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => .nil
  | a :: b :: t, _, hadj =>
    let hab : G.Adj a b := hadj s(a, b) (by simp [pathEdges])
    let rest := listToWalk G (b :: t) (by simp) (fun e he => hadj e (by simp [pathEdges, he]))
    .cons hab rest

private lemma listToWalk_support (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).support = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [listToWalk]
      exact congrArg (a :: ·) (ih (by simp) _)

private lemma listToWalk_edges (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).edges = pathEdges l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [listToWalk, pathEdges_cons_cons]
      exact congrArg (s(a, b) :: ·) (ih (by simp) _)

private lemma listToWalk_isPath (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hnodup : l.Nodup) (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, listToWalk_support]
  exact hnodup

def lpathToSigma (G : SimpleGraph V) (p : List V) (hp : IsLPath G p) :
    Σ u v, G.Path u v :=
  have hne : p ≠ [] := by
    intro h; rw [h] at hp; exact absurd hp.1 (by simp)
  ⟨p.head hne, p.getLast hne,
    ⟨listToWalk G p hne hp.2.2, listToWalk_isPath G p hne hp.2.1 hp.2.2⟩⟩

lemma lpathToSigma_edges (G : SimpleGraph V) (p : List V) (hp : IsLPath G p) :
    (lpathToSigma G p hp).2.2.val.edges = pathEdges p := by
  unfold lpathToSigma
  exact listToWalk_edges G p _ hp.2.2

private lemma exists_lcycle_sigma (G : SimpleGraph V) (c : List V) (hc : IsLCycle G c) :
    ∃ s : Σ u, {w : G.Walk u u // w.IsCycle}, s.2.val.edges = cycleEdges c := by
  cases c with
  | nil => exact absurd hc.1 (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd hc.1 (by simp)
    | cons b r =>
      rcases hc with ⟨hlen, hnodup, hadj⟩
      have hne : a :: b :: r ≠ [] := List.cons_ne_nil _ _
      have hpathAdj : ∀ e ∈ pathEdges (a :: b :: r), e ∈ G.edgeSet :=
        fun e he => hadj e (by simp [cycleEdges, he])
      have hclose : G.Adj ((a :: b :: r).getLast hne) a :=
        hadj s((a :: b :: r).getLast hne, a) (by simp [cycleEdges])
      let pWalk : G.Walk a ((a :: b :: r).getLast hne) := listToWalk G (a :: b :: r) hne hpathAdj
      let w : G.Walk a a := pWalk.append (.cons hclose .nil)
      have hw_edges : w.edges = cycleEdges (a :: b :: r) := by
        have h1 : w.edges = pWalk.edges ++ (SimpleGraph.Walk.cons hclose SimpleGraph.Walk.nil).edges :=
          SimpleGraph.Walk.edges_append pWalk _
        rw [h1]
        have h2 : pWalk.edges = pathEdges (a :: b :: r) := listToWalk_edges G (a :: b :: r) hne hpathAdj
        rw [h2]
        rfl
      have hw_supp : w.support = (a :: b :: r) ++ [a] := by
        have h1 : w.support = pWalk.support ++ (SimpleGraph.Walk.cons hclose SimpleGraph.Walk.nil).support.tail :=
          SimpleGraph.Walk.support_append pWalk _
        rw [h1]
        have h2 : pWalk.support = a :: b :: r := listToWalk_support G (a :: b :: r) hne hpathAdj
        rw [h2]
        rfl
      have hne_nil : w ≠ SimpleGraph.Walk.nil := by
        intro hnil
        have := congrArg List.length hw_edges
        rw [hnil] at this
        simp [cycleEdges, pathEdges_length] at this
      have hsupp_tail : w.support.tail.Nodup := by
        rw [hw_supp]
        change ((b :: r) ++ [a]).Nodup
        have hbr_nodup : (b :: r).Nodup := (List.nodup_cons.mp hnodup).2
        have ha_not : a ∉ b :: r := (List.nodup_cons.mp hnodup).1
        rw [List.nodup_append]
        exact ⟨hbr_nodup, List.nodup_singleton a, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; intro h; exact ha_not (h ▸ hx)⟩
      have hedges_nodup : w.edges.Nodup := by
        rw [hw_edges]
        have hpe_nodup : (pathEdges (a :: b :: r)).Nodup := by
          rw [← listToWalk_edges G (a :: b :: r) hne hpathAdj]
          exact (listToWalk_isPath G (a :: b :: r) hne hnodup hpathAdj).edges_nodup
        rw [cycleEdges, List.nodup_append]
        refine ⟨hpe_nodup, List.nodup_singleton _, fun e he e' he' => ?_⟩
        simp only [List.mem_singleton] at he'
        subst he'
        intro heq
        subst heq
        rw [mem_pathEdges_iff_exists_adj] at he
        rcases he with ⟨i, hi, heq⟩
        have hlast_idx : (a :: b :: r).getLast hne = (a :: b :: r)[(a :: b :: r).length - 1]'(by simp) :=
          List.getLast_eq_getElem hne
        rw [hlast_idx, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change (a :: b :: r)[0]'(by simp) = (a :: b :: r)[i + 1]'hi at h2
          have := hnodup.getElem_inj_iff.mp h2
          omega
        · change (a :: b :: r)[0]'(by simp) = (a :: b :: r)[i]'(by omega) at h2
          have hi0 : 0 = i := hnodup.getElem_inj_iff.mp h2
          have hi1 : (a :: b :: r).length - 1 = i + 1 := hnodup.getElem_inj_iff.mp h1
          omega
      exact ⟨⟨a, ⟨w, { edges_nodup := hedges_nodup, ne_nil := hne_nil, support_nodup := hsupp_tail }⟩⟩,
        hw_edges⟩

private theorem bridge_decomp [Fintype V] (J : SimpleGraph V)
    (P C : List (List V)) (hD : IsDecomp J P C)
    (hbound : 2 * (P.length + C.length) ≤ Fintype.card V + 1) :
    ∃ (P' : List (Σ u v, J.Path u v)) (C' : List (Σ u, {w : J.Walk u u // w.IsCycle})),
      2 * (P'.length + C'.length) ≤ Fintype.card V + 1 ∧
      ((P'.flatMap (fun p => p.2.2.val.edges) ++ C'.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val := by
  let P' : List (Σ u v, J.Path u v) := P.attach.map (fun ⟨p, hp⟩ => lpathToSigma J p (hD.1 p hp))
  let C' : List (Σ u, {w : J.Walk u u // w.IsCycle}) :=
    C.attach.map (fun ⟨c, hc⟩ => Classical.choose (exists_lcycle_sigma J c (hD.2.1 c hc)))
  refine ⟨P', C', ?_, ?_⟩
  · simpa [P', C'] using hbound
  · have hPeq : P'.flatMap (fun p => p.2.2.val.edges) = P.flatMap pathEdges := by
      simp only [P', List.flatMap_map]
      trans P.attach.flatMap (fun x => pathEdges x.1)
      · congr 1; funext ⟨p, hp⟩; exact lpathToSigma_edges J p (hD.1 p hp)
      · rw [← List.flatMap_map, List.map_attach_eq_pmap]
        simp
    have hCeq : C'.flatMap (fun c => c.2.val.edges) = C.flatMap cycleEdges := by
      simp only [C', List.flatMap_map]
      trans C.attach.flatMap (fun x => cycleEdges x.1)
      · congr 1; funext ⟨c, hc⟩; exact Classical.choose_spec (exists_lcycle_sigma J c (hD.2.1 c hc))
      · rw [← List.flatMap_map, List.map_attach_eq_pmap]
        simp
    rw [hPeq, hCeq]
    exact hD.2.2

end ListPathsAndCycles

section ParityAndSplitting

noncomputable section

variable {V : Type}

/-- Count of edges in an edge list `es` incident to vertex `x`. -/
private def incCount (es : List (Sym2 V)) (x : V) : ℕ :=
  (es.filter (fun e => decide (x ∈ e))).length

private lemma incCount_nil (x : V) : incCount ([] : List (Sym2 V)) x = 0 := rfl

private lemma incCount_cons (e : Sym2 V) (es : List (Sym2 V)) (x : V) :
    incCount (e :: es) x = (if x ∈ e then 1 else 0) + incCount es x := by
  unfold incCount
  by_cases hx : x ∈ e <;> simp [hx, Nat.add_comm]

private lemma incCount_append (es₁ es₂ : List (Sym2 V)) (x : V) :
    incCount (es₁ ++ es₂) x = incCount es₁ x + incCount es₂ x := by
  unfold incCount
  rw [List.filter_append, List.length_append]

private lemma incCount_flatMap {α : Type} (L : List α) (f : α → List (Sym2 V)) (x : V) :
    incCount (L.flatMap f) x = (L.map (fun a => incCount (f a) x)).sum := by
  induction L with
  | nil => simp [incCount]
  | cons a t ih =>
    simp only [List.flatMap_cons, incCount_append, List.map_cons, List.sum_cons, ih]

private lemma incCount_perm {es₁ es₂ : List (Sym2 V)} (h : es₁.Perm es₂) (x : V) :
    incCount es₁ x = incCount es₂ x := by
  unfold incCount
  exact (h.filter _).length_eq

/-- For a nodup list `p` of length ≥ 2, the incidence count of `x` in `pathEdges p` is:
`1` if `x` is an endpoint, `2` if `x` is internal, `0` if `x ∉ p`. -/
private lemma incCount_pathEdges {p : List V} (hlen : 2 ≤ p.length) (hnodup : p.Nodup) (x : V) :
    incCount (pathEdges p) x =
      (if x = p.head (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      (if x = p.getLast (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      (if x ∈ p ∧ x ≠ p.head (by intro h; rw [h] at hlen; simp at hlen) ∧
          x ≠ p.getLast (by intro h; rw [h] at hlen; simp at hlen) then 2 else 0) := by
  induction p with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      rcases List.nodup_cons.mp hnodup with ⟨ha_not, hbr_nodup⟩
      cases r with
      | nil =>
        have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
        simp only [pathEdges_cons_cons, pathEdges_singleton, incCount_cons, incCount_nil,
          List.head_cons, List.getLast_cons (List.cons_ne_nil b []), List.getLast_singleton,
          Sym2.mem_iff, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hxa : x = a
        · subst hxa; simp [hab]
        · by_cases hxb : x = b
          · subst hxb; simp [Ne.symm hab]
          · simp [hxa, hxb]
      | cons c rest =>
        have hbr_len : 2 ≤ (b :: c :: rest).length := by simp
        have hih := ih hbr_len hbr_nodup
        rw [pathEdges_cons_cons, incCount_cons, hih]
        have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
        have ha_not_cr : a ∉ c :: rest := fun h => ha_not (List.mem_cons_of_mem _ h)
        have hb_not_cr : b ∉ c :: rest := (List.nodup_cons.mp hbr_nodup).1
        have ha_last : a ≠ (c :: rest).getLast (List.cons_ne_nil c rest) :=
          fun h => ha_not_cr (h ▸ List.getLast_mem _)
        have hb_last : b ≠ (c :: rest).getLast (List.cons_ne_nil c rest) :=
          fun h => hb_not_cr (h ▸ List.getLast_mem _)
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b (c :: rest)),
          List.getLast_cons (List.cons_ne_nil c rest), Sym2.mem_iff, List.mem_cons]
        by_cases hxa : x = a
        · subst hxa
          simp [hab, ha_last]
          exact ⟨fun h => ha_not_cr (h ▸ List.mem_cons_self),
            fun h => ha_not_cr (List.mem_cons_of_mem _ h)⟩
        · by_cases hxb : x = b
          · subst hxb
            simp [Ne.symm hab, hb_last]
          · by_cases hxl : x = (c :: rest).getLast (List.cons_ne_nil c rest)
            · subst hxl
              simp [Ne.symm ha_last, Ne.symm hb_last]
            · by_cases hxm : x ∈ c :: rest
              · simp [hxa, hxb, hxl]
              · simp [hxa, hxb, hxl]

/-- For a simple cycle `c`, every vertex has even incidence count (0 or 2). -/
private lemma even_incCount_cycleEdges {c : List V} (hlen : 3 ≤ c.length) (hnodup : c.Nodup)
    (x : V) : Even (incCount (cycleEdges c) x) := by
  cases c with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      have hne : a :: b :: r ≠ [] := List.cons_ne_nil _ _
      have hbr : b :: r ≠ [] := List.cons_ne_nil _ _
      have hlen2 : 2 ≤ (a :: b :: r).length := by omega
      have hne_al : a ≠ (b :: r).getLast hbr := by
        rcases List.nodup_cons.mp hnodup with ⟨ha_not, _⟩
        exact fun h => ha_not (h ▸ List.getLast_mem _)
      simp only [cycleEdges, incCount_append, incCount_cons, incCount_nil, Sym2.mem_iff]
      rw [incCount_pathEdges hlen2 hnodup x]
      simp only [List.head_cons, List.getLast_cons hbr]
      by_cases hxa : x = a
      · subst hxa; simp [hne_al]
      · by_cases hxl : x = (b :: r).getLast hbr
        · subst hxl; simp [Ne.symm hne_al]
        · by_cases hxm : x ∈ a :: b :: r
          · simp [hxa, hxl, hxm]
          · simp [hxa, hxl, hxm]

/-- Whether a path `p` (assumed length ≥ 2) has `x` as its left (`false`) or right (`true`) endpoint. -/
private def pathEnd (p : List V) (hp : p ≠ []) (side : Bool) : V :=
  if side then p.getLast hp else p.head hp

/-- Number of path-ends of `P` located at vertex `x`. -/
def endCount (P : List (List V)) (x : V) : ℕ :=
  (P.map (fun p =>
    match p with
    | [] => 0
    | a :: t => (if x = a then 1 else 0) + (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0))).sum

private lemma endCount_eq_card_ends (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (x : V) :
    endCount P x = (Finset.univ.filter (fun ps : Fin P.length × Bool =>
      pathEnd (P[ps.1.val]'ps.1.isLt)
        (by have := hP _ (List.getElem_mem ps.1.isLt); intro h; rw [h] at this; simp at this)
        ps.2 = x)).card := by
  induction P with
  | nil => simp [endCount]
  | cons p ps ih =>
    have hp2 : 2 ≤ p.length := hP p List.mem_cons_self
    have hps2 : ∀ q ∈ ps, 2 ≤ q.length := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    cases p with
    | nil => simp at hp2
    | cons a t =>
      change ((if x = a then 1 else 0) +
        (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) + endCount ps x = _
      rw [ih hps2]
      have hcard :
          (Finset.univ.filter (fun q : Fin ((a :: t) :: ps).length × Bool =>
            pathEnd (((a :: t) :: ps)[q.1.val]'q.1.isLt)
              (by have := hP _ (List.getElem_mem q.1.isLt); intro h; rw [h] at this; simp at this)
              q.2 = x)).card =
          ((if x = a then 1 else 0) +
            (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
          (Finset.univ.filter (fun q : Fin ps.length × Bool =>
            pathEnd (ps[q.1.val]'q.1.isLt)
              (by have := hps2 _ (List.getElem_mem q.1.isLt); intro h; rw [h] at this; simp at this)
              q.2 = x)).card := by
        rw [Finset.card_filter, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        change (∑ i : Fin (ps.length + 1), ∑ b : Bool,
          if pathEnd (((a :: t) :: ps)[i.val]'i.isLt) _ b = x then 1 else 0) = _
        rw [Fin.sum_univ_succ, Fintype.sum_prod_type]
        congr 1
        · simp only [Fin.val_zero, List.getElem_cons_zero, Fintype.sum_bool, pathEnd,
            List.head_cons, ↓reduceIte]
          by_cases h1 : x = a <;> by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
            simp [h1, h2, eq_comm, Nat.add_comm]
      exact hcard.symm

/-- Incidence count of `x` in `G.edgeFinset.val` equals `G.degree x`. -/
private lemma incCount_edgeFinset [Fintype V] (G : SimpleGraph V) (es : List (Sym2 V))
    (hes : (es : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val) (x : V) :
    incCount es x = G.degree x := by
  have h1 : (incCount es x : ℕ) =
      (Multiset.filter (fun e : Sym2 V => x ∈ e) (es : Multiset (Sym2 V))).card := by
    unfold incCount
    rw [Multiset.filter_coe, Multiset.coe_card]
  rw [h1, hes]
  have h2 : (Multiset.filter (fun e : Sym2 V => x ∈ e) G.edgeSet.toFinite.toFinset.val).card =
      (G.edgeSet.toFinite.toFinset.filter (fun e : Sym2 V => x ∈ e)).card := rfl
  rw [h2]
  have h3 : G.edgeSet.toFinite.toFinset.filter (fun e : Sym2 V => x ∈ e) = G.incidenceFinset x := by
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [h3, SimpleGraph.card_incidenceFinset_eq_degree]

/-- Degree parity in any valid decomposition: `G.degree x ≡ endCount P x (mod 2)`. -/
lemma degree_parity_endCount [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) (x : V) :
    G.degree x % 2 = endCount P x % 2 := by
  rw [← incCount_edgeFinset G (decompEdgeList P C) hD.2.2 x]
  unfold decompEdgeList
  rw [incCount_append, incCount_flatMap, incCount_flatMap]
  have hCeven : Even (C.map (fun c => incCount (cycleEdges c) x)).sum := by
    have hall : ∀ c ∈ C, Even (incCount (cycleEdges c) x) := fun c hc =>
      even_incCount_cycleEdges (hD.2.1 c hc).1 (hD.2.1 c hc).2.1 x
    clear hD
    induction C with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hall c List.mem_cons_self).add (ih fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
  have hPmod : (P.map (fun p => incCount (pathEdges p) x)).sum % 2 = endCount P x % 2 := by
    have hall : ∀ p ∈ P, IsLPath G p := hD.1
    clear hD hCeven
    induction P with
    | nil => simp [endCount]
    | cons p ps ih =>
      have hp := hall p List.mem_cons_self
      have hps := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      cases p with
      | nil => exact absurd hp.1 (by simp)
      | cons a t =>
        change (incCount (pathEdges (a :: t)) x +
          (ps.map (fun p => incCount (pathEdges p) x)).sum) % 2 =
          (((if x = a then 1 else 0) +
            (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
            endCount ps x) % 2
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        simp only [List.head_cons] at hinc
        have hhead_mod : incCount (pathEdges (a :: t)) x % 2 =
            ((if x = a then 1 else 0) +
              (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) % 2 := by
          rw [hinc]
          by_cases h1 : x = a <;>
            by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
            by_cases h3 : x ∈ a :: t <;>
            simp [h1, h2, h3]
        omega
  rcases hCeven with ⟨k, hk⟩
  omega

/-- Every odd-degree vertex has at least one path endpoint in any valid decomposition. -/
lemma endCount_pos_of_odd_degree [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) {x : V} (hodd : Odd (G.degree x)) :
    1 ≤ endCount P x := by
  have hpar := degree_parity_endCount hD x
  rcases hodd with ⟨k, hk⟩
  omega

/-- In any valid decomposition, the combined edge list is duplicate-free (`Nodup`). -/
private lemma decompEdgeList_nodup [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) : (decompEdgeList P C).Nodup := by
  rw [← Multiset.coe_nodup, hD.2.2]
  exact G.edgeSet.toFinite.toFinset.nodup

/-- Splitting a path `p` at an internal vertex `v`: `p = L ++ v :: R` with `L ≠ []` and `R ≠ []`. -/
private lemma split_internal_vertex {p : List V} (hne : p ≠ [])
    {v : V} (hv : v ∈ p) (hhead : v ≠ p.head hne) (hlast : v ≠ p.getLast hne) :
    ∃ L R : List V, L ≠ [] ∧ R ≠ [] ∧ p = L ++ v :: R := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hv
  refine ⟨L, R, ?_, ?_, rfl⟩
  · intro hL; subst hL; exact hhead rfl
  · intro hR; subst hR
    have : (L ++ [v]).getLast hne = v := List.getLast_append_singleton L
    exact hlast this.symm

private lemma pathEdges_cons_ne_nil (v : V) (R : List V) (hR : R ≠ []) :
    pathEdges (v :: R) = s(v, R.head hR) :: pathEdges R := by
  cases R with
  | nil => exact absurd rfl hR
  | cons r0 rs => rfl

/-- Reversing the left half `L` of `L ++ v :: R` keeps `Nodup`, keeps the same right half,
and replaces edge `s(L.getLast, v)` with `s(L.head, v)` in the edge multiset. -/
private lemma rotate_left_edges (L R : List V) (hL : L ≠ []) (v : V) :
    (pathEdges (L.reverse ++ v :: R) : Multiset (Sym2 V)) + {s(L.getLast hL, v)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(L.head hL, v)} := by
  have hLr : L.reverse ≠ [] := by simpa using hL
  rw [pathEdges_append_cons L.reverse v R, pathEdges_append_cons L v R]
  rw [pathEdges_snoc L.reverse hLr v, pathEdges_snoc L hL v]
  have hlast_rev : L.reverse.getLast hLr = L.head hL := List.getLast_reverse hLr
  rw [hlast_rev]
  have hperm : (pathEdges L.reverse : Multiset (Sym2 V)) = (pathEdges L : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm L)
  simp only [← Multiset.coe_add, hperm, Multiset.coe_singleton]
  ac_rfl

/-- Reversing the right half `R` of `L ++ v :: R` replaces edge `s(v, R.head)` with `s(v, R.getLast)`. -/
private lemma rotate_right_edges (L R : List V) (hR : R ≠ []) (v : V) :
    (pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(v, R.head hR)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(v, R.getLast hR)} := by
  have hRr : R.reverse ≠ [] := by simpa using hR
  rw [pathEdges_append_cons L v R.reverse, pathEdges_append_cons L v R]
  rw [pathEdges_cons_ne_nil v R hR, pathEdges_cons_ne_nil v R.reverse hRr, List.head_reverse hRr]
  have hperm : (pathEdges R.reverse : Multiset (Sym2 V)) = (pathEdges R : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm R)
  have hcons1 : ((s(v, R.getLast hR) :: pathEdges R.reverse : List (Sym2 V)) : Multiset (Sym2 V)) =
      {s(v, R.getLast hR)} + (pathEdges R.reverse : Multiset (Sym2 V)) := by
    rw [Multiset.singleton_add]; rfl
  have hcons2 : ((s(v, R.head hR) :: pathEdges R : List (Sym2 V)) : Multiset (Sym2 V)) =
      {s(v, R.head hR)} + (pathEdges R : Multiset (Sym2 V)) := by
    rw [Multiset.singleton_add]; rfl
  simp only [← Multiset.coe_add, hcons1, hcons2, hperm]
  ac_rfl

/-- Reversing both halves `L` and `R` simultaneously replaces `{s(L.getLast, v), s(v, R.head)}`
with `{s(L.head, v), s(v, R.getLast)}`. -/
private lemma rotate_both_edges (L R : List V) (hL : L ≠ []) (hR : R ≠ []) (v : V) :
    (pathEdges (L.reverse ++ v :: R.reverse) : Multiset (Sym2 V)) +
        {s(L.getLast hL, v)} + {s(v, R.head hR)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) +
        {s(L.head hL, v)} + {s(v, R.getLast hR)} := by
  have h1 := rotate_left_edges L R.reverse hL v
  have h2 := rotate_right_edges L R hR v
  calc
    (pathEdges (L.reverse ++ v :: R.reverse) : Multiset (Sym2 V)) +
        {s(L.getLast hL, v)} + {s(v, R.head hR)}
      = ((pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(L.head hL, v)}) +
        {s(v, R.head hR)} := by rw [h1]
    _ = ((pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(v, R.head hR)}) +
        {s(L.head hL, v)} := by ac_rfl
    _ = ((pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(v, R.getLast hR)}) +
        {s(L.head hL, v)} := by rw [h2]
    _ = (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) +
        {s(L.head hL, v)} + {s(v, R.getLast hR)} := by ac_rfl

private lemma nodup_rotate_sides {L R : List V} {v : V}
    (h : (L ++ v :: R).Nodup) (revL revR : Bool) :
    ((if revL then L.reverse else L) ++ v :: (if revR then R.reverse else R)).Nodup := by
  rw [List.nodup_append] at h ⊢
  rcases h with ⟨hL, hvR, hdisj⟩
  rcases List.nodup_cons.mp hvR with ⟨hv_not, hR⟩
  refine ⟨?_, ?_, ?_⟩
  · cases revL <;> simpa using hL
  · rw [List.nodup_cons]
    cases revR <;> simp [hv_not, hR]
  · intro a ha b hb
    have ha' : a ∈ L := by cases revL <;> simpa using ha
    have hb' : b ∈ v :: R := by cases revR <;> simpa using hb
    exact hdisj a ha' b hb'

end

end ParityAndSplitting

/- Section 3: Rotation Graph, Predecessor Uniqueness, Disjoint Reachability, and Chains -/
section RotationGraph

open scoped Classical

variable {V : Type}

private lemma split_unique_of_nodup {L₁ R₁ L₂ R₂ : List V} {v : V}
    (hnodup : (L₁ ++ v :: R₁).Nodup) (heq : L₁ ++ v :: R₁ = L₂ ++ v :: R₂) :
    L₁ = L₂ ∧ R₁ = R₂ := by
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (L₁ ++ v :: R₁)[L₁.length]'(by simp) = (L₂ ++ v :: R₂)[L₁.length]'(by simp; omega) := by
        simp only [heq]
      rw [List.getElem_append_right (Nat.le_refl _)] at hget
      rw [List.getElem_append_left hlt] at hget
      simp only [Nat.sub_self, List.getElem_cons_zero] at hget
      have hvL₂ : v ∈ L₂ := by rw [hget]; exact List.getElem_mem hlt
      rw [heq, List.nodup_append] at hnodup
      exact hnodup.2.2 v hvL₂ v List.mem_cons_self rfl
    · have hget : (L₁ ++ v :: R₁)[L₂.length]'(by simp; omega) = (L₂ ++ v :: R₂)[L₂.length]'(by simp) := by
        simp only [heq]
      rw [List.getElem_append_left hgt] at hget
      rw [List.getElem_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem_cons_zero] at hget
      have hvL₁ : v ∈ L₁ := by rw [← hget]; exact List.getElem_mem hgt
      rw [List.nodup_append] at hnodup
      exact hnodup.2.2 v hvL₁ v List.mem_cons_self rfl
  have ⟨hL, hvR⟩ := List.append_inj heq hlen
  exact ⟨hL, List.cons.inj hvR |>.2⟩

private lemma nodup_flatMap_getElem_eq {α β : Type} {L : List α} {f : α → List β}
    (hnd : (L.flatMap f).Nodup) {i j : Fin L.length} {x : β}
    (hi : x ∈ f (L[i.val]'i.isLt)) (hj : x ∈ f (L[j.val]'j.isLt)) :
    i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [Fin.val_zero, List.getElem_cons_zero] at hi
        simp only [Fin.val_succ, List.getElem_cons_succ] at hj
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[j'.val]'j'.isLt, List.getElem_mem j'.isLt, hj⟩
        exact absurd rfl (hnd.2.2 x hi x hmem)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi
        simp only [Fin.val_zero, List.getElem_cons_zero] at hj
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[i'.val]'i'.isLt, List.getElem_mem i'.isLt, hi⟩
        exact absurd rfl (hnd.2.2 x hj x hmem)
      | succ j' =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi hj
        congr 1
        exact ih hnd.2.1 hi hj

/-- `v` is strictly internal to path `p`. -/
private def isInternal (p : List V) (v : V) : Prop :=
  v ∈ p ∧ ∀ h : p ≠ [], v ≠ p.head h ∧ v ≠ p.getLast h

private lemma isInternal_ne_nil {p : List V} {v : V} (h : isInternal p v) : p ≠ [] := by
  intro hp; subst hp; simp [isInternal] at h

private noncomputable def splitAtV (p : List V) (v : V) (h : isInternal p v) : List V × List V :=
  let hne := isInternal_ne_nil h
  let hex := split_internal_vertex hne h.1 (h.2 hne).1 (h.2 hne).2
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private lemma splitAtV_spec (p : List V) (v : V) (h : isInternal p v) :
    (splitAtV p v h).1 ≠ [] ∧ (splitAtV p v h).2 ≠ [] ∧
    p = (splitAtV p v h).1 ++ v :: (splitAtV p v h).2 := by
  unfold splitAtV
  exact Classical.choose_spec (Classical.choose_spec
    (split_internal_vertex (isInternal_ne_nil h) h.1 (h.2 (isInternal_ne_nil h)).1 (h.2 (isInternal_ne_nil h)).2))

private lemma splitAtV_left_ne (p : List V) (v : V) (h : isInternal p v) : (splitAtV p v h).1 ≠ [] :=
  (splitAtV_spec p v h).1

private lemma splitAtV_right_ne (p : List V) (v : V) (h : isInternal p v) : (splitAtV p v h).2 ≠ [] :=
  (splitAtV_spec p v h).2.1

private lemma splitAtV_eq (p : List V) (v : V) (h : isInternal p v) :
    p = (splitAtV p v h).1 ++ v :: (splitAtV p v h).2 :=
  (splitAtV_spec p v h).2.2

private lemma length_ge_two_ne_nil {p : List V} (h : 2 ≤ p.length) : p ≠ [] := by
  intro hp; subst hp; simp at h

/-- Endpoint of path `P[e.1]` on side `e.2` (`false` = head, `true` = getLast). -/
private def endPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length)
    (e : Fin P.length × Bool) : V :=
  pathEnd (P[e.1.val]'e.1.isLt) (length_ge_two_ne_nil (hP _ (List.getElem_mem e.1.isLt))) e.2

/-- Opposite endpoint of path `P[e.1]` from side `e.2`. -/
private def otherEndPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length)
    (e : Fin P.length × Bool) : V :=
  endPt P hP (e.1, !e.2)

private lemma endPt_ne_otherEndPt {P : List (List V)} {hP : ∀ p ∈ P, 2 ≤ p.length}
    (hnd : ∀ p ∈ P, p.Nodup) (e : Fin P.length × Bool) :
    endPt P hP e ≠ otherEndPt P hP e := by
  have hpnd := hnd _ (List.getElem_mem e.1.isLt)
  have hplen := hP _ (List.getElem_mem e.1.isLt)
  have hhead_ne_last_aux : ∀ (p : List V) (h2 : 2 ≤ p.length), p.Nodup →
      p.head (length_ge_two_ne_nil h2) ≠ p.getLast (length_ge_two_ne_nil h2) := by
    intro p h2 hndp
    cases p with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b r =>
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
        intro heq
        have hmem : a ∈ b :: r := by rw [heq]; exact List.getLast_mem _
        exact (List.nodup_cons.mp hndp).1 hmem
  have hhead_ne_last := hhead_ne_last_aux (P[e.1.val]'e.1.isLt) hplen hpnd
  cases hb : e.2 <;> simp [endPt, otherEndPt, pathEnd, hb, hhead_ne_last, Ne.symm hhead_ne_last]

private lemma endCount_eq_card_endPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (x : V) :
    endCount P x = (Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP e = x)).card :=
  endCount_eq_card_ends P hP x

/-- Target vertex of the rotation arc out of path-end `e` around pivot `v` (if `v` is internal). -/
private noncomputable def arcTarget (P : List (List V)) (v : V)
    (e : Fin P.length × Bool) : Option V :=
  let p := P[e.1.val]'e.1.isLt
  if h : isInternal p v then
    let lr := splitAtV p v h
    if e.2 then some (lr.2.head (splitAtV_right_ne p v h))
    else some (lr.1.getLast (splitAtV_left_ne p v h))
  else none

private lemma arcTarget_isSome_iff (P : List (List V)) (v : V) (e : Fin P.length × Bool) :
    (arcTarget P v e).isSome ↔ isInternal (P[e.1.val]'e.1.isLt) v := by
  unfold arcTarget
  by_cases h : isInternal (P[e.1.val]'e.1.isLt) v
  · cases e.2 <;> simp [h]
  · simp [h]

private lemma arcTarget_eq_some_internal {P : List (List V)} {v : V} {e : Fin P.length × Bool}
    {y : V} (h : arcTarget P v e = some y) :
    isInternal (P[e.1.val]'e.1.isLt) v := by
  have : (arcTarget P v e).isSome := by simp [h]
  exact (arcTarget_isSome_iff P v e).mp this

private lemma arcTarget_edge_mem {P : List (List V)} {v : V} {e : Fin P.length × Bool}
    {y : V} (h : arcTarget P v e = some y) :
    s(v, y) ∈ pathEdges (P[e.1.val]'e.1.isLt) := by
  have hint := arcTarget_eq_some_internal h
  unfold arcTarget at h
  simp only [hint, ↓reduceDIte] at h
  have hpeq := splitAtV_eq (P[e.1.val]'e.1.isLt) v hint
  have hLne := splitAtV_left_ne (P[e.1.val]'e.1.isLt) v hint
  have hRne := splitAtV_right_ne (P[e.1.val]'e.1.isLt) v hint
  rw [hpeq, pathEdges_append_cons]
  cases hb : e.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [pathEdges_snoc _ hLne v]
    simp [Sym2.eq_swap]
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [pathEdges_cons_ne_nil v _ hRne]
    simp

private lemma arcTarget_adj {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {v : V} {e : Fin P.length × Bool} {y : V}
    (h : arcTarget P v e = some y) : G'.Adj v y := by
  have hmem := arcTarget_edge_mem h
  have hp := hP _ (List.getElem_mem e.1.isLt)
  exact hp.2.2 _ hmem

private lemma arcTarget_ne_v {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {v : V} {e : Fin P.length × Bool} {y : V}
    (h : arcTarget P v e = some y) : y ≠ v :=
  (arcTarget_adj hP h).ne.symm

/-- Predecessor uniqueness in the rotation graph `H`: at most one path-end maps to any vertex `y`. -/
private lemma arcTarget_inj [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {v : V} {e₁ e₂ : Fin P.length × Bool} {y : V}
    (h₁ : arcTarget P v e₁ = some y) (h₂ : arcTarget P v e₂ = some y) :
    e₁ = e₂ := by
  have hnd_all := decompEdgeList_nodup hD
  unfold decompEdgeList at hnd_all
  have hnd_P : (P.flatMap pathEdges).Nodup := (List.nodup_append.mp hnd_all).1
  have he₁ := arcTarget_edge_mem h₁
  have he₂ := arcTarget_edge_mem h₂
  have hidx : e₁.1 = e₂.1 := nodup_flatMap_getElem_eq hnd_P he₁ he₂
  rcases e₁ with ⟨i₁, b₁⟩
  rcases e₂ with ⟨i₂, b₂⟩
  simp only at hidx
  subst hidx
  have hint := arcTarget_eq_some_internal h₁
  have hpnd : (P[i₁.val]'i₁.isLt).Nodup := (hD.1 _ (List.getElem_mem i₁.isLt)).2.1
  have hpeq := splitAtV_eq (P[i₁.val]'i₁.isLt) v hint
  have hLne := splitAtV_left_ne (P[i₁.val]'i₁.isLt) v hint
  have hRne := splitAtV_right_ne (P[i₁.val]'i₁.isLt) v hint
  rw [hpeq, List.nodup_append] at hpnd
  have hLR_ne : (splitAtV (P[i₁.val]'i₁.isLt) v hint).1.getLast hLne ≠
      (splitAtV (P[i₁.val]'i₁.isLt) v hint).2.head hRne :=
    hpnd.2.2 _ (List.getLast_mem hLne) _ (List.mem_cons_of_mem v (List.head_mem hRne))
  unfold arcTarget at h₁ h₂
  simp only [hint, ↓reduceDIte] at h₁ h₂
  cases b₁ <;> cases b₂
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hLR_ne
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h₁ h₂
    exact absurd (h₂.trans h₁.symm) hLR_ne
  · rfl

/-- Directed edge `x → y` in the rotation graph `H` around `v`. -/
private def StepEdge (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) (x y : V) : Prop :=
  ∃ e : Fin P.length × Bool, endPt P hP e = x ∧ arcTarget P v e = some y

/-- Reachability `w →* x` in the rotation graph `H`. -/
private def Reachable (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) : V → V → Prop :=
  Relation.ReflTransGen (StepEdge P hP v)

private lemma stepEdge_left_unique [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP : ∀ p ∈ P, 2 ≤ p.length} {v a₁ a₂ y : V}
    (h₁ : StepEdge P hP v a₁ y) (h₂ : StepEdge P hP v a₂ y) : a₁ = a₂ := by
  rcases h₁ with ⟨e₁, he₁, ht₁⟩
  rcases h₂ with ⟨e₂, he₂, ht₂⟩
  have heq := arcTarget_inj hD ht₁ ht₂
  subst heq
  exact he₁.symm.trans he₂

/-- Reachable sets from distinct sources `w₁, w₂` (non-neighbors of `v` in `G'`) are disjoint. -/
private lemma reachable_disjoint [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP : ∀ p ∈ P, 2 ≤ p.length} {v w₁ w₂ x : V}
    (hw₁ : ¬ G'.Adj v w₁) (hw₂ : ¬ G'.Adj v w₂)
    (hr₁ : Reachable P hP v w₁ x) (hr₂ : Reachable P hP v w₂ x) : w₁ = w₂ := by
  induction hr₁ with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail hr₂ with rfl | ⟨u, _, e, _, ht⟩
    · rfl
    · exact absurd (arcTarget_adj hD.1 ht) hw₁
  | tail _ hstep₁ ih =>
    rcases Relation.ReflTransGen.cases_tail hr₂ with rfl | ⟨u', hr₂', hstep₂⟩
    · rcases hstep₁ with ⟨e, _, ht⟩
      exact absurd (arcTarget_adj hD.1 ht) hw₂
    · have hu : _ = u' := stepEdge_left_unique hD hstep₁ hstep₂
      subst hu
      exact ih hr₂'

private lemma reachable_ne_v {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w x : V}
    (hwv : w ≠ v) (hr : Reachable P hP2 v w x) : x ≠ v := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨_, _, _, _, ht⟩
  · exact hwv
  · exact arcTarget_ne_v hP ht

/-- Every source `w` whose reachable set has `endCount P x ≥ 1` reaches a stopping path-end. -/
private lemma exists_stopping_reachable [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w : V}
    (hw : ¬ G'.Adj v w)
    (hend : ∀ x, Reachable P hP2 v w x → 1 ≤ endCount P x) :
    ∃ x, Reachable P hP2 v w x ∧ ∃ e : Fin P.length × Bool,
      endPt P hP2 e = x ∧ ¬ isInternal (P[e.1.val]'e.1.isLt) v := by
  by_contra hno
  push Not at hno
  let Rw : Finset V := Finset.univ.filter (fun x => Reachable P hP2 v w x)
  let Ew : Finset (Fin P.length × Bool) := Finset.univ.filter (fun e => endPt P hP2 e ∈ Rw)
  have hw_mem : w ∈ Rw := by
    simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hRw_le_Ew : Rw.card ≤ Ew.card := by
    have hcard_Ew : Ew.card = ∑ x ∈ Rw, (Finset.univ.filter (fun e : Fin P.length × Bool =>
        endPt P hP2 e = x)).card := by
      have hbi : Ew = Rw.biUnion (fun x => Finset.univ.filter (fun e : Fin P.length × Bool =>
          endPt P hP2 e = x)) := by
        ext e; simp [Ew]
      rw [hbi, Finset.card_biUnion]
      intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hxy (h1.symm.trans h2)
    rw [hcard_Ew]
    calc
      Rw.card = ∑ _x ∈ Rw, 1 := by simp
      _ ≤ ∑ x ∈ Rw, endCount P x := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hend x hx
      _ = ∑ x ∈ Rw, (Finset.univ.filter (fun e : Fin P.length × Bool =>
            endPt P hP2 e = x)).card := by
        apply Finset.sum_congr rfl
        intro x _
        exact endCount_eq_card_endPt P hP2 x
  have hEw_le : Ew.card ≤ (Rw.erase w).card := by
    let f : Fin P.length × Bool → V := fun e => (arcTarget P v e).getD w
    have hmaps : ∀ e ∈ Ew, f e ∈ Rw.erase w := by
      intro e he
      simp only [Ew, Rw, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hint : isInternal (P[e.1.val]'e.1.isLt) v := hno (endPt P hP2 e) he e rfl
      have hisSome : (arcTarget P v e).isSome := (arcTarget_isSome_iff P v e).mpr hint
      rcases Option.isSome_iff_exists.mp hisSome with ⟨y, hy⟩
      have hfy : f e = y := by simp [f, hy]
      rw [hfy, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hyw; subst hyw; exact hw (arcTarget_adj hD.1 hy)
      · simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.ReflTransGen.tail he ⟨e, rfl, hy⟩
    have hinj : Set.InjOn f Ew := by
      intro e₁ he₁ e₂ he₂ hfeq
      rw [Finset.mem_coe] at he₁ he₂
      simp only [Ew, Rw, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      have hint₁ := hno (endPt P hP2 e₁) he₁ e₁ rfl
      have hint₂ := hno (endPt P hP2 e₂) he₂ e₂ rfl
      rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v e₁).mpr hint₁) with ⟨y₁, hy₁⟩
      rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v e₂).mpr hint₂) with ⟨y₂, hy₂⟩
      have hy12 : y₁ = y₂ := by simpa [f, hy₁, hy₂] using hfeq
      subst hy12
      exact arcTarget_inj hD hy₁ hy₂
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have herase : (Rw.erase w).card + 1 = Rw.card := Finset.card_erase_add_one hw_mem
  omega

private lemma not_isInternal_iff_not_mem_or_otherEnd {P : List (List V)}
    {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v : V} {e : Fin P.length × Bool}
    (hne : endPt P hP2 e ≠ v) :
    ¬ isInternal (P[e.1.val]'e.1.isLt) v ↔
      v ∉ (P[e.1.val]'e.1.isLt) ∨ v = otherEndPt P hP2 e := by
  have hpne := length_ge_two_ne_nil (hP2 _ (List.getElem_mem e.1.isLt))
  constructor
  · intro hni
    by_cases hmem : v ∈ P[e.1.val]'e.1.isLt
    · right
      unfold isInternal at hni
      by_cases hh : v = (P[e.1.val]'e.1.isLt).head hpne
      · cases hb : e.2
        · simp [endPt, pathEnd, hb] at hne
          exact absurd hh.symm hne
        · simp [otherEndPt, endPt, pathEnd, hb, hh]
      · have hl : v = (P[e.1.val]'e.1.isLt).getLast hpne := by
          by_contra hnl
          exact hni ⟨hmem, fun _ => ⟨hh, hnl⟩⟩
        cases hb : e.2
        · simp [otherEndPt, endPt, pathEnd, hb, hl]
        · simp [endPt, pathEnd, hb] at hne
          exact absurd hl.symm hne
    · exact Or.inl hmem
  · intro h hint
    rcases h with hnot | hoth
    · exact hnot hint.1
    · rcases hint.2 hpne with ⟨hh, hl⟩
      cases hb : e.2
      · simp [otherEndPt, endPt, pathEnd, hb] at hoth
        exact hl hoth
      · simp [otherEndPt, endPt, pathEnd, hb] at hoth
        exact hh hoth

/-- If a stopping path-end `e` reachable from `w` has `v` as its opposite endpoint,
then `P[e.1]` has length at least 3 (so closing it with `s(v, endPt e)` gives a valid cycle). -/
private lemma stopping_length_ge_three [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w : V}
    (hw : ¬ G'.Adj v w) {e : Fin P.length × Bool}
    (hr : Reachable P hP2 v w (endPt P hP2 e))
    (hni : ¬ isInternal (P[e.1.val]'e.1.isLt) v)
    (hoth : v = otherEndPt P hP2 e) :
    3 ≤ (P[e.1.val]'e.1.isLt).length := by
  have hlen2 := hP2 _ (List.getElem_mem e.1.isLt)
  by_contra hlt
  have hlen_eq : (P[e.1.val]'e.1.isLt).length = 2 := by omega
  have hmem_edge : s(v, endPt P hP2 e) ∈ pathEdges (P[e.1.val]'e.1.isLt) := by
    cases hp : P[e.1.val]'e.1.isLt with
    | nil => simp [hp] at hlen_eq
    | cons a t =>
      cases t with
      | nil => simp [hp] at hlen_eq
      | cons b r =>
        cases r with
        | cons c r' => simp [hp] at hlen_eq
        | nil =>
          cases hb : e.2
          · have h1 : endPt P hP2 e = a := by simp [endPt, pathEnd, hb, hp]
            have h2 : otherEndPt P hP2 e = b := by simp [otherEndPt, endPt, pathEnd, hb, hp]
            rw [h1, hoth, h2]
            simp [pathEdges, Sym2.eq_swap]
          · have h1 : endPt P hP2 e = b := by simp [endPt, pathEnd, hb, hp]
            have h2 : otherEndPt P hP2 e = a := by simp [otherEndPt, endPt, pathEnd, hb, hp]
            rw [h1, hoth, h2]
            simp [pathEdges]
  rcases Relation.ReflTransGen.cases_tail hr with hweq | ⟨_, _, e', _, ht'⟩
  · rw [hweq] at hmem_edge
    have hp := hD.1 _ (List.getElem_mem e.1.isLt)
    exact hw (hp.2.2 _ hmem_edge)
  · have hmem' := arcTarget_edge_mem ht'
    have hnd_P : (P.flatMap pathEdges).Nodup :=
      (List.nodup_append.mp (decompEdgeList_nodup hD)).1
    have hidx : e.1 = e'.1 := nodup_flatMap_getElem_eq hnd_P hmem_edge hmem'
    have hint' := arcTarget_eq_some_internal ht'
    rw [← hidx] at hint'
    exact hni hint'

/-- Two-source stopping variant: if `endCount P v ≤ 1`, at least one of two distinct sources
reaches a stopping path-end whose path completely avoids `v`. -/
private lemma exists_stopping_avoid_v_of_two_sources [Fintype V] {G' : SimpleGraph V}
    {P C : List (List V)} (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w₁ w₂ : V} (hwne : w₁ ≠ w₂) (hw₁v : w₁ ≠ v) (hw₂v : w₂ ≠ v)
    (hw₁ : ¬ G'.Adj v w₁) (hw₂ : ¬ G'.Adj v w₂)
    (hv_le : endCount P v ≤ 1)
    (hend : ∀ x, (Reachable P hP2 v w₁ x ∨ Reachable P hP2 v w₂ x) → 1 ≤ endCount P x) :
    ∃ w, (w = w₁ ∨ w = w₂) ∧ ∃ x, Reachable P hP2 v w x ∧
      ∃ e : Fin P.length × Bool, endPt P hP2 e = x ∧ v ∉ (P[e.1.val]'e.1.isLt) := by
  obtain ⟨x₁, hr₁, e₁, he₁, hni₁⟩ :=
    exists_stopping_reachable hD hw₁ (fun x hx => hend x (Or.inl hx))
  obtain ⟨x₂, hr₂, e₂, he₂, hni₂⟩ :=
    exists_stopping_reachable hD hw₂ (fun x hx => hend x (Or.inr hx))
  have hx₁v : endPt P hP2 e₁ ≠ v := by rw [he₁]; exact reachable_ne_v hD.1 hw₁v hr₁
  have hx₂v : endPt P hP2 e₂ ≠ v := by rw [he₂]; exact reachable_ne_v hD.1 hw₂v hr₂
  rcases (not_isInternal_iff_not_mem_or_otherEnd hx₁v).mp hni₁ with hnot₁ | hoth₁
  · exact ⟨w₁, Or.inl rfl, x₁, hr₁, e₁, he₁, hnot₁⟩
  · rcases (not_isInternal_iff_not_mem_or_otherEnd hx₂v).mp hni₂ with hnot₂ | hoth₂
    · exact ⟨w₂, Or.inr rfl, x₂, hr₂, e₂, he₂, hnot₂⟩
    · exfalso
      let f₁ : Fin P.length × Bool := (e₁.1, !e₁.2)
      let f₂ : Fin P.length × Bool := (e₂.1, !e₂.2)
      have hf₁ : f₁ ∈ Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoth₁.symm
      have hf₂ : f₂ ∈ Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoth₂.symm
      have hcard_le : (Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v)).card ≤ 1 := by
        rw [← endCount_eq_card_endPt P hP2 v]; exact hv_le
      have hfeq : f₁ = f₂ := Finset.card_le_one.mp hcard_le f₁ hf₁ f₂ hf₂
      have heeq : e₁ = e₂ := by
        rcases e₁ with ⟨i₁, b₁⟩
        rcases e₂ with ⟨i₂, b₂⟩
        simp only [f₁, f₂, Prod.mk.injEq, Bool.not_inj_iff] at hfeq
        exact Prod.ext hfeq.1 hfeq.2
      have hx12 : x₁ = x₂ := by rw [← he₁, ← he₂, heeq]
      subst hx12
      exact hwne (reachable_disjoint hD hw₁ hw₂ hr₁ hr₂)

/-- A valid directed rotation chain from `w` through `arcs` to stopping path-end `stop`. -/
private def ValidChain (P : List (List V)) (hP2 : ∀ p ∈ P, 2 ≤ p.length) (v : V) :
    V → List (Fin P.length × Bool) → Fin P.length × Bool → Prop
  | w, [], stop => endPt P hP2 stop = w ∧ ¬ isInternal (P[stop.1.val]'stop.1.isLt) v
  | w, a :: rest, stop =>
      endPt P hP2 a = w ∧ ∃ y, arcTarget P v a = some y ∧ ValidChain P hP2 v y rest stop

private lemma validChain_verts_reachable {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∀ u ∈ arcs.map (endPt P hP2) ++ [endPt P hP2 stop], Reachable P hP2 v w u := by
  induction arcs generalizing w with
  | nil =>
    intro u hu
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at hu
    rw [hu, hc.1]
    exact Relation.ReflTransGen.refl
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    intro u hu
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · rw [ha_end]; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ⟨a, ha_end, ha_tgt⟩ (ih hrest u hu')

private lemma validChain_arcs_internal {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v := by
  induction arcs generalizing w with
  | nil => intro _ ha; simp at ha
  | cons a rest ih =>
    rcases hc with ⟨_, _, ha_tgt, hrest⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact arcTarget_eq_some_internal ha_tgt
    · exact ih hrest b hb'

private lemma validChain_stop_not_internal {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ¬ isInternal (P[stop.1.val]'stop.1.isLt) v := by
  induction arcs generalizing w with
  | nil => exact hc.2
  | cons _ rest ih =>
    rcases hc with ⟨_, _, _, hrest⟩
    exact ih hrest

private lemma validChain_suffix_of_mem {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w u : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop)
    (hnd : (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup)
    (hu : u ∈ arcs.map (endPt P hP2) ++ [endPt P hP2 stop]) :
    ∃ arcs', ValidChain P hP2 v u arcs' stop ∧
      (arcs'.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  induction arcs generalizing w with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at hu
    refine ⟨[], ?_, List.nodup_singleton _⟩
    exact ⟨hu.symm, hc.2⟩
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨a :: rest, ⟨rfl, y, ha_tgt, hrest⟩, hnd⟩
    · simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
      exact ih hrest hnd.2 hu'

private lemma validChain_to_nodup {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∃ arcs', ValidChain P hP2 v w arcs' stop ∧
      (arcs'.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  induction arcs generalizing w with
  | nil => exact ⟨[], hc, List.nodup_singleton _⟩
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    obtain ⟨rest', hrest', hnd'⟩ := ih hrest
    by_cases hw : w ∈ rest'.map (endPt P hP2) ++ [endPt P hP2 stop]
    · exact validChain_suffix_of_mem hrest' hnd' hw
    · refine ⟨a :: rest', ⟨ha_end, y, ha_tgt, hrest'⟩, ?_⟩
      simp only [List.map_cons, List.cons_append, List.nodup_cons, ha_end]
      exact ⟨hw, hnd'⟩

/-- Every reachable stopping path-end has a vertex-disjoint (`Nodup`) rotation chain. -/
private lemma exists_nodup_chain_of_reachable {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w x : V} (hr : Reachable P hP2 v w x) {stop : Fin P.length × Bool}
    (hstop_end : endPt P hP2 stop = x) (hstop_ni : ¬ isInternal (P[stop.1.val]'stop.1.isLt) v) :
    ∃ arcs : List (Fin P.length × Bool), ValidChain P hP2 v w arcs stop ∧
      (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  have hex : ∃ arcs, ValidChain P hP2 v w arcs stop := by
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], hstop_end, hstop_ni⟩
    | head hstep _ ih =>
      rcases hstep with ⟨a, ha_end, ha_tgt⟩
      rcases ih with ⟨rest, hrest⟩
      exact ⟨a :: rest, ha_end, _, ha_tgt, hrest⟩
  rcases hex with ⟨arcs, harcs⟩
  exact validChain_to_nodup harcs

/-- Telescoping edge multiset balance along a valid rotation chain from `w`. -/
private lemma chain_edges_balance {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ((arcs.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
      Multiset (Sym2 V)) =
    ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
      Multiset (Sym2 V)) + {s(v, w)} := by
  induction arcs generalizing w with
  | nil =>
    simp [hc.1]
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    have hih := ih hrest
    simp only [List.map_cons, List.cons_append, List.filterMap_cons, ha_tgt, Option.map_some,
      ha_end]
    change (s(v, w) ::ₘ
      ((rest.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
        Multiset (Sym2 V))) =
      (s(v, y) ::ₘ ((rest.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) :
        List (Sym2 V)) : Multiset (Sym2 V))) + {s(v, w)}
    rw [hih, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

/-- Telescoping endpoint multiset balance along a valid rotation chain from `w`. -/
private lemma chain_ends_balance {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ((arcs.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V) =
    ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {w} := by
  induction arcs generalizing w with
  | nil =>
    simp [hc.1]
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    have hih := ih hrest
    simp only [List.map_cons, List.cons_append, List.filterMap_cons, ha_tgt, ha_end]
    change (w ::ₘ ((rest.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V)) =
      (y ::ₘ ((rest.filterMap (arcTarget P v) : List V) : Multiset V)) + {w}
    rw [hih, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

end RotationGraph

/- Section 4: Simultaneous Star-Fan Absorption and Single-Edge Extension -/
section SimultaneousAbsorption

open scoped Classical

variable {V : Type}

private lemma filterMap_arcTarget_eq_map {P : List (List V)} {v : V} {β : Type}
    (f : V → β) (arcs : List (Fin P.length × Bool))
    (hall : ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v) :
    arcs.map (fun a => f ((arcTarget P v a).getD v)) =
    arcs.filterMap (fun a => (arcTarget P v a).map f) := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    have hint := hall a List.mem_cons_self
    rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v a).mpr hint) with ⟨y, hy⟩
    simp only [List.map_cons, List.filterMap_cons, hy, Option.getD_some, Option.map_some]
    congr 1
    exact ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))

private lemma filterMap_arcTarget_id_eq_map {P : List (List V)} {v : V}
    (arcs : List (Fin P.length × Bool))
    (hall : ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v) :
    arcs.map (fun a => (arcTarget P v a).getD v) =
    arcs.filterMap (arcTarget P v) := by
  have h := filterMap_arcTarget_eq_map id arcs hall
  simpa using h

private lemma sym2_mk_left_injective (v : V) : Function.Injective (fun w : V => s(v, w)) := by
  intro w₁ w₂ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact h₂.trans h₁

private lemma head_eq_split_left {p : List V} {v : V} (hpne : p ≠ []) (hint : isInternal p v) :
    p.head hpne = (splitAtV p v hint).1.head (splitAtV_left_ne p v hint) := by
  have h : ∀ (q L R : List V) (hq : q ≠ []) (hL : L ≠ []),
      q = L ++ v :: R → q.head hq = L.head hL := by
    rintro _ L R hq hL rfl
    exact List.head_append_of_ne_nil hL
  exact h p _ _ hpne (splitAtV_left_ne p v hint) (splitAtV_eq p v hint)

private lemma getLast_eq_split_right {p : List V} {v : V} (hpne : p ≠ []) (hint : isInternal p v) :
    p.getLast hpne = (splitAtV p v hint).2.getLast (splitAtV_right_ne p v hint) := by
  have h : ∀ (q L R : List V) (hq : q ≠ []) (hR : R ≠ []),
      q = L ++ v :: R → q.getLast hq = R.getLast hR := by
    rintro _ L R hq hR rfl
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v R), List.getLast_cons hR]
  exact h p _ _ hpne (splitAtV_right_ne p v hint) (splitAtV_eq p v hint)

private lemma bool_filter_map_multiset {β : Type} (P : Bool → Prop) [DecidablePred P] (f : Bool → β) :
    (((Finset.univ : Finset Bool).filter P).val.map f) =
    (if P false then {f false} else 0) + (if P true then {f true} else 0) := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv]
  by_cases hf : P false <;> by_cases ht : P true <;>
    simp [hf, ht, Finset.filter_insert, Finset.filter_singleton]

private lemma list_toFinset_val_of_nodup {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) :
    L.toFinset.val = (L : Multiset α) := by
  rw [List.toFinset_val]
  exact Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr hnd)

private lemma multiset_map_eq_sum_singleton {α β : Type} (S : Finset α) (f : α → β) :
    S.val.map f = ∑ x ∈ S, ({f x} : Multiset β) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.sum_insert ha, ← ih,
      Multiset.singleton_add]

private lemma multiset_map_finset_sum {α β γ : Type} (S : Finset α) (m : α → Multiset β) (f : β → γ) :
    (∑ x ∈ S, m x).map f = ∑ x ∈ S, (m x).map f := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

private lemma biUnion_val_of_pairwise_disjoint {α β : Type} [DecidableEq β]
    (S : Finset α) (t : α → Finset β)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (t a) (t b)) :
    (S.biUnion t).val = ∑ a ∈ S, (t a).val := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hd : Disjoint (t a) (s.biUnion t) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    rw [← Finset.disjUnion_eq_union _ _ hd, Finset.disjUnion_val]
    congr 1
    exact ih (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)

private lemma list_finRange_flatMap_multiset {α β : Type} (L : List α) (f : α → List β) :
    ((L.flatMap f : List β) : Multiset β) =
    ∑ i : Fin L.length, ((f (L[i.val]'i.isLt) : List β) : Multiset β) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, ih]
    change ((f a : List β) : Multiset β) + ∑ i : Fin t.length, ((f (t[i.val]'i.isLt) : List β) : Multiset β) =
      ∑ i : Fin (t.length + 1), ((f ((a :: t)[i.val]'i.isLt) : List β) : Multiset β)
    rw [Fin.sum_univ_succ]
    simp

private def sumInl {α β : Type} : Sum α β → Option α
  | Sum.inl a => some a
  | Sum.inr _ => none

private def sumInr {α β : Type} : Sum α β → Option β
  | Sum.inl _ => none
  | Sum.inr b => some b

private lemma filterMap_inl_inr_length {α β : Type} (L : List (Sum α β)) :
    (L.filterMap sumInl).length + (L.filterMap sumInr).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp only [List.filterMap_cons, sumInl, sumInr, List.length_cons] <;> omega

private lemma filterMap_inl_inr_edges {α β γ : Type} (L : List (Sum α β))
    (f : α → List γ) (g : β → List γ) :
    (((L.filterMap sumInl).flatMap f ++ (L.filterMap sumInr).flatMap g :
      List γ) : Multiset γ) =
    ∑ i : Fin L.length,
      ((match L[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | inl a =>
      simp only [List.filterMap_cons, sumInl, sumInr, List.flatMap_cons]
      have hcomm :
          (((f a ++ (xs.filterMap sumInl).flatMap f) ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) =
          ((f a : List γ) : Multiset γ) +
          (((xs.filterMap sumInl).flatMap f ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) := by
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hcomm, ih]
      change ((f a : List γ) : Multiset γ) +
        ∑ i : Fin xs.length,
          ((match xs[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) =
        ∑ i : Fin (xs.length + 1),
          ((match (Sum.inl a :: xs)[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ)
      rw [Fin.sum_univ_succ]
      simp
    | inr b =>
      simp only [List.filterMap_cons, sumInl, sumInr, List.flatMap_cons]
      have hcomm :
          (((xs.filterMap sumInl).flatMap f ++ (g b ++ (xs.filterMap sumInr).flatMap g) :
            List γ) : Multiset γ) =
          ((g b : List γ) : Multiset γ) +
          (((xs.filterMap sumInl).flatMap f ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) := by
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hcomm, ih]
      change ((g b : List γ) : Multiset γ) +
        ∑ i : Fin xs.length,
          ((match xs[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) =
        ∑ i : Fin (xs.length + 1),
          ((match (Sum.inr b :: xs)[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ)
      rw [Fin.sum_univ_succ]
      simp

private lemma sum_fin_bool_multiset {n : ℕ} {β : Type} (A : Finset (Fin n × Bool))
    (f : Fin n × Bool → β) :
    ∑ i : Fin n, (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ A)).val.map
      (fun b => f (i, b))) =
    A.val.map f := by
  rw [multiset_map_eq_sum_singleton]
  trans (∑ i : Fin n, ∑ b : Bool, if (i, b) ∈ A then ({f (i, b)} : Multiset β) else 0)
  · apply Finset.sum_congr rfl
    intro i _
    rw [bool_filter_map_multiset, Fintype.sum_bool, add_comm]
  · rw [← Fintype.sum_prod_type (fun x : Fin n × Bool => if x ∈ A then ({f x} : Multiset β) else 0),
      ← Finset.sum_filter]
    congr 1; ext x; simp

private lemma cycleEdges_cons_eq (v : V) (p : List V) (hp : p ≠ []) :
    (cycleEdges (v :: p) : Multiset (Sym2 V)) =
    (pathEdges p : Multiset (Sym2 V)) + {s(v, p.head hp)} + {s(v, p.getLast hp)} := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t =>
    unfold cycleEdges
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil a t), pathEdges]
    have hcons : ((s(v, a) :: pathEdges (a :: t) : List (Sym2 V)) : Multiset (Sym2 V)) =
        {s(v, a)} + (pathEdges (a :: t) : Multiset (Sym2 V)) := by
      rw [Multiset.singleton_add]; rfl
    simp only [← Multiset.coe_add, hcons, Multiset.coe_singleton, Sym2.eq_swap]
    ac_rfl

private lemma cycleEdges_eq_pathEdges_add (p : List V) (hp2 : 2 ≤ p.length) :
    (cycleEdges p : Multiset (Sym2 V)) =
    (pathEdges p : Multiset (Sym2 V)) +
      {s(p.getLast (length_ge_two_ne_nil hp2), p.head (length_ge_two_ne_nil hp2))} := by
  cases p with
  | nil => simp at hp2
  | cons a t =>
    cases t with
    | nil => simp at hp2
    | cons b r =>
      unfold cycleEdges
      simp only [List.head_cons, ← Multiset.coe_add, Multiset.coe_singleton]

private lemma reachable_adj_of_le {G G' : SimpleGraph V} (hle : G' ≤ G)
    {P : List (List V)} (hP : ∀ p ∈ P, IsLPath G' p) {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w x : V} (hw : G.Adj v w) (hr : Reachable P hP2 v w x) : G.Adj v x := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨_, _, _, _, ht⟩
  · exact hw
  · exact hle (arcTarget_adj hP ht)

private lemma rotate_len_eq {L R : List V} {v : V} (revL revR : Bool) :
    ((if revL then L.reverse else L) ++ v :: (if revR then R.reverse else R)).length =
    (L ++ v :: R).length := by
  cases revL <;> cases revR <;> simp

/-- Simultaneous Star-Fan Absorption: absorbs a star `S` at `v` into `(P', C')` without
increasing `P'.length + C'.length`. -/
private lemma star_fan_absorb [Fintype V] {G G' : SimpleGraph V}
    {P' C' : List (List V)} (hD : IsDecomp G' P' C')
    (hle : G' ≤ G) {v : V} {S : Finset V}
    (hS_adj : ∀ w ∈ S, G.Adj v w)
    (hS_not_adj : ∀ w ∈ S, ¬ G'.Adj v w)
    (hEdges_eq : G'.edgeSet.toFinite.toFinset.val + (S.image (fun w => s(v, w))).val =
      G.edgeSet.toFinite.toFinset.val)
    (hend : ∀ x, G.Adj v x → 1 ≤ endCount P' x) :
    ∃ P C : List (List V), IsDecomp G P C ∧ P.length + C.length = P'.length + C'.length := by
  have hP2 : ∀ p ∈ P', 2 ≤ p.length := fun p hp => (hD.1 p hp).1
  have hchain_ex : ∀ w : V, w ∈ S →
      ∃ (arcs : List (Fin P'.length × Bool)) (stop : Fin P'.length × Bool),
        ValidChain P' hP2 v w arcs stop ∧
        (arcs.map (endPt P' hP2) ++ [endPt P' hP2 stop]).Nodup := by
    intro w hw
    obtain ⟨x, hr, stop, hstop_end, hstop_ni⟩ :=
      exists_stopping_reachable hD (hS_not_adj w hw)
        (fun x hx => hend x (reachable_adj_of_le hle hD.1 (hS_adj w hw) hx))
    obtain ⟨arcs, hc, hnd⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
    exact ⟨arcs, stop, hc, hnd⟩
  by_cases hSempty : S = ∅
  · subst hSempty
    have hGe : G'.edgeSet.toFinite.toFinset.val = G.edgeSet.toFinite.toFinset.val := by
      simpa using hEdges_eq
    refine ⟨P', C', ⟨?_, ?_, hD.2.2.trans hGe⟩, rfl⟩
    · intro p hp
      exact ⟨(hD.1 p hp).1, (hD.1 p hp).2.1, fun e he => SimpleGraph.edgeSet_mono hle ((hD.1 p hp).2.2 e he)⟩
    · intro c hc
      exact ⟨(hD.2.1 c hc).1, (hD.2.1 c hc).2.1, fun e he => SimpleGraph.edgeSet_mono hle ((hD.2.1 c hc).2.2 e he)⟩
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
    have hP'pos : 0 < P'.length := by
      have h1 := hend w₀ (hS_adj w₀ hw₀)
      rw [endCount_eq_card_endPt P' hP2 w₀] at h1
      obtain ⟨e₀, _⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) e₀.1.isLt
    let dummyEnd : Fin P'.length × Bool := (⟨0, hP'pos⟩, false)
    let arcsF : V → List (Fin P'.length × Bool) := fun w =>
      if hw : w ∈ S then Classical.choose (hchain_ex w hw) else []
    let stopF : V → Fin P'.length × Bool := fun w =>
      if hw : w ∈ S then Classical.choose (Classical.choose_spec (hchain_ex w hw)) else dummyEnd
    have hspec : ∀ w ∈ S,
        ValidChain P' hP2 v w (arcsF w) (stopF w) ∧
        ((arcsF w).map (endPt P' hP2) ++ [endPt P' hP2 (stopF w)]).Nodup := by
      intro w hw
      simp only [arcsF, stopF, hw, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hchain_ex w hw))
    have harcs_nodup : ∀ w ∈ S, (arcsF w).Nodup := fun w hw =>
      List.Nodup.of_map (endPt P' hP2) (List.nodup_append.mp (hspec w hw).2).1
    let rotSet : Finset (Fin P'.length × Bool) := S.biUnion (fun w => (arcsF w).toFinset)
    let stopSet : Finset (Fin P'.length × Bool) := S.image stopF
    have hrot_disj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ →
        Disjoint (arcsF w₁).toFinset (arcsF w₂).toFinset := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [List.mem_toFinset] at ha₁ ha₂
      have hr₁ := validChain_verts_reachable (hspec w₁ hw₁).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem ha₁))
      have hr₂ := validChain_verts_reachable (hspec w₂ hw₂).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem ha₂))
      exact hne (reachable_disjoint hD (hS_not_adj w₁ hw₁) (hS_not_adj w₂ hw₂) hr₁ hr₂)
    have hstop_inj : Set.InjOn stopF S := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe] at hw₁ hw₂
      have hr₁ := validChain_verts_reachable (hspec w₁ hw₁).1 (endPt P' hP2 (stopF w₁))
        (List.mem_append_right _ List.mem_cons_self)
      have hr₂ := validChain_verts_reachable (hspec w₂ hw₂).1 (endPt P' hP2 (stopF w₁))
        (by rw [heq]; exact List.mem_append_right _ List.mem_cons_self)
      exact reachable_disjoint hD (hS_not_adj w₁ hw₁) (hS_not_adj w₂ hw₂) hr₁ hr₂
    have hrot_int : ∀ a ∈ rotSet, isInternal (P'[a.1.val]'a.1.isLt) v := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨w, hw, haw⟩
      exact validChain_arcs_internal (hspec w hw).1 a (List.mem_toFinset.mp haw)
    have hstop_ni : ∀ e ∈ stopSet, ¬ isInternal (P'[e.1.val]'e.1.isLt) v := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      exact validChain_stop_not_internal (hspec w hw).1
    have hrot_adj : ∀ a ∈ rotSet, G.Adj v (endPt P' hP2 a) := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨w, hw, haw⟩
      have hr := validChain_verts_reachable (hspec w hw).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp haw)))
      exact reachable_adj_of_le hle hD.1 (hS_adj w hw) hr
    have hstop_reach : ∀ e ∈ stopSet, ∃ w ∈ S, Reachable P' hP2 v w (endPt P' hP2 e) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      exact ⟨w, hw, validChain_verts_reachable (hspec w hw).1 _
        (List.mem_append_right _ List.mem_cons_self)⟩
    have hstop_adj : ∀ e ∈ stopSet, G.Adj v (endPt P' hP2 e) := by
      intro e he
      rcases hstop_reach e he with ⟨w, hw, hr⟩
      exact reachable_adj_of_le hle hD.1 (hS_adj w hw) hr
    let transformIdx : Fin P'.length → Sum (List V) (List V) := fun i =>
      if h : isInternal (P'[i.val]'i.isLt) v then
        let lr := splitAtV (P'[i.val]'i.isLt) v h
        Sum.inl ((if decide ((i, false) ∈ rotSet) then lr.1.reverse else lr.1) ++
          v :: (if decide ((i, true) ∈ rotSet) then lr.2.reverse else lr.2))
      else if decide ((i, false) ∈ stopSet) && decide ((i, true) ∈ stopSet) then
        Sum.inr (v :: P'[i.val]'i.isLt)
      else if decide ((i, false) ∈ stopSet) then
        if v ∈ P'[i.val]'i.isLt then Sum.inr (P'[i.val]'i.isLt) else Sum.inl (v :: P'[i.val]'i.isLt)
      else if decide ((i, true) ∈ stopSet) then
        if v ∈ P'[i.val]'i.isLt then Sum.inr (P'[i.val]'i.isLt) else Sum.inl (P'[i.val]'i.isLt ++ [v])
      else Sum.inl (P'[i.val]'i.isLt)
    let itemEdges : Sum (List V) (List V) → List (Sym2 V) := fun s =>
      match s with | Sum.inl p => pathEdges p | Sum.inr c => cycleEdges c
    let addedAt : Fin P'.length → Multiset (Sym2 V) := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet)).val.map
        (fun b => s(v, endPt P' hP2 (i, b))))
    let removedAt : Fin P'.length → Multiset (Sym2 V) := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
        (fun b => s(v, (arcTarget P' v (i, b)).getD v)))
    -- Local edge balance at every path index i
    have hlocal_edges : ∀ i : Fin P'.length,
        ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedAt i =
        ((pathEdges (P'[i.val]'i.isLt) : List (Sym2 V)) : Multiset (Sym2 V)) + addedAt i := by
      intro i
      have hp2 : 2 ≤ (P'[i.val]'i.isLt).length := hP2 _ (List.getElem_mem i.isLt)
      have hpne : P'[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil hp2
      by_cases hint : isInternal (P'[i.val]'i.isLt) v
      · have hno_stop_f : (i, false) ∉ stopSet := fun h => hstop_ni _ h hint
        have hno_stop_t : (i, true) ∉ stopSet := fun h => hstop_ni _ h hint
        have hLne := splitAtV_left_ne (P'[i.val]'i.isLt) v hint
        have hRne := splitAtV_right_ne (P'[i.val]'i.isLt) v hint
        have hpeq := splitAtV_eq (P'[i.val]'i.isLt) v hint
        have hendF : endPt P' hP2 (i, false) = (splitAtV (P'[i.val]'i.isLt) v hint).1.head hLne :=
          head_eq_split_left hpne hint
        have hendT : endPt P' hP2 (i, true) = (splitAtV (P'[i.val]'i.isLt) v hint).2.getLast hRne :=
          getLast_eq_split_right hpne hint
        have htgtF : (arcTarget P' v (i, false)).getD v = (splitAtV (P'[i.val]'i.isLt) v hint).1.getLast hLne := by
          unfold arcTarget; simp [hint]
        have htgtT : (arcTarget P' v (i, true)).getD v = (splitAtV (P'[i.val]'i.isLt) v hint).2.head hRne := by
          unfold arcTarget; simp [hint]
        have hbool_add : addedAt i =
            (if (i, false) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).1.head hLne)} else 0) +
            (if (i, true) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).2.getLast hRne)} else 0) := by
          unfold addedAt
          rw [bool_filter_map_multiset]
          simp only [hno_stop_f, hno_stop_t, or_false, hendF, hendT]
        have hbool_rem : removedAt i =
            (if (i, false) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).1.getLast hLne)} else 0) +
            (if (i, true) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).2.head hRne)} else 0) := by
          unfold removedAt
          rw [bool_filter_map_multiset]
          simp only [htgtF, htgtT]
        dsimp only [transformIdx, itemEdges]
        rw [dif_pos hint, hbool_add, hbool_rem]
        by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet
        · simp only [hf, ht, decide_true, ↓reduceIte]
          have hrb := rotate_both_edges _ _ hLne hRne v
          rw [← hpeq] at hrb
          simpa [Sym2.eq_swap, add_assoc] using hrb
        · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true]
          have hrl := rotate_left_edges _ (splitAtV (P'[i.val]'i.isLt) v hint).2 hLne v
          rw [← hpeq] at hrl
          simpa [Sym2.eq_swap] using hrl
        · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, zero_add, Bool.false_eq_true]
          have hrr := rotate_right_edges (splitAtV (P'[i.val]'i.isLt) v hint).1 _ hRne v
          rw [← hpeq] at hrr
          simpa using hrr
        · simp only [hf, ht, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true, ← hpeq]
      · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hrem0 : removedAt i = 0 := by
          unfold removedAt
          rw [bool_filter_map_multiset]
          simp [hno_rot_f, hno_rot_t]
        have hbool_add : addedAt i =
            (if (i, false) ∈ stopSet then {s(v, (P'[i.val]'i.isLt).head hpne)} else 0) +
            (if (i, true) ∈ stopSet then {s(v, (P'[i.val]'i.isLt).getLast hpne)} else 0) := by
          unfold addedAt
          rw [bool_filter_map_multiset]
          have hf_eq : endPt P' hP2 (i, false) = (P'[i.val]'i.isLt).head hpne := rfl
          have ht_eq : endPt P' hP2 (i, true) = (P'[i.val]'i.isLt).getLast hpne := rfl
          simp only [hno_rot_f, hno_rot_t, false_or, hf_eq, ht_eq]
        rw [hrem0, add_zero, hbool_add]
        dsimp only [transformIdx, itemEdges]
        rw [dif_neg hint]
        by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
        · simp only [hf, ht, decide_true, Bool.and_self, ↓reduceIte]
          rw [cycleEdges_cons_eq v _ hpne]
          ac_rfl
        · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, add_zero]
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp only [hvp, ↓reduceIte]
            have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
            have hoth : v = otherEndPt P' hP2 (i, false) :=
              ((not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint).resolve_left (not_not.mpr hvp)
            have hvlast : v = (P'[i.val]'i.isLt).getLast hpne := hoth
            rw [cycleEdges_eq_pathEdges_add _ hp2, ← hvlast]
          · simp only [hvp, ↓reduceIte, pathEdges_cons_ne_nil v _ hpne]
            have hcons : ((s(v, (P'[i.val]'i.isLt).head hpne) :: pathEdges (P'[i.val]'i.isLt) :
                List (Sym2 V)) : Multiset (Sym2 V)) =
                {s(v, (P'[i.val]'i.isLt).head hpne)} + (pathEdges (P'[i.val]'i.isLt) : Multiset (Sym2 V)) := by
              rw [Multiset.singleton_add]; rfl
            rw [hcons, add_comm]
        · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, zero_add]
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp only [hvp, ↓reduceIte]
            have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
            have hoth : v = otherEndPt P' hP2 (i, true) :=
              ((not_isInternal_iff_not_mem_or_otherEnd hne_t).mp hint).resolve_left (not_not.mpr hvp)
            have hvhead : v = (P'[i.val]'i.isLt).head hpne := hoth
            rw [cycleEdges_eq_pathEdges_add _ hp2, ← hvhead, Sym2.eq_swap]
          · simp only [hvp, ↓reduceIte, pathEdges_snoc _ hpne v]
            simp only [← Multiset.coe_add, Multiset.coe_singleton, Sym2.eq_swap]
        · simp only [hf, ht, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hlocal_mem_G : ∀ i : Fin P'.length, ∀ e ∈ itemEdges (transformIdx i), e ∈ G.edgeSet := by
      intro i e he
      have he_m : e ∈ ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedAt i :=
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he))
      rw [hlocal_edges i, Multiset.mem_add] at he_m
      rcases he_m with hp_mem | hadd_mem
      · exact SimpleGraph.edgeSet_mono hle ((hD.1 _ (List.getElem_mem i.isLt)).2.2 e (Multiset.mem_coe.mp hp_mem))
      · unfold addedAt at hadd_mem
        rcases Multiset.mem_map.mp hadd_mem with ⟨b, hb, rfl⟩
        have hb' : (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet :=
          (Finset.mem_filter.mp (show b ∈ (Finset.univ : Finset Bool).filter _ from hb)).2
        rcases hb' with hrot | hstop
        · exact hrot_adj (i, b) hrot
        · exact hstop_adj (i, b) hstop
    let items : List (Sum (List V) (List V)) := (List.finRange P'.length).map transformIdx
    let addedP : List (List V) := items.filterMap sumInl
    let addedC : List (List V) := items.filterMap sumInr
    refine ⟨addedP, addedC ++ C', ⟨?_, ?_, ?_⟩, ?_⟩
    -- 1. All paths in `addedP` satisfy `IsLPath G`
    · intro q hq
      rcases List.mem_filterMap.mp hq with ⟨s, hs, hsq⟩
      rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      have hedge : ∀ e ∈ pathEdges q, e ∈ G.edgeSet := by
        intro e he
        cases hti : transformIdx i with
        | inl p' =>
          rw [hti] at hsq
          have hqp : p' = q := Option.some.inj hsq
          subst hqp
          have hmem : e ∈ itemEdges (transformIdx i) := by rw [hti]; exact he
          exact hlocal_mem_G i e hmem
        | inr c' => rw [hti] at hsq; simp [sumInl] at hsq
      have hp_valid := hD.1 (P'[i.val]'i.isLt) (List.getElem_mem i.isLt)
      dsimp only [transformIdx] at hsq
      by_cases hint : isInternal (P'[i.val]'i.isLt) v
      · rw [dif_pos hint] at hsq
        have hqeq : q = (if decide ((i, false) ∈ rotSet) then (splitAtV (P'[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P'[i.val]'i.isLt) v hint).1) ++
            v :: (if decide ((i, true) ∈ rotSet) then (splitAtV (P'[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P'[i.val]'i.isLt) v hint).2) := (Option.some.inj hsq).symm
        have hpeq := splitAtV_eq (P'[i.val]'i.isLt) v hint
        refine ⟨?_, ?_, hedge⟩
        · rw [hqeq, rotate_len_eq, ← hpeq]; exact hp_valid.1
        · rw [hqeq]; exact nodup_rotate_sides (hpeq ▸ hp_valid.2.1) _ _
      · rw [dif_neg hint] at hsq
        by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
        · simp [hf, ht, sumInl] at hsq
        · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at hsq
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp [hvp, sumInl] at hsq
          · simp only [hvp, ↓reduceIte, sumInl, Option.some.injEq] at hsq
            subst hsq
            exact ⟨by simp; have := hp_valid.1; omega, List.nodup_cons.mpr ⟨hvp, hp_valid.2.1⟩, hedge⟩
        · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at hsq
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp [hvp, sumInl] at hsq
          · simp only [hvp, ↓reduceIte, sumInl, Option.some.injEq] at hsq
            subst hsq
            refine ⟨by simp; have := hp_valid.1; omega, ?_, hedge⟩
            rw [List.nodup_append]
            exact ⟨hp_valid.2.1, List.nodup_singleton v, fun a ha b hb => by
              rw [List.mem_singleton.mp hb]; intro hab; exact hvp (hab ▸ ha)⟩
        · simp only [hf, ht, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
            sumInl, Option.some.injEq] at hsq
          subst hsq
          exact ⟨hp_valid.1, hp_valid.2.1, hedge⟩
    -- 2. All cycles in `addedC ++ C'` satisfy `IsLCycle G`
    · intro c hc
      rcases List.mem_append.mp hc with hc_new | hc_old
      · rcases List.mem_filterMap.mp hc_new with ⟨s, hs, hsc⟩
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        have hedge : ∀ e ∈ cycleEdges c, e ∈ G.edgeSet := by
          intro e he
          cases hti : transformIdx i with
          | inl p' => rw [hti] at hsc; simp [sumInr] at hsc
          | inr c' =>
            rw [hti] at hsc
            have hcp : c' = c := Option.some.inj hsc
            subst hcp
            have hmem : e ∈ itemEdges (transformIdx i) := by rw [hti]; exact he
            exact hlocal_mem_G i e hmem
        have hp_valid := hD.1 (P'[i.val]'i.isLt) (List.getElem_mem i.isLt)
        dsimp only [transformIdx] at hsc
        by_cases hint : isInternal (P'[i.val]'i.isLt) v
        · rw [dif_pos hint] at hsc; simp [sumInr] at hsc
        · rw [dif_neg hint] at hsc
          by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
          · simp only [hf, ht, decide_true, Bool.and_self, ↓reduceIte, sumInr, Option.some.injEq] at hsc
            subst hsc
            have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
            have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
            have hv_not : v ∉ P'[i.val]'i.isLt := by
              rcases (not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint with hnot | hoth
              · exact hnot
              · exact absurd hoth.symm hne_t
            exact ⟨by simp; have := hp_valid.1; omega,
              List.nodup_cons.mpr ⟨hv_not, hp_valid.2.1⟩, hedge⟩
          · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte] at hsc
            by_cases hvp : v ∈ P'[i.val]'i.isLt
            · simp only [hvp, ↓reduceIte, sumInr, Option.some.injEq] at hsc
              subst hsc
              have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
              have hoth : v = otherEndPt P' hP2 (i, false) :=
                ((not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint).resolve_left (not_not.mpr hvp)
              rcases hstop_reach _ hf with ⟨w, hw, hr⟩
              exact ⟨stopping_length_ge_three hD (hS_not_adj w hw) hr hint hoth, hp_valid.2.1, hedge⟩
            · simp [hvp, sumInr] at hsc
          · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte] at hsc
            by_cases hvp : v ∈ P'[i.val]'i.isLt
            · simp only [hvp, ↓reduceIte, sumInr, Option.some.injEq] at hsc
              subst hsc
              have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
              have hoth : v = otherEndPt P' hP2 (i, true) :=
                ((not_isInternal_iff_not_mem_or_otherEnd hne_t).mp hint).resolve_left (not_not.mpr hvp)
              rcases hstop_reach _ ht with ⟨w, hw, hr⟩
              exact ⟨stopping_length_ge_three hD (hS_not_adj w hw) hr hint hoth, hp_valid.2.1, hedge⟩
            · simp [hvp, sumInr] at hsc
          · simp [hf, ht, sumInr] at hsc
      · exact ⟨(hD.2.1 c hc_old).1, (hD.2.1 c hc_old).2.1,
          fun e he => SimpleGraph.edgeSet_mono hle ((hD.2.1 c hc_old).2.2 e he)⟩
    -- 3. Global edge multiset identity
    · unfold decompEdgeList
      rw [List.flatMap_append]
      have hitems_edges :
          ((addedP.flatMap pathEdges ++ addedC.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          ∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) := by
        dsimp only [addedP, addedC]
        rw [filterMap_inl_inr_edges items pathEdges cycleEdges]
        have hlen_items : items.length = P'.length := by simp [items]
        refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen_items]; exact i.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by rw [hlen_items]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        simp only [items, itemEdges, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        cases transformIdx ⟨i.val, by rw [← hlen_items]; exact i.isLt⟩ <;> rfl
      have hsum_local :
          (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) +
            (∑ i : Fin P'.length, removedAt i) =
          ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            (∑ i : Fin P'.length, addedAt i) := by
        rw [← Finset.sum_add_distrib, list_finRange_flatMap_multiset P' pathEdges,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hlocal_edges i)
      have hsum_added : ∑ i : Fin P'.length, addedAt i =
          (rotSet.val.map (fun a => s(v, endPt P' hP2 a))) +
          (stopSet.val.map (fun e => s(v, endPt P' hP2 e))) := by
        have hdisj_rs : Disjoint rotSet stopSet := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hstop_ni e h2 (hrot_int e h1)
        have hunion : ∑ i : Fin P'.length, addedAt i =
            (rotSet ∪ stopSet).val.map (fun e => s(v, endPt P' hP2 e)) := by
          rw [← sum_fin_bool_multiset (rotSet ∪ stopSet) (fun e => s(v, endPt P' hP2 e))]
          apply Finset.sum_congr rfl
          intro i _
          have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet) =
              (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∪ stopSet) := by
            ext b; simp [Finset.mem_union]
          unfold addedAt; rw [hfilt]
        rw [hunion, ← Finset.disjUnion_eq_union _ _ hdisj_rs, Finset.disjUnion_val, Multiset.map_add]
      have hsum_removed : ∑ i : Fin P'.length, removedAt i =
          rotSet.val.map (fun a => s(v, (arcTarget P' v a).getD v)) :=
        sum_fin_bool_multiset rotSet (fun a => s(v, (arcTarget P' v a).getD v))
      have hrot_val : rotSet.val = ∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _) := by
        unfold rotSet
        rw [biUnion_val_of_pairwise_disjoint S (fun w => (arcsF w).toFinset) hrot_disj]
        apply Finset.sum_congr rfl
        intro w hw
        exact list_toFinset_val_of_nodup (harcs_nodup w hw)
      have hstop_val : stopSet.val = S.val.map stopF :=
        Finset.image_val_of_injOn hstop_inj
      have htelescope : ∑ i : Fin P'.length, addedAt i =
          (∑ i : Fin P'.length, removedAt i) + (S.image (fun w => s(v, w))).val := by
        rw [hsum_added, hsum_removed, hrot_val, hstop_val]
        have hS_img : (S.image (fun w => s(v, w))).val = S.val.map (fun w => s(v, w)) :=
          Finset.image_val_of_injOn (fun _ _ _ _ h => sym2_mk_left_injective v h)
        rw [hS_img]
        have hmap_sum1 :
            (∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _)).map
              (fun a => s(v, endPt P' hP2 a)) =
            ∑ w ∈ S, (((arcsF w).map (fun a => s(v, endPt P' hP2 a)) : List (Sym2 V)) : Multiset _) := by
          rw [multiset_map_finset_sum]
          exact Finset.sum_congr rfl (fun _ _ => Multiset.map_coe _ _)
        have hmap_sum2 :
            (∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _)).map
              (fun a => s(v, (arcTarget P' v a).getD v)) =
            ∑ w ∈ S, (((arcsF w).filterMap (fun a => (arcTarget P' v a).map (fun y => s(v, y))) :
              List (Sym2 V)) : Multiset _) := by
          rw [multiset_map_finset_sum]
          apply Finset.sum_congr rfl
          intro w hw
          rw [Multiset.map_coe]
          congr 1
          exact filterMap_arcTarget_eq_map (fun y => s(v, y)) (arcsF w)
            (validChain_arcs_internal (hspec w hw).1)
        have hstop_sum :
            (S.val.map stopF).map (fun e => s(v, endPt P' hP2 e)) =
            ∑ w ∈ S, ({s(v, endPt P' hP2 (stopF w))} : Multiset (Sym2 V)) := by
          rw [Multiset.map_map]
          exact multiset_map_eq_sum_singleton S (fun w => s(v, endPt P' hP2 (stopF w)))
        have hS_sum :
            S.val.map (fun w => s(v, w)) = ∑ w ∈ S, ({s(v, w)} : Multiset (Sym2 V)) :=
          multiset_map_eq_sum_singleton S (fun w => s(v, w))
        rw [hmap_sum1, hmap_sum2, hstop_sum, hS_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        have hbal := chain_edges_balance (hspec w hw).1
        simpa [← Multiset.coe_add, Multiset.coe_singleton] using hbal
      rw [htelescope, ← add_assoc] at hsum_local
      have hcancel :
          (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) =
          ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            (S.image (fun w => s(v, w))).val := by
        have hswap :
            (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) +
              (∑ i : Fin P'.length, removedAt i) =
            (((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
              (S.image (fun w => s(v, w))).val) + (∑ i : Fin P'.length, removedAt i) := by
          rw [hsum_local]; ac_rfl
        exact add_right_cancel hswap
      have hgoal :
          ((addedP.flatMap pathEdges ++ (addedC.flatMap cycleEdges ++ C'.flatMap cycleEdges) :
            List (Sym2 V)) : Multiset (Sym2 V)) =
          ((decompEdgeList P' C' : List (Sym2 V)) : Multiset (Sym2 V)) +
            (S.image (fun w => s(v, w))).val := by
        have h1 :
            ((addedP.flatMap pathEdges ++ (addedC.flatMap cycleEdges ++ C'.flatMap cycleEdges) :
              List (Sym2 V)) : Multiset (Sym2 V)) =
            ((addedP.flatMap pathEdges ++ addedC.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            ((C'.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) := by
          simp only [← Multiset.coe_add]; ac_rfl
        rw [h1, hitems_edges, hcancel]
        unfold decompEdgeList
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hgoal, hD.2.2, hEdges_eq]
    -- 4. Total count conservation
    · have hlen_items : addedP.length + addedC.length = P'.length := by
        have h1 := filterMap_inl_inr_length items
        rw [List.length_map, List.length_finRange] at h1
        exact h1
      rw [List.length_append]
      omega

/-- Endpoint pair of a path (empty if path is empty). -/
private def pathEndPair (p : List V) : List V :=
  match p with
  | [] => []
  | a :: t => [a, (a :: t).getLast (List.cons_ne_nil _ _)]

/-- Multiset of all `2 * P.length` path endpoints in `P`. -/
private def endMultiset (P : List (List V)) : Multiset V :=
  ((P.flatMap pathEndPair : List V) : Multiset V)

private lemma count_endMultiset (P : List (List V)) (x : V) :
    Multiset.count x (endMultiset P) = endCount P x := by
  induction P with
  | nil => simp [endMultiset, endCount]
  | cons p ps ih =>
    cases p with
    | nil =>
      change Multiset.count x (endMultiset ps) = 0 + endCount ps x
      rw [zero_add]; exact ih
    | cons a t =>
      change Multiset.count x
          ((([a, (a :: t).getLast (List.cons_ne_nil _ _)] : List V) : Multiset V) + endMultiset ps) =
        ((if x = a then 1 else 0) +
          (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) + endCount ps x
      rw [Multiset.count_add, ih]
      change Multiset.count x (a ::ₘ (a :: t).getLast (List.cons_ne_nil _ _) ::ₘ 0) + endCount ps x = _
      rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_zero]
      by_cases h1 : x = a <;> by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
        simp [h1, h2, eq_comm, Nat.add_comm]

private lemma pathEnds_eq_pair (p : List V) (hp : p ≠ []) :
    ((pathEndPair p : List V) : Multiset V) = {p.head hp} + {p.getLast hp} := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t =>
    simp only [pathEndPair, List.head_cons]
    change (a ::ₘ (a :: t).getLast (List.cons_ne_nil _ _) ::ₘ 0) = _
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_zero]

/-- Single-Edge Extension (no cycle closing): absorbs a single edge `s(v, w)` into a path-only
decomposition `P` along a nodup chain ending at a path avoiding `v`, preserving `P.length`
and shifting `endCount` by `+1` at `v` and `-1` at `w`. -/
private lemma single_edge_ext [Fintype V] {G G' : SimpleGraph V}
    {P : List (List V)} (hD : IsDecomp G' P [])
    (hle : G' ≤ G) {v w : V} (hvw : G.Adj v w)
    (hEdges_eq : G'.edgeSet.toFinite.toFinset.val + {s(v, w)} = G.edgeSet.toFinite.toFinset.val)
    {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop)
    (hnd : (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup)
    (hv_not : v ∉ P[stop.1.val]'stop.1.isLt) :
    ∃ P' : List (List V), IsDecomp G P' [] ∧ P'.length = P.length ∧
      ∀ x : V, endCount P' x + (if x = w then 1 else 0) = endCount P x + (if x = v then 1 else 0) := by
  have harcs_nodup : arcs.Nodup :=
    List.Nodup.of_map (endPt P hP2) (List.nodup_append.mp hnd).1
  let rotSet : Finset (Fin P.length × Bool) := arcs.toFinset
  have hrot_int : ∀ a ∈ rotSet, isInternal (P[a.1.val]'a.1.isLt) v := fun a ha =>
    validChain_arcs_internal hc a (List.mem_toFinset.mp ha)
  have hstop_ni : ¬ isInternal (P[stop.1.val]'stop.1.isLt) v := validChain_stop_not_internal hc
  have hrot_adj : ∀ a ∈ rotSet, G.Adj v (endPt P hP2 a) := fun a ha =>
    reachable_adj_of_le hle hD.1 hvw
      (validChain_verts_reachable hc _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp ha))))
  have hstop_adj : G.Adj v (endPt P hP2 stop) :=
    reachable_adj_of_le hle hD.1 hvw
      (validChain_verts_reachable hc _ (List.mem_append_right _ List.mem_cons_self))
  let newPath : Fin P.length → List V := fun i =>
    if h : isInternal (P[i.val]'i.isLt) v then
      let lr := splitAtV (P[i.val]'i.isLt) v h
      (if decide ((i, false) ∈ rotSet) then lr.1.reverse else lr.1) ++
        v :: (if decide ((i, true) ∈ rotSet) then lr.2.reverse else lr.2)
    else if i = stop.1 then
      if stop.2 then (P[i.val]'i.isLt) ++ [v] else v :: (P[i.val]'i.isLt)
    else P[i.val]'i.isLt
  let P' : List (List V) := (List.finRange P.length).map newPath
  let addedEdgesAt : Fin P.length → Multiset (Sym2 V) := fun i =>
    (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop)).val.map
      (fun b => s(v, endPt P hP2 (i, b))))
  let removedEdgesAt : Fin P.length → Multiset (Sym2 V) := fun i =>
    (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
      (fun b => s(v, (arcTarget P v (i, b)).getD v)))
  have hlocal_edges : ∀ i : Fin P.length,
      ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedEdgesAt i =
      ((pathEdges (P[i.val]'i.isLt) : List (Sym2 V)) : Multiset (Sym2 V)) + addedEdgesAt i := by
    intro i
    have hpne : P[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil (hP2 _ (List.getElem_mem i.isLt))
    by_cases hint : isInternal (P[i.val]'i.isLt) v
    · have hne_stop : i ≠ stop.1 := fun h => hstop_ni (h ▸ hint)
      have hLne := splitAtV_left_ne (P[i.val]'i.isLt) v hint
      have hRne := splitAtV_right_ne (P[i.val]'i.isLt) v hint
      have hpeq := splitAtV_eq (P[i.val]'i.isLt) v hint
      have hendF : endPt P hP2 (i, false) = (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne :=
        head_eq_split_left hpne hint
      have hendT : endPt P hP2 (i, true) = (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne :=
        getLast_eq_split_right hpne hint
      have htgtF : (arcTarget P v (i, false)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne := by
        unfold arcTarget; simp [hint]
      have htgtT : (arcTarget P v (i, true)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne := by
        unfold arcTarget; simp [hint]
      have hbool_add : addedEdgesAt i =
          (if (i, false) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne)} else 0) +
          (if (i, true) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne)} else 0) := by
        unfold addedEdgesAt
        rw [bool_filter_map_multiset]
        have hnf : (i, false) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
        have hnt : (i, true) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
        simp only [hnf, hnt, or_false, hendF, hendT]
      have hbool_rem : removedEdgesAt i =
          (if (i, false) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne)} else 0) +
          (if (i, true) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne)} else 0) := by
        unfold removedEdgesAt
        rw [bool_filter_map_multiset]
        simp only [htgtF, htgtT]
      dsimp only [newPath]
      rw [dif_pos hint, hbool_add, hbool_rem]
      by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet
      · simp only [hf, ht, decide_true, ↓reduceIte]
        have hrb := rotate_both_edges _ _ hLne hRne v
        rw [← hpeq] at hrb
        simpa [Sym2.eq_swap, add_assoc] using hrb
      · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true]
        have hrl := rotate_left_edges _ (splitAtV (P[i.val]'i.isLt) v hint).2 hLne v
        rw [← hpeq] at hrl
        simpa [Sym2.eq_swap] using hrl
      · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, zero_add, Bool.false_eq_true]
        have hrr := rotate_right_edges (splitAtV (P[i.val]'i.isLt) v hint).1 _ hRne v
        rw [← hpeq] at hrr
        simpa using hrr
      · simp only [hf, ht, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true, ← hpeq]
    · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
      have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
      have hrem0 : removedEdgesAt i = 0 := by
        unfold removedEdgesAt
        rw [bool_filter_map_multiset]
        simp [hno_rot_f, hno_rot_t]
      rw [hrem0, add_zero]
      dsimp only [newPath]
      rw [dif_neg hint]
      by_cases his : i = stop.1
      · rw [if_pos his]
        have hadd : addedEdgesAt i = {s(v, endPt P hP2 (i, stop.2))} := by
          unfold addedEdgesAt
          rw [bool_filter_map_multiset]
          cases hb : stop.2
          · have h1 : (i, false) = stop := Prod.ext his hb.symm
            have h2 : (i, true) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
            simp [hno_rot_t, h1, h2]
          · have h1 : (i, false) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
            have h2 : (i, true) = stop := Prod.ext his hb.symm
            simp [hno_rot_f, h1, h2]
        rw [hadd]
        cases hb : stop.2
        · simp only [Bool.false_eq_true, ↓reduceIte, pathEdges_cons_ne_nil v _ hpne]
          have hcons : ((s(v, (P[i.val]'i.isLt).head hpne) :: pathEdges (P[i.val]'i.isLt) :
              List (Sym2 V)) : Multiset (Sym2 V)) =
              {s(v, (P[i.val]'i.isLt).head hpne)} + (pathEdges (P[i.val]'i.isLt) : Multiset (Sym2 V)) := by
            rw [Multiset.singleton_add]; rfl
          rw [hcons, add_comm]; rfl
        · simp only [↓reduceIte, pathEdges_snoc _ hpne v]
          simp only [← Multiset.coe_add, Multiset.coe_singleton, Sym2.eq_swap]; rfl
      · rw [if_neg his]
        have hadd0 : addedEdgesAt i = 0 := by
          unfold addedEdgesAt
          rw [bool_filter_map_multiset]
          have hnf : (i, false) ≠ stop := fun h => his (congr_arg Prod.fst h)
          have hnt : (i, true) ≠ stop := fun h => his (congr_arg Prod.fst h)
          simp [hno_rot_f, hno_rot_t, hnf, hnt]
        rw [hadd0, add_zero]
  have hlocal_mem_G : ∀ i : Fin P.length, ∀ e ∈ pathEdges (newPath i), e ∈ G.edgeSet := by
    intro i e he
    have he_m : e ∈ ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedEdgesAt i :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he))
    rw [hlocal_edges i, Multiset.mem_add] at he_m
    rcases he_m with hp_mem | hadd_mem
    · exact SimpleGraph.edgeSet_mono hle ((hD.1 _ (List.getElem_mem i.isLt)).2.2 e (Multiset.mem_coe.mp hp_mem))
    · unfold addedEdgesAt at hadd_mem
      rcases Multiset.mem_map.mp hadd_mem with ⟨b, hb, rfl⟩
      have hb' : (i, b) ∈ rotSet ∨ (i, b) = stop :=
        (Finset.mem_filter.mp (show b ∈ (Finset.univ : Finset Bool).filter _ from hb)).2
      rcases hb' with hrot | rfl
      · exact hrot_adj (i, b) hrot
      · exact hstop_adj
  have hnewPath_valid : ∀ i : Fin P.length, IsLPath G (newPath i) := by
    intro i
    have hp_valid := hD.1 (P[i.val]'i.isLt) (List.getElem_mem i.isLt)
    refine ⟨?_, ?_, hlocal_mem_G i⟩
    · dsimp only [newPath]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · rw [dif_pos hint, rotate_len_eq, ← splitAtV_eq _ _ hint]; exact hp_valid.1
      · rw [dif_neg hint]
        by_cases his : i = stop.1
        · rw [if_pos his]
          cases stop.2 <;> simp <;> have := hp_valid.1 <;> omega
        · rw [if_neg his]; exact hp_valid.1
    · dsimp only [newPath]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · rw [dif_pos hint]
        exact nodup_rotate_sides (splitAtV_eq (P[i.val]'i.isLt) v hint ▸ hp_valid.2.1) _ _
      · rw [dif_neg hint]
        by_cases his : i = stop.1
        · rw [if_pos his]
          have hv_not_p : v ∉ P[i.val]'i.isLt := his ▸ hv_not
          cases stop.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact List.nodup_cons.mpr ⟨hv_not_p, hp_valid.2.1⟩
          · simp only [↓reduceIte]
            rw [List.nodup_append]
            exact ⟨hp_valid.2.1, List.nodup_singleton v, fun a ha b hb' => by
              rw [List.mem_singleton.mp hb']; intro hab; exact hv_not_p (hab ▸ ha)⟩
        · rw [if_neg his]; exact hp_valid.2.1
  -- Global edge balance
  have hglobal_edges : ((decompEdgeList P' [] : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    unfold decompEdgeList
    simp only [List.flatMap_nil, List.append_nil]
    have hP'_sum : ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        ∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) := by
      rw [list_finRange_flatMap_multiset P' pathEdges]
      have hlen : P'.length = P.length := by simp [P']
      refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen]; exact i.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by rw [hlen]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      simp [P']
    have hsum_local :
        (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) +
          (∑ i : Fin P.length, removedEdgesAt i) =
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
          (∑ i : Fin P.length, addedEdgesAt i) := by
      rw [← Finset.sum_add_distrib, list_finRange_flatMap_multiset P pathEdges,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hlocal_edges i)
    have hstop_not_rot : stop ∉ rotSet := fun h => hstop_ni (hrot_int stop h)
    have hsum_add : ∑ i : Fin P.length, addedEdgesAt i =
        ((arcs.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      have heq : ∑ i : Fin P.length, addedEdgesAt i =
          (insert stop rotSet).val.map (fun e => s(v, endPt P hP2 e)) := by
        rw [← sum_fin_bool_multiset (insert stop rotSet) (fun e => s(v, endPt P hP2 e))]
        apply Finset.sum_congr rfl
        intro i _
        have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop) =
            (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ insert stop rotSet) := by
          ext b; simp [or_comm]
        unfold addedEdgesAt; rw [hfilt]
      rw [heq, Finset.insert_val_of_notMem hstop_not_rot]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      simp only [Multiset.map_cons, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.map_coe]
      rw [← Multiset.singleton_add, add_comm]
    have hsum_rem : ∑ i : Fin P.length, removedEdgesAt i =
        ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      rw [sum_fin_bool_multiset rotSet (fun a => s(v, (arcTarget P v a).getD v))]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      rw [Multiset.map_coe]
      congr 1
      exact filterMap_arcTarget_eq_map (fun y => s(v, y)) arcs (validChain_arcs_internal hc)
    rw [hsum_add, hsum_rem, chain_edges_balance hc] at hsum_local
    have hcancel :
        (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) =
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) + {s(v, w)} := by
      have hswap :
          (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) +
            ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
              Multiset (Sym2 V)) =
          (((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) + {s(v, w)}) +
            ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
              Multiset (Sym2 V)) := by
        rw [hsum_local]; ac_rfl
      exact add_right_cancel hswap
    rw [hP'_sum, hcancel]
    have hD22 := hD.2.2
    unfold decompEdgeList at hD22
    simp only [List.flatMap_nil, List.append_nil] at hD22
    rw [hD22, hEdges_eq]
  -- Global endpoint multiset balance
  have hend_bal : endMultiset P' + {w} = endMultiset P + {v} := by
    let remEndsAt : Fin P.length → Multiset V := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop)).val.map
        (fun b => endPt P hP2 (i, b)))
    let addEndsAt : Fin P.length → Multiset V := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
        (fun b => (arcTarget P v (i, b)).getD v)) +
      (if i = stop.1 then {v} else 0)
    have hlocal_ends : ∀ i : Fin P.length,
        ((pathEndPair (newPath i) : List V) : Multiset V) + remEndsAt i =
        ((pathEndPair (P[i.val]'i.isLt) : List V) : Multiset V) + addEndsAt i := by
      intro i
      have hpne : P[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil (hP2 _ (List.getElem_mem i.isLt))
      have hnew_ne : newPath i ≠ [] := length_ge_two_ne_nil (hnewPath_valid i).1
      rw [pathEnds_eq_pair (newPath i) hnew_ne, pathEnds_eq_pair (P[i.val]'i.isLt) hpne]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · have hne_stop : i ≠ stop.1 := fun h => hstop_ni (h ▸ hint)
        have hLne := splitAtV_left_ne (P[i.val]'i.isLt) v hint
        have hRne := splitAtV_right_ne (P[i.val]'i.isLt) v hint
        have hp_head := head_eq_split_left hpne hint
        have hp_last := getLast_eq_split_right hpne hint
        have htgtF : (arcTarget P v (i, false)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne := by
          unfold arcTarget; simp [hint]
        have htgtT : (arcTarget P v (i, true)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne := by
          unfold arcTarget; simp [hint]
        have hrem_i : remEndsAt i =
            (if (i, false) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).1.head hLne} else 0) +
            (if (i, true) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne} else 0) := by
          unfold remEndsAt
          rw [bool_filter_map_multiset]
          have hnf : (i, false) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
          have hnt : (i, true) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
          have hf_eq : endPt P hP2 (i, false) = (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne := hp_head
          have ht_eq : endPt P hP2 (i, true) = (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne := hp_last
          simp only [hnf, hnt, or_false, hf_eq, ht_eq]
        have hadd_i : addEndsAt i =
            (if (i, false) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne} else 0) +
            (if (i, true) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).2.head hRne} else 0) := by
          unfold addEndsAt
          rw [if_neg hne_stop, add_zero, bool_filter_map_multiset]
          simp only [htgtF, htgtT]
        have hdef : newPath i =
            (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).1) ++
              v :: (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).2) := by
          dsimp only [newPath]; rw [dif_pos hint]
        have hnew_head : (newPath i).head hnew_ne =
            if (i, false) ∈ rotSet then (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne
            else (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne := by
          have hL' : (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).1) ≠ [] := by
            cases decide ((i, false) ∈ rotSet) <;> simpa using hLne
          have hh : (newPath i).head hnew_ne =
              (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
                else (splitAtV (P[i.val]'i.isLt) v hint).1).head hL' := by
            generalize hq : newPath i = q at hnew_ne hdef ⊢
            subst hdef
            exact List.head_append_of_ne_nil hL'
          rw [hh]
          by_cases hf : (i, false) ∈ rotSet
          · simp only [hf, decide_true, ↓reduceIte]
            exact List.head_reverse (by simpa using hLne)
          · simp [hf]
        have hnew_last : (newPath i).getLast hnew_ne =
            if (i, true) ∈ rotSet then (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne
            else (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne := by
          have hR' : (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).2) ≠ [] := by
            cases decide ((i, true) ∈ rotSet) <;> simpa using hRne
          have hl : (newPath i).getLast hnew_ne =
              (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
                else (splitAtV (P[i.val]'i.isLt) v hint).2).getLast hR' := by
            generalize hq : newPath i = q at hnew_ne hdef ⊢
            subst hdef
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v _), List.getLast_cons hR']
          rw [hl]
          by_cases ht : (i, true) ∈ rotSet
          · simp only [ht, decide_true, ↓reduceIte]
            exact List.getLast_reverse (by simpa using hRne)
          · simp [ht]
        rw [hnew_head, hnew_last, hp_head, hp_last, hrem_i, hadd_i]
        by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet <;>
          simp only [hf, ht, ↓reduceIte, add_zero, zero_add] <;> ac_rfl
      · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
        by_cases his : i = stop.1
        · have hrem_i : remEndsAt i = {endPt P hP2 (i, stop.2)} := by
            unfold remEndsAt
            rw [bool_filter_map_multiset]
            cases hb : stop.2
            · have h1 : (i, false) = stop := Prod.ext his hb.symm
              have h2 : (i, true) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
              simp [hno_rot_t, h1, h2]
            · have h1 : (i, false) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
              have h2 : (i, true) = stop := Prod.ext his hb.symm
              simp [hno_rot_f, h1, h2]
          have hadd_i : addEndsAt i = {v} := by
            unfold addEndsAt
            rw [bool_filter_map_multiset, if_pos his]
            simp [hno_rot_f, hno_rot_t]
          rw [hrem_i, hadd_i]
          cases hb : stop.2
          · have hdef : newPath i = v :: (P[i.val]'i.isLt) := by
              dsimp only [newPath]; rw [dif_neg hint, if_pos his, hb]; rfl
            have hh : (newPath i).head hnew_ne = v := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef; rfl
            have hl : (newPath i).getLast hnew_ne = (P[i.val]'i.isLt).getLast hpne := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.getLast_cons hpne
            have he_eq : endPt P hP2 (i, false) = (P[i.val]'i.isLt).head hpne := rfl
            rw [hh, hl, he_eq]; ac_rfl
          · have hdef : newPath i = (P[i.val]'i.isLt) ++ [v] := by
              dsimp only [newPath]; rw [dif_neg hint, if_pos his, hb]; rfl
            have hh : (newPath i).head hnew_ne = (P[i.val]'i.isLt).head hpne := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.head_append_of_ne_nil hpne
            have hl : (newPath i).getLast hnew_ne = v := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.getLast_append_singleton _
            have he_eq : endPt P hP2 (i, true) = (P[i.val]'i.isLt).getLast hpne := rfl
            rw [hh, hl, he_eq]; ac_rfl
        · have hrem_i : remEndsAt i = 0 := by
            unfold remEndsAt
            rw [bool_filter_map_multiset]
            have hnf : (i, false) ≠ stop := fun h => his (congr_arg Prod.fst h)
            have hnt : (i, true) ≠ stop := fun h => his (congr_arg Prod.fst h)
            simp [hno_rot_f, hno_rot_t, hnf, hnt]
          have hadd_i : addEndsAt i = 0 := by
            unfold addEndsAt
            rw [bool_filter_map_multiset, if_neg his]
            simp [hno_rot_f, hno_rot_t]
          have hdef : newPath i = P[i.val]'i.isLt := by
            dsimp only [newPath]; rw [dif_neg hint, if_neg his]
          rw [hrem_i, hadd_i, add_zero, add_zero]
          generalize hq : newPath i = q at hnew_ne hdef ⊢
          subst hdef; rfl
    have hsum_ends :
        endMultiset P' + (∑ i : Fin P.length, remEndsAt i) =
        endMultiset P + (∑ i : Fin P.length, addEndsAt i) := by
      have h1 : endMultiset P' = ∑ i : Fin P.length, ((pathEndPair (newPath i) : List V) : Multiset V) := by
        unfold endMultiset
        rw [list_finRange_flatMap_multiset P' pathEndPair]
        have hlen : P'.length = P.length := by simp [P']
        refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen]; exact i.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by rw [hlen]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        simp [P']
      have h2 : endMultiset P = ∑ i : Fin P.length, ((pathEndPair (P[i.val]'i.isLt) : List V) : Multiset V) :=
        list_finRange_flatMap_multiset P pathEndPair
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hlocal_ends i)
    have hstop_not_rot : stop ∉ rotSet := fun h => hstop_ni (hrot_int stop h)
    have hsum_rem_ends : ∑ i : Fin P.length, remEndsAt i =
        ((arcs.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V) := by
      have heq : ∑ i : Fin P.length, remEndsAt i =
          (insert stop rotSet).val.map (endPt P hP2) := by
        rw [← sum_fin_bool_multiset (insert stop rotSet) (endPt P hP2)]
        apply Finset.sum_congr rfl
        intro i _
        have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop) =
            (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ insert stop rotSet) := by
          ext b; simp [or_comm]
        unfold remEndsAt; rw [hfilt]
      rw [heq, Finset.insert_val_of_notMem hstop_not_rot]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      simp only [Multiset.map_cons, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.map_coe]
      rw [← Multiset.singleton_add, add_comm]
    have hsum_add_ends : ∑ i : Fin P.length, addEndsAt i =
        ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {v} := by
      have hsplit : ∑ i : Fin P.length, addEndsAt i =
          (∑ i : Fin P.length, (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
            (fun b => (arcTarget P v (i, b)).getD v))) +
          (∑ i : Fin P.length, if i = stop.1 then ({v} : Multiset V) else 0) :=
        Finset.sum_add_distrib
      rw [hsplit, Finset.sum_ite_eq' Finset.univ stop.1 (fun _ => ({v} : Multiset V))]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [sum_fin_bool_multiset rotSet (fun a => (arcTarget P v a).getD v)]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      rw [Multiset.map_coe]
      congr 1
      exact filterMap_arcTarget_id_eq_map arcs (validChain_arcs_internal hc)
    rw [hsum_rem_ends, hsum_add_ends, chain_ends_balance hc] at hsum_ends
    have hswap :
        (endMultiset P' + {w}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) =
        (endMultiset P + {v}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) := by
      calc
        (endMultiset P' + {w}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V)
          = endMultiset P' + (((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {w}) := by ac_rfl
        _ = endMultiset P + (((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {v}) := hsum_ends
        _ = (endMultiset P + {v}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) := by ac_rfl
    exact add_right_cancel hswap
  refine ⟨P', ⟨?_, by simp, hglobal_edges⟩, by simp [P'], ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
    exact hnewPath_valid i
  · intro x
    have hcnt := congr_arg (Multiset.count x) hend_bal
    simp only [Multiset.count_add, Multiset.count_singleton, count_endMultiset] at hcnt
    simpa [eq_comm] using hcnt

end SimultaneousAbsorption

/- Section 5: Edge Deletion, Forest Decomposition, Cycle Absorption, and All-Odd Theorem -/
section AllOddTheorem

open scoped Classical

variable {V : Type}

/-- Instance-free degree of vertex `x` in `G` (avoids `Fintype (G.neighborSet x)` mismatches). -/
noncomputable def deg [Fintype V] (G : SimpleGraph V) (x : V) : ℕ :=
  (Finset.univ.filter (fun y => G.Adj x y)).card

lemma deg_eq_degree [Fintype V] (G : SimpleGraph V) (x : V) :
    deg G x = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold deg
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset]

private lemma deg_eq_card_incidence [Fintype V] (G : SimpleGraph V) (x : V) :
    deg G x = (G.edgeSet.toFinite.toFinset.filter (fun e => x ∈ e)).card := by
  rw [deg_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]

private lemma deg_pos_iff_exists_adj [Fintype V] (G : SimpleGraph V) (x : V) :
    0 < deg G x ↔ ∃ y : V, G.Adj x y := by
  unfold deg
  rw [Finset.card_pos]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩

private lemma deg_mono [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G) (x : V) :
    deg G' x ≤ deg G x := by
  unfold deg
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle (Finset.mem_filter.mp hy).2⟩

private lemma endCount_pos_of_odd_deg [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) {x : V} (hodd : Odd (deg G x)) :
    1 ≤ endCount P x :=
  endCount_pos_of_odd_degree hD (deg_eq_degree G x ▸ hodd)

private noncomputable def oddVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => Odd (deg G x))

private noncomputable def posEvenVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => 0 < deg G x ∧ Even (deg G x))

noncomputable def activeVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => 0 < deg G x)

private lemma activeVerts_card_eq [Fintype V] (G : SimpleGraph V) :
    (activeVerts G).card = (oddVerts G).card + (posEvenVerts G).card := by
  have hunion : activeVerts G = oddVerts G ∪ posEvenVerts G := by
    ext x
    simp only [activeVerts, oddVerts, posEvenVerts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hpos
      rcases Nat.even_or_odd (deg G x) with he | ho
      · exact Or.inr ⟨hpos, he⟩
      · exact Or.inl ho
    · intro h
      rcases h with ho | ⟨hpos, _⟩
      · rcases ho with ⟨k, hk⟩; omega
      · exact hpos
  have hdisj : Disjoint (oddVerts G) (posEvenVerts G) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [oddVerts, posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (Nat.not_even_iff_odd.mpr h1) h2.2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma activeVerts_mono [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G) :
    activeVerts G' ⊆ activeVerts G := by
  intro x hx
  simp only [activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Nat.lt_of_lt_of_le hx (deg_mono hle x)

lemma sum_endCount_eq_twice_length [Fintype V] (P : List (List V))
    (hP : ∀ p ∈ P, 2 ≤ p.length) :
    ∑ x : V, endCount P x = 2 * P.length := by
  induction P with
  | nil => simp [endCount]
  | cons p ps ih =>
    have hp2 : 2 ≤ p.length := hP p List.mem_cons_self
    have hps2 : ∀ q ∈ ps, 2 ≤ q.length := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    cases p with
    | nil => simp at hp2
    | cons a t =>
      have hsplit : ∑ x : V, endCount ((a :: t) :: ps) x =
          (∑ x : V, (if x = a then 1 else 0)) +
          (∑ x : V, (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
          (∑ x : V, endCount ps x) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rfl
      rw [hsplit, ih hps2]
      simp [Finset.sum_ite_eq']
      omega

private lemma deleteEdges_edgeFinset_eq [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset =
    G.edgeSet.toFinite.toFinset \ E := by
  ext e
  simp [SimpleGraph.edgeSet_deleteEdges]

private lemma deleteEdges_edgeFinset_val_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset.val + E.val =
    G.edgeSet.toFinite.toFinset.val := by
  rw [deleteEdges_edgeFinset_eq]
  have hdisj : Disjoint (G.edgeSet.toFinite.toFinset \ E) E := Finset.sdiff_disjoint
  rw [← Finset.disjUnion_val (G.edgeSet.toFinite.toFinset \ E) E hdisj,
    Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hE]

private lemma deleteEdges_card_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset.card + E.card =
    G.edgeSet.toFinite.toFinset.card := by
  rw [deleteEdges_edgeFinset_eq]
  exact Finset.card_sdiff_add_card_eq_card hE

private lemma deleteEdges_deg_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) (x : V) :
    deg (G.deleteEdges (E : Set (Sym2 V))) x + (E.filter (fun e => x ∈ e)).card =
    deg G x := by
  rw [deg_eq_card_incidence, deg_eq_card_incidence, deleteEdges_edgeFinset_eq]
  have hdisj : Disjoint ((G.edgeSet.toFinite.toFinset \ E).filter (fun e => x ∈ e))
      (E.filter (fun e => x ∈ e)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨heG, _⟩, hx⟩ | ⟨heE, hx⟩)
    · exact ⟨heG, hx⟩
    · exact ⟨hE heE, hx⟩
  · rintro ⟨heG, hx⟩
    by_cases heE : e ∈ E
    · exact Or.inr ⟨heE, hx⟩
    · exact Or.inl ⟨⟨heG, heE⟩, hx⟩

private lemma mem_pathEdges_mem_list {p : List V} {u w : V} (h : s(u, w) ∈ pathEdges p) :
    u ∈ p ∧ w ∈ p := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at h
    | cons b r =>
      simp only [pathEdges, List.mem_cons] at h
      rcases h with heq | htail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · rcases ih htail with ⟨hu, hw⟩
        exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw⟩

private lemma pathEdges_nodup_of_nodup {p : List V} (hnd : p.Nodup) : (pathEdges p).Nodup := by
  induction p with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b r =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hbr⟩
      simp only [pathEdges, List.nodup_cons]
      exact ⟨fun hmem => ha_not (mem_pathEdges_mem_list hmem).1, ih hbr⟩

private lemma cycleEdges_nodup_of_nodup {c : List V} (h3 : 3 ≤ c.length) (hnd : c.Nodup) :
    (cycleEdges c).Nodup := by
  cases c with
  | nil => simp at h3
  | cons a t =>
    cases t with
    | nil => simp at h3
    | cons b r =>
      cases r with
      | nil => simp at h3
      | cons d r' =>
        unfold cycleEdges
        rw [List.nodup_append]
        refine ⟨pathEdges_nodup_of_nodup hnd, List.nodup_singleton _, ?_⟩
        intro e he e' he'
        rw [List.mem_singleton.mp he']
        intro heq
        subst heq
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hbr⟩
        change s((a :: b :: d :: r').getLast _, a) ∈ s(a, b) :: pathEdges (b :: d :: r') at he
        rcases List.mem_cons.mp he with he_ab | he_tail
        · rw [Sym2.eq_iff] at he_ab
          have hlast_eq : (a :: b :: d :: r').getLast (List.cons_ne_nil _ _) =
              (d :: r').getLast (List.cons_ne_nil _ _) := by
            simp [List.getLast_cons]
          rcases he_ab with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [hlast_eq] at h1
            exact ha_not (List.mem_cons_of_mem b (h1 ▸ List.getLast_mem (List.cons_ne_nil d r')))
          · rw [hlast_eq] at h1
            exact (List.nodup_cons.mp hbr).1 (h1 ▸ List.getLast_mem (List.cons_ne_nil d r'))
        · exact ha_not (mem_pathEdges_mem_list he_tail).2

private lemma incCount_eq_card_filter_toFinset (es : List (Sym2 V)) (hnd : es.Nodup) (x : V) :
    (es.toFinset.filter (fun e => x ∈ e)).card = incCount es x := by
  have h1 : (es.toFinset.filter (fun e => x ∈ e)).val =
      Multiset.filter (fun e => x ∈ e) es.toFinset.val := rfl
  rw [Finset.card_def, h1, list_toFinset_val_of_nodup hnd, Multiset.filter_coe, Multiset.coe_card]
  rfl

/-- Acyclicity predicate for simple graphs (no `Walk.IsCycle`). -/
private def IsAcyclicG (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (w : G.Walk v v), ¬ w.IsCycle

private lemma isAcyclicG_anti {G' G : SimpleGraph V} (hle : G' ≤ G) (h : IsAcyclicG G) :
    IsAcyclicG G' := by
  intro v w hw
  exact h (w.mapLe hle) (hw.mapLe hle)

private lemma walk_edges_eq_pathEdges_support {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edges = pathEdges w.support := by
  induction w with
  | nil => rfl
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons]
    cases hp : p.support with
    | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p)
    | cons b' t =>
      have hbb : b' = b := by
        have hhd := SimpleGraph.Walk.head_support p
        simp [hp] at hhd
        exact hhd
      subst hbb
      rw [pathEdges, ih, hp]

/-- Extract a list-cycle `IsLCycle G c` from a graph that is not acyclic. -/
private lemma extract_lcycle_of_not_acyclic {G : SimpleGraph V} (h : ¬ IsAcyclicG G) :
    ∃ c : List V, IsLCycle G c := by
  unfold IsAcyclicG at h
  push Not at h
  rcases h with ⟨u, w, hw⟩
  let c : List V := w.support.dropLast
  have hsupp_len : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hclen : 3 ≤ c.length := by
    simp only [c, List.length_dropLast, hsupp_len]
    omega
  have hsupp_eq : w.support = c ++ [u] := by
    have hne : w.support ≠ [] := SimpleGraph.Walk.support_ne_nil w
    have hlast : w.support.getLast hne = u := SimpleGraph.Walk.getLast_support w
    have hdrop := (List.dropLast_append_getLast hne).symm
    simp only [c, hlast] at hdrop ⊢
    exact hdrop
  have hc_head : ∀ hne : c ≠ [], c.head hne = u := by
    intro hne
    have h1 := SimpleGraph.Walk.head_support w
    have haux : ∀ (s : List V) (hs : s ≠ []), s = c ++ [u] → s.head hs = c.head hne := by
      rintro _ hs rfl
      exact List.head_append_of_ne_nil hne
    exact (haux w.support (SimpleGraph.Walk.support_ne_nil w) hsupp_eq).symm.trans h1
  have hc_nodup : c.Nodup := by
    have htail_nd : w.support.tail.Nodup := hw.support_nodup
    cases hc : c with
    | nil => simp [hc] at hclen
    | cons a t =>
      have ha : a = u := by
        have := hc_head (by rw [hc]; exact List.cons_ne_nil _ _)
        simpa [hc] using this
      subst a
      rw [hc] at hsupp_eq
      have htail_eq : w.support.tail = t ++ [u] := by
        rw [hsupp_eq]; rfl
      rw [htail_eq, List.nodup_append] at htail_nd
      rw [List.nodup_cons]
      refine ⟨?_, htail_nd.1⟩
      intro hu_mem
      exact htail_nd.2.2 u hu_mem u List.mem_cons_self rfl
  have hce_eq : cycleEdges c = w.edges := by
    rw [walk_edges_eq_pathEdges_support w, hsupp_eq]
    have hc2 : 2 ≤ c.length := by omega
    have hcne : c ≠ [] := length_ge_two_ne_nil hc2
    rw [pathEdges_snoc c hcne u]
    have hce_aux : ∀ (q : List V) (hq2 : 2 ≤ q.length),
        q.head (length_ge_two_ne_nil hq2) = u →
        cycleEdges q = pathEdges q ++ [s(q.getLast (length_ge_two_ne_nil hq2), u)] := by
      intro q hq2 hqh
      cases q with
      | nil => simp at hq2
      | cons a t =>
        cases t with
        | nil => simp at hq2
        | cons b r =>
          simp only [List.head_cons] at hqh
          subst a
          rfl
    exact hce_aux c hc2 (hc_head hcne)
  refine ⟨c, hclen, hc_nodup, ?_⟩
  intro e he
  rw [hce_eq] at he
  exact SimpleGraph.Walk.edges_subset_edgeSet w he

/-- Helper: in an acyclic graph, any maximal-length simple path has degree-1 head endpoint. -/
private lemma max_path_head_deg_one [Fintype V] {G : SimpleGraph V} (hacyc : IsAcyclicG G)
    {p : List V} (hp : IsLPath G p)
    (hmax : ∀ q : List V, IsLPath G q → q.length ≤ p.length) :
    deg G (p.head (length_ge_two_ne_nil hp.1)) = 1 := by
  cases p with
  | nil => exact absurd hp.1 (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd hp.1 (by simp)
    | cons b r =>
      simp only [List.head_cons]
      have hab : G.Adj a b := hp.2.2 s(a, b) (by simp [pathEdges])
      unfold deg
      have hsub : Finset.univ.filter (fun w => G.Adj a w) = {b} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro haw
          by_contra hwb
          by_cases hwm : w ∈ a :: b :: r
          · have hwa : w ≠ a := haw.ne.symm
            have hwr : w ∈ r := by
              rcases List.mem_cons.mp hwm with rfl | hwm'
              · exact absurd rfl hwa
              · rcases List.mem_cons.mp hwm' with rfl | hwr'
                · exact absurd rfl hwb
                · exact hwr'
            obtain ⟨L, R, rfl⟩ := List.append_of_mem hwr
            let cyc : List V := a :: b :: (L ++ [w])
            have hcyc_len : 3 ≤ cyc.length := by simp [cyc]
            have hcyc_nd : cyc.Nodup := by
              have hpref : cyc <+: a :: b :: (L ++ w :: R) := by
                refine ⟨R, ?_⟩
                simp [cyc, List.append_assoc]
              exact hp.2.1.sublist hpref.sublist
            have hcyc_edges : ∀ e ∈ cycleEdges cyc, e ∈ G.edgeSet := by
              intro e he
              have hce := cycleEdges_eq_pathEdges_add cyc (by omega)
              have he_m : e ∈ (cycleEdges cyc : Multiset (Sym2 V)) := Multiset.mem_coe.mpr he
              rw [hce, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton] at he_m
              rcases he_m with hpe | heq
              · have hsub_pe : pathEdges cyc ⊆ pathEdges (a :: b :: (L ++ w :: R)) := by
                  have hsplit : a :: b :: (L ++ w :: R) = cyc ++ R := by
                    simp [cyc, List.append_assoc]
                  rw [hsplit]
                  cases R with
                  | nil => simp
                  | cons r0 rs =>
                    rw [pathEdges_append_cons]
                    intro x hx
                    exact List.mem_append_left _ (by
                      have hsnoc := pathEdges_snoc cyc (by simp [cyc]) r0
                      rw [hsnoc]; exact List.mem_append_left _ hx)
                exact hp.2.2 e (hsub_pe hpe)
              · subst heq
                have hlast : cyc.getLast (length_ge_two_ne_nil (by omega)) = w := by
                  simp [cyc]
                have hhead : cyc.head (length_ge_two_ne_nil (by omega)) = a := rfl
                rw [hlast, hhead]
                exact haw.symm
            obtain ⟨⟨_, ⟨wcyc, hwcyc⟩⟩, _⟩ := exists_lcycle_sigma G cyc ⟨hcyc_len, hcyc_nd, hcyc_edges⟩
            exact hacyc wcyc hwcyc
          · have hlonger : IsLPath G (w :: a :: b :: r) := by
              refine ⟨by simp, List.nodup_cons.mpr ⟨hwm, hp.2.1⟩, ?_⟩
              intro e he
              change e ∈ s(w, a) :: pathEdges (a :: b :: r) at he
              rcases List.mem_cons.mp he with rfl | htail
              · exact haw.symm
              · exact hp.2.2 e htail
            have hle := hmax _ hlonger
            simp at hle
        · rintro rfl; exact hab
      rw [hsub, Finset.card_singleton]

private lemma isLPath_reverse {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) :
    IsLPath G p.reverse := by
  refine ⟨by simpa using hp.1, List.nodup_reverse.mpr hp.2.1, ?_⟩
  intro e he
  exact hp.2.2 e ((pathEdges_reverse_perm p).mem_iff.mp he)

/-- Forest Decomposition: every acyclic graph with no positive even-degree vertices
decomposes into edge-disjoint paths with `endCount P x = 1` on odd-degree vertices and `0` elsewhere. -/
private lemma forest_decomp [Fintype V] (G : SimpleGraph V) (hacyc : IsAcyclicG G)
    (heven0 : posEvenVerts G = ∅) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  suffices h : ∀ m : ℕ, ∀ (G : SimpleGraph V),
      G.edgeSet.toFinite.toFinset.card = m → IsAcyclicG G → posEvenVerts G = ∅ →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 by
    exact h G.edgeSet.toFinite.toFinset.card G rfl hacyc heven0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm hacyc heven0
    by_cases hempty : G.edgeSet.toFinite.toFinset = ∅
    · refine ⟨[], ⟨by simp, by simp, ?_⟩, ?_⟩
      · unfold decompEdgeList
        change (0 : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val
        rw [hempty]; rfl
      · intro x
        have hdeg0 : deg G x = 0 := by
          rw [deg_eq_card_incidence, hempty]; simp
        simp [endCount, hdeg0]
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have he₀_mem : e₀ ∈ G.edgeSet := (Set.Finite.mem_toFinset _).mp he₀
      have hex2 : ∃ p : List V, IsLPath G p ∧ p.length = 2 := by
        induction e₀ using Sym2.ind with
        | _ a₀ b₀ =>
          have hab₀ : G.Adj a₀ b₀ := he₀_mem
          refine ⟨[a₀, b₀], ⟨by simp, ?_, ?_⟩, rfl⟩
          · simp [hab₀.ne]
          · intro e he; simp only [pathEdges, List.mem_singleton] at he; subst he; exact hab₀
      let maxLen : ℕ := Nat.findGreatest (fun k => ∃ p : List V, IsLPath G p ∧ p.length = k)
        (Fintype.card V)
      have h2le : 2 ≤ Fintype.card V := by
        rcases hex2 with ⟨p0, hp0, hp0len⟩
        have hcard : p0.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hp0.2.1] using Finset.card_le_univ p0.toFinset
        omega
      have hmax_spec : ∃ p : List V, IsLPath G p ∧ p.length = maxLen :=
        Nat.findGreatest_spec (P := fun k => ∃ p : List V, IsLPath G p ∧ p.length = k) (m := 2) h2le hex2
      rcases hmax_spec with ⟨p, hp, hplen⟩
      have hmax : ∀ q : List V, IsLPath G q → q.length ≤ p.length := by
        intro q hq
        have hqle : q.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hq.2.1] using Finset.card_le_univ q.toFinset
        rw [hplen]
        exact Nat.le_findGreatest hqle ⟨q, hq, rfl⟩
      have hpne : p ≠ [] := length_ge_two_ne_nil hp.1
      have hdeg_head : deg G (p.head hpne) = 1 := max_path_head_deg_one hacyc hp hmax
      have hdeg_last : deg G (p.getLast hpne) = 1 := by
        have hrev_ne : p.reverse ≠ [] := by simpa using hpne
        have hrev_deg := max_path_head_deg_one hacyc (isLPath_reverse hp)
          (fun q hq => by rw [List.length_reverse]; exact hmax q hq)
        simpa [List.head_reverse hrev_ne] using hrev_deg
      have hhead_ne_last : p.head hpne ≠ p.getLast hpne := by
        cases p with
        | nil => exact absurd rfl hpne
        | cons a t =>
          cases t with
          | nil => exact absurd hp.1 (by simp)
          | cons b r =>
            simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
            intro heq
            exact (List.nodup_cons.mp hp.2.1).1 (heq ▸ List.getLast_mem _)
      let E : Finset (Sym2 V) := (pathEdges p).toFinset
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        exact (Set.Finite.mem_toFinset _).mpr (hp.2.2 e (List.mem_toFinset.mp he))
      let G' : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hpe_nd : (pathEdges p).Nodup := pathEdges_nodup_of_nodup hp.2.1
      have hE_pos : 0 < E.card := by
        rw [List.toFinset_card_of_nodup hpe_nd]
        cases p with
        | nil => exact absurd rfl hpne
        | cons a t =>
          cases t with
          | nil => exact absurd hp.1 (by simp)
          | cons b r => simp [pathEdges]
      have hcard_lt : G'.edgeSet.toFinite.toFinset.card < m := by
        have := deleteEdges_card_add G E hE_sub
        omega
      have hdeg' : ∀ x : V, deg G' x + incCount (pathEdges p) x = deg G x := by
        intro x
        rw [← incCount_eq_card_filter_toFinset (pathEdges p) hpe_nd x]
        exact deleteEdges_deg_add G E hE_sub x
      have heven0' : posEvenVerts G' = ∅ := by
        ext x
        simp only [posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hpos heven
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        have hdx := hdeg' x
        by_cases h1 : x = p.head hpne
        · have hinc1 : incCount (pathEdges p) x = 1 := by
            rw [hinc, h1]; simp [hhead_ne_last]
          have hG1 : deg G x = 1 := h1 ▸ hdeg_head
          omega
        · by_cases h2 : x = p.getLast hpne
          · have hinc1 : incCount (pathEdges p) x = 1 := by
              rw [hinc, h2]; simp [Ne.symm hhead_ne_last]
            have hG1 : deg G x = 1 := h2 ▸ hdeg_last
            omega
          · have hinc_even : Even (incCount (pathEdges p) x) := by
              rw [hinc]; simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs <;> simp
            have hG_even : Even (deg G x) := by
              rw [← hdx]; exact heven.add hinc_even
            have hG_pos : 0 < deg G x := by omega
            have hmem : x ∈ posEvenVerts G := by
              simp [posEvenVerts, hG_pos, hG_even]
            rw [heven0] at hmem
            exact Finset.notMem_empty x hmem
      obtain ⟨P', hD', hend'⟩ := ih G'.edgeSet.toFinite.toFinset.card hcard_lt G' rfl
        (isAcyclicG_anti hle hacyc) heven0'
      refine ⟨p :: P', ⟨?_, by simp, ?_⟩, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · have hq'' := hD'.1 q hq'
          exact ⟨hq''.1, hq''.2.1, fun e he => SimpleGraph.edgeSet_mono hle (hq''.2.2 e he)⟩
      · unfold decompEdgeList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← Multiset.coe_add]
        have hD'22 := hD'.2.2
        unfold decompEdgeList at hD'22
        simp only [List.flatMap_nil, List.append_nil] at hD'22
        rw [hD'22, ← list_toFinset_val_of_nodup hpe_nd, add_comm]
        exact deleteEdges_edgeFinset_val_add G E hE_sub
      · intro x
        have hend_cons : endCount (p :: P') x =
            (if x = p.head hpne then 1 else 0) + (if x = p.getLast hpne then 1 else 0) + endCount P' x := by
          cases p with
          | nil => exact absurd rfl hpne
          | cons a t => rfl
        rw [hend_cons, hend' x]
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        have hdx := hdeg' x
        by_cases h1 : x = p.head hpne
        · have hinc1 : incCount (pathEdges p) x = 1 := by rw [hinc, h1]; simp [hhead_ne_last]
          have hG1 : deg G x = 1 := h1 ▸ hdeg_head
          have hG'0 : deg G' x = 0 := by omega
          rw [hG1, hG'0]
          simp [h1, hhead_ne_last]
        · by_cases h2 : x = p.getLast hpne
          · have hinc1 : incCount (pathEdges p) x = 1 := by rw [hinc, h2]; simp [Ne.symm hhead_ne_last]
            have hG1 : deg G x = 1 := h2 ▸ hdeg_last
            have hG'0 : deg G' x = 0 := by omega
            rw [hG1, hG'0]
            simp [h2, Ne.symm hhead_ne_last]
          · have hinc_even : Even (incCount (pathEdges p) x) := by
              rw [hinc]; simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs <;> simp
            have hodd_iff : Odd (deg G' x) ↔ Odd (deg G x) := by
              rcases hinc_even with ⟨k, hk⟩
              constructor <;> rintro ⟨m', hm'⟩
              · exact ⟨m' + k, by omega⟩
              · exact ⟨m' - k, by omega⟩
            simp [h1, h2, hodd_iff]

/-- Inductive helper for absorbing the remaining `m - 1` edges of a cycle in the All-Odd case. -/
private lemma absorb_chain_tail [Fintype V] {G : SimpleGraph V} (heven0 : posEvenVerts G = ∅)
    (v₀ : V) :
    ∀ (rem : List V) (cur : V) (curG : SimpleGraph V) (curP : List (List V)),
      ∀ (hrem_ne : rem ≠ []),
      rem.getLast hrem_ne = v₀ →
      cur ∉ rem →
      rem.Nodup →
      curG ≤ G →
      (∀ e ∈ pathEdges (cur :: rem), e ∈ G.edgeSet ∧ e ∉ curG.edgeSet) →
      curG.edgeSet.toFinite.toFinset.val + ((pathEdges (cur :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
        G.edgeSet.toFinite.toFinset.val →
      IsDecomp curG curP [] →
      (∀ x : V, endCount curP x + (if x = cur then 1 else 0) =
        (if Odd (deg G x) then 1 else 0) + (if x = v₀ then 1 else 0)) →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  intro rem
  induction rem with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons nxt more ih =>
    intro cur curG curP hrem_ne hlast hcur_not hrem_nd hle hpe_spec hEdges_eq hD hend
    have hP2 : ∀ p ∈ curP, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
    have hcur_ne_nxt : cur ≠ nxt := fun h => hcur_not (h ▸ List.mem_cons_self)
    have hcur_ne_v0 : cur ≠ v₀ := fun h => hcur_not (h ▸ hlast ▸ List.getLast_mem hrem_ne)
    have hedge_step : s(cur, nxt) ∈ G.edgeSet ∧ s(cur, nxt) ∉ curG.edgeSet :=
      hpe_spec s(cur, nxt) (by simp [pathEdges])
    have hadj_G : G.Adj cur nxt := hedge_step.1
    have hnot_curG : ¬ curG.Adj cur nxt := hedge_step.2
    have hcur_odd : Odd (deg G cur) := by
      have hpos : 0 < deg G cur := (deg_pos_iff_exists_adj G cur).mpr ⟨nxt, hadj_G⟩
      rcases Nat.even_or_odd (deg G cur) with he | ho
      · exfalso
        have : cur ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
        rw [heven0] at this; exact Finset.notMem_empty cur this
      · exact ho
    have hend_cur0 : endCount curP cur = 0 := by
      have h := hend cur
      simp only [↓reduceIte, hcur_odd, hcur_ne_v0] at h
      omega
    have hend_adj : ∀ x : V, G.Adj cur x → 1 ≤ endCount curP x := by
      intro x hx
      have hx_ne : x ≠ cur := hx.ne.symm
      have hx_odd : Odd (deg G x) := by
        have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨cur, hx.symm⟩
        rcases Nat.even_or_odd (deg G x) with he | ho
        · exfalso
          have : x ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
          rw [heven0] at this; exact Finset.notMem_empty x this
        · exact ho
      have h := hend x
      simp only [hx_ne, hx_odd, ↓reduceIte, add_zero] at h
      omega
    obtain ⟨x_stop, hr, stop, hstop_end, hstop_ni⟩ :=
      exists_stopping_reachable hD hnot_curG
        (fun x hx => hend_adj x (reachable_adj_of_le hle hD.1 hadj_G hx))
    have hstop_ne_cur : endPt curP hP2 stop ≠ cur := by
      rw [hstop_end]; exact reachable_ne_v hD.1 hcur_ne_nxt.symm hr
    have hcur_not_stop : cur ∉ curP[stop.1.val]'stop.1.isLt := by
      rcases (not_isInternal_iff_not_mem_or_otherEnd hstop_ne_cur).mp hstop_ni with hnot | hoth
      · exact hnot
      · exfalso
        have h1 : 1 ≤ endCount curP cur := by
          rw [endCount_eq_card_endPt curP hP2 cur]
          exact Finset.card_pos.mpr ⟨(stop.1, !stop.2), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hoth.symm⟩
        omega
    obtain ⟨arcs, hchain, hnd_chain⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
    cases more with
    | nil =>
      have hnxt_eq : nxt = v₀ := by simpa using hlast
      subst hnxt_eq
      have hpe_sing : ((pathEdges [cur, nxt] : List (Sym2 V)) : Multiset (Sym2 V)) = {s(cur, nxt)} := rfl
      rw [hpe_sing] at hEdges_eq
      obtain ⟨P', hD', _, hend'⟩ := single_edge_ext hD hle hadj_G hEdges_eq hchain hnd_chain hcur_not_stop
      refine ⟨P', hD', ?_⟩
      intro x
      have h1 := hend' x
      have h2 := hend x
      omega
    | cons nxt2 more' =>
      let remEdges : Finset (Sym2 V) := (pathEdges (nxt :: nxt2 :: more')).toFinset
      have hrem_nd_pe : (pathEdges (nxt :: nxt2 :: more')).Nodup :=
        pathEdges_nodup_of_nodup hrem_nd
      have hrem_sub : remEdges ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        exact (Set.Finite.mem_toFinset _).mpr
          (hpe_spec e (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))).1
      let midG : SimpleGraph V := G.deleteEdges (remEdges : Set (Sym2 V))
      have hmid_le_G : midG ≤ G := SimpleGraph.deleteEdges_le _
      have hcur_le_mid : curG ≤ midG := by
        intro a b hab
        simp only [midG, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remEdges, List.mem_toFinset]
        exact ⟨hle hab, fun hmem => (hpe_spec s(a, b) (List.mem_cons_of_mem _ hmem)).2 hab⟩
      have hcur_add_mid : curG.edgeSet.toFinite.toFinset.val + {s(cur, nxt)} =
          midG.edgeSet.toFinite.toFinset.val := by
        have h1 : curG.edgeSet.toFinite.toFinset.val + {s(cur, nxt)} + remEdges.val =
            G.edgeSet.toFinite.toFinset.val := by
          rw [list_toFinset_val_of_nodup hrem_nd_pe]
          have hcons : ((pathEdges (cur :: nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) =
              {s(cur, nxt)} + ((pathEdges (nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) := by
            simp only [pathEdges]; rw [Multiset.singleton_add]; rfl
          rw [← hEdges_eq, hcons, add_assoc]
        have h2 := deleteEdges_edgeFinset_val_add G remEdges hrem_sub
        exact add_right_cancel (h1.trans h2.symm)
      have hmid_adj : midG.Adj cur nxt := by
        have hpe_nd : (pathEdges (cur :: nxt :: nxt2 :: more')).Nodup :=
          pathEdges_nodup_of_nodup (List.nodup_cons.mpr ⟨hcur_not, hrem_nd⟩)
        have hnot_rem : s(cur, nxt) ∉ pathEdges (nxt :: nxt2 :: more') :=
          (List.nodup_cons.mp hpe_nd).1
        simp only [midG, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remEdges, List.mem_toFinset]
        exact ⟨hadj_G, hnot_rem⟩
      obtain ⟨midP, hmidD, _, hmid_end⟩ :=
        single_edge_ext hD hcur_le_mid hmid_adj hcur_add_mid hchain hnd_chain hcur_not_stop
      have hrem_ne' : nxt2 :: more' ≠ [] := List.cons_ne_nil _ _
      have hlast' : (nxt2 :: more').getLast hrem_ne' = v₀ := by
        simpa [List.getLast_cons hrem_ne'] using hlast
      have hmid_edges_eq : midG.edgeSet.toFinite.toFinset.val +
          ((pathEdges (nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) =
          G.edgeSet.toFinite.toFinset.val := by
        rw [← list_toFinset_val_of_nodup hrem_nd_pe]
        exact deleteEdges_edgeFinset_val_add G remEdges hrem_sub
      exact ih nxt midG midP hrem_ne' hlast'
        (List.nodup_cons.mp hrem_nd).1 (List.nodup_cons.mp hrem_nd).2
        hmid_le_G
        (fun e he => ⟨(hpe_spec e (List.mem_cons_of_mem _ he)).1,
          by simp [midG, SimpleGraph.edgeSet_deleteEdges, remEdges, he]⟩)
        hmid_edges_eq hmidD
        (fun x => by have h1 := hmid_end x; have h2 := hend x; omega)

private lemma cycleEdges_reverse_tail_multiset (v₀ : V) (t : List V) (ht : 2 ≤ t.length) :
    ((cycleEdges (v₀ :: t.reverse) : List (Sym2 V)) : Multiset (Sym2 V)) =
    ((cycleEdges (v₀ :: t) : List (Sym2 V)) : Multiset (Sym2 V)) := by
  have htne : t ≠ [] := length_ge_two_ne_nil ht
  have htrne : t.reverse ≠ [] := by simpa using htne
  rw [cycleEdges_cons_eq v₀ t.reverse htrne, cycleEdges_cons_eq v₀ t htne]
  have hperm : (pathEdges t.reverse : Multiset (Sym2 V)) = (pathEdges t : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm t)
  rw [hperm, List.head_reverse htrne, List.getLast_reverse htrne]
  ac_rfl

/-- Absorbs a simple cycle `c` into a path-only decomposition `P₀` of `G \ cycleEdges c`
when `G` has no positive even-degree vertices. -/
private lemma absorb_cycle_all_odd [Fintype V] {G : SimpleGraph V} (heven0 : posEvenVerts G = ∅)
    {c : List V} (hc : IsLCycle G c)
    {P₀ : List (List V)}
    (hD₀ : IsDecomp (G.deleteEdges ((cycleEdges c).toFinset : Set (Sym2 V))) P₀ [])
    (hend₀ : ∀ x : V, endCount P₀ x = if Odd (deg G x) then 1 else 0) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  cases c with
  | nil => exact absurd hc.1 (by simp)
  | cons v₀ t =>
    cases t with
    | nil => exact absurd hc.1 (by simp)
    | cons v₁ r =>
      cases r with
      | nil => exact absurd hc.1 (by simp)
      | cons v₂ r' =>
        let G₀ : SimpleGraph V := G.deleteEdges ((cycleEdges (v₀ :: v₁ :: v₂ :: r')).toFinset : Set (Sym2 V))
        have hle₀ : G₀ ≤ G := SimpleGraph.deleteEdges_le _
        have hP2 : ∀ p ∈ P₀, 2 ≤ p.length := fun p hp => (hD₀.1 p hp).1
        let vlast : V := (v₂ :: r').getLast (List.cons_ne_nil _ _)
        have hv0_not : v₀ ∉ v₁ :: v₂ :: r' := (List.nodup_cons.mp hc.2.1).1
        have hv1_not : v₁ ∉ v₂ :: r' := (List.nodup_cons.mp (List.nodup_cons.mp hc.2.1).2).1
        have hvlast_mem : vlast ∈ v₂ :: r' := List.getLast_mem (List.cons_ne_nil v₂ r')
        have hwne : v₁ ≠ vlast := fun h => hv1_not (h ▸ hvlast_mem)
        have hv1_ne_v0 : v₁ ≠ v₀ := fun h => hv0_not (h ▸ List.mem_cons_self)
        have hvlast_ne_v0 : vlast ≠ v₀ := fun h => hv0_not (h ▸ List.mem_cons_of_mem v₁ hvlast_mem)
        have hmem_e1 : s(v₀, v₁) ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
          simp [cycleEdges, pathEdges]
        have hmem_e2 : s(v₀, vlast) ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
          have hlast_eq : (v₀ :: v₁ :: v₂ :: r').getLast (List.cons_ne_nil _ _) = vlast := by
            simp [vlast]
          simp [cycleEdges, hlast_eq, Sym2.eq_swap]
        have hadj_1 : G.Adj v₀ v₁ := hc.2.2 _ hmem_e1
        have hadj_2 : G.Adj v₀ vlast := hc.2.2 _ hmem_e2
        have hnot_1 : ¬ G₀.Adj v₀ v₁ := by
          simp [G₀, SimpleGraph.deleteEdges_adj, hmem_e1]
        have hnot_2 : ¬ G₀.Adj v₀ vlast := by
          simp [G₀, SimpleGraph.deleteEdges_adj, hmem_e2]
        have hv0_le1 : endCount P₀ v₀ ≤ 1 := by rw [hend₀ v₀]; split_ifs <;> omega
        have hend_adj : ∀ x : V, G.Adj v₀ x → 1 ≤ endCount P₀ x := by
          intro x hx
          have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨v₀, hx.symm⟩
          have hodd : Odd (deg G x) := by
            rcases Nat.even_or_odd (deg G x) with he | ho
            · exfalso
              have : x ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
              rw [heven0] at this; exact Finset.notMem_empty x this
            · exact ho
          rw [hend₀ x]; simp [hodd]
        obtain ⟨w, hw_or, x_stop, hr, stop, hstop_end, hv0_not_stop⟩ :=
          exists_stopping_avoid_v_of_two_sources hD₀ hwne hv1_ne_v0 hvlast_ne_v0 hnot_1 hnot_2 hv0_le1
            (fun x hx => by
              rcases hx with hx1 | hx2
              · exact hend_adj x (reachable_adj_of_le hle₀ hD₀.1 hadj_1 hx1)
              · exact hend_adj x (reachable_adj_of_le hle₀ hD₀.1 hadj_2 hx2))
        have hstop_ni : ¬ isInternal (P₀[stop.1.val]'stop.1.isLt) v₀ := fun hint => hv0_not_stop hint.1
        obtain ⟨arcs, hchain, hnd_chain⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
        have horient : ∃ (rest : List V),
            rest ≠ [] ∧ (v₀ :: w :: rest).Nodup ∧
            ((cycleEdges (v₀ :: w :: rest) : List (Sym2 V)) : Multiset (Sym2 V)) =
              ((cycleEdges (v₀ :: v₁ :: v₂ :: r') : List (Sym2 V)) : Multiset (Sym2 V)) := by
          rcases hw_or with rfl | rfl
          · exact ⟨v₂ :: r', List.cons_ne_nil _ _, hc.2.1, rfl⟩
          · let t := v₁ :: v₂ :: r'
            have htlen : 2 ≤ t.length := by simp [t]
            have htrne : t.reverse ≠ [] := by simp [t]
            have htr_head : t.reverse.head htrne = vlast := by
              rw [List.head_reverse htrne]; simp [t, vlast]
            cases htr : t.reverse with
            | nil => exact absurd htr htrne
            | cons a rest =>
              have ha : a = vlast := by simpa [htr] using htr_head
              subst ha
              have hrest_ne : rest ≠ [] := by
                have hlen : (vlast :: rest).length = t.length := by
                  have hrev := List.length_reverse (as := t)
                  rw [htr] at hrev
                  exact hrev
                intro h; subst h; simp at hlen; omega
              have hnd' : (v₀ :: vlast :: rest).Nodup := by
                rw [← htr, List.nodup_cons]
                refine ⟨by rw [List.mem_reverse]; exact hv0_not,
                  List.nodup_reverse.mpr (List.nodup_cons.mp hc.2.1).2⟩
              refine ⟨rest, hrest_ne, hnd', ?_⟩
              rw [← htr]
              exact cycleEdges_reverse_tail_multiset v₀ t htlen
        rcases horient with ⟨rest, hrest_ne, hnd_orient, hce_perm⟩
        have hce_len_orient : 3 ≤ (v₀ :: w :: rest).length := by
          cases rest with
          | nil => exact absurd rfl hrest_ne
          | cons _ _ => simp
        have hce_nodup_orient : (cycleEdges (v₀ :: w :: rest)).Nodup :=
          cycleEdges_nodup_of_nodup hce_len_orient hnd_orient
        have hce_toFinset_eq : (cycleEdges (v₀ :: w :: rest)).toFinset =
            (cycleEdges (v₀ :: v₁ :: v₂ :: r')).toFinset := by
          ext e
          simp only [List.mem_toFinset]
          have := congr_arg (e ∈ ·) hce_perm
          simpa using this
        have hce_edges_G : ∀ e ∈ cycleEdges (v₀ :: w :: rest), e ∈ G.edgeSet := by
          intro e he
          have : e ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
            have := congr_arg (e ∈ ·) hce_perm
            exact (by simpa using this : e ∈ cycleEdges (v₀ :: w :: rest) ↔ _).mp he
          exact hc.2.2 e this
        let rem : List V := rest ++ [v₀]
        have hrem_ne : rem ≠ [] := by simp [rem]
        have hce_split : cycleEdges (v₀ :: w :: rest) = s(v₀, w) :: pathEdges (w :: rem) := by
          have hwrest_ne : w :: rest ≠ [] := List.cons_ne_nil _ _
          have h1 : cycleEdges (v₀ :: w :: rest) =
              pathEdges (v₀ :: w :: rest) ++ [s((v₀ :: w :: rest).getLast (List.cons_ne_nil _ _), v₀)] := by
            cases rest with
            | nil => exact absurd rfl hrest_ne
            | cons _ _ => rfl
          rw [h1]
          have hlast_eq : (v₀ :: w :: rest).getLast (List.cons_ne_nil _ _) =
              (w :: rest).getLast hwrest_ne := List.getLast_cons hwrest_ne
          rw [hlast_eq, pathEdges, List.cons_append, ← pathEdges_snoc (w :: rest) hwrest_ne v₀]
          rfl
        have hrem_pe_nd : (pathEdges (w :: rem)).Nodup := by
          rw [hce_split] at hce_nodup_orient
          exact (List.nodup_cons.mp hce_nodup_orient).2
        have he1_not_rem : s(v₀, w) ∉ pathEdges (w :: rem) := by
          rw [hce_split] at hce_nodup_orient
          exact (List.nodup_cons.mp hce_nodup_orient).1
        let remE : Finset (Sym2 V) := (pathEdges (w :: rem)).toFinset
        have hremE_sub : remE ⊆ G.edgeSet.toFinite.toFinset := by
          intro e he
          exact (Set.Finite.mem_toFinset _).mpr
            (hce_edges_G e (by rw [hce_split]; exact List.mem_cons_of_mem _ (List.mem_toFinset.mp he)))
        let G₁ : SimpleGraph V := G.deleteEdges (remE : Set (Sym2 V))
        have hG₁_le_G : G₁ ≤ G := SimpleGraph.deleteEdges_le _
        have hG₀_le_G₁ : G₀ ≤ G₁ := by
          intro a b hab
          simp only [G₀, SimpleGraph.deleteEdges_adj, Finset.mem_coe] at hab
          rw [← hce_toFinset_eq, List.mem_toFinset, hce_split, List.mem_cons, not_or] at hab
          simp only [G₁, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remE, List.mem_toFinset]
          exact ⟨hab.1, hab.2.2⟩
        have hG₁_adj : G₁.Adj v₀ w := by
          have hadj_w : G.Adj v₀ w := hce_edges_G _ (by rw [hce_split]; exact List.mem_cons_self)
          simp only [G₁, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remE, List.mem_toFinset]
          exact ⟨hadj_w, he1_not_rem⟩
        have hG₀_add_G₁ : G₀.edgeSet.toFinite.toFinset.val + {s(v₀, w)} =
            G₁.edgeSet.toFinite.toFinset.val := by
          have hG₀_eq : G₀ = G.deleteEdges ((cycleEdges (v₀ :: w :: rest)).toFinset : Set (Sym2 V)) := by
            simp [G₀, hce_toFinset_eq]
          have hce_sub : (cycleEdges (v₀ :: w :: rest)).toFinset ⊆ G.edgeSet.toFinite.toFinset := by
            intro e he; exact (Set.Finite.mem_toFinset _).mpr (hce_edges_G e (List.mem_toFinset.mp he))
          have h1 : G₀.edgeSet.toFinite.toFinset.val + {s(v₀, w)} + remE.val =
              G.edgeSet.toFinite.toFinset.val := by
            have htot := deleteEdges_edgeFinset_val_add G (cycleEdges (v₀ :: w :: rest)).toFinset hce_sub
            rw [← hG₀_eq] at htot
            rw [list_toFinset_val_of_nodup hce_nodup_orient, hce_split] at htot
            rw [list_toFinset_val_of_nodup hrem_pe_nd]
            have hcons : ((s(v₀, w) :: pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
                {s(v₀, w)} + ((pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) := by
              rw [Multiset.singleton_add]; rfl
            rw [hcons, ← add_assoc] at htot
            exact htot
          have h2 := deleteEdges_edgeFinset_val_add G remE hremE_sub
          exact add_right_cancel (h1.trans h2.symm)
        obtain ⟨P₁, hD₁, _, hend₁⟩ :=
          single_edge_ext hD₀ hG₀_le_G₁ hG₁_adj hG₀_add_G₁ (hP2 := hP2) hchain hnd_chain hv0_not_stop
        have hrem_nd : rem.Nodup := by
          rcases List.nodup_cons.mp hnd_orient with ⟨hv0_not', hw_nd⟩
          rcases List.nodup_cons.mp hw_nd with ⟨_, hrest_nd⟩
          rw [List.nodup_append]
          refine ⟨hrest_nd, List.nodup_singleton v₀, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          intro hab; subst hab
          exact hv0_not' (List.mem_cons_of_mem w ha)
        have hw_not_rem : w ∉ rem := by
          rcases List.nodup_cons.mp hnd_orient with ⟨hv0_not', hw_nd⟩
          rcases List.nodup_cons.mp hw_nd with ⟨hw_not_rest, _⟩
          simp only [rem, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hw_not_rest, fun h => hv0_not' (h ▸ List.mem_cons_self)⟩
        have hG₁_edges_eq : G₁.edgeSet.toFinite.toFinset.val +
            ((pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
            G.edgeSet.toFinite.toFinset.val := by
          rw [← list_toFinset_val_of_nodup hrem_pe_nd]
          exact deleteEdges_edgeFinset_val_add G remE hremE_sub
        exact absorb_chain_tail heven0 v₀ rem w G₁ P₁ hrem_ne
          (List.getLast_append_singleton rest) hw_not_rem hrem_nd hG₁_le_G
          (fun e he => ⟨hce_edges_G e (by rw [hce_split]; exact List.mem_cons_of_mem _ he),
            by simp [G₁, SimpleGraph.edgeSet_deleteEdges, remE, he]⟩)
          hG₁_edges_eq hD₁
          (fun x => by rw [hend₁ x, hend₀ x])

/-- All-Odd Theorem: every finite simple graph with no positive even-degree vertices
decomposes into `|oddVerts G| / 2` edge-disjoint simple paths (and no cycles). -/
private lemma all_odd_theorem [Fintype V] (G : SimpleGraph V) (heven0 : posEvenVerts G = ∅) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  suffices h : ∀ m : ℕ, ∀ (G : SimpleGraph V),
      G.edgeSet.toFinite.toFinset.card = m → posEvenVerts G = ∅ →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 by
    exact h G.edgeSet.toFinite.toFinset.card G rfl heven0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm heven0
    by_cases hacyc : IsAcyclicG G
    · exact forest_decomp G hacyc heven0
    · obtain ⟨c, hc⟩ := extract_lcycle_of_not_acyclic hacyc
      let E : Finset (Sym2 V) := (cycleEdges c).toFinset
      have hce_nd : (cycleEdges c).Nodup := cycleEdges_nodup_of_nodup hc.1 hc.2.1
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := fun e he =>
        (Set.Finite.mem_toFinset _).mpr (hc.2.2 e (List.mem_toFinset.mp he))
      let G₀ : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hE_pos : 0 < E.card := by
        rw [List.toFinset_card_of_nodup hce_nd]
        cases c with
        | nil => exact absurd hc.1 (by simp)
        | cons a t =>
          cases t with
          | nil => exact absurd hc.1 (by simp)
          | cons b r => simp [cycleEdges, pathEdges]
      have hcard_lt : G₀.edgeSet.toFinite.toFinset.card < m := by
        have := deleteEdges_card_add G E hE_sub; omega
      have hdeg₀ : ∀ x : V, deg G₀ x + incCount (cycleEdges c) x = deg G x := fun x => by
        rw [← incCount_eq_card_filter_toFinset (cycleEdges c) hce_nd x]
        exact deleteEdges_deg_add G E hE_sub x
      have heven₀ : posEvenVerts G₀ = ∅ := by
        ext x
        simp only [posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hpos heven
        have hinc_even := even_incCount_cycleEdges hc.1 hc.2.1 x
        have hdx := hdeg₀ x
        have hG_even : Even (deg G x) := by rw [← hdx]; exact heven.add hinc_even
        have hG_pos : 0 < deg G x := by omega
        have hmem : x ∈ posEvenVerts G := by simp [posEvenVerts, hG_pos, hG_even]
        rw [heven0] at hmem
        exact Finset.notMem_empty x hmem
      have hodd_iff : ∀ x : V, Odd (deg G₀ x) ↔ Odd (deg G x) := by
        intro x
        have hdx := hdeg₀ x
        rcases even_incCount_cycleEdges hc.1 hc.2.1 x with ⟨k, hk⟩
        constructor <;> rintro ⟨m', hm'⟩
        · exact ⟨m' + k, by omega⟩
        · exact ⟨m' - k, by omega⟩
      obtain ⟨P₀, hD₀, hend₀⟩ := ih G₀.edgeSet.toFinite.toFinset.card hcard_lt G₀ rfl heven₀
      exact absorb_cycle_all_odd heven0 hc hD₀ (fun x => by simp only [hend₀ x, hodd_iff x])

end AllOddTheorem

/- Section 6: Main Lovasz (1968) Theorem and OMA.solution Bridge -/
section MainLovaszTheorem

open scoped Classical

variable {V : Type}

/-- Strong form of Lovasz's 1968 Theorem: every finite simple graph `G` decomposes into
paths `P` and cycles `C` with `2 * (P.length + C.length) ≤ |activeVerts G|`. -/
lemma lovasz_strong [Fintype V] (G : SimpleGraph V) :
    ∃ P C : List (List V), IsDecomp G P C ∧
      2 * (P.length + C.length) ≤ (activeVerts G).card := by
  let M : ℕ := Fintype.card (Sym2 V) + 1
  let measure : SimpleGraph V → ℕ := fun H =>
    (posEvenVerts H).card * M + H.edgeSet.toFinite.toFinset.card
  suffices h : ∀ k : ℕ, ∀ (G : SimpleGraph V), measure G = k →
      ∃ P C : List (List V), IsDecomp G P C ∧
        2 * (P.length + C.length) ≤ (activeVerts G).card by
    exact h (measure G) G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hk
    by_cases heven0 : posEvenVerts G = ∅
    · obtain ⟨P, hD, hend⟩ := all_odd_theorem G heven0
      refine ⟨P, [], hD, ?_⟩
      have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
      have hsum := sum_endCount_eq_twice_length P hP2
      have hcard_odd : ∑ x : V, endCount P x = (oddVerts G).card := by
        calc
          ∑ x : V, endCount P x = ∑ x : V, if Odd (deg G x) then 1 else 0 :=
            Finset.sum_congr rfl (fun x _ => hend x)
          _ = (oddVerts G).card := by rw [oddVerts, Finset.card_filter]
      have hact := activeVerts_card_eq G
      simp only [heven0, Finset.card_empty, add_zero] at hact
      simp only [List.length_nil, add_zero]
      omega
    · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr heven0
      have hw₀_pos : 0 < deg G w₀ := (Finset.mem_filter.mp hw₀).2.1
      obtain ⟨v, hv_adj⟩ := (deg_pos_iff_exists_adj G w₀).mp hw₀_pos
      have hv_adj_w0 : G.Adj v w₀ := hv_adj.symm
      let S : Finset V := Finset.univ.filter (fun w => G.Adj v w ∧ w ∈ posEvenVerts G)
      have hw₀_S : w₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hv_adj_w0, hw₀⟩
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w₀, hw₀_S⟩
      have hS_sub_even : S ⊆ posEvenVerts G := fun w hw => (Finset.mem_filter.mp hw).2.2
      have hS_adj : ∀ w ∈ S, G.Adj v w := fun w hw => (Finset.mem_filter.mp hw).2.1
      let E : Finset (Sym2 V) := S.image (fun w => s(v, w))
      have hE_card : E.card = S.card :=
        Finset.card_image_of_injective S (sym2_mk_left_injective v)
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr (hS_adj w hw)
      let G' : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hS_not_adj : ∀ w ∈ S, ¬ G'.Adj v w := fun w hw => by
        simp only [G', SimpleGraph.deleteEdges_adj, Finset.mem_coe, E, not_and, not_not]
        intro _; exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      have hdeg_S : ∀ w ∈ S, deg G' w + 1 = deg G w := by
        intro w hw
        have hfilt : E.filter (fun e => w ∈ e) = {s(v, w)} := by
          ext e
          simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hwu⟩
            rw [Sym2.mem_iff] at hwu
            rcases hwu with rfl | rfl
            · exact absurd rfl (hS_adj w hw).ne
            · rfl
          · rintro rfl
            exact ⟨⟨w, hw, rfl⟩, Sym2.mem_mk_right v w⟩
        have h := deleteEdges_deg_add G E hE_sub w
        rw [hfilt, Finset.card_singleton] at h
        exact h
      have hdeg_other : ∀ x : V, x ≠ v → x ∉ S → deg G' x = deg G x := by
        intro x hxv hxS
        have hfilt : E.filter (fun e => x ∈ e) = ∅ := by
          ext e
          simp only [E, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false,
            not_and]
          rintro ⟨u, hu, rfl⟩ hxu
          rw [Sym2.mem_iff] at hxu
          rcases hxu with rfl | rfl
          · exact hxv rfl
          · exact hxS hu
        have h := deleteEdges_deg_add G E hE_sub x
        rw [hfilt, Finset.card_empty, add_zero] at h
        exact h
      have hG'_even_sub : posEvenVerts G' ⊆ insert v (posEvenVerts G \ S) := by
        intro x hx
        by_cases hxv : x = v
        · rw [hxv]; exact Finset.mem_insert_self v _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_sdiff]
          by_cases hxS : x ∈ S
          · exfalso
            have hx_even_G : Even (deg G x) := (Finset.mem_filter.mp (hS_sub_even hxS)).2.2
            have hx_even_G' : Even (deg G' x) := (Finset.mem_filter.mp hx).2.2
            have hdx := hdeg_S x hxS
            rcases hx_even_G with ⟨a, ha⟩
            rcases hx_even_G' with ⟨b, hb⟩
            omega
          · have hdx := hdeg_other x hxv hxS
            have hx' := (Finset.mem_filter.mp hx).2
            rw [hdx] at hx'
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩, hxS⟩
      have heven_le : (posEvenVerts G').card ≤ (posEvenVerts G).card := by
        have h1 : (posEvenVerts G').card ≤ (insert v (posEvenVerts G \ S)).card :=
          Finset.card_le_card hG'_even_sub
        have h2 : (insert v (posEvenVerts G \ S)).card ≤ (posEvenVerts G \ S).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : (posEvenVerts G \ S).card + S.card = (posEvenVerts G).card :=
          Finset.card_sdiff_add_card_eq_card hS_sub_even
        omega
      have hedges_lt : G'.edgeSet.toFinite.toFinset.card < G.edgeSet.toFinite.toFinset.card := by
        have h := deleteEdges_card_add G E hE_sub
        omega
      have hedges_le_M : G'.edgeSet.toFinite.toFinset.card < M := by
        have : G'.edgeSet.toFinite.toFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        omega
      have hmeas_lt : measure G' < k := by
        rw [← hk]
        dsimp only [measure]
        rcases Nat.lt_or_eq_of_le heven_le with hlt | heq
        · have hmul : (posEvenVerts G').card * M + M ≤ (posEvenVerts G).card * M := by
            have : ((posEvenVerts G').card + 1) * M ≤ (posEvenVerts G).card * M :=
              Nat.mul_le_mul_right M hlt
            linarith
          omega
        · rw [heq]; omega
      obtain ⟨P', C', hD', hbound'⟩ := ih (measure G') hmeas_lt G' rfl
      have hend_adj : ∀ x : V, G.Adj v x → 1 ≤ endCount P' x := by
        intro x hx
        apply endCount_pos_of_odd_deg hD'
        by_cases hxS : x ∈ S
        · have hx_pos : 0 < deg G x := (Finset.mem_filter.mp (hS_sub_even hxS)).2.1
          have hx_even : Even (deg G x) := (Finset.mem_filter.mp (hS_sub_even hxS)).2.2
          have hdx := hdeg_S x hxS
          rcases hx_even with ⟨a, ha⟩
          exact ⟨a - 1, by omega⟩
        · have hxv : x ≠ v := hx.ne.symm
          rw [hdeg_other x hxv hxS]
          have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨v, hx.symm⟩
          rcases Nat.even_or_odd (deg G x) with he | ho
          · exfalso
            exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx,
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, he⟩⟩)
          · exact ho
      obtain ⟨P, C, hD, hlen⟩ := star_fan_absorb hD' hle hS_adj hS_not_adj
        (deleteEdges_edgeFinset_val_add G E hE_sub) hend_adj
      have hact_le : (activeVerts G').card ≤ (activeVerts G).card :=
        Finset.card_le_card (activeVerts_mono hle)
      refine ⟨P, C, hD, by omega⟩

end MainLovaszTheorem

end GallaiLovaszR2H2R1H1


namespace HajosCutR1H2

open GallaiLovaszR2H2R1H1
open scoped Sym2 Classical

/-- Identical to OMA.S_opg_decomposing_an_eulerian_graph_into_cycles.IsCycleEdgeSet. -/
def IsCycleEdgeSet' {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.edges.toFinset = S

section Helpers

variable {V : Type}

lemma isLPath_ne_nil {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) : p ≠ [] := by
  intro h; have := hp.1; rw [h] at this; simp at this

lemma pathEdges_append_ne_nil (p q : List V) (hp : p ≠ []) (hq : q ≠ []) :
    pathEdges (p ++ q) = pathEdges p ++ [s(p.getLast hp, q.head hq)] ++ pathEdges q := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a t ih =>
    cases t with
    | nil =>
      cases q with
      | nil => exact absurd rfl hq
      | cons b r => simp [pathEdges]
    | cons b r =>
      have hne : b :: r ≠ [] := List.cons_ne_nil _ _
      change s(a, b) :: pathEdges ((b :: r) ++ q) =
        (s(a, b) :: pathEdges (b :: r)) ++ [s((a :: b :: r).getLast hp, q.head hq)] ++ pathEdges q
      rw [ih hne, List.getLast_cons hne]
      simp [List.cons_append]

lemma pathEdges_cons_ne_nil (a : V) (p : List V) (hp : p ≠ []) :
    pathEdges (a :: p) = s(a, p.head hp) :: pathEdges p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons b r => rfl

lemma cycleEdges_cons_cons (a b : V) (t : List V) :
    cycleEdges (a :: b :: t) =
      pathEdges (a :: b :: t) ++ [s((a :: b :: t).getLast (List.cons_ne_nil _ _), a)] := rfl

/-- Closing all paths of H = G - star(v) through v when every neighbor of v has endCount = 1. -/
lemma close_paths_through_vertex [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    {P C : List (List V)}
    (H : SimpleGraph V)
    (hH_def : H = G.deleteEdges ((G.neighborFinset v).image (fun u => s(v, u)) : Set (Sym2 V)))
    (hD : IsDecomp H P C)
    (hv_not_P : ∀ p ∈ P, v ∉ p)
    (hend_S : ∀ x : V, endCount P x = if x ∈ G.neighborFinset v then 1 else 0) :
    IsDecomp G [] (P.map (fun p => v :: p) ++ C) := by
  have hH_le : H ≤ G := by rw [hH_def]; exact SimpleGraph.deleteEdges_le _
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
  have hend_in_S : ∀ p ∈ P, ∀ (hp : p ≠ []),
      p.head hp ∈ G.neighborFinset v ∧ p.getLast hp ∈ G.neighborFinset v := by
    intro p hpP hpne
    have hpos : ∀ x, (x = p.head hpne ∨ x = p.getLast hpne) → 1 ≤ endCount P x := by
      intro x hx
      clear * - hpP hpne hx
      induction P with
      | nil => simp at hpP
      | cons q qs ih =>
        simp only [List.mem_cons] at hpP
        rcases hpP with rfl | hmem
        · cases p with
          | nil => exact absurd rfl hpne
          | cons a t =>
            simp only [endCount, List.head_cons] at hx ⊢
            rcases hx with rfl | rfl <;> (simp; omega)
        · have h1 := ih hmem
          cases q with
          | nil => simpa [endCount] using h1
          | cons a t =>
            simp only [endCount, List.map_cons, List.sum_cons] at h1 ⊢
            omega
    constructor
    · have := hpos (p.head hpne) (Or.inl rfl)
      rw [hend_S] at this; by_contra h; simp [h] at this
    · have := hpos (p.getLast hpne) (Or.inr rfl)
      rw [hend_S] at this; by_contra h; simp [h] at this
  have hcyc_G : ∀ c ∈ P.map (fun p => v :: p) ++ C, IsLCycle G c := by
    intro c hc
    rw [List.mem_append] at hc
    rcases hc with hPmap | hC
    · rw [List.mem_map] at hPmap
      obtain ⟨p, hpP, rfl⟩ := hPmap
      have hp := hD.1 p hpP
      have hpne : p ≠ [] := isLPath_ne_nil hp
      obtain ⟨hhS, hlS⟩ := hend_in_S p hpP hpne
      refine ⟨by have := hp.1; simp; omega, List.nodup_cons.mpr ⟨hv_not_P p hpP, hp.2.1⟩, fun e he => ?_⟩
      cases hp_eq : p with
      | nil => exact absurd hp_eq hpne
      | cons a t =>
        rw [hp_eq] at he
        rw [cycleEdges_cons_cons, pathEdges_cons_cons, List.mem_append, List.mem_cons, List.mem_singleton] at he
        rcases he with (rfl | hpe) | rfl
        · exact (G.mem_neighborFinset v a).mp (by simpa [hp_eq] using hhS)
        · exact SimpleGraph.edgeSet_mono hH_le (hp.2.2 e (by rw [hp_eq]; exact hpe))
        · rw [List.getLast_cons (by simp)]
          have hlast_adj : G.Adj v ((a :: t).getLast (by simp)) :=
            (G.mem_neighborFinset v _).mp (by simpa [hp_eq] using hlS)
          rw [Sym2.eq_swap]; exact hlast_adj
    · have hcH := hD.2.1 c hC
      exact ⟨hcH.1, hcH.2.1, fun e he => SimpleGraph.edgeSet_mono hH_le (hcH.2.2 e he)⟩
  have hstar_ms : (((P.map (fun p => v :: p)).flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
        ((G.neighborFinset v).image (fun u => s(v, u))).val := by
    have hsplit : ∀ (L : List (List V)), (∀ p ∈ L, 2 ≤ p.length) →
        (((L.map (fun p => v :: p)).flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        ((L.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
        ((L.flatMap (fun p => match p with
          | [] => []
          | a :: t => [s(v, a), s(v, (a :: t).getLast (List.cons_ne_nil _ _))]) : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hL
        have hp2 : 2 ≤ p.length := hL p List.mem_cons_self
        cases p with
        | nil => simp at hp2
        | cons a t =>
          simp only [List.map_cons, List.flatMap_cons, ← Multiset.coe_add]
          rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          rw [cycleEdges_cons_cons, pathEdges_cons_cons, List.getLast_cons (List.cons_ne_nil _ _),
            Sym2.eq_swap (a := (a :: t).getLast _)]
          simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
            ← Multiset.singleton_add, add_zero]
          ac_rfl
    rw [hsplit P hP2]
    congr 1
    ext e
    have hlhs_cnt : ∀ (L : List (List V)),
        Multiset.count e ((L.flatMap (fun p => match p with
          | [] => []
          | a :: t => [s(v, a), s(v, (a :: t).getLast (List.cons_ne_nil _ _))]) : List (Sym2 V)) :
          Multiset (Sym2 V)) =
        ∑ x : V, if s(v, x) = e then endCount L x else 0 := by
      intro L
      induction L with
      | nil => simp [endCount]
      | cons p ps ih =>
        cases p with
        | nil => simpa [endCount] using ih
        | cons a t =>
          simp only [List.flatMap_cons, ← Multiset.coe_add, Multiset.count_add, ih]
          have hpair_cnt : Multiset.count e (([s(v, a), s(v, (a :: t).getLast (List.cons_ne_nil _ _))] : List (Sym2 V)) :
              Multiset (Sym2 V)) =
              (if s(v, a) = e then 1 else 0) + (if s(v, (a :: t).getLast (List.cons_ne_nil _ _)) = e then 1 else 0) := by
            simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.count_cons, Multiset.count_zero]
            by_cases h1 : e = s(v, a) <;> by_cases h2 : e = s(v, (a :: t).getLast (List.cons_ne_nil _ _))
            · subst h1; simp [h2]
            · subst h1; simp [h2, Ne.symm h2]
            · subst h2; simp [h1, Ne.symm h1]
            · simp [h1, h2, Ne.symm h1, Ne.symm h2]
          rw [hpair_cnt]
          have hsum_split : (∑ x : V, if s(v, x) = e then endCount ((a :: t) :: ps) x else 0) =
              (∑ x : V, if s(v, x) = e then (if x = a then 1 else 0) else 0) +
              (∑ x : V, if s(v, x) = e then (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0) else 0) +
              (∑ x : V, if s(v, x) = e then endCount ps x else 0) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [endCount, List.map_cons, List.sum_cons]
            split_ifs <;> omega
          rw [hsum_split]
          have h1 : (∑ x : V, if s(v, x) = e then (if x = a then 1 else 0) else 0) =
              if s(v, a) = e then 1 else 0 := by
            trans ∑ x : V, if x = a then (if s(v, x) = e then 1 else 0) else 0
            · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
            · simp
          have h2 : (∑ x : V, if s(v, x) = e then (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0) else 0) =
              if s(v, (a :: t).getLast (List.cons_ne_nil _ _)) = e then 1 else 0 := by
            trans ∑ x : V, if x = (a :: t).getLast (List.cons_ne_nil _ _) then (if s(v, x) = e then 1 else 0) else 0
            · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
            · simp
          rw [h1, h2]
    rw [hlhs_cnt P]
    have hsum_eq : (∑ x : V, if s(v, x) = e then endCount P x else 0) =
        ((G.neighborFinset v).filter (fun x => s(v, x) = e)).card := by
      rw [Finset.card_filter]
      trans ∑ x ∈ Finset.univ, if x ∈ G.neighborFinset v then (if s(v, x) = e then 1 else 0) else 0
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hend_S x]; split_ifs <;> rfl
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_eq]
    have hinj : Function.Injective (fun u : V => s(v, u)) := by
      intro u1 u2 h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    by_cases he_img : e ∈ (G.neighborFinset v).image (fun u => s(v, u))
    · rw [Finset.mem_image] at he_img
      obtain ⟨u, huS, rfl⟩ := he_img
      have hfilt : (G.neighborFinset v).filter (fun x => s(v, x) = s(v, u)) = {u} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact hinj h
        · rintro rfl; exact ⟨huS, rfl⟩
      rw [hfilt, Finset.card_singleton]
      symm
      exact Multiset.count_eq_one_of_mem ((G.neighborFinset v).image (fun u => s(v, u))).nodup
        (Finset.mem_image.mpr ⟨u, huS, rfl⟩)
    · have hfilt : (G.neighborFinset v).filter (fun x => s(v, x) = e) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxS hxe; exact he_img (Finset.mem_image.mpr ⟨x, hxS, hxe⟩)
      rw [hfilt, Finset.card_empty]
      symm
      exact Multiset.count_eq_zero_of_notMem he_img
  refine ⟨fun p hp => by simp at hp, hcyc_G, ?_⟩
  unfold decompEdgeList
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_append, ← Multiset.coe_add]
  rw [hstar_ms]
  have hD22 := hD.2.2
  unfold decompEdgeList at hD22
  simp only [← Multiset.coe_add] at hD22
  have hrearr : ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
      ((G.neighborFinset v).image (fun u => s(v, u))).val +
      ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      (((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
        ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V))) +
        ((G.neighborFinset v).image (fun u => s(v, u))).val := by ac_rfl
  rw [hrearr, hD22]
  have hstar_sub : (G.neighborFinset v).image (fun u => s(v, u)) ⊆ G.edgeSet.toFinite.toFinset := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨u, hu, rfl⟩ := he
    exact (Set.Finite.mem_toFinset _).mpr ((G.mem_neighborFinset v u).mp hu)
  have hH_eq : H.edgeSet.toFinite.toFinset =
      G.edgeSet.toFinite.toFinset \ ((G.neighborFinset v).image (fun u => s(v, u))) := by
    ext e; simp [hH_def, SimpleGraph.edgeSet_deleteEdges]
  rw [hH_eq]
  have hdisj : Disjoint (G.edgeSet.toFinite.toFinset \ ((G.neighborFinset v).image (fun u => s(v, u))))
      ((G.neighborFinset v).image (fun u => s(v, u))) := disjoint_sdiff_self_left
  have hunion : (G.edgeSet.toFinite.toFinset \ ((G.neighborFinset v).image (fun u => s(v, u)))) ∪
      ((G.neighborFinset v).image (fun u => s(v, u))) = G.edgeSet.toFinite.toFinset :=
    Finset.sdiff_union_of_subset hstar_sub
  rw [← Finset.disjUnion_val _ _ hdisj, Finset.disjUnion_eq_union, hunion]

/-- Every IsLCycle G c produces an IsCycleEdgeSet' G (cycleEdges c).toFinset. -/
lemma isLCycle_to_isCycleEdgeSet [DecidableEq V] {G : SimpleGraph V} {c : List V}
    (hc : IsLCycle G c) : IsCycleEdgeSet' G (cycleEdges c).toFinset := by
  rcases c with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exfalso; have := hc.1; simp at this
  · exfalso; have := hc.1; simp at this
  · have hr_ne : r ≠ [] := by intro h; have := hc.1; rw [h] at this; simp at this
    have hbr_ne : b :: r ≠ [] := List.cons_ne_nil b r
    have hce : cycleEdges (a :: b :: r) = pathEdges (a :: b :: r) ++ [s((b :: r).getLast hbr_ne, a)] := by
      simp [cycleEdges, List.getLast_cons hbr_ne]
    have hp : IsLPath G (a :: b :: r) := ⟨by have := hc.1; omega, hc.2.1, fun e he =>
      hc.2.2 e (by rw [hce]; exact List.mem_append_left _ he)⟩
    -- Build walk directly from a :: b :: r
    have hwalk : ∀ (l : List V) (a0 : V) (t : List V), l = a0 :: t →
        l.Nodup → (∀ e ∈ pathEdges l, e ∈ G.edgeSet) →
        ∃ p : G.Walk a0 ((a0 :: t).getLast (List.cons_ne_nil _ _)),
          p.IsPath ∧ p.edges = pathEdges (a0 :: t) := by
      intro l
      induction l with
      | nil => intro _ _ h; simp at h
      | cons x xs ih =>
        intro a0 t h hnod hedges
        injection h with hx hxs; subst hx; subst hxs
        cases xs with
        | nil =>
          refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
        | cons y ys =>
          have hnod_tail : (y :: ys).Nodup := (List.nodup_cons.mp hnod).2
          have ha_not : x ∉ y :: ys := (List.nodup_cons.mp hnod).1
          have hadj : G.Adj x y := hedges s(x, y) (by simp [pathEdges])
          obtain ⟨q, hq_path, hq_edges⟩ := ih y ys rfl hnod_tail
            (fun e he => hedges e (by simp [pathEdges, he]))
          have hq_supp : q.support = y :: ys := by
            have haux : ∀ {u v : V} (w : G.Walk u v) (L : List V),
                L.head? = some u → w.edges = pathEdges L → w.support = L := by
              intro u v w
              induction w with
              | nil =>
                intro L hhead hw
                cases L with
                | nil => simp at hhead
                | cons z zs =>
                  simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
                  cases zs with
                  | nil => rfl
                  | cons w' ws' => simp [pathEdges] at hw
              | @cons u v w' huv rest ihw =>
                intro L hhead hw
                cases L with
                | nil => simp at hhead
                | cons z zs =>
                  simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
                  cases zs with
                  | nil => simp [pathEdges] at hw
                  | cons z' zs' =>
                    simp only [SimpleGraph.Walk.edges_cons, pathEdges_cons_cons, List.cons.injEq] at hw
                    have hz' : v = z' := by
                      rw [Sym2.eq_iff] at hw
                      rcases hw.1 with ⟨_, h⟩ | ⟨_, h2⟩
                      · exact h
                      · exact absurd h2.symm huv.ne
                    subst hz'
                    simp only [SimpleGraph.Walk.support_cons, List.cons.injEq, true_and]
                    exact ihw (v :: zs') rfl hw.2
            exact haux q (y :: ys) rfl hq_edges
          rw [List.getLast_cons (List.cons_ne_nil y ys)]
          refine ⟨SimpleGraph.Walk.cons hadj q, ?_, ?_⟩
          · rw [SimpleGraph.Walk.cons_isPath_iff]
            exact ⟨hq_path, by rw [hq_supp]; exact ha_not⟩
          · rw [SimpleGraph.Walk.edges_cons, hq_edges]; rfl
    obtain ⟨p, hp_path, hp_edges⟩ := hwalk (a :: b :: r) a (b :: r) rfl hc.2.1 hp.2.2
    have hlast_eq : (a :: b :: r).getLast (List.cons_ne_nil _ _) = (b :: r).getLast hbr_ne :=
      List.getLast_cons hbr_ne
    have hadj_close : G.Adj ((a :: b :: r).getLast (List.cons_ne_nil _ _)) a := by
      rw [hlast_eq]
      exact hc.2.2 s((b :: r).getLast hbr_ne, a) (by rw [hce]; simp)
    have hnot_mem : s(a, (a :: b :: r).getLast (List.cons_ne_nil _ _)) ∉ p.reverse.edges := by
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, hp_edges, hlast_eq]
      intro hmem
      simp only [pathEdges_cons_cons, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · rw [Sym2.eq_iff] at heq
        have ha_not : a ∉ b :: r := (List.nodup_cons.mp hc.2.1).1
        have hb_not : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp hc.2.1).2).1
        rcases heq with ⟨_, hlast_b⟩ | ⟨h1, _⟩
        · rw [List.getLast_cons hr_ne] at hlast_b
          exact hb_not (hlast_b ▸ List.getLast_mem hr_ne)
        · exact ha_not (h1 ▸ List.mem_cons_self)
      · have hv_mem : ∀ (l : List V) (x y : V), s(x, y) ∈ pathEdges l → x ∈ l := by
          intro l
          induction l with
          | nil => intro _ _ h; simp [pathEdges] at h
          | cons u t ih =>
            cases t with
            | nil => intro _ _ h; simp [pathEdges] at h
            | cons v' r' =>
              intro x y h
              simp only [pathEdges_cons_cons, List.mem_cons] at h
              rcases h with heq | h'
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
              · exact List.mem_cons_of_mem u (ih x y h')
        exact (List.nodup_cons.mp hc.2.1).1 (hv_mem (b :: r) a _ htail)
    let cyc : G.Walk a a := SimpleGraph.Walk.cons hadj_close.symm p.reverse
    have hcyc : cyc.IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff p.reverse hadj_close.symm).mpr ⟨hp_path.reverse, hnot_mem⟩
    refine ⟨a, cyc, hcyc, ?_⟩
    ext e
    simp only [cyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse,
      List.mem_toFinset, List.mem_cons, List.mem_reverse, hp_edges, hce, List.mem_append,
      List.mem_singleton, hlast_eq, Sym2.eq_swap (a := (b :: r).getLast hbr_ne) (b := a)]
    tauto

/-- Convert IsDecomp G [] C into a Finset of pairwise disjoint IsCycleEdgeSet' covering G.edgeFinset. -/
lemma cycleDecomp_to_finset [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : List (List V)} (hD : IsDecomp G [] C) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet' G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      D.card ≤ C.length := by
  have hflat : ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    have := hD.2.2; simpa [decompEdgeList] using this
  have hnod : (C.flatMap cycleEdges).Nodup := by
    rw [← Multiset.coe_nodup, hflat]; exact G.edgeSet.toFinite.toFinset.nodup
  have hpair_disj := (List.nodup_flatMap.mp hnod).2
  let D : Finset (Finset (Sym2 V)) := (C.map (fun c => (cycleEdges c).toFinset)).toFinset
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [D, List.mem_toFinset, List.mem_map] at hS
    obtain ⟨c, hcC, rfl⟩ := hS
    exact isLCycle_to_isCycleEdgeSet (hD.2.1 c hcC)
  · intro S hS T hT hST
    simp only [Finset.mem_coe, D, List.mem_toFinset, List.mem_map] at hS hT
    obtain ⟨c1, hc1, rfl⟩ := hS
    obtain ⟨c2, hc2, rfl⟩ := hT
    have hc12 : c1 ≠ c2 := fun h => hST (h ▸ rfl)
    obtain ⟨i, rfl⟩ := List.get_of_mem hc1
    obtain ⟨j, rfl⟩ := List.get_of_mem hc2
    have hij : i ≠ j := fun h => hc12 (h ▸ rfl)
    have hdisj_list : List.Disjoint (cycleEdges (C.get i)) (cycleEdges (C.get j)) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (List.pairwise_iff_get.mp hpair_disj) i j hlt
      · exact ((List.pairwise_iff_get.mp hpair_disj) j i hgt).symm
    change Disjoint (cycleEdges (C.get i)).toFinset (cycleEdges (C.get j)).toFinset
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hdisj_list (List.mem_toFinset.mp he1) (List.mem_toFinset.mp he2)
  · ext e
    simp only [Finset.mem_sup, id_eq, D, List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨S, ⟨c, hcC, rfl⟩, he⟩
      exact (hD.2.1 c hcC).2.2 e (List.mem_toFinset.mp he)
    · intro he
      have hm : e ∈ C.flatMap cycleEdges := by
        have : e ∈ ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) := by
          rw [hflat]; exact (Set.Finite.mem_toFinset _).mpr he
        exact Multiset.mem_coe.mp this
      obtain ⟨c, hcC, hec⟩ := List.mem_flatMap.mp hm
      exact ⟨(cycleEdges c).toFinset, ⟨c, hcC, rfl⟩, List.mem_toFinset.mpr hec⟩
  · calc D.card ≤ (C.map (fun c => (cycleEdges c).toFinset)).length := List.toFinset_card_le _
      _ = C.length := List.length_map _

/-- Hajos' conjecture for ALL connected Eulerian graphs on 3 <= n <= 8 vertices! -/
lemma hajos_le_8 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_le : Fintype.card V ≤ 8) (hn_ge : 3 ≤ Fintype.card V)
    (hconn : G.Connected) (heven : ∀ v : V, Even (G.degree v)) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet' G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1 := by
  by_cases hdeg4 : ∀ v : V, G.degree v ≤ 4
  · -- Case 1: Delta(G) <= 4 -> Granville-Moisiadis (HajosJ.claim_all)
    set E := G.edgeFinset with hEdef
    have hnb : ∀ v, HajosJ.nbrs E v = G.neighborFinset v := by
      intro v; ext t; simp [HajosJ.mem_nbrs, hEdef]
    have hG : HajosJ.Good E := by
      refine ⟨fun e he => ?_, fun v => ?_⟩
      · rw [hEdef, SimpleGraph.mem_edgeFinset] at he
        exact G.not_isDiag_of_mem_edgeSet he
      · rw [hnb, SimpleGraph.card_neighborFinset_eq_degree]
        have hle := hdeg4 v
        obtain ⟨k, hk⟩ := heven v
        omega
    have hne : E.Nonempty := by
      have hV2 : 1 < Fintype.card V := by omega
      obtain ⟨v, w, hvw⟩ := Fintype.exists_pair_of_one_lt_card hV2
      obtain ⟨p⟩ := hconn v w
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ hvu _ =>
        exact ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hvu⟩
    obtain ⟨D, hD, hb⟩ := HajosJ.claim_all _ E rfl hG hne
    refine ⟨D, ?_, ?_, hD.2.2, ?_⟩
    · intro S hS
      obtain ⟨v, c, hc, hcS⟩ := hD.1 S hS
      have hsub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
        intro e he
        have : e ∈ S := by rw [← hcS]; simpa using he
        have := HajosJ.decomp_subset hD hS this
        rw [hEdef, SimpleGraph.mem_edgeFinset] at this
        exact this
      refine ⟨v, c.transfer G hsub, hc.transfer hsub, ?_⟩
      rw [SimpleGraph.Walk.edges_transfer]; exact hcS
    · intro S hS T hT hST
      exact hD.2.1 S hS T hT hST
    · have : HajosJ.nv E ≤ Fintype.card V := Finset.card_le_univ _
      omega
  · -- Case 2: exists v with deg v >= 5 -> since even and < card V <= 8, deg v = 6!
    push Not at hdeg4
    obtain ⟨v, hv5⟩ := hdeg4
    have hvlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    obtain ⟨kv, hkv⟩ := heven v
    have hv6 : G.degree v = 6 := by omega
    let S : Finset V := G.neighborFinset v
    let starE : Finset (Sym2 V) := S.image (fun u => s(v, u))
    let H : SimpleGraph V := G.deleteEdges (starE : Set (Sym2 V))
    have hS_card : S.card = 6 := by rw [G.card_neighborFinset_eq_degree v, hv6]
    have hH_adj : ∀ x y : V, H.Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
      intro x y
      simp only [H, SimpleGraph.deleteEdges_adj, Finset.mem_coe, starE, Finset.mem_image, S,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxy, hnot⟩
        refine ⟨hxy, fun hxv => hnot ⟨y, hxv ▸ hxy, hxv ▸ rfl⟩,
          fun hyv => hnot ⟨x, hyv ▸ hxy.symm, by rw [hyv, Sym2.eq_swap]⟩⟩
      · rintro ⟨hxy, hxv, hyv⟩
        refine ⟨hxy, ?_⟩
        rintro ⟨u, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxv rfl
        · exact hyv rfl
    have hHv0 : deg H v = 0 := by
      unfold deg; rw [Finset.card_eq_zero]; ext y; simp [hH_adj]
    have hH_deg_S : ∀ u ∈ S, deg H u + 1 = G.degree u := by
      intro u hu
      have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
      rw [← G.card_neighborFinset_eq_degree u,
        ← Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr huv)]
      unfold deg
      congr 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset, hH_adj]
      constructor
      · rintro ⟨huy, _, hyv⟩; exact ⟨hyv, huy⟩
      · rintro ⟨hyv, huy⟩; exact ⟨huy, huv.ne, hyv⟩
    have hH_deg_other : ∀ u : V, u ≠ v → u ∉ S → deg H u = G.degree u := by
      intro u huv huS
      rw [← G.card_neighborFinset_eq_degree u]
      unfold deg
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, hH_adj]
      constructor
      · rintro ⟨huy, _, _⟩; exact huy
      · intro huy; exact ⟨huy, huv, fun hyv => huS ((G.mem_neighborFinset v u).mpr (hyv ▸ huy.symm))⟩
    have hact_le : (activeVerts H).card ≤ Fintype.card V - 1 := by
      have hv_not_act : v ∉ activeVerts H := by simp [activeVerts, hHv0]
      have hsub : activeVerts H ⊆ Finset.univ.erase v := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hv_not_act (h ▸ hx), Finset.mem_univ x⟩
      calc (activeVerts H).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    obtain ⟨P, C, hD, hbound⟩ := lovasz_strong H
    have hPC_le : 2 * (P.length + C.length) ≤ Fintype.card V - 1 := hbound.trans hact_le
    have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
    have hsum_end : ∑ x : V, endCount P x = 2 * P.length := sum_endCount_eq_twice_length P hP2
    have hend_odd_S : ∀ u ∈ S, Odd (endCount P u) := by
      intro u hu
      have hpar := degree_parity_endCount hD u
      rw [← deg_eq_degree H u] at hpar
      have hd := hH_deg_S u hu
      obtain ⟨k, hk⟩ := heven u
      rw [Nat.odd_iff]; omega
    have hsum_S_ge : 6 ≤ ∑ u ∈ S, endCount P u := by
      calc 6 = ∑ _u ∈ S, 1 := by simp [hS_card]
        _ ≤ ∑ u ∈ S, endCount P u := Finset.sum_le_sum (fun u hu => by obtain ⟨k, hk⟩ := hend_odd_S u hu; omega)
    have hsum_S_le : ∑ u ∈ S, endCount P u ≤ 2 * P.length := by
      rw [← hsum_end]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    -- Forced: P.length = 3, C = [], endCount P x = if x ∈ S then 1 else 0!
    have hP3 : P.length = 3 := by omega
    have hC0 : C.length = 0 := by omega
    have hend_S : ∀ x : V, endCount P x = if x ∈ S then 1 else 0 := by
      have hsum_eq_S : ∑ u ∈ S, endCount P u = 6 := by omega
      have hsum_comp : ∑ x ∈ Finset.univ \ S, endCount P x = 0 := by
        have htot : (∑ u ∈ S, endCount P u) + (∑ x ∈ Finset.univ \ S, endCount P x) =
            ∑ x : V, endCount P x := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
        omega
      intro x
      by_cases hxS : x ∈ S
      · simp only [hxS, ite_true]
        have h1 : 1 ≤ endCount P x := by obtain ⟨k, hk⟩ := hend_odd_S x hxS; omega
        by_contra hne1
        have hge2 : 2 ≤ endCount P x := by omega
        have hlt : 6 < ∑ u ∈ S, endCount P u := by
          rw [← Finset.add_sum_erase _ _ hxS]
          have hrest : (S.erase x).card ≤ ∑ u ∈ S.erase x, endCount P u := by
            calc (S.erase x).card = ∑ _u ∈ S.erase x, 1 := by simp
              _ ≤ ∑ u ∈ S.erase x, endCount P u := Finset.sum_le_sum (fun u hu => by
                obtain ⟨k, hk⟩ := hend_odd_S u (Finset.mem_of_mem_erase hu); omega)
          have hcer := Finset.card_erase_of_mem hxS
          omega
        omega
      · simp only [hxS, ite_false]
        have hxcomp : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
        have hle := Finset.single_le_sum (f := fun y => endCount P y) (fun _ _ => Nat.zero_le _) hxcomp
        omega
    have hv_not_P : ∀ p ∈ P, v ∉ p := by
      intro p hpP hvp
      have hp := hD.1 p hpP
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hvp
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => have := hp.1; rw [heq] at this; simp at this
        | cons w r =>
          have hadj : H.Adj v w := hp.2.2 s(v, w) (by rw [heq]; simp [pathEdges])
          exact ((hH_adj v w).mp hadj).2.1 rfl
      | cons a t =>
        have hne : a :: t ≠ [] := List.cons_ne_nil _ _
        have hadj : H.Adj ((a :: t).getLast hne) v := hp.2.2 s((a :: t).getLast hne, v) (by
          rw [heq, pathEdges_append_ne_nil (a :: t) (v :: l₂) hne (List.cons_ne_nil _ _)]; simp)
        exact ((hH_adj _ v).mp hadj).2.2 rfl
    have hH_def : H = G.deleteEdges ((G.neighborFinset v).image (fun u => s(v, u)) : Set (Sym2 V)) := by
      rfl
    have hCG : IsDecomp G [] (P.map (fun p => v :: p) ++ C) :=
      close_paths_through_vertex H hH_def hD hv_not_P hend_S
    obtain ⟨D, hDcyc, hDdisj, hDsup, hDcard⟩ := cycleDecomp_to_finset hCG
    refine ⟨D, hDcyc, hDdisj, hDsup, ?_⟩
    simp only [List.length_append, List.length_map, hP3, hC0] at hDcard
    omega

/-- Main theorem for Hajos n <= 10 with a cut vertex. -/
theorem hajos_cut_le_10 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_le : Fintype.card V ≤ 10) (hconn : G.Connected) (heven : ∀ v : V, Even (G.degree v))
    (hn_ge : 7 ≤ Fintype.card V) (hdeg2 : ∀ v, 2 ≤ G.degree v)
    (hcut : ∃ c : V, ¬ (G.induce ({c}ᶜ : Set V)).Connected) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet' G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1 := by
  obtain ⟨c, hc_disc⟩ := hcut
  have hex_a : ∃ a : V, a ≠ c := by
    have h1 : 1 < Fintype.card V := by omega
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h1
    by_cases hx : x = c
    · exact ⟨y, fun h => hxy (hx.trans h.symm)⟩
    · exact ⟨x, hx⟩
  obtain ⟨a, ha_ne⟩ := hex_a
  let Gc := G.induce ({c}ᶜ : Set V)
  let A : Finset V := Finset.univ.filter (fun x => ∃ hx : x ≠ c, Gc.Reachable ⟨a, ha_ne⟩ ⟨x, hx⟩)
  let B : Finset V := (Finset.univ.erase c) \ A
  have ha_A : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_ne, SimpleGraph.Reachable.rfl⟩
  have hc_not_A : c ∉ A := by intro h; exact (Finset.mem_filter.mp h).2.1 rfl
  have hc_not_B : c ∉ B := by intro h; exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hB_ne : B.Nonempty := by
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty] at hBempty
    apply hc_disc
    haveI : Nonempty ({c}ᶜ : Set V) := ⟨⟨a, ha_ne⟩⟩
    refine SimpleGraph.Connected.mk (fun x y => ?_)
    have hreach : ∀ z : ({c}ᶜ : Set V), Gc.Reachable ⟨a, ha_ne⟩ z := by
      intro z
      have hz_er : z.1 ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩
      have hz_A : z.1 ∈ A := by
        by_contra hnot
        have : z.1 ∈ B := Finset.mem_sdiff.mpr ⟨hz_er, hnot⟩
        rw [hBempty] at this; exact Finset.notMem_empty _ this
      exact (Finset.mem_filter.mp hz_A).2.2
    exact (hreach x).symm.trans (hreach y)
  obtain ⟨b, hb_B⟩ := hB_ne
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hA_sub_er : A ⊆ Finset.univ.erase c := fun x hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
  have hAB_union : A ∪ B = Finset.univ.erase c := Finset.union_sdiff_of_subset hA_sub_er
  -- No edge of G goes between A and B!
  have hno_cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hxA y hyB hxy
    have hx_ne : x ≠ c := (Finset.mem_filter.mp hxA).2.1
    have hy_ne : y ≠ c := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyB).1).1
    have hrx : Gc.Reachable ⟨a, ha_ne⟩ ⟨x, hx_ne⟩ := (Finset.mem_filter.mp hxA).2.2
    have hxy_c : Gc.Adj ⟨x, hx_ne⟩ ⟨y, hy_ne⟩ := hxy
    have hyA : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_ne, hrx.trans hxy_c.reachable⟩
    exact (Finset.mem_sdiff.mp hyB).2 hyA
  -- Build induced subgraphs G1 on insert c A and G2 on insert c B
  let S1 : Finset V := insert c A
  let S2 : Finset V := insert c B
  let G1 : SimpleGraph S1 := G.induce (S1 : Set V)
  let G2 : SimpleGraph S2 := G.induce (S2 : Set V)
  have hS1_card : S1.card = A.card + 1 := Finset.card_insert_of_notMem hc_not_A
  have hS2_card : S2.card = B.card + 1 := Finset.card_insert_of_notMem hc_not_B
  have hAB_sum : A.card + B.card = Fintype.card V - 1 := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  have hS1_ge3 : 3 ≤ Fintype.card S1 := by
    rw [Fintype.card_coe]
    have hsub : insert a (G.neighborFinset a) ⊆ S1 := by
      intro x hx
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx
      rcases hx with rfl | hax
      · exact Finset.mem_insert_of_mem ha_A
      · by_cases hxc : x = c
        · subst x; exact Finset.mem_insert_self c A
        · apply Finset.mem_insert_of_mem
          by_contra hxnotA
          have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ _⟩, hxnotA⟩
          exact hno_cross a ha_A x hxB hax
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
      G.card_neighborFinset_eq_degree a] at hcard
    have := hdeg2 a; omega
  have hS2_ge3 : 3 ≤ Fintype.card S2 := by
    rw [Fintype.card_coe]
    have hsub : insert b (G.neighborFinset b) ⊆ S2 := by
      intro x hx
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx
      rcases hx with rfl | hbx
      · exact Finset.mem_insert_of_mem hb_B
      · by_cases hxc : x = c
        · subst x; exact Finset.mem_insert_self c B
        · apply Finset.mem_insert_of_mem
          by_contra hxnotB
          have hxA : x ∈ A := by
            have := hAB_union ▸ Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ x⟩
            exact (Finset.mem_union.mp this).resolve_right hxnotB
          exact hno_cross x hxA b hb_B hbx.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self b),
      G.card_neighborFinset_eq_degree b] at hcard
    have := hdeg2 b; omega
  have hS1_le8 : Fintype.card S1 ≤ 8 := by rw [Fintype.card_coe]; rw [Fintype.card_coe] at hS2_ge3; omega
  have hS2_le8 : Fintype.card S2 ≤ 8 := by rw [Fintype.card_coe]; rw [Fintype.card_coe] at hS1_ge3; omega
  -- Helper: any walk in G from x ∈ U (where U ∈ {A, B}, no edge to opposite) to c has a subwalk inside insert c U!
  have hreach_c : ∀ (U : Finset V) (hcU : c ∉ U)
      (hclosed : ∀ x ∈ U, ∀ y : V, G.Adj x y → y ∈ insert c U),
      (G.induce ((insert c U : Finset V) : Set V)).Connected := by
    intro U hcU hclosed
    let SU := insert c U
    let GU := G.induce (SU : Set V)
    have hto_c : ∀ x : SU, GU.Reachable x ⟨c, Finset.mem_insert_self c U⟩ := by
      intro x
      obtain ⟨w⟩ := hconn x.1 c
      have haux : ∀ (u v_end : V) (w : G.Walk u v_end), v_end = c → ∀ (hu : u ∈ SU),
          GU.Reachable ⟨u, hu⟩ ⟨c, Finset.mem_insert_self c U⟩ := by
        intro u v_end w
        induction w with
        | nil => intro hvc hu; subst hvc; exact SimpleGraph.Reachable.rfl
        | @cons u v w' huv rest ih =>
          intro hvc hu
          by_cases huc : u = c
          · subst u; exact SimpleGraph.Reachable.rfl
          · have huU : u ∈ U := (Finset.mem_insert.mp hu).resolve_left huc
            have hvSU : v ∈ SU := hclosed u huU v huv
            have hadj : GU.Adj ⟨u, hu⟩ ⟨v, hvSU⟩ := huv
            exact hadj.reachable.trans (ih hvc hvSU)
      exact haux x.1 c w rfl x.2
    haveI : Nonempty SU := ⟨⟨c, Finset.mem_insert_self c U⟩⟩
    refine SimpleGraph.Connected.mk (fun x y => (hto_c x).trans (hto_c y).symm)
  have hA_closed : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∈ S1 := by
    intro x hxA y hxy
    by_cases hyc : y = c
    · subst y; exact Finset.mem_insert_self c A
    · apply Finset.mem_insert_of_mem
      by_contra hnotA
      exact hno_cross x hxA y (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyc, Finset.mem_univ y⟩, hnotA⟩) hxy
  have hB_closed : ∀ x ∈ B, ∀ y : V, G.Adj x y → y ∈ S2 := by
    intro x hxB y hxy
    by_cases hyc : y = c
    · subst y; exact Finset.mem_insert_self c B
    · apply Finset.mem_insert_of_mem
      by_contra hnotB
      have hyA : y ∈ A := (Finset.mem_union.mp (hAB_union ▸ Finset.mem_erase.mpr ⟨hyc, Finset.mem_univ y⟩)).resolve_right hnotB
      exact hno_cross y hyA x hxB hxy.symm
  have hG1_conn : G1.Connected := hreach_c A hc_not_A hA_closed
  have hG2_conn : G2.Connected := hreach_c B hc_not_B hB_closed
  -- Degrees in G1 and G2 are all even!
  have heven_ind : ∀ (U : Finset V) (hcU : c ∉ U)
      (hclosed : ∀ x ∈ U, ∀ y : V, G.Adj x y → y ∈ insert c U),
      ∀ x : ↥(insert c U), Even ((G.induce ((insert c U : Finset V) : Set V)).degree x) := by
    intro U hcU hclosed
    let SU := insert c U
    let GU := G.induce (SU : Set V)
    have hdeg_nonc : ∀ x : SU, x.1 ≠ c → Even (GU.degree x) := by
      intro x hxc
      have hxU : x.1 ∈ U := (Finset.mem_insert.mp x.2).resolve_left hxc
      have hcard : GU.degree x = G.degree x.1 := by
        rw [← GU.card_neighborFinset_eq_degree x, ← G.card_neighborFinset_eq_degree x.1]
        refine Finset.card_bij (fun y _ => y.1)
          (fun y hy => (G.mem_neighborFinset x.1 y.1).mpr ((GU.mem_neighborFinset x y).mp hy))
          (fun y1 _ y2 _ heq => Subtype.ext heq)
          (fun y hy => ?_)
        have hxy : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).mp hy
        exact ⟨⟨y, hclosed x.1 hxU y hxy⟩, (GU.mem_neighborFinset x _).mpr hxy, rfl⟩
      rw [hcard]; exact heven x.1
    intro x
    by_cases hxc : x.1 = c
    · have hsum_even : Even (∑ y : SU, GU.degree y) := by
        have hs := GU.sum_degrees_eq_twice_card_edges
        exact hs ▸ even_two_mul _
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at hsum_even
      have hrest_even : Even (∑ y ∈ Finset.univ.erase x, GU.degree y) :=
        Finset.even_sum _ (fun y hy => hdeg_nonc y (fun hyc =>
          (Finset.mem_erase.mp hy).1 (Subtype.ext (hyc.trans hxc.symm))))
      exact (Nat.even_add.mp hsum_even).mpr hrest_even
    · exact hdeg_nonc x hxc
  have hG1_even : ∀ x : S1, Even (G1.degree x) := heven_ind A hc_not_A hA_closed
  have hG2_even : ∀ x : S2, Even (G2.degree x) := heven_ind B hc_not_B hB_closed
  -- Apply hajos_le_8 to G1 and G2!
  obtain ⟨D1, hD1_cyc, hD1_disj, hD1_sup, hD1_card⟩ := hajos_le_8 G1 hS1_le8 hS1_ge3 hG1_conn hG1_even
  obtain ⟨D2, hD2_cyc, hD2_disj, hD2_sup, hD2_card⟩ := hajos_le_8 G2 hS2_le8 hS2_ge3 hG2_conn hG2_even
  -- Push forward cycle edge sets from G.induce S to G!
  let pushEdge {U : Finset V} (S : Finset (Sym2 U)) : Finset (Sym2 V) :=
    S.image (Sym2.map Subtype.val)
  have hpush_inj : ∀ {U : Finset V}, Function.Injective (Sym2.map (Subtype.val : U → V)) :=
    fun {_} => Sym2.map.injective Subtype.val_injective
  have hpush_cyc : ∀ {U : Finset V} (S : Finset (Sym2 U)),
      IsCycleEdgeSet' (G.induce (U : Set V)) S → IsCycleEdgeSet' G (pushEdge S) := by
    intro U S ⟨v, cyc, hcyc, hce⟩
    let emb : G.induce (U : Set V) ↪g G := SimpleGraph.Embedding.induce (U : Set V)
    refine ⟨emb.toHom v, cyc.map emb.toHom, hcyc.map emb.injective, ?_⟩
    rw [SimpleGraph.Walk.edges_map]
    ext e
    simp only [pushEdge, List.mem_toFinset, List.mem_map, Finset.mem_image, ← hce]
    rfl
  let D1' : Finset (Finset (Sym2 V)) := D1.image pushEdge
  let D2' : Finset (Finset (Sym2 V)) := D2.image pushEdge
  -- Every edge in pushEdge (G1.edgeFinset) has an endpoint in A, every edge in pushEdge (G2.edgeFinset) in B!
  have hD1'_sub : ∀ S ∈ D1', ∀ e ∈ S, ∃ x ∈ A, x ∈ e := by
    intro S hS e he
    obtain ⟨T, hTD1, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨e', he'T, rfl⟩ := Finset.mem_image.mp he
    have he'G1 : e' ∈ G1.edgeFinset := by
      rw [← hD1_sup]; exact Finset.mem_sup.mpr ⟨T, hTD1, he'T⟩
    induction e' using Sym2.ind with
    | _ u w =>
      have huw : G.Adj u.1 w.1 := (SimpleGraph.mem_edgeFinset.mp he'G1)
      by_cases huc : u.1 = c
      · have hwc : w.1 ≠ c := fun h => huw.ne (huc.trans h.symm)
        exact ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hwc, by simp⟩
      · exact ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left huc, by simp⟩
  have hD2'_sub : ∀ S ∈ D2', ∀ e ∈ S, ∀ x ∈ A, x ∉ e := by
    intro S hS e he x hxA hx_e
    obtain ⟨T, hTD2, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨e', he'T, rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ u w =>
      simp only [Sym2.map_pair_eq, Sym2.mem_iff] at hx_e
      rcases hx_e with rfl | rfl
      · rcases Finset.mem_insert.mp u.2 with huc | huB
        · exact hc_not_A (huc ▸ hxA)
        · exact Finset.disjoint_left.mp hAB_disj hxA huB
      · rcases Finset.mem_insert.mp w.2 with hwc | hwB
        · exact hc_not_A (hwc ▸ hxA)
        · exact Finset.disjoint_left.mp hAB_disj hxA hwB
  refine ⟨D1' ∪ D2', ?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with h1 | h2
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h1; exact hpush_cyc T (hD1_cyc T hT)
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h2; exact hpush_cyc T (hD2_cyc T hT)
  · intro S hS T hT hST
    simp only [Finset.mem_coe, Finset.mem_union] at hS hT
    rcases hS with hS1 | hS2 <;> rcases hT with hT1 | hT2
    · obtain ⟨U1, hU1, rfl⟩ := Finset.mem_image.mp hS1
      obtain ⟨U2, hU2, rfl⟩ := Finset.mem_image.mp hT1
      have hne : U1 ≠ U2 := fun h => hST (h ▸ rfl)
      change Disjoint (pushEdge U1) (pushEdge U2)
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨e1, he1', rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, he2', heq⟩ := Finset.mem_image.mp he2
      have : e1 = e2 := hpush_inj heq.symm
      subst this
      exact Finset.disjoint_left.mp (hD1_disj hU1 hU2 hne) he1' he2'
    · change Disjoint S T
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨x, hxA, hxe⟩ := hD1'_sub S hS1 e he1
      exact hD2'_sub T hT2 e he2 x hxA hxe
    · change Disjoint S T
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨x, hxA, hxe⟩ := hD1'_sub T hT1 e he2
      exact hD2'_sub S hS2 e he1 x hxA hxe
    · obtain ⟨U1, hU1, rfl⟩ := Finset.mem_image.mp hS2
      obtain ⟨U2, hU2, rfl⟩ := Finset.mem_image.mp hT2
      have hne : U1 ≠ U2 := fun h => hST (h ▸ rfl)
      change Disjoint (pushEdge U1) (pushEdge U2)
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨e1, he1', rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, he2', heq⟩ := Finset.mem_image.mp he2
      have : e1 = e2 := hpush_inj heq.symm
      subst this
      exact Finset.disjoint_left.mp (hD2_disj hU1 hU2 hne) he1' he2'
  · ext e
    simp only [Finset.mem_sup, id_eq, Finset.mem_union, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨S, hS1 | hS2, he⟩
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS1
        obtain ⟨e', he'T, rfl⟩ := Finset.mem_image.mp he
        have he'G1 : e' ∈ G1.edgeFinset := by rw [← hD1_sup]; exact Finset.mem_sup.mpr ⟨T, hT, he'T⟩
        induction e' using Sym2.ind with
        | _ u w =>
          have huw : G1.Adj u w := SimpleGraph.mem_edgeFinset.mp he'G1
          simp only [Sym2.map_mk]; exact huw
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS2
        obtain ⟨e', he'T, rfl⟩ := Finset.mem_image.mp he
        have he'G2 : e' ∈ G2.edgeFinset := by rw [← hD2_sup]; exact Finset.mem_sup.mpr ⟨T, hT, he'T⟩
        induction e' using Sym2.ind with
        | _ u w =>
          have huw : G2.Adj u w := SimpleGraph.mem_edgeFinset.mp he'G2
          simp only [Sym2.map_mk]; exact huw
    · intro he
      induction e using Sym2.ind with
      | _ u w =>
        have huw : G.Adj u w := he
        by_cases huA : u ∈ A
        · have hwS1 : w ∈ S1 := hA_closed u huA w huw
          have he1 : s((⟨u, Finset.mem_insert_of_mem huA⟩ : S1), ⟨w, hwS1⟩) ∈ G1.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr huw
          rw [← hD1_sup, Finset.mem_sup] at he1
          obtain ⟨T, hT, heT⟩ := he1
          exact ⟨pushEdge T, Or.inl (Finset.mem_image.mpr ⟨T, hT, rfl⟩),
            Finset.mem_image.mpr ⟨_, heT, rfl⟩⟩
        · by_cases hwA : w ∈ A
          · have huS1 : u ∈ S1 := hA_closed w hwA u huw.symm
            have he1 : s((⟨u, huS1⟩ : S1), ⟨w, Finset.mem_insert_of_mem hwA⟩) ∈ G1.edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr huw
            rw [← hD1_sup, Finset.mem_sup] at he1
            obtain ⟨T, hT, heT⟩ := he1
            exact ⟨pushEdge T, Or.inl (Finset.mem_image.mpr ⟨T, hT, rfl⟩),
              Finset.mem_image.mpr ⟨_, heT, rfl⟩⟩
          · -- Neither u nor w is in A -> both are in insert c B = S2!
            have huS2 : u ∈ S2 := by
              by_cases huc : u = c
              · subst u; exact Finset.mem_insert_self c B
              · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huc, Finset.mem_univ _⟩, huA⟩)
            have hwS2 : w ∈ S2 := by
              by_cases hwc : w = c
              · subst w; exact Finset.mem_insert_self c B
              · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwc, Finset.mem_univ _⟩, hwA⟩)
            have he2 : s((⟨u, huS2⟩ : S2), ⟨w, hwS2⟩) ∈ G2.edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr huw
            rw [← hD2_sup, Finset.mem_sup] at he2
            obtain ⟨T, hT, heT⟩ := he2
            exact ⟨pushEdge T, Or.inr (Finset.mem_image.mpr ⟨T, hT, rfl⟩),
              Finset.mem_image.mpr ⟨_, heT, rfl⟩⟩
  · have hcard_le : (D1' ∪ D2').card ≤ D1.card + D2.card :=
      (Finset.card_union_le D1' D2').trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    rw [Fintype.card_coe] at hD1_card hD2_card
    omega

end Helpers

end HajosCutR1H2

theorem OMA.solution : OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ hn_le hconn heven _ hn_ge hdeg2 _ hcut
  exact HajosCutR1H2.hajos_cut_le_10 G hn_le hconn heven hn_ge hdeg2 hcut
