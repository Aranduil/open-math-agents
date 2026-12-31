import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_three_eight.R2.H2.R1.H3.R1 of step RamseyNumbers.ramsey_number_three_eight.R2.H2.R1.H3
-- Credit: @para1lel

/-!
# The irregular case via maximal independent rows

This treats H3 of @lee-pedri's R2.H2.R1. We adapt the neighbourhood
method from McKay and Zhang, The value of the Ramsey number R(3,8),
J. Graph Theory 16 (1992), 99–105. H1 is the same five-row test
used in our #360485.

Choose a pivot x of degree five or six. Its non-neighbours form
a triangle-free core K of order 22 or 21 with no independent
seven-set. For each neighbour of x, enlarge its contacts in K to
a maximal independent row. Row repetitions are allowed. For every
independent set S of K, all the neighbours whose enlarged rows
miss S are independent together with S, so their number plus |S|
is at most seven.

* On 22 vertices H1 asks only about pairs of rows and six-sets.
* On 21 vertices use pairs of rows against six-sets and triples
  against five-sets. H2 asks for a structural feature of the
  survivors. Some degree-four vertex belongs to four rows.
  Its neighbourhood in K is an independent four-set missed by
  all four rows, contradicting the preceding bound.

The finite hypotheses are motivated by an external check of the
catalogues at https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
(including the order-21 census of Brinkmann and Goedgebeur).
On 22 vertices no graph in the 191 supplied admits five rows.
On 21 vertices, among 1,118,436 graphs, 6,977 admit six rows
passing the pair test. Only four row multisets on three graphs
survive the triple test. Each has the degree-four obstruction.
The census and these checks are not used as Lean proof terms.
Both finite tests remain to be formalized.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1_H3_R1
open Finset SimpleGraph RamseyNumbers
open scoped Classical

lemma join_sets {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (left : Gᶜ.IsClique A) (right : Gᶜ.IsClique B)
    (no : ∀ i ∈ A, ∀ j ∈ B, ¬ G.Adj i j) :
    Gᶜ.IsClique (A ∪ B : Finset V) := by
  intro i hi j hj ne
  rcases mem_union.mp hi with ia | ib <;> rcases mem_union.mp hj with ja | jb
  · exact left ia ja ne
  · exact ⟨ne, no i ia j jb⟩
  · exact ⟨ne, fun e => no j ja i ib e.symm⟩
  · exact right ib jb ne

lemma extend {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V)
    (ind : Gᶜ.IsClique S) (no : ∀ i ∈ S, ¬ G.Adj x i) :
    Gᶜ.IsClique (insert x S : Finset V) := by
  have join := join_sets G {x} S (by simp) (by exact ind) (by simpa using no)
  simpa using join

lemma cap {V : Type} (G : SimpleGraph V) (free : Gᶜ.CliqueFree 8)
    (S : Finset V) (hS : Gᶜ.IsClique S) : S.card ≤ 7 := by
  by_contra! many
  exact free.mono (show 8 ≤ S.card by omega) S ⟨hS, rfl⟩

lemma cap_off {V : Type} (G : SimpleGraph V) (free : Gᶜ.CliqueFree 8)
    (S : Finset V) (hS : Gᶜ.IsClique S) (x : V)
    (off : x ∉ S) (no : ∀ i ∈ S, ¬ G.Adj x i) : S.card ≤ 6 := by
  have h := cap G free _ (extend G S x hS no)
  rw [card_insert_of_notMem off] at h
  omega

lemma saturated {U : Type} [Fintype U] (K : SimpleGraph U) (C : Finset U)
    (ind : Kᶜ.IsClique C) :
    ∃ D : Finset U, C ⊆ D ∧ Kᶜ.IsClique D ∧ (∀ v, v ∉ D → ∃ w ∈ D, K.Adj v w) := by
  obtain ⟨D, sub, free, mx⟩ := Finite.exists_le_maximal
    (p := fun D : Finset U => Kᶜ.IsClique D) (a := C) ind
  refine ⟨D, sub, free, ?_⟩
  intro v hv
  by_contra! no
  have back : insert v D ⊆ D := mx (extend K D v free no) (subset_insert _ _)
  exact hv (back (mem_insert_self _ _))

lemma split_rows {n d : ℕ} (size : n + d + 1 = 28)
    (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 8)
    (x : Fin 28) (deg : G.degree x = d) :
    ∃ (K : SimpleGraph (Fin n)) (M : Fin d → Finset (Fin n)),
      K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
      (∀ i, Kᶜ.IsClique (M i)) ∧
      (∀ i v, v ∉ M i → ∃ w ∈ M i, K.Adj v w) ∧
      (∀ S : Finset (Fin n), Kᶜ.IsClique S →
        S.card + (univ.filter (fun i => Disjoint S (M i))).card ≤ 7) := by
  let U := Gᶜ.neighborFinset x
  let P := G.neighborFinset x
  have nU : U.card = n := by
    unfold U
    rw [card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, deg]
    omega
  have nP : P.card = d := (G.card_neighborFinset_eq_degree x).trans deg
  let t : Fin n ↪ Fin 28 := (U.orderEmbOfFin nU).toEmbedding
  let p : Fin d ↪ Fin 28 := (P.orderEmbOfFin nP).toEmbedding
  have off (u) : Gᶜ.Adj x (t u) :=
    (Gᶜ.mem_neighborFinset x _).mp (U.orderEmbOfFin_mem nU u)
  have on (i) : G.Adj x (p i) :=
    (G.mem_neighborFinset x _).mp (P.orderEmbOfFin_mem nP i)
  let K := G.comap t
  have emb : K ↪g G := SimpleGraph.Embedding.comap t G
  have mapS (S : Finset (Fin n)) (hS : Kᶜ.IsClique S) :
      Gᶜ.IsClique (S.map t) := by
    intro a ha b hb ne
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
    exact ⟨ne, (hS hu hv (fun h => ne (congrArg t h))).2⟩
  have small : Kᶜ.CliqueFree 7 := by
    intro S hS
    have h := cap_off G free _ (mapS S hS.1) x (by
      intro hx
      obtain ⟨u, _, eq⟩ := mem_map.mp hx
      exact (off u).1 eq.symm) (by
      intro u hu
      obtain ⟨v, _, rfl⟩ := mem_map.mp hu
      exact (off v).2)
    rw [card_map, hS.2] at h
    omega
  let A (i : Fin d) := univ.filter (fun u => G.Adj (p i) (t u))
  have ind (i) : Kᶜ.IsClique (A i) := by
    intro u hu v hv ne
    have eu : G.Adj (p i) (t u) := (mem_filter.mp hu).2
    have ev : G.Adj (p i) (t v) := (mem_filter.mp hv).2
    exact ⟨ne, G.isIndepSet_neighborSet_of_triangleFree tri (p i)
      eu ev (t.injective.ne ne)⟩
  choose M enlarge ok maximal using fun i => saturated K (A i) (ind i)
  refine ⟨K, M, tri.comap emb.isContained, small, ok, maximal, ?_⟩
  intro S hS
  let I := univ.filter (fun i => Disjoint S (M i))
  have good : Gᶜ.IsClique (I.map p) := by
    intro a ha b hb ne
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := mem_map.mp hb
    exact ⟨ne, G.isIndepSet_neighborSet_of_triangleFree tri x (on i) (on j) ne⟩
  have apart : Disjoint (S.map t) (I.map p) := by
    apply Finset.disjoint_left.mpr
    intro v h k
    obtain ⟨u, _, rfl⟩ := mem_map.mp h
    obtain ⟨i, _, eq⟩ := mem_map.mp k
    exact (off u).2 (eq ▸ on i)
  have together : Gᶜ.IsClique (S.map t ∪ I.map p : Finset (Fin 28)) := by
    apply join_sets G _ _ (mapS S hS) good
    intro u hu v hv edge
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    have miss : Disjoint S (M i) := (mem_filter.mp hi).2
    exact Finset.disjoint_left.mp miss ha
      (enlarge i (mem_filter.mpr ⟨mem_univ _, edge.symm⟩))
  have h := cap G free _ together
  rw [card_union_of_disjoint apart, card_map, card_map] at h
  exact h

/-- The five-row test on order 22, also used in #360485. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 22), G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    ∀ M : Fin 5 → Finset (Fin 22), (∀ i, Gᶜ.IsClique (M i)) →
      ∃ S : Finset (Fin 22), Gᶜ.IsNClique 6 S ∧
        ∃ i j, i ≠ j ∧ Disjoint S (M i) ∧ Disjoint S (M j)

/-- A degree-four vertex repeated four times in the surviving assignments. -/
def H2 : Prop :=
  ∀ (K : SimpleGraph (Fin 21)) (M : Fin 6 → Finset (Fin 21)),
    K.CliqueFree 3 → Kᶜ.CliqueFree 7 →
    (∀ i, Kᶜ.IsClique (M i)) →
    (∀ i v, v ∉ M i → ∃ w ∈ M i, K.Adj v w) →
    (∀ S : Finset (Fin 21), Kᶜ.IsNClique 6 S →
      (univ.filter (fun i => Disjoint S (M i))).card ≤ 1) →
    (∀ S : Finset (Fin 21), Kᶜ.IsNClique 5 S →
      (univ.filter (fun i => Disjoint S (M i))).card ≤ 2) →
    ∃ v, K.degree v = 4 ∧ (univ.filter (fun i => v ∈ M i)).card = 4

lemma exclude_degree_four (K : SimpleGraph (Fin 21)) (M : Fin 6 → Finset (Fin 21))
    (tri : K.CliqueFree 3) (ok : ∀ i, Kᶜ.IsClique (M i))
    (limit : ∀ S : Finset (Fin 21), Kᶜ.IsClique S →
      S.card + (univ.filter (fun i => Disjoint S (M i))).card ≤ 7)
    (v : Fin 21) (deg : K.degree v = 4)
    (many : (univ.filter (fun i => v ∈ M i)).card = 4) : False := by
  let S := K.neighborFinset v
  have n : S.card = 4 := (K.card_neighborFinset_eq_degree v).trans deg
  have st : Kᶜ.IsClique S := by
    unfold S
    rw [K.coe_neighborFinset, K.isClique_compl]
    exact K.isIndepSet_neighborSet_of_triangleFree tri v
  have sub : univ.filter (fun i => v ∈ M i) ⊆
      univ.filter (fun i => Disjoint S (M i)) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, Finset.disjoint_left.mpr ?_⟩
    intro w hw h
    have e : K.Adj v w := (K.mem_neighborFinset v w).mp hw
    exact (ok i (mem_filter.mp hi).2 h e.ne).2 e
  have cnt := card_le_card sub
  have bound := limit S st
  omega

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1.H3 := by
  intro five six G _ _ bounds low _ _
  by_cases tri : G.CliqueFree 3
  · apply Or.inr
    intro free
    obtain ⟨x, hx⟩ := low
    have lo := (bounds x).1
    rcases show G.degree x = 5 ∨ G.degree x = 6 by omega with deg | deg
    · obtain ⟨K, M, ht, hf, ok, _, limit⟩ :=
        split_rows (n := 22) (d := 5) rfl G tri free x deg
      obtain ⟨S, hS, i, j, ne, di, dj⟩ := five K ht hf M ok
      have sub : ({i, j} : Finset (Fin 5)) ⊆
          univ.filter (fun i => Disjoint S (M i)) := by
        intro a ha
        rcases mem_insert.mp ha with rfl | h
        · exact mem_filter.mpr ⟨mem_univ _, di⟩
        · rw [mem_singleton.mp h]
          exact mem_filter.mpr ⟨mem_univ _, dj⟩
      have cnt := card_le_card sub
      have bound := limit S hS.1
      rw [hS.2] at bound
      rw [card_pair ne] at cnt
      omega
    · obtain ⟨K, M, ht, hf, ok, mx, limit⟩ :=
        split_rows (n := 21) (d := 6) rfl G tri free x deg
      have short (k : ℕ) (S : Finset (Fin 21)) (hS : Kᶜ.IsNClique k S) :
          k + (univ.filter (fun i => Disjoint S (M i))).card ≤ 7 := by
        simpa only [hS.2] using limit S hS.1
      obtain ⟨v, deg4, four⟩ := six K M ht hf ok mx
        (fun S hS => by have h := short 6 S hS; omega)
        (fun S hS => by have h := short 5 S hS; omega)
      exact exclude_degree_four K M ht ok limit v deg4 four
  · exact Or.inl tri

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1_H3_R1
