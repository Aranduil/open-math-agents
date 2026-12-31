import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_three_eight.R2.H2.R1.H2.R1 of step RamseyNumbers.ramsey_number_three_eight.R2.H2.R1.H2
-- Credit: @para1lel

/-!
# Regular triangle-free graphs on twenty-eight vertices

This treats the regular branch H2 of @lee-pedri's R2.H2.R1.
The degree-seven support argument follows R4 and @TheWaler #1730.
H1 below is exactly R4.H2, already proved by @jipper114514.
The two-pivot construction adapts our R3 exceptional-row reduction #360724
and the gluing approach of McKay and Zhang, The value of the Ramsey
number R(3,8), J. Graph Theory 16 (1992), 99–105.

Choose a pivot x. The support lemma gives a non-neighbour y with
exactly one common neighbour z. Remove x, y and both neighbourhoods.
The remaining core K has thirteen vertices and no independent six-set.
The neighbours other than z form two independent sides P and R of
size six each. Their rows A and B, and the row D of z, list contacts
in K. There are no free variables for edges between P and R.

Indeed, if vertices i and j on opposite sides are nonadjacent, then
j meets the independent neighbourhood of i, which has size seven.
This common neighbour has to lie in the core. Conversely, a common
contact rules out an edge by triangle-freeness. Hence cross edges
are exactly the disjoint row pairs. Counting neighbours now fixes
all row sums, including |D| = 5. At a core vertex the degree equation
even determines whether it belongs to D.

H2 is the residual finite problem. For each independent core set S
and each subset J of the second side missing S, form the largest
set I of compatible first-side vertices. At most 64 choices of J
are needed per S. When a side is absent or z can be added, the
bound on the total size drops from seven to six.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1_H2_R1
open Finset SimpleGraph RamseyNumbers
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/RamseyNumbers.ramsey_number_three_eight.R4.lean (via LTS Wiki)
-- Adapted from the R4 upper-bound argument, with its R3 lift and degree lemma from @TheWaler #1730.
theorem lift_deficient {n m s : ℕ} (G : SimpleGraph (Fin n)) (u : Fin m ↪ Fin n)
    (v : Fin s ↪ Fin n) (disj : ∀ i j, u i ≠ v j)
    (indepS : ∀ i j, i ≠ j → ¬G.Adj (v i) (v j))
    (A : Fin m → Finset (Fin s)) (memA : ∀ i j, j ∈ A i ↔ G.Adj (u i) (v j))
    (I : Finset (Fin m)) (free : (G.comap u)ᶜ.IsClique I)
    (deficient : (I.biUnion A).card < I.card) : ¬ Gᶜ.CliqueFree (s+1) := by
  classical
  let J := (I.biUnion A)ᶜ
  let T := I.map u ∪ J.map v
  have apart : Disjoint (I.map u) (J.map v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hy
    exact disj i j eq.symm
  have card : s+1 ≤ T.card := by
    rw [show T=I.map u ∪ J.map v from rfl,Finset.card_union_of_disjoint apart,
      Finset.card_map,Finset.card_map]
    have total := Finset.card_le_univ (I.biUnion A)
    simp only [Fintype.card_fin] at total
    simp only [J,Finset.card_compl,Fintype.card_fin]
    omega
  have cross (i : Fin m) (hi : i∈I) (j : Fin s) (hj : j∈J) : ¬G.Adj (u i) (v j) := by
    intro edge
    exact Finset.mem_compl.mp hj (Finset.mem_biUnion.mpr ⟨i,hi,(memA i j).mpr edge⟩)
  have independent : Gᶜ.IsClique T := by
    intro a ha b hb ne
    refine ⟨ne,?_⟩
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact (free hi hj (fun eq => ne (congrArg u eq))).2
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact cross i hi j hj
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hb
      exact fun e => cross i hi j hj e.symm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
      exact indepS i j (fun eq => ne (congrArg v eq))
  exact fun cf => cf.mono card T ⟨independent,rfl⟩


lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

/-- No uniformly multiple supports at a degree-seven vertex. Exact R4.H2. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 2 ≤ (A i).card) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

lemma unique_pair (pairs : H1) (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (noEight : Gᶜ.CliqueFree 8)
    (reg : ∀ i, G.degree i = 7) (v : Fin 28) :
    ∃ w z, v ≠ w ∧ ¬ G.Adj v w ∧ G.Adj v z ∧ G.Adj w z ∧
      ∀ u, G.Adj v u → G.Adj w u → u = z := by
  have hv := reg v
  let S := G.neighborFinset v
  let T := Gᶜ.neighborFinset v
  have s7 : S.card = 7 := (G.card_neighborFinset_eq_degree v).trans hv
  have t20 : T.card = 20 := by
    change Gᶜ.degree v = 20
    rw [G.degree_compl, Fintype.card_fin, hv]
  let s : Fin 7 ↪ Fin 28 := (S.orderEmbOfFin s7).toEmbedding
  let t : Fin 20 ↪ Fin 28 := (T.orderEmbOfFin t20).toEmbedding
  let F := G.comap t
  have adjS (y : Fin 7) : G.Adj v (s y) :=
    (G.mem_neighborFinset v _).mp (S.orderEmbOfFin_mem s7 y)
  have adjT (i : Fin 20) : Gᶜ.Adj v (t i) :=
    (Gᶜ.mem_neighborFinset v _).mp (T.orderEmbOfFin_mem t20 i)
  have sep (i : Fin 20) (y : Fin 7) : t i ≠ s y := fun eq => (adjT i).2 (eq ▸ adjS y)
  have indepS (x y : Fin 7) (ne : x ≠ y) : ¬G.Adj (s x) (s y) :=
    G.isIndepSet_neighborSet_of_triangleFree tri v (adjS x) (adjS y) (s.injective.ne ne)
  have triF : F.CliqueFree 3 :=
    CliqueFree.comap (SimpleGraph.Embedding.comap t G).isContained tri
  have noSeven : Fᶜ.CliqueFree 7 := by
    intro I hI
    have mapped : Gᶜ.IsNClique 7 (I.map t) := by
      refine ⟨?_, (card_map _).trans hI.card_eq⟩
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (hI.isClique hi hj (fun e => ne (congrArg t e))).2⟩
    exact noEight _ (mapped.insert (a := v) (fun w hw => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hw
      exact adjT i))
  let A (i : Fin 20) := univ.filter (fun y : Fin 7 => G.Adj (t i) (s y))
  have memA (i : Fin 20) (y : Fin 7) : y ∈ A i ↔ G.Adj (t i) (s y) := by simp [A]
  have hall (I : Finset (Fin 20)) (free : Fᶜ.IsClique I) : I.card ≤ (I.biUnion A).card := by
    by_contra! small
    exact lift_deficient G t s sep indepS A memA I free small noEight
  have nonzero (i : Fin 20) : 1 ≤ (A i).card := by simpa using hall {i} (by simp)
  have apart (i j : Fin 20) (edge : F.Adj i j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro y yi yj
    have n := G.isIndepSet_neighborSet_of_triangleFree tri (s y)
    exact n ((memA i y).mp yi).symm ((memA j y).mp yj).symm
      (show t i ≠ t j from (show G.Adj (t i) (t j) from edge).ne) edge
  have capacity (y : Fin 7) : (univ.filter (fun i : Fin 20 => y ∈ A i)).card ≤ 6 := by
    let ys := univ.filter (fun i : Fin 20 => y ∈ A i)
    have notRoot : v ∉ ys.map t := by
      rintro hx
      obtain ⟨i, _, eq⟩ := mem_map.mp hx
      exact (adjT i).1 eq.symm
    have sub : insert v (ys.map t) ⊆ G.neighborFinset (s y) := by
      intro w hw
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hw with rfl | hw
      · exact (adjS y).symm
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
        exact ((memA i y).mp (mem_filter.mp hi).2).symm
    have h := card_le_card sub
    rw [card_insert_of_notMem notRoot, card_map, G.card_neighborFinset_eq_degree] at h
    have d := degree_lt G tri noEight (s y)
    change ys.card ≤ 6
    omega
  have degreeCap (i : Fin 20) : F.degree i + (A i).card ≤ 7 := by
    have d : Disjoint ((F.neighborFinset i).map t) ((A i).map s) := by
      apply Finset.disjoint_left.mpr
      intro w hw hws
      obtain ⟨j, _, rfl⟩ := mem_map.mp hw
      obtain ⟨y, _, h⟩ := mem_map.mp hws
      exact sep j y h.symm
    have sub : (F.neighborFinset i).map t ∪ (A i).map s ⊆ G.neighborFinset (t i) := by
      intro w hw
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hw with hw | hw
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
        exact (F.mem_neighborFinset _ _).mp hj
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hw
        exact (memA i y).mp hy
    have h := card_le_card sub
    rw [card_union_of_disjoint d, card_map, card_map, F.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree] at h
    have bound := degree_lt G tri noEight (t i)
    omega
  by_cases allPairs : ∀ i, 2 ≤ (A i).card
  · obtain ⟨I, free, lt⟩ := pairs F A triF noSeven allPairs apart capacity
      (fun i => by
        convert degreeCap i using 3)
    exact (not_lt_of_ge (hall I free) lt).elim
  · push Not at allPairs
    obtain ⟨i, h⟩ := allPairs
    have lo := nonzero i
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (A i).card = 1 by omega)
    refine ⟨t i, s j, (adjT i).1, (adjT i).2, adjS j,
      (memA i j).1 (by simp [hj]), ?_⟩
    intro u hu fu
    have cover : S = univ.map s := by
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨b, _, rfl⟩ := mem_map.mp ha
        exact (G.mem_neighborFinset _ _).2 (adjS b)
      · simp [s7]
    have mem : u ∈ S := (G.mem_neighborFinset _ _).2 hu
    rw [cover] at mem
    obtain ⟨k, _, rfl⟩ := mem_map.mp mem
    have kA := (memA i k).2 fu
    rw [hj] at kA
    exact congrArg s (mem_singleton.mp kA)

lemma join_sets {V : Type} (G : SimpleGraph V) (A B : Finset V)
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

lemma row {V : Type} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (U : Finset V) (x : V) :
    (G.comap (fun v : ↥U => v.val))ᶜ.IsClique
      (univ.filter (fun v : ↥U => G.Adj x v.val)) := by
  intro i hi j hj ne
  have adj1 : G.Adj x i.val := (mem_filter.mp hi).2
  have adj2 : G.Adj x j.val := (mem_filter.mp hj).2
  exact ⟨ne, G.isIndepSet_neighborSet_of_triangleFree tri x adj1 adj2
    (fun h => ne (Subtype.ext h))⟩

lemma embed_sub {V : Type} (U : Finset V) (S : Finset ↥U) :
    S.map (Function.Embedding.subtype (· ∈ U)) ⊆ U := by
  intro x hx
  obtain ⟨u, _, rfl⟩ := mem_map.mp hx
  exact u.property

lemma embed_clique {V : Type} (G : SimpleGraph V) (U : Finset V) (S : Finset ↥U)
    (ind : (G.comap (fun v : ↥U => v.val))ᶜ.IsClique S) :
    Gᶜ.IsClique (S.map (Function.Embedding.subtype (· ∈ U))) := by
  intro i hi j hj ne
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
  exact ⟨ne, (ind hx hy (fun h => ne (congrArg Subtype.val h))).2⟩

lemma transfer_miss {V : Type} (G : SimpleGraph V) (U P : Finset V)
    (S : Finset ↥U) (I : Finset ↥P)
    (miss : ∀ i ∈ I, Disjoint S (univ.filter (fun v : ↥U => G.Adj i.val v.val))) :
    ∀ u ∈ S.map (Function.Embedding.subtype (· ∈ U)),
      ∀ i ∈ I.map (Function.Embedding.subtype (· ∈ P)), ¬ G.Adj u i := by
  intro u hu i hi edge
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hi
  exact Finset.disjoint_left.mp (miss w hw) hv (mem_filter.mpr ⟨mem_univ _, edge.symm⟩)

lemma transfer_match {V : Type} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (U P R : Finset V) (I : Finset ↥P) (J : Finset ↥R)
    (meet : ∀ i ∈ I, ∀ j ∈ J,
      ¬ Disjoint (univ.filter (fun v : ↥U => G.Adj i.val v.val))
        (univ.filter (fun v : ↥U => G.Adj j.val v.val))) :
    ∀ i ∈ I.map (Function.Embedding.subtype (· ∈ P)),
      ∀ j ∈ J.map (Function.Embedding.subtype (· ∈ R)), ¬ G.Adj i j := by
  intro i hi j hj edge
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hi
  obtain ⟨r, hr, rfl⟩ := mem_map.mp hj
  obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp (meet p hp r hr)
  have left : G.Adj p.val v.val := (mem_filter.mp hv).2
  have right : G.Adj r.val v.val := (mem_filter.mp hv').2
  exact G.isIndepSet_neighborSet_of_triangleFree tri v.val left.symm right.symm edge.ne edge

lemma common_core {V : Type} (G : SimpleGraph V) (free : Gᶜ.CliqueFree 8)
    (x y : V) (xy : x ≠ y) (na : ¬ G.Adj x y) (U : Finset V)
    (avoid : ∀ v ∈ U, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) :
    (G.comap (fun v : ↥U => v.val))ᶜ.CliqueFree 6 := by
  intro S hS
  let A := S.map (Function.Embedding.subtype (· ∈ U))
  have off : ∀ i ∈ A, i ≠ x ∧ i ≠ y ∧ ¬ G.Adj x i ∧ ¬ G.Adj y i :=
    fun i hi => avoid i (embed_sub U S hi)
  have ind : Gᶜ.IsClique A := embed_clique G U S hS.1
  have ax := extend G A x ind (fun i hi => (off i hi).2.2.1)
  have yoff : y ∉ insert x A := by
    intro hy
    rcases mem_insert.mp hy with eq | hm
    · exact xy eq.symm
    · exact (off _ hm).2.1 rfl
  have bound := cap_off G free _ ax y yoff (by
    intro i hi h
    rcases mem_insert.mp hi with rfl | hi
    · exact na h.symm
    · exact (off i hi).2.2.2 h)
  have xoff : x ∉ A := fun hx => (off _ hx).1 rfl
  have n : A.card = 6 := (card_map _).trans hS.2
  rw [card_insert_of_notMem xoff, n] at bound
  omega

lemma budget {V : Type} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (free : Gᶜ.CliqueFree 8) (x y z : V) (na : ¬ G.Adj x y)
    (xz : G.Adj x z) (yz : G.Adj y z) (S I J : Finset V)
    (off : ∀ v ∈ S, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v)
    (a : ∀ v ∈ I, v ≠ z ∧ G.Adj x v ∧ ¬ G.Adj y v)
    (b : ∀ v ∈ J, v ≠ z ∧ G.Adj y v ∧ ¬ G.Adj x v)
    (stable : Gᶜ.IsClique S)
    (si : ∀ u ∈ S, ∀ i ∈ I, ¬ G.Adj u i)
    (sj : ∀ u ∈ S, ∀ j ∈ J, ¬ G.Adj u j)
    (ij : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) :
    S.card + I.card + J.card ≤ 7 ∧
    (I = ∅ ∨ J = ∅ ∨ (∀ v ∈ S, ¬ G.Adj z v) → S.card + I.card + J.card ≤ 6) := by
  have indI : Gᶜ.IsClique I := by
    intro i hi k hk ne
    exact ⟨ne, G.isIndepSet_neighborSet_of_triangleFree tri x
      (a i hi).2.1 (a k hk).2.1 ne⟩
  have indJ : Gᶜ.IsClique J := by
    intro i hi k hk ne
    exact ⟨ne, G.isIndepSet_neighborSet_of_triangleFree tri y
      (b i hi).2.1 (b k hk).2.1 ne⟩
  have ind : Gᶜ.IsClique (S ∪ I ∪ J : Finset V) := by
    refine join_sets G _ J (join_sets G S I stable indI si) indJ ?_
    intro u hu
    rcases mem_union.mp hu with hs | hi
    · exact sj u hs
    · exact ij u hi
  have disSI : Disjoint S I :=
    Finset.disjoint_left.mpr fun v hs hi => (off v hs).2.2.1 (a v hi).2.1
  have disSJ : Disjoint S J :=
    Finset.disjoint_left.mpr fun v hs hj => (off v hs).2.2.2 (b v hj).2.1
  have disIJ : Disjoint I J :=
    Finset.disjoint_left.mpr fun v hi hj => (a v hi).2.2 (b v hj).2.1
  rw [← card_union_of_disjoint disSI,
    ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disSJ, disIJ⟩)]
  refine ⟨cap G free _ ind, ?_⟩
  rintro (rfl | rfl | noneZ)
  · apply cap_off G free _ ind x
    · simp only [union_empty, mem_union, not_or]
      exact ⟨fun h => (off _ h).1 rfl, fun h => na (b _ h).2.1.symm⟩
    · intro v hv
      rw [union_empty] at hv
      exact (mem_union.mp hv).elim (fun h => (off v h).2.2.1) (fun h => (b v h).2.2)
  · apply cap_off G free _ ind y
    · simp only [union_empty, mem_union, not_or]
      exact ⟨fun h => (off _ h).2.1 rfl, fun h => na (a _ h).2.1⟩
    · intro v hv
      rw [union_empty] at hv
      exact (mem_union.mp hv).elim (fun h => (off v h).2.2.2) (fun h => (a v h).2.2)
  · apply cap_off G free _ ind z
    · simp only [mem_union, not_or]
      exact ⟨⟨fun h => (off _ h).2.2.1 xz, fun h => (a _ h).1 rfl⟩,
        fun h => (b _ h).1 rfl⟩
    · intro v hv adj
      simp only [mem_union] at hv
      rcases hv with (h | h) | h
      · exact noneZ v h adj
      · exact G.isIndepSet_neighborSet_of_triangleFree tri x xz (a _ h).2.1 adj.ne adj
      · exact G.isIndepSet_neighborSet_of_triangleFree tri y yz (b _ h).2.1 adj.ne adj

lemma meet_nonadjacent {V : Type} [Fintype V]
    (G : SimpleGraph V) (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 8)
    (reg : ∀ v, G.degree v = 7) (i j : V) (miss : ¬ G.Adj i j) :
    ∃ u, G.Adj i u ∧ G.Adj j u := by
  by_contra! no
  have st : Gᶜ.IsClique (G.neighborFinset i) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree tri i
  have bound := cap_off G free _ st j
    (fun h => miss ((G.mem_neighborFinset _ _).mp h))
    (fun v hv => no v ((G.mem_neighborFinset _ _).mp hv))
  rw [card_neighborFinset_eq_degree, reg] at bound
  omega

lemma triangle_ban {V : Type} {G : SimpleGraph V} (tri : G.CliqueFree 3)
    {x i j : V} (xi : G.Adj x i) (xj : G.Adj x j) : ¬ G.Adj i j :=
  fun e => G.isIndepSet_neighborSet_of_triangleFree tri x xi xj e.ne e

lemma cross {V : Type} [Fintype V]
    (G : SimpleGraph V) (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 8)
    (reg : ∀ v, G.degree v = 7)
    (x y z : V) (xz : G.Adj x z) (U P R : Finset V)
    (a : ∀ v ∈ P, v ≠ z ∧ G.Adj x v ∧ ¬ G.Adj y v)
    (b : ∀ v ∈ R, v ≠ z ∧ G.Adj y v ∧ ¬ G.Adj x v)
    (all : ∀ v, v = x ∨ v = y ∨ v = z ∨ v ∈ P ∨ v ∈ R ∨ v ∈ U)
    (i : ↥P) (j : ↥R) : G.Adj i.val j.val ↔
    Disjoint (univ.filter (fun v : ↥U => G.Adj i.val v.val))
      (univ.filter (fun v : ↥U => G.Adj j.val v.val)) := by
  constructor
  · intro e
    apply Finset.disjoint_left.mpr
    intro u h k
    have left : G.Adj i.val u.val := (mem_filter.mp h).2
    have right : G.Adj j.val u.val := (mem_filter.mp k).2
    exact triangle_ban tri left.symm right.symm e
  · intro dis
    by_contra no
    obtain ⟨v, h, k⟩ := meet_nonadjacent G tri free reg i.val j.val no
    have ai := a i.val i.property
    have bj := b j.val j.property
    rcases all v with rfl | rfl | rfl | hp | hr | hu
    · exact bj.2.2 k.symm
    · exact ai.2.2 h.symm
    · exact triangle_ban tri ai.2.1 xz h
    · exact triangle_ban tri ai.2.1 (a _ hp).2.1 h
    · exact triangle_ban tri bj.2.1 (b _ hr).2.1 k
    · have hit : (⟨v, hu⟩ : ↥U) ∈ univ.filter (fun w : ↥U => G.Adj i.val w.val) :=
        mem_filter.mpr ⟨mem_univ _, h⟩
      exact Finset.disjoint_left.mp dis hit (mem_filter.mpr ⟨mem_univ _, k⟩)

lemma partition28 {V : Type} [Fintype V] (size : Fintype.card V = 28)
    (G : SimpleGraph V) (reg : ∀ v, G.degree v = 7)
    (x y z : V) (xy : x ≠ y) (na : ¬ G.Adj x y)
    (xz : G.Adj x z) (yz : G.Adj y z)
    (common : ∀ v, G.Adj x v → G.Adj y v → v = z) :
    ∃ U P R : Finset V,
      U.card = 13 ∧ P.card = 6 ∧ (R.card = 6) ∧
      (∀ v ∈ U, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) ∧
      (∀ v ∈ P, v ≠ z ∧ G.Adj x v ∧ ¬ G.Adj y v) ∧
      (∀ v ∈ R, v ≠ z ∧ G.Adj y v ∧ ¬ G.Adj x v) ∧
      (∀ v, v = x ∨ v = y ∨ v = z ∨ v ∈ P ∨ v ∈ R ∨ v ∈ U) ∧
      (∀ t, (univ.filter (fun i : ↥U => G.Adj t i.val)).card +
          (((if G.Adj t x then 1 else 0) + ((if G.Adj t y then 1 else 0) +
          (if G.Adj t z then 1 else 0))) +
          ((univ.filter (fun i : ↥P => G.Adj t i.val)).card +
          (univ.filter (fun i : ↥R => G.Adj t i.val)).card)) = 7) := by
  let P := (G.neighborFinset x).erase z
  let R := (G.neighborFinset y).erase z
  let U := univ \ ({x, y, z} ∪ (P ∪ R))
  have mp (v : V) : v ∈ P ↔ v ≠ z ∧ G.Adj x v := by simp [P]
  have mr (v : V) : v ∈ R ↔ v ≠ z ∧ G.Adj y v := by simp [R]
  have a (v : V) (hv : v ∈ P) : v ≠ z ∧ G.Adj x v ∧ ¬ G.Adj y v := by
    obtain ⟨ne, h⟩ := (mp v).1 hv
    exact ⟨ne, h, fun e => ne (common v h e)⟩
  have b (v : V) (hv : v ∈ R) : v ≠ z ∧ G.Adj y v ∧ ¬ G.Adj x v := by
    obtain ⟨ne, h⟩ := (mr v).1 hv
    exact ⟨ne, h, fun e => ne (common v e h)⟩
  have np : P.card = 6 := by
    unfold P
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 xz), card_neighborFinset_eq_degree, reg]
  have nr : R.card = 6 := by
    unfold R
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 yz), card_neighborFinset_eq_degree, reg]
  have sides : Disjoint P R :=
    Finset.disjoint_left.mpr fun v h k => (a v h).2.2 (b v k).2.1
  have cut : Disjoint ({x, y, z} : Finset V) (P ∪ R) := by
    rw [Finset.disjoint_left]
    intro v hv hit
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rcases mem_union.mp hit with h | h
      · exact (a _ h).2.1.ne rfl
      · exact na (b _ h).2.1.symm
    · rcases mem_union.mp hit with h | h
      · exact na (a _ h).2.1
      · exact (b _ h).2.1.ne rfl
    · rcases mem_union.mp hit with h | h
      · exact (a _ h).1 rfl
      · exact (b _ h).1 rfl
  refine ⟨U, P, R, ?_, np, nr, ?_, a, b, ?_, ?_⟩
  · have three : ({x, y, z} : Finset V).card = 3 := by simp [xy, xz.ne, yz.ne]
    unfold U
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size,
      card_union_of_disjoint cut, card_union_of_disjoint sides, three, np]
    omega
  · intro v hv
    have no := (mem_sdiff.mp hv).2
    simp only [mem_union, mem_insert, mem_singleton, not_or] at no
    exact ⟨no.1.1, no.1.2.1, fun h => no.2.1 ((mp v).2 ⟨no.1.2.2, h⟩),
      fun h => no.2.2 ((mr v).2 ⟨no.1.2.2, h⟩)⟩
  · intro v
    by_contra! all
    exact all.2.2.2.2.2 (by simp [U, all.1, all.2.1, all.2.2.1, all.2.2.2.1,
      all.2.2.2.2.1])
  · intro t
    let f (v : V) : ℕ := if G.Adj t v then 1 else 0
    have eq (W : Finset V) : (univ.filter (fun i : ↥W => G.Adj t i.val)).card =
        ∑ v ∈ W, f v := by
      rw [card_filter, sum_subtype W (p := (· ∈ W)) (fun _ => Iff.rfl) f]
    have total : ∑ v, f v = 7 := by
      rw [← reg t, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    have sum : ∑ v ∈ U, f v + ∑ v ∈ ({x,y,z} ∪ (P ∪ R)), f v = 7 :=
      (sum_sdiff (subset_univ _)).trans total
    rw [sum_union cut, sum_union sides, sum_insert (by simp [xy, xz.ne]),
      sum_insert (by simp [yz.ne]), sum_singleton] at sum
    rw [eq U, eq P, eq R]
    exact sum

set_option maxHeartbeats 260000 in
lemma obstruction {V : Type} [Fintype V]
    (rule : ∀ (U P R : Type) [Fintype U] [Fintype P] [Fintype R]
      [DecidableEq U] [DecidableEq P] [DecidableEq R]
      (K : SimpleGraph U) [DecidableRel K.Adj] (A : P → Finset U) (B : R → Finset U) (D : Finset U),
    Fintype.card U = 13 → Fintype.card P = 6 → Fintype.card R = 6 →
    K.CliqueFree 3 → Kᶜ.CliqueFree 6 →
    (∀ i, Kᶜ.IsClique (A i)) → (∀ j, Kᶜ.IsClique (B j)) →
    Kᶜ.IsClique D → D.card = 5 →
    (∀ i, (A i).card + (univ.filter (fun j => Disjoint (A i) (B j))).card = 6) →
    (∀ j, (B j).card + (univ.filter (fun i => Disjoint (A i) (B j))).card = 6) →
    (∀ u, K.degree u + (univ.filter (fun i => u ∈ A i)).card +
      (univ.filter (fun j => u ∈ B j)).card + (if u ∈ D then 1 else 0) = 7) →
    (∀ (S : Finset U) (I : Finset P) (J : Finset R), Kᶜ.IsClique S →
      (∀ i ∈ I, Disjoint S (A i)) → (∀ j ∈ J, Disjoint S (B j)) →
      (∀ i ∈ I, ∀ j ∈ J, ¬ Disjoint (A i) (B j)) →
      S.card + I.card + J.card ≤ 7 ∧
      (I = ∅ ∨ J = ∅ ∨ Disjoint S D → S.card + I.card + J.card ≤ 6)) →
    False)
    (G : SimpleGraph V) (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 8)
    (reg : ∀ v, G.degree v = 7)
    (x y z : V) (xy : x ≠ y) (na : ¬ G.Adj x y)
    (xz : G.Adj x z) (yz : G.Adj y z)
    (U P R : Finset V) (nu : U.card = 13) (np : P.card = 6) (nr : R.card = 6)
    (off : ∀ v ∈ U, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v)
    (a : ∀ v ∈ P, v ≠ z ∧ G.Adj x v ∧ ¬ G.Adj y v)
    (b : ∀ v ∈ R, v ≠ z ∧ G.Adj y v ∧ ¬ G.Adj x v)
    (all : ∀ v, v = x ∨ v = y ∨ v = z ∨ v ∈ P ∨ v ∈ R ∨ v ∈ U)
    (cnt : (∀ t, (univ.filter (fun i : ↥U => G.Adj t i.val)).card +
          (((if G.Adj t x then 1 else 0) + ((if G.Adj t y then 1 else 0) +
          (if G.Adj t z then 1 else 0))) +
          ((univ.filter (fun i : ↥P => G.Adj t i.val)).card +
          (univ.filter (fun i : ↥R => G.Adj t i.val)).card)) = 7)) : False := by
  let K := G.comap (fun v : ↥U => v.val)
  let rowOf (i : V) := univ.filter fun v : ↥U => G.Adj i v.val
  let A : ↥P → Finset ↥U := fun i => rowOf i.val
  let B : ↥R → Finset ↥U := fun j => rowOf j.val
  have emb : K ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ∈ U)) G
  let D := rowOf z
  have noP (t : V) (ht : G.Adj x t) :
      univ.filter (fun i : ↥P => G.Adj t i.val) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun i _ => triangle_ban tri ht (a i.val i.property).2.1
  have noR (t : V) (ht : G.Adj y t) :
      univ.filter (fun j : ↥R => G.Adj t j.val) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun j _ => triangle_ban tri ht (b j.val j.property).2.1
  have ab (i : ↥P) (j : ↥R) : G.Adj i.val j.val ↔ Disjoint (A i) (B j) :=
    cross G tri free reg x y z xz U P R a b all i j
  have sizeD : D.card = 5 := by
    have h := cnt z
    rw [if_pos xz.symm, if_pos yz.symm, if_neg (G.loopless.irrefl z),
      noP z xz, noR z yz, card_empty, card_empty] at h
    unfold D rowOf
    omega
  have sizeA (i : ↥P) :
      (A i).card + (univ.filter (fun j => Disjoint (A i) (B j))).card = 6 := by
    have h := cnt i.val
    have hx := (a i.val i.property).2.1
    have hy : ¬ G.Adj i.val y := fun e => (a i.val i.property).2.2 e.symm
    rw [if_pos hx.symm, if_neg hy, if_neg (triangle_ban tri hx xz),
      noP i.val hx, card_empty, filter_congr (fun j _ => ab i j)] at h
    change (A i).card + _ = 7 at h
    omega
  have sizeB (j : ↥R) :
      (B j).card + (univ.filter (fun i => Disjoint (A i) (B j))).card = 6 := by
    have h := cnt j.val
    have hy := (b j.val j.property).2.1
    have hx : ¬ G.Adj j.val x := fun e => (b j.val j.property).2.2 e.symm
    rw [if_pos hy.symm, if_neg hx, if_neg (triangle_ban tri hy yz),
      noR j.val hy, card_empty, filter_congr (fun i _ =>
        (G.adj_comm (u := j.val) (v := i.val)).trans (ab i j))] at h
    change (B j).card + _ = 7 at h
    omega
  have count (u : ↥U) : K.degree u + (univ.filter (fun i => u ∈ A i)).card +
      (univ.filter (fun j => u ∈ B j)).card + (if u ∈ D then 1 else 0) = 7 := by
    have h := cnt u.val
    have hx : ¬ G.Adj u.val x := fun e => (off u.val u.property).2.2.1 e.symm
    have hy : ¬ G.Adj u.val y := fun e => (off u.val u.property).2.2.2 e.symm
    have hit (v : V) : G.Adj u.val v ↔ u ∈ rowOf v := by
      simp only [rowOf, mem_filter, mem_univ, true_and]
      exact G.adj_comm _ _
    have eq : (univ.filter (fun v : ↥U => G.Adj u.val v.val)).card = K.degree u := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      exact congrArg Finset.card (filter_congr (fun _ _ => comap_adj.symm))
    have bit : (if G.Adj u.val z then 1 else 0) = (if u ∈ D then 1 else 0) := by
      by_cases e : G.Adj u.val z
      · rw [if_pos e, if_pos (show u ∈ D from (hit z).mp e)]
      · rw [if_neg e, if_neg (show u ∉ D from fun h => e ((hit z).mpr h))]
    rw [eq, if_neg hx, if_neg hy, bit,
      filter_congr (fun i : ↥P => fun _ => hit i.val),
      filter_congr (fun j : ↥R => fun _ => hit j.val)] at h
    exact (show ∀ a b c d : ℕ, a + ((0 + (0 + d)) + (b + c)) = 7 →
      a + b + c + d = 7 by omega) _ _ _ _ h
  refine rule ↥U ↥P ↥R K A B D (by simpa using nu) (by simpa using np)
    (by simpa using nr) (tri.comap emb.isContained) (common_core G free x y xy na U off)
    (fun i => row G tri U i.val) (fun j => row G tri U j.val) (row G tri U z)
    sizeD sizeA sizeB count ?_
  intro S I J hS si sj ij
  have bound := budget G tri free x y z na xz yz
    (S.map (Function.Embedding.subtype (· ∈ U)))
    (I.map (Function.Embedding.subtype (· ∈ P)))
    (J.map (Function.Embedding.subtype (· ∈ R)))
    (fun v hv => off v (embed_sub U S hv))
    (fun v hv => a v (embed_sub P I hv))
    (fun v hv => b v (embed_sub R J hv))
    (embed_clique G U S hS)
    (transfer_miss G U P S I si) (transfer_miss G U R S J sj)
    (transfer_match G tri U P R I J ij)
  simp only [card_map] at bound
  refine ⟨bound.1, ?_⟩
  intro small
  apply bound.2
  rcases small with eq | eq | dis
  · exact .inl (by simp [eq])
  · exact .inr (.inl (by simp [eq]))
  · apply Or.inr
    apply Or.inr
    intro v hv adj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    exact Finset.disjoint_left.mp dis hi (mem_filter.mpr ⟨mem_univ _, adj⟩)

lemma use_maximum
    (fast : ∀ (U P R : Type) [Fintype U] [Fintype P] [Fintype R]
      [DecidableEq U] [DecidableEq P] [DecidableEq R]
      (K : SimpleGraph U) [DecidableRel K.Adj] (A : P → Finset U) (B : R → Finset U) (D : Finset U),
    Fintype.card U = 13 → Fintype.card P = 6 → Fintype.card R = 6 →
    K.CliqueFree 3 → Kᶜ.CliqueFree 6 →
    (∀ i, Kᶜ.IsClique (A i)) → (∀ j, Kᶜ.IsClique (B j)) →
    Kᶜ.IsClique D → D.card = 5 →
    (∀ i, (A i).card + (univ.filter (fun j => Disjoint (A i) (B j))).card = 6) →
    (∀ j, (B j).card + (univ.filter (fun i => Disjoint (A i) (B j))).card = 6) →
    (∀ u, K.degree u + (univ.filter (fun i => u ∈ A i)).card +
      (univ.filter (fun j => u ∈ B j)).card + (if u ∈ D then 1 else 0) = 7) →
    (∀ (S : Finset U) (J : Finset R), Kᶜ.IsClique S →
      (∀ j ∈ J, Disjoint S (B j)) →
      let I := univ.filter (fun i => Disjoint S (A i) ∧
        ∀ j ∈ J, ¬ Disjoint (A i) (B j))
      S.card + I.card + J.card ≤ 7 ∧
      (I = ∅ ∨ J = ∅ ∨ Disjoint S D → S.card + I.card + J.card ≤ 6)) →
    False) :
    ∀ (U P R : Type) [Fintype U] [Fintype P] [Fintype R]
      [DecidableEq U] [DecidableEq P] [DecidableEq R]
      (K : SimpleGraph U) [DecidableRel K.Adj] (A : P → Finset U) (B : R → Finset U) (D : Finset U),
    Fintype.card U = 13 → Fintype.card P = 6 → Fintype.card R = 6 →
    K.CliqueFree 3 → Kᶜ.CliqueFree 6 →
    (∀ i, Kᶜ.IsClique (A i)) → (∀ j, Kᶜ.IsClique (B j)) →
    Kᶜ.IsClique D → D.card = 5 →
    (∀ i, (A i).card + (univ.filter (fun j => Disjoint (A i) (B j))).card = 6) →
    (∀ j, (B j).card + (univ.filter (fun i => Disjoint (A i) (B j))).card = 6) →
    (∀ u, K.degree u + (univ.filter (fun i => u ∈ A i)).card +
      (univ.filter (fun j => u ∈ B j)).card + (if u ∈ D then 1 else 0) = 7) →
    (∀ (S : Finset U) (I : Finset P) (J : Finset R), Kᶜ.IsClique S →
      (∀ i ∈ I, Disjoint S (A i)) → (∀ j ∈ J, Disjoint S (B j)) →
      (∀ i ∈ I, ∀ j ∈ J, ¬ Disjoint (A i) (B j)) →
      S.card + I.card + J.card ≤ 7 ∧
      (I = ∅ ∨ J = ∅ ∨ Disjoint S D → S.card + I.card + J.card ≤ 6)) →
    False := by
  intro U P R _ _ _ _ _ _ K _ A B D n p m tri free indA indB indD sizeD rowA rowB vertex budget
  apply fast U P R K A B D n p m tri free indA indB indD sizeD rowA rowB vertex
  intro S J independent miss I
  exact budget S I J independent (fun _ hi => (mem_filter.mp hi).2.1) miss
    (fun _ hi => (mem_filter.mp hi).2.2)

/-- Two families of six contacts on a thirteen-vertex core. -/
def H2 : Prop :=
  ∀ (U P R : Type) [Fintype U] [Fintype P] [Fintype R]
      [DecidableEq U] [DecidableEq P] [DecidableEq R]
      (K : SimpleGraph U) [DecidableRel K.Adj] (A : P → Finset U) (B : R → Finset U) (D : Finset U),
    Fintype.card U = 13 → Fintype.card P = 6 → Fintype.card R = 6 →
    K.CliqueFree 3 → Kᶜ.CliqueFree 6 →
    (∀ i, Kᶜ.IsClique (A i)) → (∀ j, Kᶜ.IsClique (B j)) →
    Kᶜ.IsClique D → D.card = 5 →
    (∀ i, (A i).card + (univ.filter (fun j => Disjoint (A i) (B j))).card = 6) →
    (∀ j, (B j).card + (univ.filter (fun i => Disjoint (A i) (B j))).card = 6) →
    (∀ u, K.degree u + (univ.filter (fun i => u ∈ A i)).card +
      (univ.filter (fun j => u ∈ B j)).card + (if u ∈ D then 1 else 0) = 7) →
    (∀ (S : Finset U) (J : Finset R), Kᶜ.IsClique S →
      (∀ j ∈ J, Disjoint S (B j)) →
      let I := univ.filter (fun i => Disjoint S (A i) ∧
        ∀ j ∈ J, ¬ Disjoint (A i) (B j))
      S.card + I.card + J.card ≤ 7 ∧
      (I = ∅ ∨ J = ∅ ∨ Disjoint S D → S.card + I.card + J.card ≤ 6)) →
    False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1.H2 := by
  intro pairs exclude G _ _ reg _ _
  by_cases tri : G.CliqueFree 3
  · apply Or.inr
    intro free
    obtain ⟨y, z, xy, na, xz, yz, common⟩ := unique_pair pairs G tri free reg 0
    obtain ⟨U, P, R, nu, np, nr, off, a, b, all, cnt⟩ :=
      partition28 (Fintype.card_fin 28) G (fun i => by convert reg i using 2)
        0 y z xy na xz yz common
    exact obstruction (use_maximum exclude) G tri free (fun i => by convert reg i using 2)
      0 y z xy na xz yz U P R nu np nr off a b all cnt
  · exact Or.inl tri

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1_H2_R1
