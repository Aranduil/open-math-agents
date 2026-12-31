import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1
import Mathlib
open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2 SimpleGraph Finset

-- Credit: @iKzN with OpenAI Codex
-- Source: https://arxiv.org/abs/0910.2766 (Kelmans)
-- Source: https://artificialanalysis.ai/de/microevals/p3-factor-cubic-3-connected-microeval-v2-1796442964323
-- The partial orientation with in-degree minus out-degree 1 modulo 3
-- is known. Here only one side makes choices, and an additive character
-- removes those choices from the residual nonvanishing problem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06875470d54a5b3f752ee8cfb17ac42a2177c9d1/reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R1.H2.R1.lean
-- Credit: @para1lel for the two residual hypotheses copied into H2.

/-
For b on side B, mark one neighbour d(b). Use just that edge, directed
towards b, unless b belongs to T. In that case use the other two, both
directed out of b. Outside B add a formal self-mark, not an actual edge.
The necessary congruences now say that the multiplicity of each mark
equals the number of neighbours in T modulo three. They are sufficient:
2*indegree + outdegree is at least two at every vertex, and the total
edge budget forces equality everywhere.

In H2 only the vertices outside B receive colours. The subset sum is
an elementary symmetric polynomial. A neighbourhood with all three colours kills the product.
-/

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1

/-- Character extraction for arbitrary finite families of sets. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Type) [Fintype A] [DecidableEq A]
    (N : V → Finset A) (B : Finset V) (s : ℕ)
    (χ : AddChar (ZMod 3) ℂ), Function.Injective χ →
    (∑ c : A → ZMod 3, (∏ i, ∑ j ∈ N i, χ (c j)) *
      ∑ T ∈ B.powersetCard s, ∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) ≠ 0 →
    ∃ (d : V → A) (T : Finset V), (∀ i, d i ∈ N i) ∧ T ⊆ B ∧ T.card = s ∧
      ∀ j, (univ.filter fun i => d i = j).card % 3 =
        (T.filter fun i => j ∈ N i).card % 3

/-- Nonvanishing of the one-sided sum for the residual bipartite graphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    (¬ ∃ c : Fin k ↪ V,
      (∀ i j, ¬ G.Adj (c i) (c j)) ∧
      (∀ i, ∃ x, G.Adj (c i) x ∧ ∀ j, j ≠ i → ¬ G.Adj (c j) x) ∧
      ∀ x, (univ.filter fun i => G.Adj (c i) x).card ≤ 2) →
    ∀ B : Finset V, (∀ i j, G.Adj i j → (i ∈ B ↔ j ∉ B)) →
    ∃ χ : AddChar (ZMod 3) ℂ, Function.Injective χ ∧
      let A := {i : V // i ∉ B}
      let N := fun i => univ.filter fun j : A =>
        if i ∈ B then G.Adj i j.val else j.val = i
      (∑ c : A → ZMod 3, (∏ i, ∑ j ∈ N i, χ (c j)) *
        ∑ T ∈ B.powersetCard (2*k - B.card), ∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) ≠ 0

/-- Recover the path bijection when every vertex has weighted degree two. -/
lemma paths {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (size : Fintype.card V = 3*k) (O : V → Finset V)
    (arcs : ∀ i j, j ∈ O i → G.Adj i j)
    (total : ∑ i, (O i).card = 2*k)
    (eq : ∀ i, 2 * (univ.filter fun j => i ∈ O j).card + (O i).card = 2) :
    HasP3Partition G k := by
  let C := univ.filter fun i => (O i).card = 2
  have typ (i) : (O i).card = if i ∈ C then 2 else 0 := by
    have := eq i
    simp only [C, mem_filter, mem_univ, true_and]
    split <;> omega
  have count : Fintype.card ↥C = k := by
    simp_rw [typ] at total
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul] at total
    rw [Fintype.card_coe]
    omega
  let c := (Fintype.equivFinOfCardEq count).symm
  have two (i : Fin k) : Fintype.card ↥(O (c i)) = 2 := by
    rw [Fintype.card_coe]
    exact (mem_filter.mp (c i).property).2
  let e (i : Fin k) := (Fintype.equivFinOfCardEq (two i)).symm
  let y (i : Fin k) (t : Fin 2) : V := e i t
  have ym (i : Fin k) (t : Fin 2) : y i t ∈ O (c i) := (e i t).property
  have cen {i j : Fin k} (h : (c i : V) = c j) : i = j :=
    c.injective (Subtype.ext h)
  have leaf (i j : Fin k) (t : Fin 2) : y i t ≠ (c j : V) := by
    intro h
    have m := ym i t
    rw [h] at m
    have pos : 0 < (univ.filter fun a => (c j : V) ∈ O a).card :=
      card_pos.mpr ⟨(c i : V), mem_filter.mpr ⟨mem_univ _, m⟩⟩
    have h2 := (mem_filter.mp (c j).property).2
    have := eq (c j)
    omega
  have unique {i j : Fin k} {r t : Fin 2} (h : y i r = y j t) : i = j ∧ r = t := by
    let D := univ.filter fun a => y i r ∈ O a
    have mi : (c i : V) ∈ D := mem_filter.mpr ⟨mem_univ _, ym i r⟩
    have mj : (c j : V) ∈ D := mem_filter.mpr ⟨mem_univ _, h.symm ▸ ym j t⟩
    have small : D.card ≤ 1 := by
      have := eq (y i r)
      unfold D
      omega
    have ij := cen (card_le_one.mp small _ mi _ mj)
    subst j
    exact ⟨rfl, (e i).injective (Subtype.ext h)⟩
  let label : Fin k × Fin 3 → V := fun p => ![y p.1 0, (c p.1 : V), y p.1 1] p.2
  have inj : Function.Injective label := by
    rintro ⟨i, r⟩ ⟨j, t⟩ h
    fin_cases r <;> fin_cases t <;> simp [label] at h
    · exact Prod.ext (unique h).1 rfl
    · exact (leaf i j 0 h).elim
    · exact (zero_ne_one (unique h).2).elim
    · exact (leaf j i 0 h.symm).elim
    · exact Prod.ext h rfl
    · exact (leaf j i 1 h.symm).elim
    · exact (one_ne_zero (unique h).2).elim
    · exact (leaf i j 1 h).elim
    · exact Prod.ext (unique h).1 rfl
  have card : Fintype.card (Fin k × Fin 3) = Fintype.card V := by simp [size, mul_comm]
  exact ⟨Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, card⟩),
    fun i => ⟨(arcs _ _ (ym i 0)).symm, arcs _ _ (ym i 1)⟩⟩

lemma totalIn {V : Type} [Fintype V] [DecidableEq V] (O : V → Finset V) :
    (∑ i, (univ.filter fun j => i ∈ O j).card) = ∑ i, (O i).card := by
  calc
    _ = ∑ i, ∑ j : V, if i ∈ O j then (1 : ℕ) else 0 := by simp
    _ = ∑ j, ∑ i : V, if i ∈ O j then (1 : ℕ) else 0 := sum_comm
    _ = _ := by simp

lemma tight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (size : Fintype.card V = 3*k) (O : V → Finset V)
    (arcs : ∀ i j, j ∈ O i → G.Adj i j)
    (total : ∑ i, (O i).card = 2*k)
    (low : ∀ i, 2 ≤ 2 * (univ.filter fun j => i ∈ O j).card + (O i).card) :
    HasP3Partition G k := by
  have bound : ∀ i ∈ (univ : Finset V), 2 ≤
      2 * (univ.filter fun j => i ∈ O j).card + (O i).card := fun i _ => low i
  have eq : ∑ _i : V, (2 : ℕ) =
      ∑ i, (2 * (univ.filter fun j => i ∈ O j).card + (O i).card) := by
    rw [sum_add_distrib, ← mul_sum, totalIn, total, sum_const, smul_eq_mul, card_univ, size]
    omega
  exact paths G k size O arcs total fun i => ((sum_eq_sum_iff_of_le bound).mp eq i (mem_univ i)).symm

lemma numberMarked {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (d : V → V) :
    (∑ i, (S.filter fun j => d j = i).card) = S.card := by
  calc
    _ = ∑ i, ∑ j ∈ S, if d j = i then (1 : ℕ) else 0 := by simp
    _ = ∑ j ∈ S, ∑ i, if d j = i then (1 : ℕ) else 0 := sum_comm
    _ = _ := by simp

lemma balancedSides {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (side : ∀ i j, G.Adj i j → (i ∈ B ↔ j ∉ B))
    (cubic : G.IsRegularOfDegree 3) : 2 * B.card = Fintype.card V := by
  let O := fun i => if i ∈ B then G.neighborFinset i else ∅
  have out (i) : (O i).card = if i ∈ B then 3 else 0 := by
    by_cases h : i ∈ B <;> simp [O, h, G.card_neighborFinset_eq_degree, cubic i]
  have incoming (i) : (univ.filter fun j => i ∈ O j) =
      if i ∉ B then G.neighborFinset i else ∅ := by
    ext j
    by_cases h : G.Adj j i
    · have h' := side j i h
      by_cases hi : i ∈ B <;> simp [O, h', hi, h, h.symm]
    · have h' : ¬ G.Adj i j := fun e => h e.symm
      by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [O, hi, hj, h, h']
  have inc (i) : (univ.filter fun j => i ∈ O j).card = if i ∉ B then 3 else 0 := by
    rw [incoming]
    by_cases h : i ∈ B <;> simp [h, G.card_neighborFinset_eq_degree, cubic i]
  have eq := totalIn O
  simp_rw [inc, out] at eq
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at eq
  have both := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ B)
  rw [filter_mem_eq_inter, univ_inter, card_univ] at both
  rw [filter_mem_eq_inter, univ_inter] at eq
  omega

/-- A marked neighbour is kept at leaves and omitted at centres.
The congruence at each vertex outside B supplies the local lower bound. -/
lemma realize {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (size : Fintype.card V = 3*k)
    (cubic : G.IsRegularOfDegree 3) (B : Finset V)
    (side : ∀ i j, G.Adj i j → (i ∈ B ↔ j ∉ B))
    (d : V → V) (T : Finset V) (sub : T ⊆ B) (budget : B.card + T.card = 2*k)
    (mark : ∀ i ∈ B, G.Adj i (d i)) (fix : ∀ i, i ∉ B → d i = i)
    (mod3 : ∀ i, i ∉ B → (univ.filter fun j => d j = i).card % 3 =
      (T.filter fun j => G.Adj j i).card % 3) :
    HasP3Partition G k := by
  let L := B \ T
  let A (i) := L.filter fun j => d j = i
  let O (i) := if i ∈ T then (G.neighborFinset i).erase (d i) else A i
  have away (j) (hj : j ∈ B) : d j ∉ B := (side _ _ (mark _ hj)).mp hj
  have empty (i) (hi : i ∈ B) : A i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j h
    obtain ⟨hl, e⟩ := mem_filter.mp h
    exact away j (mem_sdiff.mp hl).1 (e.symm ▸ hi)
  have out (i) (hi : i ∈ T) : (O i).card = 2 := by
    unfold O
    rw [if_pos hi, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (mark _ (sub hi))),
      G.card_neighborFinset_eq_degree, cubic i]
  have arc (i j) (h : j ∈ O i) : G.Adj i j := by
    unfold O at h
    split at h
    · exact (G.mem_neighborFinset _ _).mp (mem_erase.mp h).2
    · obtain ⟨hl, e⟩ := mem_filter.mp h
      rw [← e]
      exact (mark _ (mem_sdiff.mp hl).1).symm
  have count : (∑ i, (O i).card) = 2*k := by
    have formula (i) : (O i).card = (if i ∈ T then 2 else 0) + (A i).card := by
      by_cases hi : i ∈ T
      · simp [out i hi, hi, empty i (sub hi)]
      · simp [O, hi]
    simp_rw [formula]
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      smul_eq_mul, show (∑ i, (A i).card) = L.card from numberMarked L d]
    unfold L
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  apply tight G k size O arc count
  intro i
  by_cases hi : i ∈ T
  · rw [out i hi]
    omega
  by_cases ib : i ∈ B
  · have m : i ∈ O (d i) := by
      have nt : d i ∉ T := fun h => away _ ib (sub h)
      unfold O
      rw [if_neg nt]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ib, hi⟩, rfl⟩
    have pos : 0 < (univ.filter fun j => i ∈ O j).card :=
      card_pos.mpr ⟨d i, mem_filter.mpr ⟨mem_univ _, m⟩⟩
    omega
  let D := fun j => d j = i
  let Q := T.filter fun j => G.Adj j i
  have splitQ : Q.filter D = T.filter D := by
    ext j
    simp only [Q, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, show G.Adj j i by rw [← show d j = i from h.2]; exact mark j (sub h.1)⟩, h.2⟩⟩
  have incoming : (univ.filter fun j => i ∈ O j) = Q.filter (fun j => ¬D j) := by
    ext j
    by_cases hj : j ∈ T
    · simp [O, Q, D, hj, G.mem_neighborFinset, ne_comm, and_comm]
    · simp [O, Q, hj, A, L, ib]
  have extra : (univ.filter D).filter (fun j => j ∉ B) = {i} := by
    ext j
    by_cases hj : j ∈ B
    · have h : j ≠ i := fun e => ib (e ▸ hj)
      simp [hj, h]
    · simp [hj, D, fix j hj]
  have rest : (univ.filter D).filter (fun j => j ∈ B) = B.filter D := by
    ext; simp [and_comm]
  have chosen : (B.filter D).filter (fun j => j ∈ T) = T.filter D := by
    ext j
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  have other : (B.filter D).filter (fun j => j ∉ T) = A i := by
    ext; simp [A, D, L, and_assoc, and_comm]
  have p := card_filter_add_card_filter_not (s := Q) D
  rw [splitQ, ← incoming] at p
  have q := card_filter_add_card_filter_not (s := univ.filter D) (fun j => j ∈ B)
  rw [extra, rest, card_singleton] at q
  have r := card_filter_add_card_filter_not (s := B.filter D) (fun j => j ∈ T)
  rw [chosen, other] at r
  have hm : (univ.filter D).card % 3 = Q.card % 3 := mod3 i ib
  rw [show O i = A i from if_neg hi]
  omega

theorem main : H1 → H2 → OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1.H1 := by
  intro extract nz V _ G _ k size cubic conn nontrace privateNeg bip
  classical
  obtain ⟨col⟩ := bip
  let B := univ.filter fun i => col i = 0
  have side (i j) (h : G.Adj i j) : i ∈ B ↔ j ∉ B := by
    have ne := col.valid h
    simp only [B, mem_filter, mem_univ, true_and]
    omega
  obtain ⟨χ, inj, hn⟩ := nz V G k size cubic conn nontrace privateNeg B side
  let A := {i : V // i ∉ B}
  let N := fun i => univ.filter fun j : A =>
    if i ∈ B then G.Adj i j.val else j.val = i
  obtain ⟨d, T, hd, sub, hT, congr⟩ := extract V A N B (2*k - B.card) χ inj hn
  have bal := balancedSides G B side cubic
  apply realize G k size cubic B side (fun i => (d i).val) T sub (by omega)
  · intro i hi
    simpa [N, hi] using hd i
  · intro i hi
    simpa [N, hi] using hd i
  · intro i hi
    let a : A := ⟨i, hi⟩
    have eq : (T.filter fun j => a ∈ N j) = T.filter fun j => G.Adj j i := by
      apply filter_congr
      intro j hj
      simp [N, sub hj, a]
    have m : (univ.filter fun j => d j = a) = univ.filter fun j => (d j).val = i := by
      apply filter_congr
      exact fun _ _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [← eq, ← m]
    exact congr a

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1
