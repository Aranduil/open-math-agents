import OMAReductions.R_opg_hoand_reed_conjecture_R4_H2_R1

/-!
# Hoang-Reed Conjecture for Digraphs on at Most 10 Vertices

We prove `OMA.R_opg_hoand_reed_conjecture_R4_H2_R1.H1`: every loopless finite digraph `G` on
`k + 1 ≤ |V| ≤ 10` vertices with minimum outdegree at least `k ≥ 3` contains `k` directed cycles
`C_0, ..., C_{k-1}` such that each `C_j` intersects the union of preceding cycles in at most one
vertex.

## Proof Structure

1. **Base case `k = 1` and 2-cycle reduction**: Any loopless digraph with minimum outdegree `≥ 1`
   has a directed cycle. If `G` contains a directed 2-cycle `(u, v)`, deleting `u` drops minimum
   outdegree by at most `1`, reducing `(n, k)` to `(n - 1, k - 1)` by appending `(u, v)` at the end.
   Hence any minimal counterexample is an oriented graph (`2k + 1 ≤ n ≤ 10`), forcing `k ∈ {2, 3, 4}`.
2. **Vertex Menger theorem (Goring proof)** and **submodularity of out-boundaries**:
   For any vertex `v`, either `G` has `k` directed cycles meeting only at `v` (a Menger `k`-flower),
   or there is a nonempty proper subset `R ⊆ V \ ({v} ∪ N^-(v))` with `|N^+(R) \ R| ≤ k - 1`.
3. **Complete proof for `k = 2`**: Choosing a minimum-cardinality `R` with `|N^+(R) \ R| ≤ 1` and
   applying submodularity of `f(X) = |N^+(X) \ X|` yields either two disjoint cycles or a proper
   closed subgraph contradicting minimality.
4. **Cases `k = 4` (`n ∈ {9, 10}`) and `k = 3` (`n ∈ {7, 8, 9, 10}`)**: Combining the Menger cut at
   a maximum-indegree vertex, degree counting, a `cycle_and_path_le1` lemma on small cuts `|R| ≤ 5`,
   and second-stage Menger `k = 2` cuts in `V \ R` resolves all remaining oriented cases.
-/

namespace OpgHoandReedH1Proof

open Finset OMA.S_opg_hoand_reed_conjecture

/-- The Hoang-Reed cycle-packing property for parameter `k`. -/
private def HasHRCycles {V : Type} (G : Digraph V) (k : ℕ) : Prop :=
  ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
    (∀ j, IsDirectedCycle G (C j)) ∧
    ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

/-- Out-neighborhood finset of `v` in `G`. -/
private def outSet {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun w => G.Adj v w)

/-- In-neighborhood finset of `v` in `G`. -/
private def inSet {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun w => G.Adj w v)

/-- Out-boundary `N^+(X) \ X` of a vertex set `X`. -/
private def outBoundary {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  (univ \ X).filter (fun w => ∃ x ∈ X, G.Adj x w)

/-- Induced digraph on a subset `S : Finset V`. -/
private def indDigraph {V : Type} (G : Digraph V) (S : Finset V) : Digraph {x : V // x ∈ S} where
  Adj u v := G.Adj u.1 v.1

private instance indDigraph_decRel {V : Type} (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (indDigraph G S).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

private lemma outdegree_eq_outSet_card {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : outdegree G v = (outSet G v).card := rfl

private lemma indDigraph_outdegree {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) (u : {x : V // x ∈ S}) :
    outdegree (indDigraph G S) u = (S.filter (fun w => G.Adj u.1 w)).card := by
  unfold outdegree indDigraph
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
    exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- Lift a Hoang-Reed cycle family along an injective digraph homomorphism. -/
private lemma hr_lift {W V : Type} {H : Digraph W} {G : Digraph V} {k : ℕ}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (h : HasHRCycles H k) : HasHRCycles G k := by
  obtain ⟨len, C, hcyc, hinter⟩ := h
  refine ⟨len, fun j i => f (C j i), ?_, ?_⟩
  · intro j
    obtain ⟨h2, hinj, hstep⟩ := hcyc j
    exact ⟨h2, hf.comp hinj, fun i => hadj _ _ (hstep i)⟩
  · intro j
    have hsub : (Set.range (fun i => f (C j i)) ∩
        ⋃ (i : Fin k) (_ : i < j), Set.range (fun t => f (C i t))) =
        f '' (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨⟨t, rfl⟩, i, hij, s, hfs⟩
        exact ⟨C j t, ⟨⟨t, rfl⟩, i, hij, s, hf hfs⟩, rfl⟩
      · rintro ⟨x, ⟨⟨t, rfl⟩, i, hij, s, hxs⟩, rfl⟩
        exact ⟨⟨t, rfl⟩, i, hij, s, congrArg f hxs⟩
    rw [hsub]
    have hfin : (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).Finite :=
      (Set.finite_range (C j)).subset Set.inter_subset_left
    rw [Set.ncard_image_of_injective _ hf]
    exact hinter j

private lemma finRotate_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]

/-- Build a directed cycle from a nonempty nodup list of length `≥ 2` whose consecutive and wrap
entries are adjacent. -/
private lemma isDirectedCycle_of_list {V : Type} (G : Digraph V) (L : List V)
    (h2 : 2 ≤ L.length) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (by intro h; simp [h] at h2)) (L.head (by intro h; simp [h] at h2))) :
    IsDirectedCycle G (fun i : Fin L.length => L[i]) := by
  refine ⟨h2, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  · intro i
    dsimp only
    have hrot : (finRotate L.length i).val = (i.val + 1) % L.length := finRotate_val h2 i
    by_cases hlt : i.val + 1 < L.length
    · have hval : (finRotate L.length i).val = i.val + 1 := by
        rw [hrot, Nat.mod_eq_of_lt hlt]
      have heq : L[finRotate L.length i] = L[i.val + 1]'hlt := by
        simp only [Fin.getElem_fin]; congr 1
      rw [heq]
      exact (List.isChain_iff_getElem.mp hchain) i.val hlt
    · have hi_last : i.val = L.length - 1 := by omega
      have hval : (finRotate L.length i).val = 0 := by
        rw [hrot]
        have : i.val + 1 = L.length := by omega
        rw [this, Nat.mod_self]
      have hne : L ≠ [] := by intro h; simp [h] at h2
      have hfst : L[i] = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        simp only [Fin.getElem_fin]; congr 1
      have hsnd : L[finRotate L.length i] = L.head hne := by
        rw [List.head_eq_getElem]
        simp only [Fin.getElem_fin]; congr 1
      rw [hfst, hsnd]
      exact hwrap

private lemma range_getElem_eq_set {V : Type} (L : List V) :
    Set.range (fun i : Fin L.length => L[i]) = {x | x ∈ L} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- Convenience: directed 2-cycle from `u → v → u` and `u ≠ v`. -/
private lemma isDirectedCycle_two {V : Type} (G : Digraph V) {u v : V}
    (hne : u ≠ v) (huv : G.Adj u v) (hvu : G.Adj v u) :
    IsDirectedCycle G (fun i : Fin [u, v].length => ([u, v])[i]) := by
  refine isDirectedCycle_of_list G [u, v] (by simp) (by simp [hne]) ?_ ?_
  · simp [huv]
  · simpa using hvu

/-- Convenience: directed 3-cycle from `a → b → c → a` with distinct `a, b, c`. -/
private lemma isDirectedCycle_three {V : Type} (G : Digraph V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) :
    IsDirectedCycle G (fun i : Fin [a, b, c].length => ([a, b, c])[i]) := by
  refine isDirectedCycle_of_list G [a, b, c] (by simp) (by simp [hab, hac, hbc]) ?_ ?_
  · simp [h1, h2]
  · simpa using h3

/-- Convenience: build `HasHRCycles G 1` from a single directed cycle. -/
private lemma hr_one_of_cycle {V : Type} {G : Digraph V} {ℓ : ℕ} (c : Fin ℓ → V)
    (hc : IsDirectedCycle G c) : HasHRCycles G 1 := by
  refine ⟨fun _ => ℓ, fun _ => c, fun _ => hc, ?_⟩
  intro j
  have h0 : j = 0 := Subsingleton.elim j 0
  subst h0
  have hemp : (⋃ (i : Fin 1) (_ : i < 0), Set.range c) = ∅ := by
    ext x; simp
  rw [hemp, Set.inter_empty, Set.ncard_empty]
  exact Nat.zero_le 1

/-- Convenience: build `HasHRCycles G 2` from two cycles meeting in `≤ 1` vertex. -/
private lemma hr_two_of_cycles {V : Type} {G : Digraph V} {ℓ₀ ℓ₁ : ℕ}
    (c₀ : Fin ℓ₀ → V) (c₁ : Fin ℓ₁ → V)
    (h0 : IsDirectedCycle G c₀) (h1 : IsDirectedCycle G c₁)
    (hinter : ∀ x ∈ Set.range c₁ ∩ Set.range c₀, ∀ y ∈ Set.range c₁ ∩ Set.range c₀, x = y) :
    HasHRCycles G 2 := by
  let len : Fin 2 → ℕ := ![ℓ₀, ℓ₁]
  let C : (j : Fin 2) → Fin (len j) → V := fun j =>
    match j with
    | ⟨0, _⟩ => c₀
    | ⟨1, _⟩ => c₁
  refine ⟨len, C, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro j
    fin_cases j
    · change (Set.range (C 0) ∩ ⋃ (i : Fin 2) (_ : i < 0), Set.range (C i)).ncard ≤ 1
      have hemp : (⋃ (i : Fin 2) (_ : i < 0), Set.range (C i)) = ∅ := by
        ext x; simp
      rw [hemp, Set.inter_empty, Set.ncard_empty]
      exact Nat.zero_le 1
    · change (Set.range (C 1) ∩ ⋃ (i : Fin 2) (_ : i < 1), Set.range (C i)).ncard ≤ 1
      refine (Set.ncard_le_one ((Set.finite_range (C 1)).subset Set.inter_subset_left)).mpr ?_
      intro x hx y hy
      have hU : (⋃ (i : Fin 2) (_ : i < 1), Set.range (C i)) = Set.range c₀ := by
        ext z; simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0; exact hz
        · intro hz; exact ⟨0, by decide, hz⟩
      rw [hU] at hx hy
      exact hinter x hx y hy

/-- Convenience: build `HasHRCycles G 3` from three cycles. -/
private lemma hr_three_of_cycles {V : Type} {G : Digraph V} {ℓ₀ ℓ₁ ℓ₂ : ℕ}
    (c₀ : Fin ℓ₀ → V) (c₁ : Fin ℓ₁ → V) (c₂ : Fin ℓ₂ → V)
    (h0 : IsDirectedCycle G c₀) (h1 : IsDirectedCycle G c₁) (h2 : IsDirectedCycle G c₂)
    (hi1 : ∀ x ∈ Set.range c₁ ∩ Set.range c₀, ∀ y ∈ Set.range c₁ ∩ Set.range c₀, x = y)
    (hi2 : ∀ x ∈ Set.range c₂ ∩ (Set.range c₀ ∪ Set.range c₁),
      ∀ y ∈ Set.range c₂ ∩ (Set.range c₀ ∪ Set.range c₁), x = y) :
    HasHRCycles G 3 := by
  let len : Fin 3 → ℕ := ![ℓ₀, ℓ₁, ℓ₂]
  let C : (j : Fin 3) → Fin (len j) → V := fun j =>
    match j with
    | ⟨0, _⟩ => c₀
    | ⟨1, _⟩ => c₁
    | ⟨2, _⟩ => c₂
  refine ⟨len, C, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro j
    fin_cases j
    · change (Set.range (C 0) ∩ ⋃ (i : Fin 3) (_ : i < 0), Set.range (C i)).ncard ≤ 1
      have hemp : (⋃ (i : Fin 3) (_ : i < 0), Set.range (C i)) = ∅ := by ext x; simp
      rw [hemp, Set.inter_empty, Set.ncard_empty]; exact Nat.zero_le 1
    · change (Set.range (C 1) ∩ ⋃ (i : Fin 3) (_ : i < 1), Set.range (C i)).ncard ≤ 1
      refine (Set.ncard_le_one ((Set.finite_range (C 1)).subset Set.inter_subset_left)).mpr ?_
      intro x hx y hy
      have hU : (⋃ (i : Fin 3) (_ : i < 1), Set.range (C i)) = Set.range c₀ := by
        ext z; simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩; have hi0 : i = 0 := Fin.ext (by omega); subst hi0; exact hz
        · intro hz; exact ⟨0, by decide, hz⟩
      rw [hU] at hx hy; exact hi1 x hx y hy
    · change (Set.range (C 2) ∩ ⋃ (i : Fin 3) (_ : i < 2), Set.range (C i)).ncard ≤ 1
      refine (Set.ncard_le_one ((Set.finite_range (C 2)).subset Set.inter_subset_left)).mpr ?_
      intro x hx y hy
      have hU : (⋃ (i : Fin 3) (_ : i < 2), Set.range (C i)) = Set.range c₀ ∪ Set.range c₁ := by
        ext z; simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩
          fin_cases i
          · exact Or.inl hz
          · exact Or.inr hz
          · exact (lt_irrefl _ hi).elim
        · rintro (hz | hz)
          · exact ⟨0, by decide, hz⟩
          · exact ⟨1, by decide, hz⟩
      rw [hU] at hx hy; exact hi2 x hx y hy

/-- Convenience: build `HasHRCycles G 4` from four cycles. -/
private lemma hr_four_of_cycles {V : Type} {G : Digraph V} {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (c₀ : Fin ℓ₀ → V) (c₁ : Fin ℓ₁ → V) (c₂ : Fin ℓ₂ → V) (c₃ : Fin ℓ₃ → V)
    (h0 : IsDirectedCycle G c₀) (h1 : IsDirectedCycle G c₁)
    (h2 : IsDirectedCycle G c₂) (h3 : IsDirectedCycle G c₃)
    (hi1 : ∀ x ∈ Set.range c₁ ∩ Set.range c₀, ∀ y ∈ Set.range c₁ ∩ Set.range c₀, x = y)
    (hi2 : ∀ x ∈ Set.range c₂ ∩ (Set.range c₀ ∪ Set.range c₁),
      ∀ y ∈ Set.range c₂ ∩ (Set.range c₀ ∪ Set.range c₁), x = y)
    (hi3 : ∀ x ∈ Set.range c₃ ∩ (Set.range c₀ ∪ Set.range c₁ ∪ Set.range c₂),
      ∀ y ∈ Set.range c₃ ∩ (Set.range c₀ ∪ Set.range c₁ ∪ Set.range c₂), x = y) :
    HasHRCycles G 4 := by
  let len : Fin 4 → ℕ := ![ℓ₀, ℓ₁, ℓ₂, ℓ₃]
  let C : (j : Fin 4) → Fin (len j) → V := fun j =>
    match j with
    | ⟨0, _⟩ => c₀
    | ⟨1, _⟩ => c₁
    | ⟨2, _⟩ => c₂
    | ⟨3, _⟩ => c₃
  refine ⟨len, C, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro j
    fin_cases j
    · change (Set.range (C 0) ∩ ⋃ (i : Fin 4) (_ : i < 0), Set.range (C i)).ncard ≤ 1
      have hemp : (⋃ (i : Fin 4) (_ : i < 0), Set.range (C i)) = ∅ := by ext x; simp
      rw [hemp, Set.inter_empty, Set.ncard_empty]; exact Nat.zero_le 1
    · change (Set.range (C 1) ∩ ⋃ (i : Fin 4) (_ : i < 1), Set.range (C i)).ncard ≤ 1
      refine (Set.ncard_le_one ((Set.finite_range (C 1)).subset Set.inter_subset_left)).mpr ?_
      intro x hx y hy
      have hU : (⋃ (i : Fin 4) (_ : i < 1), Set.range (C i)) = Set.range c₀ := by
        ext z; simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩; have hi0 : i = 0 := Fin.ext (by omega); subst hi0; exact hz
        · intro hz; exact ⟨0, by decide, hz⟩
      rw [hU] at hx hy; exact hi1 x hx y hy
    · change (Set.range (C 2) ∩ ⋃ (i : Fin 4) (_ : i < 2), Set.range (C i)).ncard ≤ 1
      refine (Set.ncard_le_one ((Set.finite_range (C 2)).subset Set.inter_subset_left)).mpr ?_
      intro x hx y hy
      have hU : (⋃ (i : Fin 4) (_ : i < 2), Set.range (C i)) = Set.range c₀ ∪ Set.range c₁ := by
        ext z; simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩
          fin_cases i
          · exact Or.inl hz
          · exact Or.inr hz
          · exact (lt_irrefl _ hi).elim
          · exact (Nat.not_lt.mpr (by decide) hi).elim
        · rintro (hz | hz)
          · exact ⟨0, by decide, hz⟩
          · exact ⟨1, by decide, hz⟩
      rw [hU] at hx hy; exact hi2 x hx y hy
    · change (Set.range (C 3) ∩ ⋃ (i : Fin 4) (_ : i < 3), Set.range (C i)).ncard ≤ 1
      refine (Set.ncard_le_one ((Set.finite_range (C 3)).subset Set.inter_subset_left)).mpr ?_
      intro x hx y hy
      have hU : (⋃ (i : Fin 4) (_ : i < 3), Set.range (C i)) =
          Set.range c₀ ∪ Set.range c₁ ∪ Set.range c₂ := by
        ext z; simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩
          fin_cases i
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr hz)
          · exact Or.inr hz
          · exact (lt_irrefl _ hi).elim
        · rintro ((hz | hz) | hz)
          · exact ⟨0, by decide, hz⟩
          · exact ⟨1, by decide, hz⟩
          · exact ⟨2, by decide, hz⟩
      rw [hU] at hx hy; exact hi3 x hx y hy

/-- Append one extra cycle `c` meeting a subset `U` in `≤ 1` vertex to a family of `k` HR cycles
living inside `U`. -/
private lemma hr_append_cycle {V : Type} {G : Digraph V} {k ℓ : ℕ} (U : Set V)
    (hU : ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      (∀ j, Set.range (C j) ⊆ U) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1)
    (c : Fin ℓ → V) (hc : IsDirectedCycle G c)
    (hinter : ∀ x ∈ Set.range c ∩ U, ∀ y ∈ Set.range c ∩ U, x = y) :
    HasHRCycles G (k + 1) := by
  obtain ⟨len, C, hcyc, hsubU, hhr⟩ := hU
  let len' : Fin (k + 1) → ℕ := fun j =>
    if hj : j.val < k then len ⟨j.val, hj⟩ else ℓ
  let C' : (j : Fin (k + 1)) → Fin (len' j) → V := fun j =>
    if hj : j.val < k then
      fun t => C ⟨j.val, hj⟩ (t.cast (by simp [len', hj]))
    else
      fun t => c (t.cast (by simp [len', hj]))
  have hrange_lt : ∀ (j : Fin (k + 1)) (hj : j.val < k),
      Set.range (C' j) = Set.range (C ⟨j.val, hj⟩) := by
    intro j hj
    ext x
    simp only [C', hj, ↓reduceDIte, Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t.cast (by simp [len', hj]), by simp⟩
  have hrange_last : ∀ (j : Fin (k + 1)), ¬ j.val < k → Set.range (C' j) = Set.range c := by
    intro j hj
    ext x
    simp only [C', hj, ↓reduceDIte, Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t.cast (by simp [len', hj]), by simp⟩
  refine ⟨len', C', ?_, ?_⟩
  · intro j
    by_cases hj : j.val < k
    · obtain ⟨h2, hinj, hstep⟩ := hcyc ⟨j.val, hj⟩
      refine ⟨by simp [len', hj]; exact h2, ?_, ?_⟩
      · intro a b hab
        simp only [C', hj, ↓reduceDIte] at hab
        have := hinj hab
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · intro t
        simp only [C', hj, ↓reduceDIte]
        have hcast : (finRotate (len' j) t).cast (by simp [len', hj]) =
            finRotate (len ⟨j.val, hj⟩) (t.cast (by simp [len', hj])) := by
          apply Fin.ext
          have hlen : len' j = len ⟨j.val, hj⟩ := by simp [len', hj]
          rw [Fin.val_cast, finRotate_val (by omega), finRotate_val h2, Fin.val_cast]
          exact congrArg ((t.val + 1) % ·) hlen
        rw [hcast]
        exact hstep _
    · obtain ⟨h2, hinj, hstep⟩ := hc
      refine ⟨by simp [len', hj]; exact h2, ?_, ?_⟩
      · intro a b hab
        simp only [C', hj, ↓reduceDIte] at hab
        have := hinj hab
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · intro t
        simp only [C', hj, ↓reduceDIte]
        have hcast : (finRotate (len' j) t).cast (by simp [len', hj]) =
            finRotate ℓ (t.cast (by simp [len', hj])) := by
          apply Fin.ext
          have hlen : len' j = ℓ := by simp [len', hj]
          rw [Fin.val_cast, finRotate_val (by omega), finRotate_val h2, Fin.val_cast]
          exact congrArg ((t.val + 1) % ·) hlen
        rw [hcast]
        exact hstep _
  · intro j
    by_cases hj : j.val < k
    · rw [hrange_lt j hj]
      have hUeq : (⋃ (i : Fin (k + 1)) (_ : i < j), Set.range (C' i)) =
          ⋃ (i : Fin k) (_ : i < ⟨j.val, hj⟩), Set.range (C i) := by
        ext x
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hij, hx⟩
          have hi : i.val < k := lt_trans hij hj
          rw [hrange_lt i hi] at hx
          exact ⟨⟨i.val, hi⟩, hij, hx⟩
        · rintro ⟨i, hij, hx⟩
          have hi : i.val < k + 1 := Nat.lt_succ_of_lt i.isLt
          refine ⟨⟨i.val, hi⟩, hij, ?_⟩
          rw [hrange_lt ⟨i.val, hi⟩ i.isLt]
          exact hx
      rw [hUeq]
      exact hhr ⟨j.val, hj⟩
    · rw [hrange_last j hj]
      refine (Set.ncard_le_one ((Set.finite_range c).subset Set.inter_subset_left)).mpr ?_
      intro x hx y hy
      have hsub : (⋃ (i : Fin (k + 1)) (_ : i < j), Set.range (C' i)) ⊆ U := by
        intro z hz
        simp only [Set.mem_iUnion, exists_prop] at hz
        rcases hz with ⟨i, hij, hz⟩
        have hi : i.val < k := by omega
        rw [hrange_lt i hi] at hz
        exact hsubU ⟨i.val, hi⟩ hz
      exact hinter x ⟨hx.1, hsub hx.2⟩ y ⟨hy.1, hsub hy.2⟩

/-- Lift `HasHRCycles (indDigraph G S) k` to a witness inside `G` whose cycle ranges lie in `S`. -/
private lemma hr_ind_to_subset {V : Type} {G : Digraph V} {S : Finset V} {k : ℕ}
    (h : HasHRCycles (indDigraph G S) k) :
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      (∀ j, Set.range (C j) ⊆ (S : Set V)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  obtain ⟨len, C, hcyc, hhr⟩ := h
  refine ⟨len, fun j t => (C j t).1, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨h2, hinj, hstep⟩ := hcyc j
    exact ⟨h2, Subtype.val_injective.comp hinj, fun i => hstep i⟩
  · intro j x hx
    rcases hx with ⟨t, rfl⟩
    exact (C j t).2
  · intro j
    have hsub : (Set.range (fun t => (C j t).1) ∩
        ⋃ (i : Fin k) (_ : i < j), Set.range (fun t => (C i t).1)) =
        Subtype.val '' (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨⟨t, rfl⟩, i, hij, s, hfs⟩
        exact ⟨C j t, ⟨⟨t, rfl⟩, i, hij, s, Subtype.ext hfs⟩, rfl⟩
      · rintro ⟨x, ⟨⟨t, rfl⟩, i, hij, s, hxs⟩, rfl⟩
        exact ⟨⟨t, rfl⟩, i, hij, s, congrArg Subtype.val hxs⟩
    rw [hsub, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hhr j

/-- Disjoint union of two Hoang-Reed cycle families inside disjoint sets `S` and `T`. -/
private lemma hr_disjoint_union {V : Type} {G : Digraph V} {S T : Finset V} {k₁ k₂ : ℕ}
    (hdisj : Disjoint S T)
    (h1 : HasHRCycles (indDigraph G S) k₁) (h2 : HasHRCycles (indDigraph G T) k₂) :
    HasHRCycles G (k₁ + k₂) := by
  obtain ⟨len1, C1, hc1, hs1, hr1⟩ := hr_ind_to_subset h1
  obtain ⟨len2, C2, hc2, hs2, hr2⟩ := hr_ind_to_subset h2
  let len : Fin (k₁ + k₂) → ℕ := fun j =>
    if hj : j.val < k₁ then len1 ⟨j.val, hj⟩ else len2 ⟨j.val - k₁, by omega⟩
  let C : (j : Fin (k₁ + k₂)) → Fin (len j) → V := fun j =>
    if hj : j.val < k₁ then
      fun t => C1 ⟨j.val, hj⟩ (t.cast (by simp [len, hj]))
    else
      fun t => C2 ⟨j.val - k₁, by omega⟩ (t.cast (by simp [len, hj]))
  have hrange_lt : ∀ (j : Fin (k₁ + k₂)) (hj : j.val < k₁),
      Set.range (C j) = Set.range (C1 ⟨j.val, hj⟩) := by
    intro j hj; ext x; simp only [C, hj, ↓reduceDIte, Set.mem_range]
    exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨t, ht⟩ => ⟨t.cast (by simp [len, hj]), by simpa using ht⟩⟩
  have hrange_ge : ∀ (j : Fin (k₁ + k₂)) (hj : ¬ j.val < k₁),
      Set.range (C j) = Set.range (C2 ⟨j.val - k₁, by omega⟩) := by
    intro j hj; ext x; simp only [C, hj, ↓reduceDIte, Set.mem_range]
    exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨t, ht⟩ => ⟨t.cast (by simp [len, hj]), by simpa using ht⟩⟩
  refine ⟨len, C, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < k₁
    · obtain ⟨h2', hinj, hstep⟩ := hc1 ⟨j.val, hj⟩
      refine ⟨by simp [len, hj]; exact h2', ?_, ?_⟩
      · intro a b hab; simp only [C, hj, ↓reduceDIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
      · intro t; simp only [C, hj, ↓reduceDIte]
        have hcast : (finRotate (len j) t).cast (by simp [len, hj]) =
            finRotate (len1 ⟨j.val, hj⟩) (t.cast (by simp [len, hj])) := by
          apply Fin.ext
          have hl : len j = len1 ⟨j.val, hj⟩ := by simp [len, hj]
          rw [Fin.val_cast, finRotate_val (by omega), finRotate_val h2', Fin.val_cast]
          exact congrArg ((t.val + 1) % ·) hl
        rw [hcast]; exact hstep _
    · obtain ⟨h2', hinj, hstep⟩ := hc2 ⟨j.val - k₁, by omega⟩
      refine ⟨by simp [len, hj]; exact h2', ?_, ?_⟩
      · intro a b hab; simp only [C, hj, ↓reduceDIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
      · intro t; simp only [C, hj, ↓reduceDIte]
        have hcast : (finRotate (len j) t).cast (by simp [len, hj]) =
            finRotate (len2 ⟨j.val - k₁, by omega⟩) (t.cast (by simp [len, hj])) := by
          apply Fin.ext
          have hl : len j = len2 ⟨j.val - k₁, by omega⟩ := by simp [len, hj]
          rw [Fin.val_cast, finRotate_val (by omega), finRotate_val h2', Fin.val_cast]
          exact congrArg ((t.val + 1) % ·) hl
        rw [hcast]; exact hstep _
  · intro j
    by_cases hj : j.val < k₁
    · rw [hrange_lt j hj]
      have hU : (⋃ (i : Fin (k₁ + k₂)) (_ : i < j), Set.range (C i)) =
          ⋃ (i : Fin k₁) (_ : i < ⟨j.val, hj⟩), Set.range (C1 i) := by
        ext x; simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hij, hx⟩; have hi : i.val < k₁ := lt_trans hij hj
          rw [hrange_lt i hi] at hx; exact ⟨⟨i.val, hi⟩, hij, hx⟩
        · rintro ⟨i, hij, hx⟩; have hi : i.val < k₁ + k₂ := by omega
          refine ⟨⟨i.val, hi⟩, hij, ?_⟩; rw [hrange_lt ⟨i.val, hi⟩ i.isLt]; exact hx
      rw [hU]; exact hr1 ⟨j.val, hj⟩
    · rw [hrange_ge j hj]
      have hsub : (Set.range (C2 ⟨j.val - k₁, by omega⟩) ∩
          ⋃ (i : Fin (k₁ + k₂)) (_ : i < j), Set.range (C i)) ⊆
          Set.range (C2 ⟨j.val - k₁, by omega⟩) ∩
          ⋃ (i : Fin k₂) (_ : i < ⟨j.val - k₁, by omega⟩), Set.range (C2 i) := by
        rintro x ⟨hx2, hxU⟩
        refine ⟨hx2, ?_⟩
        simp only [Set.mem_iUnion, exists_prop] at hxU ⊢
        rcases hxU with ⟨i, hij, hxi⟩
        by_cases hi : i.val < k₁
        · rw [hrange_lt i hi] at hxi
          exact (Finset.disjoint_left.mp hdisj (hs1 ⟨i.val, hi⟩ hxi)
            (hs2 ⟨j.val - k₁, by omega⟩ hx2)).elim
        · rw [hrange_ge i hi] at hxi
          exact ⟨⟨i.val - k₁, by omega⟩, by show i.val - k₁ < j.val - k₁; omega, hxi⟩
      have hfin : (Set.range (C2 ⟨j.val - k₁, by omega⟩) ∩
          ⋃ (i : Fin k₂) (_ : i < ⟨j.val - k₁, by omega⟩), Set.range (C2 i)).Finite :=
        (Set.finite_range _).subset Set.inter_subset_left
      exact (Set.ncard_le_ncard hsub hfin).trans (hr2 ⟨j.val - k₁, by omega⟩)

/-- Every nonempty finite loopless digraph with minimum outdegree `≥ 1` has a directed cycle. -/
private lemma exists_cycle_of_deg_ge1 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 1 ≤ outdegree G v) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c := by
  classical
  have hnext : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
    have hpos : 0 < (outSet G v).card := by have := hdeg v; exact Nat.lt_of_lt_of_le Nat.zero_lt_one this
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose f hf using hnext
  obtain ⟨v0⟩ := ‹Nonempty V›
  let seq : ℕ → V := fun n => f^[n] v0
  have hrep : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin (Fintype.card V + 1) => seq t.val) hcard
    by_cases hlt : i.val < j.val
    · exact ⟨i.val, j.val, hlt, heq⟩
    · exact ⟨j.val, i.val, by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega, heq.symm⟩
  have hex_len : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d) := by
    obtain ⟨a, b, hab, heq⟩ := hrep
    exact ⟨b - a, by omega, a, by rwa [Nat.add_sub_cancel' (le_of_lt hab)]⟩
  let d := Nat.find hex_len
  have hd_spec : 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d) := Nat.find_spec hex_len
  have hd_min : ∀ d' < d, ¬ (0 < d' ∧ ∃ a : ℕ, seq a = seq (a + d')) :=
    fun d' hlt => Nat.find_min hex_len hlt
  obtain ⟨a, ha_eq⟩ := hd_spec.2
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at ha_eq
    have hstep : G.Adj (seq a) (seq (a + 1)) := by
      dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hf _
    rw [← ha_eq] at hstep
    exact hloop (seq a) hstep
  let c : Fin d → V := fun i => seq (a + i.val)
  refine ⟨d, c, hd2, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hlt : i.val < j.val
    · refine hd_min (j.val - i.val) (by omega) ⟨by omega, a + i.val, ?_⟩
      dsimp only [c] at hij
      rwa [add_assoc, Nat.add_sub_cancel' (le_of_lt hlt)]
    · refine hd_min (i.val - j.val) (by omega) ⟨by omega, a + j.val, ?_⟩
      dsimp only [c] at hij
      rw [add_assoc, Nat.add_sub_cancel' (by omega)]
      exact hij.symm
  · intro i
    have hrot : (finRotate d i).val = (i.val + 1) % d := finRotate_val hd2 i
    have hstep : G.Adj (seq (a + i.val)) (seq (a + i.val + 1)) := by
      dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hf _
    dsimp only [c]
    by_cases hlt : i.val + 1 < d
    · rw [hrot, Nat.mod_eq_of_lt hlt, ← add_assoc]; exact hstep
    · have hi_last : i.val + 1 = d := by omega
      have hidx : a + d = a + i.val + 1 := by omega
      rw [hrot, hi_last, Nat.mod_self, add_zero, ha_eq, hidx]
      exact hstep

/-- 2-cycle reduction: if `G` has a 2-cycle `(u, v)`, reducing to `G - {u}` drops `n` and `k` by 1. -/
private lemma hr_of_two_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, k ≤ outdegree G v)
    {u v : V} (huv : G.Adj u v) (hvu : G.Adj v u)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (H : Digraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → (∀ w, ¬ H.Adj w w) → (∀ w, k - 1 ≤ outdegree H w) →
      HasHRCycles H (k - 1)) :
    HasHRCycles G k := by
  have hne : u ≠ v := fun h => hloop u (h ▸ huv)
  let S : Finset V := univ.erase u
  have hvS : v ∈ S := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
  have : Nonempty {x : V // x ∈ S} := ⟨⟨v, hvS⟩⟩
  have hcard : Fintype.card {x : V // x ∈ S} < Fintype.card V := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have hdeg' : ∀ w : {x : V // x ∈ S}, k - 1 ≤ outdegree (indDigraph G S) w := by
    intro w
    rw [indDigraph_outdegree]
    have hsub : outSet G w.1 ⊆ insert u (S.filter (fun z => G.Adj w.1 z)) := by
      intro z hz
      by_cases hzu : z = u
      · exact Finset.mem_insert.mpr (Or.inl hzu)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩, (Finset.mem_filter.mp hz).2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hw := hdeg w.1
    rw [outdegree_eq_outSet_card] at hw
    omega
  have hprev := ih {x : V // x ∈ S} (indDigraph G S) hcard (fun w => hloop w.1) hdeg'
  have hk_eq : k - 1 + 1 = k := by omega
  rw [← hk_eq]
  refine hr_append_cycle (S : Set V) (hr_ind_to_subset hprev)
    (fun i : Fin [u, v].length => ([u, v])[i]) (isDirectedCycle_two G hne huv hvu) ?_
  intro x hx y hy
  rw [range_getElem_eq_set] at hx hy
  have hxu : x ≠ u := fun h => by
    have hxS : x ∈ S := hx.2
    rw [h] at hxS; exact (Finset.notMem_erase u univ) hxS
  have hyu : y ≠ u := fun h => by
    have hyS : y ∈ S := hy.2
    rw [h] at hyS; exact (Finset.notMem_erase u univ) hyS
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx.1 with rfl | rfl
  · exact (hxu rfl).elim
  · rcases hy.1 with rfl | rfl
    · exact (hyu rfl).elim
    · rfl

/-- Sum of outdegrees equals sum of indegrees. -/
private lemma sum_outSet_eq_sum_inSet {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    ∑ v : V, (outSet G v).card = ∑ v : V, (inSet G v).card := by
  have h1 : ∀ v : V, (outSet G v).card = ∑ w : V, if G.Adj v w then 1 else 0 := fun v => by
    unfold outSet; rw [Finset.card_filter]
  have h2 : ∀ v : V, (inSet G v).card = ∑ w : V, if G.Adj w v then 1 else 0 := fun v => by
    unfold inSet; rw [Finset.card_filter]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]

/-- In an oriented graph on `S` with minimum internal outdegree `≥ m`, `2m + 1 ≤ |S|`. -/
private lemma oriented_subset_card_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (S : Finset V) (hS : S.Nonempty) (m : ℕ)
    (hdeg : ∀ x ∈ S, m ≤ (S.filter (fun y => G.Adj x y)).card) :
    2 * m + 1 ≤ S.card := by
  let E1 := (S ×ˢ S).filter (fun p : V × V => G.Adj p.1 p.2)
  let E2 := (S ×ˢ S).filter (fun p : V × V => G.Adj p.2 p.1)
  let Off := (S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2)
  have hE1_sum : E1.card = ∑ x ∈ S, (S.filter (fun y => G.Adj x y)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro ⟨x, y⟩ h; simp only [E1, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
      exact ⟨h.1.1, h.1.2, h.2⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
    · intro ⟨x, y⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
  have hE2_eq : E2.card = E1.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ h; simp only [E1, E2, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨x, y⟩ h; simp only [E1, E2, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨(y, x), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    exact hori x y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub : E1 ∪ E2 ⊆ Off := by
    intro ⟨x, y⟩ h
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_filter.mp h1 with ⟨hp, hadj⟩
      exact Finset.mem_filter.mpr ⟨hp, fun heq => by change x = y at heq; subst heq; exact hloop x hadj⟩
    · rcases Finset.mem_filter.mp h2 with ⟨hp, hadj⟩
      exact Finset.mem_filter.mpr ⟨hp, fun heq => by change x = y at heq; subst heq; exact hloop x hadj⟩
  have hOff_card : Off.card + S.card = S.card * S.card := by
    let Diag := (S ×ˢ S).filter (fun p : V × V => p.1 = p.2)
    have hDiag : Diag.card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
      · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have e1 : x1 = y1 := (Finset.mem_filter.mp h1).2
        have e2 : x2 = y2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext heq (e1.symm.trans (heq.trans e2))
      · intro x hx; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : V × V => p.1 = p.2)
    rw [Finset.card_product] at hpart
    change Diag.card + Off.card = S.card * S.card at hpart
    omega
  have hsum_lo : S.card * m ≤ E1.card := by
    rw [hE1_sum]
    calc S.card * m = ∑ _ ∈ S, m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, (S.filter (fun y => G.Adj x y)).card := Finset.sum_le_sum hdeg
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hE2_eq] at hle
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS
  nlinarith

/-- There exists a vertex of maximum indegree, and its indegree is at least `k`. -/
private lemma exists_max_indeg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, k ≤ outdegree G v) :
    ∃ v : V, k ≤ (inSet G v).card ∧ ∀ u : V, (inSet G u).card ≤ (inSet G v).card := by
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (univ : Finset V) (fun u => (inSet G u).card)
    Finset.univ_nonempty
  refine ⟨v, ?_, fun u => hvmax u (Finset.mem_univ u)⟩
  have hlo : Fintype.card V * k ≤ ∑ u : V, (outSet G u).card := by
    calc Fintype.card V * k = ∑ _ : V, k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ u : V, (outSet G u).card := Finset.sum_le_sum fun u _ => hdeg u
  have hhi : ∑ u : V, (inSet G u).card ≤ Fintype.card V * (inSet G v).card := by
    calc ∑ u : V, (inSet G u).card ≤ ∑ _ : V, (inSet G v).card :=
          Finset.sum_le_sum fun u _ => hvmax u (Finset.mem_univ u)
      _ = Fintype.card V * (inSet G v).card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [sum_outSet_eq_sum_inSet] at hlo
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  nlinarith

/-- Submodularity of out-boundary cardinality `f(X) = |N^+(X) \ X|`. -/
private lemma outBoundary_submod {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (outBoundary G (X ∩ Y)).card + (outBoundary G (X ∪ Y)).card ≤
      (outBoundary G X).card + (outBoundary G Y).card := by
  let f (A : Finset V) (w : V) : ℕ := if w ∈ outBoundary G A then 1 else 0
  have hcard : ∀ A : Finset V, (outBoundary G A).card = ∑ w : V, f A w := fun A => by
    simp [f]
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  dsimp only [f]
  have hmem : ∀ A : Finset V, w ∈ outBoundary G A ↔ w ∉ A ∧ ∃ x ∈ A, G.Adj x w := fun A => by
    simp [outBoundary]
  by_cases h1 : w ∈ outBoundary G (X ∩ Y) <;> by_cases h2 : w ∈ outBoundary G (X ∪ Y)
  · rw [if_pos h1, if_pos h2]
    rcases (hmem _).mp h1 with ⟨_, x, hx, hxw⟩
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxY⟩
    rcases (hmem _).mp h2 with ⟨hnU, _⟩
    have hnX : w ∉ X := fun h => hnU (Finset.mem_union_left _ h)
    have hnY : w ∉ Y := fun h => hnU (Finset.mem_union_right _ h)
    rw [if_pos ((hmem X).mpr ⟨hnX, x, hxX, hxw⟩), if_pos ((hmem Y).mpr ⟨hnY, x, hxY, hxw⟩)]
  · rw [if_pos h1, if_neg h2]
    rcases (hmem _).mp h1 with ⟨hnI, x, hx, hxw⟩
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxY⟩
    by_cases hwX : w ∈ X
    · have hnY : w ∉ Y := fun h => hnI (Finset.mem_inter.mpr ⟨hwX, h⟩)
      rw [if_pos ((hmem Y).mpr ⟨hnY, x, hxY, hxw⟩)]; split_ifs <;> omega
    · rw [if_pos ((hmem X).mpr ⟨hwX, x, hxX, hxw⟩)]; split_ifs <;> omega
  · rw [if_neg h1, if_pos h2]
    rcases (hmem _).mp h2 with ⟨hnU, x, hx, hxw⟩
    have hnX : w ∉ X := fun h => hnU (Finset.mem_union_left _ h)
    have hnY : w ∉ Y := fun h => hnU (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hx with hxX | hxY
    · rw [if_pos ((hmem X).mpr ⟨hnX, x, hxX, hxw⟩)]; split_ifs <;> omega
    · rw [if_pos ((hmem Y).mpr ⟨hnY, x, hxY, hxw⟩)]; split_ifs <;> omega
  · rw [if_neg h1, if_neg h2]; split_ifs <;> omega

/-! ### Simple Directed Paths and Goring's Vertex Menger Theorem -/

/-- A simple directed path from `A` to `B` in `D`. -/
private def IsABPath {W : Type} (D : Digraph W) (A B : Finset W) (p : List W) : Prop :=
  ∃ (hne : p ≠ []), p.Nodup ∧ p.IsChain D.Adj ∧ p.head hne ∈ A ∧ p.getLast hne ∈ B

/-- Number of arcs in a finite digraph. -/
private def edgeCount {W : Type} [Fintype W] (D : Digraph W) [DecidableRel D.Adj] : ℕ :=
  ((univ ×ˢ univ).filter (fun p : W × W => D.Adj p.1 p.2)).card

/-- Digraph with a single arc `(x, y)` deleted. -/
private def delEdge {W : Type} [DecidableEq W] (D : Digraph W) (x y : W) : Digraph W where
  Adj u v := D.Adj u v ∧ ¬ (u = x ∧ v = y)

private instance delEdge_decRel {W : Type} [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (x y : W) : DecidableRel (delEdge D x y).Adj :=
  fun u v => inferInstanceAs (Decidable (D.Adj u v ∧ ¬ (u = x ∧ v = y)))

private lemma edgeCount_delEdge_lt {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] {x y : W} (hxy : D.Adj x y) :
    edgeCount (delEdge D x y) < edgeCount D := by
  unfold edgeCount delEdge
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases Finset.mem_filter.mp hp with ⟨hu, h1, _⟩
    exact Finset.mem_filter.mpr ⟨hu, h1⟩
  · intro heq
    have hmem : (x, y) ∈ (univ ×ˢ univ).filter (fun p : W × W => D.Adj p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2.2 ⟨rfl, rfl⟩

/-- Extract a simple path from any nonempty chain (walk) with same endpoints and subset of vertices. -/
private lemma shorten_walk {W : Type} [DecidableEq W] {D : Digraph W} :
    ∀ (p : List W) (hne : p ≠ []), p.IsChain D.Adj →
      ∃ (q : List W) (hq : q ≠ []),
        q.Nodup ∧ q.IsChain D.Adj ∧ q.head hq = p.head hne ∧ q.getLast hq = p.getLast hne ∧
        ∀ z ∈ q, z ∈ p := by
  suffices hmain : ∀ (n : ℕ) (p : List W) (hne : p ≠ []), p.length ≤ n → p.IsChain D.Adj →
      ∃ (q : List W) (hq : q ≠ []),
        q.Nodup ∧ q.IsChain D.Adj ∧ q.head hq = p.head hne ∧ q.getLast hq = p.getLast hne ∧
        ∀ z ∈ q, z ∈ p by
    intro p hne hch; exact hmain p.length p hne (le_refl _) hch
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hne hplen hch
    by_cases hnd : p.Nodup
    · exact ⟨p, hne, hnd, hch, rfl, rfl, fun z hz => hz⟩
    · have hex : ∃ (i j : ℕ) (hi : i < p.length) (hj : j < p.length), i < j ∧ p[i] = p[j] := by
        by_contra hnone
        push Not at hnone
        refine hnd (List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq => ?_)
        by_contra hne_ij
        have hij : i ≠ j := fun h => hne_ij (Fin.ext h)
        by_cases hlt : i < j
        · exact hnone i j hi hj hlt heq
        · exact hnone j i hj hi (by omega) heq.symm
      obtain ⟨i, j, hi, hj, hij, heq⟩ := hex
      let p' : List W := p.take (i + 1) ++ p.drop (j + 1)
      have hlen_lt : p'.length < p.length := by
        simp only [p', List.length_append, List.length_take, List.length_drop]
        omega
      have hp'_ne : p' ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [p', List.length_append, List.length_take, List.length_drop, List.length_nil] at this
        omega
      have hp'_ch : p'.IsChain D.Adj := by
        rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm
        have hlen1 : (p.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
        by_cases hm1 : m + 1 < i + 1
        · have h1 : p'[m] = p[m]'(by omega) := by
            simp only [p', List.getElem_append_left (by omega : m < (p.take (i + 1)).length),
              List.getElem_take]
          have h2 : p'[m + 1] = p[m + 1]'(by omega) := by
            simp only [p', List.getElem_append_left (by omega : m + 1 < (p.take (i + 1)).length),
              List.getElem_take]
          rw [h1, h2]; exact hch m (by omega)
        · by_cases hm2 : m = i
          · subst hm2
            have h1 : p'[m] = p[m] := by
              simp only [p', List.getElem_append_left (by omega : m < (p.take (m + 1)).length),
                List.getElem_take]
            have h2 : p'[m + 1] = p[j + 1]'(by
                simp only [p', List.length_append, List.length_take, List.length_drop] at hm; omega) := by
              simp only [p', List.getElem_append_right (by omega : (p.take (m + 1)).length ≤ m + 1),
                hlen1, Nat.sub_self, List.getElem_drop, Nat.add_zero]
            rw [h1, h2, heq]
            exact hch j (by simp only [p', List.length_append, List.length_take, List.length_drop] at hm; omega)
          · have h1 : p'[m] = p[j + 1 + (m - (i + 1))]'(by
                simp only [p', List.length_append, List.length_take, List.length_drop] at hm; omega) := by
              simp only [p', List.getElem_append_right (by omega : (p.take (i + 1)).length ≤ m),
                hlen1, List.getElem_drop]
            have h2 : p'[m + 1] = p[j + 1 + (m - (i + 1)) + 1]'(by
                simp only [p', List.length_append, List.length_take, List.length_drop] at hm; omega) := by
              simp only [p', List.getElem_append_right (by omega : (p.take (i + 1)).length ≤ m + 1),
                hlen1, List.getElem_drop]
              congr 1; omega
            rw [h1, h2]
            exact hch (j + 1 + (m - (i + 1))) (by
              simp only [p', List.length_append, List.length_take, List.length_drop] at hm; omega)
      have hp'_head : p'.head hp'_ne = p.head hne := by
        rw [List.head_eq_getElem, List.head_eq_getElem]
        have hlt0 : 0 < (p.take (i + 1)).length := by rw [List.length_take]; omega
        simp only [p', List.getElem_append_left hlt0, List.getElem_take]
      have hp'_last : p'.getLast hp'_ne = p.getLast hne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        by_cases hdrop : j + 1 < p.length
        · have hge : (p.take (i + 1)).length ≤ p'.length - 1 := by
            simp only [p', List.length_append, List.length_take, List.length_drop]; omega
          simp only [p', List.getElem_append_right hge, List.getElem_drop]
          congr 1
          simp only [List.length_append, List.length_take, List.length_drop]; omega
        · have hj_last : j = p.length - 1 := by omega
          have hdrop_nil : p.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
          have hlt_l : p'.length - 1 < (p.take (i + 1)).length := by
            simp only [p', hdrop_nil, List.append_nil, List.length_take]; omega
          simp only [p', List.getElem_append_left hlt_l, List.getElem_take]
          have hidx : p'.length - 1 = i := by
            simp only [p', hdrop_nil, List.append_nil, List.length_take]; omega
          have h1 : p[p'.length - 1]'(by omega) = p[i] := by congr 1
          have h2 : p[p.length - 1]'(by omega) = p[j] := by congr 1; omega
          rw [h1, h2, heq]
      have hp'_sub : ∀ z ∈ p', z ∈ p := fun z hz => by
        rcases List.mem_append.mp hz with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      obtain ⟨q, hq, hqnd, hqch, hqh, hql, hqsub⟩ := ih p'.length (by omega) p' hp'_ne (le_refl _) hp'_ch
      exact ⟨q, hq, hqnd, hqch, hqh.trans hp'_head, hql.trans hp'_last, fun z hz => hp'_sub z (hqsub z hz)⟩

/-- Goring's Vertex Menger Theorem: either `k` pairwise vertex-disjoint simple `A-B` paths exist,
or a vertex separator `S` of size `< k` meets every simple `A-B` path. -/
private theorem menger_vertex {W : Type} [Fintype W] [DecidableEq W] :
    ∀ (m : ℕ) (D : Digraph W) [DecidableRel D.Adj], edgeCount D ≤ m →
    ∀ (A B : Finset W) (k : ℕ),
      (∃ P : Fin k → List W,
        (∀ i, IsABPath D A B (P i)) ∧
        (∀ i j, i ≠ j → ∀ z, z ∈ P i → z ∉ P j)) ∨
      (∃ S : Finset W, S.card < k ∧ ∀ p, IsABPath D A B p → ∃ z ∈ S, z ∈ p) := by
  intro m
  induction m with
  | zero =>
    intro D _ hm0 A B k
    have hno_edge : ∀ u v, ¬ D.Adj u v := fun u v huv => by
      have hpos : 0 < edgeCount D := Finset.card_pos.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩⟩
      omega
    by_cases hge : k ≤ (A ∩ B).card
    · left
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
      let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
      refine ⟨fun i => [(e i).1], ?_, ?_⟩
      · intro i
        have hmem := hTsub (e i).2
        rcases Finset.mem_inter.mp hmem with ⟨hA, hB⟩
        exact ⟨List.cons_ne_nil _ _, by simp, by simp, hA, hB⟩
      · intro i j hij z hzi hzj
        simp only [List.mem_singleton] at hzi hzj
        exact hij (e.injective (Subtype.ext (hzi.symm.trans hzj)))
    · right
      refine ⟨A ∩ B, by omega, ?_⟩
      intro p ⟨hne, _, hch, hhead, hlast⟩
      cases p with
      | nil => exact (hne rfl).elim
      | cons a tl =>
        cases tl with
        | nil =>
          exact ⟨a, Finset.mem_inter.mpr ⟨hhead, hlast⟩, by simp⟩
        | cons b tl' =>
          have hab : D.Adj a b := (List.isChain_cons_cons.mp hch).1
          exact (hno_edge a b hab).elim
  | succ m ih =>
    intro D _ hle A B k
    by_cases h0 : edgeCount D = 0
    · exact ih D (by omega) A B k
    · have hpos : 0 < edgeCount D := by omega
      obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.mp hpos
      have hxy : D.Adj x y := (Finset.mem_filter.mp hxy_mem).2
      let D' := delEdge D x y
      have hlt : edgeCount D' ≤ m := by
        have hlt' : edgeCount D' < edgeCount D := edgeCount_delEdge_lt D hxy
        omega
      have hsub_adj : ∀ u v, D'.Adj u v → D.Adj u v := fun _ _ h => h.1
      have hpath_lift : ∀ p, IsABPath D' A B p → IsABPath D A B p := fun p ⟨hne, hnd, hch, hh, hl⟩ =>
        ⟨hne, hnd, hch.imp hsub_adj, hh, hl⟩
      rcases ih D' hlt A B k with ⟨P, hP, hdisj⟩ | ⟨S, hScard, hSsep⟩
      · exact Or.inl ⟨P, fun i => hpath_lift _ (hP i), hdisj⟩
      · by_cases hlt_k1 : S.card + 1 < k
        · right
          refine ⟨insert x S, (Finset.card_insert_le x S).trans_lt hlt_k1, ?_⟩
          intro p ⟨hne, hnd, hch, hh, hl⟩
          by_cases hx : x ∈ p
          · exact ⟨x, Finset.mem_insert_self x S, hx⟩
          · have hch' : p.IsChain D'.Adj := by
              rw [List.isChain_iff_getElem] at hch ⊢
              intro i hi
              refine ⟨hch i hi, fun h => hx ?_⟩
              rw [← h.1]; exact List.getElem_mem _
            obtain ⟨z, hzS, hzp⟩ := hSsep p ⟨hne, hnd, hch', hh, hl⟩
            exact ⟨z, Finset.mem_insert_of_mem hzS, hzp⟩
        · have hSeq : S.card = k - 1 := by omega
          have hk_pos : 0 < k := by omega
          -- Check if D' has a separator T (< k) between A and insert x S
          rcases ih D' hlt A (insert x S) k with ⟨P, hP, hPdisj⟩ | ⟨T, hTcard, hTsep⟩
          · -- Check if D' has a separator T (< k) between insert y S and B
            rcases ih D' hlt (insert y S) B k with ⟨Q, hQ, hQdisj⟩ | ⟨T, hTcard, hTsep⟩
            · -- Both k-families exist in D'! Glue them at S and across (x, y).
              have hS_injP : Function.Injective (fun i : Fin k => (P i).getLast (hP i).1) := by
                intro i j hij
                dsimp only at hij
                by_contra hne
                exact hPdisj i j hne ((P i).getLast (hP i).1) (List.getLast_mem _)
                  (by rw [hij]; exact List.getLast_mem _)
              have hS_injQ : Function.Injective (fun j : Fin k => (Q j).head (hQ j).1) := by
                intro i j hij
                dsimp only at hij
                by_contra hne
                exact hQdisj i j hne ((Q i).head (hQ i).1) (List.head_mem _)
                  (by rw [hij]; exact List.head_mem _)
              have hcard_xS : (insert x S).card = k := by
                have h1 : k ≤ (insert x S).card := by
                  have hsub : Finset.univ.image (fun i : Fin k => (P i).getLast (hP i).1) ⊆ insert x S := by
                    intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (hP i).2.2.2.2
                  have := Finset.card_le_card hsub
                  rwa [Finset.card_image_of_injective _ hS_injP, Finset.card_fin] at this
                have h2 : (insert x S).card ≤ S.card + 1 := Finset.card_insert_le x S
                omega
              have hcard_yS : (insert y S).card = k := by
                have h1 : k ≤ (insert y S).card := by
                  have hsub : Finset.univ.image (fun j : Fin k => (Q j).head (hQ j).1) ⊆ insert y S := by
                    intro z hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact (hQ j).2.2.2.1
                  have := Finset.card_le_card hsub
                  rwa [Finset.card_image_of_injective _ hS_injQ, Finset.card_fin] at this
                have h2 : (insert y S).card ≤ S.card + 1 := Finset.card_insert_le y S
                omega
              have hx_notS : x ∉ S := by
                intro hxS
                rw [Finset.insert_eq_of_mem hxS] at hcard_xS; omega
              have hy_notS : y ∉ S := by
                intro hyS
                rw [Finset.insert_eq_of_mem hyS] at hcard_yS; omega
              have hP_surj : ∀ s ∈ insert x S, ∃ i : Fin k, (P i).getLast (hP i).1 = s := by
                have heq : Finset.univ.image (fun i : Fin k => (P i).getLast (hP i).1) = insert x S :=
                  Finset.eq_of_subset_of_card_le
                    (fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (hP i).2.2.2.2)
                    (by rw [Finset.card_image_of_injective _ hS_injP, Finset.card_fin, hcard_xS])
                intro s hs
                rw [← heq] at hs
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
                exact ⟨i, hi⟩
              have hQ_surj : ∀ s ∈ insert y S, ∃ j : Fin k, (Q j).head (hQ j).1 = s := by
                have heq : Finset.univ.image (fun j : Fin k => (Q j).head (hQ j).1) = insert y S :=
                  Finset.eq_of_subset_of_card_le
                    (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact (hQ j).2.2.2.1)
                    (by rw [Finset.card_image_of_injective _ hS_injQ, Finset.card_fin, hcard_yS])
                intro s hs
                rw [← heq] at hs
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hs
                exact ⟨j, hj⟩
              -- No internal vertex of P i lies in insert x S, and no internal vertex of Q j lies in insert y S
              have hP_only_last : ∀ (i : Fin k) (z : W), z ∈ P i → z ∈ insert x S →
                  z = (P i).getLast (hP i).1 := by
                intro i z hzi hzS
                obtain ⟨i', hi'⟩ := hP_surj z hzS
                by_cases heq : i = i'
                · subst heq; exact hi'.symm
                · exact (hPdisj i i' heq z hzi (hi' ▸ List.getLast_mem _)).elim
              have hQ_only_head : ∀ (j : Fin k) (z : W), z ∈ Q j → z ∈ insert y S →
                  z = (Q j).head (hQ j).1 := by
                intro j z hzj hzS
                obtain ⟨j', hj'⟩ := hQ_surj z hzS
                by_cases heq : j = j'
                · subst heq; exact hj'.symm
                · exact (hQdisj j j' heq z hzj (hj' ▸ List.head_mem _)).elim
              -- Any common vertex of P i and Q j MUST lie in S!
              have hPQ_inter_S : ∀ (i j : Fin k) (z : W), z ∈ P i → z ∈ Q j → z ∈ S := by
                intro i j z hzi hzj
                by_contra hz_notS
                -- Build a walk in D' from head(P i) ∈ A to getLast(Q j) ∈ B avoiding S!
                obtain ⟨a, ha, hP_eq⟩ : ∃ idx : ℕ, ∃ hidx : idx < (P i).length, (P i)[idx] = z :=
                  List.mem_iff_getElem.mp hzi
                obtain ⟨b, hb, hQ_eq⟩ : ∃ idx : ℕ, ∃ hidx : idx < (Q j).length, (Q j)[idx] = z :=
                  List.mem_iff_getElem.mp hzj
                let w1 := (P i).take (a + 1)
                let w2 := (Q j).drop (b + 1)
                let w := w1 ++ w2
                have hw1_len : w1.length = a + 1 := by simp [w1]; omega
                have hw_ne : w ≠ [] := by
                  intro h; have := congrArg List.length h
                  simp only [w, List.length_append, hw1_len, List.length_nil] at this; omega
                have hw_ch : w.IsChain D'.Adj := by
                  have hchP := List.isChain_iff_getElem.mp (hP i).2.2.1
                  have hchQ := List.isChain_iff_getElem.mp (hQ j).2.2.1
                  rw [List.isChain_iff_getElem]
                  intro t ht
                  by_cases ht1 : t + 1 < a + 1
                  · have e1 : w[t] = (P i)[t]'(by omega) := by
                      simp only [w, List.getElem_append_left (by omega : t < w1.length), w1, List.getElem_take]
                    have e2 : w[t + 1] = (P i)[t + 1]'(by omega) := by
                      simp only [w, List.getElem_append_left (by omega : t + 1 < w1.length), w1, List.getElem_take]
                    rw [e1, e2]; exact hchP t (by omega)
                  · by_cases ht2 : t = a
                    · subst ht2
                      have e1 : w[t] = (P i)[t] := by
                        simp only [w, List.getElem_append_left (by omega : t < w1.length), w1, List.getElem_take]
                      have hb1 : b + 1 < (Q j).length := by
                        simp only [w, List.length_append, hw1_len, w2, List.length_drop] at ht; omega
                      have e2 : w[t + 1] = (Q j)[b + 1]'hb1 := by
                        simp only [w, List.getElem_append_right (by omega : w1.length ≤ t + 1),
                          hw1_len, Nat.sub_self, w2, List.getElem_drop, Nat.add_zero]
                      rw [e1, e2, hP_eq, ← hQ_eq]
                      exact hchQ b hb1
                    · have hb' : b + 1 + (t - (a + 1)) + 1 < (Q j).length := by
                        simp only [w, List.length_append, hw1_len, w2, List.length_drop] at ht; omega
                      have e1 : w[t] = (Q j)[b + 1 + (t - (a + 1))]'(by omega) := by
                        simp only [w, List.getElem_append_right (by omega : w1.length ≤ t),
                          hw1_len, w2, List.getElem_drop]
                      have e2 : w[t + 1] = (Q j)[b + 1 + (t - (a + 1)) + 1]'hb' := by
                        simp only [w, List.getElem_append_right (by omega : w1.length ≤ t + 1),
                          hw1_len, w2, List.getElem_drop]
                        congr 1; omega
                      rw [e1, e2]; exact hchQ _ hb'
                have hw_head : w.head hw_ne ∈ A := by
                  have : w.head hw_ne = (P i).head (hP i).1 := by
                    rw [List.head_eq_getElem, List.head_eq_getElem]
                    simp only [w, List.getElem_append_left (by omega : 0 < w1.length), w1, List.getElem_take]
                  rw [this]; exact (hP i).2.2.2.1
                have hw_last : w.getLast hw_ne ∈ B := by
                  have : w.getLast hw_ne = (Q j).getLast (hQ j).1 := by
                    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                    by_cases hdrop : b + 1 < (Q j).length
                    · have hw_len : (w1 ++ w2).length = a + 1 + ((Q j).length - (b + 1)) := by
                        simp only [List.length_append, hw1_len, w2, List.length_drop]
                      have hge : w1.length ≤ (w1 ++ w2).length - 1 := by omega
                      change (w1 ++ w2)[(w1 ++ w2).length - 1]'(by omega) = (Q j)[(Q j).length - 1]'(by omega)
                      simp only [List.getElem_append_right hge, hw1_len, w2, List.getElem_drop]
                      congr 1
                      simp only [List.length_append, hw1_len, List.length_drop]
                      omega
                    · have hw2_nil : w2 = [] := List.drop_eq_nil_of_le (by omega)
                      have hlt_l : w.length - 1 < w1.length := by
                        simp only [w, hw2_nil, List.append_nil, hw1_len]; omega
                      simp only [w, List.getElem_append_left hlt_l, w1, List.getElem_take]
                      have hidx1 : w.length - 1 = a := by
                        simp only [w, hw2_nil, List.append_nil, hw1_len]; omega
                      have hidx2 : (Q j).length - 1 = b := by omega
                      have e1 : (P i)[w.length - 1]'(by omega) = (P i)[a] := by congr 1
                      have e2 : (Q j)[(Q j).length - 1]'(by omega) = (Q j)[b] := by congr 1
                      rw [e1, e2, hP_eq, hQ_eq]
                  rw [this]; exact (hQ j).2.2.2.2
                -- Show w avoids S!
                have hw_noS : ∀ u ∈ w, u ∉ S := by
                  intro u hu huS
                  rcases List.mem_append.mp hu with hu1 | hu2
                  · have huP : u ∈ P i := List.mem_of_mem_take hu1
                    have hu_last := hP_only_last i u huP (Finset.mem_insert_of_mem huS)
                    obtain ⟨t, ht, hut⟩ := List.mem_iff_getElem.mp hu1
                    simp only [w1, List.length_take] at ht
                    have ht_le : t ≤ a := by omega
                    have hut' : (P i)[t]'(by omega) = u := by simpa [w1, List.getElem_take] using hut
                    have hlast_idx : (P i)[(P i).length - 1]'(by omega) = u := by
                      rw [← List.getLast_eq_getElem (hP i).1, ← hu_last]
                    have hteq : t = (P i).length - 1 :=
                      (List.Nodup.getElem_inj_iff (hP i).2.1).mp (hut'.trans hlast_idx.symm)
                    have ha_eq_last : a = (P i).length - 1 := by omega
                    have hzu : z = u := by rw [← hP_eq, ← hlast_idx]; congr 1
                    exact hz_notS (hzu ▸ huS)
                  · have huQ : u ∈ Q j := List.mem_of_mem_drop hu2
                    have hu_head := hQ_only_head j u huQ (Finset.mem_insert_of_mem huS)
                    obtain ⟨t, ht, hut⟩ := List.mem_iff_getElem.mp hu2
                    simp only [w2, List.length_drop] at ht
                    have hut' : (Q j)[b + 1 + t]'(by omega) = u := by simpa [w2, List.getElem_drop] using hut
                    have hhead_idx : (Q j)[0]'(by omega) = u := by
                      rw [← List.head_eq_getElem (hQ j).1, ← hu_head]
                    have hteq : b + 1 + t = 0 :=
                      (List.Nodup.getElem_inj_iff (hQ j).2.1).mp (hut'.trans hhead_idx.symm)
                    omega
                obtain ⟨q, hq, hqnd, hqch, hqh, hql, hqsub⟩ := shorten_walk w hw_ne hw_ch
                obtain ⟨u, huS, huq⟩ := hSsep q ⟨hq, hqnd, hqch, hqh ▸ hw_head, hql ▸ hw_last⟩
                exact hw_noS u (hqsub u huq) huS
              -- Now glue P i with matching Q j!
              have hmatch : ∀ i : Fin k, ∃ j : Fin k,
                  ((P i).getLast (hP i).1 ∈ S ∧ (Q j).head (hQ j).1 = (P i).getLast (hP i).1) ∨
                  ((P i).getLast (hP i).1 = x ∧ (Q j).head (hQ j).1 = y) := by
                intro i
                have hmem := (hP i).2.2.2.2
                rcases Finset.mem_insert.mp hmem with hx' | hs'
                · obtain ⟨j, hj⟩ := hQ_surj y (Finset.mem_insert_self y S)
                  exact ⟨j, Or.inr ⟨hx', hj⟩⟩
                · obtain ⟨j, hj⟩ := hQ_surj _ (Finset.mem_insert_of_mem hs')
                  exact ⟨j, Or.inl ⟨hs', hj⟩⟩
              choose phi hphi using hmatch
              have hphi_inj : Function.Injective phi := by
                intro i1 i2 heq
                rcases hphi i1 with ⟨h1S, h1eq⟩ | ⟨h1x, h1y⟩ <;>
                rcases hphi i2 with ⟨h2S, h2eq⟩ | ⟨h2x, h2y⟩
                · exact hS_injP (h1eq.symm.trans ((congrArg (fun j => (Q j).head (hQ j).1) heq).trans h2eq))
                · exfalso; rw [heq, h2y] at h1eq; exact hy_notS (h1eq ▸ h1S)
                · exfalso; rw [← heq, h1y] at h2eq; exact hy_notS (h2eq ▸ h2S)
                · exact hS_injP (h1x.trans h2x.symm)
              let R : Fin k → List W := fun i =>
                if (P i).getLast (hP i).1 = x then P i ++ Q (phi i)
                else P i ++ (Q (phi i)).tail
              have hR_mem : ∀ i z, z ∈ R i → z ∈ P i ∨ z ∈ Q (phi i) := by
                intro i z hz
                dsimp only [R] at hz
                split_ifs at hz
                · exact List.mem_append.mp hz
                · rcases List.mem_append.mp hz with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (List.mem_of_mem_tail h2)
              left
              refine ⟨R, ?_, ?_⟩
              · intro i
                have hPi := hP i
                have hQi := hQ (phi i)
                dsimp only [R]
                split_ifs with hix
                · -- Case P i ends at x, Q (phi i) starts at y
                  have hqy : (Q (phi i)).head hQi.1 = y := by
                    rcases hphi i with ⟨hs', _⟩ | ⟨_, hy'⟩
                    · exact (hx_notS (hix ▸ hs')).elim
                    · exact hy'
                  have hne_app : P i ++ Q (phi i) ≠ [] := List.append_ne_nil_of_left_ne_nil hPi.1 _
                  refine ⟨hne_app, ?_, ?_, ?_, ?_⟩
                  · rw [List.nodup_append]
                    refine ⟨hPi.2.1, hQi.2.1, fun a ha b hb hab => ?_⟩
                    subst hab
                    have haS : a ∈ S := hPQ_inter_S i (phi i) a ha hb
                    have hal := hP_only_last i a ha (Finset.mem_insert_of_mem haS)
                    rw [hix] at hal; exact hx_notS (hal ▸ haS)
                  · rw [List.isChain_append]
                    refine ⟨hPi.2.2.1.imp hsub_adj, hQi.2.2.1.imp hsub_adj, fun a ha b hb => ?_⟩
                    have ha' : a = (P i).getLast hPi.1 := by
                      rw [List.getLast?_eq_getLast_of_ne_nil hPi.1] at ha; exact Option.some.inj ha |>.symm
                    have hb' : b = (Q (phi i)).head hQi.1 := by
                      rw [List.head?_eq_some_head hQi.1] at hb; exact Option.some.inj hb |>.symm
                    rw [ha', hb', hix, hqy]; exact hxy
                  · rw [List.head_append_of_ne_nil hPi.1]; exact hPi.2.2.2.1
                  · rw [List.getLast_append_of_ne_nil _ hQi.1]; exact hQi.2.2.2.2
                · -- Case P i ends at s ∈ S, Q (phi i) starts at s
                  have hmatchS : (P i).getLast hPi.1 ∈ S ∧ (Q (phi i)).head hQi.1 = (P i).getLast hPi.1 := by
                    rcases hphi i with h1 | ⟨hx', _⟩
                    · exact h1
                    · exact (hix hx').elim
                  cases hQeq : Q (phi i) with
                  | nil => exact (hQi.1 hQeq).elim
                  | cons q0 qtl =>
                    have hne_app : P i ++ qtl ≠ [] := List.append_ne_nil_of_left_ne_nil hPi.1 _
                    have hq0 : q0 = (P i).getLast hPi.1 := by
                      have := hmatchS.2; simp only [hQeq, List.head_cons] at this; exact this
                    simp only [List.tail_cons]
                    refine ⟨hne_app, ?_, ?_, ?_, ?_⟩
                    · rw [List.nodup_append]
                      have hqnd : q0 ∉ qtl ∧ qtl.Nodup := by
                        have := hQi.2.1; rw [hQeq, List.nodup_cons] at this; exact this
                      refine ⟨hPi.2.1, hqnd.2, fun a ha b hb hab => ?_⟩
                      subst hab
                      have haQ : a ∈ Q (phi i) := by rw [hQeq]; exact List.mem_cons_of_mem _ hb
                      have haS : a ∈ S := hPQ_inter_S i (phi i) a ha haQ
                      have hah := hQ_only_head (phi i) a haQ (Finset.mem_insert_of_mem haS)
                      simp only [hQeq, List.head_cons] at hah
                      exact hqnd.1 (hah ▸ hb)
                    · rw [List.isChain_append]
                      have hqch : (q0 :: qtl).IsChain D'.Adj := by rw [← hQeq]; exact hQi.2.2.1
                      refine ⟨hPi.2.2.1.imp hsub_adj, (hqch.tail).imp hsub_adj, fun a ha b hb => ?_⟩
                      have ha' : a = q0 := by
                        rw [List.getLast?_eq_getLast_of_ne_nil hPi.1] at ha
                        exact (Option.some.inj ha).symm.trans hq0.symm
                      cases qtl with
                      | nil => simp at hb
                      | cons q1 qtl' =>
                        rw [List.head?_cons] at hb
                        have hb' : b = q1 := (Option.some.inj hb).symm
                        rw [ha', hb']
                        exact hsub_adj _ _ (List.isChain_cons_cons.mp hqch).1
                    · rw [List.head_append_of_ne_nil hPi.1]; exact hPi.2.2.2.1
                    · cases qtl with
                      | nil =>
                        simp only [List.append_nil]
                        have := hQi.2.2.2.2
                        simp only [hQeq, List.getLast_singleton] at this
                        rw [← hq0]; exact this
                      | cons q1 qtl' =>
                        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                        have := hQi.2.2.2.2
                        simp only [hQeq, List.getLast_cons (List.cons_ne_nil q1 qtl')] at this
                        exact this
              · intro i j hij z hzi hzj
                rcases hR_mem i z hzi with h1 | h1 <;> rcases hR_mem j z hzj with h2 | h2
                · exact hPdisj i j hij z h1 h2
                · have hzS : z ∈ S := hPQ_inter_S i (phi j) z h1 h2
                  have hlast := hP_only_last i z h1 (Finset.mem_insert_of_mem hzS)
                  have hhead := hQ_only_head (phi j) z h2 (Finset.mem_insert_of_mem hzS)
                  have hphij : (P j).getLast (hP j).1 = z := by
                    rcases hphi j with ⟨_, heq⟩ | ⟨_, hy'⟩
                    · exact heq.symm.trans hhead.symm
                    · exact (hy_notS ((hhead.trans hy') ▸ hzS)).elim
                  exact hij (hS_injP (hlast.symm.trans hphij.symm))
                · have hzS : z ∈ S := hPQ_inter_S j (phi i) z h2 h1
                  have hlast := hP_only_last j z h2 (Finset.mem_insert_of_mem hzS)
                  have hhead := hQ_only_head (phi i) z h1 (Finset.mem_insert_of_mem hzS)
                  have hphii : (P i).getLast (hP i).1 = z := by
                    rcases hphi i with ⟨_, heq⟩ | ⟨_, hy'⟩
                    · exact heq.symm.trans hhead.symm
                    · exact (hy_notS ((hhead.trans hy') ▸ hzS)).elim
                  exact hij (hS_injP (hphii.trans hlast))
                · exact hQdisj (phi i) (phi j) (fun h => hij (hphi_inj h)) z h1 h2
            · -- T separates insert y S from B in D' => T separates A from B in D!
              right
              refine ⟨T, hTcard, ?_⟩
              intro p ⟨hne, hnd, hch, hh, hl⟩
              -- Does p use the deleted arc (x, y)?
              by_cases huse : ∃ (i : ℕ) (hi : i + 1 < p.length), p[i] = x ∧ p[i + 1] = y
              · -- Take the suffix starting at y (index i+1): it lies in D' (since p is nodup, x never reappears)!
                obtain ⟨i, hi, hpx, hpy⟩ := huse
                let suf := p.drop (i + 1)
                have hsuf_ne : suf ≠ [] := by
                  intro h; have := congrArg List.length h; simp [suf] at this; omega
                have hsuf_nd : suf.Nodup := hnd.sublist (List.drop_sublist _ _)
                have hsuf_ch : suf.IsChain D'.Adj := by
                  rw [List.isChain_iff_getElem] at hch ⊢
                  intro t ht
                  simp only [suf, List.length_drop] at ht
                  simp only [suf, List.getElem_drop]
                  refine ⟨hch (i + 1 + t) (by omega), fun heq => ?_⟩
                  have hidx := (List.Nodup.getElem_inj_iff hnd).mp (heq.1.trans hpx.symm)
                  omega
                have hsuf_head : suf.head hsuf_ne ∈ insert y S := by
                  rw [List.head_eq_getElem]
                  simp only [suf, List.getElem_drop, Nat.add_zero, hpy]
                  exact Finset.mem_insert_self y S
                have hsuf_last : suf.getLast hsuf_ne ∈ B := by
                  have : suf.getLast hsuf_ne = p.getLast hne := by
                    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                    simp only [suf, List.getElem_drop, List.length_drop]
                    congr 1; omega
                  rw [this]; exact hl
                obtain ⟨z, hzT, hzsuf⟩ := hTsep suf ⟨hsuf_ne, hsuf_nd, hsuf_ch, hsuf_head, hsuf_last⟩
                exact ⟨z, hzT, List.mem_of_mem_drop hzsuf⟩
              · -- p does not use (x, y), so p lies in D', hence hits S!
                have hch' : p.IsChain D'.Adj := by
                  rw [List.isChain_iff_getElem] at hch ⊢
                  intro i hi
                  exact ⟨hch i hi, fun h => huse ⟨i, hi, h⟩⟩
                obtain ⟨s, hsS, hsp⟩ := hSsep p ⟨hne, hnd, hch', hh, hl⟩
                obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hsp
                let suf := p.drop i
                have hsuf_ne : suf ≠ [] := by
                  intro h; have := congrArg List.length h; simp [suf] at this; omega
                have hsuf_nd : suf.Nodup := hnd.sublist (List.drop_sublist _ _)
                have hsuf_ch : suf.IsChain D'.Adj := hch'.drop i
                have hsuf_head : suf.head hsuf_ne ∈ insert y S := by
                  rw [List.head_eq_getElem]
                  simp only [suf, List.getElem_drop, Nat.add_zero, hpi]
                  exact Finset.mem_insert_of_mem hsS
                have hsuf_last : suf.getLast hsuf_ne ∈ B := by
                  have : suf.getLast hsuf_ne = p.getLast hne := by
                    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                    simp only [suf, List.getElem_drop, List.length_drop]
                    congr 1; omega
                  rw [this]; exact hl
                obtain ⟨z, hzT, hzsuf⟩ := hTsep suf ⟨hsuf_ne, hsuf_nd, hsuf_ch, hsuf_head, hsuf_last⟩
                exact ⟨z, hzT, List.mem_of_mem_drop hzsuf⟩
          · -- T separates A from insert x S in D' => T separates A from B in D!
            right
            refine ⟨T, hTcard, ?_⟩
            intro p ⟨hne, hnd, hch, hh, hl⟩
            by_cases huse : ∃ (i : ℕ) (hi : i + 1 < p.length), p[i] = x ∧ p[i + 1] = y
            · obtain ⟨i, hi, hpx, _⟩ := huse
              let pre := p.take (i + 1)
              have hpre_ne : pre ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [pre, List.length_take, List.length_nil] at this; omega
              have hpre_nd : pre.Nodup := hnd.sublist (List.take_sublist _ _)
              have hpre_ch : pre.IsChain D'.Adj := by
                rw [List.isChain_iff_getElem] at hch ⊢
                intro t ht
                simp only [pre, List.length_take] at ht
                simp only [pre, List.getElem_take]
                refine ⟨hch t (by omega), fun heq => ?_⟩
                have hidx := (List.Nodup.getElem_inj_iff hnd).mp (heq.1.trans hpx.symm)
                omega
              have hpre_head : pre.head hpre_ne ∈ A := by
                have : pre.head hpre_ne = p.head hne := by
                  rw [List.head_eq_getElem, List.head_eq_getElem]
                  simp only [pre, List.getElem_take]
                rw [this]; exact hh
              have hpre_last : pre.getLast hpre_ne ∈ insert x S := by
                rw [List.getLast_eq_getElem]
                simp only [pre, List.getElem_take, List.length_take]
                have hidx : min (i + 1) p.length - 1 = i := by omega
                have : p[min (i + 1) p.length - 1]'(by omega) = p[i] := by congr 1
                rw [this, hpx]
                exact Finset.mem_insert_self x S
              obtain ⟨z, hzT, hzpre⟩ := hTsep pre ⟨hpre_ne, hpre_nd, hpre_ch, hpre_head, hpre_last⟩
              exact ⟨z, hzT, List.mem_of_mem_take hzpre⟩
            · have hch' : p.IsChain D'.Adj := by
                rw [List.isChain_iff_getElem] at hch ⊢
                intro i hi; exact ⟨hch i hi, fun h => huse ⟨i, hi, h⟩⟩
              obtain ⟨s, hsS, hsp⟩ := hSsep p ⟨hne, hnd, hch', hh, hl⟩
              obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hsp
              let pre := p.take (i + 1)
              have hpre_ne : pre ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [pre, List.length_take, List.length_nil] at this; omega
              have hpre_nd : pre.Nodup := hnd.sublist (List.take_sublist _ _)
              have hpre_ch : pre.IsChain D'.Adj := hch'.take (i + 1)
              have hpre_head : pre.head hpre_ne ∈ A := by
                have : pre.head hpre_ne = p.head hne := by
                  rw [List.head_eq_getElem, List.head_eq_getElem]
                  simp only [pre, List.getElem_take]
                rw [this]; exact hh
              have hpre_last : pre.getLast hpre_ne ∈ insert x S := by
                rw [List.getLast_eq_getElem]
                simp only [pre, List.getElem_take, List.length_take]
                have hidx : min (i + 1) p.length - 1 = i := by omega
                have : p[min (i + 1) p.length - 1]'(by omega) = p[i] := by congr 1
                rw [this, hpi]
                exact Finset.mem_insert_of_mem hsS
              obtain ⟨z, hzT, hzpre⟩ := hTsep pre ⟨hpre_ne, hpre_nd, hpre_ch, hpre_head, hpre_last⟩
              exact ⟨z, hzT, List.mem_of_mem_take hzpre⟩

/-- Reachability inside `G[U]` (all vertices on path lie in `U`). -/
private def ReachIn {V : Type} (G : Digraph V) (U : Finset V) (a b : V) : Prop :=
  ∃ (p : List V) (hne : p ≠ []),
    p.IsChain G.Adj ∧ p.head hne = a ∧ p.getLast hne = b ∧ ∀ z ∈ p, z ∈ U

private lemma reachIn_refl {V : Type} {G : Digraph V} {U : Finset V} {a : V} (ha : a ∈ U) :
    ReachIn G U a a :=
  ⟨[a], List.cons_ne_nil _ _, by simp, rfl, rfl,
    fun z hz => by simp only [List.mem_singleton] at hz; exact hz ▸ ha⟩

private lemma reachIn_step {V : Type} {G : Digraph V} {U : Finset V} {a b c : V}
    (hab : ReachIn G U a b) (hbc : G.Adj b c) (hc : c ∈ U) : ReachIn G U a c := by
  obtain ⟨p, hne, hch, hh, hl, hsub⟩ := hab
  refine ⟨p ++ [c], List.append_ne_nil_of_left_ne_nil hne _, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨hch, by simp, fun u hu v hv => ?_⟩
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at hu
    have hu' : u = p.getLast hne := (Option.some.inj hu).symm
    rw [List.head?_cons] at hv
    have hv' : v = c := (Option.some.inj hv).symm
    rw [hu', hl, hv']; exact hbc
  · rw [List.head_append_of_ne_nil hne]; exact hh
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  · intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact hsub z h1
    · simp only [List.mem_singleton] at h2; exact h2 ▸ hc

/-- Menger flower-or-cut dichotomy at a vertex `v0`: either `HasHRCycles G k` (via `k` cycles
meeting only at `v0`), or there exist `R, S` with `R ≠ ∅`, `v0 ∉ R`, `Disjoint R S`,
`Disjoint R (inSet G v0)`, `outSet G v0 \ S ⊆ R`, `|S| < k`, `outBoundary G R ⊆ S`, and
`∀ x ∈ R, k - |S| ≤ |out_R(x)|`. -/
private lemma menger_flower_or_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ}
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, k ≤ outdegree G v) (v0 : V) :
    HasHRCycles G k ∨
    ∃ (R S : Finset V),
      R.Nonempty ∧ v0 ∉ R ∧ v0 ∉ S ∧ Disjoint R S ∧ Disjoint R (inSet G v0) ∧
      outSet G v0 \ S ⊆ R ∧ S.card < k ∧ outBoundary G R ⊆ S ∧
      ∀ x ∈ R, k - S.card ≤ (R.filter (fun y => G.Adj x y)).card := by
  classical
  let W_fin : Finset V := univ.erase v0
  let D := indDigraph G W_fin
  let A_sub : Finset {x : V // x ∈ W_fin} := univ.filter (fun u => G.Adj v0 u.1)
  let B_sub : Finset {x : V // x ∈ W_fin} := univ.filter (fun u => G.Adj u.1 v0)
  rcases menger_vertex (edgeCount D) D (le_refl _) A_sub B_sub k with ⟨P, hP, hPdisj⟩ | ⟨S_sub, hScard, hSsep⟩
  · left
    -- Each path P j lifts to a cycle (v0 :: P j) in G, meeting all others only at v0!
    let L : Fin k → List V := fun j => v0 :: (P j).map Subtype.val
    have hL_cyc : ∀ j : Fin k, IsDirectedCycle G (fun t : Fin (L j).length => (L j)[t]) := by
      intro j
      obtain ⟨hne, hnd, hch, hh, hl⟩ := hP j
      have hlen : 2 ≤ (L j).length := by
        simp only [L, List.length_cons, List.length_map]
        have : 1 ≤ (P j).length := List.length_pos_of_ne_nil hne
        omega
      have hnd' : (L j).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, hnd.map Subtype.val_injective⟩
        intro hv0
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hv0
        exact (Finset.mem_erase.mp u.2).1 hu
      have hch' : (L j).IsChain G.Adj := by
        cases hPj : P j with
        | nil => exact (hne hPj).elim
        | cons u0 utl =>
          simp only [L, hPj, List.map_cons, List.isChain_cons_cons]
          refine ⟨?_, ?_⟩
          · have := hh; simp only [hPj, List.head_cons] at this
            exact (Finset.mem_filter.mp this).2
          · have hch_u : (u0 :: utl).IsChain D.Adj := by rw [← hPj]; exact hch
            rw [← List.map_cons, List.isChain_map]
            exact hch_u
      have hwrap : G.Adj ((L j).getLast (by intro h; simp [h] at hlen))
          ((L j).head (by intro h; simp [h] at hlen)) := by
        have hmap_ne : (P j).map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp hne
        simp only [L, List.getLast_cons hmap_ne, List.head_cons, List.getLast_map]
        exact (Finset.mem_filter.mp hl).2
      exact isDirectedCycle_of_list G (L j) hlen hnd' hch' hwrap
    refine ⟨fun j => (L j).length, fun j t => (L j)[t], hL_cyc, ?_⟩
    intro j
    refine (Set.ncard_le_one ((Set.finite_range _).subset Set.inter_subset_left)).mpr ?_
    intro a ha b hb
    have hmem_v0 : ∀ z, z ∈ Set.range (fun t : Fin (L j).length => (L j)[t]) ∩
        ⋃ (i : Fin k) (_ : i < j), Set.range (fun t : Fin (L i).length => (L i)[t]) → z = v0 := by
      intro z hz
      rcases hz with ⟨hzj, hzU⟩
      rw [range_getElem_eq_set] at hzj
      simp only [Set.mem_iUnion, exists_prop] at hzU
      rcases hzU with ⟨i, hij, hzi⟩
      rw [range_getElem_eq_set] at hzi
      simp only [Set.mem_ofPred_eq, L, List.mem_cons, List.mem_map] at hzj hzi
      rcases hzj with rfl | ⟨u, huP, rfl⟩
      · rfl
      · rcases hzi with hv0 | ⟨w, hwP, hwu⟩
        · exact hv0
        · exfalso
          have huw : w = u := Subtype.ext hwu
          exact hPdisj i j (ne_of_lt hij) u (huw ▸ hwP) huP
    exact (hmem_v0 a ha).trans (hmem_v0 b hb).symm
  · right
    let S : Finset V := S_sub.image Subtype.val
    have hS_card : S.card = S_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hv0_notS : v0 ∉ S := by
      intro h; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp u.2).1 hu
    let U : Finset V := (univ.erase v0) \ S
    let R : Finset V := U.filter (fun y => ∃ a ∈ outSet G v0 \ S, ReachIn G U a y)
    have hA_sub_R : outSet G v0 \ S ⊆ R := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨haA, haS⟩
      have hav0 : a ≠ v0 := fun h => hloop v0 (h ▸ (Finset.mem_filter.mp haA).2)
      have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hav0, Finset.mem_univ _⟩, haS⟩
      exact Finset.mem_filter.mpr ⟨haU, a, ha, reachIn_refl haU⟩
    have hR_nonempty : R.Nonempty := by
      have hA_card : k ≤ (outSet G v0).card := hdeg v0
      have hdiff_pos : 0 < (outSet G v0 \ S).card := by
        have hsub : outSet G v0 ⊆ (outSet G v0 \ S) ∪ S := by
          intro x hx
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_right _ hxS
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        have h1 : (outSet G v0).card ≤ (outSet G v0 \ S).card + S.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hdiff_pos
      exact ⟨a, hA_sub_R ha⟩
    have hv0_notR : v0 ∉ R := fun h =>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 rfl
    have hdisj_RS : Disjoint R S := by
      rw [Finset.disjoint_left]; intro x hxR hxS
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).1).2 hxS
    have hdisj_RB : Disjoint R (inSet G v0) := by
      rw [Finset.disjoint_left]; intro y hyR hyB
      obtain ⟨a, ha, p, hne, hch, hh, hl, hsubU⟩ := (Finset.mem_filter.mp hyR).2
      obtain ⟨q, hq, hqnd, hqch, hqh, hql, hqsub⟩ := shorten_walk p hne hch
      have hqU : ∀ z ∈ q, z ∈ U := fun z hz => hsubU z (hqsub z hz)
      have hqW : ∀ z ∈ q, z ∈ W_fin := fun z hz => (Finset.mem_sdiff.mp (hqU z hz)).1
      let q_sub : List {x : V // x ∈ W_fin} := q.attach.map (fun ⟨z, hz⟩ => ⟨z, hqW z hz⟩)
      have hm : q_sub.map Subtype.val = q := by
        simp only [q_sub, List.map_map]
        exact (List.attach_map_val (l := q) (f := id)).trans (List.map_id q)
      have hqsub_ne : q_sub ≠ [] := by simp [q_sub, hq]
      have hqsub_nd : q_sub.Nodup :=
        List.Nodup.of_map Subtype.val (hm.symm ▸ hqnd)
      have hqsub_ch : q_sub.IsChain D.Adj :=
        (List.isChain_map (f := Subtype.val) (R := G.Adj)).mp (hm.symm ▸ hqch)
      have hqsub_head : q_sub.head hqsub_ne ∈ A_sub := by
        have h1 : (q_sub.head hqsub_ne).1 = a := by
          have hpos : 0 < q_sub.length := List.length_pos_of_ne_nil hqsub_ne
          rw [List.head_eq_getElem]
          have hmap0 : (q_sub.map Subtype.val)[0]'(by simpa using hpos) = (q_sub[0]'hpos).1 :=
            List.getElem_map _
          rw [← hmap0]
          have hq0 : (q_sub.map Subtype.val)[0]'(by simpa using hpos) = q.head hq := by
            simp only [hm, List.head_eq_getElem]
          rw [hq0, hqh, hh]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2⟩
      have hqsub_last : q_sub.getLast hqsub_ne ∈ B_sub := by
        have h1 : (q_sub.getLast hqsub_ne).1 = y := by
          have hlen_eq : q_sub.length = q.length := by simp [q_sub]
          have hpos : 0 < q.length := List.length_pos_of_ne_nil hq
          have hgl : (q_sub.getLast hqsub_ne).1 = (q_sub.map Subtype.val).getLast (by rw [hm]; exact hq) :=
            (List.getLast_map (f := Subtype.val) (l := q_sub) (by rw [hm]; exact hq)).symm
          rw [hgl]
          have hql' : (q_sub.map Subtype.val).getLast (by rw [hm]; exact hq) = q.getLast hq := by
            simp only [hm]
          rw [hql', hql, hl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ (Finset.mem_filter.mp hyB).2⟩
      obtain ⟨s, hsS, hsq⟩ := hSsep q_sub ⟨hqsub_ne, hqsub_nd, hqsub_ch, hqsub_head, hqsub_last⟩
      have hs_mem_q : s.1 ∈ q := by
        rw [← hm]; exact List.mem_map_of_mem hsq
      exact (Finset.mem_sdiff.mp (hqU s.1 hs_mem_q)).2 (Finset.mem_image.mpr ⟨s, hsS, rfl⟩)
    have hbdry : outBoundary G R ⊆ S := by
      intro w hw
      rcases (Finset.mem_filter.mp hw) with ⟨hwNR, x, hxR, hxw⟩
      have hw_notR : w ∉ R := (Finset.mem_sdiff.mp hwNR).2
      by_contra hw_notS
      have hw_ne_v0 : w ≠ v0 := fun h => by
        subst h
        exact Finset.disjoint_left.mp hdisj_RB hxR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
      have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne_v0, Finset.mem_univ _⟩, hw_notS⟩
      obtain ⟨a, ha, hreach⟩ := (Finset.mem_filter.mp hxR).2
      exact hw_notR (Finset.mem_filter.mpr ⟨hwU, a, ha, reachIn_step hreach hxw hwU⟩)
    have hRdeg : ∀ x ∈ R, k - S.card ≤ (R.filter (fun y => G.Adj x y)).card := by
      intro x hxR
      have hsub : outSet G x ⊆ R.filter (fun y => G.Adj x y) ∪ S := by
        intro y hy
        have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
        by_cases hyR : y ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyR, hxy⟩)
        · exact Finset.mem_union_right _ (hbdry (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyR⟩, x, hxR, hxy⟩))
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hx := hdeg x
      rw [outdegree_eq_outSet_card] at hx
      omega
    exact ⟨R, S, hR_nonempty, hv0_notR, hv0_notS, hdisj_RS, hdisj_RB, hA_sub_R,
      by omega, hbdry, hRdeg⟩

/-! ### Complete Proof of Hoang-Reed for `k = 2` (All Finite Loopless Digraphs) -/

private theorem hr_k2 :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v, ¬ G.Adj v v) → (∀ v, 2 ≤ outdegree G v) →
      HasHRCycles G 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ G _ hcard hloop hdeg
    -- Step 1: 2-cycle reduction
    by_cases h2 : ∃ u v : V, G.Adj u v ∧ G.Adj v u
    · obtain ⟨u, v, huv, hvu⟩ := h2
      refine hr_of_two_cycle G (le_refl 2) hloop hdeg huv hvu ?_
      intro W _ _ _ H _ hWlt hWloop hWdeg
      obtain ⟨ℓ, c, hc⟩ := exists_cycle_of_deg_ge1 H hWloop hWdeg
      exact hr_one_of_cycle c hc
    -- Step 2: proper closed-deg subgraph reduction
    by_cases hprop : ∃ W : Finset V, W.Nonempty ∧ W.card < Fintype.card V ∧
        ∀ x ∈ W, 2 ≤ (W.filter (fun y => G.Adj x y)).card
    · obtain ⟨W, hWne, hWlt, hWdeg⟩ := hprop
      have : Nonempty {x : V // x ∈ W} := ⟨⟨hWne.choose, hWne.choose_spec⟩⟩
      have hWcard : Fintype.card {x : V // x ∈ W} = W.card := Fintype.card_coe W
      have hWhr := ih W.card (by omega) {x : V // x ∈ W} (indDigraph G W) hWcard
        (fun x => hloop x.1) (fun x => by rw [indDigraph_outdegree]; exact hWdeg x.1 x.2)
      exact hr_lift Subtype.val Subtype.val_injective (fun _ _ h => h) hWhr
    -- Step 3: Menger 2-flower at any vertex
    by_cases hfl : HasHRCycles G 2
    · exact hfl
    exfalso
    -- Every vertex v gives R_v with R_v ≠ ∅, v ∉ R_v, Disjoint R_v (inSet G v), |outBoundary R_v| ≤ 1
    have hRv : ∀ v : V, ∃ R : Finset V, R.Nonempty ∧ v ∉ R ∧ Disjoint R (inSet G v) ∧
        (outBoundary G R).card ≤ 1 := by
      intro v
      rcases menger_flower_or_cut G hloop hdeg v with hok | ⟨R, S, hRne, hvR, _, _, hRB, _, hSlt, hbdry, _⟩
      · exact (hfl hok).elim
      · exact ⟨R, hRne, hvR, hRB, (Finset.card_le_card hbdry).trans (by omega)⟩
    -- Nonempty family of proper nonempty sets with |outBoundary X| ≤ 1
    let Fset : Finset (Finset V) := univ.filter (fun X => X.Nonempty ∧ X.card < Fintype.card V ∧
      (outBoundary G X).card ≤ 1)
    have hFne : Fset.Nonempty := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      obtain ⟨R0, hRne, hv0R, _, hbd⟩ := hRv v0
      refine ⟨R0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRne, ?_, hbd⟩⟩
      have hss : R0 ⊂ univ := Finset.ssubset_univ_iff.mpr fun h => hv0R (h ▸ Finset.mem_univ v0)
      have := Finset.card_lt_card hss; rwa [Finset.card_univ] at this
    obtain ⟨R, hRF, hRmin⟩ := Finset.exists_min_image Fset Finset.card hFne
    rcases (Finset.mem_filter.mp hRF).2 with ⟨hRne, hRlt, hRbd⟩
    have hRdeg1 : ∀ X : Finset V, (outBoundary G X).card ≤ 1 →
        ∀ x ∈ X, 1 ≤ (X.filter (fun y => G.Adj x y)).card := by
      intro X hXbd x hxX
      have hsub : outSet G x ⊆ X.filter (fun y => G.Adj x y) ∪ outBoundary G X := by
        intro y hy
        have hxy := (Finset.mem_filter.mp hy).2
        by_cases hyX : y ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyX, hxy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyX⟩, x, hxX, hxy⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hx := hdeg x; rw [outdegree_eq_outSet_card] at hx; omega
    -- If any u ∈ R has Disjoint R R_u, we get 2 disjoint cycles!
    by_cases hex_disj : ∃ u ∈ R, ∃ Ru : Finset V, Ru.Nonempty ∧ Disjoint R Ru ∧ (outBoundary G Ru).card ≤ 1
    · obtain ⟨_, _, Ru, hRune, hdisj, hRubd⟩ := hex_disj
      have : Nonempty {x : V // x ∈ R} := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
      have : Nonempty {x : V // x ∈ Ru} := ⟨⟨hRune.choose, hRune.choose_spec⟩⟩
      obtain ⟨ℓ1, c1, hc1⟩ := exists_cycle_of_deg_ge1 (indDigraph G R) (fun x => hloop x.1)
        (fun x => by rw [indDigraph_outdegree]; exact hRdeg1 R hRbd x.1 x.2)
      obtain ⟨ℓ2, c2, hc2⟩ := exists_cycle_of_deg_ge1 (indDigraph G Ru) (fun x => hloop x.1)
        (fun x => by rw [indDigraph_outdegree]; exact hRdeg1 Ru hRubd x.1 x.2)
      exact hfl (hr_disjoint_union hdisj (hr_one_of_cycle c1 hc1) (hr_one_of_cycle c2 hc2))
    -- Otherwise, every u ∈ R meets R_u nontrivially => R ∪ R_u = univ => no arc from univ \ R to R!
    have hno_in : ∀ u ∈ R, ∀ w ∈ univ \ R, ¬ G.Adj w u := by
      intro u huR w hwNR hwu
      obtain ⟨Ru, hRune, huNRu, hRuB, hRubd⟩ := hRv u
      have hne_inter : (R ∩ Ru).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hex_disj ⟨u, huR, Ru, hRune, Finset.disjoint_iff_inter_eq_empty.mpr hemp, hRubd⟩
      have hinter_lt : (R ∩ Ru).card < R.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
        intro heq; exact huNRu (Finset.mem_inter.mp (heq.symm ▸ huR)).2
      have hinter_bd : 2 ≤ (outBoundary G (R ∩ Ru)).card := by
        by_contra hle1
        have hmem : R ∩ Ru ∈ Fset := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hne_inter, lt_trans hinter_lt hRlt, by omega⟩
        have := hRmin (R ∩ Ru) hmem
        omega
      have hunion_bd : (outBoundary G (R ∪ Ru)).card = 0 := by
        have hsub := outBoundary_submod G R Ru
        omega
      have hunion_eq : R ∪ Ru = univ := by
        by_contra hne_u
        have hlt_u : (R ∪ Ru).card < Fintype.card V := by
          have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
          rwa [Finset.card_univ] at this
        refine hprop ⟨R ∪ Ru, hRne.mono Finset.subset_union_left, hlt_u, fun x hx => ?_⟩
        have hsub : outSet G x ⊆ (R ∪ Ru).filter (fun y => G.Adj x y) := by
          intro y hy
          have hxy := (Finset.mem_filter.mp hy).2
          by_cases hyU : y ∈ R ∪ Ru
          · exact Finset.mem_filter.mpr ⟨hyU, hxy⟩
          · exfalso
            have : y ∈ outBoundary G (R ∪ Ru) := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyU⟩, x, hx, hxy⟩
            have hpos := Finset.card_pos.mpr ⟨y, this⟩
            omega
        have := Finset.card_le_card hsub
        have hx' := hdeg x; rw [outdegree_eq_outSet_card] at hx'; omega
      have hwRu : w ∈ Ru := by
        have hwU : w ∈ R ∪ Ru := hunion_eq ▸ Finset.mem_univ w
        rcases Finset.mem_union.mp hwU with hR' | hRu'
        · exact ((Finset.mem_sdiff.mp hwNR).2 hR').elim
        · exact hRu'
      exact Finset.disjoint_left.mp hRuB hwRu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩)
    -- Therefore univ \ R is a proper nonempty closed subgraph with deg ≥ 2!
    have hcomp_ne : (univ \ R).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    have hcomp_lt : (univ \ R).card < Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have := Finset.card_pos.mpr hRne; omega
    refine hprop ⟨univ \ R, hcomp_ne, hcomp_lt, fun x hx => ?_⟩
    have hsub : outSet G x ⊆ (univ \ R).filter (fun y => G.Adj x y) := by
      intro y hy
      have hxy := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hxy⟩
      intro hyR
      exact hno_in y hyR x hx hxy
    have := Finset.card_le_card hsub
    have hx' := hdeg x; rw [outdegree_eq_outSet_card] at hx'; omega

/-! ### Stage 2A: Oriented Graph Counting, DAG Sinks, Path-Gluing, and `cycle_and_path_le1` -/

/-- Number of arcs from `A` to `B`. -/
private def crossEdges {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)

private lemma crossEdges_card_eq_sum_out {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (crossEdges G A B).card = ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card := by
  unfold crossEdges
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro ⟨x, y⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
  · intro ⟨x, y⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩

private lemma crossEdges_card_eq_sum_in {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (crossEdges G A B).card = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card := by
  unfold crossEdges
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
  · intro ⟨x, y⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
    exact ⟨h.1.2, h.1.1, h.2⟩
  · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.2 h.1
  · intro ⟨y, x⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.2.1, h.1⟩, h.2.2⟩, rfl⟩

private lemma oriented_cross_sum_le {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u) (A B : Finset V) :
    (crossEdges G A B).card + (crossEdges G B A).card ≤ A.card * B.card := by
  let E1 := crossEdges G A B
  let E2 := (A ×ˢ B).filter (fun p => G.Adj p.2 p.1)
  have hE2 : E2.card = (crossEdges G B A).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ h; simp only [E2, crossEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨y, x⟩ h; simp only [E2, crossEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨(x, y), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    exact hori x y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub : E1 ∪ E2 ⊆ A ×ˢ B := by
    intro p hp; rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, hE2] at hle
  exact hle

private lemma oriented_internal_sum_le {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u) (S : Finset V) :
    2 * (crossEdges G S S).card ≤ S.card * (S.card - 1) := by
  let E1 := crossEdges G S S
  let E2 := (S ×ˢ S).filter (fun p : V × V => G.Adj p.2 p.1)
  let Off := (S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2)
  have hE2 : E2.card = E1.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ h; simp only [E1, E2, crossEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨x, y⟩ h; simp only [E1, E2, crossEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨(y, x), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    exact hori x y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub : E1 ∪ E2 ⊆ Off := by
    intro ⟨x, y⟩ h; rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_filter.mp h1 with ⟨hp, hadj⟩
      exact Finset.mem_filter.mpr ⟨hp, fun heq => by change x = y at heq; subst heq; exact hloop x hadj⟩
    · rcases Finset.mem_filter.mp h2 with ⟨hp, hadj⟩
      exact Finset.mem_filter.mpr ⟨hp, fun heq => by change x = y at heq; subst heq; exact hloop x hadj⟩
  have hOff : Off.card + S.card = S.card * S.card := by
    let Diag := (S ×ˢ S).filter (fun p : V × V => p.1 = p.2)
    have hDiag : Diag.card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
      · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        exact Prod.ext heq ((Finset.mem_filter.mp h1).2.symm.trans (heq.trans (Finset.mem_filter.mp h2).2))
      · intro x hx; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : V × V => p.1 = p.2)
    rw [Finset.card_product] at hpart
    change Diag.card + Off.card = S.card * S.card at hpart
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hE2] at hle
  change 2 * E1.card ≤ S.card * (S.card - 1)
  cases hSc : S.card with
  | zero => rw [hSc] at hOff; omega
  | succ m =>
    rw [hSc] at hOff
    simp only [Nat.add_sub_cancel]
    nlinarith

private lemma oriented_indeg_add_outdeg_le {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u) (v : V) :
    (inSet G v).card + (outSet G v).card + 1 ≤ Fintype.card V := by
  have hd : Disjoint (inSet G v) (outSet G v) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hori u v (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub : inSet G v ∪ outSet G v ⊆ univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact hloop u (Finset.mem_filter.mp h1).2
    · exact hloop u (Finset.mem_filter.mp h2).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- If `G[S]` has no directed cycle and `u ∈ S`, then there is a simple path in `G[S]` from `u` to
a sink `w ∈ S` (no out-neighbor in `S`). -/
private lemma dag_path_to_sink {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    (S : Finset V) (hdag : ¬ ∃ (ℓ : ℕ) (c : Fin ℓ → {x : V // x ∈ S}), IsDirectedCycle (indDigraph G S) c)
    {u : V} (hu : u ∈ S) :
    ∃ (w : V) (p : List V) (hp : p ≠ []),
      w ∈ S ∧ (∀ z ∈ S, ¬ G.Adj w z) ∧ p.Nodup ∧ p.IsChain G.Adj ∧
      p.head hp = u ∧ p.getLast hp = w ∧ ∀ z ∈ p, z ∈ S := by
  classical
  let U : Finset V := S.filter (fun x => ReachIn G S u x)
  have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, reachIn_refl hu⟩
  have hU_sub_S : U ⊆ S := Finset.filter_subset _ _
  have : Nonempty {x : V // x ∈ U} := ⟨⟨u, huU⟩⟩
  have hex_sink : ∃ w ∈ U, ∀ z ∈ U, ¬ G.Adj w z := by
    by_contra hno
    push Not at hno
    have hdeg1 : ∀ x : {v : V // v ∈ U}, 1 ≤ outdegree (indDigraph G U) x := by
      intro x
      rw [indDigraph_outdegree]
      obtain ⟨z, hzU, hxz⟩ := hno x.1 x.2
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzU, hxz⟩⟩
    obtain ⟨ℓ, c, hc⟩ := exists_cycle_of_deg_ge1 (indDigraph G U) (fun x => hloop x.1) hdeg1
    refine hdag ⟨ℓ, fun i => ⟨(c i).1, hU_sub_S (c i).2⟩, ?_⟩
    obtain ⟨h2, hinj, hstep⟩ := hc
    exact ⟨h2, fun a b hab => hinj (Subtype.ext (by simpa using congrArg Subtype.val hab)), fun i => hstep i⟩
  obtain ⟨w, hwU, hwsinkU⟩ := hex_sink
  rcases Finset.mem_filter.mp hwU with ⟨hwS, hreach⟩
  have hwsinkS : ∀ z ∈ S, ¬ G.Adj w z := fun z hzS hwz =>
    hwsinkU z (Finset.mem_filter.mpr ⟨hzS, reachIn_step hreach hwz hzS⟩) hwz
  obtain ⟨p0, hp0, hch0, hh0, hl0, hsub0⟩ := hreach
  obtain ⟨p, hp, hnd, hch, hh, hl, hsub⟩ := shorten_walk p0 hp0 hch0
  exact ⟨w, p, hp, hwS, hwsinkS, hnd, hch, hh.trans hh0, hl.trans hl0, fun z hz => hsub0 z (hsub z hz)⟩

/-- Glue two vertex-disjoint simple paths with bridging arcs into a directed cycle. -/
private lemma isDirectedCycle_append_paths {V : Type} (G : Digraph V)
    (p q : List V) (hp : p ≠ []) (hq : q ≠ [])
    (hpnd : p.Nodup) (hqnd : q.Nodup)
    (hpch : p.IsChain G.Adj) (hqch : q.IsChain G.Adj)
    (hdisj : ∀ z, z ∈ p → z ∉ q)
    (h1 : G.Adj (p.getLast hp) (q.head hq))
    (h2 : G.Adj (q.getLast hq) (p.head hp)) :
    IsDirectedCycle G (fun i : Fin (p ++ q).length => (p ++ q)[i]) := by
  have hlen : 2 ≤ (p ++ q).length := by
    rw [List.length_append]
    have := List.length_pos_of_ne_nil hp
    have := List.length_pos_of_ne_nil hq
    omega
  have hnd : (p ++ q).Nodup :=
    List.nodup_append.mpr ⟨hpnd, hqnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hch : (p ++ q).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hpch, hqch, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_getLast_of_ne_nil hp] at ha
    rw [List.head?_eq_some_head hq] at hb
    rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm]
    exact h1
  have hwrap : G.Adj ((p ++ q).getLast (by intro h; simp [h] at hlen))
      ((p ++ q).head (by intro h; simp [h] at hlen)) := by
    rw [List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil p hq) hq, List.head_append_of_ne_nil hp]
    exact h2
  exact isDirectedCycle_of_list G (p ++ q) hlen hnd hch hwrap

/-- Helper: extract a cycle in `G[S]` as a list `L` of vertices in `S`. -/
private lemma list_cycle_of_ind_cycle {V : Type} {G : Digraph V} {S : Finset V}
    {ℓ : ℕ} (c : Fin ℓ → {x : V // x ∈ S}) (hc : IsDirectedCycle (indDigraph G S) c) :
    ∃ (L : List V), 2 ≤ L.length ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ z ∈ L, z ∈ S) ∧
      ∀ (hne : L ≠ []), G.Adj (L.getLast hne) (L.head hne) := by
  obtain ⟨h2, hinj, hstep⟩ := hc
  let L : List V := (List.finRange ℓ).map (fun i => (c i).1)
  have hlen : L.length = ℓ := by simp [L]
  refine ⟨L, by omega, ?_, ?_, ?_, ?_⟩
  · exact (List.nodup_finRange ℓ).map (Subtype.val_injective.comp hinj)
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [L, List.length_map, List.length_finRange] at hi
    simp only [L, List.getElem_map, List.getElem_finRange]
    have hrot : finRotate ℓ ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
      apply Fin.ext
      rw [finRotate_val h2]
      exact Nat.mod_eq_of_lt hi
    have hs := hstep ⟨i, by omega⟩
    rw [hrot] at hs
    exact hs
  · intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact (c i).2
  · intro hne
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    have hlast : L[L.length - 1]'(by rw [hlen]; omega) = (c ⟨ℓ - 1, by omega⟩).1 := by
      simp only [L, List.getElem_map, List.getElem_finRange]
      exact congrArg (fun idx => (c idx).1) (Fin.ext (by simp))
    have hfst : L[0]'(by rw [hlen]; omega) = (c ⟨0, by omega⟩).1 := by
      simp only [L, List.getElem_map, List.getElem_finRange]
      exact congrArg (fun idx => (c idx).1) (Fin.ext (by simp))
    rw [hlast, hfst]
    have hrot : finRotate ℓ ⟨ℓ - 1, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      rw [finRotate_val h2]
      have : ℓ - 1 + 1 = ℓ := by omega
      rw [this, Nat.mod_self]
    have hs := hstep ⟨ℓ - 1, by omega⟩
    rw [hrot] at hs
    exact hs

/-- Helper: given a cycle list `L` in `G[R]` with `y ∈ L`, `r ∈ L`, and `G.Adj r y`, if `L` has
minimum length among all cycles in `G[R]`, then every `w ∈ L` with `w ≠ y` reaches `r` inside
`R.erase y`. -/
private lemma shortest_cycle_reach_before_chord {V : Type} [DecidableEq V]
    (G : Digraph V) (R : Finset V) (L : List V)
    (hL2 : 2 ≤ L.length) (hLnd : L.Nodup) (hLch : L.IsChain G.Adj)
    (hLsub : ∀ z ∈ L, z ∈ R)
    (hLwrap : G.Adj (L.getLast (by intro h; simp [h] at hL2)) (L.head (by intro h; simp [h] at hL2)))
    (hmin : ∀ L' : List V, 2 ≤ L'.length → L'.Nodup → L'.IsChain G.Adj → (∀ z ∈ L', z ∈ R) →
      (∀ hne : L' ≠ [], G.Adj (L'.getLast hne) (L'.head hne)) → L.length ≤ L'.length)
    {r y : V} (hrL : r ∈ L) (hyL : y ∈ L) (hry : G.Adj r y) (hne_ry : r ≠ y) :
    ∀ w ∈ L, w ≠ y → ReachIn G (R.erase y) w r := by
  have hLne : L ≠ [] := by intro h; simp [h] at hL2
  -- Rotate L so that r is at index 0!
  obtain ⟨ir, hir, hLr⟩ := List.mem_iff_getElem.mp hrL
  let rot : List V := L.drop ir ++ L.take ir
  have hrot_len : rot.length = L.length := by
    simp only [rot, List.length_append, List.length_drop, List.length_take]; omega
  have hrot_ne : rot ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
  have hrot_mem : ∀ z, z ∈ rot ↔ z ∈ L := fun z => by
    simp only [rot, List.mem_append]
    constructor
    · rintro (h | h); exact List.mem_of_mem_drop h; exact List.mem_of_mem_take h
    · intro hz
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      by_cases hji : j < ir
      · right; rw [List.mem_iff_getElem]; refine ⟨j, by simp; omega, by simp⟩
      · left; rw [List.mem_iff_getElem]; refine ⟨j - ir, by simp; omega, by simp; congr 1; omega⟩
  have hrot_nd : rot.Nodup := by
    have hperm : rot.Perm L := by
      rw [show L = L.take ir ++ L.drop ir from (List.take_append_drop ir L).symm]
      exact List.perm_append_comm
    exact hperm.nodup_iff.mpr hLnd
  have hrot_get : ∀ (t : ℕ) (ht : t < rot.length),
      rot[t] = L[(ir + t) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro t ht
    have hdrop_len : (L.drop ir).length = L.length - ir := List.length_drop
    by_cases h1 : t < L.length - ir
    · simp only [rot, List.getElem_append_left (by omega : t < (L.drop ir).length), List.getElem_drop]
      congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
    · simp only [rot, List.getElem_append_right (by omega : (L.drop ir).length ≤ t), hdrop_len,
        List.getElem_take]
      congr 1
      have hmod : (ir + t) % L.length = t - (L.length - ir) := by
        have : ir + t = L.length + (t - (L.length - ir)) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact hmod.symm
  have hrot_adj : ∀ (t : ℕ) (ht : t < rot.length),
      G.Adj rot[t] (rot[(t + 1) % rot.length]'(Nat.mod_lt _ (by omega))) := by
    intro t ht
    rw [hrot_get t ht, hrot_get ((t + 1) % rot.length) (Nat.mod_lt _ (by omega))]
    set idx := (ir + t) % L.length with hidx_def
    have hidx_lt : idx < L.length := Nat.mod_lt _ (by omega)
    have hnext_eq : (ir + (t + 1) % rot.length) % L.length = (idx + 1) % L.length := by
      rw [hrot_len, hidx_def]
      calc (ir + (t + 1) % L.length) % L.length
          = (ir + (t + 1)) % L.length := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (ir + t + 1) % L.length := by rw [add_assoc]
        _ = ((ir + t) % L.length + 1) % L.length := by
            symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hnext : L[(ir + (t + 1) % rot.length) % L.length]'(Nat.mod_lt _ (by omega)) =
        L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
    rw [hnext]
    by_cases hlt : idx + 1 < L.length
    · have : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[idx + 1]'hlt := by
        congr 1; exact Nat.mod_eq_of_lt hlt
      rw [this]; exact (List.isChain_iff_getElem.mp hLch) idx hlt
    · have hlast : idx = L.length - 1 := by omega
      have h1 : L[idx]'hidx_lt = L.getLast hLne := by rw [List.getLast_eq_getElem]; congr 1
      have h2 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hLne := by
        rw [List.head_eq_getElem]; congr 1
        have : idx + 1 = L.length := by omega
        rw [this, Nat.mod_self]
      rw [h1, h2]; exact hLwrap
  have hrot_0 : rot[0]'(by omega) = r := by
    rw [hrot_get 0 (by omega)]
    have : (ir + 0) % L.length = ir := by rw [add_zero, Nat.mod_eq_of_lt hir]
    have h1 : L[(ir + 0) % L.length]'(Nat.mod_lt _ (by omega)) = L[ir]'hir := by congr 1
    rw [h1, hLr]
  -- Find position iy of y in rot; show iy = 1!
  obtain ⟨iy, hiy, hroty⟩ := List.mem_iff_getElem.mp ((hrot_mem y).mpr hyL)
  have hiy_pos : 0 < iy := by
    by_contra h0; have : iy = 0 := by omega
    subst this; exact hne_ry (hrot_0.symm.trans hroty)
  have hiy_eq1 : iy = 1 := by
    by_contra hne1
    have hiy_ge2 : 2 ≤ iy := by omega
    -- Shorter cycle: r :: rot.drop iy (length = 1 + rot.length - iy < L.length)!
    let L' : List V := r :: rot.drop iy
    have hL'_len : L'.length = 1 + (rot.length - iy) := by simp [L']; omega
    have hL'_lt : L'.length < L.length := by omega
    have hL'_2 : 2 ≤ L'.length := by omega
    have hL'_nd : L'.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hrot_nd.sublist (List.drop_sublist _ _)⟩
      intro hr_drop
      obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hr_drop
      simp only [List.length_drop] at ht
      have hrt' : rot[iy + t]'(by omega) = rot[0]'(by omega) := by
        simpa [List.getElem_drop, hrot_0] using hrt
      have := (List.Nodup.getElem_inj_iff hrot_nd).mp hrt'
      omega
    have hL'_ch : L'.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro t ht
      simp only [L', List.length_cons, List.length_drop] at ht
      cases t with
      | zero =>
        simp only [L', List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
        rw [hroty]; exact hry
      | succ s =>
        simp only [L', List.getElem_cons_succ, List.getElem_drop]
        have hs_lt : iy + s + 1 < rot.length := by omega
        have hstep := hrot_adj (iy + s) (by omega)
        have hmod : (iy + s + 1) % rot.length = iy + s + 1 := Nat.mod_eq_of_lt hs_lt
        have h2 : rot[(iy + s + 1) % rot.length]'(Nat.mod_lt _ (by omega)) = rot[iy + s + 1]'hs_lt := by
          congr 1
        rw [h2] at hstep
        simpa [add_assoc] using hstep
    have hL'_sub : ∀ z ∈ L', z ∈ R := fun z hz => by
      rcases List.mem_cons.mp hz with hzr | h2
      · exact hzr ▸ hLsub r hrL
      · exact hLsub z ((hrot_mem z).mp (List.mem_of_mem_drop h2))
    have hL'_wrap : ∀ hne : L' ≠ [], G.Adj (L'.getLast hne) (L'.head hne) := fun hne => by
      have hdrop_ne : rot.drop iy ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      simp only [L', List.getLast_cons hdrop_ne, List.head_cons]
      have hgl : (rot.drop iy).getLast hdrop_ne = rot[rot.length - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; simp only [List.getElem_drop, List.length_drop]; congr 1; omega
      rw [hgl, ← hrot_0]
      have hstep := hrot_adj (rot.length - 1) (by omega)
      have hmod : (rot.length - 1 + 1) % rot.length = 0 := by
        have : rot.length - 1 + 1 = rot.length := by omega
        rw [this, Nat.mod_self]
      have h2 : rot[(rot.length - 1 + 1) % rot.length]'(Nat.mod_lt _ (by omega)) = rot[0]'(by omega) := by
        congr 1
      rwa [h2] at hstep
    have := hmin L' hL'_2 hL'_nd hL'_ch hL'_sub hL'_wrap
    omega
  -- Now iy = 1, so y = rot[1]! Every w ∈ L with w ≠ y is rot[iw] with iw = 0 or iw ≥ 2!
  intro w hwL hwy
  obtain ⟨iw, hiw, hrotw⟩ := List.mem_iff_getElem.mp ((hrot_mem w).mpr hwL)
  by_cases hiw0 : iw = 0
  · subst hiw0
    have hwr : w = r := hrotw.symm.trans hrot_0
    subst hwr
    exact reachIn_refl (Finset.mem_erase.mpr ⟨hne_ry, hLsub w hwL⟩)
  · have hiw_ge2 : 2 ≤ iw := by
      by_contra hlt
      have hiw1 : iw = 1 := by omega
      have hsame : rot[iw]'hiw = rot[iy]'hiy := by congr 1; omega
      exact hwy (hrotw.symm.trans (hsame.trans hroty))
    -- Path is rot.drop iw ++ [r]!
    let p : List V := rot.drop iw ++ [r]
    have hp_ne : p ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hdrop_ne : rot.drop iw ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    refine ⟨p, hp_ne, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨?_, by simp, fun a ha b hb => ?_⟩
      · rw [List.isChain_iff_getElem]
        intro t ht
        simp only [List.length_drop] at ht
        simp only [List.getElem_drop]
        have hstep := hrot_adj (iw + t) (by omega)
        have hmod : (iw + t + 1) % rot.length = iw + t + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : rot[(iw + t + 1) % rot.length]'(Nat.mod_lt _ (by omega)) = rot[iw + t + 1]'(by omega) := by
          congr 1
        rw [h2] at hstep; simpa [add_assoc] using hstep
      · rw [List.getLast?_eq_getLast_of_ne_nil hdrop_ne] at ha
        rw [List.head?_cons] at hb
        rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm]
        have hgl : (rot.drop iw).getLast hdrop_ne = rot[rot.length - 1]'(by omega) := by
          rw [List.getLast_eq_getElem]; simp only [List.getElem_drop, List.length_drop]; congr 1; omega
        rw [hgl, ← hrot_0]
        have hstep := hrot_adj (rot.length - 1) (by omega)
        have hmod : (rot.length - 1 + 1) % rot.length = 0 := by
          have : rot.length - 1 + 1 = rot.length := by omega
          rw [this, Nat.mod_self]
        have h2 : rot[(rot.length - 1 + 1) % rot.length]'(Nat.mod_lt _ (by omega)) = rot[0]'(by omega) := by
          congr 1
        rwa [h2] at hstep
    · rw [List.head_append_of_ne_nil hdrop_ne, List.head_eq_getElem]
      simp only [List.getElem_drop, Nat.add_zero, hrotw]
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · obtain ⟨t, ht, hzt⟩ := List.mem_iff_getElem.mp h1
        simp only [List.length_drop] at ht
        have hzt' : rot[iw + t]'(by omega) = z := by simpa [List.getElem_drop] using hzt
        have hzy : z ≠ y := by
          rintro rfl
          have := (List.Nodup.getElem_inj_iff hrot_nd).mp (hzt'.trans hroty.symm)
          omega
        exact Finset.mem_erase.mpr ⟨hzy, hLsub z ((hrot_mem z).mp (List.mem_of_mem_drop h1))⟩
      · simp only [List.mem_singleton] at h2; subst h2
        exact Finset.mem_erase.mpr ⟨hne_ry, hLsub z hrL⟩

/-- Helper for `cycle_and_path_le1`: a shortest simple path from `r` to `Y` in `R` (`|R| ≤ 5`)
cannot have length `≥ 4`. -/
private lemma cycle_and_path_d45_false {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (R Y : Finset V) (hRle5 : R.card ≤ 5)
    (hdeg2 : ∀ x ∈ R \ Y, 2 ≤ (R.filter (fun w => G.Adj x w)).card)
    {r : V} (hrR : r ∈ R) (hr_notY : r ∉ Y) (hr_no_Y : ∀ z ∈ Y, ¬ G.Adj r z)
    (p : List V) (hp : p ≠ []) (hpnd : p.Nodup) (hpch : p.IsChain G.Adj)
    (hph : p.head hp = r) (hpl : p.getLast hp ∈ Y) (hpsub : ∀ z ∈ p, z ∈ R)
    (hd_min : ∀ (q : List V) (hq : q ≠ []),
      q.Nodup → q.IsChain G.Adj → q.head hq = r → q.getLast hq ∈ Y → (∀ z ∈ q, z ∈ R) →
      p.length ≤ q.length)
    (hplen4 : 4 ≤ p.length) : False := by
  have hplen_le5 : p.length ≤ 5 := by
    have hsub_fin : p.toFinset ⊆ R := fun z hz => hpsub z (List.mem_toFinset.mp hz)
    have := Finset.card_le_card hsub_fin
    rw [List.toFinset_card_of_nodup hpnd] at this; omega
  have hno_short : ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length),
      i + 2 ≤ j → ¬ G.Adj p[i] p[j] := by
    intro i j hi hj hij hadj
    let q := p.take (i + 1) ++ p.drop j
    have hq_len : q.length < p.length := by
      simp only [q, List.length_append, List.length_take, List.length_drop]; omega
    have hq_ne : q ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [q, List.length_append, List.length_take, List.length_drop, List.length_nil] at this; omega
    have hq_ch : q.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro t ht
      have h1len : (p.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      by_cases ht1 : t + 1 < i + 1
      · have e1 : q[t] = p[t]'(by omega) := by simp [q, List.getElem_append_left (by omega : t < (p.take (i + 1)).length)]
        have e2 : q[t + 1] = p[t + 1]'(by omega) := by simp [q, List.getElem_append_left (by omega : t + 1 < (p.take (i + 1)).length)]
        rw [e1, e2]; exact (List.isChain_iff_getElem.mp hpch) t (by omega)
      · by_cases ht2 : t = i
        · subst ht2
          have e1 : q[t] = p[t] := by simp [q, List.getElem_append_left (by omega : t < (p.take (t + 1)).length)]
          have e2 : q[t + 1] = p[j] := by
            simp only [q, List.getElem_append_right (by omega : (p.take (t + 1)).length ≤ t + 1),
              h1len, Nat.sub_self, List.getElem_drop, Nat.add_zero]
          rw [e1, e2]; exact hadj
        · have hj' : j + (t - (i + 1)) + 1 < p.length := by
            simp only [q, List.length_append, h1len, List.length_drop] at ht; omega
          have e1 : q[t] = p[j + (t - (i + 1))]'(by omega) := by
            simp only [q, List.getElem_append_right (by omega : (p.take (i + 1)).length ≤ t), h1len, List.getElem_drop]
          have e2 : q[t + 1] = p[j + (t - (i + 1)) + 1]'hj' := by
            simp only [q, List.getElem_append_right (by omega : (p.take (i + 1)).length ≤ t + 1), h1len, List.getElem_drop]
            congr 1; omega
          rw [e1, e2]; exact (List.isChain_iff_getElem.mp hpch) _ hj'
    have hq_head : q.head hq_ne = r := by
      rw [List.head_eq_getElem]
      have h0 : 0 < (p.take (i + 1)).length := by rw [List.length_take]; omega
      simp only [q, List.getElem_append_left h0, List.getElem_take]
      rw [← List.head_eq_getElem hp]; exact hph
    have hq_last : q.getLast hq_ne ∈ Y := by
      have hdrop_ne : p.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [List.getLast_append_of_ne_nil _ hdrop_ne]
      have : (p.drop j).getLast hdrop_ne = p.getLast hp := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [List.getElem_drop, List.length_drop]; congr 1; omega
      rw [this]; exact hpl
    have hq_sub : ∀ z ∈ q, z ∈ R := fun z hz => by
      rcases List.mem_append.mp hz with h1 | h2
      · exact hpsub z (List.mem_of_mem_take h1)
      · exact hpsub z (List.mem_of_mem_drop h2)
    obtain ⟨q', hq', hq'nd, hq'ch, hq'h, hq'l, hq'sub⟩ := shorten_walk q hq_ne hq_ch
    have hq'_len : q'.length ≤ q.length := by
      have hsub_fin : q'.toFinset ⊆ q.toFinset := fun z hz => List.mem_toFinset.mpr (hq'sub z (List.mem_toFinset.mp hz))
      calc q'.length = q'.toFinset.card := (List.toFinset_card_of_nodup hq'nd).symm
        _ ≤ q.toFinset.card := Finset.card_le_card hsub_fin
        _ ≤ q.length := List.toFinset_card_le q
    have := hd_min q' hq' hq'nd hq'ch (hq'h.trans hq_head) (hq'l ▸ hq_last) (fun z hz => hq_sub z (hq'sub z hz))
    omega
  by_cases hp4 : p.length = 4
  · set p0 := p[0]'(by omega)
    set p1 := p[1]'(by omega)
    set p2 := p[2]'(by omega)
    set p3 := p[3]'(by omega)
    have hp0_r : p0 = r := by rw [← hph, List.head_eq_getElem]
    have hp01 : G.Adj p0 p1 := (List.isChain_iff_getElem.mp hpch) 0 (by omega)
    have hp12 : G.Adj p1 p2 := (List.isChain_iff_getElem.mp hpch) 1 (by omega)
    have hp1_notY : p1 ∉ Y := fun h => hr_no_Y p1 h (hp0_r ▸ hp01)
    have hp3_Y : p3 ∈ Y := by
      have : p3 = p.getLast hp := by dsimp only [p3]; rw [List.getLast_eq_getElem]; congr 1; omega
      exact this ▸ hpl
    have h01 : p0 ≠ p1 := fun h => hloop p0 (h ▸ hp01)
    have h02 : p0 ≠ p2 := fun h => by have := (List.Nodup.getElem_inj_iff hpnd).mp h; omega
    have h03 : p0 ≠ p3 := fun h => by have := (List.Nodup.getElem_inj_iff hpnd).mp h; omega
    have h12 : p1 ≠ p2 := fun h => by have := (List.Nodup.getElem_inj_iff hpnd).mp h; omega
    have h13 : p1 ≠ p3 := fun h => by have := (List.Nodup.getElem_inj_iff hpnd).mp h; omega
    have h23 : p2 ≠ p3 := fun h => by have := (List.Nodup.getElem_inj_iff hpnd).mp h; omega
    have h0_no2 : ¬ G.Adj p0 p2 := hno_short 0 2 (by omega) (by omega) (by omega)
    have h0_no3 : ¬ G.Adj p0 p3 := hno_short 0 3 (by omega) (by omega) (by omega)
    have h1_no3 : ¬ G.Adj p1 p3 := hno_short 1 3 (by omega) (by omega) (by omega)
    let P4 : Finset V := {p0, p1, p2, p3}
    have hP4_sub : P4 ⊆ R := by
      intro z hz; simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz
      · exact hz ▸ hpsub _ (List.getElem_mem _)
      · exact hz ▸ hpsub _ (List.getElem_mem _)
      · exact hz ▸ hpsub _ (List.getElem_mem _)
      · exact hz ▸ hpsub _ (List.getElem_mem _)
    have hP4_card : P4.card = 4 := by simp [P4, h01, h02, h03, h12, h13, h23]
    have hR_ge4 : 4 ≤ R.card := hP4_card ▸ Finset.card_le_card hP4_sub
    by_cases hR4 : R.card = 4
    · have hReq : R = P4 := (Finset.eq_of_subset_of_card_le hP4_sub (by omega)).symm
      have h0_deg := hdeg2 p0 (Finset.mem_sdiff.mpr ⟨hpsub _ (List.getElem_mem _), hp0_r ▸ hr_notY⟩)
      have h0_sub : R.filter (fun w => G.Adj p0 w) ⊆ {p1} := by
        intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, h0w⟩
        rw [hReq] at hwR; simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with hw' | hw' | hw' | hw'
        · rw [hw'] at h0w; exact (hloop p0 h0w).elim
        · simp [hw']
        · rw [hw'] at h0w; exact (h0_no2 h0w).elim
        · rw [hw'] at h0w; exact (h0_no3 h0w).elim
      have := Finset.card_le_card h0_sub; simp at this; omega
    · have hR5 : R.card = 5 := by omega
      have hdiff1 : (R \ P4).card = 1 := by rw [Finset.card_sdiff_of_subset hP4_sub, hP4_card, hR5]
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdiff1
      rcases Finset.mem_sdiff.mp (hv_eq.symm ▸ Finset.mem_singleton_self v) with ⟨hvR, hv_notP4⟩
      have hR_eq5 : R = {p0, p1, p2, p3, v} := by
        ext z; constructor
        · intro hzR
          by_cases hzP : z ∈ P4
          · simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hzP
            simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · have : z ∈ R \ P4 := Finset.mem_sdiff.mpr ⟨hzR, hzP⟩
            rw [hv_eq, Finset.mem_singleton] at this; simp [this]
        · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz | hz
          · exact hz ▸ hpsub _ (List.getElem_mem _)
          · exact hz ▸ hpsub _ (List.getElem_mem _)
          · exact hz ▸ hpsub _ (List.getElem_mem _)
          · exact hz ▸ hpsub _ (List.getElem_mem _)
          · exact hz ▸ hvR
      have hv0 : p0 ≠ v := fun h => hv_notP4 (by rw [← h]; simp [P4])
      have hv1 : p1 ≠ v := fun h => hv_notP4 (by rw [← h]; simp [P4])
      have hv2 : p2 ≠ v := fun h => hv_notP4 (by rw [← h]; simp [P4])
      have hv3 : p3 ≠ v := fun h => hv_notP4 (by rw [← h]; simp [P4])
      have h0_deg := hdeg2 p0 (Finset.mem_sdiff.mpr ⟨hpsub _ (List.getElem_mem _), hp0_r ▸ hr_notY⟩)
      have h0_sub : R.filter (fun w => G.Adj p0 w) ⊆ {p1, v} := by
        intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, h0w⟩
        rw [hR_eq5] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with hw' | hw' | hw' | hw' | hw'
        · rw [hw'] at h0w; exact (hloop p0 h0w).elim
        · simp [hw']
        · rw [hw'] at h0w; exact (h0_no2 h0w).elim
        · rw [hw'] at h0w; exact (h0_no3 h0w).elim
        · simp [hw']
      have h0_eq : R.filter (fun w => G.Adj p0 w) = {p1, v} :=
        Finset.eq_of_subset_of_card_le h0_sub (by
          have h2 : ({p1, v} : Finset V).card = 2 := by simp [hv1]
          omega)
      have h0v : G.Adj p0 v := (Finset.mem_filter.mp (show v ∈ R.filter (fun w => G.Adj p0 w) by rw [h0_eq]; simp)).2
      have hv_notY : v ∉ Y := fun hvY => hr_no_Y v hvY (hp0_r ▸ h0v)
      have h1_deg := hdeg2 p1 (Finset.mem_sdiff.mpr ⟨hpsub _ (List.getElem_mem _), hp1_notY⟩)
      have h1_sub : R.filter (fun w => G.Adj p1 w) ⊆ {p2, v} := by
        intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, h1w⟩
        rw [hR_eq5] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with hw' | hw' | hw' | hw' | hw'
        · rw [hw'] at h1w; exact (hori p0 p1 hp01 h1w).elim
        · rw [hw'] at h1w; exact (hloop p1 h1w).elim
        · simp [hw']
        · rw [hw'] at h1w; exact (h1_no3 h1w).elim
        · simp [hw']
      have h1_eq : R.filter (fun w => G.Adj p1 w) = {p2, v} :=
        Finset.eq_of_subset_of_card_le h1_sub (by
          have h2 : ({p2, v} : Finset V).card = 2 := by simp [hv2]
          omega)
      have h1v : G.Adj p1 v := (Finset.mem_filter.mp (show v ∈ R.filter (fun w => G.Adj p1 w) by rw [h1_eq]; simp)).2
      have hv_no3 : ¬ G.Adj v p3 := fun hv3_adj => by
        have := hd_min [p0, v, p3] (List.cons_ne_nil _ _) (by simp [hv0, h03, hv3.symm])
          (by simp [h0v, hv3_adj]) hp0_r hp3_Y
          (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | hz | hz
            · exact hz ▸ hpsub _ (List.getElem_mem _)
            · exact hz ▸ hvR
            · exact hz ▸ hpsub _ (List.getElem_mem _))
        simp at this; omega
      have hv_deg := hdeg2 v (Finset.mem_sdiff.mpr ⟨hvR, hv_notY⟩)
      have hv_sub : R.filter (fun w => G.Adj v w) ⊆ {p2} := by
        intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hvw⟩
        rw [hR_eq5] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with hw' | hw' | hw' | hw' | hw'
        · rw [hw'] at hvw; exact (hori p0 v h0v hvw).elim
        · rw [hw'] at hvw; exact (hori p1 v h1v hvw).elim
        · simp [hw']
        · rw [hw'] at hvw; exact (hv_no3 hvw).elim
        · rw [hw'] at hvw; exact (hloop v hvw).elim
      have := Finset.card_le_card hv_sub; simp at this; omega
  · have hp5 : p.length = 5 := by omega
    have hP5_eq : p.toFinset = R :=
      Finset.eq_of_subset_of_card_le (fun z hz => hpsub z (List.mem_toFinset.mp hz))
        (by rw [List.toFinset_card_of_nodup hpnd]; omega)
    have hp0_r : p[0]'(by omega) = r := by rw [← hph, List.head_eq_getElem]
    have h0_deg := hdeg2 r (Finset.mem_sdiff.mpr ⟨hrR, hr_notY⟩)
    have h0_sub : R.filter (fun w => G.Adj r w) ⊆ {p[1]'(by omega)} := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hrw⟩
      have hwL : w ∈ p := List.mem_toFinset.mp (hP5_eq.symm ▸ hwR)
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwL
      by_cases hj0 : j = 0
      · subst hj0; rw [← hjw, hp0_r] at hrw; exact (hloop r hrw).elim
      · by_cases hj1 : j = 1
        · subst hj1; simp [← hjw]
        · exact (hno_short 0 j (by omega) hj (by omega) (by rw [hp0_r, hjw]; exact hrw)).elim
    have := Finset.card_le_card h0_sub; simp at this; omega

/-- Helper for `cycle_and_path_le1`: case `d = 3` (`r → a → y` shortest path to `Y` in `R`, `|R| ≤ 5`). -/
private lemma cycle_and_path_d3 {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (R Y : Finset V) (hYR : Y ⊆ R) (hRle5 : R.card ≤ 5)
    (hdeg1 : ∀ x ∈ R, 1 ≤ (R.filter (fun w => G.Adj x w)).card)
    (hdeg2 : ∀ x ∈ R \ Y, 2 ≤ (R.filter (fun w => G.Adj x w)).card)
    {r a y : V} (hrR : r ∈ R) (hr_notY : r ∉ Y) (hr_no_Y : ∀ z ∈ Y, ¬ G.Adj r z)
    (hpl : y ∈ Y) (haR : a ∈ R) (hra : G.Adj r a) (hay : G.Adj a y) :
    ∃ (L : List V) (hL2 : 2 ≤ L.length) (p : List V) (hp : p ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z ∈ L, z ∈ R) ∧
      G.Adj (L.getLast (by intro h; simp [h] at hL2)) (L.head (by intro h; simp [h] at hL2)) ∧
      p.Nodup ∧ p.IsChain G.Adj ∧ p.head hp = r ∧ p.getLast hp ∈ Y ∧ (∀ z ∈ p, z ∈ R) ∧
      ∀ a b, a ∈ L → a ∈ p → b ∈ L → b ∈ p → a = b := by
  classical
  have hyR : y ∈ R := hYR hpl
  have ha_notY : a ∉ Y := fun haY => hr_no_Y a haY hra
  have hne_ra : r ≠ a := fun h => hloop r (h ▸ hra)
  have hne_ry : r ≠ y := fun h => hr_notY (h ▸ hpl)
  have hne_ay : a ≠ y := fun h => ha_notY (h ▸ hpl)
  -- Since r ∈ R \ Y, outdeg_R(r) ≥ 2, so ∃ b ∈ R with b ≠ a and r → b
  have hr_deg2 := hdeg2 r (Finset.mem_sdiff.mpr ⟨hrR, hr_notY⟩)
  have hex_b : ∃ b ∈ R, b ≠ a ∧ G.Adj r b := by
    have hsub : R.filter (fun w => G.Adj r w) ⊆ insert a ((R.erase a).filter (fun w => G.Adj r w)) := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hrw⟩
      by_cases hwa : w = a
      · exact Finset.mem_insert.mpr (Or.inl hwa)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwa, hwR⟩, hrw⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((R.erase a).filter (fun w => G.Adj r w)).card)
    rcases Finset.mem_filter.mp hb with ⟨hbe, hrb⟩
    exact ⟨b, (Finset.mem_erase.mp hbe).2, (Finset.mem_erase.mp hbe).1, hrb⟩
  obtain ⟨b, hbR, hne_ba, hrb⟩ := hex_b
  have hb_notY : b ∉ Y := fun hbY => hr_no_Y b hbY hrb
  have hne_rb : r ≠ b := fun h => hloop r (h ▸ hrb)
  have hne_by : b ≠ y := fun h => hb_notY (h ▸ hpl)
  -- {r, a, b, y} ⊆ R has card 4; since |R| ≤ 5, R.card = 4 (impossible) or 5!
  let F4 : Finset V := {r, a, b, y}
  have hF4_sub : F4 ⊆ R := by
    intro z hz; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hF4_card : F4.card = 4 := by
    simp [F4, hne_ra, hne_rb, hne_ry, hne_ba.symm, hne_ay, hne_by]
  have hR_ge4 : 4 ≤ R.card := hF4_card ▸ Finset.card_le_card hF4_sub
  by_cases hR4 : R.card = 4
  · exfalso
    have hReq : R = F4 := (Finset.eq_of_subset_of_card_le hF4_sub (by omega)).symm
    have hb_deg := hdeg2 b (Finset.mem_sdiff.mpr ⟨hbR, hb_notY⟩)
    have hb_sub : R.filter (fun w => G.Adj b w) ⊆ {a, y} := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hbw⟩
      rw [hReq] at hwR; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with hw' | hw' | hw' | hw'
      · rw [hw'] at hbw; exact (hori r b hrb hbw).elim
      · simp [hw']
      · rw [hw'] at hbw; exact (hloop b hbw).elim
      · simp [hw']
    have hb_eq : R.filter (fun w => G.Adj b w) = {a, y} :=
      Finset.eq_of_subset_of_card_le hb_sub (by
        have : ({a, y} : Finset V).card = 2 := by simp [hne_ay]
        omega)
    have hba : G.Adj b a := (Finset.mem_filter.mp (show a ∈ R.filter (fun w => G.Adj b w) by rw [hb_eq]; simp)).2
    have ha_deg := hdeg2 a (Finset.mem_sdiff.mpr ⟨haR, ha_notY⟩)
    have ha_sub : R.filter (fun w => G.Adj a w) ⊆ {y} := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, haw⟩
      rw [hReq] at hwR; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with hw' | hw' | hw' | hw'
      · rw [hw'] at haw; exact (hori r a hra haw).elim
      · rw [hw'] at haw; exact (hloop a haw).elim
      · rw [hw'] at haw; exact (hori b a hba haw).elim
      · simp [hw']
    have := Finset.card_le_card ha_sub; simp at this; omega
  · -- R.card = 5: R = {r, a, b, y, c}
    have hR5 : R.card = 5 := by omega
    have hdiff1 : (R \ F4).card = 1 := by
      rw [Finset.card_sdiff_of_subset hF4_sub, hF4_card, hR5]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hc_mem : c ∈ R \ F4 := hc_eq.symm ▸ Finset.mem_singleton_self c
    rcases Finset.mem_sdiff.mp hc_mem with ⟨hcR, hc_notF4⟩
    have hne_rc : r ≠ c := fun h => hc_notF4 (h ▸ by simp [F4])
    have hne_ac : a ≠ c := fun h => hc_notF4 (h ▸ by simp [F4])
    have hne_bc : b ≠ c := fun h => hc_notF4 (h ▸ by simp [F4])
    have hne_yc : y ≠ c := fun h => hc_notF4 (h ▸ by simp [F4])
    have hR_eq5 : R = {r, a, b, y, c} := by
      ext z; constructor
      · intro hzR
        by_cases hzF : z ∈ F4
        · simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hzF
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hzF with rfl | rfl | rfl | rfl <;> tauto
        · have : z ∈ R \ F4 := Finset.mem_sdiff.mpr ⟨hzR, hzF⟩
          rw [hc_eq, Finset.mem_singleton] at this; subst this; simp
      · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    by_cases hcY : c ∈ Y
    · -- Subcase 2a: c ∈ Y, so Y = {y, c}. Pick u ∈ {a, b} with u → y, u → c!
      have hex_uv : ∃ u v : V, (u = a ∧ v = b ∨ u = b ∧ v = a) ∧
          G.Adj r u ∧ G.Adj r v ∧ G.Adj u y ∧ G.Adj u c ∧ u ∈ R ∧ v ∈ R ∧
          u ≠ r ∧ u ≠ y ∧ u ≠ c ∧ v ≠ r ∧ v ≠ y ∧ v ≠ c ∧ u ≠ v := by
        by_cases hab : G.Adj a b
        · have hba_no : ¬ G.Adj b a := hori a b hab
          have hb_deg := hdeg2 b (Finset.mem_sdiff.mpr ⟨hbR, hb_notY⟩)
          have hb_sub : R.filter (fun w => G.Adj b w) ⊆ {y, c} := by
            intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hbw⟩
            rw [hR_eq5] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
            rcases hwR with hw' | hw' | hw' | hw' | hw'
            · rw [hw'] at hbw; exact (hori r b hrb hbw).elim
            · rw [hw'] at hbw; exact (hba_no hbw).elim
            · rw [hw'] at hbw; exact (hloop b hbw).elim
            · simp [hw']
            · simp [hw']
          have hb_eq : R.filter (fun w => G.Adj b w) = {y, c} :=
            Finset.eq_of_subset_of_card_le hb_sub (by
              have : ({y, c} : Finset V).card = 2 := by simp [hne_yc]
              omega)
          have hby' : G.Adj b y := (Finset.mem_filter.mp (show y ∈ R.filter (fun w => G.Adj b w) by rw [hb_eq]; simp)).2
          have hbc' : G.Adj b c := (Finset.mem_filter.mp (show c ∈ R.filter (fun w => G.Adj b w) by rw [hb_eq]; simp)).2
          exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, hrb, hra, hby', hbc', hbR, haR,
            hne_rb.symm, hne_by, hne_bc, hne_ra.symm, hne_ay, hne_ac, hne_ba⟩
        · have ha_deg := hdeg2 a (Finset.mem_sdiff.mpr ⟨haR, ha_notY⟩)
          have ha_sub : R.filter (fun w => G.Adj a w) ⊆ {y, c} := by
            intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, haw⟩
            rw [hR_eq5] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
            rcases hwR with hw' | hw' | hw' | hw' | hw'
            · rw [hw'] at haw; exact (hori r a hra haw).elim
            · rw [hw'] at haw; exact (hloop a haw).elim
            · rw [hw'] at haw; exact (hab haw).elim
            · simp [hw']
            · simp [hw']
          have ha_eq : R.filter (fun w => G.Adj a w) = {y, c} :=
            Finset.eq_of_subset_of_card_le ha_sub (by
              have : ({y, c} : Finset V).card = 2 := by simp [hne_yc]
              omega)
          have hac' : G.Adj a c := (Finset.mem_filter.mp (show c ∈ R.filter (fun w => G.Adj a w) by rw [ha_eq]; simp)).2
          exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, hra, hrb, hay, hac', haR, hbR,
            hne_ra.symm, hne_ay, hne_ac, hne_rb.symm, hne_by, hne_bc, hne_ba.symm⟩
      obtain ⟨u, v, huv_eq, hru, hrv, huy, huc, huR, hvR, hne_ur, hne_uy, hne_uc,
        hne_vr, hne_vy, hne_vc, hne_uv⟩ := hex_uv
      have hv_notY : v ∉ Y := by rcases huv_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      -- Every vertex in R.erase u has outdeg_{R.erase u} ≥ 1!
      let Ru := R.erase u
      have hRu_eq : Ru = {r, v, y, c} := by
        ext z; simp only [Ru, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, hzR⟩
          rw [hR_eq5] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        · rintro (hz | hz | hz | hz)
          · exact ⟨hz ▸ hne_ur.symm, hz ▸ hrR⟩
          · exact ⟨hz ▸ hne_uv.symm, hz ▸ hvR⟩
          · exact ⟨hz ▸ hne_uy.symm, hz ▸ hyR⟩
          · exact ⟨hz ▸ hne_uc.symm, hz ▸ hcR⟩
      have hRu_deg1 : ∀ x : {w : V // w ∈ Ru}, 1 ≤ outdegree (indDigraph G Ru) x := by
        intro ⟨x, hx⟩
        rw [indDigraph_outdegree]
        change 1 ≤ (Ru.filter (fun w => G.Adj x w)).card
        have hx' := hx; rw [hRu_eq] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with hx' | hx' | hx' | hx'
        · rw [hx']
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨by rw [hRu_eq]; simp, hrv⟩⟩
        · rw [hx']
          have hvdeg := hdeg2 v (Finset.mem_sdiff.mpr ⟨hvR, hv_notY⟩)
          have hsub : R.filter (fun w => G.Adj v w) ⊆ insert u (Ru.filter (fun w => G.Adj v w)) := by
            intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hvw⟩
            by_cases hwu : w = u
            · exact Finset.mem_insert.mpr (Or.inl hwu)
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hwu, hwR⟩, hvw⟩)
          have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
        · rw [hx']
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hdeg1 y hyR))
          rcases Finset.mem_filter.mp hw with ⟨hwR, hyw⟩
          have hwu : w ≠ u := fun h => hori u y huy (h ▸ hyw)
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwR⟩, hyw⟩⟩
        · rw [hx']
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hdeg1 c hcR))
          rcases Finset.mem_filter.mp hw with ⟨hwR, hcw⟩
          have hwu : w ≠ u := fun h => hori u c huc (h ▸ hcw)
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwR⟩, hcw⟩⟩
      have : Nonempty {w : V // w ∈ Ru} := ⟨⟨r, Finset.mem_erase.mpr ⟨hne_ur.symm, hrR⟩⟩⟩
      obtain ⟨ℓ, cyc, hcyc⟩ := exists_cycle_of_deg_ge1 (indDigraph G Ru) (fun x => hloop x.1) hRu_deg1
      obtain ⟨L, hL2, hLnd, hLch, hLsubRu, hLwrap⟩ := list_cycle_of_ind_cycle cyc hcyc
      have hLsubR : ∀ z ∈ L, z ∈ R := fun z hz => (Finset.mem_erase.mp (hLsubRu z hz)).2
      have hu_notL : u ∉ L := fun huL => (Finset.mem_erase.mp (hLsubRu u huL)).1 rfl
      by_cases hy_notL : y ∉ L
      · refine ⟨L, hL2, [r, u, y], List.cons_ne_nil _ _, hLnd, hLch, hLsubR, hLwrap _,
          by simp [hne_ur.symm, hne_ry, hne_uy], by simp [hru, huy], rfl, hpl,
          fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
        intro x1 x2 hx1L hx1p hx2L hx2p
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1p hx2p
        rcases hx1p with rfl | rfl | rfl
        · rcases hx2p with rfl | rfl | rfl; rfl; exact (hu_notL hx2L).elim; exact (hy_notL hx2L).elim
        · exact (hu_notL hx1L).elim
        · exact (hy_notL hx1L).elim
      · push Not at hy_notL
        by_cases hc_notL : c ∉ L
        · refine ⟨L, hL2, [r, u, c], List.cons_ne_nil _ _, hLnd, hLch, hLsubR, hLwrap _,
            by simp [hne_ur.symm, hne_rc, hne_uc], by simp [hru, huc], rfl, hcY,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
          intro x1 x2 hx1L hx1p hx2L hx2p
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1p hx2p
          rcases hx1p with rfl | rfl | rfl
          · rcases hx2p with rfl | rfl | rfl; rfl; exact (hu_notL hx2L).elim; exact (hc_notL hx2L).elim
          · exact (hu_notL hx1L).elim
          · exact (hc_notL hx1L).elim
        · push Not at hc_notL
          by_cases hr_notL : r ∉ L
          · refine ⟨L, hL2, [r, u, y], List.cons_ne_nil _ _, hLnd, hLch, hLsubR, hLwrap _,
              by simp [hne_ur.symm, hne_ry, hne_uy], by simp [hru, huy], rfl, hpl,
              fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
            intro x1 x2 hx1L hx1p hx2L hx2p
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1p hx2p
            rcases hx1p with rfl | rfl | rfl
            · exact (hr_notL hx1L).elim
            · exact (hu_notL hx1L).elim
            · rcases hx2p with rfl | rfl | rfl
              · exact (hr_notL hx2L).elim
              · exact (hu_notL hx2L).elim
              · rfl
          · push Not at hr_notL
            -- r, y, c ∈ L ⊆ {r, v, y, c}. Look at predecessor of r in L: must be y or c!
            -- Since v ∉ Y and v ↛ r, v beats at least one of {y, c}; L is a 4-cycle on {r, v, y, c}!
            have hv_succ : (G.Adj v y ∧ G.Adj c r) ∨ (G.Adj v c ∧ G.Adj y r) := by
              -- Check successor of v in L (first show v ∈ L, since successor of r in L is v!)
              obtain ⟨ir, hir, hLr⟩ := List.mem_iff_getElem.mp hr_notL
              have hvL : v ∈ L := by
                by_cases hlast : ir + 1 < L.length
                · have hst := (List.isChain_iff_getElem.mp hLch) ir hlast
                  rw [hLr] at hst
                  have hmem := hLsubRu _ (List.getElem_mem hlast)
                  rw [hRu_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with heq | heq | heq | heq
                  · exact (hloop r (heq ▸ hst)).elim
                  · exact heq ▸ List.getElem_mem hlast
                  · exact (hr_no_Y y hpl (heq ▸ hst)).elim
                  · exact (hr_no_Y c hcY (heq ▸ hst)).elim
                · have hLne' : L ≠ [] := by intro h; simp [h] at hL2
                  have hgl := hLwrap hLne'
                  have hir_last : ir = L.length - 1 := by omega
                  have h1 : L.getLast hLne' = L[ir]'hir := by
                    rw [List.getLast_eq_getElem]; congr 1; omega
                  rw [h1, hLr] at hgl
                  have hmem := hLsubRu _ (List.head_mem hLne')
                  rw [hRu_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with heq | heq | heq | heq
                  · exact (hloop r (heq ▸ hgl)).elim
                  · exact heq ▸ List.head_mem hLne'
                  · exact (hr_no_Y y hpl (heq ▸ hgl)).elim
                  · exact (hr_no_Y c hcY (heq ▸ hgl)).elim
              -- L has all 4 distinct elements r, v, y, c, so L.length = 4 and every vertex has unique succ/pred!
              -- Let x_v be the successor of v in L and x_r be the predecessor of r in L.
              -- Since r → v in L and L.length = 4, x_v ≠ r and x_v ≠ x_r (else 3-cycle {r, v, x_v} misses the 4th vertex!).
              have hLlen4 : L.length = 4 := by
                have hsub_fin : L.toFinset ⊆ Ru := fun z hz => hLsubRu z (List.mem_toFinset.mp hz)
                have hle : L.length ≤ 4 := by
                  have h1 := Finset.card_le_card hsub_fin
                  rw [List.toFinset_card_of_nodup hLnd, hRu_eq] at h1
                  have hRu4 : ({r, v, y, c} : Finset V).card = 4 := by
                    simp [hne_vr.symm, hne_ry, hne_rc, hne_vy, hne_vc, hne_yc]
                  omega
                have hge : 4 ≤ L.length := by
                  have hsup : Ru ⊆ L.toFinset := by
                    intro z hz; rw [hRu_eq] at hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [List.mem_toFinset]
                    rcases hz with rfl | rfl | rfl | rfl <;> assumption
                  have h1 := Finset.card_le_card hsup
                  rw [List.toFinset_card_of_nodup hLnd, hRu_eq] at h1
                  have hRu4 : ({r, v, y, c} : Finset V).card = 4 := by
                    simp [hne_vr.symm, hne_ry, hne_rc, hne_vy, hne_vc, hne_yc]
                  omega
                omega
              -- Successor function on indices mod 4
              have hLadj : ∀ (i : ℕ) (hi : i < 4),
                  G.Adj (L[i]'(by omega)) (L[(i + 1) % 4]'(by omega)) := by
                intro i hi
                by_cases hlt : i + 1 < 4
                · have hm : (i + 1) % 4 = i + 1 := Nat.mod_eq_of_lt hlt
                  have : L[(i + 1) % 4]'(by omega) = L[i + 1]'(by omega) := by congr 1
                  rw [this]; exact (List.isChain_iff_getElem.mp hLch) i (by omega)
                · have hi3 : i = 3 := by omega
                  have h1 : L[i]'(by omega) = L.getLast (by intro h; simp [h] at hL2) := by
                    rw [List.getLast_eq_getElem]; congr 1; omega
                  have h2 : L[(i + 1) % 4]'(by omega) = L.head (by intro h; simp [h] at hL2) := by
                    rw [List.head_eq_getElem]; congr 1; omega
                  rw [h1, h2]; exact hLwrap _
              -- Let r = L[ir]. Then L[(ir + 1) % 4] = v!
              have hnext_v : L[(ir + 1) % 4]'(by omega) = v := by
                have hst := hLadj ir (by omega)
                have hLr' : L[ir]'(by omega) = r := hLr
                rw [hLr'] at hst
                have hmem := hLsubRu _ (List.getElem_mem (by omega : (ir + 1) % 4 < L.length))
                rw [hRu_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with heq | heq | heq | heq
                · rw [heq] at hst; exact (hloop r hst).elim
                · exact heq
                · rw [heq] at hst; exact (hr_no_Y y hpl hst).elim
                · rw [heq] at hst; exact (hr_no_Y c hcY hst).elim
              -- L[(ir + 2) % 4] and L[(ir + 3) % 4] are {y, c} in some order!
              have h2_mem := hLsubRu _ (List.getElem_mem (by omega : (ir + 2) % 4 < L.length))
              have h3_mem := hLsubRu _ (List.getElem_mem (by omega : (ir + 3) % 4 < L.length))
              rw [hRu_eq] at h2_mem h3_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at h2_mem h3_mem
              have h2_ne_r : L[(ir + 2) % 4]'(by omega) ≠ r := fun heq => by
                have := (List.Nodup.getElem_inj_iff hLnd).mp (heq.trans hLr.symm); omega
              have h2_ne_v : L[(ir + 2) % 4]'(by omega) ≠ v := fun heq => by
                have := (List.Nodup.getElem_inj_iff hLnd).mp (heq.trans hnext_v.symm); omega
              have h3_ne_r : L[(ir + 3) % 4]'(by omega) ≠ r := fun heq => by
                have := (List.Nodup.getElem_inj_iff hLnd).mp (heq.trans hLr.symm); omega
              have h3_ne_v : L[(ir + 3) % 4]'(by omega) ≠ v := fun heq => by
                have := (List.Nodup.getElem_inj_iff hLnd).mp (heq.trans hnext_v.symm); omega
              have h2_ne_3 : L[(ir + 2) % 4]'(by omega) ≠ L[(ir + 3) % 4]'(by omega) := fun heq => by
                have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
              have hadj_v2 : G.Adj v (L[(ir + 2) % 4]'(by omega)) := by
                have hst := hLadj ((ir + 1) % 4) (by omega)
                rw [hnext_v] at hst
                have hmod : ((ir + 1) % 4 + 1) % 4 = (ir + 2) % 4 := by omega
                have heq : L[((ir + 1) % 4 + 1) % 4]'(by omega) = L[(ir + 2) % 4]'(by omega) := by congr 1
                rwa [heq] at hst
              have hadj_3r : G.Adj (L[(ir + 3) % 4]'(by omega)) r := by
                have hst := hLadj ((ir + 3) % 4) (by omega)
                have heq : L[((ir + 3) % 4 + 1) % 4]'(by omega) = L[ir]'hir := by congr 1; omega
                rw [heq, hLr] at hst; exact hst
              rcases h2_mem with h2 | h2 | h2 | h2
              · exact (h2_ne_r h2).elim
              · exact (h2_ne_v h2).elim
              · rcases h3_mem with h3 | h3 | h3 | h3
                · exact (h3_ne_r h3).elim
                · exact (h3_ne_v h3).elim
                · exact (h2_ne_3 (h2.trans h3.symm)).elim
                · exact Or.inl ⟨h2 ▸ hadj_v2, h3 ▸ hadj_3r⟩
              · rcases h3_mem with h3 | h3 | h3 | h3
                · exact (h3_ne_r h3).elim
                · exact (h3_ne_v h3).elim
                · exact Or.inr ⟨h2 ▸ hadj_v2, h3 ▸ hadj_3r⟩
                · exact (h2_ne_3 (h2.trans h3.symm)).elim
            rcases hv_succ with ⟨hvy, hcr⟩ | ⟨hvc, hyr⟩
            · -- Cycle [r, u, c], path [r, v, y] meeting only at {r}!
              refine ⟨[r, u, c], by simp, [r, v, y], List.cons_ne_nil _ _,
                by simp [hne_ur.symm, hne_rc, hne_uc], by simp [hru, huc],
                fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption,
                by simpa using hcr,
                by simp [hne_vr.symm, hne_ry, hne_vy], by simp [hrv, hvy], rfl, hpl,
                fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
              intro x1 x2 hx1L hx1p hx2L hx2p
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1L hx1p hx2L hx2p
              rcases hx1L with rfl | rfl | rfl
              · rcases hx2L with rfl | rfl | rfl
                · rfl
                · rcases hx2p with h | h | h; exact h.symm; exact (hne_uv h).elim; exact (hne_uy h).elim
                · rcases hx2p with h | h | h; exact h.symm; exact (hne_vc h.symm).elim; exact (hne_yc h.symm).elim
              · rcases hx1p with h | h | h
                · exact (hne_ur h).elim
                · exact (hne_uv h).elim
                · exact (hne_uy h).elim
              · rcases hx1p with h | h | h
                · exact (hne_rc h.symm).elim
                · exact (hne_vc h.symm).elim
                · exact (hne_yc h.symm).elim
            · -- Cycle [r, u, y], path [r, v, c] meeting only at {r}!
              refine ⟨[r, u, y], by simp, [r, v, c], List.cons_ne_nil _ _,
                by simp [hne_ur.symm, hne_ry, hne_uy], by simp [hru, huy],
                fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption,
                by simpa using hyr,
                by simp [hne_vr.symm, hne_rc, hne_vc], by simp [hrv, hvc], rfl, hcY,
                fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
              intro x1 x2 hx1L hx1p hx2L hx2p
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1L hx1p hx2L hx2p
              rcases hx1L with rfl | rfl | rfl
              · rcases hx2L with rfl | rfl | rfl
                · rfl
                · rcases hx2p with h | h | h; exact h.symm; exact (hne_uv h).elim; exact (hne_uc h).elim
                · rcases hx2p with h | h | h; exact h.symm; exact (hne_vy h.symm).elim; exact (hne_yc h).elim
              · rcases hx1p with h | h | h
                · exact (hne_ur h).elim
                · exact (hne_uv h).elim
                · exact (hne_uc h).elim
              · rcases hx1p with h | h | h
                · exact (hne_ry h.symm).elim
                · exact (hne_vy h.symm).elim
                · exact (hne_yc h).elim
    · -- Subcase 2b: c ∉ Y, so Y = {y} and W = R.erase y = {r, a, b, c} has δ^+(W) ≥ 1!
      let W := R.erase y
      have hW_eq : W = {r, a, b, c} := by
        ext z; simp only [W, Finset.mem_erase, hR_eq5, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzy, hz⟩; rcases hz with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact (hzy rfl).elim
          · simp
        · intro hz; rcases hz with rfl | rfl | rfl | rfl
          · exact ⟨hne_ry, by simp⟩
          · exact ⟨hne_ay, by simp⟩
          · exact ⟨hne_by, by simp⟩
          · exact ⟨hne_yc.symm, by simp⟩
      have hW_deg1 : ∀ x : {w : V // w ∈ W}, 1 ≤ outdegree (indDigraph G W) x := by
        intro ⟨x, hx⟩
        rw [indDigraph_outdegree]
        change 1 ≤ (W.filter (fun w => G.Adj x w)).card
        have hx_notY : x ∉ Y := by
          have hx' := hx; rw [hW_eq] at hx'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl | rfl | rfl <;> assumption
        have hxdeg := hdeg2 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx).2, hx_notY⟩)
        have hsub : R.filter (fun w => G.Adj x w) ⊆ insert y (W.filter (fun w => G.Adj x w)) := by
          intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hxw⟩
          by_cases hwy : w = y
          · exact Finset.mem_insert.mpr (Or.inl hwy)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwy, hwR⟩, hxw⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
      -- Take shortest cycle L in W!
      have hex_Wcyc : ∃ m : ℕ, ∃ (L : List V) (hL2 : 2 ≤ L.length), L.length = m ∧
          L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z ∈ L, z ∈ W) ∧
          G.Adj (L.getLast (by intro h; simp [h] at hL2)) (L.head (by intro h; simp [h] at hL2)) := by
        have : Nonempty {w : V // w ∈ W} := ⟨⟨r, Finset.mem_erase.mpr ⟨hne_ry, hrR⟩⟩⟩
        obtain ⟨ℓ, cyc, hcyc⟩ := exists_cycle_of_deg_ge1 (indDigraph G W) (fun x => hloop x.1) hW_deg1
        obtain ⟨L, hL2, hLnd, hLch, hLsub, hLwrap⟩ := list_cycle_of_ind_cycle cyc hcyc
        exact ⟨L.length, L, hL2, rfl, hLnd, hLch, hLsub, hLwrap _⟩
      obtain ⟨L, hL2, hLlen, hLnd, hLch, hLsubW, hLwrap⟩ := Nat.find_spec hex_Wcyc
      have hLmin : ∀ L' : List V, 2 ≤ L'.length → L'.Nodup → L'.IsChain G.Adj → (∀ z ∈ L', z ∈ W) →
          (∀ hne : L' ≠ [], G.Adj (L'.getLast hne) (L'.head hne)) → L.length ≤ L'.length := by
        intro L' h2' hnd' hch' hsub' hwrap'
        rw [hLlen]; exact Nat.find_min' hex_Wcyc ⟨L', h2', rfl, hnd', hch', hsub', hwrap' _⟩
      have hLsubR : ∀ z ∈ L, z ∈ R := fun z hz => (Finset.mem_erase.mp (hLsubW z hz)).2
      have hy_notL : y ∉ L := fun hyL => (Finset.mem_erase.mp (hLsubW y hyL)).1 rfl
      by_cases hrL : r ∈ L
      · -- Show L.length = 3! (Length 2 impossible by oriented; length 4 has a chord from r!)
        have hLlen_le4 : L.length ≤ 4 := by
          have h1 := Finset.card_le_card (fun z hz => hLsubW z (List.mem_toFinset.mp hz) : L.toFinset ⊆ W)
          rw [List.toFinset_card_of_nodup hLnd, hW_eq] at h1
          have hW4 : ({r, a, b, c} : Finset V).card = 4 := by
            simp [hne_ra, hne_rb, hne_rc, hne_ba.symm, hne_ac, hne_bc]
          omega
        have hLlen_ge3 : 3 ≤ L.length := by
          by_contra hlt
          have h2' : L.length = 2 := by omega
          cases L with
          | nil => simp at h2'
          | cons u0 tl =>
            cases tl with
            | nil => simp at h2'
            | cons u1 tl2 =>
              cases tl2 with
              | cons _ _ => simp at h2'
              | nil =>
                exact hori u0 u1 (List.isChain_cons_cons.mp hLch).1 (by simpa using hLwrap)
        have hLlen3 : L.length = 3 := by
          by_contra hne3
          have hL4 : L.length = 4 := by omega
          -- Rotate or just find index ir of r in L (length 4): L[(ir+3)%4] → r,
          -- and r beats ≥ 2 vertices of {a, b, c}, so r beats L[(ir+2)%4] giving 3-cycle!
          obtain ⟨ir, hir, hLr⟩ := List.mem_iff_getElem.mp hrL
          have hLadj : ∀ (i : ℕ) (hi : i < 4),
              G.Adj (L[i]'(by omega)) (L[(i + 1) % 4]'(by omega)) := by
            intro i hi
            by_cases hlt : i + 1 < 4
            · have : L[(i + 1) % 4]'(by omega) = L[i + 1]'(by omega) := by
                congr 1; exact Nat.mod_eq_of_lt hlt
              rw [this]; exact (List.isChain_iff_getElem.mp hLch) i (by omega)
            · have hi3 : i = 3 := by omega
              have h1 : L[i]'(by omega) = L.getLast (by intro h; simp [h] at hL2) := by
                rw [List.getLast_eq_getElem]; congr 1; omega
              have h2 : L[(i + 1) % 4]'(by omega) = L.head (by intro h; simp [h] at hL2) := by
                rw [List.head_eq_getElem]; congr 1; omega
              rw [h1, h2]; exact hLwrap
          set x1 := L[(ir + 1) % 4]'(by omega)
          set x2 := L[(ir + 2) % 4]'(by omega)
          set x3 := L[(ir + 3) % 4]'(by omega)
          have hx3r : G.Adj x3 r := by
            have hst := hLadj ((ir + 3) % 4) (by omega)
            have heq : L[((ir + 3) % 4 + 1) % 4]'(by omega) = L[ir]'hir := by congr 1; omega
            rw [heq, hLr] at hst; exact hst
          have hx23 : G.Adj x2 x3 := by
            have hst := hLadj ((ir + 2) % 4) (by omega)
            have heq : L[((ir + 2) % 4 + 1) % 4]'(by omega) = x3 := by congr 1; omega
            rwa [heq] at hst
          have hrx2 : G.Adj r x2 := by
            -- r beats both a and b; neither can be x3 (since x3 → r), nor r, so one of {a, b} is x2!
            have hLset : ∀ z ∈ W, z = r ∨ z = x1 ∨ z = x2 ∨ z = x3 := by
              intro z hzW
              have hsub : L.toFinset ⊆ W := fun u hu => hLsubW u (List.mem_toFinset.mp hu)
              have hW4 : W.card = 4 := by
                rw [hW_eq]; simp [hne_ra, hne_rb, hne_rc, hne_ba.symm, hne_ac, hne_bc]
              have hLeq : L.toFinset = W :=
                Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hLnd]; omega)
              have hzL : z ∈ L := List.mem_toFinset.mp (hLeq.symm ▸ hzW)
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzL
              have hcas : j = ir ∨ j = (ir + 1) % 4 ∨ j = (ir + 2) % 4 ∨ j = (ir + 3) % 4 := by omega
              rcases hcas with rfl | h1 | h2 | h3
              · exact Or.inl hLr
              · exact Or.inr (Or.inl (by congr 1))
              · exact Or.inr (Or.inr (Or.inl (by congr 1)))
              · exact Or.inr (Or.inr (Or.inr (by congr 1)))
            rcases hLset a (by rw [hW_eq]; simp) with h | h | h | h
            · exact (hne_ra h.symm).elim
            · rcases hLset b (by rw [hW_eq]; simp) with hb' | hb' | hb' | hb'
              · exact (hne_rb hb'.symm).elim
              · exact (hne_ba (hb'.trans h.symm)).elim
              · exact hb' ▸ hrb
              · exact (hori r b hrb (hb' ▸ hx3r)).elim
            · exact h ▸ hra
            · exact (hori r a hra (h ▸ hx3r)).elim
          have hne_rx2 : r ≠ x2 := fun h => hloop r (h ▸ hrx2)
          have hne_rx3 : r ≠ x3 := fun h => hloop r (h ▸ hx3r)
          have hne_x23 : x2 ≠ x3 := fun h => hloop x2 (h ▸ hx23)
          have h3le := hLmin [r, x2, x3] (by simp) (by simp [hne_rx2, hne_rx3, hne_x23])
            (by simp [hrx2, hx23])
            (fun z hz => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with hz | hz | hz
              · exact hz ▸ hLsubW r hrL
              · exact hz ▸ hLsubW _ (List.getElem_mem _)
              · exact hz ▸ hLsubW _ (List.getElem_mem _))
            (fun _ => by simpa using hx3r)
          simp at h3le; omega
        -- Now L.length = 3, r ∈ L ⊆ {r, a, b, c}!
        by_cases haL : a ∉ L
        · -- a ∉ L: use p = [r, a, y], meets L only at {r}!
          refine ⟨L, hL2, [r, a, y], List.cons_ne_nil _ _, hLnd, hLch, hLsubR, hLwrap,
            by simp [hne_ra, hne_ry, hne_ay], by simp [hra, hay], rfl, hpl,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
          intro x1 x2 hx1L hx1p hx2L hx2p
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1p hx2p
          rcases hx1p with rfl | rfl | rfl
          · rcases hx2p with rfl | rfl | rfl; rfl; exact (haL hx2L).elim; exact (hy_notL hx2L).elim
          · exact (haL hx1L).elim
          · exact (hy_notL hx1L).elim
        · push Not at haL
          -- r, a ∈ L and L.length = 3; can b ∈ L? No! Because r → a, r → b means r has indeg 0 in {r, a, b}!
          have hb_notL : b ∉ L := by
            intro hbL
            have hLsub3 : ∀ z ∈ L, z = r ∨ z = a ∨ z = b := by
              intro z hz
              have hsub : ({r, a, b} : Finset V) ⊆ L.toFinset := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rw [List.mem_toFinset]; rcases hu with rfl | rfl | rfl <;> assumption
              have h3eq : ({r, a, b} : Finset V) = L.toFinset :=
                Finset.eq_of_subset_of_card_le hsub (by
                  rw [List.toFinset_card_of_nodup hLnd, hLlen3]
                  simp [hne_ra, hne_rb, hne_ba.symm])
              have : z ∈ ({r, a, b} : Finset V) := h3eq.symm ▸ List.mem_toFinset.mpr hz
              simpa [Finset.mem_insert, Finset.mem_singleton] using this
            -- Predecessor of r in L must be a or b, contradicting r → a, r → b!
            obtain ⟨ir, hir, hLr⟩ := List.mem_iff_getElem.mp hrL
            by_cases hir0 : ir = 0
            · subst hir0
              have hgl := hLwrap
              rw [List.head_eq_getElem, hLr] at hgl
              rcases hLsub3 _ (List.getLast_mem _) with h | h | h
              · exact hloop r (h ▸ hgl)
              · exact hori r a hra (h ▸ hgl)
              · exact hori r b hrb (h ▸ hgl)
            · have hst := (List.isChain_iff_getElem.mp hLch) (ir - 1) (by omega)
              have hnext : L[ir - 1 + 1]'(by omega) = L[ir]'hir := by congr 1; omega
              rw [hnext, hLr] at hst
              rcases hLsub3 _ (List.getElem_mem (by omega : ir - 1 < L.length)) with h | h | h
              · rw [h] at hst; exact hloop r hst
              · rw [h] at hst; exact hori r a hra hst
              · rw [h] at hst; exact hori r b hrb hst
          by_cases hby : G.Adj b y
          · -- b → y: use p = [r, b, y], meets L only at {r}!
            refine ⟨L, hL2, [r, b, y], List.cons_ne_nil _ _, hLnd, hLch, hLsubR, hLwrap,
              by simp [hne_rb, hne_ry, hne_by], by simp [hrb, hby], rfl, hpl,
              fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
            intro x1 x2 hx1L hx1p hx2L hx2p
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1p hx2p
            rcases hx1p with rfl | rfl | rfl
            · rcases hx2p with rfl | rfl | rfl; rfl; exact (hb_notL hx2L).elim; exact (hy_notL hx2L).elim
            · exact (hb_notL hx1L).elim
            · exact (hy_notL hx1L).elim
          · -- ¬(b → y): b beats a and c! And c → r (since L is on {r, a, c})!
            -- So L' = [r, b, c] and p = [r, a, y] meet only at {r}!
            have hb_deg := hdeg2 b (Finset.mem_sdiff.mpr ⟨hbR, hb_notY⟩)
            have hb_sub : R.filter (fun w => G.Adj b w) ⊆ {a, c} := by
              intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hbw⟩
              rw [hR_eq5] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
              rcases hwR with hw' | hw' | hw' | hw' | hw'
              · rw [hw'] at hbw; exact (hori r b hrb hbw).elim
              · simp [hw']
              · rw [hw'] at hbw; exact (hloop b hbw).elim
              · rw [hw'] at hbw; exact (hby hbw).elim
              · simp [hw']
            have hb_eq : R.filter (fun w => G.Adj b w) = {a, c} :=
              Finset.eq_of_subset_of_card_le hb_sub (by
                have : ({a, c} : Finset V).card = 2 := by simp [hne_ac]
                omega)
            have hbc : G.Adj b c := (Finset.mem_filter.mp (show c ∈ R.filter (fun w => G.Adj b w) by rw [hb_eq]; simp)).2
            have hcr : G.Adj c r := by
              have hLsub3 : ∀ z ∈ L, z = r ∨ z = a ∨ z = c := fun z hz => by
                have hzW := hLsubW z hz; rw [hW_eq] at hzW
                simp only [Finset.mem_insert, Finset.mem_singleton] at hzW
                rcases hzW with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact (hb_notL hz).elim
                · exact Or.inr (Or.inr rfl)
              obtain ⟨ir, hir, hLr⟩ := List.mem_iff_getElem.mp hrL
              by_cases hir0 : ir = 0
              · subst hir0
                have hgl := hLwrap; rw [List.head_eq_getElem, hLr] at hgl
                rcases hLsub3 _ (List.getLast_mem _) with h | h | h
                · exact (hloop r (h ▸ hgl)).elim
                · exact (hori r a hra (h ▸ hgl)).elim
                · exact h ▸ hgl
              · have hst := (List.isChain_iff_getElem.mp hLch) (ir - 1) (by omega)
                have hnext : L[ir - 1 + 1]'(by omega) = L[ir]'hir := by congr 1; omega
                rw [hnext, hLr] at hst
                rcases hLsub3 _ (List.getElem_mem (by omega : ir - 1 < L.length)) with h | h | h
                · rw [h] at hst; exact (hloop r hst).elim
                · rw [h] at hst; exact (hori r a hra hst).elim
                · rw [h] at hst; exact hst
            refine ⟨[r, b, c], by simp, [r, a, y], List.cons_ne_nil _ _,
              by simp [hne_rb, hne_rc, hne_bc], by simp [hrb, hbc],
              fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption,
              by simpa using hcr,
              by simp [hne_ra, hne_ry, hne_ay], by simp [hra, hay], rfl, hpl,
              fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
            intro x1 x2 hx1L hx1p hx2L hx2p
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1L hx1p hx2L hx2p
            rcases hx1L with rfl | rfl | rfl
            · rcases hx2L with rfl | rfl | rfl
              · rfl
              · rcases hx2p with h | h | h; exact h.symm; exact (hne_ba h).elim; exact (hne_by h).elim
              · rcases hx2p with h | h | h; exact h.symm; exact (hne_ac h.symm).elim; exact (hne_yc h.symm).elim
            · rcases hx1p with h | h | h
              · exact (hne_rb h.symm).elim
              · exact (hne_ba h).elim
              · exact (hne_by h).elim
            · rcases hx1p with h | h | h
              · exact (hne_rc h.symm).elim
              · exact (hne_ac h.symm).elim
              · exact (hne_yc h.symm).elim
      · -- r ∉ L: use p = [r, a, y], meets L only at {a}!
        refine ⟨L, hL2, [r, a, y], List.cons_ne_nil _ _, hLnd, hLch, hLsubR, hLwrap,
          by simp [hne_ra, hne_ry, hne_ay], by simp [hra, hay], rfl, hpl,
          fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
        intro x1 x2 hx1L hx1p hx2L hx2p
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1p hx2p
        rcases hx1p with rfl | rfl | rfl
        · exact (hrL hx1L).elim
        · rcases hx2p with rfl | rfl | rfl
          · exact (hrL hx2L).elim
          · rfl
          · exact (hy_notL hx2L).elim
        · exact (hy_notL hx1L).elim

/-- Core lemma for small cuts (`|R| ≤ 5`): in an oriented graph on `R` (`|R| ≤ 5`) with `δ^+(R) ≥ 1`,
`Y ⊆ R` nonempty, `outdeg_R(u) ≥ 2` for all `u ∈ R \ Y`, and `r ∈ R` reaching `Y` in `R`, there exist
a directed cycle `L ⊆ R` and a simple path `p` from `r` to `Y` in `R` meeting `L` in at most 1 vertex. -/
private lemma cycle_and_path_le1 {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (R Y : Finset V) (hYR : Y ⊆ R) (hRle5 : R.card ≤ 5)
    (hdeg1 : ∀ x ∈ R, 1 ≤ (R.filter (fun w => G.Adj x w)).card)
    (hdeg2 : ∀ x ∈ R \ Y, 2 ≤ (R.filter (fun w => G.Adj x w)).card)
    {r : V} (hrR : r ∈ R) (hreach : ∃ y ∈ Y, ReachIn G R r y) :
    ∃ (L : List V) (hL2 : 2 ≤ L.length) (p : List V) (hp : p ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z ∈ L, z ∈ R) ∧
      G.Adj (L.getLast (by intro h; simp [h] at hL2)) (L.head (by intro h; simp [h] at hL2)) ∧
      p.Nodup ∧ p.IsChain G.Adj ∧ p.head hp = r ∧ p.getLast hp ∈ Y ∧ (∀ z ∈ p, z ∈ R) ∧
      ∀ a b, a ∈ L → a ∈ p → b ∈ L → b ∈ p → a = b := by
  classical
  -- Choose a shortest simple path p from r to Y in R
  have hex_path : ∃ n : ℕ, ∃ (p : List V) (hp : p ≠ []),
      p.length = n ∧ p.Nodup ∧ p.IsChain G.Adj ∧ p.head hp = r ∧ p.getLast hp ∈ Y ∧ ∀ z ∈ p, z ∈ R := by
    obtain ⟨y, hyY, p0, hp0, hch0, hh0, hl0, hsub0⟩ := hreach
    obtain ⟨p, hp, hnd, hch, hh, hl, hsub⟩ := shorten_walk p0 hp0 hch0
    exact ⟨p.length, p, hp, rfl, hnd, hch, hh.trans hh0, (hl.trans hl0) ▸ hyY, fun z hz => hsub0 z (hsub z hz)⟩
  set d := Nat.find hex_path with hd_def
  obtain ⟨p, hp, hplen, hpnd, hpch, hph, hpl, hpsub⟩ := Nat.find_spec hex_path
  rw [← hd_def] at hplen
  have hd_min : ∀ (q : List V) (hq : q ≠ []),
      q.Nodup → q.IsChain G.Adj → q.head hq = r → q.getLast hq ∈ Y → (∀ z ∈ q, z ∈ R) →
      d ≤ q.length := fun q hq hnd hch hh hl hsub =>
    Nat.find_min' hex_path ⟨q, hq, rfl, hnd, hch, hh, hl, hsub⟩
  have hplen_pos : 1 ≤ d := by rw [← hplen]; exact List.length_pos_of_ne_nil hp
  have hplen_le5 : d ≤ 5 := by
    have hcard : p.length ≤ R.card := by
      have hsub_fin : p.toFinset ⊆ R := fun z hz => hpsub z (List.mem_toFinset.mp hz)
      have := Finset.card_le_card hsub_fin
      rwa [List.toFinset_card_of_nodup hpnd] at this
    omega
  -- Helper: any cycle in R exists
  have hRne : R.Nonempty := ⟨r, hrR⟩
  have h_exists_cyc : ∃ (L : List V) (hL2 : 2 ≤ L.length), L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ z ∈ L, z ∈ R) ∧ G.Adj (L.getLast (by intro h; simp [h] at hL2)) (L.head (by intro h; simp [h] at hL2)) := by
    have : Nonempty {x : V // x ∈ R} := ⟨⟨r, hrR⟩⟩
    obtain ⟨ℓ, c, hc⟩ := exists_cycle_of_deg_ge1 (indDigraph G R) (fun x => hloop x.1)
      (fun x => by rw [indDigraph_outdegree]; exact hdeg1 x.1 x.2)
    obtain ⟨L, hL2, hLnd, hLch, hLsub, hLwrap⟩ := list_cycle_of_ind_cycle c hc
    exact ⟨L, hL2, hLnd, hLch, hLsub, hLwrap _⟩
  -- Case split on d = 1, 2, 3, ≥ 4
  by_cases hd1 : d = 1
  · -- r ∈ Y: use p = [r] and any cycle L in R
    obtain ⟨L, hL2, hLnd, hLch, hLsub, hLwrap⟩ := h_exists_cyc
    have hrY : r ∈ Y := by
      cases p with
      | nil => exact (hp rfl).elim
      | cons x tl =>
        cases tl with
        | nil => simp only [List.head_cons] at hph; simp only [List.getLast_singleton] at hpl; exact hph ▸ hpl
        | cons _ _ => simp at hplen; omega
    refine ⟨L, hL2, [r], List.cons_ne_nil _ _, hLnd, hLch, hLsub, hLwrap, by simp, by simp, rfl, hrY,
      fun z hz => by simp only [List.mem_singleton] at hz; exact hz ▸ hrR, ?_⟩
    intro a b _ hap _ hbp
    simp only [List.mem_singleton] at hap hbp
    exact hap.trans hbp.symm
  · have hr_notY : r ∉ Y := fun hrY => by
      have := hd_min [r] (List.cons_ne_nil _ _) (by simp) (by simp) rfl hrY
        (fun z hz => by simp only [List.mem_singleton] at hz; exact hz ▸ hrR)
      simp at this; omega
    by_cases hd2 : d = 2
    · -- d = 2: p = [r, y] with r → y, y ∈ Y
      cases p with
      | nil => exact (hp rfl).elim
      | cons x0 tl =>
        cases tl with
        | nil => simp at hplen; omega
        | cons y tl2 =>
          cases tl2 with
          | cons _ _ => simp at hplen; omega
          | nil =>
            simp only [List.head_cons] at hph
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton] at hpl
            subst x0
            have hry : G.Adj r y := (List.isChain_cons_cons.mp hpch).1
            have hyR : y ∈ R := hYR hpl
            have hne_ry : r ≠ y := fun h => hloop r (h ▸ hry)
            let R' := R.erase y
            by_cases hcyc' : ∃ (ℓ : ℕ) (c : Fin ℓ → {x : V // x ∈ R'}), IsDirectedCycle (indDigraph G R') c
            · obtain ⟨ℓ, c, hc⟩ := hcyc'
              obtain ⟨L, hL2, hLnd, hLch, hLsub, hLwrap⟩ := list_cycle_of_ind_cycle c hc
              refine ⟨L, hL2, [r, y], List.cons_ne_nil _ _, hLnd, hLch,
                fun z hz => (Finset.mem_erase.mp (hLsub z hz)).2, hLwrap _,
                by simp [hne_ry], by simp [hry], rfl, hpl,
                fun z hz => by rcases List.mem_cons.mp hz with rfl | hz; exact hrR; simp at hz; exact hz ▸ hyR, ?_⟩
              intro a b haL hap hbL hbp
              have hay : a ≠ y := (Finset.mem_erase.mp (hLsub a haL)).1
              have hby : b ≠ y := (Finset.mem_erase.mp (hLsub b hbL)).1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hap hbp
              rcases hap with rfl | rfl
              · rcases hbp with rfl | rfl; rfl; exact (hby rfl).elim
              · exact (hay rfl).elim
            · -- R' = R.erase y is a DAG! Take shortest cycle L in R.
              have hex_clen : ∃ m : ℕ, ∃ (L : List V) (hL2 : 2 ≤ L.length), L.length = m ∧
                  L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z ∈ L, z ∈ R) ∧
                  G.Adj (L.getLast (by intro h; simp [h] at hL2)) (L.head (by intro h; simp [h] at hL2)) := by
                obtain ⟨L, hL2, hLnd, hLch, hLsub, hLwrap⟩ := h_exists_cyc
                exact ⟨L.length, L, hL2, rfl, hLnd, hLch, hLsub, hLwrap⟩
              obtain ⟨L, hL2, hLlen, hLnd, hLch, hLsub, hLwrap⟩ := Nat.find_spec hex_clen
              have hLmin : ∀ L' : List V, 2 ≤ L'.length → L'.Nodup → L'.IsChain G.Adj → (∀ z ∈ L', z ∈ R) →
                  (∀ hne : L' ≠ [], G.Adj (L'.getLast hne) (L'.head hne)) → L.length ≤ L'.length := by
                intro L' h2' hnd' hch' hsub' hwrap'
                rw [hLlen]
                exact Nat.find_min' hex_clen ⟨L', h2', rfl, hnd', hch', hsub', hwrap' _⟩
              have hyL : y ∈ L := by
                by_contra hy_notL
                refine hcyc' ⟨L.length, fun i => ⟨L[i], Finset.mem_erase.mpr
                  ⟨fun heq => hy_notL (heq ▸ List.getElem_mem _), hLsub _ (List.getElem_mem _)⟩⟩, ?_⟩
                obtain ⟨h2', hinj', hstep'⟩ := isDirectedCycle_of_list G L hL2 hLnd hLch hLwrap
                exact ⟨h2', fun i j hij => hinj' (congrArg Subtype.val hij), fun i => hstep' i⟩
              by_cases hrL : r ∈ L
              · -- Every w ∈ L \ {y} reaches r inside R'!
                have hreach_r := shortest_cycle_reach_before_chord G R L hL2 hLnd hLch hLsub hLwrap hLmin
                  hrL hyL hry hne_ry
                -- Since r ∈ R \ Y, outdeg_R(r) ≥ 2, so ∃ x ∈ R', G.Adj r x!
                have hr_deg2 := hdeg2 r (Finset.mem_sdiff.mpr ⟨hrR, hr_notY⟩)
                have hex_x : ∃ x ∈ R', G.Adj r x := by
                  have hsub : R.filter (fun w => G.Adj r w) ⊆ insert y (R'.filter (fun w => G.Adj r w)) := by
                    intro w hw
                    rcases Finset.mem_filter.mp hw with ⟨hwR, hrw⟩
                    by_cases hwy : w = y
                    · exact Finset.mem_insert.mpr (Or.inl hwy)
                    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                        ⟨Finset.mem_erase.mpr ⟨hwy, hwR⟩, hrw⟩)
                  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
                  have hpos : 0 < (R'.filter (fun w => G.Adj r w)).card := by omega
                  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
                  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
                obtain ⟨x, hxR', hrx⟩ := hex_x
                obtain ⟨z, q, hq, hzR', hzsink, hqnd, hqch, hqh, hql, hqsub⟩ :=
                  dag_path_to_sink G hloop R' hcyc' hxR'
                have hzY : z ∈ Y := by
                  by_contra hz_notY
                  have hzdeg := hdeg2 z (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hzR').2, hz_notY⟩)
                  have hsub : R.filter (fun w => G.Adj z w) ⊆ {y} := by
                    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hzw⟩
                    by_cases hwy : w = y
                    · exact Finset.mem_singleton.mpr hwy
                    · exact (hzsink w (Finset.mem_erase.mpr ⟨hwy, hwR⟩) hzw).elim
                  have := Finset.card_le_card hsub; simp at this; omega
                -- No vertex of q can reach r in R' (else cycle in DAG R'!)
                have hq_no_reach_r : ∀ w ∈ q, ¬ ReachIn G R' w r := by
                  intro w hwq hwr
                  -- Walk r → x →_q w →_{hwr} r inside R'!
                  obtain ⟨idx, hidx, hqw⟩ := List.mem_iff_getElem.mp hwq
                  obtain ⟨s, hs, hsch, hsh, hsl, hssub⟩ := hwr
                  -- Build walk: q.take (idx + 1) ++ s.tail is a walk from x to r in R', closed by r → x!
                  -- Even simpler: build a walk w_all = r :: (q.take (idx + 1) ++ s.tail) from r to r!
                  -- Or just show U_cyc = {v ∈ R' | ReachIn G R' r v ∧ ReachIn G R' v r} has δ^+ ≥ 1!
                  let qpre := q.take (idx + 1)
                  have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq
                  have hqpre_ne : qpre ≠ [] := by
                    intro h; have := congrArg List.length h
                    simp only [qpre, List.length_take, List.length_nil] at this; omega
                  have hreach_rx : ReachIn G R' r x :=
                    reachIn_step (reachIn_refl (Finset.mem_erase.mpr ⟨hne_ry, hrR⟩)) hrx hxR'
                  have hreach_rw : ReachIn G R' r w := by
                    refine ⟨r :: qpre, List.cons_ne_nil _ _, ?_, rfl, ?_, ?_⟩
                    · cases hqp : qpre with
                      | nil => exact (hqpre_ne hqp).elim
                      | cons u0 utl =>
                        rw [List.isChain_cons_cons]
                        refine ⟨?_, by rw [← hqp]; exact hqch.take (idx + 1)⟩
                        have hu0 : u0 = x := by
                          have : qpre.head hqpre_ne = q.head hq := by
                            rw [List.head_eq_getElem, List.head_eq_getElem]; simp [qpre]
                          simp only [hqp, List.head_cons] at this
                          exact this.trans hqh
                        exact hu0 ▸ hrx
                    · rw [List.getLast_cons hqpre_ne, List.getLast_eq_getElem]
                      simp only [qpre, List.getElem_take, List.length_take]
                      have : min (idx + 1) q.length - 1 = idx := by omega
                      have heq : q[min (idx + 1) q.length - 1]'(by omega) = q[idx] := by congr 1
                      exact heq.trans hqw
                    · intro v hv
                      rcases List.mem_cons.mp hv with rfl | hv2
                      · exact Finset.mem_erase.mpr ⟨hne_ry, hrR⟩
                      · exact hqsub v (List.mem_of_mem_take hv2)
                  -- Now qpre is nonempty walk from x to w in R', and s is walk from w to r in R', r → x!
                  -- Take shortest walk from x to r in R' via shorten_walk on (qpre ++ s.tail)!
                  have hreach_xr : ReachIn G R' x r := by
                    cases hs_eq : s with
                    | nil => exact (hs hs_eq).elim
                    | cons s0 stl =>
                      have hs0 : s0 = w := by simp only [hs_eq, List.head_cons] at hsh; exact hsh
                      refine ⟨qpre ++ stl, List.append_ne_nil_of_left_ne_nil hqpre_ne _, ?_, ?_, ?_, ?_⟩
                      · rw [List.isChain_append]
                        have hsch' : (s0 :: stl).IsChain G.Adj := hs_eq ▸ hsch
                        refine ⟨hqch.take (idx + 1), hsch'.tail, fun a ha b hb => ?_⟩
                        rw [List.getLast?_eq_getLast_of_ne_nil hqpre_ne] at ha
                        have ha' : a = w := by
                          rw [(Option.some.inj ha).symm, List.getLast_eq_getElem]
                          simp only [qpre, List.getElem_take, List.length_take]
                          have : min (idx + 1) q.length - 1 = idx := by omega
                          have heq : q[min (idx + 1) q.length - 1]'(by omega) = q[idx] := by congr 1
                          exact heq.trans hqw
                        cases stl with
                        | nil => simp at hb
                        | cons s1 stl' =>
                          rw [List.head?_cons] at hb
                          rw [ha', ← hs0, (Option.some.inj hb).symm]
                          exact (List.isChain_cons_cons.mp hsch').1
                      · rw [List.head_append_of_ne_nil hqpre_ne, List.head_eq_getElem]
                        simpa [qpre, List.head_eq_getElem] using hqh
                      · cases stl with
                        | nil =>
                          simp only [List.append_nil]
                          have hwr_eq : w = r := by
                            simp only [hs_eq, List.getLast_singleton] at hsl; exact hs0.symm.trans hsl
                          rw [List.getLast_eq_getElem]
                          simp only [qpre, List.getElem_take, List.length_take]
                          have : min (idx + 1) q.length - 1 = idx := by omega
                          have heq : q[min (idx + 1) q.length - 1]'(by omega) = q[idx] := by congr 1
                          exact (heq.trans hqw).trans hwr_eq
                        | cons s1 stl' =>
                          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                          simp only [hs_eq, List.getLast_cons (List.cons_ne_nil _ _)] at hsl; exact hsl
                      · intro v hv
                        rcases List.mem_append.mp hv with hv1 | hv2
                        · exact hqsub v (List.mem_of_mem_take hv1)
                        · exact hssub v (by rw [hs_eq]; exact List.mem_cons_of_mem _ hv2)
                  obtain ⟨t0, ht0, htch0, hth0, htl0, htsub0⟩ := hreach_xr
                  obtain ⟨t, ht, htnd, htch, hth, htl, htsub⟩ := shorten_walk t0 ht0 htch0
                  have ht_len2 : 2 ≤ t.length := by
                    cases t with
                    | nil => exact (ht rfl).elim
                    | cons a tl =>
                      cases tl with
                      | nil =>
                        simp only [List.head_cons] at hth
                        simp only [List.getLast_singleton] at htl
                        have hxr : x = r := hth0.symm.trans (hth.symm.trans (htl.trans htl0))
                        exact (hloop r (hxr ▸ hrx)).elim
                      | cons _ _ => simp
                  have htwrap : G.Adj (t.getLast ht) (t.head ht) := by
                    rw [htl, htl0, hth, hth0]; exact hrx
                  refine hcyc' ⟨t.length, fun i => ⟨t[i], htsub0 _ (htsub _ (List.getElem_mem _))⟩, ?_⟩
                  obtain ⟨h2', hinj', hstep'⟩ := isDirectedCycle_of_list G t ht_len2 htnd htch htwrap
                  exact ⟨h2', fun i j hij => hinj' (congrArg Subtype.val hij), fun i => hstep' i⟩
                have hr_notq : r ∉ q := fun hrq =>
                  hq_no_reach_r r hrq (reachIn_refl (Finset.mem_erase.mpr ⟨hne_ry, hrR⟩))
                have hq_disj_L : ∀ w ∈ q, w ∉ L := fun w hwq hwL =>
                  hq_no_reach_r w hwq (hreach_r w hwL (Finset.mem_erase.mp (hqsub w hwq)).1)
                refine ⟨L, hL2, r :: q, List.cons_ne_nil _ _, hLnd, hLch, hLsub, hLwrap,
                  List.nodup_cons.mpr ⟨hr_notq, hqnd⟩, ?_, rfl,
                  by rw [List.getLast_cons hq, hql]; exact hzY,
                  fun v hv => by
                    rcases List.mem_cons.mp hv with rfl | hv2
                    · exact hrR
                    · exact (Finset.mem_erase.mp (hqsub v hv2)).2, ?_⟩
                · cases hq_eq : q with
                  | nil => exact (hq hq_eq).elim
                  | cons u0 utl =>
                    rw [List.isChain_cons_cons]
                    refine ⟨?_, hq_eq ▸ hqch⟩
                    simp only [hq_eq, List.head_cons] at hqh; exact hqh ▸ hrx
                · intro a b haL hap hbL hbp
                  rcases List.mem_cons.mp hap with rfl | haq
                  · rcases List.mem_cons.mp hbp with rfl | hbq
                    · rfl
                    · exact (hq_disj_L b hbq hbL).elim
                  · exact (hq_disj_L a haq haL).elim
              · -- r ∉ L: use p = [r, y], meets L only at y!
                refine ⟨L, hL2, [r, y], List.cons_ne_nil _ _, hLnd, hLch, hLsub, hLwrap,
                  by simp [hne_ry], by simp [hry], rfl, hpl,
                  fun z hz => by rcases List.mem_cons.mp hz with rfl | hz; exact hrR; simp at hz; exact hz ▸ hyR, ?_⟩
                intro a b haL hap hbL hbp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hap hbp
                rcases hap with rfl | rfl
                · exact (hrL haL).elim
                · rcases hbp with rfl | rfl
                  · exact (hrL hbL).elim
                  · rfl
    · -- d ≥ 3: r has NO arc to any vertex of Y!
      have hr_no_Y : ∀ z ∈ Y, ¬ G.Adj r z := fun z hzY hrz => by
        have hne : r ≠ z := fun h => hr_notY (h ▸ hzY)
        have := hd_min [r, z] (List.cons_ne_nil _ _) (by simp [hne]) (by simp [hrz]) rfl hzY
          (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hrR; simp at hw; exact hw ▸ hYR hzY)
        simp at this; omega
      by_cases hd3 : d = 3
      · -- d = 3: p = [r, a, y] with r → a → y, a ∈ R \ Y, y ∈ Y
        cases p with
        | nil => exact (hp rfl).elim
        | cons x0 tl =>
          cases tl with
          | nil => simp at hplen; omega
          | cons a tl2 =>
            cases tl2 with
            | nil => simp at hplen; omega
            | cons y tl3 =>
              cases tl3 with
              | cons _ _ => simp at hplen; omega
              | nil =>
                simp only [List.head_cons] at hph
                simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton] at hpl
                subst x0
                exact cycle_and_path_d3 G hloop hori R Y hYR hRle5 hdeg1 hdeg2 hrR hr_notY hr_no_Y
                  hpl (hpsub a (by simp)) (List.isChain_cons_cons.mp hpch).1
                  (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hpch).2).1
      · -- d ≥ 4: impossible for |R| ≤ 5!
        exact (cycle_and_path_d45_false G hloop hori R Y hRle5 hdeg2 hrR hr_notY hr_no_Y
          p hp hpnd hpch hph hpl hpsub (fun q hq hnd hch hh hl hsub => by rw [hplen]; exact hd_min q hq hnd hch hh hl hsub)
          (by omega)).elim

/-! ### Stage 2B: Complete Proof of Case `k = 4` (`n ∈ {9, 10}`, Oriented) -/

private lemma arith_k4_triples {a1 a2 b1 b2 : ℕ}
    (ha : 3 ≤ a1 + a2) (hb : 4 ≤ b1 + b2) (hb1 : b1 ≤ 3) (hb2 : b2 ≤ 3)
    (h1 : b1 ≤ a1 + 1) (h2 : b2 ≤ a2 + 1) :
    6 ≤ a1 * b1 + a2 * b2 := by
  interval_cases b1 <;> interval_cases b2 <;> omega

private lemma arith_3x3 {n11 n12 n13 n21 n22 n23 n31 n32 n33 : ℕ}
    (htot : 7 ≤ (n11 + (n12 + n13)) + ((n21 + (n22 + n23)) + (n31 + (n32 + n33))))
    (p1 : n11 + n22 + n33 ≤ 2)
    (p2 : n12 + n23 + n31 ≤ 2)
    (p3 : n13 + n21 + n32 ≤ 2) : False := by
  omega

/-- A 3×3 bipartite graph with at least 7 edges (at most 2 missing edges) has a perfect matching. -/
private lemma matching_3x3_of_ge7 {V : Type} [DecidableEq V] (rel : V → V → Prop) [DecidableRel rel]
    {a1 a2 a3 b1 b2 b3 : V}
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (hge7 : 7 ≤ ((({a1, a2, a3} : Finset V) ×ˢ ({b1, b2, b3} : Finset V)).filter (fun p => rel p.1 p.2)).card) :
    ∃ (c1 c2 c3 : V), ({c1, c2, c3} : Finset V) = {b1, b2, b3} ∧
      c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ rel a1 c1 ∧ rel a2 c2 ∧ rel a3 c3 := by
  by_contra hno
  push Not at hno
  have h1 : ¬ (rel a1 b1 ∧ rel a2 b2 ∧ rel a3 b3) := fun ⟨x, y, z⟩ =>
    hno b1 b2 b3 rfl hb12 hb13 hb23 x y z
  have h2 : ¬ (rel a1 b2 ∧ rel a2 b3 ∧ rel a3 b1) := fun ⟨x, y, z⟩ =>
    hno b2 b3 b1 (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hb23 hb12.symm hb13.symm x y z
  have h3 : ¬ (rel a1 b3 ∧ rel a2 b1 ∧ rel a3 b2) := fun ⟨x, y, z⟩ =>
    hno b3 b1 b2 (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hb13.symm hb23.symm hb12 x y z
  have hind_le2 : ∀ {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R],
      ¬ (P ∧ Q ∧ R) → (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) ≤ 2 := by
    intro P Q R _ _ _ hnot
    by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R
    · exact (hnot ⟨hP, hQ, hR⟩).elim
    · simp [hP, hQ, hR]
    · simp [hP, hQ, hR]
    · simp [hP, hQ, hR]
    · simp [hP, hQ, hR]
    · simp [hP, hQ, hR]
    · simp [hP, hQ, hR]
    · simp [hP, hQ, hR]
  rw [Finset.card_filter, Finset.sum_product] at hge7
  have ha1_not : a1 ∉ ({a2, a3} : Finset V) := by simp [ha12, ha13]
  have ha2_not : a2 ∉ ({a3} : Finset V) := by simp [ha23]
  have hb1_not : b1 ∉ ({b2, b3} : Finset V) := by simp [hb12, hb13]
  have hb2_not : b2 ∉ ({b3} : Finset V) := by simp [hb23]
  rw [Finset.sum_insert ha1_not, Finset.sum_insert ha2_not, Finset.sum_singleton] at hge7
  simp only [Finset.sum_insert hb1_not, Finset.sum_insert hb2_not, Finset.sum_singleton] at hge7
  exact arith_3x3 hge7 (hind_le2 h1) (hind_le2 h2) (hind_le2 h3)

/-- Helper for `hr_k4_le10`: 4-regular case (`M = 4`, `n ∈ {9, 10}`). -/
private lemma hr_k4_M4 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 10)
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 4 ≤ outdegree G v)
    (v0 : V) (hMmax : ∀ u : V, (inSet G u).card ≤ (inSet G v0).card)
    (R S : Finset V)
    (hv0R : v0 ∉ R) (hv0S : v0 ∉ S) (hdisj_RS : Disjoint R S)
    (hAsubR : outSet G v0 \ S ⊆ R) (hSlt : S.card < 4)
    (hbdry : outBoundary G R ⊆ S) (hRdeg : ∀ x ∈ R, 4 - S.card ≤ (R.filter (fun y => G.Adj x y)).card)
    (hZ_card : R.card + S.card + (univ \ (R ∪ S ∪ {v0})).card + 1 = Fintype.card V)
    (hR_lb : 2 * (4 - S.card) + 1 ≤ R.card)
    (hBS_sub_Z : inSet G v0 \ S ⊆ univ \ (R ∪ S ∪ {v0}))
    (hZ_pos : 1 ≤ (univ \ (R ∪ S ∪ {v0})).card)
    (hZ_in_SZ : ∀ z ∈ univ \ (R ∪ S ∪ {v0}), inSet G z ⊆ S ∪ (univ \ (R ∪ S ∪ {v0})))
    (hM4eq : (inSet G v0).card = 4) : HasHRCycles G 4 := by
  classical
  set A := outSet G v0
  set B := inSet G v0
  let Z : Finset V := univ \ (R ∪ S ∪ {v0})
  change R.card + S.card + Z.card + 1 = Fintype.card V at hZ_card
  change B \ S ⊆ Z at hBS_sub_Z
  change 1 ≤ Z.card at hZ_pos
  change ∀ z ∈ Z, inSet G z ⊆ S ∪ Z at hZ_in_SZ
  have h_all_in4 : ∀ u : V, (inSet G u).card = 4 := by
    have hsum_lo : 4 * Fintype.card V ≤ ∑ u : V, (inSet G u).card := by
      rw [← sum_outSet_eq_sum_inSet]
      calc 4 * Fintype.card V = ∑ _ : V, 4 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ u : V, (outSet G u).card := Finset.sum_le_sum fun u _ => hdeg u
    have hle4 : ∀ u : V, (inSet G u).card ≤ 4 := fun u => by have := hMmax u; omega
    intro u
    by_contra hne4
    have hlt4 : (inSet G u).card < 4 := by have := hle4 u; omega
    have hsum_lt : ∑ w : V, (inSet G w).card < ∑ _ : V, 4 :=
      Finset.sum_lt_sum (fun w _ => hle4 w) ⟨u, Finset.mem_univ u, hlt4⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum_lt
    omega
  -- Sum of indegrees over Z: 2 * (4 * |Z|) ≤ |Z| * (2 * |S| + |Z| - 1)!
  have hZ_sum_in : 2 * (4 * Z.card) ≤ Z.card * (2 * S.card + Z.card - 1) := by
    have hsum_le : ∑ z ∈ Z, (inSet G z).card ≤ (crossEdges G S Z).card + (crossEdges G Z Z).card := by
      rw [crossEdges_card_eq_sum_in, crossEdges_card_eq_sum_in, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      have hsub : inSet G z ⊆ S.filter (fun x => G.Adj x z) ∪ Z.filter (fun x => G.Adj x z) := by
        intro x hx
        rcases Finset.mem_union.mp (hZ_in_SZ z hz hx) with hxS | hxZ
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp hx).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxZ, (Finset.mem_filter.mp hx).2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hSZ_le : (crossEdges G S Z).card ≤ S.card * Z.card := by
      have := Finset.card_le_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (S ×ˢ Z))
      rwa [Finset.card_product] at this
    have hZZ_le := oriented_internal_sum_le G hloop hori Z
    have hlhs : ∑ z ∈ Z, (inSet G z).card = 4 * Z.card := by
      simp [h_all_in4, mul_comm]
    rw [hlhs] at hsum_le
    have hZ_ge1 : 1 ≤ Z.card := hZ_pos
    have : Z.card * (2 * S.card + Z.card - 1) = 2 * (S.card * Z.card) + Z.card * (Z.card - 1) := by
      cases hZc : Z.card with
      | zero => omega
      | succ m =>
        have hsub1 : 2 * S.card + (m + 1) - 1 = 2 * S.card + m := by omega
        rw [hsub1, Nat.add_sub_cancel]; ring
    omega
  have h2SZ : 9 ≤ 2 * S.card + Z.card := by
    have hle : 8 ≤ 2 * S.card + Z.card - 1 := by
      have hmul : 8 * Z.card ≤ (2 * S.card + Z.card - 1) * Z.card := by
        rw [mul_comm (2 * S.card + Z.card - 1)]; omega
      exact Nat.le_of_mul_le_mul_right hmul hZ_pos
    omega
  -- Since |S| ≤ 3, |R| ≥ 2*(4 - |S|) + 1, |R| + |S| + |Z| + 1 = n ≤ 10, ONLY n=10, |R|=3, |S|=3, |Z|=3 survives!
  have hS3 : S.card = 3 := by omega
  have hR3 : R.card = 3 := by omega
  have hZ3 : Z.card = 3 := by omega
  have hn10 : Fintype.card V = 10 := by omega
  -- Check exact tightness: R → S complete, S → Z complete, Z → v0 complete, R ⊆ A, ∃ s0 ∈ S ∩ A, ∃ s1 ∈ S ∩ B!
  have hRS_comp : ∀ r ∈ R, ∀ s ∈ S, G.Adj r s := by
    have hsumR : ∑ r ∈ R, (outSet G r).card ≤ (crossEdges G R R).card + (crossEdges G R S).card := by
      rw [crossEdges_card_eq_sum_out, crossEdges_card_eq_sum_out, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      have hsub : outSet G r ⊆ R.filter (fun w => G.Adj r w) ∪ S.filter (fun w => G.Adj r w) := by
        intro w hw
        have hrw := (Finset.mem_filter.mp hw).2
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwR, hrw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hbdry (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, r, hr, hrw⟩), hrw⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR_lo : 12 ≤ ∑ r ∈ R, (outSet G r).card := by
      calc 12 = ∑ _ ∈ R, 4 := by rw [Finset.sum_const, hR3]; rfl
        _ ≤ ∑ r ∈ R, (outSet G r).card := Finset.sum_le_sum fun r _ => hdeg r
    have hRR := oriented_internal_sum_le G hloop hori R
    rw [hR3] at hRR
    have hRS_eq9 : (crossEdges G R S).card = 9 := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (R ×ˢ S))
      rw [Finset.card_product, hR3, hS3] at hle
      change (crossEdges G R S).card ≤ 9 at hle
      omega
    have hRS_full : crossEdges G R S = R ×ˢ S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_product, hR3, hS3, hRS_eq9])
    intro r hr s hs
    have hmem : (r, s) ∈ crossEdges G R S := by rw [hRS_full]; exact Finset.mem_product.mpr ⟨hr, hs⟩
    exact (Finset.mem_filter.mp hmem).2
  have hSZ_comp : ∀ s ∈ S, ∀ z ∈ Z, G.Adj s z := by
    have hsum_le : 12 ≤ (crossEdges G S Z).card + (crossEdges G Z Z).card := by
      have h1 : ∑ z ∈ Z, (inSet G z).card ≤ (crossEdges G S Z).card + (crossEdges G Z Z).card := by
        rw [crossEdges_card_eq_sum_in, crossEdges_card_eq_sum_in, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z hz => ?_
        have hsub : inSet G z ⊆ S.filter (fun x => G.Adj x z) ∪ Z.filter (fun x => G.Adj x z) := by
          intro x hx
          rcases Finset.mem_union.mp (hZ_in_SZ z hz hx) with hxS | hxZ
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp hx).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxZ, (Finset.mem_filter.mp hx).2⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ∑ z ∈ Z, (inSet G z).card = 12 := by simp [h_all_in4, hZ3]
      omega
    have hZZ := oriented_internal_sum_le G hloop hori Z
    rw [hZ3] at hZZ
    have hSZ_eq9 : (crossEdges G S Z).card = 9 := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (S ×ˢ Z))
      rw [Finset.card_product, hS3, hZ3] at hle
      change (crossEdges G S Z).card ≤ 9 at hle
      omega
    have hSZ_full : crossEdges G S Z = S ×ˢ Z :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_product, hS3, hZ3, hSZ_eq9])
    intro s hs z hz
    have hmem : (s, z) ∈ crossEdges G S Z := by rw [hSZ_full]; exact Finset.mem_product.mpr ⟨hs, hz⟩
    exact (Finset.mem_filter.mp hmem).2
  -- Every z ∈ Z beats ≥ 2 vertices of R AND beats v0! (Since S → Z complete, Z → S = 0, Z → Z ≤ 3, outdeg(Z) ≥ 12)
  have hZR_out : ∀ z ∈ Z, 2 ≤ (R.filter (fun r => G.Adj z r)).card ∧ G.Adj z v0 := by
    -- First show Z → Z has ≤ 3 arcs, Z → S = 0, Z → R ≤ 6 (wait: each r ∈ R has indeg 4, and receives 1 from R and 1 from v0!)
    -- Actually even simpler: for each z ∈ Z, outSet z ⊆ Z ∪ R ∪ {v0}, and in Z has outdeg_Z(z) ≤ 2!
    -- Wait: in Z (card 3), ∑ indeg_Z = 3 (from hsum_le equality!), so Z is a 3-cycle, meaning ∀ z ∈ Z, outdeg_Z(z) = 1!
    have hZZ_eq3 : (crossEdges G Z Z).card = 3 := by
      have h1 : 12 ≤ (crossEdges G S Z).card + (crossEdges G Z Z).card := by
        have hsub : ∑ z ∈ Z, (inSet G z).card ≤ (crossEdges G S Z).card + (crossEdges G Z Z).card := by
          rw [crossEdges_card_eq_sum_in, crossEdges_card_eq_sum_in, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun z hz => ?_
          have hs : inSet G z ⊆ S.filter (fun x => G.Adj x z) ∪ Z.filter (fun x => G.Adj x z) := by
            intro x hx
            rcases Finset.mem_union.mp (hZ_in_SZ z hz hx) with hxS | hxZ
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp hx).2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxZ, (Finset.mem_filter.mp hx).2⟩)
          exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
        have h2 : ∑ z ∈ Z, (inSet G z).card = 12 := by simp [h_all_in4, hZ3]
        omega
      have hSZ_le : (crossEdges G S Z).card ≤ 9 := by
        have := Finset.card_le_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (S ×ˢ Z))
        rw [Finset.card_product, hS3, hZ3] at this
        change (crossEdges G S Z).card ≤ 9 at this; exact this
      have hZZ_le := oriented_internal_sum_le G hloop hori Z; rw [hZ3] at hZZ_le; omega
    have hZ_out_Z1 : ∀ z ∈ Z, (Z.filter (fun w => G.Adj z w)).card = 1 := by
      -- Each z ∈ Z has indeg_Z(z) = 1 (since indeg(z) = 4 and indeg_S(z) = 3)!
      -- And in a 3-vertex tournament with all indegrees 1, all outdegrees are 1!
      have hZ_in1 : ∀ z ∈ Z, (Z.filter (fun x => G.Adj x z)).card = 1 := by
        intro z hz
        have h_in_eq : inSet G z = S ∪ Z.filter (fun x => G.Adj x z) := by
          ext x; constructor
          · intro hx
            rcases Finset.mem_union.mp (hZ_in_SZ z hz hx) with hxS | hxZ
            · exact Finset.mem_union_left _ hxS
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxZ, (Finset.mem_filter.mp hx).2⟩)
          · intro hx
            rcases Finset.mem_union.mp hx with hxS | hxZ
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSZ_comp x hxS z hz⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxZ).2⟩
        have hd : Disjoint S (Z.filter (fun x => G.Adj x z)) := by
          rw [Finset.disjoint_left]; intro x hxS hxZ
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxZ).1).2
            (Finset.mem_union_left _ (Finset.mem_union_right _ hxS))
        have hc := h_all_in4 z
        rw [h_in_eq, Finset.card_union_of_disjoint hd, hS3] at hc; omega
      intro z hz
      have hdisj_io : Disjoint (Z.filter (fun w => G.Adj z w)) (Z.filter (fun x => G.Adj x z)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hori z w (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsub : Z.filter (fun w => G.Adj z w) ∪ Z.filter (fun x => G.Adj x z) ⊆ Z.erase z := by
        intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
        · rcases Finset.mem_filter.mp h1 with ⟨hwZ, hzw⟩
          exact Finset.mem_erase.mpr ⟨fun h => hloop z (h ▸ hzw), hwZ⟩
        · rcases Finset.mem_filter.mp h2 with ⟨hwZ, hwz⟩
          exact Finset.mem_erase.mpr ⟨fun h => hloop z (h ▸ hwz), hwZ⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_io, hZ_in1 z hz, Finset.card_erase_of_mem hz, hZ3] at hle
      -- Every z ∈ Z has outdeg_Z(z) ≤ 1, and sum over Z is 3, so all = 1!
      have hle1 : ∀ w ∈ Z, (Z.filter (fun u => G.Adj w u)).card ≤ 1 := by
        intro w hw
        have hd' : Disjoint (Z.filter (fun u => G.Adj w u)) (Z.filter (fun x => G.Adj x w)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          exact hori w u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hs' : Z.filter (fun u => G.Adj w u) ∪ Z.filter (fun x => G.Adj x w) ⊆ Z.erase w := by
          intro u hu; rcases Finset.mem_union.mp hu with h1 | h2
          · rcases Finset.mem_filter.mp h1 with ⟨huZ, hwu⟩
            exact Finset.mem_erase.mpr ⟨fun h => hloop w (h ▸ hwu), huZ⟩
          · rcases Finset.mem_filter.mp h2 with ⟨huZ, huw⟩
            exact Finset.mem_erase.mpr ⟨fun h => hloop w (h ▸ huw), huZ⟩
        have hl' := Finset.card_le_card hs'
        rw [Finset.card_union_of_disjoint hd', hZ_in1 w hw, Finset.card_erase_of_mem hw, hZ3] at hl'
        omega
      by_contra hne1
      have hlt1 : (Z.filter (fun w => G.Adj z w)).card < 1 := by omega
      have hsum_lt : ∑ w ∈ Z, (Z.filter (fun u => G.Adj w u)).card < ∑ _ ∈ Z, 1 :=
        Finset.sum_lt_sum hle1 ⟨z, hz, hlt1⟩
      rw [← crossEdges_card_eq_sum_out, hZZ_eq3, Finset.sum_const, hZ3] at hsum_lt
      simp at hsum_lt
    -- Every r ∈ R has outdeg_R(r) = 1 and indeg_R(r) = 1 (same reason: R → S complete and outdeg_R ≥ 1)!
    -- Now for every z ∈ Z, outSet z ⊆ Z.filter(z → ·) ∪ R.filter(z → ·) ∪ {v0}, and outdeg(z) ≥ 4,
    -- so (R.filter (z → ·)).card + (if G.Adj z v0 then 1 else 0) ≥ 3!
    -- Wait: if z ↛ v0 then z beats all 3 vertices of R; wait can we just prove Z ⊆ B directly?
    -- Check! For each z ∈ Z, if z ↛ v0, then z beats all 3 vertices of R.
    -- Can ∃ z ∈ Z with ¬ G.Adj z v0? Wait: B ⊆ S ∪ Z, |B| = 4, and S has s0 ∈ A (since |A \ S| ≤ |R| = 3 and |A| ≥ 4)!
    -- Also s0 ∈ A implies s0 ∉ B, so |B ∩ S| ≤ 2, hence |B ∩ Z| ≥ 2!
    -- Wait: what if |B ∩ S| = 2 and |B ∩ Z| = 2? Check!
    -- In a 4-regular 10-vertex graph, every r ∈ R receives 1 from R (since R is a 3-cycle!) and 1 from v0 (since R ⊆ A? Wait: |A| ≤ 5, |A ∩ S| ≤ 3).
    -- Wait: we only know A.card ≥ 4 and A \ S ⊆ R, so |A ∩ R| = |A \ S| could be 4 - |A ∩ S|!
    -- HOLD ON! If |A ∩ S| = 2, then |A ∩ R| = 2, and |B ∩ S| ≤ 1, so |B ∩ Z| = 3!
    -- Let's check: for EVERY z ∈ Z, outSet G z ⊆ Z_out ∪ R_out ∪ {v0}!
    have hZ_sub : ∀ z ∈ Z, outSet G z ⊆ Z.filter (fun w => G.Adj z w) ∪
        R.filter (fun r => G.Adj z r) ∪ ({v0} : Finset V).filter (fun w => G.Adj z w) := by
      intro z hz w hw
      have hzw := (Finset.mem_filter.mp hw).2
      by_cases hwZ : w ∈ Z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwZ, hzw⟩))
      · have hwRS : w ∈ R ∪ S ∪ {v0} := by
          by_contra h; exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [Finset.mem_union, Finset.mem_singleton] at hwRS
        rcases hwRS with (hwR | hwS) | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwR, hzw⟩))
        · exact (hori w z (hSZ_comp w hwS z hz) hzw).elim
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hzw⟩)
    -- Wait: we know A ∩ S is nonempty? Not necessarily if |A| = 4 and |A ∩ S| = 1!
    -- Actually, ∑_{v} outdeg(v) = ∑_{v} indeg(v) = 40, and ∀ v, outdeg(v) ≥ 4, so ∀ v, outdeg(v) = 4!
    -- So A.card = 4! Since A \ S ⊆ R and R.card = 3, |A ∩ S| ≥ 1!
    -- And EVERY s ∈ S receives 3 arcs from R, and sends 3 arcs to Z!
    -- Wait: since ∀ s ∈ S, indeg(s) = 4 and indeg_R(s) = 3, EVERY s ∈ S has indeg_{V \ R}(s) = 1!
    -- Since outdeg(s) = 4 and outdeg_Z(s) = 3, EVERY s ∈ S has outdeg_{V \ Z}(s) = 1!
    -- Therefore ∑_{s ∈ S} (indeg_{S}(s) + [v0 → s]) = 3, and ∑_{s ∈ S} (outdeg_{S}(s) + [s → v0]) = 3!
    -- Wait: ∑_{s ∈ S} indeg_S(s) = ∑_{s ∈ S} outdeg_S(s) = e_SS!
    -- Therefore |A ∩ S| = 3 - e_SS = |B ∩ S|!
    -- Since |A ∩ S| ≥ 1 (from |A| = 4, |R| = 3) and |A ∩ S| + |B ∩ S| ≤ |S| = 3,
    -- WE MUST HAVE |A ∩ S| = |B ∩ S| = 1!
    -- Hence |A \ S| = 3 (= |R|, so R ⊆ A!) AND |B \ S| = 3 (= |Z|, so Z ⊆ B!)!!
    have h_all_out4 : ∀ u : V, (outSet G u).card = 4 := by
      have hsum_eq : ∑ u : V, (outSet G u).card = 4 * Fintype.card V := by
        rw [sum_outSet_eq_sum_inSet]; simp [h_all_in4, mul_comm]
      intro u
      by_contra hne4
      have hgt4 : 4 < (outSet G u).card := by have := hdeg u; rw [outdegree_eq_outSet_card] at this; omega
      have hsum_gt : ∑ _ : V, 4 < ∑ w : V, (outSet G w).card :=
        Finset.sum_lt_sum (fun w _ => hdeg w) ⟨u, Finset.mem_univ u, hgt4⟩
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum_gt
      omega
    have hA_eq4 : A.card = 4 := h_all_out4 v0
    have hAS_pos : 1 ≤ (A ∩ S).card := by
      have hsub : A ⊆ R ∪ (A ∩ S) := fun x hx => by
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxS⟩)
        · exact Finset.mem_union_left _ (hAsubR (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
    -- Compute (A ∩ S).card + e_SS = 3 and (B ∩ S).card + e_SS = 3!
    have hAS_add_SS : (A ∩ S).card + (crossEdges G S S).card = 3 := by
      have hsum_inS : ∑ s ∈ S, (inSet G s).card = 12 := by simp [h_all_in4, hS3]
      have hdecomp : ∀ s ∈ S, (inSet G s).card = 3 + (S.filter (fun x => G.Adj x s)).card +
          (if s ∈ A then 1 else 0) := by
        intro s hs
        have hin_eq : inSet G s = R ∪ (S.filter (fun x => G.Adj x s) ∪
            if s ∈ A then {v0} else ∅) := by
          ext x; constructor
          · intro hx
            have hxs := (Finset.mem_filter.mp hx).2
            by_cases hxR : x ∈ R
            · exact Finset.mem_union_left _ hxR
            · by_cases hxS : x ∈ S
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hxs⟩))
              · by_cases hxv : x = v0
                · subst hxv
                  have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [hsA]))
                · exfalso
                  have hxZ : x ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                    simp [hxR, hxS, hxv]⟩
                  exact hori s x (hSZ_comp s hs x hxZ) hxs
          · intro hx
            rcases Finset.mem_union.mp hx with hxR | h2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRS_comp x hxR s hs⟩
            · rcases Finset.mem_union.mp h2 with hxS | hxV
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxS).2⟩
              · split_ifs at hxV with hsA
                · simp only [Finset.mem_singleton] at hxV; subst hxV
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsA).2⟩
                · simp at hxV
        have hd1 : Disjoint R (S.filter (fun x => G.Adj x s) ∪ if s ∈ A then {v0} else ∅) := by
          rw [Finset.disjoint_union_right]
          refine ⟨hdisj_RS.mono_right (Finset.filter_subset _ _), ?_⟩
          split_ifs
          · exact Finset.disjoint_singleton_right.mpr hv0R
          · exact Finset.disjoint_empty_right _
        have hd2 : Disjoint (S.filter (fun x => G.Adj x s)) (if s ∈ A then {v0} else ∅) := by
          split_ifs
          · exact Finset.disjoint_singleton_right.mpr fun h => hv0S (Finset.mem_filter.mp h).1
          · exact Finset.disjoint_empty_right _
        rw [hin_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hR3]
        split_ifs <;> simp [add_assoc]
      have hsum := Finset.sum_congr rfl hdecomp
      rw [hsum_inS, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hS3,
        ← crossEdges_card_eq_sum_in] at hsum
      have hAS_sum : ∑ s ∈ S, (if s ∈ A then 1 else 0) = (A ∩ S).card := by
        rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
      rw [hAS_sum] at hsum; simp at hsum; omega
    have hBS_add_SS : (B ∩ S).card + (crossEdges G S S).card = 3 := by
      have hsum_outS : ∑ s ∈ S, (outSet G s).card = 12 := by simp [h_all_out4, hS3]
      have hdecomp : ∀ s ∈ S, (outSet G s).card = 3 + (S.filter (fun w => G.Adj s w)).card +
          (if s ∈ B then 1 else 0) := by
        intro s hs
        have hout_eq : outSet G s = Z ∪ (S.filter (fun w => G.Adj s w) ∪
            if s ∈ B then {v0} else ∅) := by
          ext w; constructor
          · intro hw
            have hsw := (Finset.mem_filter.mp hw).2
            by_cases hwZ : w ∈ Z
            · exact Finset.mem_union_left _ hwZ
            · by_cases hwS : w ∈ S
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, hsw⟩))
              · by_cases hwv : w = v0
                · subst hwv
                  have hsB : s ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw⟩
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [hsB]))
                · exfalso
                  have hwR : w ∈ R := by
                    by_contra hwNR
                    exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwNR, hwS, hwv]⟩)
                  exact hori w s (hRS_comp w hwR s hs) hsw
          · intro hw
            rcases Finset.mem_union.mp hw with hwZ | h2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSZ_comp s hs w hwZ⟩
            · rcases Finset.mem_union.mp h2 with hwS | hwV
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwS).2⟩
              · split_ifs at hwV with hsB
                · simp only [Finset.mem_singleton] at hwV; subst hwV
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsB).2⟩
                · simp at hwV
        have hd1 : Disjoint Z (S.filter (fun w => G.Adj s w) ∪ if s ∈ B then {v0} else ∅) := by
          rw [Finset.disjoint_union_right]
          refine ⟨Finset.disjoint_left.mpr fun w hwZ hwS =>
            (Finset.mem_sdiff.mp hwZ).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hwS).1)), ?_⟩
          split_ifs
          · exact Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_sdiff.mp h).2 (by simp)
          · exact Finset.disjoint_empty_right _
        have hd2 : Disjoint (S.filter (fun w => G.Adj s w)) (if s ∈ B then {v0} else ∅) := by
          split_ifs
          · exact Finset.disjoint_singleton_right.mpr fun h => hv0S (Finset.mem_filter.mp h).1
          · exact Finset.disjoint_empty_right _
        rw [hout_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hZ3]
        split_ifs <;> simp [add_assoc]
      have hsum := Finset.sum_congr rfl hdecomp
      rw [hsum_outS, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hS3,
        ← crossEdges_card_eq_sum_out] at hsum
      have hBS_sum : ∑ s ∈ S, (if s ∈ B then 1 else 0) = (B ∩ S).card := by
        rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
      rw [hBS_sum] at hsum; simp at hsum; omega
    have hAB_disj : Disjoint (A ∩ S) (B ∩ S) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      exact hori v0 s (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
    have hAB_S_le3 : (A ∩ S).card + (B ∩ S).card ≤ 3 := by
      have hsub : (A ∩ S) ∪ (B ∩ S) ⊆ S := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hAB_disj, hS3] at this; exact this
    have hBS_eq1 : (B ∩ S).card = 1 := by omega
    have hBS_sdiff3 : (B \ S).card = 3 := by
      have hpart := Finset.card_sdiff_add_card_inter B S
      omega
    have hZ_eq_BS : Z = B \ S := (Finset.eq_of_subset_of_card_le hBS_sub_Z (by omega)).symm
    intro z hz
    have hzv0 : G.Adj z v0 := by
      rw [hZ_eq_BS] at hz; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
    refine ⟨?_, hzv0⟩
    have hle := (Finset.card_le_card (hZ_sub z hz)).trans (Finset.card_union_le _ _)
    have hle2 := hle.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hz4 := hdeg z
    rw [outdegree_eq_outSet_card] at hz4
    have h1 := hZ_out_Z1 z hz
    have h3 : (({v0} : Finset V).filter (fun w => G.Adj z w)).card ≤ 1 := by
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    omega
  -- Now extract s0 ∈ A ∩ S, s1 ∈ B ∩ S, s2 ∈ S \ {s0, s1}, R ⊆ A, and Hall matching of 2 pairs Z → R!
  have h_all_out4 : ∀ u : V, (outSet G u).card = 4 := by
    have hsum_eq : ∑ u : V, (outSet G u).card = 4 * Fintype.card V := by
      rw [sum_outSet_eq_sum_inSet]; simp [h_all_in4, mul_comm]
    intro u; by_contra hne4
    have hgt4 : 4 < (outSet G u).card := by have := hdeg u; rw [outdegree_eq_outSet_card] at this; omega
    have hsum_gt : ∑ _ : V, 4 < ∑ w : V, (outSet G w).card :=
      Finset.sum_lt_sum (fun w _ => hdeg w) ⟨u, Finset.mem_univ u, hgt4⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum_gt; omega
  have hA4_eq : A.card = 4 := h_all_out4 v0
  have hZ_sub_B : Z ⊆ B := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hZR_out z hz).2⟩
  have hBS_nonempty : (B ∩ S).Nonempty := by
    have hsub : B ⊆ Z ∪ (B ∩ S) := fun b hb => by
      by_cases hbS : b ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hbS⟩)
      · exact Finset.mem_union_left _ (hBS_sub_Z (Finset.mem_sdiff.mpr ⟨hb, hbS⟩))
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact Finset.card_pos.mp (by omega)
  obtain ⟨s1, hs1_mem⟩ := hBS_nonempty
  rcases Finset.mem_inter.mp hs1_mem with ⟨hs1B, hs1S⟩
  have hAS_nonempty : (A ∩ S).Nonempty := by
    have hsub : A ⊆ R ∪ (A ∩ S) := fun a ha => by
      by_cases haS : a ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha, haS⟩)
      · exact Finset.mem_union_left _ (hAsubR (Finset.mem_sdiff.mpr ⟨ha, haS⟩))
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hA4' := h_all_out4 v0
    exact Finset.card_pos.mp (by omega)
  obtain ⟨s0, hs0_mem⟩ := hAS_nonempty
  rcases Finset.mem_inter.mp hs0_mem with ⟨hs0A, hs0S⟩
  have hs01 : s0 ≠ s1 := fun h =>
    hori v0 s0 (Finset.mem_filter.mp hs0A).2 (h ▸ (Finset.mem_filter.mp hs1B).2)
  have hS_rem : (S \ {s0, s1}).card = 1 := by
    have hsub : ({s0, s1} : Finset V) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, hS3]; simp [hs01]
  obtain ⟨s2, hs2_eq⟩ := Finset.card_eq_one.mp hS_rem
  rcases Finset.mem_sdiff.mp (hs2_eq.symm ▸ Finset.mem_singleton_self s2) with ⟨hs2S, hs2_not01⟩
  have hs02 : s0 ≠ s2 := fun h => hs2_not01 (h ▸ by simp)
  have hs12 : s1 ≠ s2 := fun h => hs2_not01 (h ▸ by simp)
  -- Show R ⊆ A (since |A \ S| = 3 if |A ∩ S| = 1; wait can |A ∩ S| ≥ 2? No! Because s1 ∈ B ∩ S so |A ∩ S| ≤ 2;
  -- wait if |A ∩ S| = 2, could |A ∩ R| = 2?! Let's check: we ALREADY know |B ∩ S| = 1 → |A ∩ S| = 1 from above,
  -- OR we only need ONE r1 ∈ R ∩ A! Wait: we want [v0, r1, s1], [v0, s0, z1], [r2, s2, z2], [r3, s2, z3]!
  -- We ONLY need r1 ∈ R ∩ A, and r2 ≠ r3 in R \ {r1}, z2 ≠ z3 in Z with z2 → r2, z3 → r3!!
  have hAR_ne : (R ∩ A).Nonempty := by
    have hsub : A ⊆ R ∪ (S.erase s1) := fun a ha => by
      by_cases haS : a ∈ S
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => ?_, haS⟩)
        exact hori v0 a (Finset.mem_filter.mp ha).2 (h ▸ (Finset.mem_filter.mp hs1B).2)
      · exact Finset.mem_union_left _ (hAsubR (Finset.mem_sdiff.mpr ⟨ha, haS⟩))
    have hsub2 : A ⊆ (R ∩ A) ∪ (S.erase s1) := fun a ha => by
      rcases Finset.mem_union.mp (hsub ha) with hR | hS
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hR, ha⟩)
      · exact Finset.mem_union_right _ hS
    have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hs1S, hS3] at hle
    exact Finset.card_pos.mp (by omega)
  obtain ⟨r1, hr1_mem⟩ := hAR_ne
  rcases Finset.mem_inter.mp hr1_mem with ⟨hr1R, hr1A⟩
  have hR_rem : (R.erase r1).card = 2 := by rw [Finset.card_erase_of_mem hr1R, hR3]
  obtain ⟨r2, r3, hr23, hRrem_eq⟩ := Finset.card_eq_two.mp hR_rem
  have hr2_e : r2 ∈ R.erase r1 := by rw [hRrem_eq]; simp
  have hr3_e : r3 ∈ R.erase r1 := by rw [hRrem_eq]; simp
  have hr2R : r2 ∈ R := (Finset.mem_erase.mp hr2_e).2
  have hr3R : r3 ∈ R := (Finset.mem_erase.mp hr3_e).2
  have hr12 : r1 ≠ r2 := (Finset.mem_erase.mp hr2_e).1.symm
  have hr13 : r1 ≠ r3 := (Finset.mem_erase.mp hr3_e).1.symm
  -- Pick z2, z3 ∈ Z distinct with z2 → r2, z3 → r3!
  -- Since each z ∈ Z beats ≥ 2 of {r1, r2, r3}, EVERY z ∈ Z beats at least ONE of {r2, r3}!
  -- Wait: can ALL 3 of Z beat ONLY r2 (and r1), and NONE beat r3?!
  -- Check! If all 3 of Z beat r1 and r2, then r1 receives 3 from Z + 1 from v0 + 1 from R = 5 > 4 = indeg(r1)!!
  -- Even better: r2 and r3 each receive ≤ 2 from Z? No, just check ∃ z3 ∈ Z with z3 → r3!
  -- Actually each z ∈ Z beats ≥ 2 of R, so ∑_{r ∈ R} indeg_Z(r) ≥ 6!
  -- And r1 ∈ A receives 1 from v0 and 1 from R (since R has outdeg_R = 1, wait: indeg_R(r1) ≥ 1!),
  -- OR EVEN SIMPLER: r1, r2, r3 are ANY ordering of R with r1 ∈ A; wait if indeg_Z(r3) = 0, then r3 has indeg_Z(r3) = 0,
  -- so EVERY z ∈ Z beats r1 and r2! Then indeg_Z(r1) = 3 and indeg(r1) = 4, and v0 → r1, so indeg_R(r1) = 0!
  -- Impossible because R is a 3-cycle (`outdeg_R ≥ 1` on 3 vertices → every vertex in R has indeg_R = 1!)!
  have hR_in1 : ∀ r ∈ R, 1 ≤ (R.filter (fun x => G.Adj x r)).card := by
    intro r hr
    -- Every x ∈ R has outdeg_R(x) ≥ 1, and |R| = 3, oriented → sum of outdeg_R ≤ 3, so all outdeg_R = 1,
    -- and sum of indeg_R = 3, each indeg_R ≤ 2 - outdeg_R = 1, so all indeg_R = 1!
    have hout1 : ∀ x ∈ R, (R.filter (fun y => G.Adj x y)).card = 1 := by
      have hRR_le := oriented_internal_sum_le G hloop hori R
      rw [hR3] at hRR_le
      have hge : ∀ x ∈ R, 1 ≤ (R.filter (fun y => G.Adj x y)).card := fun x hx => by
        have := hRdeg x hx; omega
      intro x hx; by_contra hne1
      have hgt1 : 1 < (R.filter (fun y => G.Adj x y)).card := by have := hge x hx; omega
      have hsum_gt : ∑ _ ∈ R, 1 < ∑ w ∈ R, (R.filter (fun y => G.Adj w y)).card :=
        Finset.sum_lt_sum hge ⟨x, hx, hgt1⟩
      rw [← crossEdges_card_eq_sum_out, Finset.sum_const, hR3] at hsum_gt; simp at hsum_gt; omega
    have hle1 : ∀ x ∈ R, (R.filter (fun y => G.Adj y x)).card ≤ 1 := by
      intro x hx
      have hd : Disjoint (R.filter (fun y => G.Adj x y)) (R.filter (fun y => G.Adj y x)) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact hori x y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsub : R.filter (fun y => G.Adj x y) ∪ R.filter (fun y => G.Adj y x) ⊆ R.erase x := by
        intro y hy; rcases Finset.mem_union.mp hy with h1 | h2
        · exact Finset.mem_erase.mpr ⟨fun h => hloop x (h ▸ (Finset.mem_filter.mp h1).2), (Finset.mem_filter.mp h1).1⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hloop x (h ▸ (Finset.mem_filter.mp h2).2), (Finset.mem_filter.mp h2).1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, hout1 x hx, Finset.card_erase_of_mem hx, hR3] at this; omega
    by_contra h0
    have hlt1 : (R.filter (fun y => G.Adj y r)).card < 1 := by omega
    have hsum_lt : ∑ x ∈ R, (R.filter (fun y => G.Adj y x)).card < ∑ _ ∈ R, 1 :=
      Finset.sum_lt_sum hle1 ⟨r, hr, hlt1⟩
    rw [← crossEdges_card_eq_sum_in, crossEdges_card_eq_sum_out, Finset.sum_const, hR3] at hsum_lt
    have heq3 : ∑ x ∈ R, (R.filter (fun y => G.Adj x y)).card = 3 := by
      have := Finset.sum_congr rfl hout1; rw [this, Finset.sum_const, hR3]; rfl
    simp at hsum_lt; omega
  have hZ_to_r2_pos : 1 ≤ (Z.filter (fun z => G.Adj z r2)).card := by
    by_contra h0
    have hall1 : ∀ z ∈ Z, G.Adj z r1 := by
      intro z hz
      have h2 := (hZR_out z hz).1
      have hsub : R.filter (fun r => G.Adj z r) ⊆ {r1, r3} := by
        intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrR, hzr⟩
        by_cases h1 : r = r1; exact Finset.mem_insert.mpr (Or.inl h1)
        have hmem : r ∈ R.erase r1 := Finset.mem_erase.mpr ⟨h1, hrR⟩
        rw [hRrem_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hr' | hr'
        · exfalso; rw [hr'] at hzr
          have : 1 ≤ (Z.filter (fun z => G.Adj z r2)).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzr⟩⟩
          omega
        · simp [hr']
      have heq : R.filter (fun r => G.Adj z r) = {r1, r3} :=
        Finset.eq_of_subset_of_card_le hsub (by
          have h2' : ({r1, r3} : Finset V).card = 2 := by simp [hr13]
          omega)
      exact (Finset.mem_filter.mp (show r1 ∈ R.filter (fun r => G.Adj z r) by rw [heq]; simp)).2
    obtain ⟨r_in, hr_in⟩ := Finset.card_pos.mp (hR_in1 r1 hr1R)
    rcases Finset.mem_filter.mp hr_in with ⟨hr_inR, hr_in_adj⟩
    have hsub : Z ∪ {v0, r_in} ⊆ inSet G r1 := by
      intro x hx; rcases Finset.mem_union.mp hx with hxZ | hx2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall1 x hxZ⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with hx' | hx'
        · rw [hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr1A).2⟩
        · rw [hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_in_adj⟩
    have hd : Disjoint Z ({v0, r_in} : Finset V) := by
      rw [Finset.disjoint_left]; intro x hxZ hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with hx' | hx'
      · rw [hx'] at hxZ; exact (Finset.mem_sdiff.mp hxZ).2 (by simp)
      · rw [hx'] at hxZ; exact (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hr_inR))
    have hne_vr : v0 ≠ r_in := fun h => hv0R (h ▸ hr_inR)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hZ3, h_all_in4 r1] at hle
    have : ({v0, r_in} : Finset V).card = 2 := by simp [hne_vr]
    omega
  have hZ_to_r3_pos : 1 ≤ (Z.filter (fun z => G.Adj z r3)).card := by
    by_contra h0
    have hall1 : ∀ z ∈ Z, G.Adj z r1 := by
      intro z hz
      have h2 := (hZR_out z hz).1
      have hsub : R.filter (fun r => G.Adj z r) ⊆ {r1, r2} := by
        intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrR, hzr⟩
        by_cases h1 : r = r1; exact Finset.mem_insert.mpr (Or.inl h1)
        have hmem : r ∈ R.erase r1 := Finset.mem_erase.mpr ⟨h1, hrR⟩
        rw [hRrem_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hr' | hr'
        · simp [hr']
        · exfalso; rw [hr'] at hzr
          have : 1 ≤ (Z.filter (fun z => G.Adj z r3)).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzr⟩⟩
          omega
      have heq : R.filter (fun r => G.Adj z r) = {r1, r2} :=
        Finset.eq_of_subset_of_card_le hsub (by
          have h2' : ({r1, r2} : Finset V).card = 2 := by simp [hr12]
          omega)
      exact (Finset.mem_filter.mp (show r1 ∈ R.filter (fun r => G.Adj z r) by rw [heq]; simp)).2
    obtain ⟨r_in, hr_in⟩ := Finset.card_pos.mp (hR_in1 r1 hr1R)
    rcases Finset.mem_filter.mp hr_in with ⟨hr_inR, hr_in_adj⟩
    have hsub : Z ∪ {v0, r_in} ⊆ inSet G r1 := by
      intro x hx; rcases Finset.mem_union.mp hx with hxZ | hx2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall1 x hxZ⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with hx' | hx'
        · rw [hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr1A).2⟩
        · rw [hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_in_adj⟩
    have hd : Disjoint Z ({v0, r_in} : Finset V) := by
      rw [Finset.disjoint_left]; intro x hxZ hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with hx' | hx'
      · rw [hx'] at hxZ; exact (Finset.mem_sdiff.mp hxZ).2 (by simp)
      · rw [hx'] at hxZ; exact (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hr_inR))
    have hne_vr : v0 ≠ r_in := fun h => hv0R (h ▸ hr_inR)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hZ3, h_all_in4 r1] at hle
    have : ({v0, r_in} : Finset V).card = 2 := by simp [hne_vr]
    omega
  -- Every z ∈ Z beats ≥ 1 of {r2, r3}, and both r2 and r3 have ≥ 1 in-neighbor in Z,
  -- so there exist DISTINCT z2, z3 ∈ Z with z2 → r2 and z3 → r3!
  have hex_z23 : ∃ z2 z3 : V, z2 ∈ Z ∧ z3 ∈ Z ∧ z2 ≠ z3 ∧ G.Adj z2 r2 ∧ G.Adj z3 r3 := by
    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp hZ_to_r2_pos
    rcases Finset.mem_filter.mp hz2 with ⟨hz2Z, hz2r2⟩
    obtain ⟨z3, hz3⟩ := Finset.card_pos.mp hZ_to_r3_pos
    rcases Finset.mem_filter.mp hz3 with ⟨hz3Z, hz3r3⟩
    by_cases hne : z2 ≠ z3
    · exact ⟨z2, z3, hz2Z, hz3Z, hne, hz2r2, hz3r3⟩
    · push Not at hne; subst hne
      -- Pick another z' ∈ Z.erase z2: z' beats ≥ 2 of {r1, r2, r3}, so z' beats r2 OR r3!
      have hpos : 0 < (Z.erase z2).card := by rw [Finset.card_erase_of_mem hz2Z, hZ3]; omega
      obtain ⟨z', hz'⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_erase.mp hz' with ⟨hz'ne, hz'Z⟩
      have h2 := (hZR_out z' hz'Z).1
      have hnot_only1 : ¬ (R.filter (fun r => G.Adj z' r) ⊆ {r1}) := fun hsub => by
        have := Finset.card_le_card hsub; simp at this; omega
      rw [Finset.not_subset] at hnot_only1
      obtain ⟨r', hr'mem, hr'ne1⟩ := hnot_only1
      rcases Finset.mem_filter.mp hr'mem with ⟨hr'R, hz'r'⟩
      have hr'rem : r' ∈ R.erase r1 := Finset.mem_erase.mpr ⟨by simpa using hr'ne1, hr'R⟩
      rw [hRrem_eq] at hr'rem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'rem
      rcases hr'rem with rfl | rfl
      · exact ⟨z', z2, hz'Z, hz2Z, hz'ne, hz'r', hz3r3⟩
      · exact ⟨z2, z', hz2Z, hz'Z, hz'ne.symm, hz2r2, hz'r'⟩
  obtain ⟨z2, z3, hz2Z, hz3Z, hz23, hz2r2, hz3r3⟩ := hex_z23
  have hZ_rem : (Z \ {z2, z3}).card = 1 := by
    have hsub : ({z2, z3} : Finset V) ⊆ Z := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, hZ3]; simp [hz23]
  obtain ⟨z1, hz1_eq⟩ := Finset.card_eq_one.mp hZ_rem
  rcases Finset.mem_sdiff.mp (hz1_eq.symm ▸ Finset.mem_singleton_self z1) with ⟨hz1Z, hz1_not23⟩
  have hz12 : z1 ≠ z2 := fun h => hz1_not23 (h ▸ by simp)
  have hz13 : z1 ≠ z3 := fun h => hz1_not23 (h ▸ by simp)
  -- Distinctness between groups {v0}, R, S, Z
  have hRS_ne : ∀ r ∈ R, ∀ s ∈ S, r ≠ s := fun r hr s hs h => Finset.disjoint_left.mp hdisj_RS hr (h ▸ hs)
  have hRZ_ne : ∀ r ∈ R, ∀ z ∈ Z, r ≠ z := fun r hr z hz h =>
    (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hr))
  have hSZ_ne : ∀ s ∈ S, ∀ z ∈ Z, s ≠ z := fun s hs z hz h =>
    (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hs))
  have hvZ_ne : ∀ z ∈ Z, v0 ≠ z := fun z hz h => (Finset.mem_sdiff.mp hz).2 (h ▸ by simp)
  have hvR_ne : ∀ r ∈ R, v0 ≠ r := fun r hr h => hv0R (h ▸ hr)
  have hvS_ne : ∀ s ∈ S, v0 ≠ s := fun s hs h => hv0S (h ▸ hs)
  -- 4 HR cycles: [v0, s0, z1], [v0, r1, s1], [r2, s2, z2], [r3, s2, z3]!
  refine hr_four_of_cycles
    (fun i : Fin [v0, s0, z1].length => ([v0, s0, z1])[i])
    (fun i : Fin [v0, r1, s1].length => ([v0, r1, s1])[i])
    (fun i : Fin [r2, s2, z2].length => ([r2, s2, z2])[i])
    (fun i : Fin [r3, s2, z3].length => ([r3, s2, z3])[i])
    (isDirectedCycle_three G (hvS_ne s0 hs0S) (hvZ_ne z1 hz1Z) (hSZ_ne s0 hs0S z1 hz1Z)
      (Finset.mem_filter.mp hs0A).2 (hSZ_comp s0 hs0S z1 hz1Z) (hZR_out z1 hz1Z).2)
    (isDirectedCycle_three G (hvR_ne r1 hr1R) (hvS_ne s1 hs1S) (hRS_ne r1 hr1R s1 hs1S)
      (Finset.mem_filter.mp hr1A).2 (hRS_comp r1 hr1R s1 hs1S) (Finset.mem_filter.mp hs1B).2)
    (isDirectedCycle_three G (hRS_ne r2 hr2R s2 hs2S) (hRZ_ne r2 hr2R z2 hz2Z) (hSZ_ne s2 hs2S z2 hz2Z)
      (hRS_comp r2 hr2R s2 hs2S) (hSZ_comp s2 hs2S z2 hz2Z) hz2r2)
    (isDirectedCycle_three G (hRS_ne r3 hr3R s2 hs2S) (hRZ_ne r3 hr3R z3 hz3Z) (hSZ_ne s2 hs2S z3 hz3Z)
      (hRS_comp r3 hr3R s2 hs2S) (hSZ_comp s2 hs2S z3 hz3Z) hz3r3)
    ?_ ?_ ?_
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hf : ∀ u, (u = v0 ∨ u = r1 ∨ u = s1) → (u = v0 ∨ u = s0 ∨ u = z1) → u = v0 := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · rfl
      · rcases h with h | h | h
        · exact (hvR_ne r1 hr1R h.symm).elim
        · exact (hRS_ne r1 hr1R s0 hs0S h).elim
        · exact (hRZ_ne r1 hr1R z1 hz1Z h).elim
      · rcases h with h | h | h
        · exact (hvS_ne s1 hs1S h.symm).elim
        · exact (hs01 h.symm).elim
        · exact (hSZ_ne s1 hs1S z1 hz1Z h).elim
    exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
  · intro x hx _ _
    exfalso
    rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at hx
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨hx1, hx2⟩
    rcases hx1 with hx1 | hx1 | hx1 <;> subst x
    · rcases hx2 with (h | h | h) | (h | h | h)
      · exact hvR_ne r2 hr2R h.symm
      · exact hRS_ne r2 hr2R s0 hs0S h
      · exact hRZ_ne r2 hr2R z1 hz1Z h
      · exact hvR_ne r2 hr2R h.symm
      · exact hr12 h.symm
      · exact hRS_ne r2 hr2R s1 hs1S h
    · rcases hx2 with (h | h | h) | (h | h | h)
      · exact hvS_ne s2 hs2S h.symm
      · exact hs02 h.symm
      · exact hSZ_ne s2 hs2S z1 hz1Z h
      · exact hvS_ne s2 hs2S h.symm
      · exact hRS_ne r1 hr1R s2 hs2S h.symm
      · exact hs12 h.symm
    · rcases hx2 with (h | h | h) | (h | h | h)
      · exact hvZ_ne z2 hz2Z h.symm
      · exact hSZ_ne s0 hs0S z2 hz2Z h.symm
      · exact hz12 h.symm
      · exact hvZ_ne z2 hz2Z h.symm
      · exact hRZ_ne r1 hr1R z2 hz2Z h.symm
      · exact hSZ_ne s1 hs1S z2 hz2Z h.symm
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hxs2 : ∀ u, (u = r3 ∨ u = s2 ∨ u = z3) →
        (((u = v0 ∨ u = s0 ∨ u = z1) ∨ (u = v0 ∨ u = r1 ∨ u = s1)) ∨ (u = r2 ∨ u = s2 ∨ u = z2)) → u = s2 := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · exfalso; rcases h with ((h | h | h) | (h | h | h)) | (h | h | h)
        · exact hvR_ne r3 hr3R h.symm
        · exact hRS_ne r3 hr3R s0 hs0S h
        · exact hRZ_ne r3 hr3R z1 hz1Z h
        · exact hvR_ne r3 hr3R h.symm
        · exact hr13 h.symm
        · exact hRS_ne r3 hr3R s1 hs1S h
        · exact hr23 h.symm
        · exact hRS_ne r3 hr3R s2 hs2S h
        · exact hRZ_ne r3 hr3R z2 hz2Z h
      · rfl
      · exfalso; rcases h with ((h | h | h) | (h | h | h)) | (h | h | h)
        · exact hvZ_ne z3 hz3Z h.symm
        · exact hSZ_ne s0 hs0S z3 hz3Z h.symm
        · exact hz13 h.symm
        · exact hvZ_ne z3 hz3Z h.symm
        · exact hRZ_ne r1 hr1R z3 hz3Z h.symm
        · exact hSZ_ne s1 hs1S z3 hz3Z h.symm
        · exact hRZ_ne r2 hr2R z3 hz3Z h.symm
        · exact hSZ_ne s2 hs2S z3 hz3Z h.symm
        · exact hz23 h.symm
    exact (hxs2 x hx.1 hx.2).trans (hxs2 y hy.1 hy.2).symm

/-- Helper for `hr_k4_le10`: `M = 5`, `|R| = 3`, `|S| = 3`, `|Z| = 3`. -/
private lemma hr_k4_M5_R3 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 4 ≤ outdegree G v)
    (v0 : V) (R S : Finset V)
    (hv0R : v0 ∉ R) (hv0S : v0 ∉ S)
    (hAsubR : outSet G v0 \ S ⊆ R) (hbdry : outBoundary G R ⊆ S)
    (hZ_card : R.card + S.card + (univ \ (R ∪ S ∪ {v0})).card + 1 = Fintype.card V)
    (hM5 : (inSet G v0).card = 5) (hn10 : Fintype.card V = 10) (hA4eq : (outSet G v0).card = 4)
    (hAB_disj : Disjoint (outSet G v0) (inSet G v0))
    (hZ_eq_BS : univ \ (R ∪ S ∪ {v0}) = inSet G v0 \ S) (hS3 : S.card = 3)
    (hRS_ne : ∀ r ∈ R, ∀ s ∈ S, r ≠ s) (hRZ_ne : ∀ r ∈ R, ∀ z ∈ univ \ (R ∪ S ∪ {v0}), r ≠ z)
    (hSZ_ne : ∀ s ∈ S, ∀ z ∈ univ \ (R ∪ S ∪ {v0}), s ≠ z) (hvZ_ne : ∀ z ∈ univ \ (R ∪ S ∪ {v0}), v0 ≠ z)
    (hvR_ne : ∀ r ∈ R, v0 ≠ r) (hvS_ne : ∀ s ∈ S, v0 ≠ s)
    (hR_sub_A : R ⊆ outSet G v0) (hR3 : R.card = 3) : HasHRCycles G 4 := by
  classical
  set A := outSet G v0
  set B := inSet G v0
  let Z : Finset V := univ \ (R ∪ S ∪ {v0})
  change R.card + S.card + Z.card + 1 = Fintype.card V at hZ_card
  change Z = B \ S at hZ_eq_BS
  change ∀ r ∈ R, ∀ z ∈ Z, r ≠ z at hRZ_ne
  change ∀ s ∈ S, ∀ z ∈ Z, s ≠ z at hSZ_ne
  change ∀ z ∈ Z, v0 ≠ z at hvZ_ne
  have hZ3 : Z.card = 3 := by omega
  -- R → S complete (9 arcs)!
  have hRS_comp : ∀ r ∈ R, ∀ s ∈ S, G.Adj r s := by
    have hsumR : ∑ r ∈ R, (outSet G r).card ≤ (crossEdges G R R).card + (crossEdges G R S).card := by
      rw [crossEdges_card_eq_sum_out, crossEdges_card_eq_sum_out, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      have hsub : outSet G r ⊆ R.filter (fun w => G.Adj r w) ∪ S.filter (fun w => G.Adj r w) := by
        intro w hw; have hrw := (Finset.mem_filter.mp hw).2
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwR, hrw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hbdry (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, r, hr, hrw⟩), hrw⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR_lo : 12 ≤ ∑ r ∈ R, (outSet G r).card := by
      calc 12 = ∑ _ ∈ R, 4 := by rw [Finset.sum_const, hR3]; rfl
        _ ≤ ∑ r ∈ R, (outSet G r).card := Finset.sum_le_sum fun r _ => hdeg r
    have hRR := oriented_internal_sum_le G hloop hori R; rw [hR3] at hRR
    have hRS_eq9 : (crossEdges G R S).card = 9 := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (R ×ˢ S))
      rw [Finset.card_product, hR3, hS3] at hle
      change (crossEdges G R S).card ≤ 9 at hle
      omega
    have hRS_full : crossEdges G R S = R ×ˢ S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_product, hR3, hS3, hRS_eq9])
    intro r hr s hs
    have hmem : (r, s) ∈ crossEdges G R S := by rw [hRS_full]; exact Finset.mem_product.mpr ⟨hr, hs⟩
    exact (Finset.mem_filter.mp hmem).2
  -- |B ∩ S| = 2, |A ∩ S| = 1!
  have hBS_card : (B ∩ S).card = 2 := by
    have := Finset.card_sdiff_add_card_inter B S; rw [← hZ_eq_BS, hZ3, hM5] at this; omega
  have hAS_card : (A ∩ S).card = 1 := by
    have hA_eq : A \ S = R := Finset.eq_of_subset_of_card_le hAsubR (by
      have hsub : A ∩ S ⊆ S \ (B ∩ S) := fun x hx => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hx).2, fun hB => Finset.disjoint_left.mp hAB_disj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hB).1⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hS3, hBS_card] at h1
      have h2 := Finset.card_sdiff_add_card_inter A S
      omega)
    have h2 := Finset.card_sdiff_add_card_inter A S; rw [hA_eq, hR3, hA4eq] at h2; omega
  obtain ⟨s0, hs0_eq⟩ := Finset.card_eq_one.mp hAS_card
  rcases Finset.mem_inter.mp (hs0_eq.symm ▸ Finset.mem_singleton_self s0) with ⟨hs0A, hs0S⟩
  obtain ⟨s1, s2, hs12, hBS_eq⟩ := Finset.card_eq_two.mp hBS_card
  have hs1_i : s1 ∈ B ∩ S := by rw [hBS_eq]; simp
  have hs2_i : s2 ∈ B ∩ S := by rw [hBS_eq]; simp
  rcases Finset.mem_inter.mp hs1_i with ⟨hs1B, hs1S⟩
  rcases Finset.mem_inter.mp hs2_i with ⟨hs2B, hs2S⟩
  have hs01 : s0 ≠ s1 := fun h => Finset.disjoint_left.mp hAB_disj hs0A (h ▸ hs1B)
  have hs02 : s0 ≠ s2 := fun h => Finset.disjoint_left.mp hAB_disj hs0A (h ▸ hs2B)
  -- s0 beats ≥ 2 vertices of Z (since s0 receives from R and v0, beats ≤ 2 in S)!
  have hs0_Z2 : 2 ≤ (Z.filter (fun z => G.Adj s0 z)).card := by
    have hsub : outSet G s0 ⊆ S.erase s0 ∪ Z.filter (fun z => G.Adj s0 z) := by
      intro w hw; have hsw := (Finset.mem_filter.mp hw).2
      by_cases hwZ : w ∈ Z
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwZ, hsw⟩)
      · have hwRS : w ∈ R ∪ S ∪ {v0} := by by_contra h; exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [Finset.mem_union, Finset.mem_singleton] at hwRS
        rcases hwRS with (hwR | hwS) | hwv
        · exact (hori w s0 (hRS_comp w hwR s0 hs0S) hsw).elim
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hloop s0 (h ▸ hsw), hwS⟩)
        · rw [hwv] at hsw; exact (hori v0 s0 (Finset.mem_filter.mp hs0A).2 hsw).elim
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hs0S, hS3] at hle
    have hs04 := hdeg s0; rw [outdegree_eq_outSet_card] at hs04; omega
  -- e_SZ ≥ 7 (so every z ∈ Z has indeg_S(z) ≥ 1) and e_ZR ≥ 4 (so ∃ z2 ∈ Z, r3 ∈ R, z2 → r3)!
  have heSZ_ge7 : 7 ≤ (crossEdges G S Z).card := by
    have hsumS : ∑ s ∈ S, (outSet G s).card ≤ (crossEdges G S S).card + (crossEdges G S Z).card + 2 := by
      have hS_eq : S = {s0, s1, s2} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        · rw [hS3]; simp [hs01, hs02, hs12]
      have hle_s : ∀ s ∈ S, (outSet G s).card ≤ (S.filter (fun w => G.Adj s w)).card +
          (Z.filter (fun z => G.Adj s z)).card + (if s = s0 then 0 else 1) := by
        intro s hs
        have hsub : outSet G s ⊆ S.filter (fun w => G.Adj s w) ∪ Z.filter (fun z => G.Adj s z) ∪
            (if s = s0 then ∅ else {v0}) := by
          intro w hw; have hsw := (Finset.mem_filter.mp hw).2
          by_cases hwZ : w ∈ Z
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwZ, hsw⟩))
          · have hwRS : w ∈ R ∪ S ∪ {v0} := by by_contra h; exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [Finset.mem_union, Finset.mem_singleton] at hwRS
            rcases hwRS with (hwR | hwS) | hwv
            · exact (hori w s (hRS_comp w hwR s hs) hsw).elim
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, hsw⟩))
            · split_ifs with hs0'
              · rw [hwv, hs0'] at hsw; exact (hori v0 s0 (Finset.mem_filter.mp hs0A).2 hsw).elim
              · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwv)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        split_ifs at h2 ⊢ <;> simp at h2 ⊢ <;> omega
      have hsum := Finset.sum_le_sum hle_s
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← crossEdges_card_eq_sum_out,
        ← crossEdges_card_eq_sum_out] at hsum
      have h3 : ∑ s ∈ S, (if s = s0 then 0 else 1) = 2 := by
        rw [hS_eq]; simp [hs01, hs02, hs12, hs01.symm, hs02.symm]
      omega
    have hS_lo : 12 ≤ ∑ s ∈ S, (outSet G s).card := by
      calc 12 = ∑ _ ∈ S, 4 := by rw [Finset.sum_const, hS3]; rfl
        _ ≤ ∑ s ∈ S, (outSet G s).card := Finset.sum_le_sum fun s _ => hdeg s
    have hSS := oriented_internal_sum_le G hloop hori S; rw [hS3] at hSS; omega
  have heZR_ge4 : 4 ≤ (crossEdges G Z R).card := by
    have hsumZ : ∑ z ∈ Z, (outSet G z).card ≤ (crossEdges G Z Z).card + (crossEdges G Z R).card +
        (crossEdges G Z S).card + 3 := by
      have hle_z : ∀ z ∈ Z, (outSet G z).card ≤ (Z.filter (fun w => G.Adj z w)).card +
          (R.filter (fun r => G.Adj z r)).card + (S.filter (fun s => G.Adj z s)).card + 1 := by
        intro z _
        have hsub : outSet G z ⊆ Z.filter (fun w => G.Adj z w) ∪ R.filter (fun r => G.Adj z r) ∪
            S.filter (fun s => G.Adj z s) ∪ {v0} := by
          intro w hw; have hzw := (Finset.mem_filter.mp hw).2
          by_cases hwZ : w ∈ Z
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwZ, hzw⟩)))
          · have hwRS : w ∈ R ∪ S ∪ {v0} := by by_contra h; exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [Finset.mem_union, Finset.mem_singleton] at hwRS
            rcases hwRS with (hwR | hwS) | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwR, hzw⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hzw⟩))
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h3 := h2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
        simp at h3; omega
      have hsum := Finset.sum_le_sum hle_z
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← crossEdges_card_eq_sum_out, ← crossEdges_card_eq_sum_out, ← crossEdges_card_eq_sum_out,
        Finset.sum_const, hZ3] at hsum
      simpa using hsum
    have hZ_lo : 12 ≤ ∑ z ∈ Z, (outSet G z).card := by
      calc 12 = ∑ _ ∈ Z, 4 := by rw [Finset.sum_const, hZ3]; rfl
        _ ≤ ∑ z ∈ Z, (outSet G z).card := Finset.sum_le_sum fun z _ => hdeg z
    have hZZ := oriented_internal_sum_le G hloop hori Z; rw [hZ3] at hZZ
    have hSZ_cross := oriented_cross_sum_le G hori S Z; rw [hS3, hZ3] at hSZ_cross
    omega
  -- Pick (z2, r3) with z2 ∈ Z, r3 ∈ R, z2 → r3!
  obtain ⟨⟨z2, r3⟩, hz2r3_mem⟩ := Finset.card_pos.mp (by omega : 0 < (crossEdges G Z R).card)
  rcases Finset.mem_filter.mp hz2r3_mem with ⟨hz2r3_p, hz2r3⟩
  rcases Finset.mem_product.mp hz2r3_p with ⟨hz2Z, hr3R⟩
  dsimp only at hz2Z hr3R hz2r3
  -- Pick z1 ∈ Z with z1 ≠ z2 and s0 → z1 (since s0 beats ≥ 2 of Z)!
  have hex_z1 : ∃ z1 ∈ Z, z1 ≠ z2 ∧ G.Adj s0 z1 := by
    have hsub : Z.filter (fun z => G.Adj s0 z) ⊆ insert z2 ((Z.erase z2).filter (fun z => G.Adj s0 z)) := by
      intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzZ, hsz⟩
      by_cases heq : z = z2
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, hzZ⟩, hsz⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < ((Z.erase z2).filter (fun z => G.Adj s0 z)).card)
    rcases Finset.mem_filter.mp hz1 with ⟨hz1e, hs0z1⟩
    exact ⟨z1, (Finset.mem_erase.mp hz1e).2, (Finset.mem_erase.mp hz1e).1, hs0z1⟩
  obtain ⟨z1, hz1Z, hz12, hs0z1⟩ := hex_z1
  -- Pick s ∈ S with s → z2 (since e_SZ ≥ 7 and the other 2 vertices of Z receive ≤ 6 from S)!
  have hex_s : ∃ s ∈ S, G.Adj s z2 := by
    by_contra hno; push Not at hno
    have hsum_in : (crossEdges G S Z).card = ∑ z ∈ Z, (S.filter (fun s => G.Adj s z)).card :=
      crossEdges_card_eq_sum_in G S Z
    have hle6 : ∑ z ∈ Z, (S.filter (fun s => G.Adj s z)).card ≤ 6 := by
      rw [← Finset.add_sum_erase _ _ hz2Z]
      have h0 : (S.filter (fun s => G.Adj s z2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun s hs => hno s hs
      have hrest : ∑ z ∈ Z.erase z2, (S.filter (fun s => G.Adj s z)).card ≤ ∑ _ ∈ Z.erase z2, 3 :=
        Finset.sum_le_sum fun z _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
      rw [Finset.sum_const, Finset.card_erase_of_mem hz2Z, hZ3] at hrest
      simp at hrest; omega
    omega
  obtain ⟨s, hsS, hsz2⟩ := hex_s
  -- Remaining two vertices of R: {r1, r2} = R.erase r3
  have hRrem : (R.erase r3).card = 2 := by rw [Finset.card_erase_of_mem hr3R, hR3]
  obtain ⟨r1, r2, hr12, hRrem_eq⟩ := Finset.card_eq_two.mp hRrem
  have hr1_e : r1 ∈ R.erase r3 := by rw [hRrem_eq]; simp
  have hr2_e : r2 ∈ R.erase r3 := by rw [hRrem_eq]; simp
  have hr1R : r1 ∈ R := (Finset.mem_erase.mp hr1_e).2
  have hr2R : r2 ∈ R := (Finset.mem_erase.mp hr2_e).2
  have hr13 : r1 ≠ r3 := (Finset.mem_erase.mp hr1_e).1
  have hr23 : r2 ≠ r3 := (Finset.mem_erase.mp hr2_e).1
  have hz1BS : z1 ∈ B \ S := hZ_eq_BS ▸ hz1Z
  have hz1v0 : G.Adj z1 v0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz1BS).1).2
  -- 4 HR cycles: [v0, s0, z1], [v0, r1, s1], [v0, r2, s2], [r3, s, z2]!
  refine hr_four_of_cycles
    (fun i : Fin [v0, s0, z1].length => ([v0, s0, z1])[i])
    (fun i : Fin [v0, r1, s1].length => ([v0, r1, s1])[i])
    (fun i : Fin [v0, r2, s2].length => ([v0, r2, s2])[i])
    (fun i : Fin [r3, s, z2].length => ([r3, s, z2])[i])
    (isDirectedCycle_three G (hvS_ne s0 hs0S) (hvZ_ne z1 hz1Z) (hSZ_ne s0 hs0S z1 hz1Z)
      (Finset.mem_filter.mp hs0A).2 hs0z1 hz1v0)
    (isDirectedCycle_three G (hvR_ne r1 hr1R) (hvS_ne s1 hs1S) (hRS_ne r1 hr1R s1 hs1S)
      (Finset.mem_filter.mp (hR_sub_A hr1R)).2 (hRS_comp r1 hr1R s1 hs1S) (Finset.mem_filter.mp hs1B).2)
    (isDirectedCycle_three G (hvR_ne r2 hr2R) (hvS_ne s2 hs2S) (hRS_ne r2 hr2R s2 hs2S)
      (Finset.mem_filter.mp (hR_sub_A hr2R)).2 (hRS_comp r2 hr2R s2 hs2S) (Finset.mem_filter.mp hs2B).2)
    (isDirectedCycle_three G (hRS_ne r3 hr3R s hsS) (hRZ_ne r3 hr3R z2 hz2Z) (hSZ_ne s hsS z2 hz2Z)
      (hRS_comp r3 hr3R s hsS) hsz2 hz2r3)
    ?_ ?_ ?_
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hf : ∀ u, (u = v0 ∨ u = r1 ∨ u = s1) → (u = v0 ∨ u = s0 ∨ u = z1) → u = v0 := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · rfl
      · rcases h with h | h | h
        · exact (hvR_ne r1 hr1R h.symm).elim
        · exact (hRS_ne r1 hr1R s0 hs0S h).elim
        · exact (hRZ_ne r1 hr1R z1 hz1Z h).elim
      · rcases h with h | h | h
        · exact (hvS_ne s1 hs1S h.symm).elim
        · exact (hs01 h.symm).elim
        · exact (hSZ_ne s1 hs1S z1 hz1Z h).elim
    exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hf : ∀ u, (u = v0 ∨ u = r2 ∨ u = s2) → ((u = v0 ∨ u = s0 ∨ u = z1) ∨ (u = v0 ∨ u = r1 ∨ u = s1)) → u = v0 := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · rfl
      · exfalso; rcases h with (h | h | h) | (h | h | h)
        · exact hvR_ne r2 hr2R h.symm
        · exact hRS_ne r2 hr2R s0 hs0S h
        · exact hRZ_ne r2 hr2R z1 hz1Z h
        · exact hvR_ne r2 hr2R h.symm
        · exact hr12 h.symm
        · exact hRS_ne r2 hr2R s1 hs1S h
      · exfalso; rcases h with (h | h | h) | (h | h | h)
        · exact hvS_ne s2 hs2S h.symm
        · exact hs02 h.symm
        · exact hSZ_ne s2 hs2S z1 hz1Z h
        · exact hvS_ne s2 hs2S h.symm
        · exact hRS_ne r1 hr1R s2 hs2S h.symm
        · exact hs12 h.symm
    exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hf : ∀ u, (u = r3 ∨ u = s ∨ u = z2) →
        (((u = v0 ∨ u = s0 ∨ u = z1) ∨ (u = v0 ∨ u = r1 ∨ u = s1)) ∨ (u = v0 ∨ u = r2 ∨ u = s2)) → u = s := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · exfalso; rcases h with ((h | h | h) | (h | h | h)) | (h | h | h)
        · exact hvR_ne r3 hr3R h.symm
        · exact hRS_ne r3 hr3R s0 hs0S h
        · exact hRZ_ne r3 hr3R z1 hz1Z h
        · exact hvR_ne r3 hr3R h.symm
        · exact hr13 h.symm
        · exact hRS_ne r3 hr3R s1 hs1S h
        · exact hvR_ne r3 hr3R h.symm
        · exact hr23 h.symm
        · exact hRS_ne r3 hr3R s2 hs2S h
      · rfl
      · exfalso; rcases h with ((h | h | h) | (h | h | h)) | (h | h | h)
        · exact hvZ_ne z2 hz2Z h.symm
        · exact hSZ_ne s0 hs0S z2 hz2Z h.symm
        · exact hz12 h.symm
        · exact hvZ_ne z2 hz2Z h.symm
        · exact hRZ_ne r1 hr1R z2 hz2Z h.symm
        · exact hSZ_ne s1 hs1S z2 hz2Z h.symm
        · exact hvZ_ne z2 hz2Z h.symm
        · exact hRZ_ne r2 hr2R z2 hz2Z h.symm
        · exact hSZ_ne s2 hs2S z2 hz2Z h.symm
    exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm

/-- Helper for `hr_k4_le10`: `M = 5`, `|R| = 4`, `|S| = 3`, `|Z| = 2`. -/
private lemma hr_k4_M5_R4 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 4 ≤ outdegree G v)
    (v0 : V) (R S : Finset V)
    (hbdry : outBoundary G R ⊆ S)
    (hZ_card : R.card + S.card + (univ \ (R ∪ S ∪ {v0})).card + 1 = Fintype.card V)
    (hM5 : (inSet G v0).card = 5) (hn10 : Fintype.card V = 10) (hA4eq : (outSet G v0).card = 4)
    (hZ_eq_BS : univ \ (R ∪ S ∪ {v0}) = inSet G v0 \ S) (hS3 : S.card = 3)
    (hRS_ne : ∀ r ∈ R, ∀ s ∈ S, r ≠ s) (hRZ_ne : ∀ r ∈ R, ∀ z ∈ univ \ (R ∪ S ∪ {v0}), r ≠ z)
    (hSZ_ne : ∀ s ∈ S, ∀ z ∈ univ \ (R ∪ S ∪ {v0}), s ≠ z) (hvZ_ne : ∀ z ∈ univ \ (R ∪ S ∪ {v0}), v0 ≠ z)
    (hvR_ne : ∀ r ∈ R, v0 ≠ r) (hvS_ne : ∀ s ∈ S, v0 ≠ s)
    (hR_sub_A : R ⊆ outSet G v0) (hR4 : R.card = 4) : HasHRCycles G 4 := by
  classical
  set A := outSet G v0
  set B := inSet G v0
  let Z : Finset V := univ \ (R ∪ S ∪ {v0})
  change R.card + S.card + Z.card + 1 = Fintype.card V at hZ_card
  change Z = B \ S at hZ_eq_BS
  change ∀ r ∈ R, ∀ z ∈ Z, r ≠ z at hRZ_ne
  change ∀ s ∈ S, ∀ z ∈ Z, s ≠ z at hSZ_ne
  change ∀ z ∈ Z, v0 ≠ z at hvZ_ne
  have hZ2 : Z.card = 2 := by omega
  have hR_eq_A : R = A := Finset.eq_of_subset_of_card_le hR_sub_A (by omega)
  have hS_sub_B : S ⊆ B := by
    have hBS_card : (B ∩ S).card = 3 := by
      have := Finset.card_sdiff_add_card_inter B S; rw [← hZ_eq_BS, hZ2, hM5] at this; omega
    have hBS_eq_S : B ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hBS_eq_S ▸ Finset.inter_subset_left
  -- e_RS ≥ 10 (≤ 2 missing pairs), e_SZ ≥ 4, e_ZR ≥ 3!
  have heRS_ge10 : 10 ≤ (crossEdges G R S).card := by
    have hsumR : ∑ r ∈ R, (outSet G r).card ≤ (crossEdges G R R).card + (crossEdges G R S).card := by
      rw [crossEdges_card_eq_sum_out, crossEdges_card_eq_sum_out, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      have hsub : outSet G r ⊆ R.filter (fun w => G.Adj r w) ∪ S.filter (fun w => G.Adj r w) := by
        intro w hw; have hrw := (Finset.mem_filter.mp hw).2
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwR, hrw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hbdry (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, r, hr, hrw⟩), hrw⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR_lo : 16 ≤ ∑ r ∈ R, (outSet G r).card := by
      calc 16 = ∑ _ ∈ R, 4 := by rw [Finset.sum_const, hR4]; rfl
        _ ≤ ∑ r ∈ R, (outSet G r).card := Finset.sum_le_sum fun r _ => hdeg r
    have hRR := oriented_internal_sum_le G hloop hori R; rw [hR4] at hRR; omega
  have heSZ_ge4 : 4 ≤ (crossEdges G S Z).card := by
    have hsumS : ∑ s ∈ S, (outSet G s).card ≤ (crossEdges G S S).card + (crossEdges G S R).card +
        (crossEdges G S Z).card + 3 := by
      have hle_s : ∀ s ∈ S, (outSet G s).card ≤ (S.filter (fun w => G.Adj s w)).card +
          (R.filter (fun r => G.Adj s r)).card + (Z.filter (fun z => G.Adj s z)).card + 1 := by
        intro s _
        have hsub : outSet G s ⊆ S.filter (fun w => G.Adj s w) ∪ R.filter (fun r => G.Adj s r) ∪
            Z.filter (fun z => G.Adj s z) ∪ {v0} := by
          intro w hw; have hsw := (Finset.mem_filter.mp hw).2
          by_cases hwZ : w ∈ Z
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwZ, hsw⟩))
          · have hwRS : w ∈ R ∪ S ∪ {v0} := by by_contra h; exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [Finset.mem_union, Finset.mem_singleton] at hwRS
            rcases hwRS with (hwR | hwS) | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwR, hsw⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, hsw⟩)))
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h3 := h2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
        simp at h3; omega
      have hsum := Finset.sum_le_sum hle_s
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← crossEdges_card_eq_sum_out, ← crossEdges_card_eq_sum_out, ← crossEdges_card_eq_sum_out,
        Finset.sum_const, hS3] at hsum
      simpa using hsum
    have hS_lo : 12 ≤ ∑ s ∈ S, (outSet G s).card := by
      calc 12 = ∑ _ ∈ S, 4 := by rw [Finset.sum_const, hS3]; rfl
        _ ≤ ∑ s ∈ S, (outSet G s).card := Finset.sum_le_sum fun s _ => hdeg s
    have hSS := oriented_internal_sum_le G hloop hori S; rw [hS3] at hSS
    have hRS_cr := oriented_cross_sum_le G hori R S; rw [hR4, hS3] at hRS_cr; omega
  have heZR_ge3 : 3 ≤ (crossEdges G Z R).card := by
    have hsumZ : ∑ z ∈ Z, (outSet G z).card ≤ (crossEdges G Z Z).card + (crossEdges G Z R).card +
        (crossEdges G Z S).card + 2 := by
      have hle_z : ∀ z ∈ Z, (outSet G z).card ≤ (Z.filter (fun w => G.Adj z w)).card +
          (R.filter (fun r => G.Adj z r)).card + (S.filter (fun s => G.Adj z s)).card + 1 := by
        intro z _
        have hsub : outSet G z ⊆ Z.filter (fun w => G.Adj z w) ∪ R.filter (fun r => G.Adj z r) ∪
            S.filter (fun s => G.Adj z s) ∪ {v0} := by
          intro w hw; have hzw := (Finset.mem_filter.mp hw).2
          by_cases hwZ : w ∈ Z
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwZ, hzw⟩)))
          · have hwRS : w ∈ R ∪ S ∪ {v0} := by by_contra h; exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [Finset.mem_union, Finset.mem_singleton] at hwRS
            rcases hwRS with (hwR | hwS) | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwR, hzw⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hzw⟩))
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h3 := h2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
        simp at h3; omega
      have hsum := Finset.sum_le_sum hle_z
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← crossEdges_card_eq_sum_out, ← crossEdges_card_eq_sum_out, ← crossEdges_card_eq_sum_out,
        Finset.sum_const, hZ2] at hsum
      simpa using hsum
    have hZ_lo : 8 ≤ ∑ z ∈ Z, (outSet G z).card := by
      calc 8 = ∑ _ ∈ Z, 4 := by rw [Finset.sum_const, hZ2]; rfl
        _ ≤ ∑ z ∈ Z, (outSet G z).card := Finset.sum_le_sum fun z _ => hdeg z
    have hZZ := oriented_internal_sum_le G hloop hori Z; rw [hZ2] at hZZ
    have hSZ_cr := oriented_cross_sum_le G hori S Z; rw [hS3, hZ2] at hSZ_cr; omega
  -- Find a 3-cycle (r4, s, z) ∈ R × S × Z!
  obtain ⟨z1, z2, hz12, hZ_eq2⟩ := Finset.card_eq_two.mp hZ2
  have hz1Z : z1 ∈ Z := by rw [hZ_eq2]; simp
  have hz2Z : z2 ∈ Z := by rw [hZ_eq2]; simp
  have haz_ge_bz : ∀ z ∈ Z, (S.filter (fun s => G.Adj s z)).card ≤ (R.filter (fun r => G.Adj z r)).card + 1 := by
    intro z hz
    have hsub : outSet G z ⊆ Z.erase z ∪ R.filter (fun r => G.Adj z r) ∪ S.filter (fun s => G.Adj z s) ∪ {v0} := by
      intro w hw; have hzw := (Finset.mem_filter.mp hw).2
      by_cases hwZ : w ∈ Z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun h => hloop z (h ▸ hzw), hwZ⟩)))
      · have hwRS : w ∈ R ∪ S ∪ {v0} := by by_contra h; exact hwZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [Finset.mem_union, Finset.mem_singleton] at hwRS
        rcases hwRS with (hwR | hwS) | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwR, hzw⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hzw⟩))
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h3 := h2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
    rw [Finset.card_erase_of_mem hz, hZ2, Finset.card_singleton] at h3
    have hdisj_S : Disjoint (S.filter (fun s => G.Adj z s)) (S.filter (fun s => G.Adj s z)) := by
      rw [Finset.disjoint_left]; intro s h1' h2'
      exact hori z s (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
    have hS_le : (S.filter (fun s => G.Adj z s)).card + (S.filter (fun s => G.Adj s z)).card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj_S]
      exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (by omega)
    have hz4 := hdeg z; rw [outdegree_eq_outSet_card] at hz4
    omega
  have hex_3cyc : ∃ r4 ∈ R, ∃ s ∈ S, ∃ z ∈ Z, G.Adj r4 s ∧ G.Adj s z ∧ G.Adj z r4 := by
    -- Count T = {(r, s, z) ∈ R × S × Z | s → z ∧ z → r}: |T| = a1*b1 + a2*b2 ≥ 6!
    -- Bad triples (where ¬(r → s)) ≤ (12 - e_RS) * 2 ≤ 4 < 6!
    let T := ((R ×ˢ S) ×ˢ Z).filter (fun p => G.Adj p.1.2 p.2 ∧ G.Adj p.2 p.1.1)
    let Bad := ((R ×ˢ S) ×ˢ Z).filter (fun p => ¬ G.Adj p.1.1 p.1.2)
    have hT_card : T.card = (R.filter (fun r => G.Adj z1 r)).card * (S.filter (fun s => G.Adj s z1)).card +
        (R.filter (fun r => G.Adj z2 r)).card * (S.filter (fun s => G.Adj s z2)).card := by
      have hT_sum : T.card = ∑ z ∈ Z, (R.filter (fun r => G.Adj z r)).card * (S.filter (fun s => G.Adj s z)).card := by
        have hprod : ∑ z ∈ Z, (R.filter (fun r => G.Adj z r)).card * (S.filter (fun s => G.Adj s z)).card =
            ∑ z ∈ Z, ((R.filter (fun r => G.Adj z r)) ×ˢ (S.filter (fun s => G.Adj s z))).card :=
          Finset.sum_congr rfl fun z _ => (Finset.card_product _ _).symm
        rw [hprod, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro ⟨⟨r, s⟩, z⟩ h; simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
          exact ⟨h.1.2, ⟨h.1.1.1, h.2.2⟩, ⟨h.1.1.2, h.2.1⟩⟩
        · intro ⟨⟨r1, s1⟩, z1'⟩ _ ⟨⟨r2, s2⟩, z2'⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.2.1 h.2.2) h.1
        · intro ⟨z, ⟨r, s⟩⟩ h; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at h
          exact ⟨((r, s), z), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.2.1.1, h.2.2.1⟩, h.1⟩, h.2.2.2, h.2.1.2⟩, rfl⟩
      rw [hT_sum, hZ_eq2, Finset.sum_pair hz12]
    have hT_ge6 : 6 ≤ T.card := by
      have ha_sum : 3 ≤ (R.filter (fun r => G.Adj z1 r)).card + (R.filter (fun r => G.Adj z2 r)).card := by
        have hZR_sum : (crossEdges G Z R).card = (R.filter (fun r => G.Adj z1 r)).card + (R.filter (fun r => G.Adj z2 r)).card := by
          rw [crossEdges_card_eq_sum_out, hZ_eq2, Finset.sum_pair hz12]
        omega
      have hb_sum : 4 ≤ (S.filter (fun s => G.Adj s z1)).card + (S.filter (fun s => G.Adj s z2)).card := by
        have hSZ_sum : (crossEdges G S Z).card = (S.filter (fun s => G.Adj s z1)).card + (S.filter (fun s => G.Adj s z2)).card := by
          rw [crossEdges_card_eq_sum_in, hZ_eq2, Finset.sum_pair hz12]
        omega
      have hb1_le : (S.filter (fun s => G.Adj s z1)).card ≤ 3 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
      have hb2_le : (S.filter (fun s => G.Adj s z2)).card ≤ 3 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
      rw [hT_card]
      exact arith_k4_triples ha_sum hb_sum hb1_le hb2_le (haz_ge_bz z1 hz1Z) (haz_ge_bz z2 hz2Z)
    have hBad_le4 : Bad.card ≤ 4 := by
      have hBad_eq : Bad.card = ((R ×ˢ S).filter (fun p => ¬ G.Adj p.1 p.2)).card * Z.card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun p _ => p) ?_ ?_ ?_
        · intro ⟨⟨r, s⟩, z⟩ h; simp only [Bad, Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
        · intro _ _ _ _ h; exact h
        · intro ⟨⟨r, s⟩, z⟩ h; simp only [Bad, Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨((r, s), z), ⟨⟨h.1.1, h.2⟩, h.1.2⟩, rfl⟩
      have hpart := Finset.card_filter_add_card_filter_not (s := R ×ˢ S) (p := fun p : V × V => G.Adj p.1 p.2)
      rw [Finset.card_product, hR4, hS3] at hpart
      change (crossEdges G R S).card + ((R ×ˢ S).filter (fun p => ¬ G.Adj p.1 p.2)).card = 12 at hpart
      rw [hBad_eq, hZ2]; omega
    have hpos : 0 < (T \ Bad).card := by
      have h1 : T.card ≤ (T \ Bad).card + Bad.card := by
        have hsub : T ⊆ (T \ Bad) ∪ Bad := fun p hp => by
          by_cases hB : p ∈ Bad; exact Finset.mem_union_right _ hB
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hB⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨⟨⟨r4, s⟩, z⟩, hp⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_sdiff.mp hp with ⟨hpT, hpNB⟩
    rcases Finset.mem_filter.mp hpT with ⟨hpProd, hsz, hzr4⟩
    rcases Finset.mem_product.mp hpProd with ⟨hRS_p, hzZ⟩
    rcases Finset.mem_product.mp hRS_p with ⟨hr4R, hsS⟩
    have hr4s : G.Adj r4 s := by
      by_contra hno
      exact hpNB (Finset.mem_filter.mpr ⟨hpProd, hno⟩)
    exact ⟨r4, hr4R, s, hsS, z, hzZ, hr4s, hsz, hzr4⟩
  obtain ⟨r4, hr4R, s, hsS, z, hzZ, hr4s, hsz, hzr4⟩ := hex_3cyc
  -- Remaining 3 vertices of R: {r1, r2, r3} = R.erase r4, matched to S = {s1, s2, s3} via matching_3x3_of_ge7!
  have hR3_rem : (R.erase r4).card = 3 := by rw [Finset.card_erase_of_mem hr4R, hR4]
  obtain ⟨r1, r2, r3, hr12, hr13, hr23, hRrem_eq⟩ := Finset.card_eq_three.mp hR3_rem
  obtain ⟨t1, t2, t3, ht12, ht13, ht23, hS_eq3⟩ := Finset.card_eq_three.mp hS3
  have hRS_rem_ge7 : 7 ≤ (((R.erase r4) ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
    have hsub : crossEdges G R S ⊆ ((R.erase r4) ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∪
        (({r4} : Finset V) ×ˢ S) := by
      intro ⟨r, w⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hprod, hrw⟩
      rcases Finset.mem_product.mp hprod with ⟨hrR, hwS⟩
      by_cases hrr4 : r = r4
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hrr4, hwS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hrr4, hrR⟩, hwS⟩, hrw⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_singleton, hS3] at hle; omega
  rw [hRrem_eq, hS_eq3] at hRS_rem_ge7
  obtain ⟨s1, s2, s3, hs_set, hs12, hs13, hs23, hr1s1, hr2s2, hr3s3⟩ :=
    matching_3x3_of_ge7 G.Adj hr12 hr13 hr23 ht12 ht13 ht23 hRS_rem_ge7
  have hr1_e : r1 ∈ R.erase r4 := by rw [hRrem_eq]; simp
  have hr2_e : r2 ∈ R.erase r4 := by rw [hRrem_eq]; simp
  have hr3_e : r3 ∈ R.erase r4 := by rw [hRrem_eq]; simp
  have hr1R : r1 ∈ R := (Finset.mem_erase.mp hr1_e).2
  have hr2R : r2 ∈ R := (Finset.mem_erase.mp hr2_e).2
  have hr3R : r3 ∈ R := (Finset.mem_erase.mp hr3_e).2
  have hr14 : r1 ≠ r4 := (Finset.mem_erase.mp hr1_e).1
  have hr24 : r2 ≠ r4 := (Finset.mem_erase.mp hr2_e).1
  have hr34 : r3 ≠ r4 := (Finset.mem_erase.mp hr3_e).1
  have hs1S : s1 ∈ S := by rw [hS_eq3, ← hs_set]; simp
  have hs2S : s2 ∈ S := by rw [hS_eq3, ← hs_set]; simp
  have hs3S : s3 ∈ S := by rw [hS_eq3, ← hs_set]; simp
  -- 4 HR cycles: [v0, r1, s1], [v0, r2, s2], [v0, r3, s3], [r4, s, z]!
  refine hr_four_of_cycles
    (fun i : Fin [v0, r1, s1].length => ([v0, r1, s1])[i])
    (fun i : Fin [v0, r2, s2].length => ([v0, r2, s2])[i])
    (fun i : Fin [v0, r3, s3].length => ([v0, r3, s3])[i])
    (fun i : Fin [r4, s, z].length => ([r4, s, z])[i])
    (isDirectedCycle_three G (hvR_ne r1 hr1R) (hvS_ne s1 hs1S) (hRS_ne r1 hr1R s1 hs1S)
      (Finset.mem_filter.mp (hR_sub_A hr1R)).2 hr1s1 (Finset.mem_filter.mp (hS_sub_B hs1S)).2)
    (isDirectedCycle_three G (hvR_ne r2 hr2R) (hvS_ne s2 hs2S) (hRS_ne r2 hr2R s2 hs2S)
      (Finset.mem_filter.mp (hR_sub_A hr2R)).2 hr2s2 (Finset.mem_filter.mp (hS_sub_B hs2S)).2)
    (isDirectedCycle_three G (hvR_ne r3 hr3R) (hvS_ne s3 hs3S) (hRS_ne r3 hr3R s3 hs3S)
      (Finset.mem_filter.mp (hR_sub_A hr3R)).2 hr3s3 (Finset.mem_filter.mp (hS_sub_B hs3S)).2)
    (isDirectedCycle_three G (hRS_ne r4 hr4R s hsS) (hRZ_ne r4 hr4R z hzZ) (hSZ_ne s hsS z hzZ)
      hr4s hsz hzr4)
    ?_ ?_ ?_
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hf : ∀ u, (u = v0 ∨ u = r2 ∨ u = s2) → (u = v0 ∨ u = r1 ∨ u = s1) → u = v0 := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · rfl
      · exfalso; rcases h with h | h | h
        · exact hvR_ne r2 hr2R h.symm
        · exact hr12 h.symm
        · exact hRS_ne r2 hr2R s1 hs1S h
      · exfalso; rcases h with h | h | h
        · exact hvS_ne s2 hs2S h.symm
        · exact hRS_ne r1 hr1R s2 hs2S h.symm
        · exact hs12 h.symm
    exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hf : ∀ u, (u = v0 ∨ u = r3 ∨ u = s3) → ((u = v0 ∨ u = r1 ∨ u = s1) ∨ (u = v0 ∨ u = r2 ∨ u = s2)) → u = v0 := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · rfl
      · exfalso; rcases h with (h | h | h) | (h | h | h)
        · exact hvR_ne r3 hr3R h.symm
        · exact hr13 h.symm
        · exact hRS_ne r3 hr3R s1 hs1S h
        · exact hvR_ne r3 hr3R h.symm
        · exact hr23 h.symm
        · exact hRS_ne r3 hr3R s2 hs2S h
      · exfalso; rcases h with (h | h | h) | (h | h | h)
        · exact hvS_ne s3 hs3S h.symm
        · exact hRS_ne r1 hr1R s3 hs3S h.symm
        · exact hs13 h.symm
        · exact hvS_ne s3 hs3S h.symm
        · exact hRS_ne r2 hr2R s3 hs3S h.symm
        · exact hs23 h.symm
    exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
  · intro x hx y hy
    rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at hx hy
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hf : ∀ u, (u = r4 ∨ u = s ∨ u = z) →
        (((u = v0 ∨ u = r1 ∨ u = s1) ∨ (u = v0 ∨ u = r2 ∨ u = s2)) ∨ (u = v0 ∨ u = r3 ∨ u = s3)) → u = s := by
      intro u hu h; rcases hu with hu | hu | hu <;> subst u
      · exfalso; rcases h with ((h | h | h) | (h | h | h)) | (h | h | h)
        · exact hvR_ne r4 hr4R h.symm
        · exact hr14 h.symm
        · exact hRS_ne r4 hr4R s1 hs1S h
        · exact hvR_ne r4 hr4R h.symm
        · exact hr24 h.symm
        · exact hRS_ne r4 hr4R s2 hs2S h
        · exact hvR_ne r4 hr4R h.symm
        · exact hr34 h.symm
        · exact hRS_ne r4 hr4R s3 hs3S h
      · rfl
      · exfalso; rcases h with ((h | h | h) | (h | h | h)) | (h | h | h)
        · exact hvZ_ne z hzZ h.symm
        · exact hRZ_ne r1 hr1R z hzZ h.symm
        · exact hSZ_ne s1 hs1S z hzZ h.symm
        · exact hvZ_ne z hzZ h.symm
        · exact hRZ_ne r2 hr2R z hzZ h.symm
        · exact hSZ_ne s2 hs2S z hzZ h.symm
        · exact hvZ_ne z hzZ h.symm
        · exact hRZ_ne r3 hr3R z hzZ h.symm
        · exact hSZ_ne s3 hs3S z hzZ h.symm
    exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm

/-- Complete proof of Hoang-Reed for `k = 4` on oriented graphs with `n ≤ 10`. -/
private theorem hr_k4_le10 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 10)
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 4 ≤ outdegree G v) :
    HasHRCycles G 4 := by
  classical
  have hn_ge9 : 9 ≤ Fintype.card V := by
    have h := oriented_subset_card_ge G hloop hori univ Finset.univ_nonempty 4
      (fun x _ => by
        have hx := hdeg x; unfold outdegree at hx; exact hx)
    rw [Finset.card_univ] at h; omega
  obtain ⟨v0, hM4, hMmax⟩ := exists_max_indeg G hdeg
  set A := outSet G v0 with hA_def
  set B := inSet G v0 with hB_def
  have hA4 : 4 ≤ A.card := hdeg v0
  have hAB_le : B.card + A.card + 1 ≤ Fintype.card V := oriented_indeg_add_outdeg_le G hloop hori v0
  have hM_le5 : B.card ≤ 5 := by omega
  rcases menger_flower_or_cut G hloop hdeg v0 with hok |
    ⟨R, S, hRne, hv0R, hv0S, hdisj_RS, hdisj_RB, hAsubR, hSlt, hbdry, hRdeg⟩
  · exact hok
  -- Define Z = univ \ (R ∪ S ∪ {v0})
  let Z : Finset V := univ \ (R ∪ S ∪ {v0})
  have hRS_sub : R ∪ S ∪ {v0} ⊆ univ := Finset.subset_univ _
  have hRS_card : (R ∪ S ∪ {v0}).card = R.card + S.card + 1 := by
    have h1 : Disjoint (R ∪ S) ({v0} : Finset V) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]; push Not; exact ⟨hv0R, hv0S⟩
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hdisj_RS, Finset.card_singleton]
  have hZ_card : R.card + S.card + Z.card + 1 = Fintype.card V := by
    have h1 := Finset.card_sdiff_of_subset hRS_sub
    change Z.card = univ.card - (R ∪ S ∪ {v0}).card at h1
    rw [Finset.card_univ, hRS_card] at h1
    have hle := Finset.card_le_card hRS_sub
    rw [Finset.card_univ, hRS_card] at hle
    omega
  have hR_lb : 2 * (4 - S.card) + 1 ≤ R.card :=
    oriented_subset_card_ge G hloop hori R hRne (4 - S.card) hRdeg
  have hBS_sub_Z : B \ S ⊆ Z := by
    intro b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbS⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton]
    rintro ((hbR | hbS') | hbv)
    · exact Finset.disjoint_left.mp hdisj_RB hbR hbB
    · exact hbS hbS'
    · exact hloop b (hbv ▸ (Finset.mem_filter.mp hbB).2)
  have hZ_ge_BS : B.card - S.card ≤ Z.card := by
    have h1 : B.card ≤ (B \ S).card + S.card := by
      have hsub : B ⊆ (B \ S) ∪ S := fun x hx => by
        by_cases hxS : x ∈ S; exact Finset.mem_union_right _ hxS
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_le_card hBS_sub_Z
    omega
  have hZ_pos : 1 ≤ Z.card := by omega
  -- Every in-neighbor of every z ∈ Z lies in S ∪ Z!
  have hZ_in_SZ : ∀ z ∈ Z, inSet G z ⊆ S ∪ Z := by
    intro z hzZ x hx
    have hxz : G.Adj x z := (Finset.mem_filter.mp hx).2
    have hz_not : z ∉ R ∪ S ∪ {v0} := (Finset.mem_sdiff.mp hzZ).2
    simp only [Finset.mem_union, Finset.mem_singleton] at hz_not
    push Not at hz_not
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [Finset.mem_union, Finset.mem_singleton]
      rintro ((hxR | hxS') | rfl)
      · exact hz_not.1.2 (hbdry (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_not.1.1⟩, x, hxR, hxz⟩))
      · exact hxS hxS'
      · exact hz_not.1.1 (hAsubR (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩, hz_not.1.2⟩))
  -- Split by M = B.card = 4 vs M = B.card = 5!
  by_cases hM4eq : B.card = 4
  · exact hr_k4_M4 G hn hloop hori hdeg v0 hMmax R S hv0R hv0S hdisj_RS hAsubR hSlt hbdry
      hRdeg hZ_card hR_lb hBS_sub_Z hZ_pos hZ_in_SZ hM4eq
  · -- Case M = B.card = 5 (forces n = 10, |A| = 4, V = {v0} ⊔ A ⊔ B, Z = B \ S, |S| = 3, |R| ∈ {3, 4})!
    have hM5 : B.card = 5 := by omega
    have hn10 : Fintype.card V = 10 := by omega
    have hA4eq : A.card = 4 := by omega
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro u hA hB
      exact hori v0 u (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
    have hV_part : univ = {v0} ∪ A ∪ B := by
      have hsub : {v0} ∪ A ∪ B ⊆ (univ : Finset V) := Finset.subset_univ _
      have hd1 : Disjoint ({v0} : Finset V) A :=
        Finset.disjoint_singleton_left.mpr fun h => hloop v0 (Finset.mem_filter.mp h).2
      have hd2 : Disjoint ({v0} ∪ A) B := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_singleton_left.mpr fun h => hloop v0 (Finset.mem_filter.mp h).2, hAB_disj⟩
      have hcard : ({v0} ∪ A ∪ B).card = 10 := by
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton, hA4eq, hM5]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, hn10, hcard])).symm
    have hZ_eq_BS : Z = B \ S := by
      refine (Finset.eq_of_subset_of_card_le hBS_sub_Z ?_).symm
      have hsub : Z ⊆ B \ S := by
        intro z hz
        have hznot := (Finset.mem_sdiff.mp hz).2
        simp only [Finset.mem_union, Finset.mem_singleton] at hznot; push Not at hznot
        have hzV : z ∈ {v0} ∪ A ∪ B := hV_part ▸ Finset.mem_univ z
        simp only [Finset.mem_union, Finset.mem_singleton] at hzV
        rcases hzV with (hzv | hzA) | hzB
        · exact (hznot.2 hzv).elim
        · exact (hznot.1.1 (hAsubR (Finset.mem_sdiff.mpr ⟨hzA, hznot.1.2⟩))).elim
        · exact Finset.mem_sdiff.mpr ⟨hzB, hznot.1.2⟩
      exact Finset.card_le_card hsub
    have hS3 : S.card = 3 := by omega
    have hR34 : R.card = 3 ∨ R.card = 4 := by omega
    have hRS_ne : ∀ r ∈ R, ∀ s ∈ S, r ≠ s := fun r hr s hs h => Finset.disjoint_left.mp hdisj_RS hr (h ▸ hs)
    have hRZ_ne : ∀ r ∈ R, ∀ z ∈ Z, r ≠ z := fun r hr z hz h =>
      (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hr))
    have hSZ_ne : ∀ s ∈ S, ∀ z ∈ Z, s ≠ z := fun s hs z hz h =>
      (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hs))
    have hvZ_ne : ∀ z ∈ Z, v0 ≠ z := fun z hz h => (Finset.mem_sdiff.mp hz).2 (h ▸ by simp)
    have hvR_ne : ∀ r ∈ R, v0 ≠ r := fun r hr h => hv0R (h ▸ hr)
    have hvS_ne : ∀ s ∈ S, v0 ≠ s := fun s hs h => hv0S (h ▸ hs)
    have hR_sub_A : R ⊆ A := by
      intro r hr
      have hrV : r ∈ {v0} ∪ A ∪ B := hV_part ▸ Finset.mem_univ r
      simp only [Finset.mem_union, Finset.mem_singleton] at hrV
      rcases hrV with (rfl | hrA) | hrB
      · exact (hv0R hr).elim
      · exact hrA
      · exact (Finset.disjoint_left.mp hdisj_RB hr hrB).elim
    rcases hR34 with hR3 | hR4
    · exact hr_k4_M5_R3 G hloop hori hdeg v0 R S hv0R hv0S hAsubR hbdry hZ_card
        hM5 hn10 hA4eq hAB_disj hZ_eq_BS hS3 hRS_ne hRZ_ne hSZ_ne hvZ_ne hvR_ne hvS_ne hR_sub_A hR3
    · exact hr_k4_M5_R4 G hloop hori hdeg v0 R S hbdry hZ_card
        hM5 hn10 hA4eq hZ_eq_BS hS3 hRS_ne hRZ_ne hSZ_ne hvZ_ne hvR_ne hvS_ne hR_sub_A hR4

/-! ### Stage 2C: Case `k = 3` (`7 ≤ n ≤ 10`, Oriented) and Final Reduction -/

/-- Helper: lift a simple path in `indDigraph G W` to a list in `V` inside `W`. -/
private lemma lift_sub_path {V : Type} {G : Digraph V} {W : Finset V}
    {A B : Finset {x : V // x ∈ W}} {p : List {x : V // x ∈ W}}
    (hp : IsABPath (indDigraph G W) A B p) :
    ∃ (q : List V) (hq : q ≠ []),
      q.Nodup ∧ q.IsChain G.Adj ∧ (∀ z ∈ q, z ∈ W) ∧
      (∀ z ∈ q, ∃ u ∈ p, u.1 = z) ∧
      q.head hq = (p.head hp.1).1 ∧ q.getLast hq = (p.getLast hp.1).1 := by
  obtain ⟨hne, hnd, hch, _, _⟩ := hp
  let q := p.map Subtype.val
  have hq : q ≠ [] := mt List.map_eq_nil_iff.mp hne
  refine ⟨q, hq, hnd.map Subtype.val_injective, ?_, ?_, ?_, ?_, ?_⟩
  · exact (List.isChain_map (f := Subtype.val) (R := G.Adj)).mpr hch
  · intro z hz; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz; exact u.2
  · intro z hz; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact ⟨u, hu, rfl⟩
  · exact List.head_map _
  · exact List.getLast_map _

/-- Helper: convert `X` having `|outBoundary G X| ≤ 1` (`|X| ≤ n - 4`, `k = 3`) into `HasHRCycles G 3`. -/
private lemma hr_k3_of_f1 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 10)
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 3 ≤ outdegree G v)
    (X : Finset V) (hXne : X.Nonempty) (hXle : X.card + 4 ≤ Fintype.card V)
    (hXbd : (outBoundary G X).card ≤ 1) :
    HasHRCycles G 3 := by
  classical
  have hXdeg2 : ∀ x ∈ X, 2 ≤ (X.filter (fun y => G.Adj x y)).card := by
    intro x hx
    have hsub : outSet G x ⊆ X.filter (fun y => G.Adj x y) ∪ outBoundary G X := by
      intro y hy; have hxy := (Finset.mem_filter.mp hy).2
      by_cases hyX : y ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyX, hxy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyX⟩, x, hx, hxy⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
  have hX_ge5 : 5 ≤ X.card := oriented_subset_card_ge G hloop hori X hXne 2 hXdeg2
  have hX_le6 : X.card ≤ 6 := by omega
  have : Nonempty {x : V // x ∈ X} := ⟨⟨hXne.choose, hXne.choose_spec⟩⟩
  have hX_hr2 : HasHRCycles (indDigraph G X) 2 :=
    hr_k2 X.card {x : V // x ∈ X} (indDigraph G X) (Fintype.card_coe X)
      (fun x => hloop x.1) (fun x => by rw [indDigraph_outdegree]; exact hXdeg2 x.1 x.2)
  let Y : Finset V := univ \ X
  have hdisj_XY : Disjoint X Y := Finset.disjoint_sdiff
  -- If G[Y] has a cycle, disjoint union gives 3 HR cycles!
  by_cases hYcyc : ∃ (ℓ : ℕ) (c : Fin ℓ → {x : V // x ∈ Y}), IsDirectedCycle (indDigraph G Y) c
  · obtain ⟨ℓ, c, hc⟩ := hYcyc
    exact hr_disjoint_union hdisj_XY hX_hr2 (hr_one_of_cycle c hc)
  -- Otherwise G[Y] is a DAG! Also outBoundary G X cannot be empty (else |X| ≥ 7).
  have hbd_ne : (outBoundary G X).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hXdeg3 : ∀ x ∈ X, 3 ≤ (X.filter (fun y => G.Adj x y)).card := by
      intro x hx
      have hsub : outSet G x ⊆ X.filter (fun y => G.Adj x y) := by
        intro y hy; have hxy := (Finset.mem_filter.mp hy).2
        by_cases hyX : y ∈ X
        · exact Finset.mem_filter.mpr ⟨hyX, hxy⟩
        · exfalso
          have : y ∈ outBoundary G X := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyX⟩, x, hx, hxy⟩
          rw [hemp] at this; exact Finset.notMem_empty y this
      have := Finset.card_le_card hsub; have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
    have := oriented_subset_card_ge G hloop hori X hXne 3 hXdeg3
    omega
  have hbd_card1 : (outBoundary G X).card = 1 := by
    have := Finset.card_pos.mpr hbd_ne; omega
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hbd_card1
  have hs_mem : s ∈ outBoundary G X := hs_eq.symm ▸ Finset.mem_singleton_self s
  have hsY : s ∈ Y := (Finset.mem_filter.mp hs_mem).1
  obtain ⟨w, p, hp, hwY, hwsink, hpnd, hpch, hph, hpl, hpsub⟩ :=
    dag_path_to_sink G hloop Y hYcyc hsY
  -- Every out-neighbor of w lies in X!
  let W_out : Finset V := X.filter (fun x => G.Adj w x)
  let X_in : Finset V := X.filter (fun x => G.Adj x s)
  have hWout_ge3 : 3 ≤ W_out.card := by
    have hsub : outSet G w ⊆ W_out := by
      intro x hx; have hwx := (Finset.mem_filter.mp hx).2
      by_cases hxX : x ∈ X
      · exact Finset.mem_filter.mpr ⟨hxX, hwx⟩
      · exact (hwsink x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxX⟩) hwx).elim
    have := Finset.card_le_card hsub; have hw3 := hdeg w; rw [outdegree_eq_outSet_card] at hw3; omega
  have hXin_pos : 1 ≤ X_in.card := by
    obtain ⟨x, hxX, hxs⟩ := (Finset.mem_filter.mp hs_mem).2
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hxs⟩⟩
  -- Subcase A: ∃ x ∈ W_out ∩ X_in (w → x → s →_p w)
  by_cases hinter : (W_out ∩ X_in).Nonempty
  · obtain ⟨x, hx⟩ := hinter
    rcases Finset.mem_inter.mp hx with ⟨hxW, hxI⟩
    have hxX : x ∈ X := (Finset.mem_filter.mp hxW).1
    have hwx : G.Adj w x := (Finset.mem_filter.mp hxW).2
    have hxs : G.Adj x s := (Finset.mem_filter.mp hxI).2
    have hcyc_xp := isDirectedCycle_append_paths G [x] p (List.cons_ne_nil _ _) hp
      (by simp) hpnd (by simp) hpch
      (fun z hz hzp => by
        simp only [List.mem_singleton] at hz; subst hz
        exact Finset.disjoint_left.mp hdisj_XY hxX (hpsub z hzp))
      (by simpa [hph] using hxs) (by simpa [hpl] using hwx)
    refine hr_append_cycle (X : Set V) (hr_ind_to_subset hX_hr2) _ hcyc_xp ?_
    intro a ha b hb
    rw [range_getElem_eq_set] at ha hb
    have h_is_x : ∀ u, u ∈ [x] ++ p → u ∈ X → u = x := fun u hup huX => by
      rcases List.mem_append.mp hup with h1 | h2
      · simp only [List.mem_singleton] at h1; exact h1
      · exact (Finset.disjoint_left.mp hdisj_XY huX (hpsub u h2)).elim
    exact (h_is_x a ha.1 ha.2).trans (h_is_x b hb.1 hb.2).symm
  -- Subcase B: Disjoint W_out X_in! Forces |X| = 6, |W_out| = 3, |X_in| = 3, 6-tournament!
  have hdisj_WI : Disjoint W_out X_in := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp hinter)
  have hnot_in_deg3 : ∀ x ∈ X \ X_in, 3 ≤ (X.filter (fun y => G.Adj x y)).card := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxNI⟩
    have hxs : ¬ G.Adj x s := fun h => hxNI (Finset.mem_filter.mpr ⟨hxX, h⟩)
    have hsub : outSet G x ⊆ X.filter (fun y => G.Adj x y) := by
      intro y hy; have hxy := (Finset.mem_filter.mp hy).2
      by_cases hyX : y ∈ X
      · exact Finset.mem_filter.mpr ⟨hyX, hxy⟩
      · exfalso
        have hybd : y ∈ outBoundary G X := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyX⟩, x, hxX, hxy⟩
        rw [hs_eq, Finset.mem_singleton] at hybd
        exact hxs (hybd ▸ hxy)
    have := Finset.card_le_card hsub; have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
  have hWout_sub : W_out ⊆ X \ X_in := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, Finset.disjoint_left.mp hdisj_WI hx⟩
  have hX_sdiff_ge3 : 3 ≤ (X \ X_in).card := hWout_ge3.trans (Finset.card_le_card hWout_sub)
  have hX_in_sub : X_in ⊆ X := Finset.filter_subset _ _
  have hpart_X : (X \ X_in).card + X_in.card = X.card := Finset.card_sdiff_add_card_eq_card hX_in_sub
  have hsum_X : 2 * X.card + (X \ X_in).card ≤ (crossEdges G X X).card := by
    rw [crossEdges_card_eq_sum_out, ← Finset.sum_sdiff hX_in_sub]
    have h1 : ∑ x ∈ X \ X_in, 3 ≤ ∑ x ∈ X \ X_in, (X.filter (fun y => G.Adj x y)).card :=
      Finset.sum_le_sum hnot_in_deg3
    have h2 : ∑ x ∈ X_in, 2 ≤ ∑ x ∈ X_in, (X.filter (fun y => G.Adj x y)).card :=
      Finset.sum_le_sum fun x hx => hXdeg2 x (hX_in_sub hx)
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2
    omega
  have hXX_le := oriented_internal_sum_le G hloop hori X
  have hX6 : X.card = 6 := by
    by_contra hne6
    have hX5 : X.card = 5 := by omega
    rw [hX5] at hXX_le; omega
  rw [hX6] at hXX_le
  have hWout3 : W_out.card = 3 := by
    have := Finset.card_le_card hWout_sub; omega
  have hXin3 : X_in.card = 3 := by omega
  have hWout_eq : W_out = X \ X_in := Finset.eq_of_subset_of_card_le hWout_sub (by omega)
  have hXX_eq15 : (crossEdges G X X).card = 15 := by omega
  -- G[X] is a tournament on 6 vertices!
  have hX_tourn : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v ∨ G.Adj v u := by
    intro u hu v hv huv
    by_contra hnone; push Not at hnone
    let E1 := crossEdges G X X
    let E2 := (X ×ˢ X).filter (fun q : V × V => G.Adj q.2 q.1)
    let Off := (X ×ˢ X).filter (fun q : V × V => q.1 ≠ q.2)
    have hE2 : E2.card = E1.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [E1, E2, crossEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ h; simp only [E1, E2, crossEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨(b, a), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    have hd : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      exact hori a b (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsub : E1 ∪ E2 ⊆ Off.erase (u, v) := by
      intro ⟨a, b⟩ h
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hnone.1 (Finset.mem_filter.mp h1).2
        · exact hnone.2 (Finset.mem_filter.mp h2).2
      · rcases Finset.mem_union.mp h with h1 | h2
        · rcases Finset.mem_filter.mp h1 with ⟨hp', hadj⟩
          exact Finset.mem_filter.mpr ⟨hp', fun heq => by change a = b at heq; subst heq; exact hloop a hadj⟩
        · rcases Finset.mem_filter.mp h2 with ⟨hp', hadj⟩
          exact Finset.mem_filter.mpr ⟨hp', fun heq => by change a = b at heq; subst heq; exact hloop a hadj⟩
    have hOff30 : Off.card = 30 := by
      let Diag := (X ×ˢ X).filter (fun q : V × V => q.1 = q.2)
      have hDiag : Diag.card = 6 := by
        rw [← hX6]
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro ⟨a, b⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
        · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
          exact Prod.ext heq ((Finset.mem_filter.mp h1).2.symm.trans (heq.trans (Finset.mem_filter.mp h2).2))
        · intro a ha; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
      have hpart := Finset.card_filter_add_card_filter_not (s := X ×ˢ X) (p := fun q : V × V => q.1 = q.2)
      rw [Finset.card_product, hX6] at hpart
      change Diag.card + Off.card = 36 at hpart; omega
    have huv_Off : (u, v) ∈ Off := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hE2, Finset.card_erase_of_mem huv_Off, hOff30] at hle
    change E1.card = 15 at hXX_eq15; omega
  -- Exact internal outdegrees in X: W_out has outdeg_X = 3, X_in has outdeg_X = 2!
  have hWout_deg3 : ∀ z ∈ W_out, (X.filter (fun u => G.Adj z u)).card = 3 := by
    intro z hz
    have hge := hnot_in_deg3 z (hWout_eq ▸ hz)
    by_contra hne3
    have hgt : 3 < (X.filter (fun u => G.Adj z u)).card := by omega
    have h1 : ∑ _ ∈ W_out, 3 < ∑ x ∈ W_out, (X.filter (fun u => G.Adj x u)).card :=
      Finset.sum_lt_sum (fun x hx => hnot_in_deg3 x (hWout_eq ▸ hx)) ⟨z, hz, hgt⟩
    have h2 : ∑ _ ∈ X_in, 2 ≤ ∑ x ∈ X_in, (X.filter (fun u => G.Adj x u)).card :=
      Finset.sum_le_sum fun x hx => hXdeg2 x (hX_in_sub hx)
    have htot := crossEdges_card_eq_sum_out G X X
    rw [← Finset.sum_sdiff hX_in_sub, ← hWout_eq] at htot
    simp only [Finset.sum_const, smul_eq_mul, hWout3, hXin3] at h1 h2
    omega
  have hXin_deg2 : ∀ y ∈ X_in, (X.filter (fun u => G.Adj y u)).card = 2 := by
    intro y hy
    have hge := hXdeg2 y (hX_in_sub hy)
    by_contra hne2
    have hgt : 2 < (X.filter (fun u => G.Adj y u)).card := by omega
    have h1 : ∑ _ ∈ W_out, 3 ≤ ∑ x ∈ W_out, (X.filter (fun u => G.Adj x u)).card :=
      Finset.sum_le_sum fun x hx => hnot_in_deg3 x (hWout_eq ▸ hx)
    have h2 : ∑ _ ∈ X_in, 2 < ∑ x ∈ X_in, (X.filter (fun u => G.Adj x u)).card :=
      Finset.sum_lt_sum (fun x hx => hXdeg2 x (hX_in_sub hx)) ⟨y, hy, hgt⟩
    have htot := crossEdges_card_eq_sum_out G X X
    rw [← Finset.sum_sdiff hX_in_sub, ← hWout_eq] at htot
    simp only [Finset.sum_const, smul_eq_mul, hWout3, hXin3] at h1 h2
    omega
  -- Check if some y1 ∈ X_in beats the other 2 vertices of X_in (i.e. G[X_in] transitive)!
  by_cases htransY : ∃ y1 ∈ X_in, (X_in.filter (fun u => G.Adj y1 u)).card = 2
  · obtain ⟨y1, hy1I, hy1_2⟩ := htransY
    have hy1X : y1 ∈ X := hX_in_sub hy1I
    have hX'_deg2 : ∀ u ∈ X.erase y1, 2 ≤ ((X.erase y1).filter (fun v => G.Adj u v)).card := by
      intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hu_ne, huX⟩
      by_cases huW : u ∈ W_out
      · have h3 := hWout_deg3 u huW
        have hsub : X.filter (fun v => G.Adj u v) ⊆ insert y1 ((X.erase y1).filter (fun v => G.Adj u v)) := by
          intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvX, huv⟩
          by_cases hvy : v = y1
          · exact Finset.mem_insert.mpr (Or.inl hvy)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvy, hvX⟩, huv⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
      · have huI : u ∈ X_in := by
          by_contra huNI; exact huW (hWout_eq.symm ▸ Finset.mem_sdiff.mpr ⟨huX, huNI⟩)
        have hy1_eq : X_in.filter (fun v => G.Adj y1 v) = X_in.erase y1 :=
          Finset.eq_of_subset_of_card_le
            (fun v hv => Finset.mem_erase.mpr ⟨fun h => hloop y1 (h ▸ (Finset.mem_filter.mp hv).2), (Finset.mem_filter.mp hv).1⟩)
            (by rw [Finset.card_erase_of_mem hy1I, hXin3, hy1_2])
        have hy1u : G.Adj y1 u := (Finset.mem_filter.mp (show u ∈ X_in.filter (fun v => G.Adj y1 v) by
          rw [hy1_eq]; exact Finset.mem_erase.mpr ⟨hu_ne, huI⟩)).2
        have hsub : X.filter (fun v => G.Adj u v) ⊆ (X.erase y1).filter (fun v => G.Adj u v) := by
          intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvX, huv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hvX⟩, huv⟩
          intro hvy; exact hori y1 u hy1u (hvy ▸ huv)
        have := Finset.card_le_card hsub; have := hXin_deg2 u huI; omega
    obtain ⟨z1, hz1W⟩ := Finset.card_pos.mp (by omega : 0 < W_out.card)
    have hz1X : z1 ∈ X := (Finset.mem_filter.mp hz1W).1
    have hz1_ne_y1 : z1 ≠ y1 := fun h => Finset.disjoint_left.mp hdisj_WI hz1W (h ▸ hy1I)
    have hz1y1 : G.Adj z1 y1 := by
      -- y1 has outdeg_X = 2 and beats 2 in X_in, so y1 beats NO vertex of W_out!
      have hy1_eq : X.filter (fun v => G.Adj y1 v) = X_in.filter (fun v => G.Adj y1 v) :=
        (Finset.eq_of_subset_of_card_le
          (fun v hv => Finset.mem_filter.mpr ⟨hX_in_sub (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
          (by rw [hy1_2, hXin_deg2 y1 hy1I])).symm
      rcases hX_tourn z1 hz1X y1 hy1X hz1_ne_y1 with h | h
      · exact h
      · exfalso
        have hz1_in : z1 ∈ X_in.filter (fun v => G.Adj y1 v) :=
          hy1_eq ▸ Finset.mem_filter.mpr ⟨hz1X, h⟩
        exact Finset.disjoint_left.mp hdisj_WI hz1W (Finset.mem_filter.mp hz1_in).1
    have : Nonempty {x : V // x ∈ X.erase y1} := ⟨⟨z1, Finset.mem_erase.mpr ⟨hz1_ne_y1, hz1X⟩⟩⟩
    have hX'_hr2 : HasHRCycles (indDigraph G (X.erase y1)) 2 :=
      hr_k2 (X.erase y1).card {x : V // x ∈ X.erase y1} (indDigraph G (X.erase y1)) (Fintype.card_coe _)
        (fun x => hloop x.1) (fun x => by rw [indDigraph_outdegree]; exact hX'_deg2 x.1 x.2)
    have hcyc_z1y1 := isDirectedCycle_append_paths G [z1, y1] p (List.cons_ne_nil _ _) hp
      (by simp [hz1_ne_y1]) hpnd (by simp [hz1y1]) hpch
      (fun u hu hup => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_XY hz1X (hpsub u hup)
        · exact Finset.disjoint_left.mp hdisj_XY hy1X (hpsub u hup))
      (by simpa [hph] using (Finset.mem_filter.mp hy1I).2)
      (by simpa [hpl] using (Finset.mem_filter.mp hz1W).2)
    refine hr_append_cycle ((X.erase y1 : Finset V) : Set V) (hr_ind_to_subset hX'_hr2) _ hcyc_z1y1 ?_
    intro a ha b hb
    rw [range_getElem_eq_set] at ha hb
    have hf : ∀ u, u ∈ [z1, y1] ++ p → u ∈ X.erase y1 → u = z1 := fun u hup huE => by
      rcases List.mem_append.mp hup with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h1 | h1
        · exact h1
        · exact ((Finset.mem_erase.mp huE).1 h1).elim
      · exact (Finset.disjoint_left.mp hdisj_XY (Finset.mem_erase.mp huE).2 (hpsub u h2)).elim
    exact (hf a ha.1 ha.2).trans (hf b hb.1 hb.2).symm
  -- Otherwise G[X_in] is a 3-cycle!
  push Not at htransY
  have hXin_deg1 : ∀ y ∈ X_in, (X_in.filter (fun u => G.Adj y u)).card = 1 := by
    have hle1 : ∀ y ∈ X_in, (X_in.filter (fun u => G.Adj y u)).card ≤ 1 := fun y hy => by
      have hsub : X_in.filter (fun u => G.Adj y u) ⊆ X_in.erase y :=
        fun u hu => Finset.mem_erase.mpr ⟨fun h => hloop y (h ▸ (Finset.mem_filter.mp hu).2), (Finset.mem_filter.mp hu).1⟩
      have hle2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy, hXin3] at hle2
      have hne2 := htransY y hy; omega
    have hsum3 : (crossEdges G X_in X_in).card = 3 := by
      have hle := oriented_internal_sum_le G hloop hori X_in; rw [hXin3] at hle
      -- G[X_in] is a 3-tournament so exactly 3 arcs!
      obtain ⟨y1, y2, y3, h12, h13, h23, hIeq⟩ := Finset.card_eq_three.mp hXin3
      have hy1 : y1 ∈ X_in := by rw [hIeq]; simp
      have hy2 : y2 ∈ X_in := by rw [hIeq]; simp
      have hy3 : y3 ∈ X_in := by rw [hIeq]; simp
      have he12 : (if G.Adj y1 y2 then 1 else 0) + (if G.Adj y2 y1 then 1 else 0) = 1 := by
        rcases hX_tourn y1 (hX_in_sub hy1) y2 (hX_in_sub hy2) h12 with h | h
        · simp [h, hori y1 y2 h]
        · simp [h, hori y2 y1 h]
      have he13 : (if G.Adj y1 y3 then 1 else 0) + (if G.Adj y3 y1 then 1 else 0) = 1 := by
        rcases hX_tourn y1 (hX_in_sub hy1) y3 (hX_in_sub hy3) h13 with h | h
        · simp [h, hori y1 y3 h]
        · simp [h, hori y3 y1 h]
      have he23 : (if G.Adj y2 y3 then 1 else 0) + (if G.Adj y3 y2 then 1 else 0) = 1 := by
        rcases hX_tourn y2 (hX_in_sub hy2) y3 (hX_in_sub hy3) h23 with h | h
        · simp [h, hori y2 y3 h]
        · simp [h, hori y3 y2 h]
      have hsum_eq : (crossEdges G X_in X_in).card =
          (if G.Adj y1 y2 then 1 else 0) + (if G.Adj y2 y1 then 1 else 0) +
          ((if G.Adj y1 y3 then 1 else 0) + (if G.Adj y3 y1 then 1 else 0)) +
          ((if G.Adj y2 y3 then 1 else 0) + (if G.Adj y3 y2 then 1 else 0)) := by
        unfold crossEdges
        rw [hIeq, Finset.card_filter, Finset.sum_product]
        have h1n : y1 ∉ ({y2, y3} : Finset V) := by simp [h12, h13]
        have h2n : y2 ∉ ({y3} : Finset V) := by simp [h23]
        rw [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_singleton]
        simp only [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_singleton, hloop, ↓reduceIte]
        omega
      omega
    intro y hy; by_contra hne1
    have hlt1 : (X_in.filter (fun u => G.Adj y u)).card < 1 := by have := hle1 y hy; omega
    have hsum_lt : ∑ x ∈ X_in, (X_in.filter (fun u => G.Adj x u)).card < ∑ _ ∈ X_in, 1 :=
      Finset.sum_lt_sum hle1 ⟨y, hy, hlt1⟩
    rw [← crossEdges_card_eq_sum_out, hsum3, Finset.sum_const, hXin3] at hsum_lt; simp at hsum_lt
  have hXin_to_Wout1 : ∀ y ∈ X_in, (W_out.filter (fun z => G.Adj y z)).card = 1 := by
    intro y hy
    have hpart : X.filter (fun u => G.Adj y u) =
        X_in.filter (fun u => G.Adj y u) ∪ W_out.filter (fun u => G.Adj y u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨huX, hyu⟩
        by_cases huI : u ∈ X_in
        · exact Or.inl ⟨huI, hyu⟩
        · exact Or.inr ⟨hWout_eq.symm ▸ Finset.mem_sdiff.mpr ⟨huX, huI⟩, hyu⟩
      · rintro (⟨huI, hyu⟩ | ⟨huW, hyu⟩)
        · exact ⟨hX_in_sub huI, hyu⟩
        · exact ⟨(Finset.mem_filter.mp huW).1, hyu⟩
    have hd : Disjoint (X_in.filter (fun u => G.Adj y u)) (W_out.filter (fun u => G.Adj y u)) :=
      hdisj_WI.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h2 := hXin_deg2 y hy
    rw [hpart, Finset.card_union_of_disjoint hd, hXin_deg1 y hy] at h2; omega
  -- Split by whether G[W_out] is a 3-cycle or transitive!
  obtain ⟨z1, z2, z3, hz12, hz13, hz23, hWeq⟩ := Finset.card_eq_three.mp hWout3
  have hz1W : z1 ∈ W_out := by rw [hWeq]; simp
  have hz2W : z2 ∈ W_out := by rw [hWeq]; simp
  have hz3W : z3 ∈ W_out := by rw [hWeq]; simp
  have hWX_ne : ∀ z ∈ W_out, ∀ y ∈ X_in, z ≠ y := fun z hz y hy h => Finset.disjoint_left.mp hdisj_WI hz (h ▸ hy)
  by_cases hWtrans : ∃ u ∈ W_out, (W_out.filter (fun v => G.Adj u v)).card = 2
  · -- Sub-subcase B2: G[W_out] is transitive (u1 → u2, u1 → u3, u2 → u3)!
    obtain ⟨u1, hu1W, hu1_2⟩ := hWtrans
    have hrem2 : (W_out.erase u1).card = 2 := by rw [Finset.card_erase_of_mem hu1W, hWout3]
    obtain ⟨a, b, hab, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have ha_e : a ∈ W_out.erase u1 := by rw [hrem_eq]; simp
    have hb_e : b ∈ W_out.erase u1 := by rw [hrem_eq]; simp
    have haW : a ∈ W_out := (Finset.mem_erase.mp ha_e).2
    have hbW : b ∈ W_out := (Finset.mem_erase.mp hb_e).2
    have hau1 : a ≠ u1 := (Finset.mem_erase.mp ha_e).1
    have hbu1 : b ≠ u1 := (Finset.mem_erase.mp hb_e).1
    have hu1_beats : ∀ v ∈ W_out.erase u1, G.Adj u1 v := by
      have heq : W_out.filter (fun v => G.Adj u1 v) = W_out.erase u1 :=
        Finset.eq_of_subset_of_card_le
          (fun v hv => Finset.mem_erase.mpr ⟨fun h => hloop u1 (h ▸ (Finset.mem_filter.mp hv).2), (Finset.mem_filter.mp hv).1⟩)
          (by rw [Finset.card_erase_of_mem hu1W, hWout3, hu1_2])
      intro v hv; exact (Finset.mem_filter.mp (heq.symm ▸ hv)).2
    have hex_u23 : ∃ u2 u3 : V, u2 ∈ W_out ∧ u3 ∈ W_out ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
        G.Adj u1 u2 ∧ G.Adj u1 u3 ∧ G.Adj u2 u3 := by
      rcases hX_tourn a (Finset.mem_filter.mp haW).1 b (Finset.mem_filter.mp hbW).1 hab with h | h
      · exact ⟨a, b, haW, hbW, hau1.symm, hbu1.symm, hab, hu1_beats a ha_e, hu1_beats b hb_e, h⟩
      · exact ⟨b, a, hbW, haW, hbu1.symm, hau1.symm, hab.symm, hu1_beats b hb_e, hu1_beats a ha_e, h⟩
    obtain ⟨u2, u3, hu2W, hu3W, hu12, hu13, hu23, hadj12, hadj13, hadj23⟩ := hex_u23
    have hW_u : W_out = {u1, u2, u3} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hWout3]; simp [hu12, hu13, hu23]
    -- u3 beats ALL 3 of X_in; u1 beats 1 of X_in (loses to 2); u2 beats 2 of X_in!
    have hu3_all : ∀ y ∈ X_in, G.Adj u3 y := by
      have hsub : X.filter (fun v => G.Adj u3 v) ⊆ X_in := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvX, hu3v⟩
        by_contra hvNI
        have hvW : v ∈ W_out := hWout_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hvX, hvNI⟩
        rw [hW_u] at hvW; simp only [Finset.mem_insert, Finset.mem_singleton] at hvW
        rcases hvW with hv' | hv' | hv'
        · rw [hv'] at hu3v; exact hori u1 u3 hadj13 hu3v
        · rw [hv'] at hu3v; exact hori u2 u3 hadj23 hu3v
        · rw [hv'] at hu3v; exact hloop u3 hu3v
      have heq : X.filter (fun v => G.Adj u3 v) = X_in :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hXin3, hWout_deg3 u3 hu3W])
      intro y hy; exact (Finset.mem_filter.mp (heq.symm ▸ hy)).2
    have hu1_in_card : (X_in.filter (fun y => G.Adj y u1)).card = 2 := by
      have hpart : X.filter (fun v => G.Adj u1 v) =
          W_out.filter (fun v => G.Adj u1 v) ∪ X_in.filter (fun v => G.Adj u1 v) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hvX, hv⟩
          by_cases hvI : v ∈ X_in
          · exact Or.inr ⟨hvI, hv⟩
          · exact Or.inl ⟨hWout_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hvX, hvI⟩, hv⟩
        · rintro (⟨hvW, hv⟩ | ⟨hvI, hv⟩)
          · exact ⟨(Finset.mem_filter.mp hvW).1, hv⟩
          · exact ⟨hX_in_sub hvI, hv⟩
      have hd := hdisj_WI.mono (Finset.filter_subset (fun v => G.Adj u1 v) W_out)
        (Finset.filter_subset (fun v => G.Adj u1 v) X_in)
      have h3 := hWout_deg3 u1 hu1W
      rw [hpart, Finset.card_union_of_disjoint hd, hu1_2] at h3
      have hpart2 : X_in = X_in.filter (fun y => G.Adj u1 y) ∪ X_in.filter (fun y => G.Adj y u1) := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hy; rcases hX_tourn u1 (Finset.mem_filter.mp hu1W).1 y (hX_in_sub hy) (hWX_ne u1 hu1W y hy) with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      have hd2 : Disjoint (X_in.filter (fun y => G.Adj u1 y)) (X_in.filter (fun y => G.Adj y u1)) := by
        rw [Finset.disjoint_left]; intro y h1 h2; exact hori u1 y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hc := hXin3; rw [hpart2, Finset.card_union_of_disjoint hd2] at hc; omega
    obtain ⟨y1, y2, hy12, hY12_eq⟩ := Finset.card_eq_two.mp hu1_in_card
    have hy1_f : y1 ∈ X_in.filter (fun y => G.Adj y u1) := by rw [hY12_eq]; simp
    have hy2_f : y2 ∈ X_in.filter (fun y => G.Adj y u1) := by rw [hY12_eq]; simp
    rcases Finset.mem_filter.mp hy1_f with ⟨hy1I, hy1u1⟩
    rcases Finset.mem_filter.mp hy2_f with ⟨hy2I, hy2u1⟩
    have hYrem : (X_in \ {y1, y2}).card = 1 := by
      have hsub : ({y1, y2} : Finset V) ⊆ X_in := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hXin3]; simp [hy12]
    obtain ⟨y3, hy3_eq⟩ := Finset.card_eq_one.mp hYrem
    rcases Finset.mem_sdiff.mp (hy3_eq.symm ▸ Finset.mem_singleton_self y3) with ⟨hy3I, hy3_not12⟩
    have hy13 : y1 ≠ y3 := fun h => hy3_not12 (by rw [← h]; simp)
    have hy23 : y2 ≠ y3 := fun h => hy3_not12 (by rw [← h]; simp)
    -- u2 beats ≥ 2 of X_in, so u2 beats y1 OR y2!
    have hu2_I2 : 2 ≤ (X_in.filter (fun y => G.Adj u2 y)).card := by
      have hsub : X.filter (fun v => G.Adj u2 v) ⊆ {u3} ∪ X_in.filter (fun y => G.Adj u2 y) := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvX, hu2v⟩
        by_cases hvI : v ∈ X_in
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvI, hu2v⟩)
        · have hvW : v ∈ W_out := hWout_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hvX, hvI⟩
          rw [hW_u] at hvW; simp only [Finset.mem_insert, Finset.mem_singleton] at hvW
          rcases hvW with hv' | hv' | hv'
          · rw [hv'] at hu2v; exact (hori u1 u2 hadj12 hu2v).elim
          · rw [hv'] at hu2v; exact (hloop u2 hu2v).elim
          · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hv')
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton, hWout_deg3 u2 hu2W] at hle; omega
    have hex_u2y : (G.Adj u2 y1) ∨ (G.Adj u2 y2) := by
      by_contra hno; push Not at hno
      have hsub : X_in.filter (fun y => G.Adj u2 y) ⊆ {y3} := by
        intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyI, hu2y⟩
        by_cases h1 : y = y1; · rw [h1] at hu2y; exact (hno.1 hu2y).elim
        by_cases h2 : y = y2; · rw [h2] at hu2y; exact (hno.2 hu2y).elim
        have : y ∈ X_in \ {y1, y2} := Finset.mem_sdiff.mpr ⟨hyI, by simp [h1, h2]⟩
        rw [hy3_eq] at this; exact this
      have := Finset.card_le_card hsub; simp at this; omega
    have hex_ord : ∃ ya yb : V, ya ∈ X_in ∧ yb ∈ X_in ∧ ya ≠ yb ∧ ya ≠ y3 ∧ yb ≠ y3 ∧
        G.Adj ya u1 ∧ G.Adj yb u1 ∧ G.Adj u2 ya := by
      rcases hex_u2y with h | h
      · exact ⟨y1, y2, hy1I, hy2I, hy12, hy13, hy23, hy1u1, hy2u1, h⟩
      · exact ⟨y2, y1, hy2I, hy1I, hy12.symm, hy23, hy13, hy2u1, hy1u1, h⟩
    obtain ⟨ya, yb, hyaI, hybI, hyab, hya3, hyb3, hyau1, hybu1, hu2ya⟩ := hex_ord
    have hcyc2 := isDirectedCycle_append_paths G [u3, y3] p (List.cons_ne_nil _ _) hp
      (by simp [hWX_ne u3 hu3W y3 hy3I]) hpnd (by simp [hu3_all y3 hy3I]) hpch
      (fun u hu hup => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_XY (Finset.mem_filter.mp hu3W).1 (hpsub u hup)
        · exact Finset.disjoint_left.mp hdisj_XY (hX_in_sub hy3I) (hpsub u hup))
      (by simpa [hph] using (Finset.mem_filter.mp hy3I).2)
      (by simpa [hpl] using (Finset.mem_filter.mp hu3W).2)
    refine hr_three_of_cycles
      (fun i : Fin [ya, u1, u2].length => ([ya, u1, u2])[i])
      (fun i : Fin [yb, u1, u3].length => ([yb, u1, u3])[i])
      (fun i : Fin ([u3, y3] ++ p).length => ([u3, y3] ++ p)[i])
      (isDirectedCycle_three G (hWX_ne u1 hu1W ya hyaI).symm (hWX_ne u2 hu2W ya hyaI).symm hu12 hyau1 hadj12 hu2ya)
      (isDirectedCycle_three G (hWX_ne u1 hu1W yb hybI).symm (hWX_ne u3 hu3W yb hybI).symm hu13 hybu1 hadj13 (hu3_all yb hybI))
      hcyc2 ?_ ?_
    · intro x hx y hy
      rw [range_getElem_eq_set, range_getElem_eq_set] at hx hy
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      have hf : ∀ u, (u = yb ∨ u = u1 ∨ u = u3) → (u = ya ∨ u = u1 ∨ u = u2) → u = u1 := by
        intro u hu h; rcases hu with hu | hu | hu <;> subst u
        · exfalso; rcases h with h | h | h
          · exact hyab h.symm
          · exact hWX_ne u1 hu1W yb hybI h.symm
          · exact hWX_ne u2 hu2W yb hybI h.symm
        · rfl
        · exfalso; rcases h with h | h | h
          · exact hWX_ne u3 hu3W ya hyaI h
          · exact hu13 h.symm
          · exact hu23 h.symm
      exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
    · intro x hx y hy
      rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at hx hy
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx hy
      have hf : ∀ u, ((u = u3 ∨ u = y3) ∨ u ∈ p) →
          ((u = ya ∨ u = u1 ∨ u = u2) ∨ (u = yb ∨ u = u1 ∨ u = u3)) → u = u3 := by
        intro u hu h
        rcases hu with (hu | hu) | hup
        · exact hu
        · subst u; exfalso; rcases h with (h | h | h) | (h | h | h)
          · exact hya3 h.symm
          · exact hWX_ne u1 hu1W y3 hy3I h.symm
          · exact hWX_ne u2 hu2W y3 hy3I h.symm
          · exact hyb3 h.symm
          · exact hWX_ne u1 hu1W y3 hy3I h.symm
          · exact hWX_ne u3 hu3W y3 hy3I h.symm
        · exfalso
          have huX : u ∈ X := by
            rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl)
            · exact hX_in_sub hyaI
            · exact (Finset.mem_filter.mp hu1W).1
            · exact (Finset.mem_filter.mp hu2W).1
            · exact hX_in_sub hybI
            · exact (Finset.mem_filter.mp hu1W).1
            · exact (Finset.mem_filter.mp hu3W).1
          exact Finset.disjoint_left.mp hdisj_XY huX (hpsub u hup)
      exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
  · -- Sub-subcase B1: G[W_out] is a 3-cycle!
    push Not at hWtrans
    -- G[W_out] has a 3-cycle [u1, u2, u3] and G[X_in] has a 3-cycle [y1, y2, y3]!
    have hW_deg1 : ∀ z ∈ W_out, (W_out.filter (fun v => G.Adj z v)).card = 1 := by
      have hle1 : ∀ z ∈ W_out, (W_out.filter (fun v => G.Adj z v)).card ≤ 1 := fun z hz => by
        have hsub : W_out.filter (fun v => G.Adj z v) ⊆ W_out.erase z :=
          fun v hv => Finset.mem_erase.mpr ⟨fun h => hloop z (h ▸ (Finset.mem_filter.mp hv).2), (Finset.mem_filter.mp hv).1⟩
        have hle2 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hz, hWout3] at hle2
        have hne2 := hWtrans z hz; omega
      have hsum3 : (crossEdges G W_out W_out).card = 3 := by
        have he12 : (if G.Adj z1 z2 then 1 else 0) + (if G.Adj z2 z1 then 1 else 0) = 1 := by
          rcases hX_tourn z1 (Finset.mem_filter.mp hz1W).1 z2 (Finset.mem_filter.mp hz2W).1 hz12 with h | h
          · simp [h, hori z1 z2 h]
          · simp [h, hori z2 z1 h]
        have he13 : (if G.Adj z1 z3 then 1 else 0) + (if G.Adj z3 z1 then 1 else 0) = 1 := by
          rcases hX_tourn z1 (Finset.mem_filter.mp hz1W).1 z3 (Finset.mem_filter.mp hz3W).1 hz13 with h | h
          · simp [h, hori z1 z3 h]
          · simp [h, hori z3 z1 h]
        have he23 : (if G.Adj z2 z3 then 1 else 0) + (if G.Adj z3 z2 then 1 else 0) = 1 := by
          rcases hX_tourn z2 (Finset.mem_filter.mp hz2W).1 z3 (Finset.mem_filter.mp hz3W).1 hz23 with h | h
          · simp [h, hori z2 z3 h]
          · simp [h, hori z3 z2 h]
        unfold crossEdges
        rw [hWeq, Finset.card_filter, Finset.sum_product]
        have h1n : z1 ∉ ({z2, z3} : Finset V) := by simp [hz12, hz13]
        have h2n : z2 ∉ ({z3} : Finset V) := by simp [hz23]
        rw [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_singleton]
        simp only [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_singleton, hloop, ↓reduceIte]
        omega
      intro z hz; by_contra hne1
      have hlt1 : (W_out.filter (fun v => G.Adj z v)).card < 1 := by have := hle1 z hz; omega
      have hsum_lt : ∑ x ∈ W_out, (W_out.filter (fun v => G.Adj x v)).card < ∑ _ ∈ W_out, 1 :=
        Finset.sum_lt_sum hle1 ⟨z, hz, hlt1⟩
      rw [← crossEdges_card_eq_sum_out, hsum3, Finset.sum_const, hWout3] at hsum_lt; simp at hsum_lt
    -- Extract the 3-cycle on W_out!
    have : Nonempty {x : V // x ∈ W_out} := ⟨⟨z1, hz1W⟩⟩
    obtain ⟨ℓW, cW, hcW⟩ := exists_cycle_of_deg_ge1 (indDigraph G W_out) (fun x => hloop x.1)
      (fun x => by rw [indDigraph_outdegree, hW_deg1 x.1 x.2])
    -- Extract a directed edge y1 → y2 in X_in, and y3 = remaining vertex of X_in!
    obtain ⟨y1, hy1I⟩ := Finset.card_pos.mp (by omega : 0 < X_in.card)
    obtain ⟨y2, hy2_f⟩ := Finset.card_pos.mp (by rw [hXin_deg1 y1 hy1I]; omega)
    rcases Finset.mem_filter.mp hy2_f with ⟨hy2I, hy1y2⟩
    have hy12 : y1 ≠ y2 := fun h => hloop y1 (h ▸ hy1y2)
    have hYrem : (X_in \ {y1, y2}).card = 1 := by
      have hsub : ({y1, y2} : Finset V) ⊆ X_in := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hXin3]; simp [hy12]
    obtain ⟨y3, hy3_eq⟩ := Finset.card_eq_one.mp hYrem
    rcases Finset.mem_sdiff.mp (hy3_eq.symm ▸ Finset.mem_singleton_self y3) with ⟨hy3I, hy3_not12⟩
    have hy13 : y1 ≠ y3 := fun h => hy3_not12 (by rw [← h]; simp)
    have hy23 : y2 ≠ y3 := fun h => hy3_not12 (by rw [← h]; simp)
    -- Pick za ∈ W_out with y2 → za! Then za beats the other 2 of X_in, in particular za → y1!
    obtain ⟨za, hza_f⟩ := Finset.card_pos.mp (by rw [hXin_to_Wout1 y2 hy2I]; omega)
    rcases Finset.mem_filter.mp hza_f with ⟨hzaW, hy2za⟩
    have hza_X2 : (X_in.filter (fun y => G.Adj za y)).card = 2 := by
      have hpart : X.filter (fun v => G.Adj za v) =
          W_out.filter (fun v => G.Adj za v) ∪ X_in.filter (fun v => G.Adj za v) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hvX, hv⟩
          by_cases hvI : v ∈ X_in
          · exact Or.inr ⟨hvI, hv⟩
          · exact Or.inl ⟨hWout_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hvX, hvI⟩, hv⟩
        · rintro (⟨hvW, hv⟩ | ⟨hvI, hv⟩)
          · exact ⟨(Finset.mem_filter.mp hvW).1, hv⟩
          · exact ⟨hX_in_sub hvI, hv⟩
      have hd := hdisj_WI.mono (Finset.filter_subset (fun v => G.Adj za v) W_out)
        (Finset.filter_subset (fun v => G.Adj za v) X_in)
      have h3 := hWout_deg3 za hzaW
      rw [hpart, Finset.card_union_of_disjoint hd, hW_deg1 za hzaW] at h3; omega
    have hzay1 : G.Adj za y1 := by
      have hsub : X_in.filter (fun y => G.Adj za y) ⊆ X_in.erase y2 :=
        fun y hy => Finset.mem_erase.mpr ⟨fun h => hori y2 za hy2za (h ▸ (Finset.mem_filter.mp hy).2), (Finset.mem_filter.mp hy).1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hy2I, hXin3, hza_X2])
      exact (Finset.mem_filter.mp (show y1 ∈ X_in.filter (fun y => G.Adj za y) by
        rw [heq]; exact Finset.mem_erase.mpr ⟨hy12, hy1I⟩)).2
    -- Pick zb ∈ W_out.erase za with zb → y3! (Since y3 beats only 1 vertex of W_out, and W_out.erase za has 2 vertices!)
    have hex_zb : ∃ zb ∈ W_out.erase za, G.Adj zb y3 := by
      have hnot_sub : ¬ (W_out.erase za ⊆ W_out.filter (fun z => G.Adj y3 z)) := fun hsub => by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hzaW, hWout3, hXin_to_Wout1 y3 hy3I] at this; omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨zb, hzb_e, hzb_not⟩ := hnot_sub
      have hzbW : zb ∈ W_out := (Finset.mem_erase.mp hzb_e).2
      have hno_y3zb : ¬ G.Adj y3 zb := fun h => hzb_not (Finset.mem_filter.mpr ⟨hzbW, h⟩)
      rcases hX_tourn zb (Finset.mem_filter.mp hzbW).1 y3 (hX_in_sub hy3I) (hWX_ne zb hzbW y3 hy3I) with h | h
      · exact ⟨zb, hzb_e, h⟩
      · exact (hno_y3zb h).elim
    obtain ⟨zb, hzb_e, hzby3⟩ := hex_zb
    have hzbW : zb ∈ W_out := (Finset.mem_erase.mp hzb_e).2
    have hcyc0 : IsDirectedCycle G (fun i : Fin ℓW => (cW i).1) := by
      obtain ⟨h2, hinj, hstep⟩ := hcW
      exact ⟨h2, Subtype.val_injective.comp hinj, fun i => hstep i⟩
    have hcyc2 := isDirectedCycle_append_paths G [zb, y3] p (List.cons_ne_nil _ _) hp
      (by simp [hWX_ne zb hzbW y3 hy3I]) hpnd (by simp [hzby3]) hpch
      (fun u hu hup => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_XY (Finset.mem_filter.mp hzbW).1 (hpsub u hup)
        · exact Finset.disjoint_left.mp hdisj_XY (hX_in_sub hy3I) (hpsub u hup))
      (by simpa [hph] using (Finset.mem_filter.mp hy3I).2)
      (by simpa [hpl] using (Finset.mem_filter.mp hzbW).2)
    refine hr_three_of_cycles
      (fun i : Fin ℓW => (cW i).1)
      (fun i : Fin [za, y1, y2].length => ([za, y1, y2])[i])
      (fun i : Fin ([zb, y3] ++ p).length => ([zb, y3] ++ p)[i])
      hcyc0
      (isDirectedCycle_three G (hWX_ne za hzaW y1 hy1I) (hWX_ne za hzaW y2 hy2I) hy12 hzay1 hy1y2 hy2za)
      hcyc2 ?_ ?_
    · intro x hx y hy
      rw [range_getElem_eq_set] at hx hy
      have hf : ∀ u, u ∈ Set.range (fun i : Fin ℓW => (cW i).1) → u ∈ ({v | v ∈ [za, y1, y2]} : Set V) → u = za := by
        intro u huW huL
        obtain ⟨i, rfl⟩ := huW
        have hmemW : (cW i).1 ∈ W_out := (cW i).2
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at huL
        rcases huL with h | h | h
        · exact h
        · exact (hWX_ne _ hmemW y1 hy1I h).elim
        · exact (hWX_ne _ hmemW y2 hy2I h).elim
      exact (hf x hx.2 hx.1).trans (hf y hy.2 hy.1).symm
    · intro x hx y hy
      rw [range_getElem_eq_set, range_getElem_eq_set] at hx hy
      have hf : ∀ u, u ∈ ({v | v ∈ [zb, y3] ++ p} : Set V) →
          u ∈ Set.range (fun i : Fin ℓW => (cW i).1) ∪ ({v | v ∈ [za, y1, y2]} : Set V) → u = zb := by
        intro u huL huU
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at huL
        rcases huL with (h | h) | hup
        · exact h
        · exfalso; rcases huU with ⟨i, hi⟩ | h1
          · exact hWX_ne _ (cW i).2 y3 hy3I (hi.trans h)
          · simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with h1 | h1 | h1
            · exact hWX_ne za hzaW y3 hy3I (h1.symm.trans h)
            · exact hy13 (h1.symm.trans h)
            · exact hy23 (h1.symm.trans h)
        · exfalso
          have huX : u ∈ X := by
            rcases huU with ⟨i, rfl⟩ | h1
            · exact (Finset.mem_filter.mp (cW i).2).1
            · simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl | rfl
              · exact (Finset.mem_filter.mp hzaW).1
              · exact hX_in_sub hy1I
              · exact hX_in_sub hy2I
          exact Finset.disjoint_left.mp hdisj_XY huX (hpsub u hup)
      exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm

/-- Helper: if `|R| = 3` and `|outBoundary G R| = 2` (and no `f ≤ 1` cut of size `≤ n - 4`),
then `HasHRCycles G 3`. Works for all `7 ≤ n ≤ 10`. -/
private lemma hr_k3_of_R3 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 10)
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 3 ≤ outdegree G v)
    (hno_f1 : ∀ X : Finset V, X.Nonempty → X.card + 4 ≤ Fintype.card V → 2 ≤ (outBoundary G X).card)
    (R : Finset V) (hR3 : R.card = 3) (hRbd2 : (outBoundary G R).card = 2) :
    HasHRCycles G 3 := by
  classical
  set S := outBoundary G R
  let W : Finset V := univ \ R
  have hdisj_RW : Disjoint R W := Finset.disjoint_sdiff
  have hW_card : W.card + 3 = Fintype.card V := by
    have := Finset.card_sdiff_of_subset (Finset.subset_univ R)
    change W.card = univ.card - R.card at this
    rw [Finset.card_univ, hR3] at this
    have hle : R.card ≤ Fintype.card V := by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ R)
    omega
  have hS_sub_W : S ⊆ W := fun s hs => (Finset.mem_filter.mp hs).1
  -- R → S is complete (6 arcs) and every r ∈ R has outdeg_R(r) = 1!
  have hRS_comp : ∀ r ∈ R, ∀ s ∈ S, G.Adj r s := by
    have hsumR : ∑ r ∈ R, (outSet G r).card ≤ (crossEdges G R R).card + (crossEdges G R S).card := by
      rw [crossEdges_card_eq_sum_out, crossEdges_card_eq_sum_out, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      have hsub : outSet G r ⊆ R.filter (fun w => G.Adj r w) ∪ S.filter (fun w => G.Adj r w) := by
        intro w hw; have hrw := (Finset.mem_filter.mp hw).2
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwR, hrw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, r, hr, hrw⟩, hrw⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR_lo : 9 ≤ ∑ r ∈ R, (outSet G r).card := by
      calc 9 = ∑ _ ∈ R, 3 := by rw [Finset.sum_const, hR3]; rfl
        _ ≤ ∑ r ∈ R, (outSet G r).card := Finset.sum_le_sum fun r _ => hdeg r
    have hRR := oriented_internal_sum_le G hloop hori R; rw [hR3] at hRR
    have hRS_eq6 : (crossEdges G R S).card = 6 := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (R ×ˢ S))
      rw [Finset.card_product, hR3, hRbd2] at hle
      change (crossEdges G R S).card ≤ 6 at hle; omega
    have hRS_full : crossEdges G R S = R ×ˢ S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_product, hR3, hRbd2, hRS_eq6])
    intro r hr s hs
    have hmem : (r, s) ∈ crossEdges G R S := by rw [hRS_full]; exact Finset.mem_product.mpr ⟨hr, hs⟩
    exact (Finset.mem_filter.mp hmem).2
  have hR_deg1 : ∀ r ∈ R, 1 ≤ (R.filter (fun w => G.Adj r w)).card := by
    intro r hr
    have hsub : outSet G r ⊆ R.filter (fun w => G.Adj r w) ∪ S := by
      intro w hw; have hrw := (Finset.mem_filter.mp hw).2
      by_cases hwR : w ∈ R
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwR, hrw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, r, hr, hrw⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hr3 := hdeg r; rw [outdegree_eq_outSet_card] at hr3; omega
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty {x : V // x ∈ R} := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  obtain ⟨ℓ0, c0, hc0⟩ := exists_cycle_of_deg_ge1 (indDigraph G R) (fun x => hloop x.1)
    (fun x => by rw [indDigraph_outdegree]; exact hR_deg1 x.1 x.2)
  have hcyc0 : IsDirectedCycle G (fun i : Fin ℓ0 => (c0 i).1) := by
    obtain ⟨h2, hinj, hstep⟩ := hc0
    exact ⟨h2, Subtype.val_injective.comp hinj, fun i => hstep i⟩
  -- Apply Menger k = 2 in D = indDigraph G W from S to B_sub = {u ∈ W | ∃ r ∈ R, u → r}!
  let D := indDigraph G W
  let A_sub : Finset {x : V // x ∈ W} := univ.filter (fun u => u.1 ∈ S)
  let B_sub : Finset {x : V // x ∈ W} := univ.filter (fun u => ∃ r ∈ R, G.Adj u.1 r)
  rcases menger_vertex (edgeCount D) D (le_refl _) A_sub B_sub 2 with ⟨P, hP, hPdisj⟩ | ⟨T_sub, hTcard, hTsep⟩
  · -- 2 disjoint paths P 0, P 1 in W!
    obtain ⟨p0, hp0, hp0nd, hp0ch, hp0W, hp0m, hp0h, hp0l⟩ := lift_sub_path (hP 0)
    obtain ⟨p1, hp1, hp1nd, hp1ch, hp1W, hp1m, hp1h, hp1l⟩ := lift_sub_path (hP 1)
    have hp0_s : p0.head hp0 ∈ S := hp0h ▸ (Finset.mem_filter.mp (hP 0).2.2.2.1).2
    have hp1_s : p1.head hp1 ∈ S := hp1h ▸ (Finset.mem_filter.mp (hP 1).2.2.2.1).2
    obtain ⟨ra, hraR, hra_adj⟩ : ∃ r ∈ R, G.Adj (p0.getLast hp0) r :=
      hp0l ▸ (Finset.mem_filter.mp (hP 0).2.2.2.2).2
    obtain ⟨rb, hrbR, hrb_adj⟩ : ∃ r ∈ R, G.Adj (p1.getLast hp1) r :=
      hp1l ▸ (Finset.mem_filter.mp (hP 1).2.2.2.2).2
    have hp_disj : ∀ z, z ∈ p0 → z ∉ p1 := fun z hz0 hz1 => by
      obtain ⟨u0, hu0, rfl⟩ := hp0m z hz0
      obtain ⟨u1, hu1, hu1eq⟩ := hp1m u0.1 hz1
      have heq : u1 = u0 := Subtype.ext hu1eq
      exact hPdisj 0 1 (by decide) u0 hu0 (heq ▸ hu1)
    have hcyc1 := isDirectedCycle_append_paths G [ra] p0 (List.cons_ne_nil _ _) hp0
      (by simp) hp0nd (by simp) hp0ch
      (fun z hz hzp => by
        simp only [List.mem_singleton] at hz; subst hz
        exact Finset.disjoint_left.mp hdisj_RW hraR (hp0W z hzp))
      (by simpa using hRS_comp ra hraR _ hp0_s) (by simpa using hra_adj)
    have hcyc2 := isDirectedCycle_append_paths G [rb] p1 (List.cons_ne_nil _ _) hp1
      (by simp) hp1nd (by simp) hp1ch
      (fun z hz hzp => by
        simp only [List.mem_singleton] at hz; subst hz
        exact Finset.disjoint_left.mp hdisj_RW hrbR (hp1W z hzp))
      (by simpa using hRS_comp rb hrbR _ hp1_s) (by simpa using hrb_adj)
    refine hr_three_of_cycles
      (fun i : Fin ℓ0 => (c0 i).1)
      (fun i : Fin ([ra] ++ p0).length => ([ra] ++ p0)[i])
      (fun i : Fin ([rb] ++ p1).length => ([rb] ++ p1)[i])
      hcyc0 hcyc1 hcyc2 ?_ ?_
    · intro x hx y hy
      rw [range_getElem_eq_set] at hx hy
      have hf : ∀ u, u ∈ ({v | v ∈ [ra] ++ p0} : Set V) → u ∈ Set.range (fun i : Fin ℓ0 => (c0 i).1) → u = ra := by
        intro u huL ⟨i, hi⟩
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at huL
        rcases huL with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hdisj_RW (hi ▸ (c0 i).2) (hp0W u h)).elim
      exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
    · intro x hx y hy
      rw [range_getElem_eq_set, range_getElem_eq_set] at hx hy
      have hf : ∀ u, u ∈ ({v | v ∈ [rb] ++ p1} : Set V) →
          u ∈ Set.range (fun i : Fin ℓ0 => (c0 i).1) ∪ ({v | v ∈ [ra] ++ p0} : Set V) → u = rb := by
        intro u huL huU
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at huL
        rcases huL with h | hup1
        · exact h
        · exfalso; rcases huU with ⟨i, hi⟩ | h2
          · exact Finset.disjoint_left.mp hdisj_RW (hi ▸ (c0 i).2) (hp1W u hup1)
          · simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at h2
            rcases h2 with h2 | hup0
            · exact Finset.disjoint_left.mp hdisj_RW (h2 ▸ hraR) (hp1W u hup1)
            · exact hp_disj u hup0 hup1
      exact (hf x hx.1 hx.2).trans (hf y hy.1 hy.2).symm
  · -- Separator T_sub of size < 2 in W!
    let T : Finset V := T_sub.image Subtype.val
    have hT_card : T.card = T_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
    let U : Finset V := W \ T
    let Q : Finset V := U.filter (fun y => ∃ s ∈ S \ T, ReachIn G U s y)
    have hS_diff_sub : S \ T ⊆ Q := by
      intro s hs; rcases Finset.mem_sdiff.mp hs with ⟨hsS, hsT⟩
      have hsU : s ∈ U := Finset.mem_sdiff.mpr ⟨hS_sub_W hsS, hsT⟩
      exact Finset.mem_filter.mpr ⟨hsU, s, hs, reachIn_refl hsU⟩
    have hQne : Q.Nonempty := by
      have hsub : S ⊆ (S \ T) ∪ T := fun x hx => by
        by_cases hxT : x ∈ T; exact Finset.mem_union_right _ hxT
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (S \ T).card)
      exact ⟨s, hS_diff_sub hs⟩
    have hQ_sub_U : Q ⊆ U := Finset.filter_subset _ _
    have hQ_no_R : ∀ q ∈ Q, ∀ r ∈ R, ¬ G.Adj q r := by
      intro q hqQ r hrR hqr
      obtain ⟨s, hsST, p, hp, hch, hh, hl, hsubU⟩ := (Finset.mem_filter.mp hqQ).2
      obtain ⟨q', hq', hq'nd, hq'ch, hq'h, hq'l, hq'sub⟩ := shorten_walk p hp hch
      have hq'U : ∀ z ∈ q', z ∈ U := fun z hz => hsubU z (hq'sub z hz)
      have hq'W : ∀ z ∈ q', z ∈ W := fun z hz => (Finset.mem_sdiff.mp (hq'U z hz)).1
      let q_sub : List {x : V // x ∈ W} := q'.attach.map (fun ⟨z, hz⟩ => ⟨z, hq'W z hz⟩)
      have hm : q_sub.map Subtype.val = q' := by
        simp only [q_sub, List.map_map]; exact (List.attach_map_val (l := q') (f := id)).trans (List.map_id q')
      have hqsub_ne : q_sub ≠ [] := by simp [q_sub, hq']
      have hqsub_nd : q_sub.Nodup := List.Nodup.of_map Subtype.val (hm.symm ▸ hq'nd)
      have hqsub_ch : q_sub.IsChain D.Adj := (List.isChain_map (f := Subtype.val) (R := G.Adj)).mp (hm.symm ▸ hq'ch)
      have hqsub_h : q_sub.head hqsub_ne ∈ A_sub := by
        have h1 : (q_sub.head hqsub_ne).1 = s := by
          have := (List.head_map (f := Subtype.val) (l := q_sub) (by rw [hm]; exact hq')).symm
          have h2 : (q_sub.map Subtype.val).head (by rw [hm]; exact hq') = q'.head hq' := by simp only [hm]
          rw [this, h2, hq'h, hh]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ (Finset.mem_sdiff.mp hsST).1⟩
      have hqsub_l : q_sub.getLast hqsub_ne ∈ B_sub := by
        have h1 : (q_sub.getLast hqsub_ne).1 = q := by
          have := (List.getLast_map (f := Subtype.val) (l := q_sub) (by rw [hm]; exact hq')).symm
          have h2 : (q_sub.map Subtype.val).getLast (by rw [hm]; exact hq') = q'.getLast hq' := by simp only [hm]
          rw [this, h2, hq'l, hl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrR, h1 ▸ hqr⟩
      obtain ⟨t, htT, htq⟩ := hTsep q_sub ⟨hqsub_ne, hqsub_nd, hqsub_ch, hqsub_h, hqsub_l⟩
      have htm : t.1 ∈ q' := by rw [← hm]; exact List.mem_map_of_mem htq
      exact (Finset.mem_sdiff.mp (hq'U t.1 htm)).2 (Finset.mem_image.mpr ⟨t, htT, rfl⟩)
    have hQ_bdry : outBoundary G Q ⊆ T := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxNQ, q, hqQ, hqx⟩
      by_contra hxNT
      have hx_notR : x ∉ R := fun hxR => hQ_no_R q hqQ x hxR hqx
      have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_notR⟩, hxNT⟩
      obtain ⟨s, hsST, hreach⟩ := (Finset.mem_filter.mp hqQ).2
      exact (Finset.mem_sdiff.mp hxNQ).2 (Finset.mem_filter.mpr ⟨hxU, s, hsST, reachIn_step hreach hqx hxU⟩)
    have hQ_bd_le1 : (outBoundary G Q).card ≤ 1 := (Finset.card_le_card hQ_bdry).trans (by omega)
    by_cases hQle : Q.card + 4 ≤ Fintype.card V
    · exfalso; have := hno_f1 Q hQne hQle; omega
    · -- Only possible if T = ∅ and Q = W (`|W| = n - 3`)! Then W has δ^+(W) ≥ 3 ≥ 2 → hr_k2 on W + c0 on R!
      have hT0 : T.card = 0 := by
        by_contra hTne0
        have hT1 : T.card = 1 := by omega
        have hT_sub_W : T ⊆ W := fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.2
        have hU_card : U.card = W.card - 1 := by
          change (W \ T).card = W.card - 1; rw [Finset.card_sdiff_of_subset hT_sub_W, hT1]
        have hW_pos : 1 ≤ W.card := by
          have h1 := Finset.card_pos.mpr hQne
          have h2 := Finset.card_le_card (hQ_sub_U.trans Finset.sdiff_subset)
          omega
        have := Finset.card_le_card hQ_sub_U; omega
      have hQ_bd0 : outBoundary G Q = ∅ := Finset.card_eq_zero.mp (by
        have := Finset.card_le_card hQ_bdry; omega)
      have hQdeg2 : ∀ q ∈ Q, 2 ≤ (Q.filter (fun z => G.Adj q z)).card := by
        intro q hq
        have hsub : outSet G q ⊆ Q.filter (fun z => G.Adj q z) := by
          intro z hz; have hqz := (Finset.mem_filter.mp hz).2
          by_cases hzQ : z ∈ Q
          · exact Finset.mem_filter.mpr ⟨hzQ, hqz⟩
          · exfalso
            have : z ∈ outBoundary G Q := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzQ⟩, q, hq, hqz⟩
            rw [hQ_bd0] at this; exact Finset.notMem_empty z this
        have := Finset.card_le_card hsub; have hq3 := hdeg q; rw [outdegree_eq_outSet_card] at hq3; omega
      have : Nonempty {x : V // x ∈ Q} := ⟨⟨hQne.choose, hQne.choose_spec⟩⟩
      have hQ_hr2 : HasHRCycles (indDigraph G Q) 2 :=
        hr_k2 Q.card {x : V // x ∈ Q} (indDigraph G Q) (Fintype.card_coe Q)
          (fun x => hloop x.1) (fun x => by rw [indDigraph_outdegree]; exact hQdeg2 x.1 x.2)
      have hdisj_RQ : Disjoint R Q :=
        hdisj_RW.mono_right (hQ_sub_U.trans Finset.sdiff_subset)
      exact hr_disjoint_union hdisj_RQ.symm hQ_hr2 (hr_one_of_cycle c0 hc0)

/-- Helper for `hr_k3_of_R4`: given `|R| = 4`, `r* ∈ R`, `Y1 = R.erase r*`, `δ^+(R) ≥ 1`, and
`outdeg_R(r*) ≥ 2`, there exist `y0 ∈ Y1` with `r* → y0` and a directed cycle `c` inside `R`
meeting `{r*, y0}` in at most one vertex. -/
private lemma r4_step_and_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (R : Finset V) (hR4 : R.card = 4)
    {r0 : V} (hr0R : r0 ∈ R)
    (hRdeg1 : ∀ x ∈ R, 1 ≤ (R.filter (fun w => G.Adj x w)).card)
    (hr0deg2 : 2 ≤ (R.filter (fun w => G.Adj r0 w)).card) :
    ∃ (y0 : V), y0 ∈ R.erase r0 ∧ G.Adj r0 y0 ∧
      ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c ∧ (∀ i, c i ∈ R) ∧
        ∀ u v, u ∈ Set.range c → (u = r0 ∨ u = y0) →
          v ∈ Set.range c → (v = r0 ∨ v = y0) → u = v := by
  classical
  let Y1 : Finset V := R.erase r0
  have hY1_3 : Y1.card = 3 := by rw [Finset.card_erase_of_mem hr0R, hR4]
  by_cases hY1_cyc : ∃ (ℓ : ℕ) (c : Fin ℓ → {x : V // x ∈ Y1}), IsDirectedCycle (indDigraph G Y1) c
  · obtain ⟨ℓ, c, hc⟩ := hY1_cyc
    obtain ⟨y0, hy0f⟩ := Finset.card_pos.mp (by omega : 0 < (R.filter (fun w => G.Adj r0 w)).card)
    rcases Finset.mem_filter.mp hy0f with ⟨hy0R, hr0y0⟩
    have hy0_ne : y0 ≠ r0 := fun h => hloop r0 (h ▸ hr0y0)
    have hy0Y1 : y0 ∈ Y1 := Finset.mem_erase.mpr ⟨hy0_ne, hy0R⟩
    let c' : Fin ℓ → V := fun i => (c i).1
    have hc' : IsDirectedCycle G c' := ⟨hc.1, fun i j hij => hc.2.1 (Subtype.ext hij), hc.2.2⟩
    refine ⟨y0, hy0Y1, hr0y0, ℓ, c', hc', fun i => (Finset.mem_erase.mp (c i).2).2, ?_⟩
    intro u v hu hu0 hv hv0
    have hnot : ∀ w, w ∈ Set.range c' → w = r0 ∨ w = y0 → w = y0 := by
      intro w ⟨i, hi⟩ hw
      rcases hw with rfl | rfl
      · exact ((Finset.mem_erase.mp (c i).2).1 hi).elim
      · rfl
    exact (hnot u hu hu0).trans (hnot v hv hv0).symm
  · obtain ⟨y_init, hy_init⟩ := Finset.card_pos.mp (by omega : 0 < Y1.card)
    obtain ⟨b, _, _, hbY1, hbsink, _, _, _, _, _⟩ := dag_path_to_sink G hloop Y1 hY1_cyc hy_init
    have hbR : b ∈ R := (Finset.mem_erase.mp hbY1).2
    have hb_ne : b ≠ r0 := (Finset.mem_erase.mp hbY1).1
    have hbr0 : G.Adj b r0 := by
      obtain ⟨x, hxf⟩ := Finset.card_pos.mp (by have := hRdeg1 b hbR; omega : 0 < (R.filter (fun w => G.Adj b w)).card)
      rcases Finset.mem_filter.mp hxf with ⟨hxR, hbx⟩
      by_cases hxr0 : x = r0
      · exact hxr0 ▸ hbx
      · exact (hbsink x (Finset.mem_erase.mpr ⟨hxr0, hxR⟩) hbx).elim
    have hrem2 : (Y1.erase b).card = 2 := by rw [Finset.card_erase_of_mem hbY1, hY1_3]
    obtain ⟨a, c, hac, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have ha_e : a ∈ Y1.erase b := by rw [hrem_eq]; simp
    have hc_e : c ∈ Y1.erase b := by rw [hrem_eq]; simp
    have haY1 : a ∈ Y1 := (Finset.mem_erase.mp ha_e).2
    have hcY1 : c ∈ Y1 := (Finset.mem_erase.mp hc_e).2
    have haR : a ∈ R := (Finset.mem_erase.mp haY1).2
    have hcR : c ∈ R := (Finset.mem_erase.mp hcY1).2
    have ha_ne_b : a ≠ b := (Finset.mem_erase.mp ha_e).1
    have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc_e).1
    have ha_ne_r0 : a ≠ r0 := (Finset.mem_erase.mp haY1).1
    have hc_ne_r0 : c ≠ r0 := (Finset.mem_erase.mp hcY1).1
    have hr0_sub : R.filter (fun w => G.Adj r0 w) ⊆ {a, c} := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hr0w⟩
      have hwr0 : w ≠ r0 := fun h => hloop r0 (h ▸ hr0w)
      have hwb : w ≠ b := fun h => hori b r0 hbr0 (h ▸ hr0w)
      have : w ∈ Y1.erase b := Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwr0, hwR⟩⟩
      rwa [hrem_eq] at this
    have hr0_eq : R.filter (fun w => G.Adj r0 w) = {a, c} :=
      Finset.eq_of_subset_of_card_le hr0_sub (by
        have h2 : ({a, c} : Finset V).card = 2 := by simp [hac]
        omega)
    have hr0a : G.Adj r0 a := (Finset.mem_filter.mp (show a ∈ R.filter (fun w => G.Adj r0 w) by rw [hr0_eq]; simp)).2
    have hr0c : G.Adj r0 c := (Finset.mem_filter.mp (show c ∈ R.filter (fun w => G.Adj r0 w) by rw [hr0_eq]; simp)).2
    have ha_out : G.Adj a b ∨ G.Adj a c := by
      obtain ⟨w, hwf⟩ := Finset.card_pos.mp (by have := hRdeg1 a haR; omega : 0 < (R.filter (fun w => G.Adj a w)).card)
      rcases Finset.mem_filter.mp hwf with ⟨hwR, haw⟩
      have hwr0 : w ≠ r0 := fun h => hori r0 a hr0a (h ▸ haw)
      have hwa : w ≠ a := fun h => hloop a (h ▸ haw)
      by_cases hwb : w = b
      · exact Or.inl (hwb ▸ haw)
      · have hw_e : w ∈ Y1.erase b := Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwr0, hwR⟩⟩
        rw [hrem_eq] at hw_e; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_e
        rcases hw_e with rfl | rfl
        · exact (hwa rfl).elim
        · exact Or.inr haw
    by_cases hab : G.Adj a b
    · refine ⟨c, hcY1, hr0c, 3, fun i => [r0, a, b][i],
        isDirectedCycle_three G ha_ne_r0.symm hb_ne.symm ha_ne_b hr0a hab hbr0,
        fun i => by fin_cases i <;> assumption, ?_⟩
      intro u v hu hu0 hv hv0
      have hnot : ∀ w, w ∈ Set.range (fun i : Fin 3 => [r0, a, b][i]) → w = r0 ∨ w = c → w = r0 := by
        intro w ⟨i, hi⟩ hw
        rcases hw with rfl | rfl
        · rfl
        · fin_cases i
          · exact (hc_ne_r0 hi.symm).elim
          · exact (hac hi).elim
          · exact (hc_ne_b hi.symm).elim
      exact (hnot u hu hu0).trans (hnot v hv hv0).symm
    · have hac_adj : G.Adj a c := ha_out.resolve_left hab
      have hcb : G.Adj c b := by
        obtain ⟨w, hwf⟩ := Finset.card_pos.mp (by have := hRdeg1 c hcR; omega : 0 < (R.filter (fun w => G.Adj c w)).card)
        rcases Finset.mem_filter.mp hwf with ⟨hwR, hcw⟩
        have hwr0 : w ≠ r0 := fun h => hori r0 c hr0c (h ▸ hcw)
        have hwc : w ≠ c := fun h => hloop c (h ▸ hcw)
        by_cases hwb : w = b
        · exact hwb ▸ hcw
        · have hw_e : w ∈ Y1.erase b := Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwr0, hwR⟩⟩
          rw [hrem_eq] at hw_e; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_e
          rcases hw_e with hwa | hwc'
          · exact (hori a c hac_adj (hwa ▸ hcw)).elim
          · exact (hwc hwc').elim
      refine ⟨a, haY1, hr0a, 3, fun i => [r0, c, b][i],
        isDirectedCycle_three G hc_ne_r0.symm hb_ne.symm hc_ne_b hr0c hcb hbr0,
        fun i => by fin_cases i <;> assumption, ?_⟩
      intro u v hu hu0 hv hv0
      have hnot : ∀ w, w ∈ Set.range (fun i : Fin 3 => [r0, c, b][i]) → w = r0 ∨ w = a → w = r0 := by
        intro w ⟨i, hi⟩ hw
        rcases hw with rfl | rfl
        · rfl
        · fin_cases i
          · exact (ha_ne_r0 hi.symm).elim
          · exact (hac.symm hi).elim
          · exact (ha_ne_b hi.symm).elim
      exact (hnot u hu hu0).trans (hnot v hv hv0).symm

/-- Helper: if `|R| = 4` and `|outBoundary G R| = 2` (and no `f ≤ 1` cut of size `≤ n - 4`),
then `HasHRCycles G 3`. Works uniformly for all `8 ≤ n ≤ 10`. -/
private lemma hr_k3_of_R4 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 10)
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 3 ≤ outdegree G v)
    (hno_f1 : ∀ X : Finset V, X.Nonempty → X.card + 4 ≤ Fintype.card V → 2 ≤ (outBoundary G X).card)
    (R : Finset V) (hR4 : R.card = 4) (hRbd2 : (outBoundary G R).card = 2) :
    HasHRCycles G 3 := by
  classical
  set S := outBoundary G R
  let W : Finset V := univ \ R
  have hdisj_RW : Disjoint R W := Finset.disjoint_sdiff
  have hW_card : W.card + 4 = Fintype.card V := by
    have := Finset.card_sdiff_of_subset (Finset.subset_univ R)
    change W.card = univ.card - R.card at this
    rw [Finset.card_univ, hR4] at this
    have hle : R.card ≤ Fintype.card V := by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ R)
    omega
  obtain ⟨sa, sb, hsab, hSab⟩ := Finset.card_eq_two.mp hRbd2
  have hS_sub_W : S ⊆ W := fun x hx => (Finset.mem_filter.mp hx).1
  have hRdeg1 : ∀ x ∈ R, 1 ≤ (R.filter (fun z => G.Adj x z)).card := by
    intro x hx
    have hsub : outSet G x ⊆ R.filter (fun z => G.Adj x z) ∪ S := by
      intro z hz; have hxz := (Finset.mem_filter.mp hz).2
      by_cases hzR : z ∈ R
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzR, hxz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzR⟩, x, hx, hxz⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
  -- Count cross edges R → S: |Y_sa| + |Y_sb| ≥ 12 - |E(R)| ≥ 6, so one of them has size ≥ 3!
  have hsum_RS : (R.filter (fun r => G.Adj r sa)).card + (R.filter (fun r => G.Adj r sb)).card ≥ 6 := by
    have hsum_deg : 12 ≤ ∑ x ∈ R, (R.filter (fun z => G.Adj x z)).card +
        ∑ x ∈ R, (S.filter (fun z => G.Adj x z)).card := by
      rw [← Finset.sum_add_distrib]
      have h1 : 12 = ∑ _ ∈ R, 3 := by simp [hR4]
      rw [h1]
      refine Finset.sum_le_sum fun x hx => ?_
      have hsub : outSet G x ⊆ R.filter (fun z => G.Adj x z) ∪ S.filter (fun z => G.Adj x z) := by
        intro z hz; have hxz := (Finset.mem_filter.mp hz).2
        by_cases hzR : z ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzR, hxz⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzR⟩, x, hx, hxz⟩, hxz⟩)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
    have hRR_le6 : ∑ x ∈ R, (R.filter (fun z => G.Adj x z)).card ≤ 6 := by
      rw [← crossEdges_card_eq_sum_out]
      have := oriented_internal_sum_le G hloop hori R; rw [hR4] at this; omega
    have hRS_eq : ∑ x ∈ R, (S.filter (fun z => G.Adj x z)).card =
        (R.filter (fun r => G.Adj r sa)).card + (R.filter (fun r => G.Adj r sb)).card := by
      rw [← crossEdges_card_eq_sum_out, crossEdges_card_eq_sum_in, hSab,
        Finset.sum_pair hsab]
    omega
  have hex_s12 : ∃ s1 s2 : V, s1 ≠ s2 ∧ S = {s1, s2} ∧ 3 ≤ (R.filter (fun r => G.Adj r s1)).card := by
    by_cases h : 3 ≤ (R.filter (fun r => G.Adj r sa)).card
    · exact ⟨sa, sb, hsab, hSab, h⟩
    · exact ⟨sb, sa, hsab.symm, by rw [hSab, Finset.pair_comm], by omega⟩
  obtain ⟨s1, s2, hs12, hS12, hY1_ge3⟩ := hex_s12
  let Y1 : Finset V := R.filter (fun r => G.Adj r s1)
  let Y2 : Finset V := R.filter (fun r => G.Adj r s2)
  change 3 ≤ Y1.card at hY1_ge3
  have hs1S : s1 ∈ S := by rw [hS12]; simp
  have hs2S : s2 ∈ S := by rw [hS12]; simp
  have hs1W : s1 ∈ W := hS_sub_W hs1S
  have hs2W : s2 ∈ W := hS_sub_W hs2S
  have hs1_notR : s1 ∉ R := Finset.disjoint_left.mp hdisj_RW.symm hs1W
  have hs2_notR : s2 ∉ R := Finset.disjoint_left.mp hdisj_RW.symm hs2W
  have hY1_sub_R : Y1 ⊆ R := Finset.filter_subset _ _
  have hY2_sub_R : Y2 ⊆ R := Finset.filter_subset _ _
  have hY2_ge2 : 2 ≤ Y2.card := by
    have hY1_le4 : Y1.card ≤ 4 := (Finset.card_le_card hY1_sub_R).trans (by omega)
    have hsum12 : Y1.card + Y2.card ≥ 6 := by
      have : ({sa, sb} : Finset V) = {s1, s2} := hSab.symm.trans hS12
      by_cases h1 : sa = s1
      · have h2 : sb = s2 := by
          have : sb ∈ ({s1, s2} : Finset V) := this ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left (h1 ▸ hsab.symm)
        dsimp only [Y1, Y2]; subst h1; subst h2; exact hsum_RS
      · have h2 : sa = s2 := by
          have : sa ∈ ({s1, s2} : Finset V) := this ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left h1
        have h3 : sb = s1 := by
          have : sb ∈ ({s1, s2} : Finset V) := this ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_right (h2 ▸ hsab.symm)
        dsimp only [Y1, Y2]; subst h2; subst h3; omega
    omega
  -- Run Menger k = 2 in W between S = {s1, s2} and B1 = {w ∈ W | ∃ y ∈ Y1, G.Adj w y}
  let D := indDigraph G W
  let A_sub : Finset {x : V // x ∈ W} := univ.filter (fun u => u.1 ∈ S)
  let B_sub : Finset {x : V // x ∈ W} := univ.filter (fun u => ∃ y ∈ Y1, G.Adj u.1 y)
  rcases menger_vertex (edgeCount D) D (le_refl _) A_sub B_sub 2 with
    ⟨P, hP, hPdisj⟩ | ⟨T_sub, hTcard, hTsep⟩
  · -- Branch 1: Two vertex-disjoint paths in W from S = {s1, s2} to B1!
    obtain ⟨qa, hqa, hqand, hqach, hqasub, hqa_mem, hqah, hqal⟩ := lift_sub_path (hP 0)
    obtain ⟨qb, hqb, hqbnd, hqbch, hqbsub, hqb_mem, hqbh, hqbl⟩ := lift_sub_path (hP 1)
    have hdisj_ab : ∀ z, z ∈ qa → z ∉ qb := by
      intro z hza hzb
      obtain ⟨ua, hua, rfl⟩ := hqa_mem z hza
      obtain ⟨ub, hub, heq⟩ := hqb_mem ua.1 hzb
      have : ua = ub := Subtype.ext heq.symm
      exact hPdisj 0 1 (by decide) ua hua (this ▸ hub)
    have hqahS : qa.head hqa ∈ S := by rw [hqah]; exact (Finset.mem_filter.mp (hP 0).2.2.2.1).2
    have hqbhS : qb.head hqb ∈ S := by rw [hqbh]; exact (Finset.mem_filter.mp (hP 1).2.2.2.1).2
    have hqalB : ∃ y ∈ Y1, G.Adj (qa.getLast hqa) y := by
      rw [hqal]; exact (Finset.mem_filter.mp (hP 0).2.2.2.2).2
    have hqblB : ∃ y ∈ Y1, G.Adj (qb.getLast hqb) y := by
      rw [hqbl]; exact (Finset.mem_filter.mp (hP 1).2.2.2.2).2
    have hheads_ne : qa.head hqa ≠ qb.head hqb := fun heq =>
      hdisj_ab (qa.head hqa) (List.head_mem hqa) (heq ▸ List.head_mem hqb)
    -- Match p1 to start at s1 and p2 to start at s2
    have hex_ord : ∃ (p1 : List V) (hp1 : p1 ≠ []) (p2 : List V) (hp2 : p2 ≠ []),
        p1.Nodup ∧ p1.IsChain G.Adj ∧ (∀ z ∈ p1, z ∈ W) ∧ p1.head hp1 = s1 ∧
        (∃ y1 ∈ Y1, G.Adj (p1.getLast hp1) y1) ∧
        p2.Nodup ∧ p2.IsChain G.Adj ∧ (∀ z ∈ p2, z ∈ W) ∧ p2.head hp2 = s2 ∧
        (∃ y2 ∈ Y1, G.Adj (p2.getLast hp2) y2) ∧
        ∀ z, z ∈ p1 → z ∉ p2 := by
      rw [hS12] at hqahS hqbhS; simp only [Finset.mem_insert, Finset.mem_singleton] at hqahS hqbhS
      rcases hqahS with ha1 | ha2
      · have hb2 : qb.head hqb = s2 := hqbhS.resolve_left (fun h => hheads_ne (ha1.trans h.symm))
        exact ⟨qa, hqa, qb, hqb, hqand, hqach, hqasub, ha1, hqalB, hqbnd, hqbch, hqbsub, hb2, hqblB, hdisj_ab⟩
      · have hb1 : qb.head hqb = s1 := hqbhS.resolve_right (fun h => hheads_ne (ha2.trans h.symm))
        exact ⟨qb, hqb, qa, hqa, hqbnd, hqbch, hqbsub, hb1, hqblB, hqand, hqach, hqasub, ha2, hqalB,
          fun z hz1 hz2 => hdisj_ab z hz2 hz1⟩
    obtain ⟨p1, hp1, p2, hp2, hp1nd, hp1ch, hp1sub, hp1h, ⟨y1, hy1Y1, hlast1⟩,
      hp2nd, hp2ch, hp2sub, hp2h, ⟨y2, hy2Y1, hlast2⟩, hp12_disj⟩ := hex_ord
    have hy1R : y1 ∈ R := hY1_sub_R hy1Y1
    have hy2R : y2 ∈ R := hY1_sub_R hy2Y1
    have hy1s1 : G.Adj y1 s1 := (Finset.mem_filter.mp hy1Y1).2
    -- Every x ∈ R \ Y2 has outdeg_R(x) ≥ 2 (since outBoundary G R = {s1, s2} and ¬ G.Adj x s2)
    have hR_deg2_Y2 : ∀ x ∈ R \ Y2, 2 ≤ (R.filter (fun z => G.Adj x z)).card := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxNY2⟩
      have hnot_s2 : ¬ G.Adj x s2 := fun h => hxNY2 (Finset.mem_filter.mpr ⟨hxR, h⟩)
      have hsub : outSet G x ⊆ insert s1 (R.filter (fun z => G.Adj x z)) := by
        intro z hz; have hxz := (Finset.mem_filter.mp hz).2
        by_cases hzR : z ∈ R
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzR, hxz⟩)
        · have hzS : z ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzR⟩, x, hxR, hxz⟩
          rw [hS12] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact (hnot_s2 hxz).elim
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
    -- y2 reaches Y2 inside R (else reachable set U ⊆ R \ Y2 has δ^+(U) ≥ 2 → |U| ≥ 5 > 4!)
    have hy2_reach : ∃ z ∈ Y2, ReachIn G R y2 z := by
      let U : Finset V := R.filter (fun w => ReachIn G R y2 w)
      by_contra hno; push Not at hno
      have hU_sub : U ⊆ R \ Y2 := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwR, hreach⟩
        exact Finset.mem_sdiff.mpr ⟨hwR, fun hwY2 => hno w hwY2 hreach⟩
      have hU_deg2 : ∀ u ∈ U, 2 ≤ (U.filter (fun w => G.Adj u w)).card := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huR, hreach⟩
        have hsub : R.filter (fun w => G.Adj u w) ⊆ U.filter (fun w => G.Adj u w) := by
          intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, huw⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwR, reachIn_step hreach huw hwR⟩, huw⟩
        exact (hR_deg2_Y2 u (hU_sub hu)).trans (Finset.card_le_card hsub)
      have hUne : U.Nonempty := ⟨y2, Finset.mem_filter.mpr ⟨hy2R, reachIn_refl hy2R⟩⟩
      have hU5 := oriented_subset_card_ge G hloop hori U hUne 2 hU_deg2
      have hUle4 : U.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
      omega
    -- Apply cycle_and_path_le1 on (R, Y2, y2)!
    obtain ⟨L, hL2, q2, hq2, hLnd, hLch, hLsub, hLwrap, hq2nd, hq2ch, hq2h, hq2l, hq2sub, hLq2_le1⟩ :=
      cycle_and_path_le1 G hloop hori R Y2 hY2_sub_R (by omega) hRdeg1 hR_deg2_Y2 hy2R hy2_reach
    have hC0 := isDirectedCycle_of_list G L hL2 hLnd hLch hLwrap
    have hC1 := isDirectedCycle_append_paths G p2 q2 hp2 hq2 hp2nd hq2nd hp2ch hq2ch
      (fun u hu2 huq => Finset.disjoint_left.mp hdisj_RW (hq2sub u huq) (hp2sub u hu2))
      (hq2h.symm ▸ hlast2) (hp2h.symm ▸ (Finset.mem_filter.mp hq2l).2)
    have hC2 := isDirectedCycle_append_paths G p1 [y1] hp1 (List.cons_ne_nil _ _) hp1nd (by simp) hp1ch (by simp)
      (fun u hu1 huy => by
        simp only [List.mem_singleton] at huy
        exact Finset.disjoint_left.mp hdisj_RW (huy ▸ hy1R) (hp1sub u hu1))
      (by simpa using hlast1) (by simpa [hp1h] using hy1s1)
    refine hr_three_of_cycles _ _ _ hC0 hC1 hC2 ?_ ?_
    · intro a ha b hb
      rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
      have hmem : ∀ u, u ∈ p2 ++ q2 → u ∈ L → u ∈ q2 := fun u hu huL =>
        (List.mem_append.mp hu).resolve_left (fun hu2 =>
          Finset.disjoint_left.mp hdisj_RW (hLsub u huL) (hp2sub u hu2))
      exact hLq2_le1 a b ha.2 (hmem a ha.1 ha.2) hb.2 (hmem b hb.1 hb.2)
    · intro a ha b hb
      rw [range_getElem_eq_set, range_getElem_eq_set, range_getElem_eq_set] at ha hb
      have hf : ∀ u, u ∈ p1 ++ [y1] → (u ∈ L ∨ u ∈ p2 ++ q2) → u = y1 := by
        intro u hu1 hu01
        rcases List.mem_append.mp hu1 with hup1 | huy1
        · exfalso
          rcases hu01 with huL | hu1'
          · exact Finset.disjoint_left.mp hdisj_RW (hLsub u huL) (hp1sub u hup1)
          · rcases List.mem_append.mp hu1' with hup2 | huq2
            · exact hp12_disj u hup1 hup2
            · exact Finset.disjoint_left.mp hdisj_RW (hq2sub u huq2) (hp1sub u hup1)
        · exact List.mem_singleton.mp huy1
      exact (hf a ha.1 ha.2).trans (hf b hb.1 hb.2).symm
  · -- Branch 2: Separator T_sub ⊆ W (|T_sub| ≤ 1) between S and B1!
    let T : Finset V := T_sub.image Subtype.val
    have hT_le1 : T.card ≤ 1 := (Finset.card_image_le).trans (by omega)
    let U : Finset V := W \ T
    have hST_ne : (S \ T).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : S \ (S ∩ T) ⊆ S \ T := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hxT =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxT⟩)⟩
      have h1 := Finset.card_sdiff_of_subset (Finset.inter_subset_left (s₁ := S) (s₂ := T))
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
      have h3 := Finset.card_le_card hsub
      omega
    obtain ⟨s0, hs0_ST⟩ := hST_ne
    have hs0S : s0 ∈ S := (Finset.mem_sdiff.mp hs0_ST).1
    have hs0_notT : s0 ∉ T := (Finset.mem_sdiff.mp hs0_ST).2
    have hs0U : s0 ∈ U := Finset.mem_sdiff.mpr ⟨hS_sub_W hs0S, hs0_notT⟩
    let Q : Finset V := U.filter (fun w => ∃ s ∈ S \ T, ReachIn G U s w)
    have hs0Q : s0 ∈ Q := Finset.mem_filter.mpr ⟨hs0U, s0, hs0_ST, reachIn_refl hs0U⟩
    have hQne : Q.Nonempty := ⟨s0, hs0Q⟩
    have hQ_sub_U : Q ⊆ U := Finset.filter_subset _ _
    have hQ_sub_W : Q ⊆ W := hQ_sub_U.trans Finset.sdiff_subset
    have hdisj_RQ : Disjoint R Q := hdisj_RW.mono_right hQ_sub_W
    have hQ_le_n4 : Q.card + 4 ≤ Fintype.card V := by
      have := Finset.card_le_card hQ_sub_W; omega
    -- No vertex of Q has an arc into Y1!
    have hQ_no_Y1 : ∀ q ∈ Q, ∀ y ∈ Y1, ¬ G.Adj q y := by
      intro q hqQ y hyY1 hqy
      obtain ⟨s, hsST, p0, hp0, hch0, hh0, hl0, hsub0⟩ := (Finset.mem_filter.mp hqQ).2
      obtain ⟨q', hq', hq'nd, hq'ch, hq'h, hq'l, hq'sub⟩ := shorten_walk p0 hp0 hch0
      have hq'U : ∀ z ∈ q', z ∈ U := fun z hz => hsub0 z (hq'sub z hz)
      let q_sub : List {x : V // x ∈ W} :=
        q'.attach.map (fun u => ⟨u.1, (Finset.mem_sdiff.mp (hq'U u.1 u.2)).1⟩)
      have hm : q_sub.map Subtype.val = q' := by
        simp only [q_sub, List.map_map]
        exact (List.attach_map_val (l := q') (f := id)).trans (List.map_id q')
      have hqsub_ne : q_sub ≠ [] := by intro h; rw [h] at hm; exact hq' hm.symm
      have hqsub_nd : q_sub.Nodup :=
        List.Nodup.of_map Subtype.val (hm.symm ▸ hq'nd)
      have hqsub_ch : q_sub.IsChain D.Adj :=
        (List.isChain_map (f := Subtype.val) (R := G.Adj)).mp (hm.symm ▸ hq'ch)
      have hqsub_h : q_sub.head hqsub_ne ∈ A_sub := by
        have h1 : (q_sub.head hqsub_ne).1 = s := by
          have := (List.head_map (f := Subtype.val) (l := q_sub) (by rw [hm]; exact hq')).symm
          have h2 : (q_sub.map Subtype.val).head (by rw [hm]; exact hq') = q'.head hq' := by simp only [hm]
          rw [this, h2, hq'h, hh0]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ (Finset.mem_sdiff.mp hsST).1⟩
      have hqsub_l : q_sub.getLast hqsub_ne ∈ B_sub := by
        have h1 : (q_sub.getLast hqsub_ne).1 = q := by
          have := (List.getLast_map (f := Subtype.val) (l := q_sub) (by rw [hm]; exact hq')).symm
          have h2 : (q_sub.map Subtype.val).getLast (by rw [hm]; exact hq') = q'.getLast hq' := by simp only [hm]
          rw [this, h2, hq'l, hl0]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyY1, h1 ▸ hqy⟩
      obtain ⟨t, htT, htq⟩ := hTsep q_sub ⟨hqsub_ne, hqsub_nd, hqsub_ch, hqsub_h, hqsub_l⟩
      have htm : t.1 ∈ q' := by rw [← hm]; exact List.mem_map_of_mem htq
      exact (Finset.mem_sdiff.mp (hq'U t.1 htm)).2 (Finset.mem_image.mpr ⟨t, htT, rfl⟩)
    -- If |Y1| = 4 (Y1 = R), then outBoundary G Q ⊆ T (size ≤ 1), contradicting hno_f1!
    have hY1_eq3 : Y1.card = 3 := by
      have hY1_le4 : Y1.card ≤ 4 := (Finset.card_le_card hY1_sub_R).trans (by omega)
      by_contra hne3
      have hY1_4 : Y1.card = 4 := by omega
      have hY1_eqR : Y1 = R := Finset.eq_of_subset_of_card_le hY1_sub_R (by omega)
      have hQ_bd : outBoundary G Q ⊆ T := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxNQ, q, hqQ, hqx⟩
        by_contra hxNT
        have hxNR : x ∉ R := fun hxR => hQ_no_Y1 q hqQ x (hY1_eqR.symm ▸ hxR) hqx
        have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNR⟩, hxNT⟩
        obtain ⟨s, hsST, hreach⟩ := (Finset.mem_filter.mp hqQ).2
        exact (Finset.mem_sdiff.mp hxNQ).2 (Finset.mem_filter.mpr ⟨hxU, s, hsST, reachIn_step hreach hqx hxU⟩)
      have hbd1 : (outBoundary G Q).card ≤ 1 := (Finset.card_le_card hQ_bd).trans hT_le1
      have := hno_f1 Q hQne hQ_le_n4; omega
    -- Let r0 be the unique vertex of R \ Y1!
    have hRY1_1 : (R \ Y1).card = 1 := by rw [Finset.card_sdiff_of_subset hY1_sub_R, hR4, hY1_eq3]
    obtain ⟨r0, hr0_eq⟩ := Finset.card_eq_one.mp hRY1_1
    have hr0_sdiff : r0 ∈ R \ Y1 := by rw [hr0_eq]; simp
    have hr0R : r0 ∈ R := (Finset.mem_sdiff.mp hr0_sdiff).1
    have hr0_notY1 : r0 ∉ Y1 := (Finset.mem_sdiff.mp hr0_sdiff).2
    have hY1_eq_erase : Y1 = R.erase r0 := by
      ext x; constructor
      · intro hx; exact Finset.mem_erase.mpr ⟨fun h => hr0_notY1 (h ▸ hx), hY1_sub_R hx⟩
      · intro hx; rcases Finset.mem_erase.mp hx with ⟨hxne, hxR⟩
        by_contra hxNY1
        have : x ∈ R \ Y1 := Finset.mem_sdiff.mpr ⟨hxR, hxNY1⟩
        rw [hr0_eq] at this; exact hxne (Finset.mem_singleton.mp this)
    -- outBoundary G Q ⊆ insert r0 T
    have hQ_bd : outBoundary G Q ⊆ insert r0 T := by
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxNQ, q, hqQ, hqx⟩
      by_cases hxr0 : x = r0
      · exact Finset.mem_insert.mpr (Or.inl hxr0)
      · refine Finset.mem_insert_of_mem ?_
        by_contra hxNT
        have hxNR : x ∉ R := fun hxR =>
          hQ_no_Y1 q hqQ x (hY1_eq_erase.symm ▸ Finset.mem_erase.mpr ⟨hxr0, hxR⟩) hqx
        have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNR⟩, hxNT⟩
        obtain ⟨s, hsST, hreach⟩ := (Finset.mem_filter.mp hqQ).2
        exact (Finset.mem_sdiff.mp hxNQ).2 (Finset.mem_filter.mpr ⟨hxU, s, hsST, reachIn_step hreach hqx hxU⟩)
    -- Therefore T.card = 1 (else |insert r0 T| ≤ 1, contradicting hno_f1!), so |Q| ≤ W.card - 1 ≤ 5!
    have hT1 : T.card = 1 := by
      by_contra hne1
      have hT0 : T.card = 0 := by omega
      have hbd1 : (outBoundary G Q).card ≤ 1 :=
        (Finset.card_le_card hQ_bd).trans ((Finset.card_insert_le _ _).trans (by omega))
      have := hno_f1 Q hQne hQ_le_n4; omega
    obtain ⟨t0, ht0_eq⟩ := Finset.card_eq_one.mp hT1
    have ht0W : t0 ∈ W := by
      have : t0 ∈ T := by rw [ht0_eq]; simp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp this; exact u.2
    have hT_sub_W : T ⊆ W := fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.2
    have hQ_le5 : Q.card ≤ 5 := by
      have hU_c : U.card = W.card - 1 := by
        change (W \ T).card = W.card - 1; rw [Finset.card_sdiff_of_subset hT_sub_W, hT1]
      have hW_pos : 1 ≤ W.card := by
        have h1 := Finset.card_pos.mpr hQne
        have h2 := Finset.card_le_card hQ_sub_W; omega
      have := Finset.card_le_card hQ_sub_U; omega
    -- Apply cycle_and_path_le1 to (Q, Y_Q, s0) where Y_Q = Q.filter (G.Adj · r0)!
    let YQ : Finset V := Q.filter (fun q => G.Adj q r0)
    have hYQ_sub : YQ ⊆ Q := Finset.filter_subset _ _
    have hQdeg1 : ∀ q ∈ Q, 1 ≤ (Q.filter (fun z => G.Adj q z)).card := by
      intro q hq
      have hsub : outSet G q ⊆ Q.filter (fun z => G.Adj q z) ∪ insert r0 T := by
        intro z hz; have hqz := (Finset.mem_filter.mp hz).2
        by_cases hzQ : z ∈ Q
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzQ, hqz⟩)
        · exact Finset.mem_union_right _ (hQ_bd (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzQ⟩, q, hq, hqz⟩))
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_insert_le r0 T
      have hq3 := hdeg q; rw [outdegree_eq_outSet_card] at hq3; omega
    have hQdeg2 : ∀ q ∈ Q \ YQ, 2 ≤ (Q.filter (fun z => G.Adj q z)).card := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqQ, hqNYQ⟩
      have hnot_r0 : ¬ G.Adj q r0 := fun h => hqNYQ (Finset.mem_filter.mpr ⟨hqQ, h⟩)
      have hsub : outSet G q ⊆ insert t0 (Q.filter (fun z => G.Adj q z)) := by
        intro z hz; have hqz := (Finset.mem_filter.mp hz).2
        by_cases hzQ : z ∈ Q
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzQ, hqz⟩)
        · have hzbd := hQ_bd (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzQ⟩, q, hqQ, hqz⟩)
          rw [ht0_eq] at hzbd; simp only [Finset.mem_insert, Finset.mem_singleton] at hzbd
          rcases hzbd with rfl | rfl
          · exact (hnot_r0 hqz).elim
          · exact Finset.mem_insert_self _ _
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hq3 := hdeg q; rw [outdegree_eq_outSet_card] at hq3; omega
    have hs0_reach : ∃ y ∈ YQ, ReachIn G Q s0 y := by
      let U0 : Finset V := Q.filter (fun w => ReachIn G Q s0 w)
      by_contra hno; push Not at hno
      have hU0_ne : U0.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨hs0Q, reachIn_refl hs0Q⟩⟩
      have hU0_le : U0.card + 4 ≤ Fintype.card V := by
        have h1 : U0.card ≤ Q.card := Finset.card_le_card (Finset.filter_subset _ Q)
        omega
      have hU0_bd : outBoundary G U0 ⊆ {t0} := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxNU0, u, huU0, hux⟩
        rcases Finset.mem_filter.mp huU0 with ⟨huQ, hreach⟩
        by_cases hxQ : x ∈ Q
        · exact ((Finset.mem_sdiff.mp hxNU0).2
            (Finset.mem_filter.mpr ⟨hxQ, reachIn_step hreach hux hxQ⟩)).elim
        · have hxbd := hQ_bd (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxQ⟩, u, huQ, hux⟩)
          rw [ht0_eq] at hxbd; simp only [Finset.mem_insert, Finset.mem_singleton] at hxbd
          rcases hxbd with h | h
          · exact (hno u (Finset.mem_filter.mpr ⟨huQ, h ▸ hux⟩) hreach).elim
          · exact Finset.mem_singleton.mpr h
      have hbd1 : (outBoundary G U0).card ≤ 1 := (Finset.card_le_card hU0_bd).trans (by simp)
      have := hno_f1 U0 hU0_ne hU0_le; omega
    obtain ⟨LQ, hLQ2, pQ, hpQ, hLQnd, hLQch, hLQsub, hLQwrap, hpQnd, hpQch, hpQh, hpQl, hpQsub, hLQpQ⟩ :=
      cycle_and_path_le1 G hloop hori Q YQ hYQ_sub hQ_le5 hQdeg1 hQdeg2 hs0Q hs0_reach
    have hq0r0 : G.Adj (pQ.getLast hpQ) r0 := (Finset.mem_filter.mp hpQl).2
    have hr0_deg2 : 2 ≤ (R.filter (fun w => G.Adj r0 w)).card := by
      have hnot_s1 : ¬ G.Adj r0 s1 := fun h => hr0_notY1 (Finset.mem_filter.mpr ⟨hr0R, h⟩)
      have hsub : outSet G r0 ⊆ insert s2 (R.filter (fun w => G.Adj r0 w)) := by
        intro z hz; have hz' := (Finset.mem_filter.mp hz).2
        by_cases hzR : z ∈ R
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzR, hz'⟩)
        · have hzS : z ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzR⟩, r0, hr0R, hz'⟩
          rw [hS12] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with rfl | rfl
          · exact (hnot_s1 hz').elim
          · exact Finset.mem_insert_self _ _
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hr0_3 := hdeg r0; rw [outdegree_eq_outSet_card] at hr0_3; omega
    -- Split on s0 = s1 vs s0 = s2!
    rw [hS12] at hs0S; simp only [Finset.mem_insert, Finset.mem_singleton] at hs0S
    rcases hs0S with hs01 | hs02
    · -- s0 = s1: use r4_step_and_cycle to get y0 ∈ Y1 (r0 → y0 → s1) and cycle C_R ⊆ R with |C_R ∩ {r0, y0}| ≤ 1!
      obtain ⟨y0, hy0E, hr0y0, ℓR, cR, hcR, hcRsub, hcR_le1⟩ :=
        r4_step_and_cycle G hloop hori R hR4 hr0R hRdeg1 hr0_deg2
      have hy0Y1 : y0 ∈ Y1 := hY1_eq_erase.symm ▸ hy0E
      have hy0R : y0 ∈ R := (Finset.mem_erase.mp hy0E).2
      have hy0_ne : r0 ≠ y0 := (Finset.mem_erase.mp hy0E).1.symm
      have hy0s1 : G.Adj y0 s1 := (Finset.mem_filter.mp hy0Y1).2
      have hC0 := isDirectedCycle_of_list G LQ hLQ2 hLQnd hLQch hLQwrap
      have hC1 := isDirectedCycle_append_paths G pQ [r0, y0] hpQ (List.cons_ne_nil _ _) hpQnd
        (by simp [hy0_ne]) hpQch (by simp [hr0y0])
        (fun u huQ huR => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at huR
          rcases huR with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj_RQ hr0R (hpQsub u huQ)
          · exact Finset.disjoint_left.mp hdisj_RQ hy0R (hpQsub u huQ))
        (by simpa using hq0r0) (by simpa [hpQh, hs01] using hy0s1)
      refine hr_three_of_cycles _ _ cR hC0 hC1 hcR ?_ ?_
      · intro a ha b hb
        rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
        have hmem : ∀ u, u ∈ pQ ++ [r0, y0] → u ∈ LQ → u ∈ pQ := fun u hu huL =>
          (List.mem_append.mp hu).resolve_right (fun huR => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at huR
            rcases huR with rfl | rfl
            · exact Finset.disjoint_left.mp hdisj_RQ hr0R (hLQsub u huL)
            · exact Finset.disjoint_left.mp hdisj_RQ hy0R (hLQsub u huL))
        exact hLQpQ a b ha.2 (hmem a ha.1 ha.2) hb.2 (hmem b hb.1 hb.2)
      · intro a ha b hb
        rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
        have hf : ∀ u, u ∈ Set.range cR → (u ∈ LQ ∨ u ∈ pQ ++ [r0, y0]) → u = r0 ∨ u = y0 := by
          intro u ⟨i, hi⟩ hu01
          have huR : u ∈ R := hi ▸ hcRsub i
          rcases hu01 with huL | hu1
          · exact (Finset.disjoint_left.mp hdisj_RQ huR (hLQsub u huL)).elim
          · rcases List.mem_append.mp hu1 with hup | hur
            · exact (Finset.disjoint_left.mp hdisj_RQ huR (hpQsub u hup)).elim
            · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hur
        exact hcR_le1 a b ha.1 (hf a ha.1 ha.2) hb.1 (hf b hb.1 hb.2)
    · -- s0 = s2: split on whether r0 → s2!
      by_cases hr0s2 : G.Adj r0 s2
      · -- Direct: C0 = LQ, C1 = pQ ++ [r0], C2 = any cycle in R!
        have : Nonempty {x : V // x ∈ R} := ⟨⟨r0, hr0R⟩⟩
        obtain ⟨ℓR, cR_sub, hcR_sub⟩ := exists_cycle_of_deg_ge1 (indDigraph G R) (fun x => hloop x.1)
          (fun x => by rw [indDigraph_outdegree]; exact hRdeg1 x.1 x.2)
        let cR : Fin ℓR → V := fun i => (cR_sub i).1
        have hcR : IsDirectedCycle G cR :=
          ⟨hcR_sub.1, fun i j hij => hcR_sub.2.1 (Subtype.ext hij), hcR_sub.2.2⟩
        have hC0 := isDirectedCycle_of_list G LQ hLQ2 hLQnd hLQch hLQwrap
        have hC1 := isDirectedCycle_append_paths G pQ [r0] hpQ (List.cons_ne_nil _ _) hpQnd (by simp)
          hpQch (by simp)
          (fun u huQ hur => by
            simp only [List.mem_singleton] at hur
            exact Finset.disjoint_left.mp hdisj_RQ (hur ▸ hr0R) (hpQsub u huQ))
          (by simpa using hq0r0) (by simpa [hpQh, hs02] using hr0s2)
        refine hr_three_of_cycles _ _ cR hC0 hC1 hcR ?_ ?_
        · intro a ha b hb
          rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
          have hmem : ∀ u, u ∈ pQ ++ [r0] → u ∈ LQ → u ∈ pQ := fun u hu huL =>
            (List.mem_append.mp hu).resolve_right (fun hur => by
              simp only [List.mem_singleton] at hur
              exact Finset.disjoint_left.mp hdisj_RQ (hur ▸ hr0R) (hLQsub u huL))
          exact hLQpQ a b ha.2 (hmem a ha.1 ha.2) hb.2 (hmem b hb.1 hb.2)
        · intro a ha b hb
          rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
          have hf : ∀ u, u ∈ Set.range cR → (u ∈ LQ ∨ u ∈ pQ ++ [r0]) → u = r0 := by
            intro u ⟨i, hi⟩ hu01
            have huR : u ∈ R := hi ▸ (cR_sub i).2
            rcases hu01 with huL | hu1
            · exact (Finset.disjoint_left.mp hdisj_RQ huR (hLQsub u huL)).elim
            · rcases List.mem_append.mp hu1 with hup | hur
              · exact (Finset.disjoint_left.mp hdisj_RQ huR (hpQsub u hup)).elim
              · exact List.mem_singleton.mp hur
          exact (hf a ha.1 ha.2).trans (hf b hb.1 hb.2).symm
      · -- ¬ G.Adj r0 s2 AND ¬ G.Adj r0 s1 → outdeg_R(r0) = 3, so r0 beats ALL of Y1, and Y1 has a cycle!
        have hr0_deg3 : (R.filter (fun w => G.Adj r0 w)).card = 3 := by
          have hsub : outSet G r0 ⊆ R.filter (fun w => G.Adj r0 w) := by
            intro z hz; have hz' := (Finset.mem_filter.mp hz).2
            by_cases hzR : z ∈ R
            · exact Finset.mem_filter.mpr ⟨hzR, hz'⟩
            · have hzS : z ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzR⟩, r0, hr0R, hz'⟩
              rw [hS12] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
              rcases hzS with rfl | rfl
              · exact (hr0_notY1 (Finset.mem_filter.mpr ⟨hr0R, hz'⟩)).elim
              · exact (hr0s2 hz').elim
          have hge3 : 3 ≤ (R.filter (fun w => G.Adj r0 w)).card := by
            have := Finset.card_le_card hsub; have hr0_3 := hdeg r0; rw [outdegree_eq_outSet_card] at hr0_3; omega
          have hle3 : (R.filter (fun w => G.Adj r0 w)).card ≤ 3 := by
            have hsub2 : R.filter (fun w => G.Adj r0 w) ⊆ R.erase r0 :=
              fun w hw => Finset.mem_erase.mpr ⟨fun h => hloop r0 (h ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
            have := Finset.card_le_card hsub2; rw [Finset.card_erase_of_mem hr0R, hR4] at this; omega
          omega
        have hr0_all_Y1 : ∀ y ∈ Y1, G.Adj r0 y := by
          have heq : R.filter (fun w => G.Adj r0 w) = Y1 :=
            Finset.eq_of_subset_of_card_le
              (fun w hw => hY1_eq_erase.symm ▸ Finset.mem_erase.mpr
                ⟨fun h => hloop r0 (h ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩)
              (by omega)
          intro y hy; exact (Finset.mem_filter.mp (heq.symm ▸ hy)).2
        have hY1_deg1 : ∀ y ∈ Y1, 1 ≤ (Y1.filter (fun z => G.Adj y z)).card := by
          intro y hy
          have hsub : R.filter (fun z => G.Adj y z) ⊆ Y1.filter (fun z => G.Adj y z) := by
            intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzR, hyz⟩
            have hzr0 : z ≠ r0 := fun h => hori r0 y (hr0_all_Y1 y hy) (h ▸ hyz)
            exact Finset.mem_filter.mpr ⟨hY1_eq_erase.symm ▸ Finset.mem_erase.mpr ⟨hzr0, hzR⟩, hyz⟩
          exact (hRdeg1 y (hY1_sub_R hy)).trans (Finset.card_le_card hsub)
        obtain ⟨y0, hy0Y2⟩ := Finset.card_pos.mp (by omega : 0 < Y2.card)
        have hy0R : y0 ∈ R := hY2_sub_R hy0Y2
        have hy0s2 : G.Adj y0 s2 := (Finset.mem_filter.mp hy0Y2).2
        have hy0_ne : y0 ≠ r0 := fun h => hr0s2 (h ▸ hy0s2)
        have hy0Y1 : y0 ∈ Y1 := hY1_eq_erase.symm ▸ Finset.mem_erase.mpr ⟨hy0_ne, hy0R⟩
        have hr0y0 : G.Adj r0 y0 := hr0_all_Y1 y0 hy0Y1
        have : Nonempty {x : V // x ∈ Y1} := ⟨⟨y0, hy0Y1⟩⟩
        obtain ⟨ℓY, cY_sub, hcY_sub⟩ := exists_cycle_of_deg_ge1 (indDigraph G Y1) (fun x => hloop x.1)
          (fun x => by rw [indDigraph_outdegree]; exact hY1_deg1 x.1 x.2)
        let cY : Fin ℓY → V := fun i => (cY_sub i).1
        have hcY : IsDirectedCycle G cY :=
          ⟨hcY_sub.1, fun i j hij => hcY_sub.2.1 (Subtype.ext hij), hcY_sub.2.2⟩
        have hC0 := isDirectedCycle_of_list G LQ hLQ2 hLQnd hLQch hLQwrap
        have hC1 := isDirectedCycle_append_paths G pQ [r0, y0] hpQ (List.cons_ne_nil _ _) hpQnd
          (by simp [hy0_ne.symm]) hpQch (by simp [hr0y0])
          (fun u huQ huR => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at huR
            rcases huR with rfl | rfl
            · exact Finset.disjoint_left.mp hdisj_RQ hr0R (hpQsub u huQ)
            · exact Finset.disjoint_left.mp hdisj_RQ hy0R (hpQsub u huQ))
          (by simpa using hq0r0) (by simpa [hpQh, hs02] using hy0s2)
        refine hr_three_of_cycles _ _ cY hC0 hC1 hcY ?_ ?_
        · intro a ha b hb
          rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
          have hmem : ∀ u, u ∈ pQ ++ [r0, y0] → u ∈ LQ → u ∈ pQ := fun u hu huL =>
            (List.mem_append.mp hu).resolve_right (fun huR => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at huR
              rcases huR with rfl | rfl
              · exact Finset.disjoint_left.mp hdisj_RQ hr0R (hLQsub u huL)
              · exact Finset.disjoint_left.mp hdisj_RQ hy0R (hLQsub u huL))
          exact hLQpQ a b ha.2 (hmem a ha.1 ha.2) hb.2 (hmem b hb.1 hb.2)
        · intro a ha b hb
          rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
          have hf : ∀ u, u ∈ Set.range cY → (u ∈ LQ ∨ u ∈ pQ ++ [r0, y0]) → u = y0 := by
            intro u ⟨i, hi⟩ hu01
            have huY1 : u ∈ Y1 := hi ▸ (cY_sub i).2
            have huR : u ∈ R := hY1_sub_R huY1
            rcases hu01 with huL | hu1
            · exact (Finset.disjoint_left.mp hdisj_RQ huR (hLQsub u huL)).elim
            · rcases List.mem_append.mp hu1 with hup | hur
              · exact (Finset.disjoint_left.mp hdisj_RQ huR (hpQsub u hup)).elim
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hur
                rcases hur with rfl | rfl
                · exact (hr0_notY1 huY1).elim
                · rfl
          exact (hf a ha.1 ha.2).trans (hf b hb.1 hb.2).symm

/-- Helper for `hr_k3_le10`: the unique remaining case `n = 10, M = 4, |R| = 5, |S| = 2, |Z| = 2`,
where `B = S ∪ Z` and `A ⊆ R`. -/
private lemma hr_k3_M4_R5 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 3 ≤ outdegree G v)
    (v0 : V) (R S Z : Finset V)
    (hR5 : R.card = 5) (hS2 : S.card = 2) (hZ2 : Z.card = 2)
    (hbdry : outBoundary G R = S)
    (hv0R : v0 ∉ R) (hv0S : v0 ∉ S) (hv0Z : v0 ∉ Z)
    (hdisj_RS : Disjoint R S) (hdisj_RZ : Disjoint R Z) (hdisj_SZ : Disjoint S Z)
    (hA_sub_R : outSet G v0 ⊆ R)
    (hSZ_sub_B : S ∪ Z ⊆ inSet G v0)
    (hV_eq : R ∪ S ∪ Z ∪ {v0} = univ) :
    HasHRCycles G 3 := by
  classical
  have hRdeg1 : ∀ x ∈ R, 1 ≤ (R.filter (fun w => G.Adj x w)).card := by
    intro x hx
    have hsub : outSet G x ⊆ R.filter (fun w => G.Adj x w) ∪ S := by
      intro w hw; have hxw := (Finset.mem_filter.mp hw).2
      by_cases hwR : w ∈ R
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwR, hxw⟩)
      · exact Finset.mem_union_right _ (hbdry ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, x, hx, hxw⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
  -- Some a1 ∈ A = outSet G v0 must have an arc to some s1 ∈ S (else ∑_{x ∈ R} outdeg_R(x) ≥ 3|A| + (5 - |A|) ≥ 11 > 10!)
  have hex_as : ∃ a1 ∈ outSet G v0, ∃ s1 ∈ S, G.Adj a1 s1 := by
    by_contra hno; push Not at hno
    have hA_deg3 : ∀ a ∈ outSet G v0, 3 ≤ (R.filter (fun w => G.Adj a w)).card := by
      intro a ha
      have hsub : outSet G a ⊆ R.filter (fun w => G.Adj a w) := by
        intro w hw; have haw := (Finset.mem_filter.mp hw).2
        by_cases hwR : w ∈ R
        · exact Finset.mem_filter.mpr ⟨hwR, haw⟩
        · have hwS : w ∈ S := hbdry ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, a, hA_sub_R ha, haw⟩
          exact (hno a ha w hwS haw).elim
      have := Finset.card_le_card hsub; have ha3 := hdeg a; rw [outdegree_eq_outSet_card] at ha3; omega
    have hsum_ge : 11 ≤ ∑ x ∈ R, (R.filter (fun w => G.Adj x w)).card := by
      have hd : Disjoint (outSet G v0) (R \ outSet G v0) := Finset.disjoint_sdiff
      have hsplit := Finset.sum_union (f := fun x => (R.filter (fun w => G.Adj x w)).card) hd
      rw [Finset.union_sdiff_of_subset hA_sub_R] at hsplit
      rw [hsplit]
      have h1 : 3 * (outSet G v0).card ≤ ∑ x ∈ outSet G v0, (R.filter (fun w => G.Adj x w)).card := by
        have := Finset.sum_le_sum (s := outSet G v0) hA_deg3; simpa [mul_comm] using this
      have h2 : (R \ outSet G v0).card ≤ ∑ x ∈ R \ outSet G v0, (R.filter (fun w => G.Adj x w)).card := by
        have := Finset.sum_le_sum (s := R \ outSet G v0) (fun x hx => hRdeg1 x (Finset.mem_sdiff.mp hx).1)
        simpa using this
      have hA3 : 3 ≤ (outSet G v0).card := hdeg v0
      have hsd : (R \ outSet G v0).card = 5 - (outSet G v0).card := by
        rw [Finset.card_sdiff_of_subset hA_sub_R, hR5]
      have hAle5 : (outSet G v0).card ≤ 5 := (Finset.card_le_card hA_sub_R).trans (by omega)
      omega
    have hsum_le : ∑ x ∈ R, (R.filter (fun w => G.Adj x w)).card ≤ 10 := by
      rw [← crossEdges_card_eq_sum_out]
      have := oriented_internal_sum_le G hloop hori R; rw [hR5] at this; omega
    omega
  obtain ⟨a1, ha1A, s1, hs1S, ha1s1⟩ := hex_as
  have ha1R : a1 ∈ R := hA_sub_R ha1A
  have hv0a1 : G.Adj v0 a1 := (Finset.mem_filter.mp ha1A).2
  have hs1v0 : G.Adj s1 v0 := (Finset.mem_filter.mp (hSZ_sub_B (Finset.mem_union_left _ hs1S))).2
  have hS_er : (S.erase s1).card = 1 := by rw [Finset.card_erase_of_mem hs1S, hS2]
  obtain ⟨s2, hs2_eq⟩ := Finset.card_eq_one.mp hS_er
  have hs2_e : s2 ∈ S.erase s1 := by rw [hs2_eq]; simp
  have hs2S : s2 ∈ S := (Finset.mem_erase.mp hs2_e).2
  have hs21 : s2 ≠ s1 := (Finset.mem_erase.mp hs2_e).1
  have hS12 : S = {s1, s2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; by_cases h1 : x = s1
      · exact Or.inl h1
      · have : x ∈ S.erase s1 := Finset.mem_erase.mpr ⟨h1, hx⟩
        rw [hs2_eq] at this; exact Or.inr (Finset.mem_singleton.mp this)
    · rintro (rfl | rfl); exact hs1S; exact hs2S
  -- 3-cycle C_v0 = [v0, a1, s1]
  have hne_v0a1 : v0 ≠ a1 := fun h => hv0R (h ▸ ha1R)
  have hne_v0s1 : v0 ≠ s1 := fun h => hv0S (h ▸ hs1S)
  have hne_a1s1 : a1 ≠ s1 := fun h => Finset.disjoint_left.mp hdisj_RS ha1R (h ▸ hs1S)
  have hC_v0 : IsDirectedCycle G (fun i : Fin 3 => [v0, a1, s1][i]) :=
    isDirectedCycle_three G hne_v0a1 hne_v0s1 hne_a1s1 hv0a1 ha1s1 hs1v0
  -- Consider U2 = insert s2 Z (size 3, disjoint from R ∪ {v0, s1}!)
  let U2 : Finset V := insert s2 Z
  have hs2_notZ : s2 ∉ Z := Finset.disjoint_left.mp hdisj_SZ hs2S
  have hU2_3 : U2.card = 3 := by rw [Finset.card_insert_of_notMem hs2_notZ, hZ2]
  have hdisj_RU2 : Disjoint R U2 := by
    rw [Finset.disjoint_insert_right]; exact ⟨Finset.disjoint_left.mp hdisj_RS.symm hs2S, hdisj_RZ⟩
  have hv0_notU2 : v0 ∉ U2 := by simp [U2, hv0Z]; intro h; exact hv0S (h ▸ hs2S)
  have hs1_notU2 : s1 ∉ U2 := by simp [U2, hs21.symm, Finset.disjoint_left.mp hdisj_SZ hs1S]
  let Q2 : Finset V := U2.filter (fun u => ReachIn G U2 s2 u)
  have hs2Q2 : s2 ∈ Q2 := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, reachIn_refl (Finset.mem_insert_self _ _)⟩
  have hQ2_sub_U2 : Q2 ⊆ U2 := Finset.filter_subset _ _
  by_cases hex_out : ∃ w2 ∈ Q2, ∃ r2 ∈ R, G.Adj w2 r2
  · -- Path p2 in U2 from s2 to w2 → r2 ∈ R!
    obtain ⟨w2, hw2Q2, r2, hr2R, hw2r2⟩ := hex_out
    obtain ⟨p0, hp0, hch0, hh0, hl0, hsub0⟩ := (Finset.mem_filter.mp hw2Q2).2
    obtain ⟨p2, hp2, hp2nd, hp2ch, hp2h, hp2l, hp2sub'⟩ := shorten_walk p0 hp0 hch0
    have hp2sub : ∀ z ∈ p2, z ∈ U2 := fun z hz => hsub0 z (hp2sub' z hz)
    have hp2h' : p2.head hp2 = s2 := hp2h.trans hh0
    have hlast2 : G.Adj (p2.getLast hp2) r2 := (hp2l.trans hl0).symm ▸ hw2r2
    -- Apply cycle_and_path_le1 on (R, Y2, r2)!
    let Y2 : Finset V := R.filter (fun r => G.Adj r s2)
    have hY2_sub_R : Y2 ⊆ R := Finset.filter_subset _ _
    have hY2_ne : Y2.Nonempty := by
      have hs2_bd : s2 ∈ outBoundary G R := hbdry.symm ▸ hs2S
      obtain ⟨r, hrR, hrs2⟩ := (Finset.mem_filter.mp hs2_bd).2
      exact ⟨r, Finset.mem_filter.mpr ⟨hrR, hrs2⟩⟩
    have hRdeg2 : ∀ x ∈ R \ Y2, 2 ≤ (R.filter (fun w => G.Adj x w)).card := by
      intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxNY2⟩
      have hnot_s2 : ¬ G.Adj x s2 := fun h => hxNY2 (Finset.mem_filter.mpr ⟨hxR, h⟩)
      have hsub : outSet G x ⊆ insert s1 (R.filter (fun w => G.Adj x w)) := by
        intro w hw; have hxw := (Finset.mem_filter.mp hw).2
        by_cases hwR : w ∈ R
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwR, hxw⟩)
        · have hwS : w ∈ S := hbdry ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, x, hxR, hxw⟩
          rw [hS12] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact (hnot_s2 hxw).elim
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hx3 := hdeg x; rw [outdegree_eq_outSet_card] at hx3; omega
    have hr2_reach : ∃ y ∈ Y2, ReachIn G R r2 y := by
      let U : Finset V := R.filter (fun w => ReachIn G R r2 w)
      by_contra hno; push Not at hno
      have hU_sub : U ⊆ R \ Y2 := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwR, hr⟩
        exact Finset.mem_sdiff.mpr ⟨hwR, fun hwY => hno w hwY hr⟩
      have hU_deg2 : ∀ u ∈ U, 2 ≤ (U.filter (fun w => G.Adj u w)).card := by
        intro u hu; rcases Finset.mem_filter.mp hu with ⟨huR, hr⟩
        have hsub : R.filter (fun w => G.Adj u w) ⊆ U.filter (fun w => G.Adj u w) :=
          fun w hw => Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, reachIn_step hr (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hw).1⟩,
              (Finset.mem_filter.mp hw).2⟩
        exact (hRdeg2 u (hU_sub hu)).trans (Finset.card_le_card hsub)
      have hUne : U.Nonempty := ⟨r2, Finset.mem_filter.mpr ⟨hr2R, reachIn_refl hr2R⟩⟩
      have hU5 := oriented_subset_card_ge G hloop hori U hUne 2 hU_deg2
      have hRY2_le4 : (R \ Y2).card ≤ 4 := by
        rw [Finset.card_sdiff_of_subset hY2_sub_R, hR5]; have := Finset.card_pos.mpr hY2_ne; omega
      have := Finset.card_le_card hU_sub; omega
    obtain ⟨L, hL2, q2, hq2, hLnd, hLch, hLsub, hLwrap, hq2nd, hq2ch, hq2h, hq2l, hq2sub, hLq2⟩ :=
      cycle_and_path_le1 G hloop hori R Y2 hY2_sub_R (by omega) hRdeg1 hRdeg2 hr2R hr2_reach
    have hC0 := isDirectedCycle_of_list G L hL2 hLnd hLch hLwrap
    have hC1 := isDirectedCycle_append_paths G p2 q2 hp2 hq2 hp2nd hq2nd hp2ch hq2ch
      (fun u hu2 huq => Finset.disjoint_left.mp hdisj_RU2 (hq2sub u huq) (hp2sub u hu2))
      (hq2h.symm ▸ hlast2) (hp2h'.symm ▸ (Finset.mem_filter.mp hq2l).2)
    refine hr_three_of_cycles _ _ _ hC0 hC1 hC_v0 ?_ ?_
    · intro a ha b hb
      rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
      have hmem : ∀ u, u ∈ p2 ++ q2 → u ∈ L → u ∈ q2 := fun u hu huL =>
        (List.mem_append.mp hu).resolve_left (fun hu2 =>
          Finset.disjoint_left.mp hdisj_RU2 (hLsub u huL) (hp2sub u hu2))
      exact hLq2 a b ha.2 (hmem a ha.1 ha.2) hb.2 (hmem b hb.1 hb.2)
    · intro a ha b hb
      rw [range_getElem_eq_set, range_getElem_eq_set] at ha hb
      have hf : ∀ u, u ∈ Set.range (fun i : Fin 3 => [v0, a1, s1][i]) → (u ∈ L ∨ u ∈ p2 ++ q2) → u = a1 := by
        intro u ⟨i, hi⟩ hu01
        fin_cases i
        · exfalso; dsimp at hi; subst hi
          rcases hu01 with huL | hu1
          · exact hv0R (hLsub v0 huL)
          · rcases List.mem_append.mp hu1 with hup | huq
            · exact hv0_notU2 (hp2sub v0 hup)
            · exact hv0R (hq2sub v0 huq)
        · exact hi.symm
        · exfalso; dsimp at hi; subst hi
          rcases hu01 with huL | hu1
          · exact Finset.disjoint_left.mp hdisj_RS (hLsub s1 huL) hs1S
          · rcases List.mem_append.mp hu1 with hup | huq
            · exact hs1_notU2 (hp2sub s1 hup)
            · exact Finset.disjoint_left.mp hdisj_RS (hq2sub s1 huq) hs1S
      exact (hf a ha.1 ha.2).trans (hf b hb.1 hb.2).symm
  · -- No vertex of Q2 has an arc to R! So outBoundary G Q2 ⊆ {v0, s1}, hence δ^+(Q2) ≥ 1!
    push Not at hex_out
    have hQ2_deg1 : ∀ u ∈ Q2, 1 ≤ (Q2.filter (fun w => G.Adj u w)).card := by
      intro u hu
      have huU2 : u ∈ U2 := hQ2_sub_U2 hu
      have hreach := (Finset.mem_filter.mp hu).2
      have hsub : outSet G u ⊆ Q2.filter (fun w => G.Adj u w) ∪ {v0, s1} := by
        intro w hw; have huw := (Finset.mem_filter.mp hw).2
        by_cases hwU2 : w ∈ U2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hwU2, reachIn_step hreach huw hwU2⟩, huw⟩)
        · refine Finset.mem_union_right _ ?_
          have hwV : w ∈ R ∪ S ∪ Z ∪ {v0} := hV_eq ▸ Finset.mem_univ w
          simp only [Finset.mem_union, Finset.mem_singleton] at hwV
          rcases hwV with ((hwR | hwS) | hwZ) | rfl
          · exact (hex_out u hu w hwR huw).elim
          · rw [hS12] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            rcases hwS with hw1 | hw2
            · simp [hw1]
            · exact (hwU2 (hw2 ▸ Finset.mem_insert_self s2 Z)).elim
          · exact (hwU2 (Finset.mem_insert_of_mem hwZ)).elim
          · simp
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({v0, s1} : Finset V).card ≤ 2 := Finset.card_le_two
      have hu3 := hdeg u; rw [outdegree_eq_outSet_card] at hu3; omega
    have : Nonempty {x : V // x ∈ R} := ⟨⟨a1, ha1R⟩⟩
    obtain ⟨ℓR, cR_sub, hcR_sub⟩ := exists_cycle_of_deg_ge1 (indDigraph G R) (fun x => hloop x.1)
      (fun x => by rw [indDigraph_outdegree]; exact hRdeg1 x.1 x.2)
    have : Nonempty {x : V // x ∈ Q2} := ⟨⟨s2, hs2Q2⟩⟩
    obtain ⟨ℓQ, cQ_sub, hcQ_sub⟩ := exists_cycle_of_deg_ge1 (indDigraph G Q2) (fun x => hloop x.1)
      (fun x => by rw [indDigraph_outdegree]; exact hQ2_deg1 x.1 x.2)
    let cR : Fin ℓR → V := fun i => (cR_sub i).1
    let cQ : Fin ℓQ → V := fun i => (cQ_sub i).1
    have hcR : IsDirectedCycle G cR := ⟨hcR_sub.1, fun i j hij => hcR_sub.2.1 (Subtype.ext hij), hcR_sub.2.2⟩
    have hcQ : IsDirectedCycle G cQ := ⟨hcQ_sub.1, fun i j hij => hcQ_sub.2.1 (Subtype.ext hij), hcQ_sub.2.2⟩
    refine hr_three_of_cycles cR cQ _ hcR hcQ hC_v0 ?_ ?_
    · intro a ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      dsimp only [cR, cQ] at hj hi
      exact (Finset.disjoint_left.mp hdisj_RU2 (hj ▸ (cR_sub j).2) (hQ2_sub_U2 (hi ▸ (cQ_sub i).2))).elim
    · intro a ha b hb
      have hf : ∀ u, u ∈ Set.range (fun i : Fin 3 => [v0, a1, s1][i]) →
          (u ∈ Set.range cR ∨ u ∈ Set.range cQ) → u = a1 := by
        intro u ⟨i, hi⟩ hu01
        fin_cases i
        · exfalso; dsimp at hi; subst hi
          rcases hu01 with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact hv0R (hj ▸ (cR_sub j).2)
          · exact hv0_notU2 (hQ2_sub_U2 (hj ▸ (cQ_sub j).2))
        · exact hi.symm
        · exfalso; dsimp at hi; subst hi
          rcases hu01 with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact Finset.disjoint_left.mp hdisj_RS (hj ▸ (cR_sub j).2) hs1S
          · exact hs1_notU2 (hQ2_sub_U2 (hj ▸ (cQ_sub j).2))
      exact (hf a ha.1 ha.2).trans (hf b hb.1 hb.2).symm

/-- Complete proof of Hoang-Reed for `k = 3` on oriented graphs with `n ≤ 10`. -/
private theorem hr_k3_le10 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 10)
    (hloop : ∀ v, ¬ G.Adj v v) (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, 3 ≤ outdegree G v) :
    HasHRCycles G 3 := by
  classical
  -- First check if there exists any small `f ≤ 1` cut!
  by_cases hex_f1 : ∃ X : Finset V, X.Nonempty ∧ X.card + 4 ≤ Fintype.card V ∧ (outBoundary G X).card ≤ 1
  · obtain ⟨X, hXne, hXle, hXbd⟩ := hex_f1
    exact hr_k3_of_f1 G hn hloop hori hdeg X hXne hXle hXbd
  push Not at hex_f1
  have hno_f1 : ∀ X : Finset V, X.Nonempty → X.card + 4 ≤ Fintype.card V → 2 ≤ (outBoundary G X).card :=
    fun X hne hle => by have := hex_f1 X hne hle; omega
  obtain ⟨v0, hM3, hMmax⟩ := exists_max_indeg G hdeg
  set A := outSet G v0 with hA_def
  set B := inSet G v0 with hB_def
  have hA3 : 3 ≤ A.card := hdeg v0
  rcases menger_flower_or_cut G hloop hdeg v0 with hok |
    ⟨R, S, hRne, hv0R, hv0S, hdisj_RS, hdisj_RB, hAsubR, hSlt, hbdry, hRdeg⟩
  · exact hok
  let Z : Finset V := univ \ (R ∪ S ∪ {v0})
  have hRS_sub : R ∪ S ∪ {v0} ⊆ univ := Finset.subset_univ _
  have hRS_card : (R ∪ S ∪ {v0}).card = R.card + S.card + 1 := by
    have h1 : Disjoint (R ∪ S) ({v0} : Finset V) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]; push Not; exact ⟨hv0R, hv0S⟩
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hdisj_RS, Finset.card_singleton]
  have hZ_card : R.card + S.card + Z.card + 1 = Fintype.card V := by
    have h1 := Finset.card_sdiff_of_subset hRS_sub
    change Z.card = univ.card - (R ∪ S ∪ {v0}).card at h1
    rw [Finset.card_univ, hRS_card] at h1
    have hle := Finset.card_le_card hRS_sub
    rw [Finset.card_univ, hRS_card] at hle; omega
  have hdisj_RZ : Disjoint R Z := Finset.disjoint_left.mpr fun x hxR hxZ =>
    (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hxR))
  have hdisj_SZ : Disjoint S Z := Finset.disjoint_left.mpr fun x hxS hxZ =>
    (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hxS))
  have hv0Z : v0 ∉ Z := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hB_sub_SZ : B ⊆ S ∪ Z := by
    intro x hxB
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [Finset.mem_union, Finset.mem_singleton]; push Not
      refine ⟨⟨fun hxR => Finset.disjoint_left.mp hdisj_RB hxR hxB, hxS⟩,
        fun hxv0 => hloop v0 (hxv0 ▸ (Finset.mem_filter.mp hxB).2)⟩
  have hSZ_geM : B.card ≤ S.card + Z.card := by
    have := Finset.card_le_card hB_sub_SZ
    rw [Finset.card_union_of_disjoint hdisj_SZ] at this; exact this
  have hR_le_n4 : R.card + 4 ≤ Fintype.card V := by omega
  have hRbd_ge2 : 2 ≤ (outBoundary G R).card := hno_f1 R hRne hR_le_n4
  have hS_eq2 : S.card = 2 := by have := Finset.card_le_card hbdry; omega
  have hbdry_eq : outBoundary G R = S := Finset.eq_of_subset_of_card_le hbdry (by omega)
  have hR_ge3 : 3 ≤ R.card := by
    have := oriented_subset_card_ge G hloop hori R hRne 1 (fun x hx => by have := hRdeg x hx; omega)
    omega
  by_cases hR3 : R.card = 3
  · exact hr_k3_of_R3 G hn hloop hori hdeg hno_f1 R hR3 (by rw [hbdry_eq, hS_eq2])
  by_cases hR4 : R.card = 4
  · exact hr_k3_of_R4 G hn hloop hori hdeg hno_f1 R hR4 (by rw [hbdry_eq, hS_eq2])
  -- Remaining case: |R| ≥ 5, |S| = 2, |Z| ∈ {1, 2}!
  have hR_ge5 : 5 ≤ R.card := by omega
  have hZ_ge1 : 1 ≤ Z.card := by omega
  have hZ_le2 : Z.card ≤ 2 := by omega
  -- Every z ∈ Z has inSet G z ⊆ S ∪ Z (neither R nor v0 sends arcs into Z!)
  have hZ_in_SZ : ∀ z ∈ Z, inSet G z ⊆ S ∪ Z := by
    intro z hzZ x hx
    have hxz := (Finset.mem_filter.mp hx).2
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [Finset.mem_union, Finset.mem_singleton]; push Not
      refine ⟨⟨fun hxR => ?_, hxS⟩, fun hxv0 => ?_⟩
      · have hzS : z ∈ S := hbdry_eq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzR => Finset.disjoint_left.mp hdisj_RZ hzR hzZ⟩,
            x, hxR, hxz⟩
        exact Finset.disjoint_left.mp hdisj_SZ hzS hzZ
      · have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv0 ▸ hxz⟩
        by_cases hzS : z ∈ S
        · exact Finset.disjoint_left.mp hdisj_SZ hzS hzZ
        · exact Finset.disjoint_left.mp hdisj_RZ (hAsubR (Finset.mem_sdiff.mpr ⟨hzA, hzS⟩)) hzZ
  -- Hence ∑_{z ∈ Z} indeg(z) < 3 * |Z|, so M = 3 is impossible!
  have hM_ne3 : B.card ≠ 3 := by
    intro hM3_eq
    have hZ_in_sum : ∑ z ∈ Z, (inSet G z).card ≤ (crossEdges G S Z).card + (crossEdges G Z Z).card := by
      rw [crossEdges_card_eq_sum_in, crossEdges_card_eq_sum_in, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      have hs : inSet G z ⊆ S.filter (fun x => G.Adj x z) ∪ Z.filter (fun x => G.Adj x z) := fun x hx => by
        rcases Finset.mem_union.mp (hZ_in_SZ z hz hx) with hxS | hxZ
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp hx).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxZ, (Finset.mem_filter.mp hx).2⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have hSZ_le : (crossEdges G S Z).card ≤ 2 * Z.card := by
      have := Finset.card_le_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (S ×ˢ Z))
      rw [Finset.card_product, hS_eq2] at this
      change (crossEdges G S Z).card ≤ 2 * Z.card at this; exact this
    have hZZ_le := oriented_internal_sum_le G hloop hori Z
    have hZ_lt : ∑ z ∈ Z, (inSet G z).card < 3 * Z.card := by
      interval_cases Z.card <;> omega
    have htot_in : ∑ v : V, (inSet G v).card = ∑ v ∈ univ \ Z, (inSet G v).card + ∑ z ∈ Z, (inSet G z).card := by
      have hpart : (univ : Finset V) = (univ \ Z) ∪ Z := (Finset.sdiff_union_of_subset (Finset.subset_univ Z)).symm
      conv_lhs => rw [hpart]
      exact Finset.sum_union Finset.sdiff_disjoint
    have hrest_le : ∑ v ∈ univ \ Z, (inSet G v).card ≤ 3 * (Fintype.card V - Z.card) := by
      have h1 : ∑ v ∈ univ \ Z, (inSet G v).card ≤ ∑ _ ∈ univ \ Z, 3 :=
        Finset.sum_le_sum fun v _ => by have := hMmax v; omega
      have h2 : (univ \ Z).card = Fintype.card V - Z.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
      simpa [h2, mul_comm] using h1
    have htot_out : 3 * Fintype.card V ≤ ∑ v : V, (outSet G v).card := by
      have h1 : ∑ _ : V, 3 ≤ ∑ v : V, (outSet G v).card :=
        Finset.sum_le_sum fun v _ => by have := hdeg v; rwa [outdegree_eq_outSet_card] at this
      simpa [mul_comm] using h1
    have hsum_eq := sum_outSet_eq_sum_inSet G
    omega
  -- Therefore M = 4, forcing n = 10, |R| = 5, |S| = 2, |Z| = 2, B = S ∪ Z, A ⊆ R!
  have hM4 : B.card = 4 := by omega
  have hR5 : R.card = 5 := by omega
  have hZ2 : Z.card = 2 := by omega
  have hB_eq_SZ : B = S ∪ Z :=
    Finset.eq_of_subset_of_card_le hB_sub_SZ (by rw [Finset.card_union_of_disjoint hdisj_SZ]; omega)
  have hA_sub_R : A ⊆ R := by
    intro a haA
    have haNS : a ∉ S := fun haS => by
      have haB : a ∈ inSet G v0 := by rw [← hB_def, hB_eq_SZ]; exact Finset.mem_union_left _ haS
      exact hori v0 a (Finset.mem_filter.mp haA).2 (Finset.mem_filter.mp haB).2
    exact hAsubR (Finset.mem_sdiff.mpr ⟨haA, haNS⟩)
  have hV_eq : R ∪ S ∪ Z ∪ {v0} = univ := by
    ext x; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_singleton]
    by_cases hxR : x ∈ R; · exact Or.inl (Or.inl (Or.inl hxR))
    by_cases hxS : x ∈ S; · exact Or.inl (Or.inl (Or.inr hxS))
    by_cases hxv0 : x = v0; · exact Or.inr hxv0
    exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxR, hxS, hxv0]⟩))
  exact hr_k3_M4_R5 G hloop hori hdeg v0 R S Z hR5 hS_eq2 hZ2 hbdry_eq hv0R hv0S hv0Z
    hdisj_RS hdisj_RZ hdisj_SZ hA_sub_R (by rw [← hB_def, hB_eq_SZ]) hV_eq

/-- Master induction on `n = |V| ≤ 10`: Hoang-Reed holds for every loopless digraph with `|V| ≤ 10`
and minimum outdegree `k ≥ 1`. -/
private theorem hr_le_ten : ∀ (n : ℕ), n ≤ 10 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
      Fintype.card V = n → 1 ≤ k →
      (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
      HasHRCycles G k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ _ _ G _ k hcard hk hloop hdeg
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨ℓ, c, hc⟩ := exists_cycle_of_deg_ge1 G hloop hdeg
      exact hr_one_of_cycle c hc
    by_cases hk2 : k = 2
    · subst hk2
      exact hr_k2 n V G hcard hloop hdeg
    -- Now k ≥ 3: check if G has a directed 2-cycle!
    by_cases h2cyc : ∃ u v : V, G.Adj u v ∧ G.Adj v u
    · obtain ⟨u, v, huv, hvu⟩ := h2cyc
      exact hr_of_two_cycle G (by omega) hloop hdeg huv hvu
        (fun W _ _ _ H _ hWlt hHloop hHdeg =>
          ih (Fintype.card W) (by omega) (by omega) W H (k - 1) rfl (by omega) hHloop hHdeg)
    · -- G is oriented! Hence 2k + 1 ≤ n ≤ 10, forcing k ∈ {3, 4}!
      push Not at h2cyc
      have hk_le4 : k ≤ 4 := by
        have h := oriented_subset_card_ge G hloop h2cyc univ Finset.univ_nonempty k
          (fun x _ => by have hx := hdeg x; unfold outdegree at hx; exact hx)
        rw [Finset.card_univ] at h; omega
      have hk34 : k = 3 ∨ k = 4 := by omega
      rcases hk34 with rfl | rfl
      · exact hr_k3_le10 G (by omega) hloop h2cyc hdeg
      · exact hr_k4_le10 G (by omega) hloop h2cyc hdeg

end OpgHoandReedH1Proof

theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R4_H2_R1.H1 := by
  intro V _ _ G _ k hn hk _ hloop hdeg
  classical
  exact OpgHoandReedH1Proof.hr_le_ten (Fintype.card V) hn V G k rfl (by omega) hloop hdeg
