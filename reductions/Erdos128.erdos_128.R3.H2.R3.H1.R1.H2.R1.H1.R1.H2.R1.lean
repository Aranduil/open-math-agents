import OMAReductions.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1

/-!
Edge completions, split at the Keevash–Sudakov density n²/5.

For an edge uv let R = V \ (N u ∪ N v). Every set R ∪ P with P ⊆ N u ∪ N v and at least
(n - 1)/2 vertices spans more than n²/50 edges in a counterexample. Both hypotheses add this
bound (HE). The Clebsch graph and its blow-ups satisfy every other hypothesis of the target,
and their sparsest half has this form, {u, v} ∪ R. H1 is the open middle band n²/8 < e < n²/5.
H2 is the band e ≥ n²/5, which is covered by the Keevash–Sudakov theorem (JCTB 2006).
-/

namespace OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  let n := Fintype.card V
  let N := G.neighborFinset
  let d : V → ℕ := fun v => (N v).card
  let e := G.edgeSet.ncard
  Nonempty V → 10 < n → G.CliqueFree 3 → 4 ∣ n →
  Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
  n ^ 2 < 8 * e → 5 * e < n ^ 2 →
  (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
  (∀ I : Finset V, G.IsIndepSet (I : Set V) → 2 * n * (n - I.card) ^ 2 < 25 * (n - 2 * I.card) * e) →
  (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
    23 * I.card + 2 * n < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
  (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
  (∀ D : Finset V, 24 * D.card ≤ n → ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
  (∃ u w : V, let eAB := ∑ x ∈ N u \ N w, ((N w \ N u).filter (G.Adj x)).card
    u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).card ∧ (N u ∩ N w).Nonempty ∧
    25 * (N u ∪ N w).card + 23 * (N u ∩ N w).card < 23 * n ∧
    (N w \ N u).card * n ^ 2 < 25 * (n - 2 * d u) * eAB ∧
    (N u \ N w).card * n ^ 2 < 25 * (n - 2 * d w) * eAB ∧
    8 * n ^ 2 < 25 * (n - 2 * (N u ∩ N w).card) ^ 2) →
  (∀ u w J, J ⊆ N w \ N u → n ≤ 2 * (d u + J.card) + 1 →
    n ^ 2 < 50 * ∑ z ∈ J, ((N u).filter (G.Adj z)).card) →
  (∀ v : V, 2 * (n - d v) ^ 2 + 25 * (∑ u ∈ N v, d u) < 25 * e) →
  27 * (∑ v : V, d v ^ 2) + 2 * n ^ 3 < 33 * n * e →
  (∀ u v : V, G.Adj u v → 4 * (n - d u - d v) ^ 2 * n ^ 2 +
    50 * (n - 2 * d u) * (n - 2 * d v) * (∑ x ∈ N u, ((N v).filter (G.Adj x)).card) <
    50 * (n - 2 * d u) * (n - 2 * d v) * e) →
  (∀ u v : V, G.Adj u v → ∀ P : Set V, P ⊆ ↑(N u ∪ N v) →
    n ≤ 2 * ({x | x ∉ N u ∪ N v} ∪ P).ncard + 1 →
    n ^ 2 < 50 * (G.induce ({x | x ∉ N u ∪ N v} ∪ P)).edgeSet.ncard) →
  ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * (G.induce S).edgeSet.ncard ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  let n := Fintype.card V
  let N := G.neighborFinset
  let d : V → ℕ := fun v => (N v).card
  let e := G.edgeSet.ncard
  Nonempty V → 10 < n → G.CliqueFree 3 → 4 ∣ n →
  Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
  n ^ 2 ≤ 5 * e → 9 * e < 2 * n ^ 2 →
  (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
  (∀ I : Finset V, G.IsIndepSet (I : Set V) → 2 * n * (n - I.card) ^ 2 < 25 * (n - 2 * I.card) * e) →
  (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
    23 * I.card + 2 * n < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
  (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
  (∀ D : Finset V, 24 * D.card ≤ n → ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
  (∃ u w : V, let eAB := ∑ x ∈ N u \ N w, ((N w \ N u).filter (G.Adj x)).card
    u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).card ∧ (N u ∩ N w).Nonempty ∧
    25 * (N u ∪ N w).card + 23 * (N u ∩ N w).card < 23 * n ∧
    (N w \ N u).card * n ^ 2 < 25 * (n - 2 * d u) * eAB ∧
    (N u \ N w).card * n ^ 2 < 25 * (n - 2 * d w) * eAB ∧
    8 * n ^ 2 < 25 * (n - 2 * (N u ∩ N w).card) ^ 2) →
  (∀ u w J, J ⊆ N w \ N u → n ≤ 2 * (d u + J.card) + 1 →
    n ^ 2 < 50 * ∑ z ∈ J, ((N u).filter (G.Adj z)).card) →
  (∀ v : V, 2 * (n - d v) ^ 2 + 25 * (∑ u ∈ N v, d u) < 25 * e) →
  27 * (∑ v : V, d v ^ 2) + 2 * n ^ 3 < 33 * n * e →
  (∀ u v : V, G.Adj u v → 4 * (n - d u - d v) ^ 2 * n ^ 2 +
    50 * (n - 2 * d u) * (n - 2 * d v) * (∑ x ∈ N u, ((N v).filter (G.Adj x)).card) <
    50 * (n - 2 * d u) * (n - 2 * d v) * e) →
  (∀ u v : V, G.Adj u v → ∀ P : Set V, P ⊆ ↑(N u ∪ N v) →
    n ≤ 2 * ({x | x ∉ N u ∪ N v} ∪ P).ncard + 1 →
    n ^ 2 < 50 * (G.induce ({x | x ∉ N u ∪ N v} ∪ P)).edgeSet.ncard) →
  ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * (G.induce S).edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1.H2
  intro V _ _ G _
  dsimp only
  intro hne h10 hTF h4 hmax hcol hlo hhi hα h43 hexp hτ hσ huw hJ h59 h60 h61
  by_contra hbad
  have hE : ∀ u v : V, G.Adj u v → ∀ P : Set V, P ⊆ ↑(G.neighborFinset u ∪ G.neighborFinset v) →
      Fintype.card V ≤ 2 * ({x | x ∉ G.neighborFinset u ∪ G.neighborFinset v} ∪ P).ncard + 1 →
      Fintype.card V ^ 2 <
        50 * (G.induce ({x | x ∉ G.neighborFinset u ∪ G.neighborFinset v} ∪ P)).edgeSet.ncard := by
    intro u v _ P _ hsize
    by_contra hle
    exact hbad ⟨_, hsize, Nat.le_of_not_lt hle⟩
  by_cases hb : 5 * G.edgeSet.ncard < Fintype.card V ^ 2
  · exact hbad (h1 V G hne h10 hTF h4 hmax hcol hlo hb hα h43 hexp hτ hσ huw hJ h59 h60 h61 hE)
  · exact hbad (h2 V G hne h10 hTF h4 hmax hcol (Nat.le_of_not_lt hb) hhi hα h43 hexp hτ hσ huw hJ h59 h60 h61 hE)

end OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1
