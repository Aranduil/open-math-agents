import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1

-- Credit: @kumagi
-- Source: https://www.openproblemgarden.org/op/uniquely_hamiltonian_graphs
-- Related walk-sieve background: E. Bax, https://authors.library.caltech.edu/records/7tvym-y1j43
-- Here we use a sign character instead of deleting subsets of vertices.

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs
open scoped Classical

/-- Extraction in the forward direction. A spanning cycle must give some nonzero
edge coefficient. This is independent of regularity. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
      let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
      let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
      ∃ x y : V, G.Adj x y ∧
        (∑ s : V → Bool, ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x) ≠ 0

/-- A support gap purely in terms of signed adjacency powers. In a quartic graph,
nonempty support on edges should force at least three entries in some column. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 →
      let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
      let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
      let B := fun x y => G.Adj x y ∧
        (∑ s : V → Bool, ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x) ≠ 0
      (∃ x y, B x y) → ∃ x, 2 < (Finset.univ.filter (B x)).card

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A sign flip at a missing vertex negates the character while preserving
the entire monomial of the walk, including multiplicities. -/
theorem missing_cancel (l : List V) (a : V) (ha : a ∉ l) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    (∑ s : V → Bool, (∏ i, t s i) * (l.map (t s)).prod) = 0 := by
  intro t
  let flip : (V → Bool) → V → Bool := fun s i => if i = a then !(s i) else s i
  have inv : Function.Involutive flip := by
    intro s
    funext i
    by_cases h : i = a <;> simp [flip, h]
  let f := fun s => (∏ i, t s i) * (l.map (t s)).prod
  have neg (s : V → Bool) : f (flip s) = -f s := by
    have heq (i : V) (hi : i ≠ a) : t (flip s) i = t s i := by simp [t, flip, hi]
    have hl : l.map (t (flip s)) = l.map (t s) :=
      List.map_congr_left fun i hi => heq i (by rintro rfl; exact ha hi)
    have hp : (∏ i ∈ Finset.univ.erase a, t (flip s) i) =
        ∏ i ∈ Finset.univ.erase a, t s i :=
      Finset.prod_congr rfl fun i hi => heq i (Finset.mem_erase.mp hi).1
    have hn : t (flip s) a = -t s a := by cases h : s a <;> simp [t, flip, h]
    unfold f
    rw [hl, ← Finset.mul_prod_erase _ (t (flip s)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (t s) (Finset.mem_univ a), hp, hn, neg_mul, neg_mul]
  have h : (∑ s, f (flip s)) = ∑ s, f s := Equiv.sum_comp (Function.Involutive.toPerm flip inv) f
  simp only [neg, Finset.sum_neg_distrib] at h
  change ∑ s, f s = 0
  omega

/-- On a spanning monomial of the right degree the twist makes every summand one. -/
theorem full_positive (l : List V) (hlen : l.length = Fintype.card V)
    (hfull : ∀ a : V, a ∈ l) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    0 < (∑ s : V → Bool, (∏ i, t s i) * (l.map (t s)).prod) := by
  intro t
  have hall : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a =>
    List.mem_toFinset.mpr (hfull a)
  have hnod : l.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset V))).mp
    change l.toFinset.card = l.length
    rw [hall, Finset.card_univ, hlen]
  refine Finset.sum_pos (fun s _ => ?_) Finset.univ_nonempty
  rw [← List.prod_toFinset (t s) hnod, hall, ← Finset.prod_mul_distrib]
  have hu (i : V) : t s i * t s i = 1 := by cases h : s i <;> simp [t, h]
  rw [Finset.prod_eq_one (fun i _ => hu i)]
  exact zero_lt_one

/-- Every branch of the expansion is nonnegative after averaging. A single
spanning continuation gives strict positivity, without a cancellation assumption. -/
theorem walk_positive (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (k : ℕ)
    (l : List V) (hlen : l.length + k + 1 = Fintype.card V) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let b := ∑ s : V → Bool, ((∏ i, t s i) * t s x * (l.map (t s)).prod) * (A s ^ k) y x
    0 ≤ b ∧ (∀ w : G.Walk y x, w.length = k → (∀ a : V, a ∈ l ∨ a ∈ w.support) → 0 < b) := by
  intro t A
  induction k generalizing y l with
  | zero =>
    dsimp only
    by_cases hy : y = x
    · subst y
      by_cases hf : ∀ a : V, a ∈ x :: l
      · have h := full_positive (x :: l) (by simpa using hlen) hf
        simp only [List.map_cons, List.prod_cons, ← mul_assoc] at h
        simp only [pow_zero, Matrix.one_apply_eq, mul_one]
        exact ⟨h.le, fun _ _ _ => h⟩
      · push Not at hf
        obtain ⟨a, ha⟩ := hf
        constructor
        · exact le_of_eq (by simpa [t, mul_assoc] using (missing_cancel (x :: l) a ha).symm)
        · intro w hw hcov
          cases w with
          | nil => exact (ha (by simpa [or_comm] using hcov a)).elim
          | cons => simp at hw
    · constructor
      · simp [hy]
      · intro w hw _
        cases w with
        | nil => exact (hy rfl).elim
        | cons => simp at hw
  | succ k ih =>
    let f := fun z => ∑ s : V → Bool, ((∏ i, t s i) * t s x * (l.map (t s)).prod) *
      (A s y z * (A s ^ k) z x)
    have he (z : V) (hz : G.Adj y z) : f z =
        ∑ s : V → Bool, ((∏ i, t s i) * t s x * ((y :: l).map (t s)).prod) * (A s ^ k) z x := by
      simp [f, A, hz, mul_assoc, mul_left_comm, mul_comm]
    have hl : (y :: l).length + k + 1 = Fintype.card V := by simp only [List.length_cons]; omega
    have hf (z : V) (_ : z ∈ Finset.univ) : 0 ≤ f z := by
      by_cases hz : G.Adj y z
      · rw [he z hz]
        exact (ih z _ hl).1
      · simp [f, A, hz]
    dsimp only
    simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine ⟨Finset.sum_nonneg hf, fun w hw hcov => Finset.sum_pos' hf ?_⟩
    cases w with
    | nil => simp at hw
    | @cons _ z _ hyz w =>
      refine ⟨z, Finset.mem_univ z, ?_⟩
      change 0 < f z
      rw [he z hyz]
      exact (ih z _ hl).2 w (by simpa using hw) (fun a => by
        simpa [or_assoc, or_comm, or_left_comm] using hcov a)

theorem seed_holds : H1 := by
  intro V _ _ G _ v c hc
  cases c with
  | nil => exact (hc.1.ne_nil rfl).elim
  | @cons _ y _ hxy w =>
    have hp := (Walk.cons_isCycle_iff w hxy).mp hc.1 |>.1
    have hfull (a : V) : a ∈ w.support := by
      have ha := hc.2 a
      rw [Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact w.end_mem_support
      · exact ha
    have hw := (hp.isHamiltonian_of_mem hfull).length_eq
    have hn := G.degree_lt_card_verts v
    refine ⟨v, y, hxy, ne_of_gt ?_⟩
    have h := (walk_positive G v y (Fintype.card V - 1) [] (by simp; omega)).2
      w hw fun a => Or.inr (hfull a)
    simpa only [List.map_nil, List.prod_nil, mul_one] using h

/-- Extract a spanning walk, allowing a prefix l of vertices already accounted for.
At length zero the last vertex contributes the extra column sign. -/
theorem extract_walk (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (k : ℕ)
    (l : List V) (hlen : l.length + k + 1 = Fintype.card V) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    (∑ s : V → Bool, ((∏ i, t s i) * t s x * (l.map (t s)).prod) * (A s ^ k) y x) ≠ 0 →
      ∃ w : G.Walk y x, w.length = k ∧ ∀ a : V, a ∈ l ∨ a ∈ w.support := by
  intro t A
  induction k generalizing y l with
  | zero =>
    intro h
    by_cases hy : y = x
    · subst y
      refine ⟨.nil, rfl, fun a => ?_⟩
      by_contra ha
      have hmiss : a ∉ x :: l := by simpa [or_comm] using ha
      apply h
      simpa [mul_assoc, t] using missing_cancel (x :: l) a hmiss
    · simp [hy] at h
  | succ k ih =>
    intro h
    simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hyz : G.Adj y z := by
      by_contra hn
      simp [A, hn] at hz
    obtain ⟨w, hw, hcov⟩ := ih z (y :: l) (by simp only [List.length_cons]; omega) (by
      simpa [A, hyz, mul_assoc, mul_left_comm, mul_comm] using hz)
    refine ⟨.cons hyz w, by simp [hw], fun a => ?_⟩
    simpa [or_assoc, or_left_comm, or_comm] using hcov a

/-- A nonzero coefficient on an edge produces a Hamilton cycle using that edge. -/
theorem close_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (x y : V) (hxy : G.Adj x y) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    (∑ s : V → Bool, ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x) ≠ 0 →
      ∃ d : G.Walk x x, IsHamiltonCycle G d ∧ s(x,y) ∈ d.edges := by
  intro t A h
  obtain ⟨w, hw, hcov⟩ := extract_walk G x y (Fintype.card V - 1) [] (by simp; omega)
    (by simpa only [List.map_nil, List.prod_nil, mul_one] using h)
  have hfull (a : V) : a ∈ w.support := by simpa using hcov a
  have hall : w.support.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a =>
    List.mem_toFinset.mpr (hfull a)
  have hp : w.IsPath := by
    rw [Walk.isPath_def]
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (w.support : Multiset V))).mp
    change w.support.toFinset.card = w.support.length
    rw [hall, Finset.card_univ, Walk.length_support, hw]
    omega
  refine ⟨.cons hxy w, ⟨?_, fun a => by simp [hfull a]⟩, by simp⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨by simpa using hp, by rw [Walk.length_cons, hw]; omega⟩

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1.H2 := by
  intro seed gap V _ _ G _ hreg v c hc
  have hn := G.degree_lt_card_verts v
  rw [hreg v] at hn
  obtain ⟨x, hx⟩ := gap V G hreg (seed V G v c hc)
  let C := c.toSubgraph.spanningCoe
  have htwo : (C.neighborFinset x).card = 2 := by
    rw [← Set.ncard_coe_finset, C.coe_neighborFinset]
    exact hc.1.ncard_neighborSet_toSubgraph_eq_two (hc.2 x)
  by_contra hno
  apply hx.not_ge
  rw [← htwo]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨_, hxy, hval⟩ := Finset.mem_filter.mp hy
  obtain ⟨d, hd, he⟩ := close_edge G (by omega) x y hxy hval
  have heq : d.edges.toFinset = c.edges.toFinset :=
    by_contra fun hne => hno ⟨x, d, hd, hne⟩
  apply (C.mem_neighborFinset x y).mpr
  apply Walk.adj_toSubgraph_iff_mem_edges.mpr
  apply List.mem_toFinset.mp
  rw [← heq]
  exact List.mem_toFinset.mpr he

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2
