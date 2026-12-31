import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the sizes, edges, and degrees of the blocks of a finite graph. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V I _ _ _ _ G _ f
  dsimp only
  classical
  let S (i : I) := univ.filter fun x => f x = i
  let A (i : I) := #(S i)
  let p (i j : I) := ∑ y ∈ S j, #((S i).filter fun x => G.Adj x y)
  let T (i : I) := ∑ j, p j i
  let d (x : V) := (G.neighborSet x).ncard
  let W (R : Finset I) := univ.filter fun x => f x ∈ R
  let z (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have hFiber {M : Type} [AddCommMonoid M] (R : Finset I) (g : V → M) :
      (∑ i ∈ R, ∑ x ∈ S i, g x) = ∑ x ∈ W R, g x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := R)
      (fun x hx => (mem_filter.mp hx).2) g]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    ext x
    simp +contextual [S, hi]
  have hP (i j : I) : p i j = ∑ y ∈ S j, ∑ x ∈ S i, z x y := by
    refine sum_congr rfl fun y _ => ?_
    rw [card_eq_sum_ones, sum_filter]
  have hSym (i j : I) : p i j = p j i := by
    rw [hP, hP, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [z, G.adj_comm x y]
  have hDeg (x : V) : d x = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  have hT (i : I) : T i = ∑ y ∈ S i, d y := by
    simp only [T, hP]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [hFiber univ]
    have hWall : W univ = univ := by ext x; simp [W]
    rw [hWall, hDeg, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
      card_eq_sum_ones, sum_filter]
    simp only [z, G.adj_comm]
  change (∀ R, (∑ i ∈ R, A i) = #(W R)) ∧
    (∀ R, (∑ i ∈ R, ∑ j ∈ R, p i j) = 2*(G.induce {x | f x ∈ R}).edgeSet.ncard) ∧
    (∀ i j, p i j = p j i ∧ p i j ≤ A i*A j) ∧
    (∀ i, T i = ∑ x ∈ S i, d x) ∧
    (∑ i, T i) = 2*G.edgeSet.ncard ∧
    ∀ s : I → ℚ, (∑ i, (2*s i*T i-(s i)^2*A i)) ≤ ∑ x, (d x : ℚ)^2
  refine ⟨?_, ?_, ?_, hT, ?_, ?_⟩
  · intro R
    simpa only [A, card_eq_sum_ones] using hFiber R fun _ => (1 : ℕ)
  · intro R
    simp only [hP]
    rw [sum_comm (s := R) (t := R)]
    simp_rw [sum_comm (s := R) (t := S _), hFiber]
    have hSet : (W R : Set V) = {x | f x ∈ R} := by ext x; simp [W]
    rw [← hSet]
    let J := G.induce (W R : Set V)
    change (∑ y ∈ W R, ∑ x ∈ W R, z x y) = 2*J.edgeSet.ncard
    rw [← J.coe_edgeFinset, Set.ncard_coe_finset, ← J.sum_degrees_eq_twice_card_edges]
    simp only [z, G.adj_comm _ _, Finset.sum_boole, Nat.cast_id]
    rw [← Finset.sum_coe_sort (W R) (fun y => #((W R).filter (G.Adj y)))]
    apply sum_congr rfl
    intro y _
    rw [SimpleGraph.degree, ← card_map (Function.Embedding.subtype (· ∈ W R))]
    congr 1
    ext x
    simp only [mem_filter, mem_map, SimpleGraph.mem_neighborFinset,
      Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨hx, ha⟩
      exact ⟨x, hx, ha, rfl⟩
    · rintro ⟨x, hx, ha, rfl⟩
      exact ⟨hx, ha⟩
  · intro i j
    refine ⟨hSym i j, ?_⟩
    calc
      p i j ≤ ∑ y ∈ S j, A i := sum_le_sum fun _ _ => card_filter_le _ _
      _ = A i*A j := by simp [A, Nat.mul_comm]
  · have hWall : W univ = univ := by ext x; simp [W]
    simp_rw [hT, hFiber univ, hWall, hDeg]
    rw [G.sum_degrees_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  · intro s
    have hWall : W univ = univ := by ext x; simp [W]
    rw [← hWall, ← hFiber univ]
    apply sum_le_sum
    intro i _
    rw [hT i, show A i = ∑ x ∈ S i, (1 : ℕ) from card_eq_sum_ones _]
    simp only [Nat.cast_sum, Nat.cast_one, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (d x - s i : ℚ)]
