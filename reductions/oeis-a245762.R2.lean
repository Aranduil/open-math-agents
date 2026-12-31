import OMAStatements.S_oeis_a245762

-- Reduction oeis-a245762.R2 of A245762: Maximum number of edges in a C_4 free subgraph of the n-cube.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a245762_R2

open OMA.S_oeis_a245762

/-- A uniform sampler for the *whole* input cube. Its graph K is locally
injective under φ. In each direction on each indicated slice, every input
edge has the same mass. The total sampled fraction γ can approach one. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a N : ℕ, 0 < a ∧ ∀ n : ℕ, N ≤ n →
    ∃ m : ℕ, n ≤ m ∧ ∃ K : SimpleGraph (Fin m → Bool), K ≤ hypercube m ∧
      ∃ (φ : (Fin m → Bool) → (Fin n → Bool)) (γ : ℝ),
        1 - δ ≤ γ ∧ γ ≤ 1 ∧
        (∀ x y, K.Adj x y → (hypercube n).Adj (φ x) (φ y)) ∧
        (∀ x y z, K.Adj x y → K.Adj y z → x ≠ z → φ x ≠ φ z) ∧
        ∀ (i : Fin m) (S : Finset (Fin m)), a * S.card < m →
          ∀ (b : Fin m → Bool) (e : Sym2 (Fin n → Bool)), e ∈ (hypercube n).edgeSet →
            ((n : ℝ) * 2 ^ (n - 1)) *
              (({x : Fin m → Bool | (∀ j ∈ S, x j = b j) ∧
                K.Adj x (Function.update x i (!(x i))) ∧
                s(φ x, φ (Function.update x i (!(x i)))) = e} : Set _).ncard : ℝ) =
            γ * (({x : Fin m → Bool | ∀ j ∈ S, x j = b j} : Set _).ncard : ℝ)

/-- The extremal question restricted to graphs with exactly the same
directional density on every slice of codimension less than m / a.
One may also fix the tested coordinate i inside the slice. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ J : SimpleGraph (Fin m → Bool), J ≤ hypercube m →
    ∀ p : ℝ, (1 / 2 : ℝ) + ε ≤ p →
      (∀ (i : Fin m) (S : Finset (Fin m)), a * S.card < m → ∀ b : Fin m → Bool,
        (({x : Fin m → Bool | (∀ j ∈ S, x j = b j) ∧
          J.Adj x (Function.update x i (!(x i)))} : Set _).ncard : ℝ) =
        p * (({x : Fin m → Bool | ∀ j ∈ S, x j = b j} : Set _).ncard : ℝ)) →
      ∃ w x y z, J.Adj w x ∧ J.Adj x y ∧ J.Adj y z ∧ J.Adj z w ∧ w ≠ y ∧ x ≠ z

open SimpleGraph

/-- Equal mass on each fibre gives the mass on an arbitrary set of labels.
The predicate P includes any restrictions on where a label is sampled. -/
lemma sum_equal_fibres {X E : Type*} [Finite X] [Finite E] (P : X → Prop) (label : X → E)
    (U : Set E) (d t : ℝ)
    (h : ∀ e ∈ U, d * (({x | P x ∧ label x = e} : Set X).ncard : ℝ) = t) :
    d * (({x | P x ∧ label x ∈ U} : Set X).ncard : ℝ) = (U.ncard : ℝ) * t := by
  classical
  let fibre := fun e : E => {x | P x ∧ label x = e}
  have hd : U.PairwiseDisjoint fibre := by
    intro e _ f _ hne
    exact Set.disjoint_left.mpr fun x he hf => hne (he.2.symm.trans hf.2)
  have hu : {x | P x ∧ label x ∈ U} = ⋃ e ∈ U, fibre e := by
    ext x
    simp [fibre, ← and_assoc, and_comm]
  have fin := U.toFinite
  rw [hu, fin.ncard_biUnion (fun i _ => (fibre i).toFinite) hd,
    finsum_mem_eq_finite_toFinset_sum _ fin, Set.ncard_eq_toFinset_card U fin,
    Nat.cast_sum, Finset.mul_sum]
  calc
    _ = ∑ _e ∈ fin.toFinset, t := Finset.sum_congr rfl
      (fun e he => h e (fin.mem_toFinset.mp he))
    _ = _ := by simp

lemma cycle_four {V : Type*} {H : SimpleGraph V} {w x y z : V}
    (a : H.Adj w x) (b : H.Adj x y) (c : H.Adj y z) (d : H.Adj z w)
    (h : w ≠ y) (k : x ≠ z) :
    ∃ (v : V) (p : H.Walk v v), p.IsCycle ∧ p.length = 4 := by
  refine ⟨w, .cons a (.cons b (.cons c (.cons d .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp [Walk.cons_isPath_iff, a.ne.symm, b.ne, c.ne, d.ne, h.symm, k]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245762.main := by
  intro sampler uniform ε hε
  let δ := ε / (1 + 2 * ε)
  have hδ : 0 < δ := by unfold δ; positivity
  have hscale : (1 - δ) * (1 / 2 + ε) = 1 / 2 + ε / 2 := by
    unfold δ
    field_simp
    ring
  obtain ⟨a, N, ha, sample⟩ := sampler δ hδ
  obtain ⟨M, force⟩ := uniform a ha (ε / 2) (by positivity)
  refine ⟨max 1 (max N M), ?_⟩
  intro n hn H hH hcount
  have hn' : 0 < n := by omega
  obtain ⟨m, hnm, K, hK, φ, γ, hlo, _, _, hinj, hmass⟩ := sample n (by omega)
  let J := K ⊓ SimpleGraph.comap φ H
  let D := (n : ℝ) * 2 ^ (n - 1)
  let p := (H.edgeSet.ncard : ℝ) * γ / D
  have hD : 0 < D := by unfold D; positivity
  have hγ : 0 ≤ γ := by
    have : δ ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * ε)).mpr (by linarith)
    linarith
  have hp : 1 / 2 + ε / 2 ≤ p := by
    apply (le_div_iff₀ hD).mpr
    calc
      _ = ((1 / 2 + ε) * D) * (1 - δ) := by rw [← hscale]; ring
      _ ≤ ((1 / 2 + ε) * D) * γ := mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hγ
  have hJ : J ≤ hypercube m := le_trans inf_le_left hK
  have heq : ∀ (i : Fin m) (S : Finset (Fin m)), a * S.card < m → ∀ b : Fin m → Bool,
      (({x : Fin m → Bool | (∀ j ∈ S, x j = b j) ∧
        J.Adj x (Function.update x i (!(x i)))} : Set _).ncard : ℝ) =
      p * (({x : Fin m → Bool | ∀ j ∈ S, x j = b j} : Set _).ncard : ℝ) := by
    intro i S hS b
    let τ := fun x : Fin m → Bool => Function.update x i (!(x i))
    let A := {x : Fin m → Bool | ∀ j ∈ S, x j = b j}
    have hf := sum_equal_fibres (fun x => x ∈ A ∧ K.Adj x (τ x))
      (fun x => s(φ x, φ (τ x))) H.edgeSet D (γ * (A.ncard : ℝ))
      (fun e he => by
        simpa only [A, Set.mem_ofPred_eq, and_assoc, τ, D] using
          hmass i S hS b e (SimpleGraph.edgeSet_mono hH he))
    have hprod : D * (({x | x ∈ A ∧ J.Adj x (τ x)} : Set _).ncard : ℝ) =
        (H.edgeSet.ncard : ℝ) * (γ * (A.ncard : ℝ)) := by
      simpa only [J, SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.mem_edgeSet,
        and_assoc] using hf
    change (({x | x ∈ A ∧ J.Adj x (τ x)} : Set _).ncard : ℝ) = p * (A.ncard : ℝ)
    unfold p
    rw [div_mul_eq_mul_div, eq_div_iff hD.ne', mul_comm _ D, hprod, mul_assoc]
  obtain ⟨w, x, y, z, hw, hx, hy, hz, hwy, hxz⟩ :=
    force m (by omega) J hJ p hp heq
  exact cycle_four (H := H) (w := φ w) (x := φ x) (y := φ y) (z := φ z)
    hw.2 hx.2 hy.2 hz.2 (hinj w x y hw.1 hx.1 hwy) (hinj x y z hx.1 hy.1 hxz)

end OMA.R_oeis_a245762_R2
