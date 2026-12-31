import OMAStatements.S_arxiv_2108_02185
import Mathlib

-- Reduction arxiv-2108.02185.R2. Credit: @PythonProgrammer77
-- The near-rigidity and pruning estimates are proved separately in the manuscript.
-- Related earlier approach by @dzako in R1 via the stressed-degree graph.

namespace OMA.R_arxiv_2108_02185_R2

open Filter Topology Finset MeasureTheory OMA.S_arxiv_2108_02185
open scoped Classical

-- Source: @dzako, via LTS Wiki, normalization in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2108.02185.R1.H1.lean
private lemma total : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    (∑ G : Graph n, graphWeight p G) = 1 := by
  classical
  intro n p hp h1
  let t : unitInterval := ⟨p,hp,h1⟩
  let μ := SimpleGraph.binomialRandom (Fin n) t
  have point (G : OMA.S_arxiv_2108_02185.Graph n) :
      graphWeight p G = μ.real {G} := by
    unfold graphWeight edgeCount μ
    rw [measureReal_def,SimpleGraph.binomialRandom_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
      unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      Nat.card_eq_fintype_card, Fintype.card_fin, SimpleGraph.edgeFinset_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
    constructor
    intro G
    have e : {G} = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext H
      simp
    rw [e]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)
  simp_rw [point]
  rw [sum_measureReal_singleton]
  simp

private lemma combine (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (x : ℝ) (hx : 0 ≤ x) (h : P → Q → R) :
    (if P then x else 0) + (if Q then x else 0) - x ≤ if R then x else 0 := by
  by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;>
    simp only [p,q,r,if_true,if_false] <;> first | linarith | exact (r (h p q)).elim

/-- Deterministic threshold facts from Bernstein et al., Theorems 1.5, 1.11, 1.19. -/
def H1 : Prop :=
  let dep := fun {n : ℕ} (G : Graph n) (d : ℕ) =>
    ∃ (p : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
      AlgebraicIndependent ℚ p ∧ (∃ i j, w i j ≠ 0) ∧
      (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
      ∀ i k, ∑ j, w i j * (p (j,k) - p (i,k)) = 0
  ∀ n : ℕ, 0 < n → ∀ G : Graph n,
    mlt G ≤ gcr G ∧ (gcr G ≤ 3 → mlt G = gcr G) ∧
    ∀ d : ℕ, 2 ≤ d → gcr G = d + 2 → dep G d

/-- Vertex-redundant infinitesimal rigidity on U gives an MLT lower bound
by Tanigawa's theorem and Bernstein et al., Theorem 1.18. -/
def H2 : Prop :=
  let eqn := fun {n d : ℕ} (p : Fin n × Fin d → ℝ) (u : Fin n → Fin d → ℝ)
      (i j : Fin n) =>
    ∑ k, (p (i,k) - p (j,k)) * (u i k - u j k) = 0
  let general := fun {n d : ℕ} (p : Fin n × Fin d → ℝ) =>
    AlgebraicIndependent ℚ p ∧
    ∀ (i : Fin n) (D : Finset (Fin n)), i ∉ D → d ≤ D.card →
      ∀ b : Fin d → ℝ, (∀ j ∈ D, ∑ k, (p (i,k) - p (j,k)) * b k = 0) → b = 0
  ∀ (n d : ℕ) (G : Graph n) (U : Finset (Fin n)), 2 ≤ d → d + 3 ≤ U.card →
    (∀ x ∈ U, ∀ p : Fin n × Fin d → ℝ, general p →
      ∀ u : Fin n → Fin d → ℝ,
        (∀ i ∈ U.erase x, ∀ j ∈ U.erase x, G.Adj i j → eqn p u i j) →
        ∀ i ∈ U.erase x, ∀ j ∈ U.erase x, eqn p u i j) →
    d + 2 ≤ mlt G

/-- Resilient approximate rigidity. After small deletions from a dependent
core, every motion agrees with a complete-graph motion except on at most
a prescribed fraction of the original vertices. -/
def H3 : Prop :=
  let dep := fun {n : ℕ} (G : Graph n) (d : ℕ) =>
    ∃ (p : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
      AlgebraicIndependent ℚ p ∧ (∃ i j, w i j ≠ 0) ∧
      (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
      ∀ i k, ∑ j, w i j * (p (j,k) - p (i,k)) = 0
  let eqn := fun {n d : ℕ} (p : Fin n × Fin d → ℝ) (u : Fin n → Fin d → ℝ)
      (i j : Fin n) =>
    ∑ k, (p (i,k) - p (j,k)) * (u i k - u j k) = 0
  let general := fun {n d : ℕ} (p : Fin n × Fin d → ℝ) =>
    AlgebraicIndependent ℚ p ∧
    ∀ (i : Fin n) (D : Finset (Fin n)), i ∉ D → d ≤ D.card →
      ∀ b : Fin d → ℝ, (∀ j ∈ D, ∑ k, (p (i,k) - p (j,k)) * b k = 0) → b = 0
  let mindeg := fun {n : ℕ} (G : Graph n) (d : ℕ) (C : Finset (Fin n)) =>
    ∀ i ∈ C, d + 1 ≤ (C.filter fun j => G.Adj i j).card
  let core := fun {n : ℕ} (G : Graph n) (d : ℕ) (C : Finset (Fin n)) =>
    mindeg G d C ∧ ∀ D, mindeg G d D → D ⊆ C
  let mass := fun (n : ℕ) (p : ℝ) (A : Graph n → Prop) =>
    ∑ G : Graph n, if A G then graphWeight p G else 0
  ∀ c : ℝ, 0 < c → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => mass n (min 1 (c / (n:ℝ))) (fun G =>
      ∀ d : ℕ, 2 ≤ d → d ≤ m → dep G d →
      ∀ C U : Finset (Fin n), core G d C → U ⊆ C → (C.card - U.card)^8 ≤ n →
      ∀ x ∈ U, ∀ p : Fin n × Fin d → ℝ, general p →
      ∀ u : Fin n → Fin d → ℝ,
        (∀ i ∈ U.erase x, ∀ j ∈ U.erase x, G.Adj i j → eqn p u i j) →
        ∃ w : Fin n → Fin d → ℝ,
          (∀ i ∈ U.erase x, ∀ j ∈ U.erase x, eqn p w i j) ∧
          (((U.erase x).filter fun i => u i ≠ w i).card : ℝ) ≤ δ * n))
      atTop (𝓝 1)

/-- Pruning estimate. Each small nonempty remainder in the surviving
vertex set after one more deletion has a vertex with d neighbors outside. -/
def H4 : Prop :=
  let dep := fun {n : ℕ} (G : Graph n) (d : ℕ) =>
    ∃ (p : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
      AlgebraicIndependent ℚ p ∧ (∃ i j, w i j ≠ 0) ∧
      (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
      ∀ i k, ∑ j, w i j * (p (j,k) - p (i,k)) = 0
  let mindeg := fun {n : ℕ} (G : Graph n) (d : ℕ) (C : Finset (Fin n)) =>
    ∀ i ∈ C, d + 1 ≤ (C.filter fun j => G.Adj i j).card
  let core := fun {n : ℕ} (G : Graph n) (d : ℕ) (C : Finset (Fin n)) =>
    mindeg G d C ∧ ∀ D, mindeg G d D → D ⊆ C
  let mass := fun (n : ℕ) (p : ℝ) (A : Graph n → Prop) =>
    ∑ G : Graph n, if A G then graphWeight p G else 0
  ∀ c : ℝ, 0 < c → ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧
    Tendsto (fun n => mass n (min 1 (c / (n:ℝ))) (fun G =>
      ∀ d : ℕ, 2 ≤ d → dep G d → d ≤ m ∧
      ∃ C U : Finset (Fin n), core G d C ∧ U ⊆ C ∧ (C.card - U.card)^8 ≤ n ∧
        d + 3 ≤ U.card ∧ ∀ x ∈ U, ∀ S : Finset (Fin n), S ⊆ U.erase x →
          S.Nonempty → (S.card : ℝ) ≤ δ * n →
          ∃ i ∈ S, d ≤ (((U.erase x) \ S).filter fun j => G.Adj i j).card))
      atTop (𝓝 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2108_02185.main := by
  intro stat lower robust prune c hc
  obtain ⟨m, δ, hd, hp⟩ := prune c hc
  have both := ((robust c hc m δ hd).add hp).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [show (1:ℝ)+1-1 = 1 by norm_num] at both
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' both tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    let p := min 1 (c / (n:ℝ))
    have h0 : 0 ≤ p := le_min zero_le_one (by positivity)
    have h1 : p ≤ 1 := min_le_left _ _
    simp only [equalityProbability]
    conv_lhs =>
      rhs
      rw [← total n p h0 h1]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun G _ => ?_
    have hw : 0 ≤ graphWeight p G := by
      unfold graphWeight
      have := sub_nonneg.mpr h1
      positivity
    refine @combine _ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
      _ _ hw ?_
    intro approx cut
    obtain ⟨hub, small, dep⟩ := stat n hn G
    by_cases h : gcr G ≤ 3
    · exact small h
    let d := gcr G - 2
    have h2 : 2 ≤ d := by unfold d; omega
    have he : gcr G = d + 2 := by unfold d; omega
    have hD := dep d h2 he
    obtain ⟨hm,C,U,hC,hU,hs,hu,expand⟩ := cut d h2 hD
    apply le_antisymm hub
    rw [he]
    apply lower n d G U h2 hu
    intro x hx pos hg u motion
    obtain ⟨w,rigid,near⟩ := approx d h2 hm hD C U hC hU hs x hx pos hg u motion
    let S := (U.erase x).filter fun i => u i ≠ w i
    have same (i) (hi : i ∈ U.erase x) : u i = w i := by
      by_contra hiw
      have hsub : S ⊆ U.erase x := filter_subset _ _
      obtain ⟨a,ha,hdeg⟩ := expand x hx S hsub ⟨i,mem_filter.mpr ⟨hi,hiw⟩⟩ near
      let D := ((U.erase x) \ S).filter fun j => G.Adj a j
      have hout : a ∉ D := fun had =>
        (mem_sdiff.mp (mem_filter.mp had).1).2 ha
      have orth (j) (hj : j ∈ D) :
          ∑ k, (pos (a,k)-pos (j,k)) * ((u a - w a) k) = 0 := by
        obtain ⟨hj',hadj⟩ := mem_filter.mp hj
        obtain ⟨hjx,hjs⟩ := mem_sdiff.mp hj'
        have hjw : u j = w j := by
          by_contra hne
          exact hjs (mem_filter.mpr ⟨hjx,hne⟩)
        have eq1 := motion a (hsub ha) j hjx hadj
        have eq2 := rigid a (hsub ha) j hjx
        change ∑ k, (pos (a,k)-pos (j,k)) * (u a k - u j k) = 0 at eq1
        change ∑ k, (pos (a,k)-pos (j,k)) * (w a k - w j k) = 0 at eq2
        rw [hjw] at eq1
        simp only [Pi.sub_apply]
        calc
          _ = ∑ k, ((pos (a,k)-pos (j,k)) * (u a k - w j k) -
                      (pos (a,k)-pos (j,k)) * (w a k - w j k)) :=
            sum_congr rfl (fun k _ => by ring)
          _ = 0 := by rw [sum_sub_distrib, eq1, eq2, sub_self]
      have az := hg.2 a D hout hdeg (u a - w a) orth
      exact (mem_filter.mp ha).2 (sub_eq_zero.mp az)
    intro i hi j hj
    have rest := rigid i hi j hj
    change ∑ k, (pos (i,k)-pos (j,k)) * (u i k-u j k) = 0
    rw [same i hi, same j hj]
    exact rest
  · filter_upwards with n
    let p := min 1 (c / (n:ℝ))
    have h0 : 0 ≤ p := le_min zero_le_one (by positivity)
    have h1 : p ≤ 1 := min_le_left _ _
    change equalityProbability n p ≤ 1
    rw [← total n p h0 h1]
    unfold equalityProbability
    refine sum_le_sum fun G _ => ?_
    split
    · exact le_rfl
    unfold graphWeight
    have := sub_nonneg.mpr h1
    positivity

end OMA.R_arxiv_2108_02185_R2
