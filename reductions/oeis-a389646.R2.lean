import OMAStatements.S_oeis_a389646

-- Credit: @HenryHe520
/-!
Weighted cuts in triangle-free graphs. One finite test per density interval.

Every edge sum counts both orientations. Real vertex masses sum to one.
The first variation uses balanced optimal cuts as discussed by Plasma AI
and Cinna Davis. We separate the density from 2/5 by rounding the classes
of a pentagon and testing five cuts including the exceptional vertices.
Sampling controls both the order of a witness and the expected minority
mass of every sparse subset under a single distribution of stable cuts.

Each of H1 and H2 asks for one integer k. All remaining quantifiers
are over finite types. The graph has exactly N = 2500*k^4 equal-weight
vertices. The table r lists k^2 cuts, allowing repetitions. The two
choices of k are independent.

References for the first variation and the weighted formulation
https://erdosproblems.ai/wiki/research/triangle_free_bipartization/proof_sketch
https://itsdavis.com/solved-conjectures/results/erdos-23-vega/three-colours/
-/

namespace OMA.R_oeis_a389646_R2
open Finset

-- Pass from ordered weighted sums to the edge set in the original graph.
theorem reduce_to_weights
    (h : ∀ (V : Type) [Fintype V] (A : V → V → ℝ) (w : V → ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1) → (∀ i j, A i j = A j i) →
      (∀ i j k, A i j * A j k * A i k = 0) → (∀ i, 0 ≤ w i) →
      ∃ c : V → Bool, (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
        ≤ 2/25 * (∑ i, w i)^2) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
      ∃ S : Set (Sym2 (Fin n)), S ⊆ G.edgeSet ∧ 25 * S.ncard ≤ n^2 ∧
        (G.deleteEdges S).Colorable 2 := by
  classical
  intro n G hG
  let A (i j : Fin n) : ℝ := if G.Adj i j then 1 else 0
  have hA (i j) : A i j = 0 ∨ A i j = 1 := by
    unfold A
    split <;> simp
  have hs (i j) : A i j = A j i := by
    unfold A
    rw [G.adj_comm i j]
  have ht (i j k) : A i j * A j k * A i k = 0 := by
    by_cases hij : G.Adj i j
    · by_cases hjk : G.Adj j k
      · have hik : ¬ G.Adj i k := fun he =>
          hG {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,he,hjk⟩)
        simp [A, hik]
      · simp [A, hjk]
    · simp [A, hij]
  obtain ⟨c,hc⟩ := h (Fin n) A (fun _ => 1) hA hs ht (fun _ => zero_le_one)
  let H : SimpleGraph (Fin n) :=
    ⟨fun i j => G.Adj i j ∧ c i = c j,
      ⟨fun _ _ h' => ⟨h'.1.symm, h'.2.symm⟩⟩, ⟨fun _ h' => h'.1.ne rfl⟩⟩
  have hcount (i : Fin n) :
      (∑ j, if c i = c j then A i j else 0) = (H.degree i : ℝ) := by
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, ← sum_boole]
    apply sum_congr rfl
    intro j _
    by_cases h₁ : G.Adj i j <;> by_cases h₂ : c i = c j <;> simp [A, H, h₁, h₂]
  refine ⟨H.edgeSet, SimpleGraph.edgeSet_mono (fun _ _ h' => h'.1), ?_, ?_⟩
  · simp only [one_mul, hcount, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges,
      Nat.cast_mul, Nat.cast_ofNat, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hc
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
    have hb : 25 * (H.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 := by linarith only [hc]
    exact_mod_cast hb
  · refine ⟨SimpleGraph.Coloring.mk (fun i => if c i then (1 : Fin 2) else 0) ?_⟩
    intro i j ha he
    obtain ⟨hij,hne⟩ := SimpleGraph.deleteEdges_adj.mp ha
    apply hne
    refine H.mem_edgeSet.mpr ⟨hij, ?_⟩
    cases h₁ : c i <;> cases h₂ : c j <;> simp [h₁,h₂] at he ⊢

-- Homogeneity includes the case of zero total mass.
section
variable {V C : Type} [Fintype V] [Nonempty C]

theorem scale_cut (M : C → V → V → ℝ) (b : ℝ)
    (h : ∀ w ∈ stdSimplex ℝ V, ∃ c, (∑ i, w i * ∑ j, w j * M c i j) ≤ b)
    (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ c, (∑ i, p i * ∑ j, p j * M c i j) ≤ b * (∑ i, p i)^2 := by
  let s := ∑ i, p i
  rcases (sum_nonneg (s := univ) (fun i _ => hp i)).eq_or_lt with hzero | hpos
  · have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hp i)).mp hzero.symm
    exact ⟨Classical.arbitrary C, by simp [fun i => hz i (mem_univ i)]⟩
  obtain ⟨c,hc⟩ := h (fun i => s⁻¹ * p i) ⟨fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hp i),
    by rw [← mul_sum]; exact inv_mul_cancel₀ hpos.ne'⟩
  refine ⟨c, ?_⟩
  have hscale : (∑ i, s⁻¹ * p i * ∑ j, s⁻¹ * p j * M c i j) =
      (∑ i, p i * ∑ j, p j * M c i j) / s^2 := by
    rw [div_eq_mul_inv, ← inv_pow, sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [mul_assoc, ← mul_sum]
    ring
  rw [hscale] at hc
  exact (div_le_iff₀ (pow_pos hpos 2)).mp hc
end

-- Maximize the minimum over cuts, breaking ties by the squared norm of the weights.
theorem peak_cut {V C : Type} [Fintype V] [Fintype C] [Nonempty C]
    (M : C → V → V → ℝ) (z : V → ℝ) (hz : z ∈ stdSimplex ℝ V) (a : ℝ)
    (ha : ∀ c, a ≤ ∑ i, z i * ∑ j, z j * M c i j) :
    ∃ (w : V → ℝ) (b : ℝ), w ∈ stdSimplex ℝ V ∧ a ≤ b ∧
      (∀ c, b ≤ ∑ i, w i * ∑ j, w j * M c i j) ∧
      (∀ p : V → ℝ, (∀ i, 0 ≤ p i) →
        ∃ c, (∑ i, p i * ∑ j, p j * M c i j) ≤ b * (∑ i, p i)^2) ∧
      (∀ p ∈ stdSimplex ℝ V, (∀ c, b ≤ ∑ i, p i * ∑ j, p j * M c i j) →
        ∑ i, p i ^ 2 ≤ ∑ i, w i ^ 2) := by
  classical
  let Q := fun (c : C) (p : V → ℝ) => ∑ i, p i * ∑ j, p j * M c i j
  let f : (V → ℝ) → ℝ := fun p => (univ : Finset C).inf' univ_nonempty (fun c => Q c p)
  have cf : Continuous f := by
    refine Continuous.finset_inf'_apply (f := Q) univ_nonempty fun c _ => ?_
    unfold Q
    refine continuous_finsetSum _ fun i _ => Continuous.mul (continuous_apply i) ?_
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const
  obtain ⟨u,hu,hmax⟩ := (isCompact_stdSimplex ℝ V).exists_isMaxOn ⟨z,hz⟩ cf.continuousOn
  have hset : IsCompact (stdSimplex ℝ V ∩ {p | f u ≤ f p}) :=
    (isCompact_stdSimplex ℝ V).inter_right (isClosed_le continuous_const cf)
  have cn : Continuous (fun p : V → ℝ => ∑ i, p i ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  obtain ⟨w,hw,hn⟩ := hset.exists_isMaxOn ⟨u,hu,show f u ≤ f u from le_rfl⟩ cn.continuousOn
  refine ⟨w,f u,hw.1,?_,?_,scale_cut M (f u) ?_,?_⟩
  · exact (le_inf' univ_nonempty (fun c => Q c z) fun c _ => ha c).trans (hmax hz)
  · intro c
    exact le_trans (show f u ≤ f w from hw.2) (inf'_le (fun x => Q x w) (mem_univ c))
  · intro p hp
    obtain ⟨c,_,hc⟩ := exists_mem_eq_inf' univ_nonempty (fun c => Q c p)
    exact ⟨c,le_trans hc.symm.le (hmax hp)⟩
  · intro p hp h
    exact hn (show p ∈ stdSimplex ℝ V ∩ {p | f u ≤ f p} from
      ⟨hp,le_inf' univ_nonempty (fun c => Q c p) fun c _ => h c⟩)

theorem shift_cost {V : Type} [Fintype V] (M : V → V → ℝ)
    (hs : ∀ i j, M i j = M j i) (w p : V → ℝ) (t : ℝ) :
    (∑ i, (w i + t * p i) * ∑ j, (w j + t * p j) * M i j) =
      (∑ i, w i * ∑ j, w j * M i j) +
      2 * t * (∑ i, p i * ∑ j, w j * M i j) +
      t^2 * (∑ i, p i * ∑ j, p j * M i j) := by
  have hcross : (∑ i, w i * ∑ j, p j * M i j) = ∑ i, p i * ∑ j, w j * M i j := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i, mul_left_comm]
  calc
    _ = (∑ i, w i * ∑ j, w j * M i j) +
        t * (∑ i, p i * ∑ j, w j * M i j) +
        t * (∑ i, w i * ∑ j, p j * M i j) +
        t^2 * (∑ i, p i * ∑ j, p j * M i j) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hcross]; ring

open Finset Filter Topology
theorem positive_side (a d e b : ℝ) (ha : b ≤ a)
    (h : a = b → 0 ≤ d ∧ (d = 0 → 0 ≤ e)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, b ≤ a + 2*t*d + t^2*e := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rcases ha.eq_or_lt with h' | h'
  · subst a
    rcases (h rfl).1.eq_or_lt with hd | hd
    · filter_upwards [ht] with t hpos
      rw [← hd, mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) ((h rfl).2 hd.symm))
    have hc : Continuous (fun t : ℝ => 2*d + t*e) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hl : ∀ᶠ t : ℝ in 𝓝 0, 0 < 2*d + t*e :=
      continuousAt_const.eventually_lt hc.continuousAt (by linarith)
    filter_upwards [ht,hl.filter_mono nhdsWithin_le_nhds] with t hpos hlt
    linarith only [mul_pos hpos hlt]
  · have hc : Continuous (fun t : ℝ => a + 2*t*d + t^2*e) :=
      (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).add
        ((continuous_id.pow 2).mul continuous_const)
    have hl : ∀ᶠ t : ℝ in 𝓝 0, b < a + 2*t*d + t^2*e :=
      continuousAt_const.eventually_lt hc.continuousAt (by simpa using h')
    exact (hl.filter_mono nhdsWithin_le_nhds).mono fun _ hlt => hlt.le

-- Complete the graph to a maximal triangle-free graph before optimizing its weights.
theorem saturate {V : Type} [Fintype V] (A : V → V → ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0) :
    ∃ D : V → V → ℝ, (∀ i j, A i j ≤ D i j) ∧
      (∀ i j, D i j = 0 ∨ D i j = 1) ∧ (∀ i j, D i j = D j i) ∧
      (∀ i j k, D i j * D j k * D i k = 0) ∧
      ∀ i j, i ≠ j → D i j = 0 → ∃ k, D i k = 1 ∧ D j k = 1 := by
  classical
  have diag (i : V) : A i i ≠ 1 := by
    intro hi
    simpa [hi] using ht i i i
  let G : SimpleGraph V := ⟨fun i j => A i j = 1,
    ⟨fun i j h => (hs j i).trans h⟩,⟨diag⟩⟩
  have hG : G.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,k,hij,hik,hjk,_⟩ := SimpleGraph.is3Clique_iff.mp h
    change A i j = 1 at hij
    change A i k = 1 at hik
    change A j k = 1 at hjk
    simpa [hij,hik,hjk] using ht i j k
  obtain ⟨H,hGH,hmax⟩ := Finite.exists_le_maximal (p := fun J : SimpleGraph V => J.CliqueFree 3) hG
  let D i j : ℝ := if H.Adj i j then 1 else 0
  refine ⟨D,?_,?_,?_,?_,?_⟩
  · intro i j
    rcases hA i j with h | h
    · rw [h]; unfold D; split <;> simp
    · simp [D,h,hGH (show G.Adj i j from h)]
  · intro i j
    unfold D
    split <;> simp
  · intro i j
    simp only [D,H.adj_comm i j]
  · intro i j k
    by_cases hij : H.Adj i j
    · by_cases hjk : H.Adj j k
      · have hik : ¬ H.Adj i k := fun h =>
          hmax.1 {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,h,hjk⟩)
        simp [D,hik]
      · simp [D,hjk]
    · simp [D,hij]
  · intro i j hne hn
    have hna : ¬ H.Adj i j := fun h => by simp [D,h] at hn
    obtain ⟨T,hi,hj,h₁,h₂⟩ := SimpleGraph.exists_of_maximal_cliqueFree_not_adj
      (n := 2) hmax hne hna
    have hc := h₁.card_eq
    rw [card_insert_of_notMem hi] at hc
    obtain ⟨k,hk⟩ := card_eq_one.mp (show T.card = 1 by omega)
    have hi' : H.Adj i k := h₁.isClique (mem_insert_self _ _)
      (mem_insert_of_mem (by simp [hk])) (by simpa [hk] using hi)
    have hj' : H.Adj j k := h₂.isClique (mem_insert_self _ _)
      (mem_insert_of_mem (by simp [hk])) (by simpa [hk] using hj)
    exact ⟨k,by simp [D,hi',hj']⟩

theorem positive_restriction {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ)
    (b : ℝ) (hw : w ∈ stdSimplex ℝ V)
    (hl : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) :
    let U := {i // 0 < w i}
    (fun i : U => w i.val) ∈ stdSimplex ℝ U ∧
      ∀ c : U → Bool, b ≤ ∑ i : U, w i.val * ∑ j : U, w j.val *
        (if c i = c j then A i.val j.val else 0) := by
  let U := {i // 0 < w i}
  have restrict (f : V → ℝ) : (∑ i, w i * f i) = ∑ i : U, w i.val * f i.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i)]
    have hz : (∑ i : {j // ¬ 0 < w j}, w i.val * f i.val) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [le_antisymm (le_of_not_gt i.property) (hw.1 i.val), zero_mul]
    rw [hz, add_zero]
  refine ⟨⟨fun i => i.property.le,?_⟩,?_⟩
  · simpa only [mul_one,hw.2] using (restrict (fun _ => 1)).symm
  · intro c
    let f i := if h : 0 < w i then c ⟨i,h⟩ else false
    have hf (i : U) : f i.val = c i := by simp [f,i.property]
    have hc := hl f
    rw [restrict] at hc
    simp_rw [restrict,hf] at hc
    exact hc

-- Minimize the order above a fixed level and then maximize over the weight simplex.
theorem critical_graph {U : Type} [Fintype U] (D : U → U → ℝ) (z : U → ℝ) (l a : ℝ)
    (hD : ∀ i j, D i j = 0 ∨ D i j = 1) (hsD : ∀ i j, D i j = D j i)
    (htD : ∀ i j k, D i j * D j k * D i k = 0) (hz : z ∈ stdSimplex ℝ U)
    (ha : l < a)
    (hloD : ∀ c : U → Bool, a ≤ ∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0)) :
    ∃ (V : Type) (_ : Fintype V) (A : V → V → ℝ) (w : V → ℝ) (b : ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i j, A i j = A j i) ∧
      (∀ i j k, A i j * A j k * A i k = 0) ∧
      (∀ i j, i ≠ j → A i j = 0 → ∃ k, A i k = 1 ∧ A j k = 1) ∧
      (∀ i, 0 < w i) ∧ w ∈ stdSimplex ℝ V ∧ l < b ∧
      (∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) ∧
      (∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∃ c : V → Bool,
        (∑ i, p i * ∑ j, p j * (if c i = c j then A i j else 0)) ≤ b * (∑ i, p i)^2) ∧
      (∀ p ∈ stdSimplex ℝ V, (∀ c : V → Bool, b ≤
        ∑ i, p i * ∑ j, p j * (if c i = c j then A i j else 0)) →
        (∀ i, 0 < p i) ∧ (∑ i, p i ^ 2 ≤ ∑ i, w i ^ 2)) := by
  classical
  let violates := fun n : ℕ => ∃ (V : Type) (_ : Fintype V) (R : V → V → ℝ) (u : V → ℝ) (s : ℝ),
    Fintype.card V = n ∧ (∀ i j, R i j = 0 ∨ R i j = 1) ∧ (∀ i j, R i j = R j i) ∧
    (∀ i j k, R i j * R j k * R i k = 0) ∧ u ∈ stdSimplex ℝ V ∧ l < s ∧
    ∀ c : V → Bool, s ≤ ∑ i, u i * ∑ j, u j * (if c i = c j then R i j else 0)
  have hex : ∃ n, violates n :=
    ⟨Fintype.card U,U,inferInstance,D,z,a,rfl,hD,hsD,htD,hz,ha,hloD⟩
  obtain ⟨V,inst,R,u,s,hcard,hR,hsR,htR,hu,hs0,hloR⟩ := Nat.find_spec hex
  obtain ⟨A,hRA,hA,hs,ht,hmax⟩ := saturate R hR hsR htR
  let M := fun (c : V → Bool) i j => if c i = c j then A i j else 0
  have huA (c : V → Bool) : s ≤ ∑ i, u i * ∑ j, u j * M c i j := by
    apply (hloR c).trans
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hu.1 j)) (hu.1 i)
    unfold M
    split
    · exact hRA i j
    · exact le_rfl
  obtain ⟨w,b,hw,hsb,hlo,hhi,hnorm⟩ := peak_cut M u hu s huA
  have hb := hs0.trans_le hsb
  have hfull (p : V → ℝ) (hp : p ∈ stdSimplex ℝ V)
      (hp' : ∀ c, b ≤ ∑ i, p i * ∑ j, p j * M c i j) : ∀ i, 0 < p i := by
    intro i
    by_contra hi
    let W := {j // 0 < p j}
    obtain ⟨hu',hf⟩ := positive_restriction A p b hp hp'
    have hsmall : violates (Fintype.card W) :=
      ⟨W,inferInstance,(fun x y => A x.val y.val),(fun x => p x.val),b,rfl,
        (fun x y => hA _ _),(fun x y => hs _ _),(fun x y z => ht _ _ _),hu',hb,hf⟩
    have hlt : Fintype.card W < Fintype.card V :=
      Fintype.card_subtype_lt (p := fun j => 0 < p j) (x := i) hi
    rw [hcard] at hlt
    exact (Nat.find_min' hex hsmall).not_gt hlt
  exact ⟨V,inst,A,w,b,hA,hs,ht,hmax,hfull w hw hlo,hw,hb,hlo,hhi,
    fun p hp h => ⟨hfull p hp h,hnorm p hp h⟩⟩

-- Finite minimax in coordinates.
theorem cut_minimax {V C : Type} [Fintype V] [Fintype C] [Nonempty V]
    (d : C → V → ℝ) (b : ℝ)
    (htest : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ c, ∑ i, p i * d c i ≤ b) :
    ∃ q : C → ℝ, (∀ c, 0 ≤ q c) ∧ (∑ c, q c) = 1 ∧
      ∀ i, ∑ c, q c * d c i ≤ b := by
  classical
  let A : (C → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ :=
    ∑ c, (LinearMap.proj (R := ℝ) c).smulRight
      (∑ i, (LinearMap.proj (R := ℝ) i).smulRight (d c i))
  have hV := single_mem_stdSimplex ℝ (Classical.arbitrary V)
  obtain ⟨c₀, _⟩ := htest _ hV.1 hV.2
  have hX := convex_stdSimplex ℝ C
  have hY := convex_stdSimplex ℝ V
  obtain ⟨q,hq,p,hp,hs⟩ := Sion.exists_isSaddlePointOn (f := fun x y => A x y)
    ⟨_, single_mem_stdSimplex ℝ c₀⟩ hX (isCompact_stdSimplex ℝ C)
    (fun y _ => (A.flip y).continuous_of_finiteDimensional.continuousOn.lowerSemicontinuousOn)
    (fun y _ => ((A.flip y).convexOn hX).quasiconvexOn)
    hY ⟨_, hV⟩ (isCompact_stdSimplex ℝ V)
    (fun x _ => (A x).continuous_of_finiteDimensional.continuousOn.upperSemicontinuousOn)
    (fun x _ => ((A x).concaveOn hY).quasiconcaveOn)
  obtain ⟨c,hc⟩ := htest p hp.1 hp.2
  refine ⟨q,hq.1,hq.2,fun i => ?_⟩
  have h := hs _ (single_mem_stdSimplex ℝ c) _ (single_mem_stdSimplex ℝ i)
  simp [A, LinearMap.sum_apply, Pi.single_apply, ite_smul, ite_mul] at h
  exact h.trans hc

-- First variation of the minimum over cuts. Equality of the two averages forces both support conditions.
theorem optimal_mix {V C : Type} [Fintype V] [Fintype C] [Nonempty C]
    (M : C → V → V → ℝ) (w : V → ℝ) (b : ℝ)
    (hs : ∀ c i j, M c i j = M c j i) (hn : ∀ c i j, 0 ≤ M c i j)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) (hb : 0 < b)
    (hlo : ∀ c, b ≤ ∑ i, w i * ∑ j, w j * M c i j)
    (hhi : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) →
      ∃ c, (∑ i, p i * ∑ j, p j * M c i j) ≤ b * (∑ i, p i)^2) :
    ∃ q : C → ℝ, q ∈ stdSimplex ℝ C ∧
      (∀ c, 0 < q c → (∑ i, w i * ∑ j, w j * M c i j) = b) ∧
      (∀ i, 0 < w i → (∑ c, q c * ∑ j, w j * M c i j) = b) := by
  classical
  let d := fun c i => ∑ j, w j * M c i j
  have htest (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1) :
      ∃ c, (∑ i, p i * d c i) ≤ b := by
    let f := fun c => ∑ i, p i * d c i
    obtain ⟨k,_,hk⟩ := univ.exists_min_image f univ_nonempty
    refine ⟨k, ?_⟩
    change f k ≤ b
    by_contra! h
    let t := (f k - b) / b
    have ht : 0 < t := div_pos (sub_pos.mpr h) hb
    have htb : t*b = f k - b := div_mul_cancel₀ _ hb.ne'
    obtain ⟨c,hc⟩ := hhi (fun i => w i + t*p i) fun i =>
      add_nonneg (hw i) (mul_nonneg ht.le (hp i))
    rw [shift_cost _ (hs c), sum_add_distrib, ← mul_sum, hw1, hp1, mul_one] at hc
    have hpp : 0 ≤ ∑ i, p i * ∑ j, p j * M c i j :=
      sum_nonneg fun i _ => mul_nonneg (hp i) (sum_nonneg fun j _ => mul_nonneg (hp j) (hn c i j))
    have hcomp : 2*t*f c ≤ b*(1+t)^2 - b := by
      unfold f d
      linarith only [hc,hlo c,mul_nonneg (sq_nonneg t) hpp]
    have hgt := mul_lt_mul_of_pos_left h ht
    have hle := mul_le_mul_of_nonneg_left (hk c (mem_univ c)) ht.le
    linarith only [hcomp,hgt,hle,congrArg (fun x => t*x) htb]
  have : Nonempty V := by
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    exact ⟨i⟩
  obtain ⟨q,hq,hq1,hqd⟩ := cut_minimax d b htest
  have balance : (∑ c, q c * ((∑ i, w i * d c i) - b)) +
      (∑ i, w i * (b - ∑ c, q c * d c i)) = 0 := by
    have cross : (∑ c, q c * ∑ i, w i * d c i) = ∑ i, w i * ∑ c, q c * d c i := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => mul_left_comm _ _ _
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, hw1, cross]
    ring
  have hr := add_eq_zero_iff_of_nonneg
    (sum_nonneg (s := univ) fun c _ => mul_nonneg (hq c) (sub_nonneg.mpr (hlo c)))
    (sum_nonneg (s := univ) fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hqd i)))
  obtain ⟨ha,hb'⟩ := hr.mp balance
  refine ⟨q,⟨hq,hq1⟩,?_,?_⟩
  · intro c hc
    have h := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hq k)
      (sub_nonneg.mpr (hlo k))).mp ha c (mem_univ c)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')
  · intro i hi
    have h := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j)
      (sub_nonneg.mpr (hqd j))).mp hb' i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi.ne')).symm

theorem local_cut {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) (c : V → Bool)
    (h : ∀ f : V → Bool, (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) ≤
      ∑ i, w i * ∑ j, w j * (if f i = f j then A i j else 0))
    (x : V) (hx : 0 < w x) :
    2 * (∑ j, w j * (if c x = c j then A x j else 0)) ≤ ∑ j, w j * A x j := by
  classical
  let f i := if i = x then !(c i) else c i
  let H i j := A i j - 2 * (if c i = c j then A i j else 0)
  have hchange (i j : V) : (if f i = f j then A i j else 0) =
      (if c i = c j then A i j else 0) +
      (if i = x then H x j else 0) + (if j = x then H x i else 0) := by
    by_cases hi : i = x <;> by_cases hj : j = x
    · subst i; subst j; simp [H,hd]
    · subst i; cases h₁ : c x <;> cases h₂ : c j <;> simp [H,f,hj,h₁,h₂] <;> ring
    · subst j; cases h₁ : c x <;> cases h₂ : c i <;> simp [H,f,hi,h₁,h₂,hs i x] <;> ring
    · simp [f,hi,hj]
  have hc := h f
  simp only [hchange, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, if_true] at hc
  have he : (∑ i, w i * (w x * H x i)) = w x * ∑ i, w i * H x i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he] at hc
  have hn : 0 ≤ w x * ∑ j, w j * H x j := by linarith only [hc]
  have hu := nonneg_of_mul_nonneg_right hn hx
  simp only [H, mul_sub, sum_sub_distrib, mul_left_comm (w _) 2, ← mul_sum] at hu
  exact sub_nonneg.mp hu

theorem degree_floor {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (w : V → ℝ) (b : ℝ) (q : (V → Bool) → ℝ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (hq : q ∈ stdSimplex ℝ (V → Bool))
    (hopt : ∀ c, 0 < q c → (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) = b)
    (hrow : ∀ i, 0 < w i → (∑ c, q c * ∑ j, w j * (if c i = c j then A i j else 0)) = b)
    (i : V) (hi : 0 < w i) :
    2 * b ≤ ∑ j, w j * A i j := by
  calc
    _ = ∑ c, q c * (2 * ∑ j, w j * (if c i = c j then A i j else 0)) := by
      rw [← hrow i hi, mul_sum]
      exact sum_congr rfl fun c _ => mul_left_comm _ _ _
    _ ≤ ∑ c, q c * ∑ j, w j * A i j := by
      refine sum_le_sum fun c _ => ?_
      rcases (hq.1 c).eq_or_lt with hc | hc
      · simp [← hc]
      exact mul_le_mul_of_nonneg_left
        (local_cut A w hs hd c (fun f => (hopt c hc).le.trans (hlo f)) i hi) hc.le
    _ = _ := by rw [← sum_mul,hq.2,one_mul]

namespace Layers
open Finset

variable {V : Type} [Fintype V]

lemma average_reverse (w d : V → ℝ) (P : V → V → ℝ) (hs : ∀ i j, P i j = P j i) :
    (∑ i, w i * ∑ j, w j * (P i j * d j)) =
    ∑ i, w i * (d i * ∑ j, w j * P i j) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hs j i]
  ring
end Layers

theorem edge_moment {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ) (b : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : w ∈ stdSimplex ℝ V)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) :
    b + 2 * (∑ i, w i * (∑ j, w j * A i j)^2) ≤ ∑ i, w i * ∑ j, w j * A i j := by
  let d i := ∑ j, w j * A i j
  let e := ∑ i, w i * d i
  have hx (x : V) : b ≤ e - 2 * (∑ i, w i * (A x i * d i)) := by
    let f i := decide (A x i = 1)
    have hp (i j : V) : (if f i = f j then A i j else 0) =
        A i j - A x i * A i j - A x j * A j i := by
      have h := ht x i j
      rcases hA x i with hi | hi <;> rcases hA x j with hj | hj <;>
        simp [f,hi,hj,hs j i] at h ⊢
      linarith only [h]
    have hv := hlo f
    simp only [hp,mul_sub,sum_sub_distrib] at hv
    have hl : (∑ i, w i * ∑ j, w j * (A x i * A i j)) = ∑ i, w i * (A x i * d i) := by
      simp only [d,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_left_comm (w j)]
    have hr : (∑ i, w i * ∑ j, w j * (A x j * A j i)) = ∑ i, w i * (A x i * d i) := by
      rw [← hl]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [hl,hr] at hv
    unfold e d
    linarith only [hv]
  have ht' := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (hx x) (hw.1 x)
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (w _) 2,← sum_mul,hw.2,one_mul,← mul_sum] at ht'
  rw [Layers.average_reverse w d A hs] at ht'
  change b ≤ e - 2 * (∑ i, w i * (d i * d i)) at ht'
  simp only [sq]
  exact le_sub_iff_add_le.mp ht'

-- A vertex split between the two sides can be rounded to one of them.
theorem hex_fractional {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (w : V → ℝ) (b : ℝ)
    (hdiag : ∀ i, A i i = 0) (hw : ∀ i, 0 ≤ w i)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (he : ∀ i, x i + y i = w i) :
    b ≤ (∑ i, x i * ∑ j, x j * A i j) + (∑ i, y i * ∑ j, y j * A i j) := by
  let F (p q : V → ℝ) := ∑ i, ∑ j, (p i * (p j * A i j) + q i * (q j * A i j))
  have aux (s : Finset V) (p q : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
      (hs : ∀ i, p i + q i = w i) (hout : ∀ i, i ∉ s → p i = 0 ∨ q i = 0) :
      b ≤ F p q := by
    induction s using Finset.induction_on generalizing p q with
    | empty =>
      let c (i : V) : Bool := if p i = 0 then false else true
      have hc (i) : p i = (if c i then w i else 0) ∧ q i = (if c i then 0 else w i) := by
        by_cases h : p i = 0
        · simp [c, h, show q i = w i by simpa [h] using hs i]
        · have hq' := (hout i (notMem_empty i)).resolve_left h
          have hp' : p i = w i := by simpa [hq'] using hs i
          have hwi : w i ≠ 0 := fun e => h (hp'.trans e)
          simp [c, hq', hp', hwi]
      refine (hlo c).trans_eq ?_
      unfold F
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [(hc i).1, (hc i).2, (hc j).1, (hc j).2]
      cases c i <;> cases c j <;> simp
    | @insert z s hz ih =>
      let r (f : V → ℝ) (a : ℝ) (i : V) := if i = z then a else f i
      have step (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d = w z)
          (h0 : a = 0 ∨ d = 0) : b ≤ F (r p a) (r q d) := by
        apply ih
        · intro i
          unfold r
          split
          · exact ha
          · exact hp i
        · intro i
          unfold r
          split
          · exact hd
          · exact hq i
        · intro i
          by_cases h : i = z
          · subst i
            simpa [r] using had
          · simpa [r, h] using hs i
        · intro i hi
          by_cases h : i = z
          · simpa [r, h] using h0
          · simpa [r, h] using hout i (by simp [h, hi])
      have h₁ := step (w z) 0 (hw z) le_rfl (add_zero _) (Or.inr rfl)
      have h₂ := step 0 (w z) le_rfl (hw z) (zero_add _) (Or.inl rfl)
      rcases (hw z).eq_or_lt with hwz | hwz
      · apply ih p q hp hq hs
        intro i hi
        by_cases h : i = z
        · subst i
          exact Or.inl (by linarith only [hs z, hwz, hp z, hq z])
        · exact hout i (by simp [h, hi])
      apply le_of_mul_le_mul_left _ hwz
      calc
        w z * b = p z * b + q z * b := by rw [← add_mul, hs]
        _ ≤ p z * F (r p (w z)) (r q 0) + q z * F (r p 0) (r q (w z)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ (hp z)) (mul_le_mul_of_nonneg_left h₂ (hq z))
        _ = w z * F p q := by
          simp only [F, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases hi : i = z <;> by_cases hj : j = z <;>
            simp [r, hi, hj, hdiag, ← hs z] <;> ring
  simpa only [F, sum_add_distrib, ← mul_sum] using aux univ x y hx hy he (by simp)

-- Swap an independently rooted neighbourhood on each side of an optimal cut.
namespace RootSwitch

variable {V : Type} [Fintype V]

lemma edge (w p q : V → ℝ) (a u v : ℝ) (c d : Bool)
    (hw : (∑ x, w x) = 1) (ha : 0 ≤ a)
    (hp : (∑ x, w x * p x) = u) (hq : (∑ x, w x * q x) = v)
    (hz : ∀ x, a * p x * q x = 0) :
    let r x y := if c then p x else 1 - p y
    let s x y := if d then q x else 1 - q y
    (∑ x, w x * ∑ y, w y *
      (a * (r x y * s x y + (1-r x y)*(1-s x y)))) ≤
      (a * (u*(1-v)) + (1/2-2*u+u^2) * (if c = d then a else 0)) +
      (a * (v*(1-u)) + (1/2-2*v+v^2) * (if c = d then a else 0)) := by
  have hsame : (∑ x, w x * (a * (p x * q x + (1-p x)*(1-q x)))) = a*(1-u-v) := by
    have hh (x) : a * (p x * q x + (1-p x)*(1-q x)) = a - p x*a - q x*a := by
      linarith only [hz x]
    simp only [hh]
    simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul,hp,hq,hw]
    ring
  have hdiff : (∑ x, w x * ∑ y, w y * (a * (p x * (1-q y) + (1-p x)*q y))) =
      a * (u+v-2*u*v) := by
    have hh (x) : (∑ y, w y * (a * (p x * (1-q y) + (1-p x)*q y))) =
        p x * a + v * (a - 2*p x*a) := by
      have h (y) : a * (p x * (1-q y) + (1-p x)*q y) =
          p x * a + q y * (a - 2*p x*a) := by ring
      simp only [h,mul_add,sum_add_distrib,← mul_assoc,← sum_mul,hq,hw,one_mul]
    have h (x) : p x * a + v * (a - 2*p x*a) = p x*(a-2*a*v)+v*a := by ring
    simp only [hh,h]
    simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,hp,hw]
    ring
  cases c <;> cases d
  · have h (x) : a * ((1 - p x)*(1 - q x) + p x*q x) =
        a * (p x*q x + (1-p x)*(1-q x)) := by ring
    simp only [Bool.false_eq_true,if_false,if_true,sub_sub_cancel,h,hsame,← sum_mul,hw]
    linarith only [mul_nonneg ha (sq_nonneg (u-v))]
  · simp only [Bool.false_eq_true,if_false,if_true,sub_sub_cancel,mul_zero,mul_sum]
    rw [sum_comm]
    have h (x y) : a * ((1 - p x)*q y + p x*(1-q y)) =
        a * (p x*(1-q y) + (1-p x)*q y) := by ring
    simp only [h,mul_sum] at hdiff ⊢
    have he : (∑ x, ∑ y, w y * (w x * (a * (p x*(1-q y) + (1-p x)*q y)))) =
        ∑ x, ∑ y, w x * (w y * (a * (p x*(1-q y) + (1-p x)*q y))) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
    linarith only [hdiff,he]
  · simp only [Bool.false_eq_true,if_false,if_true,sub_sub_cancel,Bool.true_eq_false,mul_zero]
    linarith only [hdiff]
  · simp only [if_true,← sum_mul,hw,one_mul,hsame]
    linarith only [mul_nonneg ha (sq_nonneg (u-v))]

lemma interchange (w : V → ℝ) (F : V → V → ℝ) :
    (∑ x, w x * ∑ y, w y * F x y) = ∑ y, w y * ∑ x, w x * F x y := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma swap_roots (w : V → ℝ) (F : V → V → V → V → ℝ) :
    (∑ x, w x * ∑ y, w y * ∑ i, w i * ∑ j, w j * F x y i j) =
    ∑ i, w i * ∑ j, w j * ∑ x, w x * ∑ y, w y * F x y i j := by
  have h (x) : (∑ y, w y * ∑ i, w i * ∑ j, w j * F x y i j) =
      ∑ i, w i * ∑ j, w j * ∑ y, w y * F x y i j := by
    rw [interchange]
    exact sum_congr rfl fun i _ => congrArg (w i * ·) (interchange w _)
  simp only [h]
  rw [interchange]
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (interchange w _)

lemma fixed [DecidableEq V] (A : V → V → ℝ) (w f : V → ℝ) (b : ℝ)
    (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hd : ∀ i, A i i = 0) (hw : ∀ i, 0 < w i) (hw1 : (∑ i, w i) = 1)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (P : V → V → ℝ) (hp : ∀ i x, 0 ≤ P i x ∧ P i x ≤ 1)
    (hf : ∀ i, (∑ x, w x * P i x) = f i)
    (hz : ∀ i j x, A i j * P i x * P j x = 0) (c : V → Bool) :
    b ≤ 2 * ∑ i, w i * ((∑ j, w j * (A i j * (f i * (1-f j)))) +
      (1/2-2*f i+f i^2) * (∑ j, w j * (if c i = c j then A i j else 0))) := by
  let r x y i := if c i then P i x else 1 - P i y
  let F x y i j := A i j * (r x y i * r x y j + (1-r x y i)*(1-r x y j))
  let B i j := A i j * (f i * (1-f j)) +
    (1/2-2*f i+f i^2) * (if c i = c j then A i j else 0)
  have hr (x y i) : 0 ≤ r x y i ∧ r x y i ≤ 1 := by
    unfold r
    split
    · exact hp i x
    · exact ⟨sub_nonneg.mpr (hp i y).2,sub_le_self _ (hp i y).1⟩
  have hc (x y) : b ≤ ∑ i, w i * ∑ j, w j * F x y i j := by
    refine (hex_fractional A w b hd (fun i => (hw i).le) hlo (fun i => w i * r x y i) (fun i => w i*(1-r x y i))
      (fun i => mul_nonneg (hw i).le (hr x y i).1)
      (fun i => mul_nonneg (hw i).le (sub_nonneg.mpr (hr x y i).2)) (fun i => by ring)).trans_eq ?_
    simp only [F,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hh (i j) : (∑ x, w x * ∑ y, w y * F x y i j) ≤ B i j + B j i := by
    unfold B
    simp only [hs j i,eq_comm (a := c j)]
    exact edge w (P i) (P j) _ _ _ _ _ hw1 (hA i j) (hf i) (hf j) (hz i j)
  calc
    b = ∑ x, w x * ∑ y, w y * b := by simp only [← sum_mul,hw1,one_mul]
    _ ≤ ∑ x, w x * ∑ y, w y * ∑ i, w i * ∑ j, w j * F x y i j :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hc x y) (hw y).le) (hw x).le
    _ ≤ ∑ i, w i * ∑ j, w j * (B i j + B j i) := by
      rw [swap_roots]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hh i j) (hw j).le) (hw i).le
    _ = 2 * ∑ i, w i * ∑ j, w j * B i j := by
      simp only [mul_add,sum_add_distrib,two_mul]
      rw [interchange w B]
    _ = _ := by
      refine congrArg ((2 : ℝ) * ·) (sum_congr rfl fun i _ => congrArg (w i * ·) ?_)
      simp only [B,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring

theorem switch_bound [DecidableEq V] (A : V → V → ℝ) (w f : V → ℝ) (b : ℝ)
    (q : (V → Bool) → ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hs : ∀ i j, A i j = A j i) (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hd : ∀ i, A i i = 0) (hw : ∀ i, 0 < w i) (hw1 : (∑ i, w i) = 1)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (hq : q ∈ stdSimplex ℝ (V → Bool))
    (hrow : ∀ i, (∑ c, q c * ∑ j, w j * (if c i = c j then A i j else 0)) = b)
    (hdp : ∀ i, 0 < ∑ j, w j * A i j)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ ∑ j, w j * A i j) :
    (∑ i, w i * (b * f i * (2-f i))) ≤
      ∑ i, w i * ∑ j, w j * (A i j * (f i * (1-f j))) := by
  let d i := ∑ j, w j * A i j
  let P i x := f i / d i * A i x
  let m (c : V → Bool) i := ∑ j, w j * (if c i = c j then A i j else 0)
  let R i := ∑ j, w j * (A i j * (f i * (1-f j)))
  let t i := 1/2-2*f i+f i^2
  have hA0 (i j) : 0 ≤ A i j := by rcases hA i j with h|h <;> simp [h]
  have hp (i x) : 0 ≤ P i x ∧ P i x ≤ 1 := by
    rcases hA i x with h|h
    · simp [P,h]
    simpa only [P,h,mul_one] using
      And.intro (div_nonneg (hf i).1 (hdp i).le) ((div_le_one (hdp i)).mpr (hf i).2)
  have hm (i) : (∑ x, w x * P i x) = f i := calc
    _ = (f i / d i) * ∑ x, w x * A i x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ = _ := div_mul_cancel₀ _ (hdp i).ne'
  have hz (i j x) : A i j * P i x * P j x = 0 := by
    unfold P
    linarith only [congrArg ((f i / d i * (f j / d j)) * ·) (ht i j x)]
  have hline (i) : (∑ c, q c * (R i + t i * m c i)) = R i + t i * b := by
    have h : (∑ c, q c * m c i) = b := hrow i
    simp only [mul_add,sum_add_distrib,mul_left_comm (q _) (t i),← sum_mul,← mul_sum,h,hq.2,one_mul]
  have h : b ≤ 2 * ∑ i, w i * (R i + t i * b) := calc
    b = ∑ c, q c * b := by rw [← sum_mul,hq.2,one_mul]
    _ ≤ ∑ c, q c * (2 * ∑ i, w i * (R i + t i * m c i)) :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (fixed A w f b hs hA0 hd hw hw1 hlo P hp hm hz c) (hq.1 c)
    _ = _ := by
      simp only [mul_left_comm (q _) 2,← mul_sum]
      congr 1
      simp only [← hline,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => mul_left_comm _ _ _
  have hsum : (∑ i, w i * (R i + t i * b)) =
      (∑ i, w i * R i) + b/2 - (∑ i, w i * (b * f i * (2-f i))) := by
    have hconst : b/2 = ∑ i, w i * (b/2) := by rw [← sum_mul,hw1,one_mul]
    rw [hconst,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold t; ring
  unfold R at h hsum
  linarith only [h,hsum]

end RootSwitch

-- Cut by the union of three random neighbourhoods. Correct the unequal-degree terms using individual neighbourhood cuts.
namespace TripleCut

lemma slope_inc (x y : ℝ) (hx : x ≤ 7/20) (hy : y ≤ x) :
    max 0 (12*(x-1/5)*(4/5-x)) - max 0 (12*(y-1/5)*(4/5-y)) ≤ 12*(x-y)*(1-x-y) := by
  apply sub_le_iff_le_add.mpr
  apply max_le
  · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy))
      (by linarith only [hx,hy])) (le_max_left _ _)
  · linarith only [show 12*(y-1/5)*(4/5-y) ≤ max 0 (12*(y-1/5)*(4/5-y)) from le_max_right _ _]

lemma slope_low (x : ℝ) (h : x ≤ 1/5) :
    max 0 (12*(x-1/5)*(4/5-x)) = 0 :=
  max_eq_left (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))
    (by linarith only [h]))

lemma slope_high (x : ℝ) (h : 1/5 ≤ x) (hu : x ≤ 7/20) :
    max 0 (12*(x-1/5)*(4/5-x)) = 12*(x-1/5)*(4/5-x) :=
  max_eq_right (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
    (by linarith only [hu]))

lemma budget (x y : ℝ) (hx : x ≤ 7/20) (hy : y ≤ x) :
    (max 0 (12*(x-1/5)*(4/5-x)) - max 0 (12*(y-1/5)*(4/5-y))) * (x-y) +
      7 * (max 0 (1/5-x) - max 0 (1/5-y))^2 ≤ 12*(x-y)^2*(1-x-y) := by
  rcases le_total (1/5) y with h|h
  · rw [max_eq_left (sub_nonpos.mpr (h.trans hy)),max_eq_left (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right (slope_inc x y hx hy) (sub_nonneg.mpr hy)]
  rw [slope_low _ h,max_eq_right (sub_nonneg.mpr h)]
  rcases le_total x (1/5) with k|k
  · rw [slope_low _ k,max_eq_right (sub_nonneg.mpr k)]
    linarith only [mul_nonneg (sq_nonneg (x-y))
      (show 0 ≤ 12*(1-x-y)-7 by linarith only [k,h])]
  rw [slope_high _ k hx,max_eq_left (sub_nonpos.mpr k)]
  have hv : 0 ≤ 12*(4/5-y)*(x-y) - 7*(1/5-y) := by
    linarith only [mul_nonneg (show 0 ≤ 12*(4/5-y)-7 by linarith only [h])
      (sub_nonneg.mpr hy), k]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hv]

lemma pair (x y s t : ℝ) (hx : x ≤ 7/20) (hy : y ≤ 7/20)
    (hs : s = 4 * max 0 (1/5-x)) (ht : t = 4 * max 0 (1/5-y)) :
    2 * (1 - (1-x)^3 - (1-y)^3 + 2*(1-x-y)^3) + 7/16 * (s*(1-t)) + 7/16 * (t*(1-s)) ≤
    ((1 - 6*x + 18*x^2 - 14*x^3 + 7/16 * (s*(1-s))) - max 0 (12*(x-1/5)*(4/5-x)) * (x-y)) +
    ((1 - 6*y + 18*y^2 - 14*y^3 + 7/16 * (t*(1-t))) - max 0 (12*(y-1/5)*(4/5-y)) * (y-x)) := by
  rw [hs,ht]
  rcases le_total y x with h|h
  · linarith only [budget x y hx h]
  · linarith only [budget y x hy h]

lemma scalar (x s b : ℝ) (hs : s = 4 * max 0 (1/5-x))
    (hl : 0 ≤ s ∧ s ≤ x) (hu : x ≤ 7/20) (hb : 2/25 < b) :
    x * (1 - 6*x + 18*x^2 - 14*x^3 + 7/16 * (s*(1-s))) -
      max 0 (12*(x-1/5)*(4/5-x)) * (x^2 - 11/200) ≤
      ((x-19/100)*(13/40) + 2/25) + 7/16 * (b*s*(2-s)) := by
  have ht := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) hl.1)
    (show 0 ≤ 2-s by linarith only [hl.2,hu])
  rw [hs] at ht ⊢
  rcases le_total x (1/5) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)] at ht ⊢
    rw [slope_low _ h]
    linarith only [ht,sq_nonneg ((x-1/6)^2),sq_nonneg (x-1/6),
      mul_nonneg (sq_nonneg (x-1/6)) (sub_nonneg.mpr h),
      sq_nonneg ((x-1/6)/2+133/27000)]
  · rw [max_eq_left (sub_nonpos.mpr h),slope_high _ h hu]
    linarith only [sq_nonneg ((x-7/30)^2),sq_nonneg (x-7/30),
      mul_nonneg (sq_nonneg (x-7/30)) (sub_nonneg.mpr hu),
      sq_nonneg ((x-7/30)/2-37/27000)]

lemma factor {V : Type} [Fintype V] (w f g : V → ℝ) (r s x y : ℝ)
    (hw : (∑ u, w u) = 1) (hf : (∑ u, w u * f u) = x) (hg : (∑ u, w u * g u) = y)
    (hh : ∀ u, f u * g u = 0) (n : ℕ) :
    (∑ u, w u * (1 - r*(1-f u)*(1-x)^n - s*(1-g u)*(1-y)^n +
      2*(r*(1-f u))*(s*(1-g u))*(1-x-y)^n)) =
    1 - r*(1-x)^(n+1) - s*(1-y)^(n+1) + 2*r*s*(1-x-y)^(n+1) := by
  have h (u : V) :
      1 - r*(1-f u)*(1-x)^n - s*(1-g u)*(1-y)^n +
        2*(r*(1-f u))*(s*(1-g u))*(1-x-y)^n =
        (1 - r*(1-x)^n - s*(1-y)^n + 2*r*s*(1-x-y)^n) +
        f u * (r*(1-x)^n - 2*r*s*(1-x-y)^n) +
        g u * (s*(1-y)^n - 2*r*s*(1-x-y)^n) := by
    rcases mul_eq_zero.mp (hh u) with hu|hu <;> rw [hu] <;> ring
  have hsum (a b c : ℝ) :
      (∑ u, w u * (a + f u*b + g u*c)) = a + x*b + y*c := by
    simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, hw, hf, hg, one_mul]
  simp only [h]
  rw [hsum,pow_succ,pow_succ,pow_succ]
  ring

variable {V : Type} [Fintype V]

lemma sample (A : V → V → ℝ) (w : V → ℝ) (b : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : ∀ i, 0 < w i) (hw1 : (∑ i, w i) = 1)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) :
    b ≤ ∑ i, w i * ∑ j, w j * (A i j * (1 - (1-(∑ u, w u * A i u))^3 - (1-(∑ u, w u * A j u))^3 + 2*(1-(∑ u, w u * A i u)-(∑ u, w u * A j u))^3)) := by
  let d i := ∑ j, w j * A i j
  let G (n : ℕ) (r : V → ℝ) (i j : V) :=
    1 - r i*(1-d i)^n - r j*(1-d j)^n + 2*r i*r j*(1-d i-d j)^n
  have lower (n : ℕ) (r : V → ℝ) (hr : ∀ i, r i = 0 ∨ r i = 1) :
      b ≤ ∑ i, w i * ∑ j, w j * (A i j * G n r i j) := by
    induction n generalizing r with
    | zero =>
      refine (hlo (fun i => decide (r i = 1))).trans_eq ?_
      refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
      refine sum_congr rfl fun j _ => congrArg (w j * ·) ?_
      rcases hr i with hi|hi <;> rcases hr j with hj|hj <;> norm_num [G,hi,hj]
    | succ n ih =>
      let R k i := r i * (1 - A i k)
      have hR k i : R k i = 0 ∨ R k i = 1 := by
        rcases hA i k with e|e <;> simp [R,e,hr i]
      calc
        b = ∑ k, w k * b := by rw [← sum_mul,hw1,one_mul]
        _ ≤ ∑ k, w k * ∑ i, w i * ∑ j, w j * (A i j * G n (R k) i j) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih (R k) (hR k)) (hw k).le
        _ = _ := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rcases hA i j with h|h
          · simp [h]
          have hn (k) : A i k * A j k = 0 := by simpa [h,mul_comm] using ht i j k
          have hG : (∑ k, w k * G n (R k) i j) = G (n+1) r i j :=
            factor w (A i) (A j) (r i) (r j) (d i) (d j) hw1 rfl rfl hn n
          rw [← hG]
          simp only [mul_sum]
          exact sum_congr rfl fun k _ => by ring
  simpa only [G,one_mul,mul_one,d] using lower 3 (fun _ => 1) (fun _ => Or.inr rfl)

lemma rows (A : V → V → ℝ) (w d f : V → ℝ) (b : ℝ)
    (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hw : ∀ i, 0 < w i) (hw1 : (∑ i, w i) = 1)
    (hd : ∀ i, (∑ j, w j * A i j) = d i)
    (hf : ∀ i, f i = 4 * max 0 (1/5-d i)) (hl : ∀ i, 0 ≤ f i ∧ f i ≤ d i)
    (hu : ∀ i, d i ≤ 7/20) (hb' : 2/25 < b)
    (hk : ∀ i, (∑ j, w j * (A i j * d j)) ≤ 11/200)
    (he : (∑ i, w i * d i) ≤ 19/100)
    (hc : (∑ i, w i * (b*f i*(2-f i))) ≤
      ∑ i, w i * ∑ j, w j * (A i j * (f i * (1-f j))))
    (hb : b ≤ ∑ i, w i * ∑ j, w j * (A i j *
      (1 - (1-d i)^3 - (1-d j)^3 + 2*(1-d i-d j)^3))) :
    b ≤ 2/25 := by
  let D i := 1 - 6*d i + 18*(d i)^2 - 14*(d i)^3 + 7/16 * (f i * (1-f i))
  let H i := max 0 (12*(d i-1/5)*(4/5-d i))
  let P i j := w i * (w j * (A i j * (D i - H i * (d i - d j))))
  let T i j := w i * (w j * (A i j * (f i * (1-f j))))
  let C i := b*f i*(2-f i)
  let L i := (d i-19/100)*(13/40) + 2/25
  have hpair (i j : V) :
      2 * (w i * (w j * (A i j * (1 - (1-d i)^3 - (1-d j)^3 + 2*(1-d i-d j)^3)))) +
        7/16 * T i j + 7/16 * T j i ≤ P i j + P j i := by
    unfold P T D H
    rw [hs j i]
    linarith only [mul_le_mul_of_nonneg_left (pair _ _ _ _ (hu i) (hu j) (hf i) (hf j))
      (mul_nonneg (mul_nonneg (hw i).le (hw j).le) (hA i j))]
  have htotal : b + 7/16 * (∑ i, w i * C i) ≤ ∑ i, ∑ j, P i j := by
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hpair i j
    simp only [sum_add_distrib,← mul_sum] at h
    rw [show (∑ i, ∑ j, P j i) = ∑ i, ∑ j, P i j from sum_comm,
        show (∑ i, ∑ j, T j i) = ∑ i, ∑ j, T i j from sum_comm] at h
    simp only [T,← mul_sum] at h
    unfold C
    linarith only [hb,h,hc]
  have hrow (i : V) : (∑ j, P i j) ≤ w i * (L i + 7/16 * C i) := calc
    _ = w i * (d i * D i - H i *
        (d i * (∑ j, w j * A i j) - (∑ j, w j * (A i j * d j)))) := by
      have h : d i * D i = (∑ j, w j * A i j) * D i := by rw [hd]
      rw [h]
      simp only [P,sum_mul,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ w i * (d i * D i - H i * (d i^2 - 11/200)) := by
      rw [hd,sq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hk i) _) (le_max_left _ _)) _) (hw i).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (scalar _ _ _ (hf i) (hl i) (hu i) hb') (hw i).le
  have h := htotal.trans (sum_le_sum fun i _ => hrow i)
  simp only [mul_add,sum_add_distrib,mul_left_comm (w _) (7/16 : ℝ),← mul_sum] at h
  have hL : (∑ i, w i * L i) ≤ 2/25 := by
    simp only [L,mul_add,← mul_assoc,mul_sub,sum_add_distrib,← sum_mul,sum_sub_distrib,hw1]
    linarith only [he]
  linarith only [h,hL]

theorem edge_floor [DecidableEq V] (A : V → V → ℝ) (w : V → ℝ) (b : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : ∀ i, 0 < w i) (hw1 : (∑ i, w i) = 1) (hb : 2/25 < b)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (q : (V → Bool) → ℝ) (hq : q ∈ stdSimplex ℝ (V → Bool))
    (hrow : ∀ i, (∑ c, q c * ∑ j, w j * (if c i = c j then A i j else 0)) = b)
    (hdiag : ∀ i, A i i = 0)
    (hd : ∀ i, 2*b ≤ ∑ j, w j * A i j) :
    19/100 < (∑ i, w i * ∑ j, w j * A i j) := by
  by_contra! he
  let d i := ∑ j, w j * A i j
  let e := ∑ i, w i * d i
  change e ≤ 19/100 at he
  have hx (x : V) : b ≤ e - 2 * (∑ i, w i * (A x i * d i)) := by
    let f i := decide (A x i = 1)
    have hp (i j : V) : (if f i = f j then A i j else 0) =
        A i j - A x i * A i j - A x j * A j i := by
      have h := ht x i j
      rcases hA x i with hi | hi <;> rcases hA x j with hj | hj <;>
        simp [f,hi,hj,hs j i] at h ⊢
      linarith only [h]
    have hv := hlo f
    simp only [hp,mul_sub,sum_sub_distrib] at hv
    have hl : (∑ i, w i * ∑ j, w j * (A x i * A i j)) = ∑ i, w i * (A x i * d i) := by
      simp only [d,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_left_comm (w j)]
    have hr : (∑ i, w i * ∑ j, w j * (A x j * A j i)) = ∑ i, w i * (A x i * d i) := by
      rw [← hl]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [hl,hr] at hv
    unfold e d
    linarith only [hv]
  have hk (i) : (∑ j, w j * (A i j * d j)) ≤ 11/200 := by linarith only [hx i,hb,he]
  have hA0 (i j) : 0 ≤ A i j := by rcases hA i j with h|h <;> simp [h]
  have hl (i) : 4/25 ≤ d i := by unfold d; linarith only [hb,hd i]
  have hu (i) : d i ≤ 7/20 := by
    have hh : d i * (4/25) ≤ ∑ j, w j * (A i j * d j) := by
      unfold d
      rw [sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl j) (hA0 i j)) (hw j).le
    linarith only [hh,hk i]
  let f i := 4 * max 0 (1/5-d i)
  have hf (i) : 0 ≤ f i ∧ f i ≤ d i := by
    unfold f
    refine ⟨mul_nonneg (by norm_num) (le_max_left _ _),?_⟩
    rcases le_total (d i) (1/5) with h|h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      linarith only [hl i]
    · rw [max_eq_left (sub_nonpos.mpr h)]
      linarith only [hl i]
  have hdp (i) : 0 < d i := by linarith only [hl i]
  have hc := RootSwitch.switch_bound A w f b q hA hs ht hdiag hw hw1 hlo hq hrow hdp hf
  exact hb.not_ge (rows A w d f b hs hA0 hw hw1 (fun _ => rfl) (fun _ => rfl) hf hu hb hk he hc
    (sample A w b hA ht hw hw1 hlo))

end TripleCut

-- Near the upper endpoint, all but a small mass have degree close to two fifths.
namespace Pent
theorem few_bad {V : Type} [Fintype V] (w d : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hp : 2/5 - 1/10^7 ≤ ∑ i, w i * d i)
    (hc : 2/25 + 2 * (∑ i, w i * d i ^ 2) ≤ ∑ i, w i * d i) :
    (∑ i, if d i < 2/5 - 1/500 then w i else 0) ≤ 3/400 := by
  have h (i : V) : (if d i < 2/5 - 1/500 then w i else 0) / 250000 ≤
      w i * (d i ^ 2 - (4/5) * d i + 4/25) := by
    split
    · rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      nlinarith only [sq_nonneg (d i - (2/5 - 1/500)),
        show d i < 2/5 - 1/500 by assumption]
    · rw [zero_div]
      exact mul_nonneg (hw i) (by nlinarith only [sq_nonneg (d i - 2/5)])
  have hh := sum_le_sum (s := univ) fun i _ => h i
  simp only [div_eq_mul_inv, mul_add, mul_sub, mul_left_comm (w _) (4* (5:ℝ)⁻¹),
    sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hw1] at hh
  linarith only [hh,hp,hc]
end Pent

-- Choose the five roots away from the exceptional set.
namespace Pent

-- If the good vertices span no pentagon, the second neighbourhood and its
-- complement are independent there. Three disjoint large neighbourhoods
-- would already have mass greater than one.
theorem choose_cycle {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ) (b : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : w ∈ stdSimplex ℝ V) (hb : 2 / 25 < b)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (g : V → Prop) [DecidablePred g]
    (hg : ∀ i, g i → 2/5-1/500 ≤ ∑ j, w j * A i j)
    (hbad : (∑ i, if g i then 0 else w i) ≤ 3/400) :
    ∃ H : ZMod 5 → V, (∀ i, A (H i) (H (i+1)) = 1) ∧ ∀ i, g (H i) := by
  classical
  let L (v : V) := if g v then (0:ℝ) else 1
  have hL v : 0 ≤ L v := by unfold L; split <;> norm_num
  have hmass : (∑ i, w i * L i) ≤ 3/400 := by simpa [L,mul_ite] using hbad
  have hx : ∃ i, g i := by
    by_contra! h
    simp only [h,if_false,hw.2] at hbad
    norm_num at hbad
  obtain ⟨x,hx⟩ := hx
  let S (u : V) := ∃ i, g i ∧ A x i = 1 ∧ A u i = 1
  have hhit (u v : V) (hu : g u) (hv : g v) (huv : A u v = 1) : S u ∨ S v := by
    by_contra! h
    have hi (i : V) : A x i + A u i + A v i ≤ 1 + L i := by
      have h₀ : A u i + A v i ≤ 1 := by
        have hh := ht u v i
        rcases hA u i with l|l <;> rcases hA v i with r|r <;>
          (rw [huv,l,r] at hh; rw [l,r]; linarith only [hh])
      rcases hA x i with he|he
      · linarith only [he,h₀,hL i]
      by_cases gg : g i
      · have hui := (hA u i).resolve_right (fun ha => h.1 ⟨i,gg,he,ha⟩)
        have hvi := (hA v i).resolve_right (fun ha => h.2 ⟨i,gg,he,ha⟩)
        simp [hui,hvi,L,he,gg]
      · rw [show L i = 1 from if_neg gg]
        linarith only [he,h₀]
    have H := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw.1 i)
    simp only [mul_add,mul_one,sum_add_distrib,hw.2] at H
    linarith only [H,hmass,hg x hx,hg u hu,hg v hv]
  by_contra hn
  let c (u : V) := decide (S u)
  have hcut (u v : V) (hu : g u) (hv : g v) (huv : A u v = 1) : c u ≠ c v := by
    intro he
    have hsuv : S u ↔ S v := by simpa [c] using he
    have hu' := (hhit u v hu hv huv).elim id hsuv.mpr
    obtain ⟨s,hsg,hxs,hus⟩ := hu'
    obtain ⟨t,htg,hxt,hvt⟩ := hsuv.mp ⟨s,hsg,hxs,hus⟩
    apply hn
    let H : ZMod 5 → V := fun i => if i=0 then x else if i=1 then s else
      if i=2 then u else if i=3 then v else t
    refine ⟨H,?_,?_⟩
    · intro i
      fin_cases i
      · exact hxs
      · exact (hs s u).trans hus
      · exact huv
      · exact hvt
      · exact (hs t x).trans hxt
    · intro i
      fin_cases i
      · exact hx
      · exact hsg
      · exact hu
      · exact hv
      · exact htg
  have hp (i j : V) : (if c i = c j then A i j else 0) ≤ L i + L j := by
    have hh := add_nonneg (hL i) (hL j)
    split
    · rename_i h
      rcases hA i j with h'|h'
      · exact h'.le.trans hh
      rw [h']
      by_cases hi : g i
      · have hj : ¬ g j := fun hj => hcut i j hi hj h' h
        simp [L,hi,hj]
      rw [show L i = 1 from if_neg hi]
      exact le_add_of_nonneg_right (hL j)
    · exact hh
  have h : b ≤ ∑ i, w i * ∑ j, w j * (L i + L j) :=
    (hlo c).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hp i j) (hw.1 j)) (hw.1 i))
  simp only [mul_add,sum_add_distrib,← sum_mul,hw.2,one_mul] at h
  linarith only [hb,h,hmass]
end Pent

-- Partition by the two neighbours of a vertex on the chosen pentagon.
namespace Pentagon
open Finset

lemma direction (i j : ZMod 5)
    (h : j ≠ i ∧ j ≠ i+1 ∧ i ≠ j+1) :
    (i+1)-1 = i ∧ (i+1)+1 = j ∨ (j+1)-1 = j ∧ (j+1)+1 = i := by
  exact (show ∀ a b : ZMod 5, (b ≠ a ∧ b ≠ a+1 ∧ a ≠ b+1) →
    (a+1)-1 = a ∧ (a+1)+1 = b ∨ (b+1)-1 = b ∧ (b+1)+1 = a by decide) i j h

lemma classify (U : ZMod 5 → ℝ)
    (hA : ∀ i, U i = 0 ∨ U i = 1)
    (hp : ∀ i, U i = 1 → U (i+1) = 1 → False) :
    let P := fun i => U (i-1) = 1 ∧ U (i+1) = 1
    (∀ i j, P i → U j = 1 → j = i-1 ∨ j = i+1) ∧
    ((∑ i, U i) + (if ∃ i, P i then 0 else 1) ≤ 2) := by
  let P := fun i => U (i-1) = 1 ∧ U (i+1) = 1
  have hit (i j : ZMod 5) (h : P i) (hj : U j = 1) : j = i-1 ∨ j = i+1 := by
    have h1 : j ≠ i-1+1 := by intro e; exact hp (i-1) h.1 (e ▸ hj)
    have h2 : j ≠ i+1+1 := by intro e; exact hp (i+1) h.2 (e ▸ hj)
    have h3 : i-1 ≠ j+1 := by intro e; exact hp j hj (e ▸ h.1)
    exact (show ∀ a b : ZMod 5, b ≠ a-1+1 → b ≠ a+1+1 → a-1 ≠ b+1 →
      b = a-1 ∨ b = a+1 by decide) i j h1 h2 h3
  refine ⟨hit,?_⟩
  change (∑ i, U i) + (if ∃ i, P i then 0 else 1) ≤ 2
  by_cases h : ∃ i, P i
  · rw [if_pos h,add_zero]
    obtain ⟨i,hi⟩ := h
    have hu (j : ZMod 5) : U j ≤ (if i-1=j then 1 else 0) + (if i+1=j then 1 else 0) := by
      rcases hA j with hj|hj
      · rw [hj]
        exact add_nonneg (by split <;> norm_num) (by split <;> norm_num)
      rcases hit i j hi hj with e|e
      · rw [hj,if_pos e.symm]
        split <;> norm_num
      · rw [hj,if_pos e.symm]
        split <;> norm_num
    have H := sum_le_sum (s := univ) (fun j _ => hu j)
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] at H
    linarith only [H]
  · rw [if_neg h]
    by_cases he : ∃ i, U i = 1
    · obtain ⟨i,hi⟩ := he
      have hu (j : ZMod 5) : U j = if i=j then 1 else 0 := by
        by_cases e : i=j
        · subst j; simp [hi]
        rw [if_neg e]
        refine (hA j).resolve_right ?_
        intro hj
        have h1 : j ≠ i+1 := by intro e; exact hp i hi (e ▸ hj)
        have h2 : i ≠ j+1 := by intro e; exact hp j hj (e ▸ hi)
        rcases direction i j ⟨Ne.symm e,h1,h2⟩ with k|k
        · exact h ⟨i+1,by rw [k.1,hi],by rw [k.2,hj]⟩
        · exact h ⟨j+1,by rw [k.1,hj],by rw [k.2,hi]⟩
      simp only [hu,sum_ite_eq,mem_univ,if_true]
      norm_num
    · have h0 (i : ZMod 5) : U i = 0 := (hA i).resolve_right (fun hi => he ⟨i,hi⟩)
      simp only [h0,sum_const_zero]
      norm_num

theorem partition {V : Type} [Fintype V]
    (A : V → V → ℝ) (w : V → ℝ) (H : ZMod 5 → V) (η : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1)
    (hcyc : ∀ i, A (H i) (H (i+1)) = 1)
    (hdeg : ∀ i, 2/5-η ≤ ∑ x, w x * A (H i) x) :
    let P := fun (i : ZMod 5) x => A (H (i-1)) x = 1 ∧ A (H (i+1)) x = 1
    (∀ i j x, P i x → P j x → i = j) ∧
    (∀ i j x y, P i x → P j y → A x y = 1 → j = i+1 ∨ i = j+1) ∧
    ((∑ x, if ∃ i, P i x then 0 else w x) ≤ 5*η) ∧
    (∀ i, 1/5-3*η ≤ (∑ x, if P i x then w x else 0) ∧
      (∑ x, if P i x then w x else 0) ≤ 1/5+2*η) := by
  let P := fun (i : ZMod 5) x => A (H (i-1)) x = 1 ∧ A (H (i+1)) x = 1
  have hp (x : V) (i : ZMod 5) (h : A (H i) x = 1) (g : A (H (i+1)) x = 1) : False := by
    simpa [h,g,hcyc i] using ht (H i) (H (i+1)) x
  have hu (x : V) := classify (fun i => A (H i) x) (fun i => hA _ _) (hp x)
  have hit (x : V) (i j : ZMod 5) (hi : P i x) (hj : A (H j) x = 1) :
      j = i-1 ∨ j = i+1 := (hu x).1 i j hi hj
  refine ⟨?_,?_,?_,?_⟩
  · intro i j x hi hj
    exact (show ∀ i j : ZMod 5, (j-1 = i-1 ∨ j-1 = i+1) →
      (j+1 = i-1 ∨ j+1 = i+1) → i = j by decide) i j
      (hit x i (j-1) hi hj.1) (hit x i (j+1) hi hj.2)
  · intro i j x y hi hj hxy
    have sep (a b : ZMod 5) (ha : A (H a) x = 1) (hb : A (H b) y = 1) : a ≠ b := by
      intro h; subst b
      simpa [hs x (H a),ha,hb,hxy] using ht x (H a) y
    exact (show ∀ i j : ZMod 5, i-1 ≠ j-1 → i-1 ≠ j+1 → i+1 ≠ j-1 →
      j = i+1 ∨ i = j+1 by decide) i j (sep _ _ hi.1 hj.1) (sep _ _ hi.1 hj.2) (sep _ _ hi.2 hj.1)
  · have hm (x : V) : (∑ i, w x * A (H i) x) + (if ∃ i, P i x then 0 else w x) ≤ 2*w x := by
      have h := mul_le_mul_of_nonneg_left (hu x).2 (hw x)
      rw [← mul_sum,mul_comm 2]
      simpa only [P,mul_add,mul_ite,mul_zero,mul_one] using h
    have h := sum_le_sum (s := univ) (fun x _ => hm x)
    rw [sum_add_distrib,← mul_sum,hw1,sum_comm] at h
    have hh := sum_le_sum (s := univ) (fun i _ => hdeg i)
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
    norm_num at hh
    linarith only [h,hh]
  · intro i
    have hlo (x : V) : w x * A (H (i-1)) x + w x * A (H i) x + w x * A (H (i+1)) x ≤
        w x + (if P i x then w x else 0) := by
      have h := hp x i
      have g := hp x (i-1)
      rw [sub_add_cancel] at g
      rcases hA (H (i-1)) x with ha|ha <;> rcases hA (H i) x with hb|hb <;>
        rcases hA (H (i+1)) x with hc|hc <;>
        simp [P,ha,hb,hc,hw x] at h g ⊢
    have hhi (x : V) : w x * A (H (i-2)) x + w x * A (H (i+2)) x +
        (if P i x then w x else 0) ≤ w x := by
      have h := hp x (i+2)
      rw [(show ∀ a : ZMod 5, a+2+1 = a-2 by decide) i] at h
      by_cases hx : P i x
      · have hm : A (H (i-2)) x = 0 := (hA _ _).resolve_right (fun he =>
          (show ∀ a : ZMod 5, ¬ (a-2 = a-1 ∨ a-2 = a+1) by decide) i (hit x i (i-2) hx he))
        have hn : A (H (i+2)) x = 0 := (hA _ _).resolve_right (fun he =>
          (show ∀ a : ZMod 5, ¬ (a+2 = a-1 ∨ a+2 = a+1) by decide) i (hit x i (i+2) hx he))
        simp [hx,hm,hn]
      · rcases hA (H (i-2)) x with ha|ha <;> rcases hA (H (i+2)) x with hb|hb <;>
          simp [hx,ha,hb,hw x] at h ⊢
    have hl := sum_le_sum (s := univ) (fun x _ => hlo x)
    have hh := sum_le_sum (s := univ) (fun x _ => hhi x)
    simp only [sum_add_distrib,hw1] at hl hh
    constructor
    · linarith only [hl,hdeg (i-1),hdeg i,hdeg (i+1)]
    · linarith only [hh,hdeg (i-2),hdeg (i+2)]

end Pentagon

namespace Pent

theorem cover (P : ZMod 5 → Prop) (h : ∀ i, P i → ¬ P (i+1)) :
    ∃ i, ∀ j, P j → j = i-1 ∨ j = i+1 := by
  classical
  by_cases hu : ∃ u, P u
  · obtain ⟨u,hu⟩ := hu
    have hu1 := h u hu
    have hu4 : ¬ P (u-1) := fun ht => h _ ht (by simpa using hu)
    by_cases ht : P (u+1+1)
    · refine ⟨u+1,fun j hj => ?_⟩
      exact (show ∀ a b : ZMod 5, b ≠ a+1 → b ≠ a-1 → b ≠ a+1+1+1 →
        b = a+1-1 ∨ b = a+1+1 by decide) u j (fun e => hu1 (e ▸ hj))
          (fun e => hu4 (e ▸ hj)) (fun e => h _ ht (e ▸ hj))
    · refine ⟨u-1,fun j hj => ?_⟩
      exact (show ∀ a b : ZMod 5, b ≠ a+1 → b ≠ a-1 → b ≠ a+1+1 →
        b = a-1-1 ∨ b = a-1+1 by decide) u j (fun e => hu1 (e ▸ hj))
          (fun e => hu4 (e ▸ hj)) (fun e => ht (e ▸ hj))
  · exact ⟨0,fun j hj => (hu ⟨j,hj⟩).elim⟩

theorem unique_centre (i k : ZMod 5)
    (hl : i-1 = k-1 ∨ i-1 = k+1) (hr : i+1 = k-1 ∨ i+1 = k+1) : i = k := by
  revert i k
  decide

theorem shared_leaf (i j : ZMod 5) (h : ¬ (j = i+1 ∨ i = j+1)) :
    ∃ k, (k = i-1 ∨ k = i+1) ∧ (k = j-1 ∨ k = j+1) := by
  revert i j
  decide

end Pent

-- Discard low-degree vertices from the five classes before extending them.
namespace Pent
theorem clean_parts {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ)
    (P : ZMod 5 → V → Prop) [∀ i, DecidablePred (P i)]
    (hw : ∀ v, 0 ≤ w v)
    (he : ∀ i j u v, P i u → P j v → A u v = 1 → j = i+1 ∨ i = j+1)
    (hm : ∀ i, 1/5-3*(1/500) ≤ (∑ v, if P i v then w v else 0) ∧
      (∑ v, if P i v then w v else 0) ≤ 1/5+2*(1/500))
    (ho : (∑ v, if ∃ i, P i v then (0:ℝ) else w v) ≤ 5*(1/500))
    (hb : (∑ v, if (∑ u, w u * A v u) < 2/5-1/500 then w v else 0) ≤ 3/400) :
    ∃ (G : ZMod 5 → V → Prop) (_ : ∀ i, DecidablePred (G i)),
      (∀ i j u v, G i u → G j v → A u v = 1 → j = i+1 ∨ i = j+1) ∧
      (∀ i u, G i u → 2/5-1/500 ≤ ∑ j, w j * A u j) ∧
      (∀ i, 18/100 ≤ (∑ v, if G i v then w v else 0) ∧
        (∑ v, if G i v then w v else 0) ≤ 204/1000) ∧
      (∑ v, if ∃ i, G i v then 0 else w v) ≤ 7/400 := by
  let d (v : V) := ∑ u, w u * A v u
  let G (i : ZMod 5) v := P i v ∧ 2/5-1/500 ≤ d v
  let bad v := if d v < 2/5-1/500 then w v else 0
  have hb0 v : 0 ≤ bad v := by unfold bad; split <;> simp [hw]
  change (∑ v, bad v) ≤ 3/400 at hb
  refine ⟨G,inferInstance,fun _ _ _ _ hi hj => he _ _ _ _ hi.1 hj.1,fun _ _ hi => hi.2,?_,?_⟩
  · intro i
    have lo : (∑ v, if P i v then w v else 0) ≤
        (∑ v, if G i v then w v else 0) + (∑ v, bad v) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      unfold G bad
      by_cases hg : d v < 2/5-1/500
      · simp only [if_pos hg,not_le.mpr hg,and_false,if_false,zero_add]
        split <;> simp [hw]
      simp only [if_neg hg,le_of_not_gt hg,and_true,add_zero,le_refl]
    have hi : (∑ v, if G i v then w v else 0) ≤ ∑ v, if P i v then w v else 0 := by
      refine sum_le_sum fun v _ => ?_
      by_cases hp : P i v
      · rw [if_pos hp]
        split <;> simp [hw]
      simp [G,hp]
    constructor <;> linarith only [lo,hi,hb,(hm i).1,(hm i).2]
  · have h : (∑ v, if ∃ i, G i v then 0 else w v) ≤
        (∑ v, if ∃ i, P i v then 0 else w v) + (∑ v, bad v) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      by_cases hp : ∃ i, P i v
      · rw [if_pos hp,zero_add]
        obtain ⟨i,hi⟩ := hp
        by_cases hg : d v < 2/5-1/500
        · rw [show bad v = w v from if_pos hg]
          split <;> simp [hw]
        rw [if_pos (show ∃ i, G i v from ⟨i,hi,le_of_not_gt hg⟩)]
        exact hb0 v
      rw [if_neg hp]
      split
      · exact add_nonneg (hw v) (hb0 v)
      · exact le_add_of_nonneg_right (hb0 v)
    linarith only [h,ho,hb]
end Pent

namespace Pent
lemma other_three (T : ZMod 5 → ℝ) (i : ZMod 5) :
    (∑ j, if j = i-1 ∨ j = i+1 then 0 else T j) = T i + T (i+2) + T (i-2) := by
  have e (j : ZMod 5) : (if j=i-1 ∨ j=i+1 then 0 else T j) =
      (if j=i then T j else 0) + (if j=i+2 then T j else 0) + (if j=i-2 then T j else 0) := by
    have split5 : ∀ i j : ZMod 5, (j = i-1 ∨ j = i+1) ∧ j ≠ i ∧ j ≠ i+2 ∧ j ≠ i-2 ∨
        ¬ (j = i-1 ∨ j = i+1) ∧
          (j = i ∧ j ≠ i+2 ∧ j ≠ i-2 ∨ j ≠ i ∧ j = i+2 ∧ j ≠ i-2 ∨
            j ≠ i ∧ j ≠ i+2 ∧ j = i-2) := by decide
    rcases split5 i j with ⟨h,h0,h1,h2⟩ | ⟨h,⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩⟩
    · rw [if_pos h,if_neg h0,if_neg h1,if_neg h2,zero_add,zero_add]
    · rw [if_neg h,if_pos h0,if_neg h1,if_neg h2,add_zero,add_zero]
    · rw [if_neg h,if_neg h0,if_pos h1,if_neg h2,zero_add,add_zero]
    · rw [if_neg h,if_neg h0,if_neg h1,if_pos h2,zero_add,zero_add]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem outside_estimate (T d : ZMod 5 → ℝ)
    (hsep : ∀ i, 11/400 < T i → T (i-1) = 0 ∧ T (i+1) = 0)
    (ha : 4/25 ≤ (∑ i,T i) + 7/400)
    (hc : ∀ i, ¬ (103/1000 < T (i-1) ∧ 103/1000 < T (i+1)))
    (hs : ∀ P : ZMod 5 → Prop, ∀ _ : DecidablePred P,
      (∑ i, if P i then d i else 0) ≤ (∑ i, if P i then T i else 0) + 7/400) :
    ∃ i : ZMod 5, 5*(∑ j, if j = i-1 ∨ j = i+1 then 0 else d j) +
      2*min (d (i-1)) (d (i+1)) ≤ 33/100 := by
  classical
  have hex : ∃ j, 11/400 < T j := by
    by_contra! h
    have hl := sum_le_sum (s := univ) fun j _ => h j
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hl
    linarith only [hl,ha]
  obtain ⟨i,hi⟩ := cover (fun i => 11/400 < T i) (fun j hj => by
    rw [(hsep j hj).2]
    norm_num)
  obtain ⟨j,hj⟩ := hex
  have hlr : 11/400 < T (i-1) ∨ 11/400 < T (i+1) := by
    rcases hi j hj with h|h
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (h ▸ hj)
  have hpt (k) : d k ≤ T k + 7/400 := by simpa using hs (fun j => j = k) inferInstance
  have hout : (∑ j, if j = i-1 ∨ j = i+1 then 0 else d j) ≤
      (T i + T (i+2) + T (i-2)) + 7/400 := by
    rw [← other_three]
    simpa only [ite_not] using hs (fun j => ¬ (j=i-1 ∨ j=i+1)) inferInstance
  have hleft : 11/400 < T (i-1) → T i = 0 ∧ T (i-2) = 0 := by
    intro h
    have hh := hsep _ h
    rwa [sub_sub,sub_add_cancel,one_add_one_eq_two,and_comm] at hh
  have hright : 11/400 < T (i+1) → T i = 0 ∧ T (i+2) = 0 := by
    intro h
    have hh := hsep _ h
    rwa [add_sub_cancel_right,add_assoc,one_add_one_eq_two] at hh
  have hrest : T (i-2) ≤ 11/400 ∧ T (i+2) ≤ 11/400 := by
    have he : ∀ i : ZMod 5, ¬ (i-2 = i-1 ∨ i-2 = i+1) ∧ ¬ (i+2 = i-1 ∨ i+2 = i+1) := by decide
    exact ⟨le_of_not_gt (fun h => (he i).1 (hi _ h)),le_of_not_gt (fun h => (he i).2 (hi _ h))⟩
  have hm (k) (hk : k = i-1 ∨ k = i+1) :
      min (d (i-1)) (d (i+1)) ≤ T k + 7/400 := by
    rcases hk with rfl|rfl
    · exact (min_le_left _ _).trans (hpt _)
    · exact (min_le_right _ _).trans (hpt _)
  refine ⟨i,?_⟩
  have ml := hm _ (Or.inl rfl)
  have mr := hm _ (Or.inr rfl)
  by_cases hh : 11/400 < T (i-1) ∧ 11/400 < T (i+1)
  · obtain ⟨h0,hl⟩ := hleft hh.1
    have hr := (hright hh.2).2
    have h := hc i
    push Not at h
    rcases le_or_gt (T (i-1)) (103/1000) with h'|h'
    · linarith only [h0,hl,hr,hout,ml,h']
    · linarith only [h0,hl,hr,hout,mr,h h']
  rcases hlr with h|h
  · obtain ⟨h0,hl⟩ := hleft h
    linarith only [h0,hl,hout,hrest.2,mr,le_of_not_gt (fun hh' => hh ⟨h,hh'⟩)]
  obtain ⟨h0,hr⟩ := hright h
  linarith only [h0,hr,hout,hrest.1,ml,le_of_not_gt (fun hh' => hh ⟨hh',h⟩)]
end Pent

-- All enlarged classes together gain at most the exceptional mass.
namespace Pent
lemma part_compare {V : Type} [Fintype V] (w : V → ℝ)
    (P C : ZMod 5 → V → Prop) [∀ i, DecidablePred (P i)] [∀ i, DecidablePred (C i)]
    (hgood : ∀ i v, P i v → C i v)
    (huniq : ∀ i j v, C i v → C j v → i = j)
    (ho : (∑ v, if ∃ i, P i v then (0:ℝ) else w v) ≤ 7/400)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ w v) :
    (∑ v, f v) ≤ (∑ i, ∑ v, if P i v then f v else 0) + 7/400 ∧
    (∀ s : ZMod 5 → Prop, ∀ _ : DecidablePred s,
      (∑ i, if s i then (∑ v, if C i v then f v else 0) else 0) ≤
        (∑ i, if s i then (∑ v, if P i v then f v else 0) else 0) + 7/400) := by
  classical
  let out (v : V) := if ∃ i, P i v then (0:ℝ) else w v
  change (∑ v, out v) ≤ 7/400 at ho
  constructor
  · refine le_trans ?_ (add_le_add le_rfl ho)
    rw [sum_comm (f := fun i v => if P i v then f v else 0), ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have hn (i) : 0 ≤ if P i v then f v else 0 := ite_nonneg (hf v).1 le_rfl
    by_cases hp : ∃ i, P i v
    · rw [show out v = 0 from if_pos hp,add_zero]
      obtain ⟨i,hi⟩ := hp
      simpa only [if_pos hi] using single_le_sum (f := fun j => if P j v then f v else 0)
        (fun j _ => hn j) (mem_univ i)
    · rw [show out v = w v from if_neg hp]
      exact (hf v).2.trans (le_add_of_nonneg_left (sum_nonneg fun i _ => hn i))
  intro s inst
  have shift (Q : ZMod 5 → V → Prop) [∀ i, DecidablePred (Q i)] :
      (∑ i, if s i then (∑ v, if Q i v then f v else 0) else 0) =
      ∑ v, ∑ i, if s i then (if Q i v then f v else 0) else 0 := by
    rw [sum_comm (f := fun v i => if s i then (if Q i v then f v else 0) else 0)]
    apply sum_congr rfl
    intro i _
    by_cases hi : s i <;> simp [hi]
  rw [shift C,shift P]
  refine le_trans ?_ (add_le_add le_rfl ho)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases hp : ∃ j, P j v
  · rw [show out v = 0 from if_pos hp,add_zero]
    obtain ⟨j,hj⟩ := hp
    apply sum_le_sum
    intro i _
    by_cases hi : C i v
    · have e := huniq i j v hi (hgood j v hj)
      subst i
      simp only [if_pos hi,if_pos hj,le_refl]
    simp only [if_neg hi,ite_self]
    exact ite_nonneg (ite_nonneg (hf v).1 le_rfl) le_rfl
  rw [show out v = w v from if_neg hp]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun i _ => ?_))
  · by_cases hc : ∃ j, C j v
    · obtain ⟨j,hj⟩ := hc
      rw [sum_eq_single j]
      · rw [if_pos hj]
        split
        · exact (hf v).2
        · exact (hf v).1.trans (hf v).2
      · intro i _ hi
        simp [show ¬ C i v from fun h => hi (huniq i j v h hj)]
      · simp
    · have hh (i) : ¬ C i v := fun h => hc ⟨i,h⟩
      simpa [hh] using (hf v).1.trans (hf v).2
  · exact ite_nonneg (ite_nonneg (hf v).1 le_rfl) le_rfl
end Pent

-- Reassign a vertex whenever it has sufficient degree into two nonconsecutive classes.
namespace Pent
set_option maxHeartbeats 800000 in
theorem refine_parts {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ)
    (P : ZMod 5 → V → Prop) [∀ i, DecidablePred (P i)]
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : ∀ v, 0 ≤ w v)
    (he : ∀ i j u v, P i u → P j v → A u v = 1 → j = i+1 ∨ i = j+1)
    (hm : ∀ i, 18/100 ≤ (∑ v, if P i v then w v else 0) ∧
      (∑ v, if P i v then w v else 0) ≤ 204/1000)
    (ho : (∑ v, if ∃ i, P i v then (0:ℝ) else w v) ≤ 7/400)
    (hg : ∀ i x, P i x → 2/5-1/500 ≤ ∑ u, w u * A x u)
    (hdeg : ∀ x, 4/25 ≤ ∑ u, w u * A x u) (hw1 : (∑ i,w i) = 1) :
    ∃ (C : ZMod 5 → V → Prop) (_ : ∀ i, DecidablePred (C i)),
    (∀ i j v, C i v → C j v → i = j) ∧
    (∀ i j u v, C i u → C j v → A u v = 1 → j = i+1 ∨ i = j+1) ∧
    (∀ i, 18/100 ≤ (∑ v, if C i v then w v else 0)) ∧
    (393/400 ≤ ∑ i, ∑ v, if C i v then w v else 0) ∧
    (let d (u : V) (j : ZMod 5) := ∑ v, if C j v then w v * A u v else 0
      ∀ u, (∀ i, ¬ C i u) → ∃ i : ZMod 5,
        5*(∑ j, if j = i-1 ∨ j = i+1 then 0 else d u j) +
        2*min (d u (i-1)) (d u (i+1)) ≤ 33/100) := by
  classical
  let d (x : V) := ∑ u, w u * A x u
  let T (x : V) (i : ZMod 5) := ∑ u, if P i u then w u * A x u else 0
  let D (i : ZMod 5) := ∑ u, if P i u then w u else 0
  let out (v : V) := if ∃ i, P i v then 0 else w v
  have hn (x y : V) : 0 ≤ w y * A x y ∧ w y * A x y ≤ w y := by
    rcases hA x y with h|h <;> simp [h,hw]
  have ho0 v : 0 ≤ out v := by unfold out; split <;> simp [hw]
  have hub (x : V) (i : ZMod 5) : T x i ≤ D i := by
    refine sum_le_sum fun v _ => ?_
    split
    · exact (hn x v).2
    · exact le_rfl
  have hdis (x y : V) (i : ZMod 5) (h : A x y = 1) : T x i + T y i ≤ D i := by
    unfold T D
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hv : P i v
    · simp only [if_pos hv]
      rcases hA x v with h₁|h₁
      · rw [h₁,mul_zero,zero_add]
        exact (hn y v).2
      have t : A y v = 0 := by simpa [h,h₁] using ht x y v
      simp only [h₁,t,mul_one,mul_zero,add_zero,le_refl]
    · simp [hv]
  have hrich (x : V) (i : ZMod 5) (hx : P i x) (hg : 2/5-1/500 ≤ d x) :
      353/2000 ≤ T x (i-1) ∧ 353/2000 ≤ T x (i+1) := by
    have h : d x ≤ T x (i-1) + T x (i+1) + ∑ v, out v := by
      unfold d T
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro v _
      have ht0 (j) : 0 ≤ if P j v then w v * A x v else 0 :=
        ite_nonneg (hn x v).1 le_rfl
      by_cases hp : ∃ j, P j v
      · rcases hA x v with ha|ha
        · exact (show w v * A x v = 0 by rw [ha,mul_zero]).le.trans
            (add_nonneg (add_nonneg (ht0 _) (ht0 _)) (ho0 v))
        obtain ⟨j,hj⟩ := hp
        rcases he i j x v hx hj ha with hj'|hj'
        · rw [if_pos (show P (i+1) v from hj' ▸ hj)]
          linarith only [ht0 (i-1),ho0 v]
        · have ej : j = i-1 := eq_sub_of_add_eq hj'.symm
          rw [if_pos (show P (i-1) v from ej ▸ hj)]
          linarith only [ht0 (i+1),ho0 v]
      · rw [show out v = w v from if_neg hp]
        exact ((hn x v).2).trans (le_add_of_nonneg_left (add_nonneg (ht0 _) (ht0 _)))
    have hl := (hub x (i-1)).trans (hm _).2
    have hr := (hub x (i+1)).trans (hm _).2
    change (∑ v, out v) ≤ 7/400 at ho
    constructor <;> linarith only [h,hg,hl,hr,ho]
  have block (x : V) (i j : ZMod 5) (hi : 11/400 < T x i)
      (hj : i = j-1 ∨ i = j+1) : T x j = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases hy : P j y
    · rcases hA x y with ha|ha
      · simp [ha]
      have he' := (hdis x y i ha).trans (hm i).2
      obtain ⟨hl,hr⟩ := hrich y j hy (hg j y hy)
      exfalso
      rcases hj with rfl|rfl <;> linarith only [hl,hr,he',hi]
    · simp [hy]
  have sep (x : V) (i) (hi : 11/400 < T x i) :
      T x (i-1) = 0 ∧ T x (i+1) = 0 :=
    ⟨block _ _ _ hi (Or.inr (by ring)),block _ _ _ hi (Or.inl (by ring))⟩
  have hsep (x : V) (i : ZMod 5) (h : 11/400 < T x i) : ¬ 11/400 < T x (i+1) := by
    rw [(sep x i h).2]
    norm_num
  let C (i : ZMod 5) (x : V) := 103/1000 < T x (i-1) ∧ 103/1000 < T x (i+1)
  have hgood (i : ZMod 5) x (hp : P i x) : C i x := by
    obtain ⟨hl,hr⟩ := hrich _ _ hp (hg i x hp)
    exact ⟨by linarith only [hl],by linarith only [hr]⟩
  have hside (x : V) (i j) (hx : C i x) (hj : j = i-1 ∨ j = i+1) : 103/1000 < T x j := by
    rcases hj with rfl|rfl
    · exact hx.1
    · exact hx.2
  have huniq (i j : ZMod 5) (v) (hi : C i v) (hj : C j v) : i = j := by
    obtain ⟨k,hk⟩ := cover (fun j => 11/400 < T v j) (hsep v)
    have hc (l : ZMod 5) (hl : C l v) : l = k :=
      unique_centre l k (hk _ (lt_trans (by norm_num) hl.1)) (hk _ (lt_trans (by norm_num) hl.2))
    exact (hc i hi).trans (hc j hj).symm
  have he' (i j) u v (hu : C i u) (hv : C j v) (ha : A u v = 1) : j = i+1 ∨ i = j+1 := by
    by_contra h
    obtain ⟨k,hi,hj⟩ := shared_leaf i j h
    linarith only [hside u i k hu hi,hside v j k hv hj,(hdis u v k ha).trans (hm _).2]
  have hmass (i : ZMod 5) : D i ≤ (∑ v, if C i v then w v else 0) := by
    apply sum_le_sum
    intro v _
    by_cases hp : P i v
    · simp only [if_pos hp,if_pos (hgood i v hp),le_refl]
    rw [if_neg hp]
    exact ite_nonneg (hw v) le_rfl
  refine ⟨C,inferInstance,huniq,he',fun i => (hm i).1.trans (hmass i),?_,?_⟩
  · have h := (part_compare w P C hgood huniq ho w (fun v => ⟨hw v,le_rfl⟩)).1
    rw [hw1] at h
    refine le_trans (b := ∑ i, D i) ?_ (sum_le_sum fun i _ => hmass i)
    unfold D
    linarith only [h]
  · intro _ x hx
    have h := part_compare w P C hgood huniq ho (fun v => w v * A x v) (hn x)
    exact outside_estimate (T x) _ (sep x) ((hdeg x).trans h.1) hx h.2
end Pent

-- The loss at a vertex outside the five classes is charged at most twice
-- to the lighter of its two main neighbour classes.
theorem pentagon_local (d : ZMod 5 → ℝ) (b : ZMod 5 → ZMod 5 → Bool)
    (hb : ∀ k i, b k (i-1) ≠ b k (i+1) → k = i-1 ∨ k = i)
    (hd : ∀ i, 0 ≤ d i) (i : ZMod 5)
    (hlocal : 5*(∑ j, if j = i-1 ∨ j = i+1 then 0 else d j) +
      2*min (d (i-1)) (d (i+1)) ≤ 33/100) :
    ∃ f : ZMod 5 → Bool, (∑ k, ∑ j, if f k = b k j then d j else 0) ≤ 33/100 := by
  let r := min (d (i-1)) (d (i+1))
  let s := ∑ j, if j = i-1 ∨ j = i+1 then 0 else d j
  change 5*s + 2*r ≤ 33/100 at hlocal
  have hr : 0 ≤ r := le_min (hd _) (hd _)
  let e (k : ZMod 5) : ℝ := (if k = i-1 then r else 0) + (if k = i then r else 0)
  have he (k) : 0 ≤ e k := by unfold e; split_ifs <;> positivity
  have aux (u v : ZMod 5)
      (huv : ∀ k, b k u ≠ b k v → k = i-1 ∨ k = i)
      (hu : d u ≤ r) (hv : (∑ j, if j = u ∨ j = v then 0 else d j) ≤ s) :
      ∃ f : ZMod 5 → Bool, (∑ k, ∑ j, if f k = b k j then d j else 0) ≤ 33/100 := by
    let f (k : ZMod 5) := !(b k v)
    have neq (k) : f k ≠ b k v := by unfold f; cases b k v <;> decide
    have hloc (k j) : (if f k = b k j then d j else 0) ≤
        (if j = u ∨ j = v then 0 else d j) + (if j = u then e k else 0) := by
      by_cases hju : j = u
      · subst j
        rw [if_pos (Or.inl rfl), if_pos rfl, zero_add]
        split
        · rename_i h
          have hn : b k u ≠ b k v := fun hh => neq k (h.trans hh)
          refine hu.trans ?_
          rcases huv k hn with g|g
          · unfold e
            rw [if_pos g]
            exact le_add_of_nonneg_right (ite_nonneg hr le_rfl)
          · unfold e
            rw [if_pos g]
            exact le_add_of_nonneg_left (ite_nonneg hr le_rfl)
        · exact he k
      by_cases hjv : j = v
      · subst j
        simp [hju, neq]
      simp only [hju,hjv,or_self,if_false,add_zero]
      split
      · exact le_rfl
      · exact hd j
    have hsum (k) : (∑ j, if f k = b k j then d j else 0) ≤ s + e k := by
      have h := sum_le_sum (s := univ) fun j _ => hloc k j
      rw [sum_add_distrib] at h
      simpa only [sum_ite_eq', mem_univ, if_true] using
        h.trans (add_le_add hv le_rfl)
    refine ⟨f, (sum_le_sum fun k _ => hsum k).trans ?_⟩
    norm_num [e, sum_add_distrib, ZMod.card]
    linarith only [hlocal]
  rcases le_total (d (i-1)) (d (i+1)) with h|h
  · exact aux (i-1) (i+1) (fun k => hb k i) (by unfold r; rw [min_eq_left h]) le_rfl
  · refine aux (i+1) (i-1) (fun k hn => hb k i (Ne.symm hn)) (by unfold r; rw [min_eq_right h]) ?_
    simp only [s,or_comm,le_refl]

-- A linear lower bound for each cut's required outside loss suffices,
-- including when the five class sizes are unequal.
theorem pentagon_scalar (a F X : ZMod 5 → ℝ) (h : ℝ)
    (ha : ∀ i, 18/100 ≤ a i) (ha1 : (∑ i, a i) + h = 1)
    (hh : 0 ≤ h) (hh' : h ≤ 7/400) (hx : ∀ k, 0 ≤ X k)
    (hxs : (∑ k, X k) ≤ 33/100*h)
    (hf : ∀ k, F k ≤ 2*a k*a (k+1) + 2*X k + h^2) :
    ∃ k, F k ≤ 2/25 := by
  by_contra hn
  have strict (k) : 38/100 * (2/5 - a k - a (k+1)) < 2*X k + h^2 := by
    have hbad : 2/25 < F k := lt_of_not_ge fun g => hn ⟨k,g⟩
    rcases le_or_gt (a k + a (k+1)) (2/5) with hsum|hsum
    · have he : 0 ≤ (a k + a (k+1)) - 36/100 := by linarith only [ha k, ha (k+1)]
      linarith only [mul_nonneg (sub_nonneg.mpr hsum) he,
        sq_nonneg (a k - a (k+1)), hbad, hf k]
    · linarith only [hsum, hx k, sq_nonneg h]
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun k _ => strict k)
  have shift : (∑ i, a (i+1)) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight (1 : ZMod 5)) a
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, shift, sum_add_distrib, ← mul_sum] at hs
  norm_num [ZMod.card] at hs
  linarith only [hs, ha1, hh, hxs, mul_le_mul_of_nonneg_left hh' hh]

-- If the only possible monochromatic core edges join k and k+1,
-- split the ordered cost into its core, crossing, and outside terms.
theorem pentagon_parts {V : Type} [Fintype V] (M : V → V → ℝ)
    (w : V → ℝ) (x : ZMod 5 → V → ℝ) (z : V → ℝ) (k : ZMod 5)
    (hs : ∀ i j, M i j = M j i) (hm : ∀ i j, M i j ≤ 1)
    (hx : ∀ i u, 0 ≤ x i u) (hz : ∀ u, 0 ≤ z u)
    (hw : ∀ u, (∑ i, x i u) + z u = w u)
    (he : ∀ i j u v, x i u ≠ 0 → x j v ≠ 0 → M u v ≠ 0 →
      i = k ∧ j = k+1 ∨ i = k+1 ∧ j = k) :
    (∑ u, w u * ∑ v, w v * M u v) ≤
      2 * (∑ u, x k u) * (∑ v, x (k+1) v) +
      2 * (∑ u, z u * ∑ i, ∑ v, x i v * M u v) + (∑ u, z u)^2 := by
  let E (p q : V → ℝ) := ∑ u, p u * ∑ v, q v * M u v
  have es (p q) : E p q = E q p := by
    simp only [E, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [hs v u, mul_left_comm]
  have upper (p q : V → ℝ) (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u) :
      E p q ≤ (∑ u, p u) * (∑ v, q v) := by
    rw [sum_mul]
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (hp u)
    apply sum_le_sum
    intro v _
    exact mul_le_of_le_one_right (hq v) (hm u v)
  let p (u : V) := ∑ i, x i u
  have esplit (q) : E p q = ∑ i, E (x i) q := by
    simp only [E,p,sum_mul]
    rw [sum_comm]
  have esplit' (q) : E q p = ∑ i, E q (x i) := by
    rw [es,esplit]
    exact sum_congr rfl fun i _ => es _ _
  let B := (∑ u, x k u) * (∑ v, x (k+1) v)
  have hb : 0 ≤ B := mul_nonneg (sum_nonneg fun u _ => hx k u)
    (sum_nonneg fun v _ => hx (k+1) v)
  have pair (i j) : E (x i) (x j) ≤
      (if j = k+1 then (if i = k then B else 0) else 0) +
      (if j = k then (if i = k+1 then B else 0) else 0) := by
    have hne : k+1 ≠ k := (show ∀ m : ZMod 5, m+1 ≠ m by decide) k
    by_cases h : i = k ∧ j = k+1 ∨ i = k+1 ∧ j = k
    · rcases h with ⟨hi,hj⟩|⟨hi,hj⟩ <;> subst i <;> subst j
      · simpa [hne,B] using upper _ _ (hx k) (hx (k+1))
      · rw [es]
        simpa [Ne.symm hne,B] using upper _ _ (hx k) (hx (k+1))
    have hzero : E (x i) (x j) = 0 := by
      simp only [E,mul_sum]
      apply sum_eq_zero
      intro u _
      apply sum_eq_zero
      intro v _
      by_cases hu : x i u = 0
      · simp [hu]
      by_cases hv : x j v = 0
      · simp [hv]
      have hM : M u v = 0 := by
        by_contra hn
        exact h (he i j u v hu hv hn)
      simp [hM]
    rw [hzero]
    apply add_nonneg <;> split_ifs <;> first | exact le_rfl | exact hb
  have core : E p p ≤ 2*B := by
    rw [esplit]
    simp_rw [esplit']
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
    simpa [sum_add_distrib, two_mul] using h
  have cross : (∑ u, z u * ∑ i, ∑ v, x i v * M u v) = E z p := by
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    simp only [p,sum_mul]
  have total : E w w = E p p + E p z + E z p + E z z := by
    have hfun : w = p + z := funext fun u => (hw u).symm
    rw [hfun]
    simp only [E,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  change E w w ≤ _
  rw [total,es p z,cross]
  have outside := upper z z hz hz
  unfold B at core
  linarith only [core, outside]

theorem pentagon_cut {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ)
    (C : ZMod 5 → V → Prop) [∀ i, DecidablePred (C i)]
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1) (hs : ∀ u v, A u v = A v u)
    (hw : ∀ v, 0 ≤ w v) (hw1 : (∑ v, w v) = 1)
    (hd : ∀ i j v, C i v → C j v → i = j)
    (he : ∀ i j u v, C i u → C j v → A u v = 1 → j = i+1 ∨ i = j+1)
    (hm : ∀ i, 18/100 ≤ (∑ v, if C i v then w v else 0))
    (hh : 393/400 ≤ ∑ i, ∑ v, if C i v then w v else 0)
    (ho : let d (u : V) (j : ZMod 5) := ∑ v, if C j v then w v * A u v else 0
      ∀ u, (∀ i, ¬ C i u) → ∃ i : ZMod 5,
        5*(∑ j, if j = i-1 ∨ j = i+1 then 0 else d u j) +
        2*min (d u (i-1)) (d u (i+1)) ≤ 33/100) :
    ∃ c : V → Bool, (∑ u, w u * ∑ v, w v * (if c u = c v then A u v else 0)) ≤ 2/25 := by
  let b (k i : ZMod 5) := decide (i = k ∨ i = k+1 ∨ i = k+3)
  have hb (k i) : b k i = b k (i+1) → k = i := by
    revert k i
    unfold b
    decide
  have hb' (k i) : b k (i-1) ≠ b k (i+1) → k = i-1 ∨ k = i := by
    revert k i
    unfold b
    decide
  let d (u : V) (j : ZMod 5) := ∑ v, if C j v then w v * A u v else 0
  have hn (u v) : 0 ≤ A u v := by rcases hA u v with h|h <;> simp [h]
  have hnon (u j) : 0 ≤ d u j := by
    apply sum_nonneg
    intro v _
    split
    · exact mul_nonneg (hw v) (hn u v)
    · exact le_rfl
  have color (u) : ∃ f : ZMod 5 → Bool, (∀ i, C i u → ∀ k, f k = b k i) ∧
      ((∀ i, ¬ C i u) → (∑ k, ∑ j, if f k = b k j then d u j else 0) ≤ 33/100) := by
    by_cases hu : ∃ i, C i u
    · obtain ⟨i,hi⟩ := hu
      exact ⟨fun k => b k i,fun j hj k => congrArg (b k) (hd i j u hi hj),
        fun h => False.elim (h i hi)⟩
    · have h : ∀ i, ¬ C i u := fun i hi => hu ⟨i,hi⟩
      obtain ⟨i,h₁⟩ := ho u h
      obtain ⟨f,hf⟩ := pentagon_local (d u) b hb' (hnon u) i h₁
      exact ⟨f,fun i hi => False.elim (h i hi),fun _ => hf⟩
  let c (k : ZMod 5) (u : V) := (color u).choose k
  have hc (k i u) (hi : C i u) : c k u = b k i := (color u).choose_spec.1 i hi k
  let x (i : ZMod 5) (u : V) := if C i u then w u else 0
  let z (u : V) := if ∀ i, ¬ C i u then w u else 0
  have hx (i u) : 0 ≤ x i u := by unfold x; split <;> first | exact hw u | exact le_rfl
  have hz (u) : 0 ≤ z u := by unfold z; split <;> first | exact hw u | exact le_rfl
  have hwz (u) : (∑ i, x i u) + z u = w u := by
    by_cases hu : ∃ i, C i u
    · obtain ⟨i,hi⟩ := hu
      have hno : ¬ ∀ j, ¬ C j u := fun h => h i hi
      rw [sum_eq_single i]
      · simp [x,z,hi,hno]
      · intro j _ hj
        have h : ¬ C j u := fun h' => hj (hd j i u h' hi)
        simp [x,h]
      · simp
    · have h : ∀ i, ¬ C i u := fun i hi => hu ⟨i,hi⟩
      simp [x,z,h]
  let M (k : ZMod 5) (u v : V) := if c k u = c k v then A u v else 0
  have hms (k u v) : M k u v = M k v u := by
    simp only [M,hs u v,eq_comm (a := c k u)]
  have hmn (k u v) : 0 ≤ M k u v := by unfold M; split <;> first | exact hn u v | exact le_rfl
  have hmu (k u v) : M k u v ≤ 1 := by
    unfold M
    rcases hA u v with h|h <;> split <;> simp [h]
  have hmain (k i j u v) (hu : x i u ≠ 0) (hv : x j v ≠ 0) (h : M k u v ≠ 0) :
      i = k ∧ j = k+1 ∨ i = k+1 ∧ j = k := by
    have hi : C i u := by by_contra g; exact hu (if_neg g)
    have hj : C j v := by by_contra g; exact hv (if_neg g)
    have ha : A u v = 1 := (hA u v).resolve_left (fun g => h (by simp [M,g]))
    have heq : b k i = b k j := by
      by_contra g
      exact h (by simp [M,hc k i u hi,hc k j v hj,g])
    rcases he i j u v hi hj ha with g|g
    · subst j
      have hk := hb k i heq
      exact Or.inl ⟨hk.symm,by rw [hk]⟩
    · subst i
      have hk := hb k j heq.symm
      exact Or.inr ⟨by rw [hk],hk.symm⟩
  have hlocal (k u j) : (∑ v, x j v * M k u v) =
      if c k u = b k j then d u j else 0 := by
    by_cases h : c k u = b k j
    · rw [if_pos h]
      apply sum_congr rfl
      intro v _
      by_cases hv : C j v
      · simp [x,M,hv,hc k j v hv,h]
      · simp [x,hv]
    · rw [if_neg h]
      apply sum_eq_zero
      intro v _
      by_cases hv : C j v
      · simp [M,hc k j v hv,h]
      · simp [x,hv]
  let X (k : ZMod 5) := ∑ u, z u * ∑ i, ∑ v, x i v * M k u v
  have hx0 (k) : 0 ≤ X k := sum_nonneg fun u _ => mul_nonneg (hz u)
    (sum_nonneg fun i _ => sum_nonneg fun v _ => mul_nonneg (hx i v) (hmn k u v))
  have hxs : (∑ k, X k) ≤ 33/100 * (∑ u, z u) := by
    unfold X
    rw [sum_comm,mul_comm (33/100 : ℝ),sum_mul]
    apply sum_le_sum
    intro u _
    by_cases hu : ∀ i, ¬ C i u
    · rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hz u)
      simp_rw [hlocal]
      exact (color u).choose_spec.2 hu
    · simp [z,hu]
  have htotal : (∑ i, ∑ u, x i u) + (∑ u, z u) = 1 := by
    rw [sum_comm, ← sum_add_distrib]
    simp only [hwz,hw1]
  have hout : (∑ u, z u) ≤ 7/400 := by
    change 393/400 ≤ ∑ i, ∑ u, x i u at hh
    linarith only [htotal,hh]
  have ha (i) : 18/100 ≤ ∑ u, x i u := hm i
  obtain ⟨k,hk⟩ := pentagon_scalar (fun i => ∑ u, x i u)
    (fun k => ∑ u, w u * ∑ v, w v * M k u v) X (∑ u, z u) ha htotal
    (sum_nonneg fun u _ => hz u) hout hx0 hxs
    (fun k => pentagon_parts (M k) w x z k (hms k) (hmu k) hx hz hwz (hmain k))
  exact ⟨c k,hk⟩

-- A strict uniform density gap allows a fixed precision in each of the two tests.
theorem density_gap {V : Type} [Fintype V] (A : V → V → ℝ) (w : V → ℝ) (b : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : w ∈ stdSimplex ℝ V) (hb : 2 / 25 < b)
    (hlo : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (hdegAll : ∀ i, 2*b ≤ ∑ j, w j * A i j) :
    (∑ i, w i * ∑ j, w j * A i j) < 2/5 - 1/10^7 := by
  by_contra! hp
  let d (x : V) := ∑ i, w i * A x i
  have hmom := edge_moment A w b hA hs ht hw hlo
  have hbad := Pent.few_bad w d hw.1 hw.2 hp ((add_le_add_left hb.le _).trans hmom)
  let g x := 2/5-1/500 ≤ d x
  have hg : (∑ i, if g i then 0 else w i) ≤ 3/400 := by
    simpa only [g,← not_lt,ite_not] using hbad
  obtain ⟨H,hcyc,hdeg⟩ := Pent.choose_cycle A w b hA hs ht hw hb hlo g (fun _ hi => hi) hg
  obtain ⟨_,he,ho,hm⟩ :=
    Pentagon.partition A w H (1/500) hA hs ht hw.1 hw.2 hcyc hdeg
  let P (i : ZMod 5) x := A (H (i-1)) x = 1 ∧ A (H (i+1)) x = 1
  obtain ⟨G,iG,hedge,hgood,hmass,hout⟩ := Pent.clean_parts A w P hw.1 he hm ho hbad
  obtain ⟨C,inst,hd,he',hm',hh,ho'⟩ :=
    Pent.refine_parts A w G hA ht hw.1 hedge hmass hout hgood
      (fun i => by linarith only [hb,hdegAll i]) hw.2
  obtain ⟨c,hc⟩ := pentagon_cut A w C hA hs hw.1 hw.2 hd he' hm' hh ho'
  exact hb.not_ge ((hlo c).trans hc)

-- Use a supremum over finite graphs. No finite graph is assumed to attain that supremum.
theorem boundary_bound
    (step : ∀ B : ℝ, 2/25 < B → B ≤ 1 →
      (∀ (U : Type) [Fintype U] (D : U → U → ℝ) (z : U → ℝ),
        (∀ i j, D i j = 0 ∨ D i j = 1) → (∀ i j, D i j = D j i) →
        (∀ i j k, D i j * D j k * D i k = 0) → (∀ i, 0 ≤ z i) →
        ∃ c : U → Bool, (∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
          ≤ B * (∑ i, z i)^2) →
      ∃ l : ℝ, l < B ∧ ∀ (V : Type) [Fintype V] (A : V → V → ℝ) (z : V → ℝ) (a : ℝ),
        (∀ i j, A i j = 0 ∨ A i j = 1) → (∀ i j, A i j = A j i) →
        (∀ i j k, A i j * A j k * A i k = 0) → z ∈ stdSimplex ℝ V → l < a →
        (∀ c : V → Bool, a ≤ ∑ i, z i * ∑ j, z j * (if c i = c j then A i j else 0)) → False) :
    ∀ (V : Type) [Fintype V] (A : V → V → ℝ) (w : V → ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1) → (∀ i j, A i j = A j i) →
      (∀ i j k, A i j * A j k * A i k = 0) → (∀ i, 0 ≤ w i) →
      ∃ c : V → Bool, (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
        ≤ 2/25 * (∑ i, w i)^2 := by
  classical
  let S : Set ℝ := {a | ∃ (V : Type) (_ : Fintype V) (A : V → V → ℝ) (w : V → ℝ),
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i j, A i j = A j i) ∧
    (∀ i j k, A i j * A j k * A i k = 0) ∧ w ∈ stdSimplex ℝ V ∧
    ∀ c : V → Bool, a ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)}
  have hne : S.Nonempty := by
    refine ⟨0,Unit,inferInstance,fun _ _ => 0,fun _ => 1,?_,?_,?_,⟨?_,?_⟩,?_⟩ <;> simp
  have top : ∀ a ∈ S, a ≤ 1 := by
    rintro a ⟨V,inst,A,w,hA,_,_,hw,hl⟩
    have hd (i : V) : (∑ j, w j * A i j) ≤ 1 := calc
      _ ≤ ∑ j, w j := sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hw.1 j) (by rcases hA i j with h | h <;> simp [h])
      _ = 1 := hw.2
    have h := hl (fun _ => true)
    simp only [if_true] at h
    exact h.trans ((sum_le_sum fun i _ => mul_le_of_le_one_right (hw.1 i) (hd i)).trans hw.2.le)
  let B := sSup S
  have hall (U : Type) [Fintype U] (D : U → U → ℝ) (z : U → ℝ)
      (hD : ∀ i j, D i j = 0 ∨ D i j = 1) (hs : ∀ i j, D i j = D j i)
      (ht : ∀ i j k, D i j * D j k * D i k = 0) (hz : ∀ i, 0 ≤ z i) :
      ∃ c : U → Bool, (∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
        ≤ B * (∑ i, z i)^2 := by
    refine scale_cut (fun (c : U → Bool) i j => if c i = c j then D i j else 0) B ?_ z hz
    intro p hp
    let f := fun c : U → Bool => ∑ i, p i * ∑ j, p j * (if c i = c j then D i j else 0)
    obtain ⟨c,_,hc⟩ := univ.exists_min_image f univ_nonempty
    have hcS : f c ∈ S := ⟨U,inferInstance,D,p,hD,hs,ht,hp,fun d => hc d (mem_univ d)⟩
    exact ⟨c,le_csSup (show BddAbove S from ⟨1,fun _ h => top _ h⟩) hcS⟩
  have hb : B ≤ 2/25 := by
    by_contra! h
    obtain ⟨l,hl,hstep⟩ := step B h (csSup_le hne top) hall
    obtain ⟨a,⟨V,inst,A,z,hA,hs,ht,hz,ha⟩,hla⟩ := exists_lt_of_lt_csSup hne hl
    exact hstep V A z a hA hs ht hz hla ha
  intro V inst A w hA hs ht hw
  obtain ⟨c,hc⟩ := hall V A w hA hs ht hw
  exact ⟨c,hc.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩

-- Adjoin one vertex per independent set. These vertices have no edges to one another.
theorem extension_test {V I : Type} [Fintype V] [Fintype I]
    (A : V → V → ℝ) (w : V → ℝ) (s : I → V → Bool) (p : I → ℝ) (t B : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hi : ∀ u i j, s u i = true → s u j = true → A i j = 0)
    (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1) (ht0 : 0 < t)
    (hB : ∀ (D : (V ⊕ I) → (V ⊕ I) → ℝ) (z : (V ⊕ I) → ℝ),
      (∀ i j, D i j = 0 ∨ D i j = 1) → (∀ i j, D i j = D j i) →
      (∀ i j k, D i j * D j k * D i k = 0) → (∀ i, 0 ≤ z i) →
      ∃ c : (V ⊕ I) → Bool, (∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
        ≤ B * (∑ i, z i)^2) :
    ∃ c : V → Bool, (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
      + 2*t*(∑ u, p u * min (∑ i, if s u i = true ∧ c i = true then w i else 0)
          (∑ i, if s u i = true ∧ c i = false then w i else 0)) ≤ B * (1+t)^2 := by
  let e (u : I) (i : V) : ℝ := if s u i = true then 1 else 0
  let D : V ⊕ I → V ⊕ I → ℝ :=
    Sum.elim (fun i => Sum.elim (A i) (fun u => e u i))
      (fun u => Sum.elim (e u) (fun _ => 0))
  let z : V ⊕ I → ℝ := Sum.elim w (fun u => t * p u)
  have he (u i) : e u i = 0 ∨ e u i = 1 := by
    unfold e
    split <;> simp
  have hind (u i j) : A i j * e u i * e u j = 0 := by
    by_cases h₁ : s u i = true
    · by_cases h₂ : s u j = true
      · rw [hi u i j h₁ h₂, zero_mul, zero_mul]
      · simp [e, h₂]
    · simp [e, h₁]
  have hD : ∀ i j, D i j = 0 ∨ D i j = 1 := by
    rintro (i|u) (j|v)
    · exact hA i j
    · exact he v i
    · exact he u j
    · exact Or.inl rfl
  have hsym : ∀ i j, D i j = D j i := by
    rintro (i|u) (j|v)
    · exact hs i j
    all_goals rfl
  have htri : ∀ i j k, D i j * D j k * D i k = 0 := by
    rintro (i|u) (j|v) (k|l) <;> simp only [D, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero]
    · exact ht i j k
    · rw [mul_right_comm, hind]
    · rw [mul_comm, ← mul_assoc, hind]
    · rw [mul_comm (e u j), hind]
  have hz : ∀ i, 0 ≤ z i := by
    rintro (i|u)
    · exact hw i
    · exact mul_nonneg ht0.le (hp u)
  have hz1 : (∑ i, z i) = 1 + t := by
    simp only [Fintype.sum_sum_type, z, Sum.elim_inl, Sum.elim_inr, ← mul_sum, hw1, hp1, mul_one]
  obtain ⟨x,hx⟩ := hB D z hD hsym htri hz
  let c (i : V) := x (.inl i)
  let b (u : I) := x (.inr u)
  let cross (u : I) (i : V) := if c i = b u then e u i else 0
  have hflip (u : I) (i : V) : x (.inr u) = x (.inl i) ↔ x (.inl i) = x (.inr u) := eq_comm
  have hcross : (∑ i, w i * ∑ u, t * p u * cross u i) =
      ∑ u, t * p u * ∑ i, w i * cross u i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hweight : (∑ u, t * p u * ∑ i, w i * cross u i) =
      t * ∑ u, p u * ∑ i, w i * cross u i := by
    rw [mul_sum]
    simp_rw [mul_assoc t]
  have htotal : (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
      + 2*t*(∑ u, p u * ∑ i, w i * cross u i) ≤ B * (1+t)^2 := by
    rw [hz1] at hx
    simp only [Fintype.sum_sum_type, z, D, Sum.elim_inl, Sum.elim_inr, hflip, ite_self,
      mul_zero, sum_const_zero, add_zero, mul_add, sum_add_distrib] at hx
    change (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
      + (∑ u, t * p u * ∑ i, w i * cross u i)
      + (∑ i, w i * ∑ u, t * p u * cross u i) ≤ _ at hx
    rw [hcross, hweight, add_assoc, ← two_mul, ← mul_assoc] at hx
    exact hx
  have hm (u : I) : min (∑ i, if s u i = true ∧ c i = true then w i else 0)
      (∑ i, if s u i = true ∧ c i = false then w i else 0) ≤ ∑ i, w i * cross u i := by
    have hsum : (∑ i, if s u i = true ∧ c i = b u then w i else 0) =
        ∑ i, w i * cross u i := by
      apply sum_congr rfl
      intro i _
      by_cases h : c i = b u <;> simp [cross, e, h, mul_ite]
    rw [← hsum]
    cases b u
    · exact min_le_right _ _
    · exact min_le_left _ _
  exact ⟨c, (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hm u) (hp u))
    (mul_nonneg zero_le_two ht0.le))).trans htotal⟩

theorem minority_lipschitz {V : Type} [Fintype V] (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c f s : V → Bool) :
    min (∑ i, if s i = true ∧ f i = true then w i else 0)
        (∑ i, if s i = true ∧ f i = false then w i else 0) ≤
    min (∑ i, if s i = true ∧ c i = true then w i else 0)
        (∑ i, if s i = true ∧ c i = false then w i else 0) +
      ∑ i, if c i = f i then 0 else w i := by
  have h (u : Bool) : (∑ i, if s i = true ∧ f i = u then w i else 0) ≤
      (∑ i, if s i = true ∧ c i = u then w i else 0) +
        ∑ i, if c i = f i then 0 else w i := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : c i = f i
    · simp [hi]
    · rw [if_neg hi]
      exact le_add_of_nonneg_of_le (ite_nonneg (hw i) le_rfl)
        (by split; exact le_rfl; exact hw i)
  rw [← min_add_add_right]
  exact le_min (le_trans (min_le_left _ _) (h true)) (le_trans (min_le_right _ _) (h false))

-- Uniform sampling for the smaller side of each set, via sign contraction on a finite cube.
namespace UniformCut
open Finset

variable {D C : Type} [Fintype D] [DecidableEq D]

-- Pair each sign vector with its reflection at one coordinate.
lemma pair_sum (j : D) (A B : (D → Bool) → ℝ)
    (h : ∀ r s, s j = !(r j) → (∀ i, i ≠ j → s i = r i) →
      A r + A s ≤ B r + B s) :
    (∑ r, A r) ≤ ∑ r, B r := by
  let flip (r : D → Bool) i := if i = j then !(r i) else r i
  have hi : Function.Involutive flip := by
    intro r
    funext i
    by_cases hij : i = j <;> simp [flip, hij]
  have he := sum_le_sum (s := univ) fun r _ =>
    h r (flip r) (by simp [flip]) (fun i hij => by simp [flip, hij])
  rw [sum_add_distrib, sum_add_distrib, hi.bijective.sum_comp A, hi.bijective.sum_comp B] at he
  linarith only [he]

-- A contraction at the reflected coordinate can only decrease the optimal signed sum.
lemma contract_coordinate [Fintype C] [Nonempty C] (e : Bool → ℝ)
    (hn : ∀ b, e (!b) = -e b) (j : D) (f g : D → C → ℝ)
    (hrest : ∀ i, i ≠ j → f i = g i)
    (hlip : ∀ a b, |f j a - f j b| ≤ |g j a - g j b|)
    (c : (D → Bool) → C) :
    ∃ d : (D → Bool) → C, (∑ r, ∑ i, e (r i) * f i (c r)) ≤
      ∑ r, ∑ i, e (r i) * g i (d r) := by
  let F (r : D → Bool) a := ∑ i, e (r i) * f i a
  let G (r : D → Bool) a := ∑ i, e (r i) * g i a
  have hm (r : D → Bool) : ∃ b, ∀ a, G r a ≤ G r b := by
    obtain ⟨b, _, hb⟩ := exists_max_image univ (G r) univ_nonempty
    exact ⟨b, fun a => hb a (mem_univ a)⟩
  choose d hd using hm
  have hfg (r : D → Bool) a : F r a - G r a = e (r j) * (f j a - g j a) := by
    unfold F G
    rw [← sum_sub_distrib, sum_eq_single j]
    · ring
    · intro i _ hij
      rw [hrest i hij, sub_self]
    · simp
  refine ⟨d, pair_sum j (fun r => F r (c r)) (fun r => G r (d r)) ?_⟩
  intro r s hj hs
  have hgs (a : C) : G r a - G s a = 2 * e (r j) * g j a := by
    unfold G
    rw [← sum_sub_distrib, sum_eq_single j]
    · rw [hj, hn]
      ring
    · intro i _ hij
      rw [hs i hij, sub_self]
    · simp
  have h1 := hfg r (c r)
  have h2 := hfg s (c s)
  rw [hj, hn] at h2
  have hl : |e (r j) * (f j (c r) - f j (c s))| ≤
      |e (r j) * (g j (c r) - g j (c s))| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hlip _ _) (abs_nonneg _)
  have hup := (le_abs_self _).trans hl
  rcases le_total 0 (e (r j) * (g j (c r) - g j (c s))) with he | he
  · rw [abs_of_nonneg he] at hup
    linarith only [h1, h2, hup, hd r (c r), hd s (c s)]
  · rw [abs_of_nonpos he] at hup
    linarith only [h1, h2, hup, hd r (c s), hd s (c r), hgs (c r), hgs (c s)]

lemma contract [Fintype C] [Nonempty C] (e : Bool → ℝ) (hn : ∀ b, e (!b) = -e b)
    (f g : D → C → ℝ) (hlip : ∀ i a b, |f i a - f i b| ≤ |g i a - g i b|)
    (c : (D → Bool) → C) :
    ∃ d : (D → Bool) → C, (∑ r, ∑ i, e (r i) * f i (c r)) ≤
      ∑ r, ∑ i, e (r i) * g i (d r) := by
  suffices ∀ (S : Finset D) (u : D → C → ℝ), (∀ i, i ∉ S → u i = g i) →
      (∀ i a b, |u i a - u i b| ≤ |g i a - g i b|) →
      ∀ z : (D → Bool) → C, ∃ d : (D → Bool) → C,
        (∑ r, ∑ i, e (r i) * u i (z r)) ≤ ∑ r, ∑ i, e (r i) * g i (d r) by
    exact this univ f (by simp) hlip c
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u he _ z
    have hu : u = g := funext fun i => he i (by simp)
    exact ⟨z, by rw [hu]⟩
  | @insert j S hj ih =>
    intro u he h z
    let v i := if i = j then g i else u i
    obtain ⟨y, hy⟩ := contract_coordinate e hn j u v
      (fun i hij => by simp [v, hij]) (by simpa [v] using h j) z
    have hv (i : D) (hi : i ∉ S) : v i = g i := by
      by_cases hij : i = j
      · simp [v, hij]
      · simp [v, hij, he i (by simp [hi, hij])]
    have hk (i : D) (a b : C) : |v i a - v i b| ≤ |g i a - g i b| := by
      by_cases hij : i = j
      · simp [v, hij]
      · simpa [v, hij] using h i a b
    obtain ⟨d, hd⟩ := ih v hv hk y
    exact ⟨d, hy.trans hd⟩

-- Pairing signs cancels all off-diagonal terms of the second moment.
lemma sign_bound (k : ℕ) (t : ℝ) (ht : 0 < t) (hk : 1 ≤ (k : ℝ) * t^2)
    (e : Bool → ℝ) (hn : ∀ b, e (!b) = -e b) (he : ∀ b, (e b)^2 = 1)
    (a : Fin k → ℝ) (ha : ∀ i, (a i)^2 ≤ 1) (c : (Fin k → Bool) → Bool) :
    (∑ r, (∑ i, e (r i) * a i) * e (c r)) ≤ ∑ _ : Fin k → Bool, (k : ℝ) * t := by
  let X (r : Fin k → Bool) := ∑ i, e (r i) * a i
  have hdiag (j : Fin k) : (∑ r, e (r j) * a j * X r) ≤ ∑ _ : Fin k → Bool, (1 : ℝ) := by
    apply pair_sum j
    intro r s hj hs
    have hx : X r - X s = 2 * e (r j) * a j := by
      unfold X
      rw [← sum_sub_distrib, sum_eq_single j]
      · rw [hj, hn]
        ring
      · intro i _ hij
        rw [hs i hij, sub_self]
      · simp
    rw [hj, hn]
    calc
      _ = e (r j) * a j * (X r - X s) := by ring
      _ = 2 * (e (r j))^2 * (a j)^2 := by rw [hx]; ring
      _ ≤ _ := by rw [he]; linarith only [ha j]
  have hsq : (∑ r, (X r)^2) ≤ ∑ _ : Fin k → Bool, (k : ℝ) := by
    have h := sum_le_sum (s := univ) fun j _ => hdiag j
    rw [sum_comm, sum_comm (f := fun (_ : Fin k) (_ : Fin k → Bool) => (1 : ℝ))] at h
    simpa only [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq, X] using h
  apply (mul_le_mul_iff_right₀ (show 0 < 2*t by linarith)).mp
  have hpt (r : Fin k → Bool) : 2*t*(X r * e (c r)) ≤ t^2*(X r)^2 + 1 := by
    linarith only [sq_nonneg (t*X r - e (c r)), he (c r)]
  have h := sum_le_sum (s := univ) fun r _ => hpt r
  have hl := sum_le_sum (s := univ) fun _ : Fin k → Bool => fun _ => hk
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  change 2*t*(∑ r, X r * e (c r)) ≤ _
  simp only [sum_const, nsmul_eq_mul] at h hsq hl ⊢
  linarith only [h, hl, mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

-- Compare two independent samples and exchange their entries along a sign vector.
lemma exchange_average (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1)
    (L : (D → I) → I → ℝ) (B : ℝ)
    (h : ∀ x y : D → I, (∑ r : D → Bool, ∑ i,
        (if r i then (1 : ℝ) else -1) *
          (L (fun j => if r j then x j else y j) (y i) -
           L (fun j => if r j then x j else y j) (x i))) ≤ ∑ _ : D → Bool, B) :
    ∃ x : D → I, (∑ i, ((∑ u, p u * L x u) - L x (x i))) ≤ B := by
  let P (x : D → I) := ∏ i, p (x i)
  have hP (x : D → I) : 0 ≤ P x := prod_nonneg fun i _ => hp (x i)
  have hP1 : (∑ x, P x) = 1 := by
    simpa only [hp1, prod_const_one] using
      (Fintype.prod_sum (κ := fun _ : D => I) (fun _ i => p i)).symm
  have hE (j : D) (v : I → ℝ) : (∑ x, P x * v (x j)) = ∑ u, p u * v u := by
    calc
      _ = ∑ x : D → I, ∏ i, p (x i) * (if j = i then v (x i) else 1) := by
        simp only [P, prod_mul_distrib, Fintype.prod_ite_eq]
      _ = ∏ i, ∑ u, p u * (if j = i then v u else 1) :=
        (Fintype.prod_sum (κ := fun _ : D => I)
          (fun i u => p u * (if j = i then v u else 1))).symm
      _ = ∏ i : D, if j = i then (∑ u, p u * v u) else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi : j = i <;> simp [hi, hp1]
      _ = _ := by simp
  let T := (D → I) × (D → I)
  let R (z : T) := P z.1 * P z.2
  let Q (z : T) := ∑ i, (L z.1 (z.2 i) - L z.1 (z.1 i))
  let swap (r : D → Bool) (z : T) : T :=
    (fun i => if r i then z.1 i else z.2 i, fun i => if r i then z.2 i else z.1 i)
  have hs (r : D → Bool) : Function.Involutive (swap r) := by
    intro z
    apply Prod.ext <;> funext i <;> cases hi : r i <;> simp [swap, hi]
  have hR (r : D → Bool) (z : T) : R (swap r z) = R z := by
    simp only [R, P, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases hi : r i <;> simp [swap, hi, mul_comm]
  have hrew (r : D → Bool) : (∑ z, R z * Q (swap r z)) = ∑ z, R z * Q z := by
    exact Fintype.sum_bijective (swap r) (hs r).bijective _ _
      (fun z => by rw [hR])
  have hpair (z : T) : (∑ r, Q (swap r z)) ≤ ∑ _ : D → Bool, B := by
    refine le_trans ?_ (h z.1 z.2)
    apply sum_le_sum
    intro r _
    apply sum_le_sum
    intro i _
    cases hi : r i <;> simp [swap, hi]
  have hsum := sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (hpair z)
    (show 0 ≤ R z from mul_nonneg (hP _) (hP _))
  simp only [mul_sum] at hsum
  rw [sum_comm, sum_comm (f := fun z (_ : D → Bool) => R z * B)] at hsum
  simp_rw [hrew] at hsum
  obtain ⟨_, _, hav⟩ := exists_le_of_sum_le univ_nonempty hsum
  have htest : (∑ x, P x * ∑ y, P y * Q (x,y)) ≤ ∑ x, P x * B := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hav
    simpa only [R, mul_assoc, ← mul_sum, ← sum_mul, hP1, one_mul] using hav
  by_contra! hbad
  have hgt (x : D → I) : B < ∑ y, P y * Q (x,y) := by
    simp only [Q, mul_sum, mul_sub, sum_sub_distrib]
    rw [sum_comm, sum_comm (f := fun y i => P y * L x (x i))]
    simp only [hE, ← sum_mul, hP1, one_mul]
    simpa only [sum_sub_distrib] using hbad x
  have hpos : ∃ x, 0 < P x := by
    by_contra! hno
    have hz := sum_nonpos (s := univ) fun x _ => hno x
    linarith only [hz, hP1]
  obtain ⟨x, hx⟩ := hpos
  exact htest.not_gt (sum_lt_sum
    (fun y _ => mul_le_mul_of_nonneg_left (hgt y).le (hP y))
    ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hgt x) hx⟩)

-- Reduce a signed sum over cuts to one scalar estimate per vertex.
lemma linear_sign_sum (k : ℕ) (t : ℝ) (ht : 0 < t) (hk : 1 ≤ (k : ℝ) * t^2)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (e : Bool → ℝ) (hn : ∀ b, e (!b) = -e b) (he : ∀ b, (e b)^2 = 1)
    (a : Fin k → V → ℝ) (ha : ∀ i v, (a i v)^2 ≤ 1)
    (Z : Fin k → (V → Bool) → ℝ)
    (hZ : ∀ i c, Z i c = ∑ v, w v * (a i v * e (c v)))
    (f : Fin k → (V → Bool) → ℝ)
    (hf : ∀ i c d, |f i c - f i d| ≤ |Z i c - Z i d|)
    (c : (Fin k → Bool) → V → Bool) :
    (∑ r, ∑ i, e (r i) * f i (c r)) ≤ ∑ _ : Fin k → Bool, (k : ℝ)*t := by
  obtain ⟨d, hd⟩ := contract e hn f Z hf c
  refine hd.trans ?_
  have hlin (r : Fin k → Bool) : (∑ i, e (r i) * Z i (d r)) =
      ∑ v, w v * ((∑ i, e (r i) * a i v) * e (d r v)) := by
    simp only [hZ, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [hlin]
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun v _ => mul_le_mul_of_nonneg_left
    (sign_bound k t ht hk e hn he (fun i => a i v) (fun i => ha i v) (fun r => d r v)) (hw v)
  rw [← sum_mul, hw1, one_mul] at h
  simpa only [← mul_sum] using h

lemma min_contract (a b c d : ℝ) (h : a+b = c+d) :
    |2*min a b - 2*min c d| ≤ |(a-b)-(c-d)| := by
  have h₁ := le_abs_self ((a-b)-(c-d))
  have h₂ := neg_le_abs ((a-b)-(c-d))
  rw [abs_le]
  rcases le_total a b with ab | ab <;> rcases le_total c d with cd | cd <;>
    simp only [min_eq_left ab, min_eq_right ab, min_eq_left cd, min_eq_right cd] <;>
    constructor <;> linarith only [h, h₁, h₂, ab, cd]

end UniformCut

open Finset

-- A uniform one-sided estimate for scores controlled by a signed linear sum.
set_option maxHeartbeats 600000 in
theorem sample_score {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (w : V → ℝ) (p : I → ℝ) (k : ℕ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1)
    (ht : 0 < t) (hk : 1 ≤ (k : ℝ)*t^2)
    (e : Bool → ℝ) (hn : ∀ b, e (!b) = -e b) (he : ∀ b, (e b)^2 = 1)
    (heq : ∀ b, e b = if b then 1 else -1)
    (a : I → V → ℝ) (ha : ∀ u i, (a u i)^2 ≤ 1)
    (m : (V → Bool) → I → ℝ)
    (hlip : ∀ u c d, |2*m c u - 2*m d u| ≤
      |(∑ i, w i * (a u i * e (c i))) - ∑ i, w i * (a u i * e (d i))|) :
    ∃ f : Fin k → I, ∀ c, (∑ u, p u * m c u) ≤
      (∑ l : Fin k, (k : ℝ)⁻¹ * m c (f l)) + t := by
  classical
  let Z (u : I) (c : V → Bool) := ∑ i, w i * (a u i * e (c i))
  by_contra! hno
  choose bad hbad using hno
  let L (x : Fin k → I) u := m (bad x) u
  have hsign (x y : Fin k → I) (c : (Fin k → Bool) → V → Bool) :
      (∑ r, ∑ i, e (r i) * (m (c r) (y i) - m (c r) (x i))) ≤
        ∑ _ : Fin k → Bool, (k : ℝ)*t := by
    have h₁ := UniformCut.linear_sign_sum k t ht hk w hw hw1 e hn he
      (fun i => a (y i)) (fun i => ha (y i)) (fun i => Z (y i)) (fun _ _ => rfl)
      (fun i z => 2*m z (y i)) (fun i => hlip (y i)) c
    have h₂ := UniformCut.linear_sign_sum k t ht hk w hw hw1 e hn he
      (fun i => a (x i)) (fun i => ha (x i)) (fun i => Z (x i)) (fun _ _ => rfl)
      (fun i z => -(2*m z (x i)))
      (fun i g h => by rw [neg_sub_neg, abs_sub_comm]; exact hlip (x i) g h) c
    have hmul (r : Fin k → Bool) (i : Fin k) :
        e (r i) * (m (c r) (y i) - m (c r) (x i)) =
          (e (r i) * (2*m (c r) (y i)) + e (r i) * (-(2*m (c r) (x i)))) * (1/2) := by
      ring
    conv_lhs => simp only [hmul, ← sum_mul, sum_add_distrib]
    linarith only [h₁, h₂]
  obtain ⟨x, hx⟩ := UniformCut.exchange_average p hp hp1 L ((k : ℝ)*t)
    (fun x y => by
      simpa only [heq,L] using hsign x y (fun r => bad (fun i => if r i then x i else y i)))
  have hk0 : 0 < (k : ℝ) := by
    by_contra! h
    linarith only [hk, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)]
  have h := hbad x
  rw [← mul_sum] at h
  have hg := mul_lt_mul_of_pos_left h hk0
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul] at hg
  simp only [L, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hx
  linarith only [hx, hg]

-- One sample approximates minority mass from below for every cut at once.
set_option maxHeartbeats 600000 in
theorem sample_minority {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (w : V → ℝ) (s : I → V → Bool) (p : I → ℝ) (k : ℕ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1)
    (ht : 0 < t) (hk : 1 ≤ (k : ℝ)*t^2) :
    let m (c : V → Bool) (u : I) :=
      min (∑ i, if s u i = true ∧ c i = true then w i else 0)
          (∑ i, if s u i = true ∧ c i = false then w i else 0)
    ∃ f : Fin k → I, ∀ c, (∑ u, p u * m c u) ≤
      (∑ l : Fin k, (k : ℝ)⁻¹ * m c (f l)) + t := by
  classical
  intro m
  let e (b : Bool) := if b then (1 : ℝ) else -1
  let a u i := if s u i then (1 : ℝ) else 0
  let Z (u : I) (c : V → Bool) := ∑ i, w i * (a u i * e (c i))
  have hn (b) : e (!b) = -e b := by cases b <;> norm_num [e]
  have he (b) : (e b)^2 = 1 := by cases b <;> norm_num [e]
  have ha (u i) : (a u i)^2 ≤ 1 := by unfold a; split <;> norm_num
  have hlip (u : I) (c d : V → Bool) : |2*m c u - 2*m d u| ≤ |Z u c - Z u d| := by
    let W (z : V → Bool) (b : Bool) := ∑ i, if s u i = true ∧ z i = b then w i else 0
    have hwc (z : V → Bool) : W z true + W z false = ∑ i, w i * a u i := by
      unfold W
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases z i <;> cases hs : s u i <;> simp [hs, a]
    have hzc (z : V → Bool) : Z u z = W z true - W z false := by
      unfold Z W
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      cases z i <;> cases hs : s u i <;> simp [hs, a, e]
    rw [hzc, hzc]
    exact UniformCut.min_contract _ _ _ _ ((hwc c).trans (hwc d).symm)
  exact sample_score w p k t hw hw1 hp hp1 ht hk e hn he (fun _ => rfl) a ha m hlip

-- One short list of cuts preserves the expected minority mass for all subsets.
theorem sample_cuts {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (w : V → ℝ) (c : I → V → Bool) (p : I → ℝ) (k : ℕ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1)
    (ht : 0 < t) (hk : 1 ≤ (k : ℝ)*t^2) :
    let m (s : V → Bool) (u : I) :=
      min (∑ i, if s i = true ∧ c u i = true then w i else 0)
          (∑ i, if s i = true ∧ c u i = false then w i else 0)
    ∃ f : Fin k → I, ∀ s, (∑ l, m s (f l)) ≤
      (k:ℝ) * ((∑ u, p u * m s u) + t/2) := by
  classical
  intro m
  let e (b : Bool) := if b then (1 : ℝ) else -1
  let a u i := e (c u i)
  let Y (s : V → Bool) (u : I) := ∑ i, if s i then w i * a u i else 0
  let L (s : V → Bool) := ∑ i, if s i then w i else 0
  let Z (u : I) (s : V → Bool) := ∑ i, w i * (a u i * e (s i))
  have hn (b) : e (!b) = -e b := by cases b <;> norm_num [e]
  have he (b) : (e b)^2 = 1 := by cases b <;> norm_num [e]
  have ha (u i) : (a u i)^2 ≤ 1 := (he _).le
  have hYZ (u : I) (s : V → Bool) :
      2*Y s u = Z u s + ∑ i, w i * a u i := by
    unfold Y Z
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases s i <;> simp [e]
    ring
  have hlip (u : I) (s d : V → Bool) :
      abs (2 * |Y s u| - 2 * |Y d u|) ≤ |Z u s - Z u d| := by
    have h : 2*(Y s u - Y d u) = Z u s - Z u d := by
      linarith only [hYZ u s,hYZ u d]
    rw [← h,← mul_sub,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (abs_nonneg _)
  have hscore (s : V → Bool) u : |Y s u| = L s - 2*m s u := by
    let X (b : Bool) := ∑ i, if s i = true ∧ c u i = b then w i else 0
    have hL : L s = X true + X false := by
      unfold L X
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases s i <;> cases c u i <;> simp
    have hY : Y s u = X true - X false := by
      unfold Y X
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      cases hc : c u i <;> cases s i <;> simp [a,e,hc]
    rw [hL,hY]
    change |X true - X false| = X true + X false - 2*min (X true) (X false)
    rcases le_total (X true) (X false) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring
  obtain ⟨f,hf⟩ := sample_score w p k t hw hw1 hp hp1 ht hk e hn he (fun _ => rfl) a ha
    (fun s u => |Y s u|) hlip
  refine ⟨f,?_⟩
  intro s
  have hk0 : 0 < (k : ℝ) := by
    by_contra! h
    linarith only [hk, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)]
  have h := hf s
  rw [← mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left h hk0.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul] at h'
  simp only [hscore,mul_sub,mul_left_comm (p _) 2,sum_sub_distrib,← sum_mul,
    ← mul_sum,hp1,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
  linarith only [h']

-- Clear all internal edges of the sampled sets at a cost bounded by their total edge mass.
theorem clear_samples {V J : Type} [Fintype V] [Fintype J]
    (A : V → V → ℝ) (w : V → ℝ) (s : J → V → Bool) (δ : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0) (hw : ∀ i, 0 ≤ w i)
    (hed : ∀ u, (∑ i, w i * ∑ j, w j *
      (if s u i = true ∧ s u j = true then A i j else 0)) ≤ δ) :
    ∃ D : V → V → ℝ, (∀ i j, D i j = 0 ∨ D i j = 1) ∧
      (∀ i j, D i j = D j i) ∧ (∀ i j k, D i j * D j k * D i k = 0) ∧
      (∀ u i j, s u i = true → s u j = true → D i j = 0) ∧
      ∀ c : V → Bool, (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) ≤
        (∑ i, w i * ∑ j, w j * (if c i = c j then D i j else 0)) + Fintype.card J * δ := by
  classical
  let D i j := if ∃ u, s u i = true ∧ s u j = true then 0 else A i j
  have hD (i j) : D i j = 0 ∨ D i j = A i j := by unfold D; split <;> simp
  refine ⟨D,?_,?_,?_,?_,?_⟩
  · intro i j
    rcases hD i j with h|h
    · exact Or.inl h
    · rw [h]
      exact hA i j
  · intro i j
    simp only [D,hs i j,and_comm (a := s _ i = true)]
  · intro i j k
    rcases hD i j with h₁|h₁ <;> rcases hD j k with h₂|h₂ <;>
      rcases hD i k with h₃|h₃ <;> simp only [h₁,h₂,h₃,ht,zero_mul,mul_zero]
  · intro u i j hi hj
    exact if_pos ⟨u,hi,hj⟩
  intro c
  let e u i j := if s u i = true ∧ s u j = true then A i j else 0
  have en (u i j) : 0 ≤ e u i j := by
    exact ite_nonneg (by rcases hA i j with h|h <;> simp [h]) le_rfl
  have bound (i j) : (if c i = c j then A i j else 0) ≤
      (if c i = c j then D i j else 0) + ∑ u, e u i j := by
    have he : 0 ≤ ∑ u, e u i j := sum_nonneg fun u _ => en u i j
    split
    · by_cases h : ∃ u, s u i = true ∧ s u j = true
      · rw [show D i j = 0 from if_pos h,zero_add]
        obtain ⟨u,hi,hj⟩ := h
        simpa only [e,hi,hj,and_self,if_true] using
          (single_le_sum (f := fun u => e u i j) (fun u _ => en u i j) (mem_univ u))
      · rw [show D i j = A i j from if_neg h]
        exact le_add_of_nonneg_right he
    · exact le_add_of_nonneg_right he
  have hmain := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (bound i j) (hw j)) (hw i)
  simp only [mul_add,sum_add_distrib] at hmain
  refine hmain.trans (add_le_add le_rfl ?_)
  have hS : (∑ i, w i * ∑ j, w j * ∑ u, e u i j) =
      ∑ u, ∑ i, w i * ∑ j, w j * e u i j := by
    simp only [mul_sum]
    rw [sum_comm (γ := J)]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  rw [hS]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun u _ => hed u)

-- Use approximately t to the power minus two samples with individual edge mass at most t to the fourth.
theorem sparse_test {V I : Type} [Fintype V] [Fintype I]
    (A : V → V → ℝ) (w : V → ℝ) (s : I → V → Bool) (p : I → ℝ) (t B : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0) (hw : w ∈ stdSimplex ℝ V)
    (hed : ∀ u, (∑ i, w i * ∑ j, w j *
      (if s u i = true ∧ s u j = true then A i j else 0)) ≤ t^4)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hall : ∀ (U : Type) [Fintype U] (D : U → U → ℝ) (z : U → ℝ),
      (∀ i j, D i j = 0 ∨ D i j = 1) → (∀ i j, D i j = D j i) →
      (∀ i j k, D i j * D j k * D i k = 0) → (∀ i, 0 ≤ z i) →
      ∃ c : U → Bool, (∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
        ≤ B * (∑ i, z i)^2) :
    let m (c : V → Bool) (u : I) :=
      min (∑ i, if s u i = true ∧ c i = true then w i else 0)
        (∑ i, if s u i = true ∧ c i = false then w i else 0)
    (∀ k : ℕ, 1 ≤ (k:ℝ)*t^2 → ∃ f : Fin k → I, ∀ c, (∑ u, p u * m c u) ≤
      (∑ l : Fin k, (k:ℝ)⁻¹ * m c (f l)) + t) →
    ∃ c : V → Bool, (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
      + 2*t*(∑ u, p u * m c u) ≤ B*(1+t)^2 + 4*t^2 := by
  intro m samp
  let k := ⌈1/t^2⌉₊
  have ht2 : 0 < t^2 := by positivity
  have hk : 1 ≤ (k:ℝ)*t^2 := (div_le_iff₀ ht2).mp (Nat.le_ceil _)
  have hk' : (k:ℝ)*t^4 ≤ 2*t^2 := by
    have hu : (k:ℝ) ≤ 1/t^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h := mul_le_mul_of_nonneg_right hu ht2.le
    rw [add_mul,div_mul_cancel₀ _ ht2.ne',one_mul] at h
    nlinarith only [mul_le_mul_of_nonneg_right h ht2.le,show t^4 ≤ t^2 from
      pow_le_pow_of_le_one ht0.le ht1 (by decide)]
  obtain ⟨f,hf⟩ := samp k hk
  obtain ⟨D,hD,hsD,htD,hi,herr⟩ := clear_samples A w (fun l => s (f l)) (t^4)
    hA hs ht hw.1 (fun l => hed (f l))
  have hk0 : (k:ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hk; exact one_pos.not_ge hk
  have hk1 : (∑ _ : Fin k, (k:ℝ)⁻¹) = 1 := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (mul_inv_cancel₀ hk0)
  obtain ⟨c,hc⟩ := extension_test D w (fun l => s (f l)) (fun _ => (k:ℝ)⁻¹) t B
    hD hsD htD hw.1 hw.2 hi (fun _ => by positivity) hk1 ht0 (hall (V ⊕ Fin k))
  change (∑ i, w i * ∑ j, w j * (if c i = c j then D i j else 0)) +
    2*t*(∑ l : Fin k, (k:ℝ)⁻¹ * m c (f l)) ≤ _ at hc
  refine ⟨c,?_⟩
  have h := herr c
  rw [Fintype.card_fin] at h
  linarith only [hc,h,hk',mul_le_mul_of_nonneg_left (hf c) ht0.le]

theorem stable_mixture {C I : Type} [Fintype C] [Fintype I] [Nonempty I]
    (F : C → ℝ) (m : C → I → ℝ) (b B t : ℝ) (P : C → Prop)
    (ht : 0 < t) (ht1 : t ≤ 1) (hB : B ≤ 1) (hgap : B - b ≤ t^2)
    (hl : ∀ c, b ≤ F c)
    (htest : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ c, P c ∧ F c + 2*t*(∑ i, p i * m c i) ≤ B*(1+t)^2 + 4*t^2) :
    ∃ q : C → ℝ, q ∈ stdSimplex ℝ C ∧
      (∀ c, 0 < q c → P c) ∧ (∀ i, (∑ c, q c * m c i) ≤ b+4*t) := by
  classical
  let D := {c : C // P c}
  have hsel (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i,p i) = 1) :
      ∃ c : D, ∑ i, p i * m c.val i ≤ b+4*t := by
    obtain ⟨c,hpc,hc⟩ := htest p hp hp1
    let L := ∑ i, p i * m c i
    have ht2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
    have hv : B*t^2 ≤ t^2 := mul_le_of_le_one_left (sq_nonneg t) hB
    refine ⟨⟨c,hpc⟩, ?_⟩
    change L ≤ b+4*t
    apply (mul_le_mul_iff_right₀ ht).mp
    have hBt : B*t ≤ b*t + t^2 := by
      linarith only [mul_le_mul_of_nonneg_left (hgap.trans ht2) ht.le]
    change F c + 2*t*L ≤ _ at hc
    linarith only [hc,hl c,hgap,hv,hBt]
  obtain ⟨r,hr,hr1,hrm⟩ := cut_minimax (V := I) (C := D) (fun c i => m c.val i) (b+4*t) hsel
  let q := fun c => ∑ d : D, if d.val = c then r d else 0
  have roll (f : C → ℝ) : (∑ c, q c * f c) = ∑ d : D, r d * f d.val := by
    simp only [q, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  refine ⟨q,⟨?_,?_⟩,?_,?_⟩
  · exact fun c => sum_nonneg fun d _ => ite_nonneg (hr d) le_rfl
  · simpa only [mul_one] using (roll (fun _ => 1)).trans (by simpa using hr1)
  · intro c hc
    by_contra h
    have hne (d : D) : d.val ≠ c := fun he => h (he ▸ d.property)
    simp [q, hne] at hc
  · intro i
    exact (roll (fun c => m c i)).le.trans (hrm i)

-- A single distribution on locally stable cuts controls all sets of small induced edge mass simultaneously.
theorem control_sparse {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (w : V → ℝ) (b B t : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0) (hw : w ∈ stdSimplex ℝ V)
    (hl : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hB : B ≤ 1) (hgap : B - b ≤ t^2)
    (hall : ∀ (U : Type) [Fintype U] (D : U → U → ℝ) (z : U → ℝ),
      (∀ i j, D i j = 0 ∨ D i j = 1) → (∀ i j, D i j = D j i) →
      (∀ i j k, D i j * D j k * D i k = 0) → (∀ i, 0 ≤ z i) →
      ∃ c : U → Bool, (∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
        ≤ B * (∑ i, z i)^2) :
    ∃ r : (V → Bool) → ℝ, r ∈ stdSimplex ℝ (V → Bool) ∧
      (∀ c, 0 < r c →
        ∀ f : V → Bool, (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) ≤
          (∑ i, w i * ∑ j, w j * (if f i = f j then A i j else 0)) +
            2*t*(∑ i, if c i = f i then 0 else w i)) ∧
      ∀ s : V → Bool, (∑ i, w i * ∑ j, w j *
        (if s i = true ∧ s j = true then A i j else 0)) ≤ t^4 →
        (∑ c, r c * min (∑ i, if s i = true ∧ c i = true then w i else 0)
          (∑ i, if s i = true ∧ c i = false then w i else 0)) ≤ b+4*t := by
  classical
  let I := {s : V → Bool // (∑ i, w i * ∑ j, w j *
      (if s i = true ∧ s j = true then A i j else 0)) ≤ t^4}
  have : Nonempty I := ⟨⟨fun _ => false,by simp [show 0 ≤ t^4 by positivity]⟩⟩
  let F (c : V → Bool) := ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)
  let m (c : V → Bool) (u : I) :=
    min (∑ i, if u.val i = true ∧ c i = true then w i else 0)
      (∑ i, if u.val i = true ∧ c i = false then w i else 0)
  let dist (c f : V → Bool) := ∑ i, if c i = f i then 0 else w i
  let stable (c : V → Bool) := ∀ f, F c ≤ F f + 2*t*dist c f
  have htest (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1) :
      ∃ c, stable c ∧ F c + 2*t*(∑ u, p u * m c u) ≤ B*(1+t)^2 + 4*t^2 := by
    obtain ⟨e,he⟩ := sparse_test A w (fun u : I => u.val) p t B hA hs ht hw
      (fun u => u.property) ht0 ht1 hall
      (fun k => sample_minority w (fun u : I => u.val) p k t hw.1 hw.2 hp hp1 ht0)
    let pay (f : V → Bool) := ∑ u, p u * m f u
    obtain ⟨c,_,hc⟩ := univ.exists_min_image (fun f => F f + 2*t*pay f) univ_nonempty
    refine ⟨c,?_,le_trans (hc e (mem_univ _)) he⟩
    intro f
    have hle : pay f ≤ pay c + dist c f := calc
      _ ≤ ∑ u, p u * (m c u + dist c f) := sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (minority_lipschitz w hw.1 c f u.val) (hp u)
      _ = _ := by simp only [pay,mul_add,sum_add_distrib,← sum_mul,hp1,one_mul]
    have h := hc f (mem_univ _)
    change F c + 2*t*pay c ≤ F f + 2*t*pay f at h
    linarith only [h,mul_le_mul_of_nonneg_left hle ht0.le]
  obtain ⟨r,hr,hrc,hrs⟩ := stable_mixture F m b B t stable ht0 ht1 hB hgap hl htest
  exact ⟨r,hr,hrc,fun s hi => hrs ⟨s,hi⟩⟩

-- Simultaneously control the edge density and every optimal extension cost.
namespace Batch
-- Three copies of a set and two of its complement encode its minority mass
-- and both signs of its degree in the same one-sided sampling theorem.
set_option maxHeartbeats 900000 in
lemma sample_density {S R : Type} [Fintype S] [Fintype R] [DecidableEq R]
    (A : S → R → ℝ) (p : S → ℝ) (w : R → ℝ) (N : ℝ) (k : ℕ)
    (hA : ∀ u i, A u i = 0 ∨ A u i = 1)
    (hp : ∀ u, 0 ≤ p u) (hp1 : (∑ u, p u) = (k:ℝ)/N)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hN : 0 < N) (hk0 : 0 < (k : ℝ)) :
    let G (c : R → Bool) (u : S) (l : Bool) := ∑ i, w i * (if l = c i then A u i else 0)
    let d (u : S) := ∑ i, w i * A u i
    ∃ f : Fin k → S,
      |2 * (∑ j, N⁻¹ * d (f j)) - 2 * ∑ u, p u * d u| ≤ 10*Real.sqrt k/N ∧
      ∀ c, 2 * (∑ u, p u * min (G c u true) (G c u false)) ≤
        2 * (∑ j, N⁻¹ * min (G c (f j) true) (G c (f j) false)) + 10*Real.sqrt k/N := by
  classical
  intro G d
  let a := (k:ℝ)/N
  have ha : 0 < a := div_pos hk0 hN
  change (∑ u,p u) = a at hp1
  let r : ℝ := 1
  have hr : 0 < r := zero_lt_one
  change (∑ i,w i) = r at hw1
  let t := (Real.sqrt (k:ℝ))⁻¹
  have hs := Real.sqrt_pos.mpr hk0
  have ht : 0 < t := inv_pos.mpr hs
  have hk : 1 ≤ (k : ℝ)*t^2 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt hk0.le,mul_inv_cancel₀ hk0.ne']
  let T := R ⊕ R ⊕ R ⊕ R ⊕ R
  let E (x y z l m : R → Bool) : T → Bool :=
    Sum.elim x (Sum.elim y (Sum.elim z (Sum.elim l m)))
  let W : T → ℝ := Sum.elim w (Sum.elim w (Sum.elim w (Sum.elim w w)))
  let P u i := decide (A u i = 1)
  let Neg u i := decide (A u i = 0)
  let s u := E (P u) (P u) (Neg u) (P u) (Neg u)
  let q u := p u / a
  have hq u : 0 ≤ q u := div_nonneg (hp u) ha.le
  have hq1 : (∑ u, q u) = 1 := by
    simp only [q, ← sum_div, hp1, div_self ha.ne']
  have hr5 : 0 < 5*r := mul_pos (by norm_num) hr
  have hW (i : T) : 0 ≤ W i / (5*r) := by
    apply div_nonneg _ hr5.le
    rcases i with i | i | i | i | i <;> exact hw i
  have hW1 : (∑ i : T, W i / (5*r)) = 1 := by
    rw [← sum_div, div_eq_iff hr5.ne']
    simp only [W, T, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hw1]
    ring
  obtain ⟨f,hf⟩ := sample_minority (fun i => W i / (5*r)) s q k t
    hW hW1 hq hq1 ht hk
  let M (g : T → Bool) (u : S) (l : Bool) :=
    ∑ i, if s u i = true ∧ g i = l then W i / (5*r) else 0
  have hcost (g : T → Bool) (F : S → ℝ) (x : ℝ)
      (hg : ∀ u, min (M g u true) (M g u false) = (x + F u)/(5*r)) :
      2 * (∑ u, p u * F u) ≤ 2 * (∑ j, N⁻¹ * F (f j)) + 10*Real.sqrt k/N := by
    have h := hf g
    change (∑ u, q u * min (M g u true) (M g u false)) ≤
      (∑ j, (k : ℝ)⁻¹ * min (M g (f j) true) (M g (f j) false)) + t at h
    have hv1 : (∑ _ : Fin k, (k : ℝ)⁻¹) = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk0.ne']
    simp only [hg, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib,
      ← sum_mul, hq1, hv1, one_mul] at h
    have hh := (div_le_iff₀ hr5).mp h
    rw [add_mul, div_mul_cancel₀ _ hr5.ne'] at hh
    have hscale : (∑ u, p u * F u) = a * ∑ u, q u * F u := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      unfold q
      rw [← mul_assoc, mul_comm a, div_mul_cancel₀ _ ha.ne']
    have hstep : a * (k:ℝ)⁻¹ = N⁻¹ := by
      unfold a
      field_simp
    have herr : 10*a*t*r = 10*Real.sqrt k/N := by
      unfold a t r
      field_simp
      rw [Real.sq_sqrt hk0.le]
    rw [hscale, ← herr, ← hstep]
    simp only [mul_assoc a, ← mul_sum] at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh ha.le]
  let J (c : R → Bool) (u : S) (l : Bool) := ∑ i, w i * (if l = c i then 1 - A u i else 0)
  have hM (x y z l m : R → Bool) (u : S) (b : Bool) :
      M (E x y z l m) u b =
        (G x u b + (G y u b + (J z u b + (G l u b + J m u b))))/(5*r) := by
    simp only [M, E, W, T, s, G, J, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_div, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases hA u i with h | h <;> simp [P, Neg, h, eq_comm (a := b), mul_ite, ite_div, add_div]
  have hG (u : S) (b l : Bool) :
      G (fun _ => l) u b = if b = l then d u else 0 := by
    by_cases h : b = l <;> simp [G, d, h]
  have hJ (u : S) (b l : Bool) :
      J (fun _ => l) u b = if b = l then r - d u else 0 := by
    by_cases h : b = l <;> simp [J, d, h, mul_sub, sum_sub_distrib, hw1]
  have hd (u : S) : 0 ≤ d u ∧ d u ≤ r := by
    constructor
    · apply sum_nonneg
      intro i _
      rcases hA u i with h | h <;> simp [h, hw]
    · rw [← hw1]
      apply sum_le_sum
      intro i _
      rcases hA u i with h | h <;> simp [h, hw]
  have hmin (x y : ℝ) : min (x/(5*r)) (y/(5*r)) = min x y/(5*r) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hr5.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hr5.le)]
  let Y (_ : R) := true
  let Z (_ : R) := false
  refine ⟨f, ?_, ?_⟩
  · have hlo := hcost (E Y Z Z Z Z) d 0 (by
      intro u
      simp only [Y, Z, hM, hG, hJ, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        zero_add, add_zero, hmin]
      rw [min_eq_left (by linarith only [hr, (hd u).2])])
    have hhi := hcost (E Z Z Y Z Z) (fun u => -d u) r (by
      intro u
      simp only [Y, Z, hM, hG, hJ, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        zero_add, add_zero, hmin]
      rw [min_eq_left (by linarith only [(hd u).1]), sub_eq_add_neg])
    simp only [mul_neg, sum_neg_distrib] at hhi
    rw [abs_le]
    constructor <;> linarith only [hlo,hhi]
  · intro c
    have hc (u : S) (b : Bool) : M (E c Y Y Z Z) u b = (r + G c u b)/(5*r) := by
      rw [hM]
      cases b <;> simp [Y, Z, hG, hJ] <;> ring
    apply hcost (E c Y Y Z Z) (fun u => min (G c u true) (G c u false)) r
    intro u
    rw [hc, hc, hmin]
    rcases le_total (G c u true) (G c u false) with h | h
    · rw [min_eq_left (by linarith only [h]), min_eq_left h]
    · rw [min_eq_right (by linarith only [h]), min_eq_right h]

end Batch

-- Replace part of the mass inside an independent set. All its vertices may choose sides independently.
namespace Batch
lemma split_energy {V : Type} [Fintype V] (M : V → V → ℝ) (w z : V → ℝ)
    (P : V → Prop) [DecidablePred P]
    (hs : ∀ i j, M i j = M j i) (hi : ∀ i j, P i → P j → M i j = 0)
    (ho : ∀ i, ¬ P i → z i = w i) :
    let r i := if P i then 0 else w i
    (∑ i, z i * ∑ j, z j * M i j) =
      (∑ i, r i * ∑ j, r j * M i j) +
        2 * (∑ i, (if P i then z i else 0) * ∑ j, w j * M i j) := by
  intro r
  let C i j := (if P i then z i else 0) * (w j * M i j)
  have pt (i j : V) : z i * (z j * M i j) = r i * (r j * M i j) + C i j + C j i := by
    by_cases h : P i
    · by_cases g : P j
      · simp only [C,hi i j h g,hi j i g h,mul_zero,add_zero]
      simp [C,r,h,g,ho j g]
    · by_cases g : P j
      · simp [C,r,h,g,ho i h,hs j i,mul_left_comm]
      simp [C,r,h,g,ho i h,ho j g]
  have h : (∑ i, ∑ j, z i * (z j * M i j)) =
      (∑ i, ∑ j, r i * (r j * M i j)) + 2 * (∑ i, ∑ j, C i j) := by
    simp only [pt,sum_add_distrib]
    rw [show (∑ i, ∑ j, C j i) = ∑ i, ∑ j, C i j from sum_comm]
    ring
  simpa only [C, mul_sum] using h

lemma split_change {V : Type} [Fintype V] (P : V → Prop) [DecidablePred P]
    (w p d : V → ℝ) (ho : ∀ i, ¬ P i → p i = 0 ∧ d i = 0) (f : V → ℝ) :
    (∑ i, (if P i then w i else 0) * f i) =
    (∑ i, (if P i then w i - p i + d i else 0) * f i) +
      (∑ i, p i * f i) - (∑ i, d i * f i) := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : P i
  · rw [if_pos h,if_pos h]
    ring
  · simp [h,(ho i h).1,(ho i h).2]

theorem resample {V : Type} [Fintype V] (A : V → V → ℝ)
    (w p d : V → ℝ) (P : V → Prop) [DecidablePred P] (b t : ℝ)
    (hs : ∀ i j, A i j = A j i) (hi : ∀ i j, P i → P j → A i j = 0)
    (ho : ∀ i, ¬ P i → p i = 0 ∧ d i = 0) (hz : ∀ i, 0 ≤ w i - p i + d i)
    (hb : ∀ c : V → Bool, b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0))
    (hd : |2 * (∑ i, d i * ∑ j, w j * A i j) - 2 * ∑ i, p i * ∑ j, w j * A i j| ≤ t)
    (hm : let G (c : V → Bool) (i : V) (l : Bool) :=
        ∑ j, w j * (if l = c j then A i j else 0)
      ∀ c, 2 * (∑ i, p i * min (G c i true) (G c i false)) ≤
        2 * (∑ i, d i * min (G c i true) (G c i false)) + t) :
    let z i := w i - p i + d i
    |(∑ i, z i * ∑ j, z j * A i j) - (∑ i, w i * ∑ j, w j * A i j)| ≤ t ∧
    ∀ c : V → Bool, b-t ≤ ∑ i, z i * ∑ j, z j * (if c i = c j then A i j else 0) := by
  intro z
  have hzo i (h : ¬ P i) : z i = w i := by simp [z,(ho i h).1,(ho i h).2]
  constructor
  · rw [split_energy A w z P hs hi hzo,split_energy A w w P hs hi (fun _ _ => rfl)]
    rw [split_change P w p d ho (fun i => ∑ j, w j * A i j)]
    unfold z
    rw [abs_le] at hd ⊢
    constructor <;> linarith only [hd.1,hd.2]
  intro c
  let G (i : V) (l : Bool) := ∑ j, w j * (if l = c j then A i j else 0)
  let m i := min (G i true) (G i false)
  let f i := if P i then decide (G i true ≤ G i false) else c i
  let r i := if P i then 0 else w i
  let M (g : V → Bool) (i j : V) := if g i = g j then A i j else 0
  have hms (g) (i j : V) : M g i j = M g j i := by
    simp only [M,hs i j,eq_comm (a := g i)]
  have hmi (g) (i j : V) (h : P i) (h' : P j) : M g i j = 0 := by simp [M,hi i j h h']
  have hcore : (∑ i, r i * ∑ j, r j * M f i j) = ∑ i, r i * ∑ j, r j * M c i j := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : P i <;> by_cases h' : P j <;> simp [r,M,f,h,h']
  have hmin (i) (hi' : P i) : (∑ j, w j * M f i j) = m i := by
    have g : (∑ j, w j * M f i j) = G i (f i) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : P j
      · simp [M,hi i j hi' hj]
      · rw [show M f i j = (if f i = c j then A i j else 0) by simp only [M,show f j = c j from if_neg hj]]
    rw [g,show f i = decide (G i true ≤ G i false) from if_pos hi']
    unfold m
    by_cases hg : G i true ≤ G i false
    · rw [decide_eq_true hg,min_eq_left hg]
    · rw [decide_eq_false hg,min_eq_right (le_of_not_ge hg)]
  have hlow := hb f
  change b ≤ (∑ i, w i * ∑ j, w j * M f i j) at hlow
  rw [split_energy (M f) w w P (hms f) (hmi f) (fun _ _ => rfl)] at hlow
  have hold : (∑ i, (if P i then w i else 0) * ∑ j, w j * M f i j) =
      ∑ i, (if P i then w i else 0) * m i := by
    apply sum_congr rfl
    intro i _
    by_cases h : P i
    · rw [hmin i h]
    · simp [h]
  rw [hold,split_change P w p d ho m] at hlow
  change b-t ≤ (∑ i, z i * ∑ j, z j * M c i j)
  rw [split_energy (M c) w z P (hms c) (hmi c) hzo]
  have hle : (∑ i, (if P i then z i else 0) * m i) ≤
      ∑ i, (if P i then z i else 0) * ∑ j, w j * M c i j := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ite_nonneg (hz i) le_rfl)
    change m i ≤ G i (c i)
    cases c i
    · exact min_le_right _ _
    · exact min_le_left _ _
  have htest : 2*(∑ i, p i * m i) ≤ 2*(∑ i, d i * m i) + t := hm c
  unfold z at hle ⊢
  unfold r at hcore
  linarith only [hlow,hcore,hle,htest]
end Batch

-- Store sampled vertices by their multiplicities.
namespace Batch
theorem draw {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (w p : V → ℝ) (N : ℝ) (k : ℕ)
    (P : V → Prop) [DecidablePred P]
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hw : w ∈ stdSimplex ℝ V)
    (hp : ∀ i, 0 ≤ p i) (ho : ∀ i, ¬ P i → p i = 0)
    (hp1 : (∑ i, p i) = (k:ℝ)/N) (hN : 0 < N) (hk : 0 < k) :
    ∃ u : V → ℕ, (∑ i, u i) = k ∧ (∀ i, ¬ P i → u i = 0) ∧
      |2 * (∑ i, (u i:ℝ)/N * ∑ j, w j * A i j) - 2 * ∑ i, p i * ∑ j, w j * A i j| ≤
        10*Real.sqrt k/N ∧
      (let G (c : V → Bool) (i : V) (l : Bool) :=
        ∑ j, w j * (if l = c j then A i j else 0)
       ∀ c, 2 * (∑ i, p i * min (G c i true) (G c i false)) ≤
        2 * (∑ i, (u i:ℝ)/N * min (G c i true) (G c i false)) + 10*Real.sqrt k/N) := by
  classical
  let S := {i // P i}
  have roll (f : V → ℝ) : (∑ i, p i * f i) = ∑ i : S, p i.val * f i.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype P]
    have hz (i : {i // ¬ P i}) : p i.val = 0 := ho _ i.property
    simp only [hz,zero_mul,sum_const_zero,add_zero]
    rfl
  have hS : (∑ i : S, p i.val) = (k:ℝ)/N := by
    simpa only [mul_one,hp1] using (roll (fun _ => 1)).symm
  obtain ⟨g,hd,hm⟩ := sample_density (fun i : S => A i.val) (fun i => p i.val)
    w N k (fun i => hA i.val) (fun i => hp i.val) hS hw.1 hw.2 hN (by exact_mod_cast hk)
  let u (i : V) : ℕ := ∑ j : Fin k, if (g j).val = i then 1 else 0
  have hu (f : V → ℝ) : (∑ i, (u i:ℝ)/N * f i) = ∑ j, N⁻¹ * f (g j).val := by
    simp only [u,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_div,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [ite_div,ite_mul]
  refine ⟨u,?_,?_,?_,?_⟩
  · unfold u
    rw [sum_comm]
    simp
  · intro i hi
    apply sum_eq_zero
    intro j _
    exact if_neg (fun h : (g j).val = i => hi (h ▸ (g j).property))
  · rw [hu (fun i => ∑ j, w j * A i j),roll (fun i => ∑ j, w j * A i j)]
    exact hd
  · intro G c
    rw [hu (fun i => min (G c i true) (G c i false)),roll (fun i => min (G c i true) (G c i false))]
    exact hm c
end Batch

-- Each step uses the original minimum degree to allocate at least three twentieths of the remaining mass.
namespace Batch
theorem select_block {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → ℝ) (v q : V → ℝ) (m : ℕ) (N : ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (ht : ∀ i j k, A i j * A j k * A i k = 0) (hv : v ∈ stdSimplex ℝ V)
    (hd : ∀ i, 4/25 ≤ ∑ j, v j * A i j)
    (hq : ∀ i, 0 ≤ q i) (hq1 : (∑ i, q i) = (m:ℝ)/N) (hm : 100 ≤ m) (hN : 0 < N) :
    ∃ (k : ℕ) (p : V → ℝ) (P : V → Prop),
      3*m ≤ 20*k ∧ k ≤ m ∧ (∀ i, 0 ≤ p i ∧ p i ≤ q i) ∧ (∑ i, p i) = (k:ℝ)/N ∧
      (∀ i, ¬ P i → p i = 0) ∧ (∀ i j, P i → P j → A i j = 0) := by
  let H j := ∑ i, q i * A i j
  obtain ⟨x,_,hx⟩ := exists_max_image univ H univ_nonempty
  have hL : (m:ℝ)/N * (4/25) ≤ H x := calc
    _ = ∑ i, q i * (4/25) := by rw [← sum_mul,hq1]
    _ ≤ ∑ i, q i * ∑ j, v j * A i j :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hq i)
    _ = ∑ j, v j * H j := by
      simp only [H,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ j, v j * H x := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hx j hj) (hv.1 j)
    _ = H x := by rw [← sum_mul,hv.2,one_mul]
  have hU : H x ≤ (m:ℝ)/N := by
    rw [← hq1]
    refine sum_le_sum fun i _ => ?_
    rcases hA i x with h|h <;> simp [h,hq]
  let k := ⌊H x * N⌋₊
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hpos : 0 < H x := lt_of_lt_of_le (by positivity) hL
  have hk : (k:ℝ) ≤ H x*N := Nat.floor_le (mul_pos hpos hN).le
  have hk' : H x*N < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkn : (k:ℝ) ≤ m := hk.trans ((le_div_iff₀ hN).mp hU)
  have hkm : 3*(m:ℝ) ≤ 20*(k:ℝ) := by
    rw [div_mul_eq_mul_div] at hL
    linarith only [hm',hk',(div_le_iff₀ hN).mp hL]
  let c := (k:ℝ)/N/H x
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : c ≤ 1 := (div_le_one hpos).mpr ((div_le_iff₀ hN).mpr hk)
  refine ⟨k,fun i => c * (q i * A i x),fun i => A i x = 1,
    by exact_mod_cast hkm,by exact_mod_cast hkn,?_,?_,?_,?_⟩
  · intro i
    rcases hA i x with h|h
    · simp [h,hq]
    · simp only [h,mul_one]
      exact ⟨mul_nonneg hc (hq i),mul_le_of_le_one_left (hq i) hc1⟩
  · rw [← mul_sum]
    exact div_mul_cancel₀ _ hpos.ne'
  · intro i hi
    simp [(hA i x).resolve_right hi]
  · intro i j hi hj
    simpa only [hi,hj,mul_one] using ht i j x
end Batch

-- Sum the sampling errors with a square root bound. Round the last few units directly.
namespace Batch
lemma drop_mass {V : Type} [Fintype V] (y u : V → ℝ) (D a : ℝ)
    (hD : 0 ≤ D) (ht : (∑ i, y i) = D) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ y i)
    (hgap : D - (∑ i, u i) ≤ a)
    (M : V → V → ℝ) (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
    0 ≤ (∑ i, y i * ∑ j, y j * M i j) - (∑ i, u i * ∑ j, u j * M i j) ∧
      (∑ i, y i * ∑ j, y j * M i j) - (∑ i, u i * ∑ j, u j * M i j) ≤ 2 * a * D := by
  have hpair (i j : V) : 0 ≤ y i * y j - u i * u j :=
    sub_nonneg.mpr (mul_le_mul (hu i).2 (hu j).2 (hu j).1 ((hu i).1.trans (hu i).2))
  have he : (∑ i, y i * ∑ j, y j * M i j) - (∑ i, u i * ∑ j, u j * M i j) =
      ∑ i, ∑ j, (y i * y j - u i * u j) * M i j := by
    simp only [mul_sum,← sum_sub_distrib,sub_mul,mul_assoc]
  rw [he]
  refine ⟨sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
    mul_nonneg (hpair i j) (hM i j).1)), ?_⟩
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    mul_le_of_le_one_right (hpair i j) (hM i j).2))).trans ?_
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, ht]
  linarith only [mul_le_mul_of_nonneg_right hgap hD, sq_nonneg (D - ∑ i, u i)]

lemma error_step (m k : ℕ) (h : 3*m ≤ 20*k) (hk : k ≤ m) (N : ℝ) (hN : 0 < N) :
    10*Real.sqrt k/N + 50*Real.sqrt (m-k : ℕ)/N ≤ 50*Real.sqrt m/N := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hN.le
  have h' : 3*(m:ℝ) ≤ 20*(k:ℝ) := by exact_mod_cast h
  have hc : ((m-k:ℕ):ℝ) = (m:ℝ)-k := Nat.cast_sub hk
  let a := Real.sqrt k
  let b := Real.sqrt (m-k:ℕ)
  have ha : a^2 = k := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb : b^2 = (m:ℝ)-k := (Real.sq_sqrt (Nat.cast_nonneg _)).trans hc
  have hh : 5*b ≤ 12*a := by
    apply (sq_le_sq₀ (by unfold b; positivity) (by unfold a; positivity)).mp
    rw [mul_pow,mul_pow,ha,hb]
    linarith only [h',Nat.cast_nonneg (α := ℝ) k]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  change (10*a+50*b)^2 ≤ _
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hh (show 0 ≤ a from Real.sqrt_nonneg _)]

theorem finish_small {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℕ) (q : V → ℝ) (m N : ℕ) (hN : 0 < (N:ℝ))
    (hq : ∀ i, 0 ≤ q i) (hq1 : (∑ i, q i) = (m:ℝ)/N)
    (hz : (∑ i,z i) + m = N) (hm : m < 100) :
    ∃ u : V → ℕ, (∑ i, u i) = N ∧
      ∀ M : V → V → ℝ, (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) →
      |(∑ i, (u i:ℝ)/N * ∑ j, (u j:ℝ)/N * M i j) -
      (∑ i, (q i+(z i:ℝ)/N) * ∑ j, (q j+(z j:ℝ)/N) * M i j)| ≤ 50*Real.sqrt m/N := by
  let x : V := Classical.arbitrary V
  let u (i : V) := z i + if x = i then m else 0
  have hu : (∑ i,u i) = N := by simpa [u,sum_add_distrib] using hz
  let w (i : V) := q i+(z i:ℝ)/N
  let v (i : V) := (z i:ℝ)/N
  have hv : (∑ i, v i) + (m:ℝ)/N = 1 := by
    have h : (∑ i, (z i:ℝ)) + (m:ℝ) = N := by exact_mod_cast hz
    simp only [v,← sum_div,← add_div,h,div_self hN.ne']
  have hw : (∑ i,w i) = 1 := by
    unfold w
    rw [sum_add_distrib,hq1,add_comm]
    exact hv
  have hv' : (∑ i, (u i:ℝ)/N) = 1 := by
    rw [← sum_div,← Nat.cast_sum,hu,div_self hN.ne']
  have hd : 1 - (∑ i,v i) ≤ (m:ℝ)/N := by linarith only [hv]
  have hsmall : 2*((m:ℝ)/N)*1 ≤ 50*Real.sqrt m/N := by
    rw [mul_one,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN.le
    have hm' : (m:ℝ) < 100 := by exact_mod_cast hm
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_right hm'.le (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) m]
  refine ⟨u,hu,?_⟩
  intro M hM
  have h₁ := drop_mass w v 1 _ zero_le_one hw (fun i =>
    ⟨by unfold v; positivity, le_add_of_nonneg_left (hq i)⟩) hd M hM
  have h₂ := drop_mass (fun i => (u i:ℝ)/N) v 1 _ zero_le_one hv' (fun i =>
    ⟨by unfold v; positivity,div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right _ _)) hN.le⟩) hd M hM
  rw [abs_le]
  unfold w at h₁
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hsmall]
end Batch

-- Round to one prescribed denominator N with an error of at most 50 divided by the square root of N.
namespace Batch
lemma weights {V : Type} [Fintype V] (z : V → ℕ) (q : V → ℝ) (m N : ℕ)
    (hN : 0 < (N:ℝ)) (hq : ∀ i, 0 ≤ q i) (hq1 : (∑ i, q i) = (m:ℝ)/N)
    (hz : (∑ i,z i) + m = N) :
    (fun i => q i + (z i:ℝ)/N) ∈ stdSimplex ℝ V := by
  refine ⟨fun i => add_nonneg (hq i) (by positivity),?_⟩
  have h : (∑ i, (z i:ℝ)) + (m:ℝ) = N := by exact_mod_cast hz
  rw [sum_add_distrib,hq1,add_comm,← sum_div,← add_div,h,div_self hN.ne']

set_option maxHeartbeats 1000000 in
theorem uniform_grid {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (v : V → ℝ) (b : ℝ) (N : ℕ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j k, A i j * A j k * A i k = 0)
    (hv : v ∈ stdSimplex ℝ V) (hd : ∀ i, 4/25 ≤ ∑ j, v j * A i j)
    (hb : ∀ c : V → Bool, b ≤ ∑ i, v i * ∑ j, v j * (if c i = c j then A i j else 0))
    (hN : 0 < (N:ℝ)) :
    ∃ u : V → ℕ, (∑ i, u i) = N ∧
      |(∑ i, (u i:ℝ)/N * ∑ j, (u j:ℝ)/N * A i j) -
        (∑ i, v i * ∑ j, v j * A i j)| ≤ 50*Real.sqrt N/N ∧
      ∀ c : V → Bool, b - 50*Real.sqrt N/N ≤
        ∑ i, (u i:ℝ)/N * ∑ j, (u j:ℝ)/N * (if c i = c j then A i j else 0) := by
  classical
  have : Nonempty V := by
    obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero (hv.2.trans_ne one_ne_zero)
    exact ⟨x⟩
  let F (w : V → ℝ) (M : V → V → ℝ) := ∑ i, w i * ∑ j, w j * M i j
  let M (c : V → Bool) i j := if c i = c j then A i j else 0
  let L (u : V → ℕ) i := (u i:ℝ)/N
  let W (q : V → ℝ) (z : V → ℕ) i := q i + L z i
  let E (m : ℕ) := 50*Real.sqrt m/(N:ℝ)
  have aux (m : ℕ) (q : V → ℝ) (z : V → ℕ) (a : ℝ)
      (hq : ∀ i, 0 ≤ q i) (hq1 : (∑ i, q i) = (m:ℝ)/N)
      (hz : (∑ i, z i) + m = N)
      (hl : ∀ c, a ≤ F (W q z) (M c)) :
      ∃ u : V → ℕ, (∑ i, u i) = N ∧ |F (L u) A - F (W q z) A| ≤ E m ∧
        ∀ c, a - E m ≤ F (L u) (M c) := by
    induction m using Nat.strong_induction_on generalizing q z a with
    | h m ih =>
      by_cases hm : m < 100
      · obtain ⟨u,hu,hen⟩ := finish_small z q m N hN hq hq1 hz hm
        have hn (i j) : 0 ≤ A i j ∧ A i j ≤ 1 := by
          rcases hA i j with h|h <;> simp [h]
        refine ⟨u,hu,hen A hn,?_⟩
        intro c
        have hmn (i j) : 0 ≤ M c i j ∧ M c i j ≤ 1 := by
          unfold M
          split
          · exact hn i j
          · norm_num
        have h : |F (L u) (M c) - F (W q z) (M c)| ≤ E m := hen (M c) hmn
        linarith only [hl c,(abs_le.mp h).1]
      obtain ⟨k,p,P,hk,hkm,hp,hp1,ho,hi⟩ :=
        select_block A v q m N hA ht hv hd hq hq1 (by omega) hN
      let w := W q z
      have hw : w ∈ stdSimplex ℝ V := weights z q m N hN hq hq1 hz
      obtain ⟨u,hu,hout,hdeg,hmin⟩ := draw A w p N k P hA hw
        (fun i => (hp i).1) ho hp1 hN (by omega)
      let q' i := q i - p i
      let z' i := z i + u i
      have hq' (i) : 0 ≤ q' i := sub_nonneg.mpr (hp i).2
      have hq1' : (∑ i, q' i) = ((m-k:ℕ):ℝ)/N := by
        simp only [q',sum_sub_distrib,hq1,hp1,Nat.cast_sub hkm,sub_div]
      have hz' : (∑ i, z' i) + (m-k) = N := by
        simp only [z',sum_add_distrib,hu]
        omega
      have hw' : W q' z' = fun i => w i - p i + L u i := by
        funext i
        simp only [W,q',z',w,L,Nat.cast_add,add_div]
        ring
      let t := 10*Real.sqrt k/(N:ℝ)
      have hdiff : |F (W q' z') A - F w A| ≤ t ∧ ∀ c, a - t ≤ F (W q' z') (M c) := by
        rw [hw']
        exact resample A w p (L u) P a t hs hi
          (fun i h => ⟨ho i h,by simp [L,hout i h]⟩)
          (fun i => by
            rw [← show W q' z' i = w i - p i + L u i from congrFun hw' i]
            exact add_nonneg (hq' i) (by unfold L; positivity)) hl hdeg hmin
      obtain ⟨y,hy,hy1,hy2⟩ :=
        ih (m-k) (by omega) q' z' (a-t) hq' hq1' hz' hdiff.2
      have herr : t + E (m-k) ≤ E m := error_step m k hk hkm N hN
      refine ⟨y,hy,?_,fun c => le_trans ?_ (hy2 c)⟩
      · exact (abs_sub_le _ (F (W q' z') A) _).trans
          ((add_le_add hy1 hdiff.1).trans (by rw [add_comm]; exact herr))
      · linarith only [herr]
  have hW : W v (fun _ => 0) = v := by funext i; simp [W,L]
  have h := aux N v (fun _ => 0) b hv.1 (by rw [hv.2,div_self hN.ne']) (by simp)
    (by rw [hW]; exact hb)
  rw [hW] at h
  exact h
end Batch

-- Give vertex i exactly z i interchangeable copies. A cut on the copies
-- gives a fractional cut whose two masses sum to the old vertex mass.
theorem uniform_clones {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (z : V → ℕ) (N : ℕ) (b p t : ℝ) (hN : 0 < N)
    (hz : ∑ i, z i = N)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∀ i j, A i j = A j i)
    (ht : ∀ i j l, A i j * A j l * A i l = 0)
    (hp : |(∑ i, (z i:ℝ)/N * ∑ j, (z j:ℝ)/N * A i j) - p| ≤ t)
    (hb : ∀ c : V → Bool, b ≤ ∑ i, (z i:ℝ)/N * ∑ j, (z j:ℝ)/N *
      (if c i = c j then A i j else 0)) :
    ∃ e : Fin N → Fin N → Fin 2, (∀ i j, (e i j).val = (e j i).val) ∧
      (∀ i j l, (e i j).val * (e j l).val * (e i l).val = 0) ∧
      |((∑ i, ∑ j, (e i j).val : ℕ):ℝ)/(N:ℝ)^2 - p| ≤ t ∧
      ∀ f : Fin N → Bool, b ≤
        ((∑ i, ∑ j, if f i = f j then (e i j).val else 0 : ℕ):ℝ)/(N:ℝ)^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hcard : Fintype.card (Σ i, Fin (z i)) = N := by
    simp only [Fintype.card_sigma,Fintype.card_fin,hz]
  let u : (Σ i, Fin (z i)) ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let a (x : Fin N) := (u.symm x).1
  let e (x y : Fin N) : Fin 2 := if A (a x) (a y) = 1 then 1 else 0
  have he (x y : Fin N) : ((e x y).val:ℝ) = A (a x) (a y) := by
    rcases hA (a x) (a y) with h|h <;> simp [e,h]
  let mass (r : Fin N → ℝ) (i : V) := ∑ j : Fin (z i), r (u ⟨i,j⟩)
  have push (r : Fin N → ℝ) (g : V → ℝ) :
      (∑ i, mass r i * g i) = ∑ x, r x * g (a x) := by
    rw [← Equiv.sum_comp u (fun x => r x * g (a x)),Fintype.sum_sigma]
    simp only [mass,sum_mul,a,Equiv.symm_apply_apply]
  have push₂ (r : Fin N → ℝ) :
      (∑ i, mass r i / N * ∑ j, mass r j / N * A i j) =
        (∑ x, r x * ∑ y, r y * A (a x) (a y)) / (N:ℝ)^2 := by
    have h : (∑ i, mass r i * ∑ j, mass r j * A i j) =
        ∑ x, r x * ∑ y, r y * A (a x) (a y) := by
      rw [push r (fun i => ∑ j, mass r j * A i j)]
      apply sum_congr rfl
      intro x _
      rw [push r (A (a x))]
    rw [← h]
    simp only [mul_sum,sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have one (i : V) : mass (fun _ => 1) i = z i := by simp [mass]
  refine ⟨e,?_,?_,?_,?_⟩
  · intro i j
    have h := (he i j).trans ((hs _ _).trans (he j i).symm)
    exact_mod_cast h
  · intro i j l
    have h := ht (a i) (a j) (a l)
    rw [← he,← he,← he] at h
    exact_mod_cast h
  · have h := push₂ (fun _ => 1)
    simp only [one,one_mul] at h
    simpa only [Nat.cast_sum,he,← h] using hp
  intro f
  let r (s : Bool) (x : Fin N) : ℝ := if f x = s then 1 else 0
  have hr (s i) : 0 ≤ mass (r s) i / (N:ℝ) := by
    apply div_nonneg _ hn.le
    apply sum_nonneg
    intro j _
    unfold r
    split
    · exact zero_le_one
    · exact le_rfl
  have hparts (i : V) :
      mass (r true) i / N + mass (r false) i / N = (z i:ℝ)/N := by
    rw [← add_div,← one i]
    unfold mass
    rw [← sum_add_distrib]
    apply congrArg (fun v : ℝ => v / N)
    apply sum_congr rfl
    intro j _
    cases hf : f (u ⟨i,j⟩) <;> simp [r,hf]
  have hdiag (i : V) : A i i = 0 := by
    rcases hA i i with h|h
    · exact h
    · simpa [h] using ht i i i
  have h := hex_fractional A (fun i => (z i:ℝ)/N) b hdiag
    (fun i => div_nonneg (Nat.cast_nonneg _) hn.le) hb _ _ (hr true) (hr false) hparts
  rw [push₂,push₂,← add_div] at h
  refine h.trans_eq (congrArg (fun v : ℝ => v / (N:ℝ)^2) ?_)
  simp only [mul_sum,← sum_add_distrib,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,he]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  cases hx : f x <;> cases hy : f y <;> simp [r,hx,hy]

theorem grid_identity {V : Type} [Fintype V] (z : V → ℕ) (D : ℕ) (M : V → V → ℕ) :
    (∑ i, ((z i:ℝ)/D) * ∑ j, ((z j:ℝ)/D) * M i j) =
      ((∑ i, z i * ∑ j, z j * M i j : ℕ) : ℝ)/(D:ℝ)^2 := by
  simp only [Nat.cast_sum,Nat.cast_mul,div_mul_eq_mul_div,← sum_div,
    mul_div_assoc',sq]
  ring

-- Sample stable cuts on the positive support and clear the denominators.
set_option maxHeartbeats 750000 in
theorem natural_law {V : Type} [Fintype V] [DecidableEq V] (e : V → V → ℕ)
    (z : V → ℕ) (k D : ℕ) (B : ℝ)
    (he : ∀ i j, e i j = 0 ∨ e i j = 1) (hs : ∀ i j, e i j = e j i)
    (ht : ∀ i j l, e i j * e j l * e i l = 0) (hz : (∑ i,z i) = D)
    (hk : 2 ≤ k) (hD : 0 < D)
    (hB : B ≤ 1)
    (hall : ∀ (U : Type) [Fintype U] (D : U → U → ℝ) (z : U → ℝ),
      (∀ i j, D i j = 0 ∨ D i j = 1) → (∀ i j, D i j = D j i) →
      (∀ i j k, D i j * D j k * D i k = 0) → (∀ i, 0 ≤ z i) →
      ∃ c : U → Bool, (∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
        ≤ B * (∑ i, z i)^2)
    (hlo : ∀ c : V → Bool, B - 2/(k:ℝ)^2 ≤
      ((∑ i, z i * ∑ j, z j * (if c i = c j then e i j else 0) : ℕ):ℝ)/(D:ℝ)^2) :
    let F (c : V → Bool) := ∑ i, z i * ∑ j, z j * (if c i = c j then e i j else 0)
    ∃ r : Fin (k^2) → V → Bool,
    (∀ a f, k * F (r a) ≤ k * F f +
      4*D * ∑ i, if r a i = f i then 0 else z i) ∧
    (∀ s : V → Bool, k^4 * (∑ i, z i * ∑ j, z j *
      (if s i = true ∧ s j = true then e i j else 0)) ≤ 16*D^2 →
      ∀ f, D * (∑ a, min
        (∑ i, if s i = true ∧ r a i = true then z i else 0)
        (∑ i, if s i = true ∧ r a i = false then z i else 0)) ≤ k * (k * F f + 9*D^2)) := by
  let F (c : V → Bool) := ∑ i, z i * ∑ j, z j * (if c i = c j then e i j else 0)
  let A i j : ℝ := e i j
  let w i := (z i:ℝ)/D
  let b : ℝ := B - 2/(k:ℝ)^2
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith only [hk2]
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hA (i j) : A i j = 0 ∨ A i j = 1 := by unfold A; exact_mod_cast he i j
  have hsA (i j) : A i j = A j i := congrArg (Nat.cast : ℕ → ℝ) (hs i j)
  have htA (i j l) : A i j * A j l * A i l = 0 := by unfold A; exact_mod_cast ht i j l
  have hw : w ∈ stdSimplex ℝ V := by
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hd.le,?_⟩
    simp only [w,← sum_div,← Nat.cast_sum,hz,div_self hd.ne']
  have ident (c : V → Bool) :
      (∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0)) = (F c : ℝ)/(D:ℝ)^2 := by
    simpa only [Nat.cast_ite,Nat.cast_zero,A,w,F] using
      grid_identity z D (fun i j => if c i = c j then e i j else 0)
  have hl (c : V → Bool) : b ≤ ∑ i, w i * ∑ j, w j * (if c i = c j then A i j else 0) :=
    (hlo c).trans_eq (ident c).symm
  have ht1 : 2/(k:ℝ) ≤ 1 := (div_le_one hk0).mpr hk2
  have hgap : B-b ≤ (2/(k:ℝ))^2 := by
    rw [div_pow]
    unfold b
    rw [sub_sub_cancel]
    apply div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  obtain ⟨q,hq,hstable,hset⟩ :=
    control_sparse A w b B (2/k) hA hsA htA hw hl (by positivity) ht1 hB hgap hall
  classical
  let C := {c : V → Bool // 0 < q c}
  let p (i : C) := q i.val
  have hrestrict (f : (V → Bool) → ℝ) :
      (∑ i : C, p i * f i.val) = ∑ i, q i * f i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < q i)]
    have hz' (i : {j // ¬ 0 < q j}) : q i.val = 0 :=
      le_antisymm (le_of_not_gt i.property) (hq.1 i.val)
    simp only [hz',zero_mul,sum_const_zero,add_zero]
    rfl
  have hp1 : (∑ i, p i) = 1 := by
    simpa only [mul_one,hq.2] using hrestrict (fun _ => 1)
  have ht' : 1 ≤ ((k^2 : ℕ):ℝ)*(1/(k:ℝ))^2 := by
    rw [Nat.cast_pow,← mul_pow,mul_one_div,div_self hk0.ne',one_pow]
  obtain ⟨g,hg⟩ := sample_cuts w (fun i : C => i.val) p (k^2) (1/(k:ℝ))
    hw.1 hw.2 (fun i => hq.1 _) hp1 (by positivity) ht'
  let r (a : Fin (k^2)) := (g a).val
  refine ⟨r,?_,?_⟩
  · intro a f
    let c := r a
    let d := ∑ i, if c i = f i then 0 else z i
    have hdist : (∑ i, if c i = f i then 0 else w i) = (d:ℝ)/D := by
      simp only [d, w, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_div, ite_div, zero_div]
    have h := hstable c (g a).property f
    rw [ident,ident,hdist] at h
    have h' : (k:ℝ) * (F c:ℝ) ≤ k * (F f:ℝ) + 4 * D * (d:ℝ) := by
      field_simp at h
      linarith only [h]
    exact_mod_cast h'
  · intro s hsp f
    let Q := ∑ i, z i * ∑ j, z j * (if s i = true ∧ s j = true then e i j else 0)
    have hQi : (∑ i, w i * ∑ j, w j * (if s i = true ∧ s j = true then A i j else 0)) =
        (Q:ℝ)/(D:ℝ)^2 := by
      simpa only [Nat.cast_ite,Nat.cast_zero,A,w,Q] using
        grid_identity z D (fun i j => if s i = true ∧ s j = true then e i j else 0)
    have hsp' : (Q:ℝ)/(D:ℝ)^2 ≤ (2/(k:ℝ))^4 := by
      have h : (k:ℝ)^4 * Q ≤ 16 * (D:ℝ)^2 := by exact_mod_cast hsp
      rw [div_pow]
      apply (div_le_div_iff₀ (pow_pos hd 2) (pow_pos hk0 4)).mpr
      linarith only [h]
    let M (c : V → Bool) := min (∑ i, if s i = true ∧ c i = true then z i else 0)
      (∑ i, if s i = true ∧ c i = false then z i else 0)
    let m (c : V → Bool) := (M c:ℝ)/D
    have hmi (c : V → Bool) : min (∑ i, if s i = true ∧ c i = true then w i else 0)
        (∑ i, if s i = true ∧ c i = false then w i else 0) = m c := by
      unfold m M
      rw [Nat.cast_min,← min_div_div_right hd.le]
      simp only [w,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_div,ite_div,zero_div]
    have h := hset s (hQi.le.trans hsp')
    simp_rw [hmi] at h
    have hbound : (∑ c, q c * m c) ≤ (F f:ℝ)/(D:ℝ)^2 + 4*(2/(k:ℝ)) :=
      h.trans (add_le_add_left (hlo f) _)
    let S := ∑ a, M (r a)
    have hS : (∑ a, m (r a)) = (S:ℝ)/D := by
      simp only [m,S,← sum_div,Nat.cast_sum]
    have hv : (∑ a, m (r a)) ≤ ((k^2 : ℕ):ℝ) *
        ((∑ i : C, p i * m i.val) + 1/(k:ℝ)/2) := by
      have hg' := hg s
      simp_rw [hmi] at hg'
      exact hg'
    rw [hS,hrestrict m,Nat.cast_pow] at hv
    have h' := hv.trans (mul_le_mul_of_nonneg_left (add_le_add_left hbound _) (sq_nonneg _))
    have hfin : (D:ℝ) * S ≤ k * ((k:ℝ) * F f + 9*(D:ℝ)^2) := by
      field_simp at h'
      linarith only [h',mul_nonneg hk0.le (sq_nonneg (D:ℝ))]
    exact_mod_cast hfin

-- A finite test rules out every sufficiently good approximation in its interior density range.
set_option maxHeartbeats 900000 in
theorem finite_test {U : Type} [Fintype U] (D : U → U → ℝ) (z : U → ℝ) (a B : ℝ)
    (k ll ld ul ud : ℕ)
    (hD : ∀ i j, D i j = 0 ∨ D i j = 1) (hsD : ∀ i j, D i j = D j i)
    (htD : ∀ i j k, D i j * D j k * D i k = 0) (hz : z ∈ stdSimplex ℝ U)
    (hloD : ∀ c : U → Bool, a ≤ ∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
    (hB : 2/25 < B) (hu : B ≤ 1) (hk : 2 ≤ k) (ha : B - 1/(k:ℝ)^2 < a)
    (hd : ∀ i, 4/25 ≤ ∑ j, z j * D i j)
    (hall : ∀ (U : Type) [Fintype U] (D : U → U → ℝ) (z : U → ℝ),
      (∀ i j, D i j = 0 ∨ D i j = 1) → (∀ i j, D i j = D j i) →
      (∀ i j k, D i j * D j k * D i k = 0) → (∀ i, 0 ≤ z i) →
      ∃ c : U → Bool, (∑ i, z i * ∑ j, z j * (if c i = c j then D i j else 0))
        ≤ B * (∑ i, z i)^2)
    (hband : ∀ x : ℝ, |x - (∑ i, z i * ∑ j, z j * D i j)| ≤ 1/(k:ℝ)^2 →
      (ll:ℝ) ≤ ld*x ∧ ud*x ≤ (ul:ℝ))
    (N : ℕ) (hNeq : N = 2500*k^4)
    (test :
    let V := Fin N
    ∀ A : V → V → Fin 2,
    let e i j := (A i j).val
    let p := ∑ i, ∑ j, e i j
    let F (c : V → Bool) := ∑ i, ∑ j, if c i = c j then e i j else 0
    (∀ i j, e i j = e j i) → (∀ i j l, e i j * e j l * e i l = 0) →
    ll * N^2 ≤ ld * p → ud * p ≤ ul * N^2 →
    ∀ r : Fin (k^2) → V → Bool,
    (∀ a f, k * F (r a) ≤ k * F f +
      4*N * ∑ i, if r a i = f i then 0 else 1) →
    (∀ s : V → Bool, k^4 * (∑ i, ∑ j,
      if s i = true ∧ s j = true then e i j else 0) ≤ 16*N^2 →
      ∀ f, N * (∑ a, min
        (∑ i, if s i = true ∧ r a i = true then 1 else 0)
        (∑ i, if s i = true ∧ r a i = false then 1 else 0)) ≤ k * (k * F f + 9*N^2)) →
    ∃ c, 25*k^2 * F c + 50*N^2 ≤ 2*k^2 * N^2) : False := by
  classical
  have hk0 : 0 < k := by omega
  have hk1 : (0:ℝ) < k := by exact_mod_cast hk0
  have hN0 : 0 < N := by rw [hNeq]; positivity
  have hN : (0:ℝ) < N := by exact_mod_cast hN0
  have hprec : 50*Real.sqrt N/(N:ℝ) = 1/(k:ℝ)^2 := by
    have hn : (N:ℝ) = (50*(k:ℝ)^2)^2 := by
      rw [hNeq,Nat.cast_mul,Nat.cast_pow]
      norm_num
      ring
    rw [hn, Real.sqrt_sq (by positivity)]
    field_simp
  obtain ⟨y,hy,hp0,hc0⟩ := Batch.uniform_grid D z a N hD hsD htD hz hd hloD hN
  rw [hprec] at hp0
  simp only [hprec] at hc0
  obtain ⟨E,hes,het,hp,hc⟩ := uniform_clones D y N _ _ _ hN0 hy hD hsD htD hp0 hc0
  let e (i j : Fin N) := (E i j).val
  let p := ∑ i, ∑ j, e i j
  have hb' := hband ((p:ℝ)/(N:ℝ)^2) hp
  have hl : ll * N^2 ≤ ld * p := by
    have h := hb'.1
    rw [← mul_div_assoc] at h
    exact_mod_cast (le_div_iff₀ (pow_pos hN 2)).mp h
  have hh : ud * p ≤ ul * N^2 := by
    have h := hb'.2
    rw [← mul_div_assoc] at h
    exact_mod_cast (div_le_iff₀ (pow_pos hN 2)).mp h
  have he (i j) : e i j = 0 ∨ e i j = 1 := by
    have hj : e i j < 2 := (E i j).isLt
    omega
  let F (c : Fin N → Bool) := ∑ i, ∑ j, if c i = c j then e i j else 0
  have hlow (c) : B - 2/(k:ℝ)^2 ≤ (F c:ℝ)/(N:ℝ)^2 := by
    refine le_trans ?_ (hc c)
    rw [show (2:ℝ)/(k:ℝ)^2 = 1/(k:ℝ)^2 + 1/(k:ℝ)^2 by ring]
    linarith only [ha]
  have H := natural_law e (fun _ => 1) k N B he hes het (by simp) hk hN0 hu hall
    (fun c => by simpa only [one_mul] using hlow c)
  simp only [one_mul] at H
  obtain ⟨r,hst,hset⟩ := H
  have hexcut : ∃ c : Fin N → Bool, 25*k^2 * F c + 50*N^2 ≤ 2*k^2 * N^2 :=
    test E hes het hl hh r hst hset
  obtain ⟨c,hc'⟩ := hexcut
  have ht' : 25*(k:ℝ)^2 * F c + 50*(N:ℝ)^2 ≤ 2*(k:ℝ)^2 * (N:ℝ)^2 := by
    exact_mod_cast hc'
  have hlim : (F c:ℝ)/(N:ℝ)^2 ≤ 2/25 - 2/(k:ℝ)^2 := by
    field_simp
    linarith only [ht']
  exact hB.not_ge (sub_le_sub_iff_right _ |>.mp ((hlow c).trans hlim))

theorem low_interval (p : ℝ) (k : ℕ) (hk : 100 ≤ k) (hl : 19/100 < p) (hu : p ≤ 7/25)
    (x : ℝ) (hx : |x-p| ≤ 1/(k:ℝ)^2) :
    ((1899:ℕ):ℝ) ≤ ((10000:ℕ):ℝ)*x ∧ ((10000:ℕ):ℝ)*x ≤ ((2801:ℕ):ℝ) := by
  have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
  have h : 1/(k:ℝ)^2 ≤ 1/((100:ℝ))^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hk' _)
  obtain ⟨hl',hu'⟩ := abs_le.mp (hx.trans h)
  norm_num
  constructor <;> linarith only [hl,hu,hl',hu']

theorem high_interval (p : ℝ) (k : ℕ) (hk : 5000 ≤ k) (hl : ¬ p ≤ 7/25)
    (hu : p < 2/5 - 1/10^7) (x : ℝ) (hx : |x-p| ≤ 1/(k:ℝ)^2) :
    ((2799:ℕ):ℝ) ≤ ((10000:ℕ):ℝ)*x ∧
      ((20000000:ℕ):ℝ)*x ≤ ((7999999:ℕ):ℝ) := by
  have hk' : (5000:ℝ) ≤ k := by exact_mod_cast hk
  have h : 1/(k:ℝ)^2 ≤ 1/((5000:ℝ))^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hk' _)
  obtain ⟨hl',hu'⟩ := abs_le.mp (hx.trans h)
  norm_num
  constructor <;> linarith only [hl,hu,hl',hu']

-- The unknown scale in each task precedes all graph and distribution quantifiers.
def H1 : Prop := ∃ k : ℕ, 100 ≤ k ∧
    let N := 2500*k^4
    let V := Fin N
    ∀ A : V → V → Fin 2,
    let e i j := (A i j).val
    let p := ∑ i, ∑ j, e i j
    let F (c : V → Bool) := ∑ i, ∑ j, if c i = c j then e i j else 0
    (∀ i j, e i j = e j i) → (∀ i j l, e i j * e j l * e i l = 0) →
    1899 * N^2 ≤ 10000 * p → 10000 * p ≤ 2801 * N^2 →
    ∀ r : Fin (k^2) → V → Bool,
    (∀ a f, k * F (r a) ≤ k * F f +
      4*N * ∑ i, if r a i = f i then 0 else 1) →
    (∀ s : V → Bool, k^4 * (∑ i, ∑ j,
      if s i = true ∧ s j = true then e i j else 0) ≤ 16*N^2 →
      ∀ f, N * (∑ a, min
        (∑ i, if s i = true ∧ r a i = true then 1 else 0)
        (∑ i, if s i = true ∧ r a i = false then 1 else 0)) ≤ k * (k * F f + 9*N^2)) →
    ∃ c, 25*k^2 * F c + 50*N^2 ≤ 2*k^2 * N^2

def H2 : Prop := ∃ k : ℕ, 5000 ≤ k ∧
    let N := 2500*k^4
    let V := Fin N
    ∀ A : V → V → Fin 2,
    let e i j := (A i j).val
    let p := ∑ i, ∑ j, e i j
    let F (c : V → Bool) := ∑ i, ∑ j, if c i = c j then e i j else 0
    (∀ i j, e i j = e j i) → (∀ i j l, e i j * e j l * e i l = 0) →
    2799 * N^2 ≤ 10000 * p → 20000000 * p ≤ 7999999 * N^2 →
    ∀ r : Fin (k^2) → V → Bool,
    (∀ a f, k * F (r a) ≤ k * F f +
      4*N * ∑ i, if r a i = f i then 0 else 1) →
    (∀ s : V → Bool, k^4 * (∑ i, ∑ j,
      if s i = true ∧ s j = true then e i j else 0) ≤ 16*N^2 →
      ∀ f, N * (∑ a, min
        (∑ i, if s i = true ∧ r a i = true then 1 else 0)
        (∑ i, if s i = true ∧ r a i = false then 1 else 0)) ≤ k * (k * F f + 9*N^2)) →
    ∃ c, 25*k^2 * F c + 50*N^2 ≤ 2*k^2 * N^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389646.main := by
  classical
  intro h₁ h₂
  apply reduce_to_weights
  apply boundary_bound
  intro B hB hu hall
  obtain ⟨k,hk,tk⟩ := h₁
  obtain ⟨r,hr,tr⟩ := h₂
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let l := max (2/25) (max (B-(1/(k:ℝ)^2)) (B-(1/(r:ℝ)^2)))
  have hl : l < B := max_lt hB (max_lt (sub_lt_self _ (by positivity))
    (sub_lt_self _ (by positivity)))
  refine ⟨l,hl,?_⟩
  intro U inst D z y hD hsD htD hz hly hy
  obtain ⟨V,iv,A,w,b,hA,hs,ht,_,hw,hw',hlb,hlo,hhi,_⟩ :=
    critical_graph D z l y hD hsD htD hz hly hy
  have hb : 2/25 < b := (le_max_left _ _).trans_lt hlb
  have ⟨hk0,hr0⟩ := max_lt_iff.mp ((le_max_right _ _).trans_lt hlb)
  let M (c : V → Bool) i j := if c i = c j then A i j else 0
  have hm (c : V → Bool) (i j) : M c i j = M c j i := by
    simp only [M,hs i j,eq_comm (a := c i)]
  have hmn (c : V → Bool) (i j) : 0 ≤ M c i j := by
    exact ite_nonneg (by rcases hA i j with h | h <;> simp [h]) le_rfl
  have hdiag (i : V) : A i i = 0 := by
    rcases hA i i with h | h
    · exact h
    · simpa [h] using ht i i i
  obtain ⟨q,hq,hopt,hrow⟩ :=
    optimal_mix M w b hm hmn hw'.1 hw'.2 (by linarith) hlo hhi
  have hd := degree_floor A w b q hs hdiag hlo hq hopt hrow
  have hd' := TripleCut.edge_floor A w b hA hs ht hw hw'.2 hb hlo q hq
    (fun i => hrow i (hw i)) hdiag (fun i => hd i (hw i))
  have hc := density_gap A w b hA hs ht hw' hb hlo (fun i => hd i (hw i))
  have hfloor (i) : 4/25 ≤ ∑ j, w j * A i j := by linarith only [hd i (hw i),hb]
  by_cases he : (∑ i, w i * ∑ j, w j * A i j) ≤ 7/25
  · exact finite_test A w b B k 1899 10000 2801 10000 hA hs ht hw' hlo hB hu (by omega) hk0 hfloor hall
      (low_interval _ k hk hd' he) _ rfl tk
  · exact finite_test A w b B r 2799 10000 7999999 20000000
      hA hs ht hw' hlo hB hu (by omega) hr0 hfloor hall
      (high_interval _ r hr he hc) _ rfl tr

end OMA.R_oeis_a389646_R2
