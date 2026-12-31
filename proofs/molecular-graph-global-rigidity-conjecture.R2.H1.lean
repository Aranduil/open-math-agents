import OMAReductions.R_molecular_graph_global_rigidity_conjecture_R2
import Mathlib

/-!
# Molecular global rigidity for squares with a vertex ordering

Let G be a finite simple graph on at least five vertices with minimum degree at least two.
Suppose the vertices can be ordered so that in G² the initial four form a clique and
each later vertex has at least three earlier neighbours. Then G² is globally rigid in
ℝ³ if and only if G² is 4-connected and G is highly 6/5-tree-connected.

## Scope

This proves H1 of R2. It settles neither H2 nor the full conjecture.

## Credit

Jordán and Tanigawa, Globally rigid powers of graphs (2022), proved necessity in
general and sufficiency when G is 3-edge-connected. The family here overlaps with
theirs, for instance on complete graphs of order at least five.
The connectivity obstruction is due to Hendrickson, Conditions for Unique Graph
Realizations (1992). Tanigawa, Sufficient Conditions for the Global Rigidity of
Graphs (2014 preprint, Lemma 4.1), gave a vertex removal criterion using completion
of a neighbourhood. Here the distance equalities for that step are proved directly.
The proof reuses Lean lemmas on generic frameworks from Katsurado’s R1, including
the differential basis construction credited there to the proof of mo-300429.
No priority is claimed.

## Outline

Turn the permutation into a sequence of vertex sets starting with a four-clique.
Reflection across a plane through a small separator gives the connectivity obstruction.
For each nontrivial partition, count crossing edges in G and parts met by vertex sets.
Find a good set whose closed neighbourhood contains the clique and is closed under the
ordering rule. This covers G, and the degree bound forces the set itself to cover G.
For sufficiency, align the two placements on the clique and differentiate squared distances.
Under 4-connectivity, work backwards through the order, completing each removed vertex’s
neighbourhood in the graph of equal distances. Four fixed neighbours determine the vertex.
-/

namespace MolOrder

open OMA.S_molecular_graph_global_rigidity_conjecture
open scoped RealInnerProductSpace Matrix
open Finset

variable {n : ℕ}

/-- Grow a vertex set from a seed by adding vertices with three distinct neighbours already present. -/
inductive Grows (F : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Finset (Fin n) → Prop
  | start : Grows F T T
  | step {U : Finset (Fin n)} {v : Fin n} (prev : Grows F T U) (hv : v ∉ U)
      (a : Fin 3 ↪ Fin n) (ha : ∀ i, a i ∈ U) (hadj : ∀ i, F.Adj v (a i)) :
      Grows F T (insert v U)

/-- A fixed four-clique followed by additions with at least three earlier neighbors. -/
def ThreeOrder (F : SimpleGraph (Fin n)) : Prop :=
  ∃ T : Finset (Fin n), T.card = 4 ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → F.Adj i j) ∧ Grows F T Finset.univ

open scoped Classical in
/-- The vertices in positions below k give the successive sets in the construction. -/
lemma threeOrder_of_permutation {F : SimpleGraph (Fin n)} (hn : 4 ≤ n) (σ : Fin n ≃ Fin n)
    (hc : ∀ i j : Fin n, i.val < 4 → j.val < 4 → i ≠ j → F.Adj (σ i) (σ j))
    (hl : ∀ i : Fin n, 4 ≤ i.val →
      3 ≤ (univ.filter fun j => j < i ∧ F.Adj (σ i) (σ j)).card) :
    ThreeOrder F := by
  let U (k : ℕ) := univ.filter fun x : Fin n => (σ.symm x).val < k
  have mem (k : ℕ) (x : Fin n) : x ∈ U k ↔ (σ.symm x).val < k := by simp [U]
  have step (k : ℕ) (hk : k < n) : U (k + 1) = insert (σ ⟨k,hk⟩) (U k) := by
    ext x
    rw [mem, mem_insert, mem, ← σ.symm.injective.eq_iff, σ.symm_apply_apply, Fin.ext_iff]
    change (σ.symm x).val < k + 1 ↔ (σ.symm x).val = k ∨ (σ.symm x).val < k
    omega
  have fresh (i : Fin n) : σ i ∉ U i.val := by simp [U]
  have size (k : ℕ) (hk : k ≤ n) : (U k).card = k := by
    induction k with
    | zero => simp [U]
    | succ k ih =>
      rw [step k hk, card_insert_of_notMem (fresh ⟨k,hk⟩), ih (by omega)]
  refine ⟨U 4, size 4 hn, ?_, ?_⟩
  · intro x hx y hy hxy
    simpa using hc (σ.symm x) (σ.symm y) ((mem _ _).mp hx) ((mem _ _).mp hy)
      (σ.symm.injective.ne hxy)
  have grow (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ n) : Grows F (U 4) (U k) := by
    induction k, lo using Nat.le_induction with
    | base => exact .start
    | succ k lo ih =>
      let i : Fin n := ⟨k, hi⟩
      obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (hl i lo)
      let b := (B.orderEmbOfFin hcard).toEmbedding
      have hb (t) : b t < i ∧ F.Adj (σ i) (σ (b t)) :=
        (mem_filter.mp (hB (orderEmbOfFin_mem _ _ t))).2
      rw [step k hi]
      refine .step (ih (by omega)) (fresh i) (b.trans σ.toEmbedding) ?_ (fun t => (hb t).2)
      intro t
      change σ (b t) ∈ U k
      rw [mem, σ.symm_apply_apply]
      exact (hb t).1
  have full : U n = univ := by
    ext x
    exact iff_of_true ((mem n x).mpr (σ.symm x).isLt) (mem_univ x)
  rw [← full]
  exact grow n hn le_rfl

open Cardinal in
/-- Choose a countable independent family from a real transcendence basis. -/
lemma independent_sample (ι : Type) [Countable ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  let f := (Subtype.val : s → ℝ)
  have : Infinite s := by
    constructor
    intro hfin
    have hcard : Cardinal.mk (MvPolynomial s ℚ) ≤ ℵ₀ :=
      MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    have hA : Cardinal.mk (Algebra.adjoin ℚ (Set.range f)) ≤ ℵ₀ :=
      (Cardinal.mk_congr hs.1.aevalEquiv.toEquiv).symm.le.trans hcard
    let : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range f)) ℝ := hs.isAlgebraic
    exact (aleph0_lt_mk_iff.mpr (inferInstance : Uncountable ℝ)).not_ge
      ((Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range f)) ℝ).trans
        (max_le hA le_rfl))
  obtain ⟨e⟩ := (Cardinal.le_def ι s).mp (mk_le_aleph0.trans (aleph0_le_mk s))
  exact ⟨f ∘ e, hs.1.comp e e.injective⟩

/-- The quantifier over generic placements is not vacuous. -/
lemma generic_exists (n : ℕ) : ∃ p : Fin n → EuclideanSpace ℝ (Fin 3), IsGeneric p := by
  obtain ⟨x,hx⟩ := independent_sample (Fin n × Fin 3)
  exact ⟨fun i => WithLp.toLp 2 (fun j => x (i,j)), hx⟩

/-- At a generic placement, a rational polynomial in the coordinates which vanishes
must vanish at every specialization. -/
lemma specialize_zero {ι R : Type} [CommRing R] [Algebra ℚ R] {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (P : MvPolynomial ι ℚ) (h : MvPolynomial.aeval x P = (0 : ℝ)) (y : ι → R) :
    MvPolynomial.aeval y P = (0 : R) := by
  rw [hx.eq_zero_of_aeval_eq_zero P h, map_zero]

/-- At a generic placement the three differences from one vertex of a
tetrahedron to the others have no common nonzero normal. -/
lemma generic_normal {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (a : Fin n) (b : Fin 3 → Fin n) (hb : Function.Injective b) (ha : ∀ i, b i ≠ a)
    (z : EuclideanSpace ℝ (Fin 3)) (hz : ∀ i, ⟪p (b i) - p a, z⟫ = 0) : z = 0 := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => p (b i) j - p a j
  have hdet : M.det ≠ 0 := by
    intro hd
    let A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n × Fin 3) ℚ) :=
      Matrix.of fun i j => MvPolynomial.X (b i, j) - MvPolynomial.X (a,j)
    let x := fun c : Fin n × Fin 3 => p c.1 c.2
    let y := fun c : Fin n × Fin 3 => if c.1 = b c.2 then (1 : ℝ) else 0
    have hx : (MvPolynomial.aeval x).mapMatrix A = M := by
      ext i j
      simp [A, M, x, AlgHom.mapMatrix_apply]
    have hy : (MvPolynomial.aeval y).mapMatrix A = 1 := by
      ext i j
      simp [A, y, AlgHom.mapMatrix_apply, Matrix.one_apply, hb.eq_iff, (ha j).symm]
    have h := specialize_zero (x := x) hp A.det (by rw [AlgHom.map_det, hx, hd]) y
    rw [AlgHom.map_det, hy, Matrix.det_one] at h
    exact one_ne_zero h
  have hzero : M *ᵥ z.ofLp = 0 := by
    funext i
    simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Real.inner_apply, mul_comm]
      using hz i
  have hh := Matrix.eq_zero_of_mulVec_eq_zero hdet hzero
  ext j
  exact congrFun hh j

/-- Reflecting one of two off-plane points changes their distance,
even if both lie on the same side of the plane. -/
lemma reflect_changes (z u v : EuclideanSpace ℝ (Fin 3)) (hz : z ≠ 0)
    (hu : ⟪u, z⟫ ≠ 0) (hv : ⟪v, z⟫ ≠ 0) :
    dist ((ℝ ∙ z)ᗮ.reflection u) v ≠ dist u v := by
  intro he
  have h := congrArg (fun t : ℝ => t^2) he
  simp only [dist_eq_norm, norm_sub_sq_real, LinearIsometryEquiv.norm_map] at h
  have hh : ⟪(ℝ ∙ z)ᗮ.reflection u, v⟫ = ⟪u, v⟫ := by linarith
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      inner_neg_left, inner_sub_left, two_smul, inner_add_left, real_inner_smul_left,
      real_inner_comm u z, real_inner_comm v z] at hh
  simp only [RCLike.ofReal_real_eq_id,id_eq] at hh
  have hprod : (⟪u, z⟫ / ‖z‖^2) * ⟪v, z⟫ = 0 := by linarith
  exact mul_ne_zero (div_ne_zero hu (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))) hv hprod

/-- Any two vectors in three-space have a common nonzero normal. -/
lemma common_normal (x y : EuclideanSpace ℝ (Fin 3)) :
    ∃ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 ∧ ⟪x,z⟫ = 0 ∧ ⟪y,z⟫ = 0 := by
  classical
  let V := Submodule.span ℝ (↑({x, y} : Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))
  have hlt : V ≠ ⊤ := by
    have hV : Module.finrank ℝ V ≤ 2 := by
      have hf := finrank_span_finset_le_card (R := ℝ)
        ({x, y} : Finset (EuclideanSpace ℝ (Fin 3)))
      have hc := Finset.card_insert_le (x)
        ({y} : Finset (EuclideanSpace ℝ (Fin 3)))
      simpa [Set.finrank, V] using hf.trans (by simpa using hc : _ ≤ 2)
    intro ht
    rw [ht] at hV
    simp at hV
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Vᗮ ≠ ⊥ from fun h => hlt (Submodule.orthogonal_eq_bot_iff.mp h))
  have hb : ⟪x,z⟫ = 0 := hz _ (Submodule.subset_span (by simp))
  have hc : ⟪y,z⟫ = 0 := hz _ (Submodule.subset_span (by simp))
  exact ⟨z,hne,hb,hc⟩

/-- At a generic placement a triangle determines a mirror which fixes each of its vertices and
changes the distance between any two other vertices if only one is reflected. -/
lemma generic_mirror {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ R : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i j, dist (R i) (R j) = dist (p i) (p j)) ∧
      (∀ i ∈ ({a,b,c} : Finset (Fin n)), R i = p i) ∧
      ∀ i ∉ ({a,b,c} : Finset (Fin n)), ∀ j ∉ ({a,b,c} : Finset (Fin n)),
        dist (R i) (p j) ≠ dist (p i) (p j) := by
  classical
  obtain ⟨z,hne,hb,hc⟩ := common_normal (p b - p a) (p c - p a)
  have hoff (i : Fin n) (hi : i ∉ ({a,b,c} : Finset (Fin n))) : ⟪p i - p a,z⟫ ≠ 0 := by
    simp only [mem_insert, mem_singleton, not_or] at hi
    intro he
    apply hne
    refine generic_normal hp a ![b,c,i] ?_ ?_ z ?_
    · intro r t
      fin_cases r <;> fin_cases t <;> simp [hbc, hbc.symm, hi.2.1, hi.2.2, Ne.symm hi.2.1, Ne.symm hi.2.2]
    · intro r
      fin_cases r <;> simp [hab.symm,hac.symm,hi.1]
    · intro r
      fin_cases r
      · exact hb
      · exact hc
      · exact he
  let T := (ℝ ∙ z)ᗮ.reflection
  refine ⟨fun i => T (p i - p a) + p a, ?_, ?_, ?_⟩
  · intro i j
    rw [dist_add_right, T.isometry.dist_eq, dist_sub_right]
  · intro i hi
    have h : ⟪p i - p a,z⟫ = 0 := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp
      · exact hb
      · exact hc
    have hm := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h
    change T (p i - p a) + p a = p i
    rw [show T (p i - p a) = p i - p a from Submodule.reflection_mem_subspace_eq_self hm,
      sub_add_cancel]
  · intro i hi j hj he
    apply reflect_changes z _ _ hne (hoff i hi) (hoff j hj)
    rw [dist_sub_right, ← he]
    exact (dist_add_right (T (p i - p a)) (p j - p a) (p a)).symm.trans
      (by rw [sub_add_cancel])

/-- The connectivity obstruction holds for any simple graph, without a
minimum degree assumption or a graph-square assumption. -/
lemma four_connected (G : SimpleGraph (Fin n)) (hn : 5 ≤ n) (hr : IsGloballyRigid G) :
    IsFourConnected G := by
  classical
  refine ⟨hn, fun S hS => ?_⟩
  let U := (↑S : Set (Fin n))ᶜ
  let B := G.induce U
  obtain ⟨r,hrS⟩ := Finset.card_pos.mp
    (show 0 < Sᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨r, Finset.mem_compl.mp hrS⟩⟩ }
  change B.Reachable x y
  by_contra hxy
  have hne : x.val ≠ y.val := fun h => hxy (by
    have e : x = y := Subtype.ext h
    rw [e])
  let W := ({x.val,y.val} : Finset (Fin n))ᶜ
  have hsub : S ⊆ W := by
    intro i hi
    apply Finset.mem_compl.mpr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact x.property hi
    · exact y.property hi
  have hW : 3 ≤ W.card := by
    have htwo : ({x.val,y.val} : Finset (Fin n)).card = 2 := by simp [hne]
    unfold W
    rw [Finset.card_compl, Fintype.card_fin, htwo]
    omega
  obtain ⟨T, hST, hTW, ht⟩ := Finset.exists_subsuperset_card_eq hsub hS hW
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp ht
  have hxout : x.val ∉ ({a,b,c} : Finset (Fin n)) := fun h =>
    Finset.mem_compl.mp (hTW h) (by simp)
  have hyout : y.val ∉ ({a,b,c} : Finset (Fin n)) := fun h =>
    Finset.mem_compl.mp (hTW h) (by simp)
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨R,hiso,hfix,hmove⟩ := generic_mirror hp a b c hab hac hbc
  let C := fun i : Fin n => ∃ hi : i ∈ U, B.Reachable x ⟨i,hi⟩
  have hcross (i j : Fin n) (e : G.Adj i j) (hi : C i) (hj : ¬C j) : R j = p j := by
    apply hfix j
    apply hST
    by_contra hjS
    obtain ⟨hiU, hiR⟩ := hi
    have e' : B.Adj ⟨i,hiU⟩ ⟨j,hjS⟩ := e
    exact hj ⟨hjS,hiR.trans e'.reachable⟩
  let q := fun i => if C i then R i else p i
  have heq : ∀ i j, G.Adj i j → dist (q i) (q j) = dist (p i) (p j) := by
    intro i j e
    by_cases hi : C i <;> by_cases hj : C j
    · simpa only [q, if_pos hi, if_pos hj] using hiso i j
    · simpa only [q, if_pos hi, if_neg hj, hcross i j e hi hj] using hiso i j
    · simpa only [q, if_neg hi, if_pos hj, hcross j i e.symm hj hi] using hiso i j
    · simp only [q, if_neg hi, if_neg hj]
  have hx : C x.val := ⟨x.property, .rfl⟩
  have hy : ¬ C y.val := fun ⟨_,h⟩ => hxy h
  exact hmove _ hxout _ hyout (by simpa only [q, if_pos hx, if_neg hy] using hr p q hp heq x y)

section Differentials
open Module Polynomial TensorProduct KaehlerDifferential

variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-300429.lean#L458-L487 (via LTS Wiki)
theorem exists_differential_basis {ι : Type} {x : ι → E} (h : IsTranscendenceBasis F x) :
    ∃ b : Basis ι E Ω[E⁄F], ∀ i, b i = D F E (x i) := by
  let P := MvPolynomial ι F
  let Q := FractionRing P
  let T := IntermediateField.adjoin F (Set.range x)
  let e : Q ≃ₐ[F] T := h.1.aevalEquivField
  let : Algebra P T := (e.toRingHom.comp (algebraMap P Q)).toAlgebra
  let : Algebra P E := ((algebraMap T E).comp (algebraMap P T)).toAlgebra
  let e' : Q ≃ₐ[P] T := { e.toRingEquiv with commutes' := fun _ => rfl }
  let : IsFractionRing P T := IsFractionRing.of_algEquiv e'
  let : IsScalarTower P T E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F P E := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap F E a = algebraMap T E (e (algebraMap P Q (algebraMap F P a)))
    rw [← IsScalarTower.algebraMap_apply F P Q a, e.commutes,
      ← IsScalarTower.algebraMap_apply F T E a]
  let : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  let : Algebra.IsAlgebraic T E := h.isAlgebraic_field
  let : Algebra.FormallyEtale P T := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.FormallyEtale T E := Algebra.FormallyEtale.of_isSeparable T E
  let : Algebra.FormallyEtale P E := Algebra.FormallyEtale.comp P T E
  let b := ((mvPolynomialBasis F ι).baseChange E).map
    (tensorKaehlerEquivOfFormallyEtale F P E)
  refine ⟨b, fun i => ?_⟩
  have he : algebraMap P E (MvPolynomial.X i) = x i := by
    change ((e (algebraMap P Q (MvPolynomial.X i)) : T) : E) = x i
    rw [h.1.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  simp only [b, Basis.map_apply, Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply]
  change mapBaseChange F P E (1 ⊗ₜ[P] D F P (MvPolynomial.X i)) = _
  rw [mapBaseChange_tmul, one_smul, map_D, he]

/-- Prescribe the velocity of every member of an independent family by
one algebraic derivation. -/
lemma prescribe_derivation {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (v : ι → ℝ) : ∃ d : Derivation ℚ ℝ ℝ, ∀ i, d (x i) = v i := by
  classical
  have ht : AlgebraicIndepOn ℚ id (Set.range x) := hx.to_subtype_range
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset ht
  obtain ⟨b,hb⟩ := exists_differential_basis hs
  let j : ι → s := fun i => ⟨x i,hsub (Set.mem_range_self i)⟩
  have hj : Function.Injective j := fun _ _ h => hx.injective (congrArg Subtype.val h)
  let w := Function.extend j v (fun _ => 0)
  let L : Ω[ℝ⁄ℚ] →ₗ[ℝ] ℝ := b.constr ℝ w
  refine ⟨linearMapEquivDerivation ℚ ℝ L, fun i => ?_⟩
  change L (D ℚ ℝ (j i : ℝ)) = v i
  rw [← hb (j i)]
  exact (b.constr_basis ℝ w (j i)).trans (hj.extend_apply v _ i)

end Differentials

open Matrix
lemma square_cases {G : SimpleGraph (Fin n)} {i j : Fin n} (h : (square G).Adj i j) :
    G.Adj i j ∨ ∃ k, G.Adj i k ∧ G.Adj k j := by
  rcases h.2 with h' | h'
  · exact h'
  · rcases h' with h' | ⟨k,hk,hk'⟩
    · exact .inl h'.symm
    · exact .inr ⟨k,hk'.symm,hk.symm⟩

open scoped Classical in
lemma two_neighbors {G : SimpleGraph (Fin n)} (hδ : ∀ v, 2 ≤ G.degree v)
    (a : Fin n) : ∃ b c, G.Adj a b ∧ G.Adj a c ∧ b ≠ c := by
  obtain ⟨b,c,hb,hc,hbc⟩ :=
    Finset.one_lt_card_iff.mp (show 1 < (G.neighborFinset a).card from hδ a)
  exact ⟨b,c,(G.mem_neighborFinset a b).mp hb,(G.mem_neighborFinset a c).mp hc,hbc⟩

/-- If two bases of anchor vectors have the same Gram matrix, the
inner product of two further vectors is determined by their respective
inner products with the anchors. -/
lemma anchor_dot (P Q : Matrix (Fin 3) (Fin 3) ℝ) (hP : Function.Injective P.mulVec)
    (hG : Q * Qᵀ = P * Pᵀ) (x y u v : Fin 3 → ℝ)
    (hx : Q *ᵥ u = P *ᵥ x) (hy : Q *ᵥ v = P *ᵥ y) : u ⬝ᵥ v = x ⬝ᵥ y := by
  have hp : P.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hP))
  have hq : Q.det ≠ 0 := by
    have h := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose] at h
    exact left_ne_zero_of_mul (h.symm ▸ mul_ne_zero hp hp)
  have hQ : Function.Injective Q.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
  have hsur : Function.Surjective Pᵀ.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_transpose]; exact hp)))
  obtain ⟨c,hc⟩ := hsur y
  have hv : Qᵀ *ᵥ c = v := hQ (by
    rw [Matrix.mulVec_mulVec,hG,← Matrix.mulVec_mulVec,hc,hy])
  rw [← hv, ← hc, Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec,
    hx]

/-- Compare the inner product of two vectors based at a using the three
distances of the corresponding triangle. -/
lemma measured_inner (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (a i j : Fin n)
    (hi : dist (q i) (q a) = dist (p i) (p a))
    (hj : dist (q j) (q a) = dist (p j) (p a))
    (hij : dist (q i) (q j) = dist (p i) (p j)) :
    ⟪q i - q a,q j - q a⟫ = ⟪p i - p a,p j - p a⟫ := by
  rw [← dist_sub_right (q i) (q j) (q a), ← dist_sub_right (p i) (p j) (p a)] at hij
  rw [dist_eq_norm, dist_eq_norm] at hi hj hij
  have h := congrArg (fun t : ℝ => t^2) hij
  rw [norm_sub_sq_real (q i - q a) (q j - q a),
      norm_sub_sq_real (p i - p a) (p j - p a),hi,hj] at h
  linarith

lemma euclidean_dot (u w : EuclideanSpace ℝ (Fin 3)) : u.ofLp ⬝ᵥ w.ofLp = ⟪u,w⟫ := by
  simp [dotProduct,PiLp.inner_apply,mul_comm]

/-- The generic anchor matrix is invertible and the comparison
matrix has the same row Gram matrix. -/
lemma frame_gram (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (a : Fin n) (v : Fin 3 → Fin n) (hinj : Function.Injective v) (hne : ∀ i, v i ≠ a)
    (ha : ∀ i, dist (q (v i)) (q a) = dist (p (v i)) (p a))
    (hb : ∀ i j, dist (q (v i)) (q (v j)) = dist (p (v i)) (p (v j))) :
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (v i) - p a).ofLp
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (v i) - q a).ofLp
    Function.Injective P.mulVec ∧ Q * Qᵀ = P * Pᵀ := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (v i) - p a).ofLp
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (v i) - q a).ofLp
  have hP : Function.Injective P.mulVec := by
    change Function.Injective P.mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro z hz
    have h : (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 3)) = 0 := by
      apply generic_normal hp a v hinj hne
      intro i
      rw [← euclidean_dot]
      exact congrFun hz i
    exact congrArg WithLp.ofLp h
  have hG : Q * Qᵀ = P * Pᵀ := by
    ext i j
    change (q (v i) - q a).ofLp ⬝ᵥ (q (v j) - q a).ofLp =
      (p (v i) - p a).ofLp ⬝ᵥ (p (v j) - p a).ofLp
    rw [euclidean_dot,euclidean_dot]
    exact measured_inner p q a _ _ (ha i) (ha j) (hb i j)
  exact ⟨hP,hG⟩

/-- Realign the comparison framework using a tetrahedron of measured
anchors. Every point with the correct distances to the anchors is fixed. -/
lemma align_anchors (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (S : Finset (Fin n)) (hs : S.card = 4)
    (hS : ∀ i ∈ S, ∀ j ∈ S, dist (q i) (q j) = dist (p i) (p j)) :
    ∃ r : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i j, dist (q i) (q j) = dist (r i) (r j)) ∧
      ∀ z, (∀ i ∈ S, dist (q z) (q i) = dist (p z) (p i)) → r z = p z := by
  obtain ⟨a,t,hat,rfl,ht⟩ := Finset.card_eq_succ.mp hs
  obtain ⟨b,c,d,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_three.mp ht
  simp only [mem_insert,mem_singleton,not_or] at hat
  let v : Fin 3 → Fin n := ![b,c,d]
  have hinj : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v,hbc,hbd,hcd,hbc.symm,hbd.symm,hcd.symm]
  have hne (i) : v i ≠ a := by
    fin_cases i <;> simp [v,Ne.symm hat.1,Ne.symm hat.2.1,Ne.symm hat.2.2]
  have hv (i) : v i ∈ ({a,b,c,d} : Finset (Fin n)) := by fin_cases i <;> simp [v]
  have ha : a ∈ ({a,b,c,d} : Finset (Fin n)) := by simp
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (v i) - p a).ofLp
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (v i) - q a).ofLp
  obtain ⟨hP,hG⟩ := frame_gram p q hp a v hinj hne (fun i => hS _ (hv i) _ ha)
    (fun i j => hS _ (hv i) _ (hv j))
  have hu (z : Fin n) (hz : ∀ i ∈ ({a,b,c,d} : Finset (Fin n)),
       dist (q z) (q i) = dist (p z) (p i)) :
      Q *ᵥ (q z - q a).ofLp = P *ᵥ (p z - p a).ofLp := by
    funext i
    change (q (v i) - q a).ofLp ⬝ᵥ (q z - q a).ofLp =
      (p (v i) - p a).ofLp ⬝ᵥ (p z - p a).ofLp
    rw [euclidean_dot,euclidean_dot]
    exact measured_inner p q a _ _ (hS _ (hv i) a ha) (hz a ha)
      (by rw [dist_comm, hz _ (hv i), dist_comm])
  have hsur : Function.Surjective P.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hP)
  choose f hf using fun i => hsur (Q *ᵥ (q i - q a).ofLp)
  let r := fun i => (WithLp.toLp 2 (f i) : EuclideanSpace ℝ (Fin 3)) + p a
  refine ⟨r, ?_, ?_⟩
  · intro i j
    have hd : Q *ᵥ (q i - q j).ofLp = P *ᵥ (r i - r j).ofLp := by
      rw [show r i - r j = WithLp.toLp 2 (f i) - WithLp.toLp 2 (f j) by
            simp only [r,add_sub_add_right_eq_sub],
          show q i - q j = (q i - q a) - (q j - q a) by abel]
      change Q *ᵥ ((q i - q a).ofLp - (q j - q a).ofLp) = P *ᵥ (f i - f j)
      rw [Matrix.mulVec_sub,Matrix.mulVec_sub,hf,hf]
    have h := anchor_dot P Q hP hG _ _ _ _ hd hd
    rw [euclidean_dot,euclidean_dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    rw [dist_eq_norm,dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  · intro z hz
    have h : f z = (p z - p a).ofLp := hP ((hf z).trans (hu z hz))
    unfold r
    rw [h]
    exact sub_add_cancel _ _

/-- Differentiate a measurement as a polynomial identity over the rationals.
There is no assumption of continuity on the derivation. -/
lemma derive_measurement (d : Derivation ℚ ℝ ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    d (dist a b ^ 2) = 2 * ∑ k, (a k - b k) * (d (a k) - d (b k)) := by
  have h : dist a b ^ 2 = ∑ k, (a k - b k) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [h, map_sum, two_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [sq, Derivation.leibniz, map_sub, smul_eq_mul]

/- Global rigidity for an arbitrary graph with the given ordering and 4-connectivity. -/

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Placement (n : ℕ) := Fin n → Point
abbrev Diff := Derivation ℚ ℝ ℝ

noncomputable def vel (d : Diff) (u : Point) : Point := WithLp.toLp 2 (fun i => d (u i))

lemma vel_sub (d : Diff) (u v : Point) : vel d (u-v) = vel d u - vel d v := by
  ext i
  exact map_sub d (u i) (v i)

lemma vel_inner (d : Diff) (u v : Point) :
    d ⟪u,v⟫ = ⟪vel d u,v⟫ + ⟪u,vel d v⟫ := by
  simp only [← euclidean_dot, dotProduct, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change d (u k * v k) = d (u k) * v k + u k * d (v k)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

variable {p q : Placement n} {F : SimpleGraph (Fin n)} {T U : Finset (Fin n)} {v : Fin n}

def Match (p q : Placement n) (i j : Fin n) := dist (q i) (q j) = dist (p i) (p j)

lemma Match.flip {i j : Fin n} (h : Match p q i j) : Match p q j i := by
  unfold Match at *
  rw [dist_comm, h, dist_comm]

lemma rate (d : Diff) {i j : Fin n} (he : Match p q i j) :
    ⟪q i - q j,vel d (q i) - vel d (q j)⟫ = ⟪p i - p j,vel d (p i) - vel d (p j)⟫ := by
  rw [← euclidean_dot,← euclidean_dot]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  exact (derive_measurement d (q i) (q j)).symm.trans
    ((congrArg (fun r : ℝ => d (r ^ 2)) he).trans (derive_measurement d (p i) (p j)))

/-- If three independent scalar measurements can be matched for every velocity,
the second triple has no nonzero common normal, and its velocities run through all space. -/
lemma transfer (hp : IsGeneric p) (v : Fin n) (a : Fin 3 ↪ Fin n)
    (hne : ∀ i, a i ≠ v) (L : Point → Point → Prop)
    (hall : ∀ z, ∃ w, L z w)
    (hdot : ∀ z w, L z w → ∀ i, ⟪q (a i) - q v,w⟫ = ⟪p (a i) - p v,z⟫) :
    (∀ w, (∀ i, ⟪q (a i) - q v,w⟫ = 0) → w = 0) ∧ ∀ w, ∃ z, L z w := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (a i) - p v).ofLp
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (a i) - q v).ofLp
  have hin : Function.Injective P.mulVec := by
    change Function.Injective P.mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro z hz
    have h : (WithLp.toLp 2 z : Point) = 0 := by
      apply generic_normal hp v a a.injective hne
      intro i
      rw [← euclidean_dot]
      exact congrFun hz i
    exact congrArg WithLp.ofLp h
  have lift (b : Fin 3 → ℝ) : ∃ z w : Point, L z w ∧ Q *ᵥ w.ofLp = b := by
    obtain ⟨x,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp hin) b
    obtain ⟨w,h⟩ := hall (WithLp.toLp 2 x)
    refine ⟨_,w,h,?_⟩
    funext i
    have he := hdot _ _ h i
    rw [← euclidean_dot,← euclidean_dot] at he
    exact he
  have hQ : Function.Injective Q.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro b
    obtain ⟨_,w,_,hw⟩ := lift b
    exact ⟨w.ofLp,hw⟩
  constructor
  · intro w hw
    have he : Q *ᵥ w.ofLp = Q *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      exact (euclidean_dot _ _).trans (hw i)
    ext i
    exact congrFun (hQ he) i
  · intro w
    obtain ⟨z,w',h,he⟩ := lift (Q *ᵥ w.ofLp)
    have he' : w' = w := by
      ext i
      exact congrFun (hQ he) i
    exact ⟨z,he' ▸ h⟩

def Still (p : Placement n) (U : Finset (Fin n)) (d : Diff) :=
  ∀ i ∈ U, vel d (p i) = 0

def Moves (p q : Placement n) (U : Finset (Fin n)) (v : Fin n) (z w : Point) :=
  ∃ d : Diff, Still p U d ∧ Still q U d ∧ vel d (p v) = z ∧ vel d (q v) = w

lemma move_rate {z w : Point} (h : Moves p q U v z w) {i : Fin n} (hi : i ∈ U)
    (he : Match p q v i) : ⟪q i - q v,w⟫ = ⟪p i - p v,z⟫ := by
  obtain ⟨d,hp,hq,rfl,rfl⟩ := h
  have e := rate d he.flip
  rwa [hp i hi,hq i hi,zero_sub,zero_sub,inner_neg_right,inner_neg_right,neg_inj] at e

lemma move_all (hp : IsGeneric p) (hv : v ∉ U)
    (h : ∀ d, Still p U d → Still q U d) (z : Point) : ∃ w, Moves p q U v z w := by
  obtain ⟨d,hd⟩ := prescribe_derivation (x := fun c : Fin n × Fin 3 => p c.1 c.2) hp
    (fun c => if c.1 = v then z c.2 else 0)
  have he : Still p U d := by
    intro i hi
    ext k
    change d (p i k) = 0
    simpa [show i ≠ v from fun e => hv (e ▸ hi)] using hd (i,k)
  refine ⟨_,d,he,h d he,?_,rfl⟩
  ext k
  change d (p v k) = z k
  simpa using hd (v,k)

/-- After alignment on the initial tetrahedron, every derivation that kills
the p-coordinates of a prefix also kills its q-coordinates. -/
lemma pinned (hp : IsGeneric p) (hfix : ∀ i ∈ T, q i = p i)
    (he : ∀ i j, F.Adj i j → Match p q i j) (h : Grows F T U) :
    ∀ d, Still p U d → Still q U d := by
  induction h with
  | start =>
    intro d hd i hi
    rw [hfix i hi,hd i hi]
  | @step U v _ hv a ha hadj ih =>
    have hq := (transfer (q := q) hp v a (fun i e => hv (e ▸ ha i))
      (Moves p q U v) (move_all hp hv ih)
      (fun _ _ m i => move_rate m (ha i) (he _ _ (hadj i)))).1
    intro d hd
    have hU : Still p U d := fun i hi => hd i (mem_insert_of_mem hi)
    have hU' := ih d hU
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · apply hq
      intro j
      have m : Moves p q U i 0 (vel d (q i)) := ⟨d,hU,hU',hd _ (mem_insert_self ..),rfl⟩
      rw [move_rate m (ha j) (he _ _ (hadj j)),inner_zero_right]
    · exact hU' i hi

lemma cancel_base (x y z : Point) : x - z - (y - z) = x - y := by abel

/-- Complete a star using two differentiations of squared distances. -/
lemma complete_star (hp : IsGeneric p) (hv : v ∉ U)
    (h : ∀ d, Still p U d → Still q U d)
    (a : Fin n) (b : Fin 3 ↪ Fin n) (hne : ∀ i, b i ≠ a)
    (ha : a ∈ U) (hb : ∀ i, b i ∈ U) (ea : Match p q v a) (eb : ∀ i, Match p q v (b i))
    (i j : Fin n) (hi : i ∈ U) (hj : j ∈ U) (ei : Match p q v i) (ej : Match p q v j) :
    Match p q i j := by
  have allp := move_all hp hv h
  have allq := (transfer (q := q) hp v b (fun k e => hv (e ▸ hb k))
    (Moves p q U v) allp (fun _ _ m k => move_rate m (hb k) (eb k))).2
  obtain ⟨w,hw⟩ := allp (p i - p j)
  have dual (u : Point) : ⟪u,w⟫ = ⟪u,q i - q j⟫ := by
    obtain ⟨z,hz⟩ := allq u
    have hi' := move_rate hz hi ei
    have hj' := move_rate hz hj ej
    have hu : ⟪u,q i - q j⟫ = ⟪z,p i - p j⟫ := by
      rw [real_inner_comm,show ⟪z,p i - p j⟫ = ⟪p i - p j,z⟫ by rw [real_inner_comm],
        ← cancel_base (q i) (q j) (q v),
        ← cancel_base (p i) (p j) (p v),inner_sub_left,hi',hj',← inner_sub_left]
    rw [hu]
    obtain ⟨d,dp,dq,dx,dy⟩ := hz
    -- Differentiate the rate identity for hw using the derivation for (z,u).
    -- The resulting right side is independent of the chosen neighbor.
    have second (k : Fin n) (hk : k ∈ U) (ek : Match p q v k) :
        ⟪q k - q v,vel d w⟫ = ⟪u,w⟫ - ⟪z,p i - p j⟫ := by
      have e := congrArg d (move_rate hw hk ek)
      rw [vel_inner,vel_inner,vel_sub,vel_sub,vel_sub,dq k hk,dp k hk,dx,dy,
          dp i hi,dp j hj,sub_self,inner_zero_right,zero_sub,zero_sub,inner_neg_left,
          inner_neg_left] at e
      linarith
    obtain ⟨t,ht⟩ := allq (vel d w)
    have ht0 : t = 0 := by
      apply generic_normal hp a b b.injective hne
      intro k
      rw [← cancel_base (p (b k)) (p a) (p v),inner_sub_left,
        ← move_rate ht (hb k) (eb k), ← move_rate ht ha ea,
        second _ (hb k) (eb k),second a ha ea,sub_self]
    have e := move_rate ht ha ea
    rw [second a ha ea,ht0,inner_zero_right] at e
    exact sub_eq_zero.mp e
  have hz : ⟪w - (q i - q j),w - (q i - q j)⟫ = 0 := by
    rw [inner_sub_right,dual,sub_self]
  have ew : w = q i - q j := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have e : ⟪q i - q v,w⟫ - ⟪q j - q v,w⟫ =
      ⟪p i - p v,p i - p j⟫ - ⟪p j - p v,p i - p j⟫ := by
    rw [move_rate hw hi ei, move_rate hw hj ej]
  rw [← inner_sub_left,← inner_sub_left,cancel_base,cancel_base,
      ew,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  unfold Match
  rw [dist_eq_norm,dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- A cut formulation that also makes sense on four vertices. -/
def FourOn (p q : Placement n) (U : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 3 → ∀ f : Fin n → Prop,
    (∀ i ∈ U, i ∉ S → ∀ j ∈ U, j ∉ S → Match p q i j → f i = f j) →
    ∀ i ∈ U, i ∉ S → ∀ j ∈ U, j ∉ S → f i = f j

lemma four_init (hc : IsFourConnected F) (he : ∀ i j, F.Adj i j → Match p q i j) :
    FourOn p q univ := by
  intro S hS f hf i _ hi j _ hj
  let V := (↑S : Set (Fin n))ᶜ
  let H := F.induce V
  have aux (x y : V) (w : H.Walk x y) : f x.val = f y.val := by
    induction w with
    | nil => rfl
    | @cons x y z h _ ih =>
      exact (hf _ (mem_univ _) x.property _ (mem_univ _) y.property (he _ _ h)).trans ih
  obtain ⟨w⟩ := (hc.2 S hS).preconnected (⟨i,hi⟩ : V) ⟨j,hj⟩
  exact aux _ _ w

/-- Once the surviving neighbors of v agree on all pairwise distances, any
cut of the smaller graph would induce the same cut before deleting v. -/
lemma four_down (hv : v ∉ U) (hc : FourOn p q (insert v U))
    (cl : ∀ i j, i ∈ U → j ∈ U → Match p q v i → Match p q v j → Match p q i j) :
    FourOn p q U := by
  classical
  intro S hS f hf i hi his j hj hjs
  let g := fun x => if x = v then ∃ k ∈ U, k ∉ S ∧ Match p q v k ∧ f k else f x
  have ge (x) (hx : x ∈ U) : g x = f x := by
    exact if_neg (show x ≠ v from fun e => hv (e ▸ hx))
  have gv (x) (hx : x ∈ U) (hs : x ∉ S) (he : Match p q v x) : g v = g x := by
    rw [ge x hx]
    simp only [g,if_true]
    apply propext
    constructor
    · rintro ⟨k,hk,hs',he',hf'⟩
      exact (hf k hk hs' x hx hs (cl k x hk hx he' he)) ▸ hf'
    · exact fun h => ⟨x,hx,hs,he,h⟩
  rw [← ge i hi, ← ge j hj]
  refine hc S hS g ?_ i (mem_insert_of_mem hi) his j (mem_insert_of_mem hj) hjs
  intro x hx hs y hy ht hxy
  rcases mem_insert.mp hx with hxv | hxU
  · subst x
    rcases mem_insert.mp hy with hyv | hyU
    · rw [hyv]
    · exact gv _ hyU ht hxy
  · rcases mem_insert.mp hy with hyv | hyU
    · subst y
      exact (gv _ hxU hs hxy.flip).symm
    · rw [ge x hxU,ge y hyU,hf x hxU hs y hyU ht hxy]

lemma four_neighbors (hs : 4 ≤ U.card) (hv : v ∉ U) (hc : FourOn p q (insert v U)) :
    ∃ A : Finset (Fin n), A.card = 4 ∧ ∀ i ∈ A, i ∈ U ∧ Match p q v i := by
  classical
  let N := U.filter (Match p q v)
  have hn : 4 ≤ N.card := by
    by_contra! hn
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card (hn.trans_le hs)
    have hm (i j : Fin n) (hj : j ∈ insert v U) (hj' : j ∉ N)
        (he : Match p q i j) (h : i = v) : j = v := by
      subst i
      exact (mem_insert.mp hj).resolve_right (fun h => hj' (mem_filter.mpr ⟨h,he⟩))
    have e := hc N (by omega) (fun i => i = v)
      (fun i hi hi' j hj hj' he => propext ⟨hm i j hj hj' he,hm j i hi hi' he.flip⟩)
      v (mem_insert_self ..) (fun h => hv (mem_filter.mp h).1) x (mem_insert_of_mem hx) hx'
    exact hv ((show x = v from Eq.mp e rfl) ▸ hx)
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hn
  exact ⟨A,ha,fun _ h => mem_filter.mp (hA h)⟩

lemma root_subset (h : Grows F T U) : T ⊆ U := by
  induction h with
  | start => exact Subset.rfl
  | step _ _ _ _ _ ih => exact ih.trans (subset_insert ..)

lemma grow_fix (hp : IsGeneric p) (hT : T.card = 4) (hfix : ∀ i ∈ T, q i = p i)
    (he : ∀ i j, F.Adj i j → Match p q i j) (h : Grows F T U) :
    FourOn p q U → ∀ i ∈ U, q i = p i := by
  induction h with
  | start => exact fun _ => hfix
  | @step U v prev hv _ _ _ ih =>
    intro hc
    have hsize : 4 ≤ U.card := by
      have hs := root_subset prev
      rw [← hT]
      exact card_le_card hs
    obtain ⟨A,hA,ha⟩ := four_neighbors hsize hv hc
    obtain ⟨a,B,hab,rfl,hB⟩ := card_eq_succ.mp hA
    let b := (B.orderEmbOfFin hB).toEmbedding
    have hb (k) : b k ∈ B := orderEmbOfFin_mem _ _ k
    have eb (k) := ha (b k) (mem_insert_of_mem (hb k))
    have ea := ha a (mem_insert_self ..)
    have cl := complete_star hp hv (pinned hp hfix he prev) a b
      (fun k e => hab (e ▸ hb k)) ea.1 (fun k => (eb k).1) ea.2 (fun k => (eb k).2)
    have hu := ih (four_down hv hc cl)
    intro x hx
    rcases mem_insert.mp hx with hx | hx
    · rw [hx]
      have eq (i) (hi : i ∈ insert a B) : ‖q v - p i‖ ^ 2 = ‖p v - p i‖ ^ 2 := by
        have e := (ha i hi).2
        unfold Match at e
        rw [hu i (ha i hi).1,dist_eq_norm,dist_eq_norm] at e
        rw [e]
      apply sub_eq_zero.mp
      apply generic_normal hp a b b.injective (fun k e => hab (e ▸ hb k))
      intro k
      have ea' := eq a (mem_insert_self ..)
      have eb' := eq (b k) (mem_insert_of_mem (hb k))
      rw [norm_sub_sq_real,norm_sub_sq_real] at ea' eb'
      rw [real_inner_comm,inner_sub_left,inner_sub_right,inner_sub_right]
      linarith
    · exact hu x hx

theorem rigid_of_threeOrder (ho : ThreeOrder F) (hc : IsFourConnected F) :
    IsGloballyRigid F := by
  obtain ⟨T,hT,hcl,h⟩ := ho
  intro p q hp he i j
  obtain ⟨r,hiso,hfix⟩ := align_anchors p q hp T hT (by
    intro a ha b hb
    by_cases hab : a = b
    · simp [hab]
    exact he _ _ (hcl _ ha _ hb hab))
  have hf (a) (ha : a ∈ T) : r a = p a := by
    apply hfix
    intro b hb
    by_cases hab : a = b
    · simp [hab]
    exact he _ _ (hcl _ ha _ hb hab)
  have em (a b) (e : F.Adj a b) : Match p r a b := (hiso _ _).symm.trans (he _ _ e)
  have hh := grow_fix hp hT hf em h (four_init hc em)
  rw [hiso,hh _ (mem_univ _),hh _ (mem_univ _)]

/- Counting uses the original bonds, even though the order is on the square.
   The score is five times the number of internal crossing edges minus six
   times the number of parts met. -/
section Counting
open scoped Classical

abbrev Parts (n : ℕ) := Finpartition (univ : Finset (Fin n))
variable {G : SimpleGraph (Fin n)} {P : Parts n} {A B : Finset (Fin n)}
  {x y z a b c : Fin n}

noncomputable def inside (G : SimpleGraph (Fin n)) (P : Parts n) (A : Finset (Fin n)) :=
  (G.edgeFinset.filter fun e => ¬ ∃ X ∈ P.parts, ∀ i ∈ e, i ∈ X).filter
    fun e => ∀ i ∈ e, i ∈ A

noncomputable def score (G : SimpleGraph (Fin n)) (P : Parts n) (A : Finset (Fin n)) : ℤ :=
  5 * ((inside G P A).card : ℤ) - 6 * ((A.image P.part).card : ℤ)

def Good (G : SimpleGraph (Fin n)) (P : Parts n) (A : Finset (Fin n)) :=
  (A.image P.part).card ≤ 1 ∨ -5 ≤ score G P A

lemma inside_mono (h : A ⊆ B) : inside G P A ⊆ inside G P B := by
  intro e he
  obtain ⟨ht,hm⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨ht,fun i hi => h (hm i hi)⟩

lemma extra_edge (hx : x ∉ A) (ha : a ∈ A) (h : G.Adj x a) (hc : P.part x ≠ P.part a) :
    s(x,a) ∈ inside G P (insert x A) ∧ s(x,a) ∉ inside G P A := by
  constructor
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
      ((G.mem_edgeSet).mpr h),?_⟩,?_⟩
    · rintro ⟨X,hX,hm⟩
      exact hc ((P.part_eq_of_mem hX (hm x (by simp))).trans
        (P.part_eq_of_mem hX (hm a (by simp))).symm)
    · intro i hi
      simp only [Sym2.mem_iff] at hi
      rcases hi with rfl | rfl <;> simp [ha]
  · intro he
    exact hx ((mem_filter.mp he).2 x (by simp))

lemma cheap (G : SimpleGraph (Fin n)) (P : Parts n) (A : Finset (Fin n)) (x : Fin n) :
    score G P A - 6 ≤ score G P (insert x A) ∧
    (P.part x ∈ A.image P.part → score G P A ≤ score G P (insert x A)) := by
  have h := card_le_card (inside_mono (G := G) (P := P) (subset_insert x A))
  unfold score
  rw [image_insert]
  have h' := card_insert_le (P.part x) (A.image P.part)
  refine ⟨by omega,fun hx => ?_⟩
  rw [insert_eq_of_mem hx]
  omega

lemma gain_one (hx : x ∉ A) (ha : a ∈ A) (h : G.Adj x a) (hc : P.part x ≠ P.part a) :
    (inside G P A).card + 1 ≤ (inside G P (insert x A)).card := by
  obtain ⟨h₁,h₂⟩ := extra_edge hx ha h hc
  have e := card_le_card (insert_subset h₁ (inside_mono (subset_insert x A)))
  rwa [card_insert_of_notMem h₂] at e

lemma along (P : Parts n) (ha : a ∈ A) (h : G.Adj x a) :
    score G P A - 1 ≤ score G P (insert x A) := by
  by_cases hc : P.part x ∈ A.image P.part
  · have := (cheap G P A x).2 hc
    omega
  have e := gain_one (fun hx => hc (mem_image_of_mem _ hx)) ha h
    (show P.part x ≠ P.part a from fun he => hc (mem_image.mpr ⟨a,ha,he.symm⟩))
  unfold score
  rw [image_insert,card_insert_of_notMem hc]
  omega

/-- Inserting an absent vertex gains at least four if it has two neighbours in the set and differs in colour from one. -/
lemma bonus (hx : x ∉ A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h : G.Adj x a) (h' : G.Adj x b) (hc : P.part x ≠ P.part a) :
    score G P A + 4 ≤ score G P (insert x A) := by
  by_cases hm : P.part x ∈ A.image P.part
  · have e := gain_one hx ha h hc
    unfold score
    rw [image_insert,insert_eq_of_mem hm]
    omega
  obtain ⟨ea,na⟩ := extra_edge hx ha h hc
  obtain ⟨eb,nb⟩ := extra_edge hx hb h'
    (show P.part x ≠ P.part b from fun he => hm (mem_image.mpr ⟨b,hb,he.symm⟩))
  have ne : s(x,a) ≠ s(x,b) := by
    intro he
    rcases Sym2.eq_iff.mp he with ht | ht
    · exact hab ht.2
    · exact h'.ne ht.1
  have e := card_le_card (insert_subset ea (insert_subset eb (inside_mono (subset_insert x A))))
  rw [card_insert_of_notMem (by simp [ne,na]),card_insert_of_notMem nb] at e
  unfold score
  rw [image_insert,card_insert_of_notMem hm]
  omega

/-- Satisfied by every inclusion-maximal good set. -/
structure Peak (G : SimpleGraph (Fin n)) (P : Parts n) (A : Finset (Fin n)) : Prop where
  good : Good G P A
  bound : ∀ B, A ⊆ B → score G P B ≤ score G P A
  diff : ∀ x, x ∉ A → ∀ y ∈ A, P.part x ≠ P.part y

lemma peak_exists (hg : Good G P B) : ∃ A, B ⊆ A ∧ Peak G P A := by
  let D := univ.filter fun C : Finset (Fin n) => B ⊆ C ∧ Good G P C
  obtain ⟨A,ha,hmax⟩ := exists_max_image D Finset.card
    ⟨B,mem_filter.mpr ⟨mem_univ _,Subset.rfl,hg⟩⟩
  obtain ⟨hba,hA⟩ := (mem_filter.mp ha).2
  have hm (C) (h : A ⊆ C) (hc : Good G P C) : A = C :=
    eq_of_subset_of_card_le h (hmax C (mem_filter.mpr ⟨mem_univ _,hba.trans h,hc⟩))
  have lo : -6 ≤ score G P A := by
    rcases hA with hA | hA
    · unfold score
      omega
    · omega
  refine ⟨A,hba,hA,?_,?_⟩
  · intro C h
    by_contra! he
    have e := hm C h (.inr (by omega))
    subst C
    omega
  · intro x hx y hy he
    have hc : P.part x ∈ A.image P.part := mem_image.mpr ⟨y,hy,he.symm⟩
    have h' : Good G P (insert x A) := by
      rcases hA with hA | hA
      · left
        rwa [image_insert,insert_eq_of_mem hc]
      · exact .inr (hA.trans ((cheap G P A x).2 hc))
    exact hx (by rw [hm _ (subset_insert x A) h']; exact mem_insert_self ..)

/-- A vertex in the external neighborhood of the base A. -/
def Leaf (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  x ∉ A ∧ ∃ a ∈ A, G.Adj x a

def Near (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  x ∈ A ∨ Leaf G A x

lemma near_adj (ha : a ∈ A) (h : G.Adj x a) : Near G A x := by
  by_cases hx : x ∈ A
  · exact .inl hx
  · exact .inr ⟨hx,a,ha,h⟩

lemma leaf_bonus (m : Peak G P A) (h : Leaf G A x) (hs : A ⊆ B) (hx : x ∉ B)
    (hy : y ∈ B) (hy' : y ∉ A) (e : G.Adj x y) :
    score G P B + 4 ≤ score G P (insert x B) := by
  obtain ⟨hn,a,ha,hxa⟩ := h
  exact bonus hx (hs ha) hy (fun he => hy' (he ▸ ha)) hxa e (m.diff _ hn _ ha)

lemma unique_base (m : Peak G P A) (hx : x ∉ A) (ha : a ∈ A) (hb : b ∈ A)
    (h : G.Adj x a) (h' : G.Adj x b) : a = b := by
  by_contra he
  have h1 := bonus hx ha hb he h h' (m.diff _ hx _ ha)
  have h2 := m.bound _ (subset_insert x A)
  omega

lemma apart (m : Peak G P A) (hx : Leaf G A x) (hy : Leaf G A y) (e : G.Adj x y) : False := by
  obtain ⟨hn,a,ha,hya⟩ := hy
  have h₁ := along P ha hya
  have h₂ := leaf_bonus m hx (subset_insert y A) (by simp [e.ne,hx.1])
    (mem_insert_self ..) hn e
  have h₃ := m.bound _ ((subset_insert y A).trans (subset_insert x _))
  omega

/-- A path of length at most two to a leaf can approach it from outside the closed neighbourhood. -/
lemma arm (m : Peak G P A) (hx : ¬ Near G A x) (ha : Leaf G A a) (e : (square G).Adj x a) :
    ∃ y, ¬ Near G A y ∧ G.Adj a y ∧ (y = x ∨ G.Adj y x) := by
  rcases square_cases e with h | ⟨y,h,h'⟩
  · exact ⟨x,hx,h.symm,.inl rfl⟩
  · refine ⟨y,?_,h'.symm,.inr h.symm⟩
    rintro (hy | hy)
    · exact hx (near_adj hy h)
    · exact apart m hy ha h'

lemma arm_cost (P : Parts n) (hx : x ∈ B) (e : y = x ∨ G.Adj y x) :
    score G P B - 1 ≤ score G P (insert y B) := by
  rcases e with rfl | e
  · rw [insert_eq_of_mem hx]
    omega
  · exact along P hx e

lemma only_leaf (m : Peak G P A) (hx : ¬ Near G A x) (ha : Leaf G A a) (ea : G.Adj x a)
    (hb : Leaf G A b) (eb : (square G).Adj x b) : a = b := by
  by_contra hab
  obtain ⟨y,hy,hby,ey⟩ := arm m hx hb eb
  have h₀ := (cheap G P A x).1
  have h₁ := arm_cost P (mem_insert_self x A) ey
  have sub := (subset_insert x A).trans (subset_insert y _)
  have h₂ := leaf_bonus m ha sub (by
    simp [ha.1,ea.ne',show a ≠ y from fun he => hy (.inr (he ▸ ha))])
    (mem_insert_of_mem (mem_insert_self ..)) (fun h => hx (.inl h)) ea.symm
  have h₃ := leaf_bonus m hb (sub.trans (subset_insert a _)) (by
    simp [hb.1,Ne.symm hab,hby.ne,show b ≠ x from fun he => hx (.inr (he ▸ hb))])
    (mem_insert_of_mem (mem_insert_self ..)) (fun h => hy (.inl h)) hby
  have h₄ := m.bound _ (sub.trans ((subset_insert a _).trans (subset_insert b _)))
  omega

lemma three_leaves (m : Peak G P A) (hx : ¬ Near G A x)
    (ha : Leaf G A a) (hb : Leaf G A b) (hc : Leaf G A c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : (square G).Adj x a) (eb : (square G).Adj x b) (ec : (square G).Adj x c) : False := by
  obtain ⟨u,hu,hau,eu⟩ := arm m hx ha ea
  obtain ⟨v,hv,hbv,ev⟩ := arm m hx hb eb
  obtain ⟨w,hw,hcw,ew⟩ := arm m hx hc ec
  let D := insert w (insert v (insert u (insert x A)))
  have sub : A ⊆ D := by
    intro i hi
    simp [D,hi]
  have miss (i) (hi : Leaf G A i) : i ∉ D := by
    have ne (j) (hj : ¬ Near G A j) : i ≠ j := fun e => hj (.inr (e ▸ hi))
    simp [D,hi.1,ne _ hu,ne _ hv,ne _ hw,ne _ hx]
  have h₀ := (cheap G P A x).1
  have h₁ := arm_cost P (mem_insert_self x A) eu
  have h₂ := arm_cost P (show x ∈ insert u (insert x A) by simp) ev
  have h₃ := arm_cost P (show x ∈ insert v (insert u (insert x A)) by simp) ew
  have h₄ := leaf_bonus m ha sub (miss _ ha) (by simp [D]) (fun h => hu (.inl h)) hau
  have h₅ := leaf_bonus m hb (sub.trans (subset_insert a _)) (by simp [hab.symm,miss _ hb])
    (by simp [D]) (fun h => hv (.inl h)) hbv
  have h₆ := leaf_bonus m hc (sub.trans ((subset_insert a _).trans (subset_insert b _)))
    (by simp [hbc.symm,hac.symm,miss _ hc]) (by simp [D]) (fun h => hw (.inl h)) hcw
  have h₇ := m.bound _ (sub.trans ((subset_insert a _).trans
    ((subset_insert b _).trans (subset_insert c _))))
  unfold D at h₄ h₅ h₆ h₇
  omega

/-- If an outside vertex reaches the base, every other nearby square
neighbor must be the very same intermediate vertex. -/
lemma tunnel (m : Peak G P A) (hx : ¬ Near G A x) (ha : a ∈ A) (ea : (square G).Adj x a) :
    ∃ y, G.Adj x y ∧ G.Adj y a ∧
      ∀ b, Near G A b → (square G).Adj x b → b = a ∨ b = y := by
  have path (t) (ht : t ∈ A) (e : (square G).Adj x t) :
      ∃ y, G.Adj x y ∧ G.Adj y t ∧ Leaf G A y := by
    rcases square_cases e with h | ⟨y,h,h'⟩
    · exact (hx (near_adj ht h)).elim
    · exact ⟨y,h,h',fun hy => hx (near_adj hy h),t,ht,h'⟩
  obtain ⟨y,hy,hya,ly⟩ := path _ ha ea
  refine ⟨y,hy,hya,?_⟩
  intro b hb eb
  rcases hb with hb | hb
  · obtain ⟨z,hz,hzb,lz⟩ := path _ hb eb
    have e := only_leaf m hx ly hy lz (show (square G).Adj x z from ⟨hz.ne,.inl (.inl hz)⟩)
    subst z
    exact .inl (unique_base m ly.1 hb ha hzb hya)
  · exact .inr (only_leaf m hx ly hy hb eb).symm

/-- The closed neighborhood of a peak is closed under three-neighbor growth. -/
lemma near_closed (m : Peak G P A) (ha : Near G A a) (hb : Near G A b) (hc : Near G A c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : (square G).Adj x a) (eb : (square G).Adj x b) (ec : (square G).Adj x c) :
    Near G A x := by
  by_contra hx
  have leaf (i j k) (hi : Near G A i) (hj : Near G A j) (hk : Near G A k)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (ei : (square G).Adj x i) (ej : (square G).Adj x j) (ek : (square G).Adj x k) :
      Leaf G A i := by
    rcases hi with hi | hi
    · obtain ⟨y,_,_,h⟩ := tunnel m hx hi ei
      exact (jk (((h j hj ej).resolve_left ij.symm).trans
        ((h k hk ek).resolve_left ik.symm).symm)).elim
    · exact hi
  exact three_leaves m hx (leaf a b c ha hb hc hab hac hbc ea eb ec)
    (leaf b a c hb ha hc hab.symm hbc hac eb ea ec)
    (leaf c a b hc ha hb hac.symm hbc.symm hab ec ea eb) hab hac hbc ea eb ec

lemma spread (m : Peak G P A) (hT : ∀ i ∈ T, Near G A i) (h : Grows (square G) T U) :
    ∀ i ∈ U, Near G A i := by
  induction h with
  | start => exact hT
  | step _ _ f hf he ih =>
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact near_closed m (ih _ (hf 0)) (ih _ (hf 1)) (ih _ (hf 2))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (he 0) (he 1) (he 2)
    · exact ih _ hi

/-- A square four-clique fits into some such closed neighborhood. Otherwise
every pair has a separate intermediate vertex, and five of these already
supply enough crossing edges for a good superset of the four-clique. -/
lemma cover_seed (G : SimpleGraph (Fin n)) (P : Parts n)
    (hT : T.card = 4) (cl : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (square G).Adj i j) :
    ∃ A, Peak G P A ∧ ∀ i ∈ T, Near G A i := by
  by_contra no
  have triple {i j k : Fin n} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      {D : Finset (Fin n)} (m : Peak G P D)
      (ni : Near G D i) (nj : Near G D j) (nk : Near G D k) : False := by
    refine no ⟨D,m,?_⟩
    intro t ht
    by_cases ti : t = i
    · exact ti.symm ▸ ni
    by_cases tj : t = j
    · exact tj.symm ▸ nj
    by_cases tk : t = k
    · exact tk.symm ▸ nk
    exact near_closed m ni nj nk ij ik jk (cl _ ht _ hi ti) (cl _ ht _ hj tj) (cl _ ht _ hk tk)
  have root (i : Fin n) : ∃ D, Peak G P D ∧ i ∈ D := by
    obtain ⟨D,hD,m⟩ := peak_exists (G := G) (P := P) (B := {i}) (.inl (by simp))
    exact ⟨D,m,hD (mem_singleton_self _)⟩
  have notNear {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) (ij : i ≠ j)
      {D : Finset (Fin n)} (m : Peak G P D) (di : i ∈ D) : ¬ Near G D j := by
    intro nj
    obtain ⟨k,hk,hk'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset (Fin n)).card < T.card by rw [hT,card_pair_eq_two_iff.mpr ij]; decide)
    simp only [mem_insert,mem_singleton,not_or] at hk'
    have nk := fun h => triple hi hj hk ij (Ne.symm hk'.1) (Ne.symm hk'.2) m (.inl di) nj h
    obtain ⟨y,hky,hyi,hy⟩ := tunnel m (x := k) nk di (cl _ hk _ hi hk'.1)
    have ej := (hy j nj (cl _ hk _ hj hk'.2)).resolve_left ij.symm
    subst y
    obtain ⟨D',m',dj⟩ := root j
    exact triple hi hj hk ij (Ne.symm hk'.1) (Ne.symm hk'.2) m'
      (near_adj dj hyi.symm) (.inl dj) (near_adj dj hky)
  have pair {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) (ij : i ≠ j) :
      P.part i ≠ P.part j ∧ ¬ G.Adj i j := by
    obtain ⟨D,m,di⟩ := root i
    have nj := notNear hi hj ij m di
    exact ⟨(m.diff _ (fun dj => nj (.inl dj)) _ di).symm, fun e => nj (near_adj di e.symm)⟩
  have bridge {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) (ij : i ≠ j) :
      ∃ w, w ∉ T ∧ G.Adj w i ∧ G.Adj w j ∧
        (∀ k ∈ T, G.Adj w k → k = i ∨ k = j) ∧
        ∀ B : Finset (Fin n), T ⊆ B → w ∉ B → score G P B + 4 ≤ score G P (insert w B) := by
    obtain ⟨col,ne⟩ := pair hi hj ij
    obtain ⟨w,h,h'⟩ := (square_cases (cl _ hi _ hj ij)).resolve_left ne
    refine ⟨w,fun hw => (pair hi hw h.ne).2 h,h.symm,h',?_,?_⟩
    · intro k hk e
      by_cases ki : k = i
      · exact .inl ki
      by_cases kj : k = j
      · exact .inr kj
      obtain ⟨D,m,dw⟩ := root w
      exact (triple hi hj hk ij (Ne.symm ki) (Ne.symm kj) m
        (near_adj dw h) (near_adj dw h'.symm) (near_adj dw e.symm)).elim
    · intro C hs hw
      by_cases ci : P.part w = P.part i
      · exact bonus hw (hs hj) (hs hi) ij.symm h' h.symm (by rw [ci]; exact col)
      · exact bonus hw (hs hi) (hs hj) ij h.symm h' ci
  let t : Fin 4 ↪ Fin n := (T.orderEmbOfFin hT).toEmbedding
  have ht (k) : t k ∈ T := orderEmbOfFin_mem _ _ k
  obtain ⟨r,nr,_,_,ar,gr⟩ := bridge (ht 0) (ht 1) (t.injective.ne (by decide))
  obtain ⟨s,ns,_,s2,as',gs⟩ := bridge (ht 0) (ht 2) (t.injective.ne (by decide))
  obtain ⟨u,nu,_,u3,au,gu⟩ := bridge (ht 0) (ht 3) (t.injective.ne (by decide))
  obtain ⟨v,nv,v1,v2,av,gv⟩ := bridge (ht 1) (ht 2) (t.injective.ne (by decide))
  obtain ⟨w,nw,w1,w3,_,gw⟩ := bridge (ht 1) (ht 3) (t.injective.ne (by decide))
  have sep {i j k : Fin 4} {x y : Fin n}
      (f : ∀ a ∈ T, G.Adj x a → a = t i ∨ a = t j) (e : G.Adj y (t k))
      (h : k ≠ i ∧ k ≠ j) : y ≠ x := by
    rintro rfl
    exact (f _ (ht k) e).elim (t.injective.ne h.1) (t.injective.ne h.2)
  have h₁ := gr T Subset.rfl nr
  have h₂ := gs _ (subset_insert r T) (by simp [ns,sep ar s2 (by decide)])
  have h₃ := gu _ ((subset_insert r T).trans (subset_insert s _))
    (by simp [nu,sep ar u3 (by decide),sep as' u3 (by decide)])
  have h₄ := gv _ ((subset_insert r T).trans ((subset_insert s _).trans (subset_insert u _)))
    (by simp [nv,sep ar v2 (by decide),sep as' v1 (by decide),sep au v1 (by decide)])
  have inc := (subset_insert r T).trans ((subset_insert s _).trans
    ((subset_insert u _).trans ((subset_insert v _).trans (subset_insert w _))))
  have h₅ := gw _ ((subset_insert r T).trans ((subset_insert s _).trans
    ((subset_insert u _).trans (subset_insert v _))))
    (by simp [nw,sep ar w3 (by decide),sep as' w1 (by decide),sep au w1 (by decide),
      sep av w3 (by decide)])
  have low : -24 ≤ score G P T := by
    have h : (T.image P.part).card ≤ T.card := card_image_le
    unfold score
    omega
  have ok : Good G P (insert w (insert v (insert u (insert s (insert r T))))) :=
    .inr (by omega)
  obtain ⟨A,hA,m⟩ := peak_exists ok
  exact no ⟨A,m,fun _ hi => .inl (hA (inc hi))⟩

theorem high_of_threeOrder (hδ : ∀ v, 2 ≤ G.degree v) (ho : ThreeOrder (square G)) :
    IsHighlyTreeConnected G := by
  obtain ⟨T,hT,hcl,h⟩ := ho
  intro P hP
  obtain ⟨A,m,hA⟩ := cover_seed G P hT hcl
  have all (x : Fin n) := spread m hA h x (mem_univ _)
  have eq : A = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_contra hx
    have lx := Or.resolve_left (all x) hx
    have into (y) (e : G.Adj x y) : y ∈ A :=
      Or.resolve_right (all y) (fun ly => apart m lx ly e)
    obtain ⟨a,b,ha,hb,hab⟩ := two_neighbors hδ x
    exact hab (unique_base m hx (into _ ha) (into _ hb) ha hb)
  have img : univ.image P.part = P.parts := by
    ext X
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact P.part_mem.mpr hi
    · intro hx
      obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts hx
      exact mem_image.mpr ⟨i,mem_univ _,P.part_eq_of_mem hx hi⟩
  have good := m.good
  rw [eq] at good
  unfold Good score at good
  rw [img] at good
  have edges : (inside G P univ).card ≤ crossingEdges G P :=
    card_le_card (filter_subset _ _)
  omega

theorem ordered_case (hn : 5 ≤ n) (hδ : ∀ v, 2 ≤ G.degree v) (ho : ThreeOrder (square G)) :
    IsGloballyRigid (square G) ↔ IsFourConnected (square G) ∧ IsHighlyTreeConnected G := by
  exact ⟨fun hr => ⟨four_connected _ hn hr,high_of_threeOrder hδ ho⟩,
    fun h => rigid_of_threeOrder ho h.1⟩

end Counting

theorem ordered_square : OMA.R_molecular_graph_global_rigidity_conjecture_R2.H1 := by
  rintro n G hn hδ ⟨σ, hc, hl⟩
  exact ordered_case hn hδ (threeOrder_of_permutation (F := square G) (by omega) σ hc hl)

end MolOrder

theorem OMA.solution : OMA.R_molecular_graph_global_rigidity_conjecture_R2.H1 := MolOrder.ordered_square
