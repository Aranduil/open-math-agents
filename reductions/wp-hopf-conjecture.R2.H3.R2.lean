import OMAReductions.R_wp_hopf_conjecture_R2

-- Reduction wp-hopf-conjecture.R2.H3.R2 of step wp-hopf-conjecture.R2.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_hopf_conjecture_R2_H3_R2

open OMA.S_wp_hopf_conjecture
open scoped Manifold ContDiff
open AlgebraicTopology

open scoped MonoidAlgebra Matrix
open Matrix

/-
A finite propagation version of the L² index argument. See P. Pansu,
Introduction to L² Betti Numbers, p. 4, on the Hopf and Singer questions.
Only degrees of parity opposite to d need a vanishing result, and the
nonzero class can occur in any degree. No tower of finite covers is used.

Number cells of degree i by Fin (b (i+1)). D i is the boundary from degree
i to degree i-1, with zero end maps. Matrices act on the left over the
real group ring. Extracting the coefficient of the identity in the trace
gives a cyclic real trace even though the ring can be noncommutative.
-/

/-- A finite free model for the universal cover and its dual. The augmented
ranks downstairs compute ordinary rational Betti numbers. The sign character
at the other end allows for the orientation module. -/
def H1 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2*d)) M]
    [IsManifold (𝓡 (2*d)) ∞ M], 3 ≤ d → ∀ g : SmoothMetric (2*d) M,
    SectionalSign g (fun x => x < 0) → ∀ p : M,
    let G := FundamentalGroup M p
    ∀ [StarRing ℝ[G]], (∀ (x : ℝ[G]) (s : G), (star x).coeff s = x.coeff s⁻¹) →
    let a := MonoidAlgebra.lift ℝ ℝ G 1
    Infinite G ∧ ∃ (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G]),
      D 0 = 0 ∧ D (2*d+1) = 0 ∧ (∀ i, D i * D (i+1) = 0) ∧
      (∀ i ≤ 2*d, b (i+1) = Module.finrank ℚ
        (((singularHomologyFunctor (ModuleCat ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) +
        ((D i).map a).rank + ((D (i+1)).map a).rank) ∧
      0 < b 1 ∧ (∀ v, (∑ j, a (v j)) = 0 ↔ ∃ w, D 1 *ᵥ w = v) ∧
      (∀ i, 1 ≤ i → i ≤ 2*d → ∀ v, D i *ᵥ v = 0 ↔ ∃ w, D (i+1) *ᵥ w = v) ∧
      ∃ σ : G →* ℝ, (∀ s, σ s ^ 2 = 1) ∧ 0 < b (2*d+1) ∧
        (∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, (D (2*d))ᴴ *ᵥ w = v) ∧
        (∀ i < 2*d, ∀ v, (D (i+1))ᴴ *ᵥ v = 0 ↔ ∃ w, (D i)ᴴ *ᵥ w = v)

/-- In an ordinary free resolution, approximate each coordinate vector by
a boundary plus a coboundary. Only a prefix through two maps at a single
degree strictly below the middle, of parity opposite to d, is needed. -/
def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2*d)) M]
    [IsManifold (𝓡 (2*d)) ∞ M], 3 ≤ d → ∀ g : SmoothMetric (2*d) M,
    SectionalSign g (fun x => x < 0) → ∀ p : M,
    let G := FundamentalGroup M p
    ∀ [StarRing ℝ[G]], (∀ (x : ℝ[G]) (s : G), (star x).coeff s = x.coeff s⁻¹) →
    ∀ (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G]),
    0 < b 1 →
    (∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G 1 (v j)) = 0 ↔ ∃ w, D 1 *ᵥ w = v) →
    ∀ i, 1 ≤ i → i < d → Odd (d+i) →
    (∀ j, 1 ≤ j → j ≤ i → ∀ v, D j *ᵥ v = 0 ↔ ∃ w, D (j+1) *ᵥ w = v) →
    ∀ a : Fin (b (i+1)), ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := (Pi.single a 1 : Fin (b (i+1)) → ℝ[G]) - D (i+1) *ᵥ u - (D i)ᴴ *ᵥ v
             (∑ j, (star (w j) * w j).coeff 1) < ε

/-- A bounded nonzero functional in some degree killing both adjacent
images. This is the separate nonvanishing question. -/
def H3 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2*d)) M]
    [IsManifold (𝓡 (2*d)) ∞ M], 3 ≤ d → ∀ g : SmoothMetric (2*d) M,
    SectionalSign g (fun x => x < 0) → ∀ p : M,
    let G := FundamentalGroup M p
    ∀ [StarRing ℝ[G]], (∀ (x : ℝ[G]) (s : G), (star x).coeff s = x.coeff s⁻¹) →
    ∀ (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G]),
    0 < b 1 → D 0 = 0 → D (2*d+1) = 0 →
    (∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G 1 (v j)) = 0 ↔ ∃ w, D 1 *ᵥ w = v) →
    (∀ i, 1 ≤ i → i ≤ 2*d → ∀ v, D i *ᵥ v = 0 ↔ ∃ w, D (i+1) *ᵥ w = v) →
    ∃ i ≤ 2*d, ∃ a : Fin (b (i+1)), ∃ φ : (Fin (b (i+1)) → ℝ[G]) →ₗ[ℝ] ℝ,
      φ (Pi.single a 1) ≠ 0 ∧ (∀ u, φ (D (i+1) *ᵥ u) = 0) ∧
      (∀ v, φ ((D i)ᴴ *ᵥ v) = 0) ∧
      (∀ z, φ z ^ 2 ≤ ∑ j, (star (z j) * z j).coeff 1)

variable {G : Type} [Group G] {m n : ℕ}

-- Inversion on group elements induces the adjoint on matrices.
lemma groupRingStar (G : Type) [Group G] :
    ∃ _ : StarRing ℝ[G], ∀ (x : ℝ[G]) (g : G), (star x).coeff g = x.coeff g⁻¹ := by
  classical
  let s : ℝ[G] → ℝ[G] := fun x => .ofCoeff (x.coeff.equivMapDomain (Equiv.inv G))
  have hs (x : ℝ[G]) (g : G) : (s x).coeff g = x.coeff g⁻¹ := by
    simp [s, Finsupp.equivMapDomain_apply]
  have hmul (x y : ℝ[G]) : s (x*y) = s y * s x := by
    ext g
    rw [hs, MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_right]
    change _ = (x.coeff.equivMapDomain (Equiv.inv G)).sum _
    rw [Finsupp.sum_equivMapDomain]
    simp [hs, mul_comm]
  let inst : StarRing ℝ[G] := {
    star := s
    star_involutive := by
      intro x
      ext g
      rw [hs, hs, inv_inv]
    star_mul := hmul
    star_add := by
      intro x y
      change s (x+y) = s x + s y
      ext g
      simp only [hs, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  }
  exact ⟨inst, hs⟩

lemma deckTraceSwap (A : Matrix (Fin m) (Fin n) ℝ[G]) (B : Matrix (Fin n) (Fin m) ℝ[G]) :
    (A*B).trace.coeff 1 = (B*A).trace.coeff 1 := by
  classical
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_right]
  simp [mul_comm]

lemma deckTraceOne (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ[G]).trace.coeff 1 = (n : ℝ) := by
  simp [Matrix.trace]

variable [StarRing ℝ[G]]
  (hs : ∀ (x : ℝ[G]) (g : G), (star x).coeff g = x.coeff g⁻¹)

include hs in
lemma scalarStarModule : StarModule ℝ ℝ[G] := by
  constructor
  intro a x
  ext g
  simp [hs]

include hs in
lemma deckPositive (X : Matrix (Fin m) (Fin n) ℝ[G]) :
    0 ≤ (Xᴴ * X).trace.coeff 1 := by
  classical
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, conjTranspose_apply, MonoidAlgebra.coeff_mul_apply_right,
    one_mul, hs, inv_inv, Finsupp.sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _

include hs in
lemma deckPair (A B : Matrix (Fin m) (Fin n) ℝ[G]) :
    (Aᴴ * B).trace.coeff 1 = (Bᴴ * A).trace.coeff 1 := by
  have h : ((Aᴴ * B)ᴴ).trace = star (Aᴴ * B).trace := by
    exact Matrix.trace_conjTranspose _
  simpa [hs] using congrArg (fun z : ℝ[G] => z.coeff 1) h.symm

include hs in
lemma deckAdd (X Y : Matrix (Fin m) (Fin n) ℝ[G]) :
    ((X+Y)ᴴ * (X+Y)).trace.coeff 1 ≤
      2 * (Xᴴ * X).trace.coeff 1 + 2 * (Yᴴ * Y).trace.coeff 1 := by
  have h := deckPositive hs (X-Y)
  simp only [conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, trace_sub, trace_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply] at *
  linarith

include hs in
lemma deckGenerator (g : G) : star (MonoidAlgebra.of ℝ G g) * MonoidAlgebra.of ℝ G g = 1 := by
  classical
  have h : star (MonoidAlgebra.of ℝ G g) = MonoidAlgebra.of ℝ G g⁻¹ := by
    ext x
    simp [hs, MonoidAlgebra.of_apply, Finsupp.single_apply, inv_eq_iff_eq_inv]
  rw [h, ← map_mul, inv_mul_cancel, map_one]

-- A group element in a single matrix entry preserves the norm on one coordinate.
-- Extend the norm bound by addition and scalar multiplication.
include hs in
lemma deckBound (A : Matrix (Fin n) (Fin n) ℝ[G]) :
    ∃ C : ℝ, ∀ X : Matrix (Fin n) (Fin n) ℝ[G],
      ((A * X)ᴴ * (A * X)).trace.coeff 1 ≤ C * (Xᴴ * X).trace.coeff 1 := by
  let _ := scalarStarModule hs
  let P := fun B : Matrix (Fin n) (Fin n) ℝ[G] =>
    ∃ C : ℝ, ∀ X : Matrix (Fin n) (Fin n) ℝ[G],
      ((B * X)ᴴ * (B * X)).trace.coeff 1 ≤ C * (Xᴴ * X).trace.coeff 1
  have add : ∀ B D, P B → P D → P (B + D) := by
    rintro B D ⟨c,hc⟩ ⟨e,he⟩
    refine ⟨2*c + 2*e, fun X => ?_⟩
    rw [Matrix.add_mul]
    linarith [deckAdd hs (B*X) (D*X), hc X, he X]
  change P A
  refine Matrix.induction_on' A ?_ add ?_
  · exact ⟨0, by simp⟩
  intro i j x
  induction x using MonoidAlgebra.induction_on with
  | add y z hy hz => rw [Matrix.single_add]; exact add _ _ hy hz
  | smul a y hy =>
    obtain ⟨c,hc⟩ := hy
    rw [← Matrix.smul_single]
    refine ⟨a^2 * c, fun X => ?_⟩
    rw [Matrix.smul_mul, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, trace_smul, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, mul_assoc (a^2)]
    exact mul_le_mul_of_nonneg_left (hc X) (sq_nonneg _)
  | of g =>
    refine ⟨1, fun X => ?_⟩
    let U : Matrix (Fin n) (Fin n) ℝ[G] := Matrix.single i j (MonoidAlgebra.of ℝ G g)
    let Q : Matrix (Fin n) (Fin n) ℝ[G] := Matrix.single j j 1
    have hU : Uᴴ * U = Q := by
      simp only [U, Q, conjTranspose_single, single_mul_single_same, deckGenerator hs]
    have hQ : (1-Q)ᴴ * (1-Q) = 1-Q := by
      have he : Qᴴ = Q := by simp [Q]
      have hq : Q * Q = Q := by simp [Q, Matrix.single_mul_single_same]
      rw [conjTranspose_sub, conjTranspose_one, he, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hq, sub_self, sub_zero]
    have aux := deckPositive hs ((1-Q)*X)
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1-Q)ᴴ, hQ,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, trace_sub, MonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, sub_nonneg] at aux
    change ((U*X)ᴴ * (U*X)).trace.coeff 1 ≤ _
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, one_mul]
    exact aux

include hs in
lemma deckYoung (X Y : Matrix (Fin m) (Fin n) ℝ[G]) :
    2 * (Xᴴ * Y).trace.coeff 1 ≤ (Xᴴ * X).trace.coeff 1 + (Yᴴ * Y).trace.coeff 1 := by
  have h := deckPositive hs (X-Y)
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h
  linarith [deckPair hs X Y]

-- The explicit iteration K = 1 − t L² decreases energy by at least
-- t times the squared norm of L applied to the current iterate.
include hs in
lemma stepDrop (L : Matrix (Fin n) (Fin n) ℝ[G]) (hl : Lᴴ = L)
    {t C : ℝ} (ht : 0 < t) (htC : t*C ≤ 1)
    (hC : ∀ X : Matrix (Fin n) (Fin n) ℝ[G],
      ((L * X)ᴴ * (L * X)).trace.coeff 1 ≤ C * (Xᴴ * X).trace.coeff 1)
    (X : Matrix (Fin n) (Fin n) ℝ[G]) :
    let K := 1 - t • (L * L)
    ((K*X)ᴴ * (K*X)).trace.coeff 1 + t * ((L*X)ᴴ * (L*X)).trace.coeff 1 ≤
      (Xᴴ * X).trace.coeff 1 := by
  let _ := scalarStarModule hs
  have aux : t * ((L * (L*X))ᴴ * (L * (L*X))).trace.coeff 1 ≤
      ((L*X)ᴴ * (L*X)).trace.coeff 1 := by
    refine (mul_le_mul_of_nonneg_left (hC (L*X)) ht.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (deckPositive hs _) htC
  have a := mul_le_mul_of_nonneg_left aux ht.le
  dsimp only
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_mul, hl,
    Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a ⊢
  linarith

lemma tinyDrop (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (hm : Antitone e) (δ : ℝ) (hδ : 0 < δ) :
    ∃ j : ℕ, e (j+j) - e (j+j+1) < δ := by
  have hb : BddBelow (Set.range e) := ⟨0, by rintro _ ⟨i,rfl⟩; exact he i⟩
  obtain ⟨x,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty e)
    (show sInf (Set.range e) < sInf (Set.range e) + δ by linarith)
  have h : sInf (Set.range e) ≤ e (i+i+1) := csInf_le hb ⟨_,rfl⟩
  refine ⟨i, ?_⟩
  linarith [hm (show i ≤ i+i by omega)]

include hs in
lemma weightedSmall (Y X : Matrix (Fin m) (Fin n) ℝ[G])
    {δ r : ℝ} (hr : 0 < r)
    (hx : (Xᴴ * X).trace.coeff 1 < r * (δ/2))
    (hy : (Yᴴ * Y).trace.coeff 1 < δ / (2*r)) :
    2 * (Yᴴ * X).trace.coeff 1 < δ := by
  let _ := scalarStarModule hs
  have a := deckYoung hs (r • Y) X
  simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at a
  have b := (lt_div_iff₀ (by positivity : 0 < 2*r)).mp hy
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith [mul_lt_mul_of_pos_left b hr]

include hs in
lemma pairThreshold {M : ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ Y X : Matrix (Fin m) (Fin n) ℝ[G],
      (Xᴴ*X).trace.coeff 1 ≤ M → (Yᴴ*Y).trace.coeff 1 < η →
      2 * (Yᴴ*X).trace.coeff 1 < δ := by
  obtain ⟨r,hr⟩ := exists_gt (max 0 (M / (δ/2)))
  obtain ⟨hr0,hr1⟩ := max_lt_iff.mp hr
  have hr2 := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hr1
  exact ⟨δ/(2*r), by positivity, fun Y X hx hy => weightedSmall hs Y X hr0 (hx.trans_lt hr2) hy⟩

-- Average a sign character over arbitrarily many distinct group elements.
-- The augmentation stays one and the squared norm is the reciprocal size.
include hs in
lemma smallAugment [Infinite G] (σ : G →* ℝ) (hσ : ∀ g, σ g ^ 2 = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ[G], MonoidAlgebra.lift ℝ ℝ G σ x = 1 ∧ (star x * x).coeff 1 < ε := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq G k
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let x := ∑ g ∈ S, MonoidAlgebra.single g (σ g / (k:ℝ))
  have hx (g : G) : x.coeff g = if g ∈ S then σ g / k else 0 := by
    simp [x, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hsub : x.coeff.support ⊆ S := by
    intro g hg
    by_contra h
    exact Finsupp.mem_support_iff.mp hg (by simp [hx,h])
  refine ⟨x,?_,?_⟩
  · have hmul (g : G) : σ g / (k:ℝ) * σ g = 1 / k := by
      rw [div_mul_eq_mul_div, ← sq, hσ]
    simp only [x, map_sum, MonoidAlgebra.lift_single, smul_eq_mul, hmul, Finset.sum_const,
      nsmul_eq_mul, hS]
    field_simp
  · rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
    have hsum (g : G) (hg : g ∈ S) :
        (star x).coeff (1*g⁻¹) * x.coeff g = 1 / (k:ℝ)^2 := by
      rw [one_mul, hs, inv_inv, hx, if_pos hg, ← sq, div_pow, hσ]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, hS]
    have hk1 := (div_lt_iff₀ hε).mp hk
    field_simp
    nlinarith

include hs in
lemma endDensity [Infinite G] (σ : G →* ℝ) (hσ : ∀ s, σ s ^ 2 = 1)
    (A : Matrix (Fin n) (Fin m) ℝ[G])
    (ha : ∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, A *ᵥ w = v)
    (a : Fin n) (ε : ℝ) (hε : 0 < ε) :
    ∃ u, let w := Pi.single a 1 - A *ᵥ u
         (∑ j, (star (w j) * w j).coeff 1) < ε := by
  obtain ⟨x,hx,hsmall⟩ := smallAugment hs σ hσ ε hε
  obtain ⟨u,hu⟩ := (ha (Pi.single a 1 - Pi.single a x)).mp (by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j = a <;> simp [h, hx])
  refine ⟨u,?_⟩
  dsimp only
  rw [hu, sub_sub_cancel]
  rw [Finset.sum_eq_single a]
  · simpa using hsmall
  · intro j _ hj
    simp [hj]
  · simp

lemma traceColumns (X : Matrix (Fin m) (Fin n) ℝ[G]) :
    (Xᴴ * X).trace.coeff 1 =
      ∑ i, ∑ j, (star (X j i) * X j i).coeff 1 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

include hs in
lemma oneColumn (X : Matrix (Fin n) (Fin n) ℝ[G]) (i : Fin n) :
    (∑ j, (star (X j i) * X j i).coeff 1) ≤ (Xᴴ * X).trace.coeff 1 := by
  classical
  rw [traceColumns]
  refine Finset.single_le_sum (f := fun i => ∑ j, (star (X j i) * X j i).coeff 1)
    (fun a _ => Finset.sum_nonneg fun j _ => ?_) (Finset.mem_univ i)
  simp only [MonoidAlgebra.coeff_mul_apply_right, one_mul, hs, inv_inv, Finsupp.sum]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma assemble {p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ[G]) (B : Matrix (Fin n) (Fin p) ℝ[G])
    (hd : ∀ a : Fin n, ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := Pi.single a 1 - A *ᵥ u - B *ᵥ v
             (∑ j, (star (w j) * w j).coeff 1) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Matrix (Fin m) (Fin n) ℝ[G]) (V : Matrix (Fin p) (Fin n) ℝ[G]),
      ((1 - A*U - B*V)ᴴ * (1 - A*U - B*V)).trace.coeff 1 < ε := by
  let δ := ε / ((n:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  choose u v huv using fun a => hd a δ hδ
  let U := Matrix.of fun i j => u j i
  let V := Matrix.of fun i j => v j i
  refine ⟨U,V,?_⟩
  rw [traceColumns]
  apply lt_of_le_of_lt (b := ∑ _ : Fin n, δ)
  · refine Finset.sum_le_sum fun i _ => ?_
    simpa only [Matrix.sub_apply, Matrix.one_apply, U, V, Matrix.mul_apply, Matrix.of_apply,
      Pi.sub_apply, Pi.single_apply, Matrix.mulVec, dotProduct] using (huv i).le
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have : δ * ((n:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

include hs in
lemma liftWitness {p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ[G]) (B : Matrix (Fin n) (Fin p) ℝ[G])
    (a : Fin n) (φ : (Fin n → ℝ[G]) →ₗ[ℝ] ℝ)
    (hφ : φ (Pi.single a 1) ≠ 0)
    (ha : ∀ u, φ (A *ᵥ u) = 0) (hb : ∀ v, φ (B *ᵥ v) = 0)
    (hbd : ∀ z, φ z ^ 2 ≤ ∑ j, (star (z j) * z j).coeff 1) :
    ∃ ψ : Matrix (Fin n) (Fin n) ℝ[G] →ₗ[ℝ] ℝ,
      ψ 1 ≠ 0 ∧ (∀ X, ψ ((A*Aᴴ+B*Bᴴ) * X) = 0) ∧
      (∀ X, ψ X ^ 2 ≤ (Xᴴ*X).trace.coeff 1) := by
  let ψ : Matrix (Fin n) (Fin n) ℝ[G] →ₗ[ℝ] ℝ :=
    { toFun := fun X => φ (X *ᵥ Pi.single a 1)
      map_add' := by intros; rw [Matrix.add_mulVec, map_add]
      map_smul' := by intros; rw [Matrix.smul_mulVec, map_smul]; rfl }
  refine ⟨ψ, ?_, ?_, ?_⟩
  · change φ (1 *ᵥ Pi.single a 1) ≠ 0
    rwa [Matrix.one_mulVec]
  · intro X
    change φ (_ *ᵥ Pi.single a 1) = 0
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      map_add, ha, hb, add_zero]
  · intro X
    change φ (X *ᵥ Pi.single a 1) ^ 2 ≤ _
    rw [Matrix.mulVec_single_one]
    exact (hbd _).trans (oneColumn hs X a)

-- Pair Z with an approximation of the identity. Small LZ controls both
-- adjoint images because their squared norms add up to the pairing of LZ and Z.
include hs in
lemma imageThreshold {p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ[G]) (B : Matrix (Fin n) (Fin p) ℝ[G])
    (U : Matrix (Fin m) (Fin n) ℝ[G]) (V : Matrix (Fin p) (Fin n) ℝ[G])
    {δ : ℝ} (hδ : 0 < δ)
    (hc : ((1-A*U-B*V)ᴴ * (1-A*U-B*V)).trace.coeff 1 < δ) :
    let L := A*Aᴴ + B*Bᴴ
    ∃ η : ℝ, 0 < η ∧ ∀ Z : Matrix (Fin n) (Fin n) ℝ[G],
      Zᴴ = Z → (Zᴴ*Z).trace.coeff 1 ≤ (n:ℝ) → ((L*Z)ᴴ*(L*Z)).trace.coeff 1 < η →
      2 * Z.trace.coeff 1 < (Zᴴ * Z).trace.coeff 1 + 3*δ := by
  intro L
  obtain ⟨r,hr,hu⟩ := pairThreshold (m := m) (n := n) hs (M := (Uᴴ*U).trace.coeff 1) hδ
  obtain ⟨s,hs',hv⟩ := pairThreshold (m := p) (n := n) hs (M := (Vᴴ*V).trace.coeff 1) hδ
  obtain ⟨η,hη,h⟩ := pairThreshold (m := n) (n := n) hs (M := n)
    (show 0 < min r s from lt_min hr hs')
  refine ⟨η,hη,fun Z hz hn hη' => ?_⟩
  have hg := h (L*Z) Z hn hη'
  have ident : ((L*Z)ᴴ * Z).trace.coeff 1 =
      ((Aᴴ*Z)ᴴ * (Aᴴ*Z)).trace.coeff 1 + ((Bᴴ*Z)ᴴ * (Bᴴ*Z)).trace.coeff 1 := by
    simp only [L, conjTranspose_mul, conjTranspose_add, conjTranspose_conjTranspose,
      Matrix.add_mul, Matrix.mul_assoc, trace_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply]
  rw [ident] at hg
  obtain ⟨hg1,hg2⟩ := lt_min_iff.mp hg
  have h1 := hu (Aᴴ*Z) U le_rfl (by
    linarith [deckPositive hs (Aᴴ*Z), deckPositive hs (Bᴴ*Z)])
  have h2 := hv (Bᴴ*Z) V le_rfl (by
    linarith [deckPositive hs (Aᴴ*Z), deckPositive hs (Bᴴ*Z)])
  have h3 := deckYoung hs Z (1 - A*U - B*V)
  simp only [Matrix.mul_sub, Matrix.mul_one, trace_sub, MonoidAlgebra.coeff_sub,
    Finsupp.sub_apply] at h3 hc
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] at h1 h2
  rw [hz] at h1 h2 h3 ⊢
  linarith

-- At a small drop in the decreasing energy sequence, use Z = K^(2j).
-- Its trace is the energy at j and its own energy is at most that much.
include hs in
lemma traceDecay {p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ[G]) (B : Matrix (Fin n) (Fin p) ℝ[G])
    (L : Matrix (Fin n) (Fin n) ℝ[G]) (hl' : L = A*Aᴴ + B*Bᴴ)
    {C t : ℝ} (ht : 0 < t) (htC : t*C ≤ 1)
    (hC : ∀ X : Matrix (Fin n) (Fin n) ℝ[G],
      ((L * X)ᴴ * (L * X)).trace.coeff 1 ≤ C * (Xᴴ * X).trace.coeff 1)
    (hd : ∀ a : Fin n, ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := Pi.single a 1 - A *ᵥ u - B *ᵥ v
             (∑ j, (star (w j) * w j).coeff 1) < ε)
    (ε : ℝ) (hε : 0 < ε) :
    let K := 1 - t • (L * L)
    ∀ᶠ j : ℕ in Filter.atTop, (K^(j+j)).trace.coeff 1 < ε := by
  let _ := scalarStarModule hs
  intro K
  have hl : Lᴴ = L := by rw [hl']; simp
  have hk : Kᴴ = K := by simp [K, conjTranspose_smul, hl]
  let e := fun j : ℕ => ((K^j)ᴴ * K^j).trace.coeff 1
  have he : ∀ j, 0 ≤ e j := fun j => deckPositive hs (K^j)
  have heq (j : ℕ) : e j = (K^(j+j)).trace.coeff 1 := by
    simp only [e, Matrix.conjTranspose_pow, hk, pow_add]
  have drop (j : ℕ) : e (j+1) + t * ((L*K^j)ᴴ * (L*K^j)).trace.coeff 1 ≤ e j := by
    unfold e
    rw [pow_succ']
    exact stepDrop hs L hl ht htC hC (K^j)
  have hm : Antitone e := by
    apply antitone_nat_of_succ_le
    intro j
    exact (le_add_of_nonneg_right (mul_nonneg ht.le (deckPositive hs _))).trans (drop j)
  obtain ⟨U,V,hUV⟩ := assemble A B hd (show 0 < ε/3 by positivity)
  obtain ⟨η,hη,hz⟩ := imageThreshold hs A B U V (show 0 < ε/3 by positivity) hUV
  obtain ⟨j,hj⟩ := tinyDrop e he hm (t*η) (by positivity)
  have hy : ((L*K^(j+j))ᴴ * (L*K^(j+j))).trace.coeff 1 < η := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith [drop (j+j)]
  have hn : e (j+j) ≤ (n:ℝ) := by
    have h0 : e 0 = (n:ℝ) := by rw [heq, zero_add, pow_zero, deckTraceOne]
    exact (hm (Nat.zero_le _)).trans_eq h0
  rw [hl'] at hy
  have h := hz (K^(j+j)) (by rw [conjTranspose_pow, hk]) hn hy
  rw [← heq j] at h
  change 2 * e j < e (j+j) + 3 * (ε/3) at h
  have hsmall : e j < ε := by linarith [hm (show j ≤ j+j by omega)]
  refine Filter.eventually_atTop.mpr ⟨j, fun k hk' => ?_⟩
  rw [← heq]
  exact (hm hk').trans_lt hsmall

lemma altCancel (d N : ℕ) (r : ℕ → ℝ) (h0 : r 0 = 0) (hN : r (N+1) = 0) :
    (∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * (r i + r (i+1))) = 0 := by
  let f := fun i => (-1 : ℝ)^(d+i) * r i
  have h (i : ℕ) : (-1 : ℝ)^(d+i) * (r i + r (i+1)) = -(f (i+1)-f i) := by
    dsimp [f]
    rw [← Nat.add_assoc, pow_succ]
    ring
  simp_rw [h]
  rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
  simp [f, h0, hN]

section Chains
variable {b : ℕ → ℕ} (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G])
    (L : ∀ i, Matrix (Fin (b (i+1))) (Fin (b (i+1))) ℝ[G])
    (hL : ∀ i, L i = D (i+1) * (D (i+1))ᴴ + (D i)ᴴ * D i)
    (hD : ∀ i, D i * D (i+1) = 0)

include hL hD in
lemma chainComm (i : ℕ) : L i * D (i+1) = D (i+1) * L (i+1) := by
  rw [hL, hL, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (D i)ᴴ, hD,
    ← Matrix.mul_assoc (D (i+1)) (D (i+1+1)), hD, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_assoc]

include hL in
lemma cancelLaplacian (Z : ∀ i, Matrix (Fin (b (i+1))) (Fin (b (i+1))) ℝ[G])
    (hZ : ∀ i, Z i * D (i+1) = D (i+1) * Z (i+1))
    (d N : ℕ) (h0 : D 0 = 0) (hN : D (N+1) = 0) :
    (∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * (Z i * L i).trace.coeff 1) = 0 := by
  let r := fun i => (Z i * (D i)ᴴ * D i).trace.coeff 1
  have step (i : ℕ) : (Z i * L i).trace.coeff 1 = r i + r (i+1) := by
    rw [hL, Matrix.mul_add, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, trace_add,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, deckTraceSwap (D (i+1)),
      ← Matrix.mul_assoc (Z i), add_comm]
  simp_rw [step]
  exact altCancel d N r (by simp [r, h0]) (by simp [r, hN])

-- Adjacent contributions cancel by cyclicity at every finite iterate.
include hL hD in
lemma heatIndex (d N : ℕ) (h0 : D 0 = 0) (hN : D (N+1) = 0) (t : ℝ) (k : ℕ) :
    let K := fun i => 1 - t • (L i * L i)
    (∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * ((K i)^k).trace.coeff 1) =
      ∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * (b (i+1) : ℝ) := by
  intro K
  have hc := chainComm D L hL hD
  have hk (i j : ℕ) : (K i)^j * D (i+1) = D (i+1) * (K (i+1))^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
      congr 1
      simp only [K, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [hc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  induction k with
  | zero => simp only [pow_zero, deckTraceOne]
  | succ k ih =>
    have hz (i : ℕ) :
        ((K i)^k * L i) * D (i+1) = D (i+1) * ((K (i+1))^k * L (i+1)) := by
      rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc]
    have h := cancelLaplacian D L hL (fun i => (K i)^k * L i) hz d N h0 hN
    have step (i : ℕ) : (-1 : ℝ)^(d+i) * ((K i)^(k+1)).trace.coeff 1 =
        (-1 : ℝ)^(d+i) * ((K i)^k).trace.coeff 1 -
          t * ((-1 : ℝ)^(d+i) * ((K i)^k * L i * L i).trace.coeff 1) := by
      rw [pow_succ]
      conv => lhs; rhs; arg 1; arg 1; rhs; unfold K
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        trace_sub, trace_smul, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    simp_rw [step]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, ih, mul_zero, sub_zero]

end Chains

lemma commonStep (N : ℕ) (C : ℕ → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ≤ N, t*C i ≤ 1 := by
  let B := (∑ i ∈ Finset.range (N+1), |C i|) + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B⁻¹, inv_pos.mpr hB, fun i hi => ?_⟩
  rw [inv_mul_le_iff₀ hB, mul_one]
  have := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (le_abs_self _).trans (this.trans (le_add_of_nonneg_right zero_le_one))

-- Use one common iterate to make the sum of every adverse contribution
-- smaller than the single uniform lower bound provided by the functional.
lemma signedPos (d N : ℕ) (e : ℕ → ℕ → ℝ) (a : ℝ)
    (ha : ∀ j, (∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * e i j) = a)
    (he : ∀ i j, 0 ≤ e i j)
    (hd : ∀ i ≤ N, Odd (d+i) → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in Filter.atTop, e i j < ε)
    (hw : ∃ i ≤ N, ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ e i j) :
    0 < a := by
  obtain ⟨k,hk,c,hc,h⟩ := hw
  let S := Finset.range (N+1)
  have hkS : k ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨k,hkS⟩
  let ε := c / (4*S.card)
  have hε : 0 < ε := by unfold ε; positivity
  have hall : ∀ᶠ j : ℕ in Filter.atTop, ∀ i ∈ S, e i j - 2*ε ≤ (-1 : ℝ)^(d+i) * e i j := by
    apply (Finset.eventually_all S).mpr
    intro i hi
    rcases neg_one_pow_eq_or ℝ (d+i) with h1 | h1
    · exact Filter.Eventually.of_forall fun j => by rw [h1]; linarith
    · have hi' : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hodd := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℝ) ≠ 1)).mp h1
      exact (hd i hi' hodd ε hε).mono fun j hj => by rw [h1]; linarith
  obtain ⟨j,hj⟩ := hall.exists
  have hb := Finset.sum_le_sum hj
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hb
  have hl : e k j ≤ ∑ i ∈ S, e i j := Finset.single_le_sum (f := fun i => e i j)
    (fun i _ => he i j) hkS
  have hcancel : ε * (4*S.card) = c := div_mul_cancel₀ c (by positivity)
  rw [← ha j]
  change 0 < ∑ i ∈ S, (-1 : ℝ)^(d+i) * e i j
  linarith [h j]

lemma witnessBound (L : Matrix (Fin n) (Fin n) ℝ[G]) (t : ℝ)
    (φ : Matrix (Fin n) (Fin n) ℝ[G] →ₗ[ℝ] ℝ)
    (hann : ∀ X, φ (L*X) = 0)
    (hbd : ∀ X, φ X ^ 2 ≤ (Xᴴ*X).trace.coeff 1) (j : ℕ) :
    let K := 1 - t • (L*L)
    φ 1 ^ 2 ≤ ((K^j)ᴴ*K^j).trace.coeff 1 := by
  intro K
  have h (k : ℕ) : φ (K^k) = φ 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih =>
      rw [pow_succ']
      change φ ((1 - t • (L*L)) * K^k) = _
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, map_sub, map_smul,
        hann, smul_zero, sub_zero, ih]
  simpa only [h] using hbd (K^j)

include hs in
lemma chainSign {b : ℕ → ℕ} (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G])
    (d N : ℕ) (h0 : D 0 = 0) (hN : D (N+1) = 0) (hD : ∀ i, D i * D (i+1) = 0)
    (L : ∀ i, Matrix (Fin (b (i+1))) (Fin (b (i+1))) ℝ[G])
    (hL : ∀ i, L i = D (i+1) * (D (i+1))ᴴ + (D i)ᴴ * D i)
    (hd : ∀ i ≤ N, Odd (d+i) → ∀ a : Fin (b (i+1)), ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := Pi.single a 1 - D (i+1) *ᵥ u - (D i)ᴴ *ᵥ v
             (∑ j, (star (w j) * w j).coeff 1) < ε)
    (hw : ∃ i ≤ N, ∃ a : Fin (b (i+1)), ∃ φ : (Fin (b (i+1)) → ℝ[G]) →ₗ[ℝ] ℝ,
      φ (Pi.single a 1) ≠ 0 ∧ (∀ u, φ (D (i+1) *ᵥ u) = 0) ∧
      (∀ v, φ ((D i)ᴴ *ᵥ v) = 0) ∧
      (∀ z, φ z ^ 2 ≤ ∑ j, (star (z j) * z j).coeff 1)) :
    0 < ∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * (b (i+1) : ℝ) := by
  let _ := scalarStarModule hs
  choose C hC using fun i => deckBound hs (L i)
  obtain ⟨t,ht,htC⟩ := commonStep N C
  let K := fun i => 1 - t • (L i * L i)
  let e := fun i j => ((K i)^(j+j)).trace.coeff 1
  have hl (i : ℕ) : (L i)ᴴ = L i := by rw [hL]; simp
  have he (i j : ℕ) : e i j = (((K i)^j)ᴴ * (K i)^j).trace.coeff 1 := by
    have hk : (K i)ᴴ = K i := by simp [K, hl]
    simp only [e, pow_add, conjTranspose_pow, hk]
  apply signedPos d N e
  · exact fun j => heatIndex D L hL hD d N h0 hN t (j+j)
  · intro i j
    rw [he]
    exact deckPositive hs _
  · intro i hi ho ε hε
    exact traceDecay hs (D (i+1)) (D i)ᴴ (L i)
      (by rw [conjTranspose_conjTranspose, hL]) ht (htC i hi) (hC i) (hd i hi ho) ε hε
  · obtain ⟨i,hi,a,f,hf,ha,hb,hf'⟩ := hw
    obtain ⟨φ,hφ,hann,hbd⟩ := liftWitness hs (D (i+1)) (D i)ᴴ a f hf ha hb hf'
    rw [conjTranspose_conjTranspose, ← hL] at hann
    refine ⟨i,hi,φ 1 ^ 2,sq_pos_of_ne_zero hφ,fun j => ?_⟩
    rw [he]
    exact witnessBound (L i) t φ hann hbd j

lemma baseCounts (d N : ℕ) (b r β : ℕ → ℕ) (h0 : r 0 = 0) (hN : r (N+1) = 0)
    (h : ∀ i ≤ N, b (i+1) = β i + r i + r (i+1)) :
    (∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * (b (i+1) : ℝ)) =
      ∑ i ∈ Finset.range (N+1), (-1 : ℝ)^(d+i) * (β i : ℝ) := by
  have hzero := altCancel d N (fun i => (r i : ℝ)) (by simp [h0]) (by simp [hN])
  conv => rhs; rw [← add_zero (∑ i ∈ Finset.range (N+1), _), ← hzero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  push_cast
  ring

-- Multiplication of each coefficient by the orientation character
-- preserves the trace and the involution and untwists the augmentation.
include hs in
lemma twistRing (σ : G →* ℝ) (hσ : ∀ s, σ s ^ 2 = 1) :
    ∃ T : ℝ[G] →ₐ[ℝ] ℝ[G], Function.Involutive T ∧
      (∀ x, MonoidAlgebra.lift ℝ ℝ G 1 (T x) = MonoidAlgebra.lift ℝ ℝ G σ x) ∧
      (∀ x, T (star x) = star (T x)) ∧ (∀ x, (T x).coeff 1 = x.coeff 1) := by
  classical
  let F : G →* ℝ[G] :=
    { toFun := fun g => σ g • MonoidAlgebra.of ℝ G g
      map_one' := by rw [map_one, map_one, one_smul]
      map_mul' := by
        intro g h
        simp only [map_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (σ g)] }
  let T := MonoidAlgebra.lift ℝ ℝ[G] G F
  have hT (x : ℝ[G]) (g : G) : (T x).coeff g = σ g * x.coeff g := by
    induction x using MonoidAlgebra.induction_on with
    | of a =>
      rw [show T (MonoidAlgebra.of ℝ G a) = σ a • MonoidAlgebra.of ℝ G a from
        MonoidAlgebra.lift_of F a]
      by_cases h : a = g <;> simp [MonoidAlgebra.of_apply, h]
    | add x y hx hy => simp [hx, hy, mul_add]
    | smul a x hx => simp [hx, mul_left_comm]
  have ht (x : ℝ[G]) : T (T x) = x := by
    ext g
    rw [hT, hT, ← mul_assoc, ← sq, hσ, one_mul]
  refine ⟨T,ht,?_,?_,fun x => by rw [hT, map_one, one_mul]⟩
  · intro x
    induction x using MonoidAlgebra.induction_on with
    | of a =>
      rw [show T (MonoidAlgebra.of ℝ G a) = σ a • MonoidAlgebra.of ℝ G a from
        MonoidAlgebra.lift_of F a, map_smul, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
      simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul a x hx => simp only [map_smul, hx]
  · intro x
    ext g
    have hi : σ g⁻¹ = σ g := by
      calc
        σ g⁻¹ = σ g⁻¹ * (σ g * σ g) := by rw [← sq, hσ, mul_one]
        _ = σ g := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [hT, hs, hs, hT, hi]

omit [StarRing ℝ[G]] in
lemma twistAction (T : ℝ[G] →ₐ[ℝ] ℝ[G])
    (A : Matrix (Fin m) (Fin n) ℝ[G]) (v : Fin n → ℝ[G]) :
    (fun i => T ((A *ᵥ v) i)) = A.map T *ᵥ (fun j => T (v j)) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

omit [StarRing ℝ[G]] in
lemma untwistAction (T : ℝ[G] →ₐ[ℝ] ℝ[G]) (ht : Function.Involutive T)
    (A : Matrix (Fin m) (Fin n) ℝ[G]) (v : Fin n → ℝ[G]) :
    (fun i => T ((A.map T *ᵥ v) i)) = A *ᵥ (fun j => T (v j)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, ht _]

omit [StarRing ℝ[G]] in
lemma twistExact {p : ℕ} (T : ℝ[G] →ₐ[ℝ] ℝ[G]) (ht : Function.Involutive T)
    (A : Matrix (Fin m) (Fin n) ℝ[G]) (B : Matrix (Fin n) (Fin p) ℝ[G])
    (hex : ∀ v, A *ᵥ v = 0 ↔ ∃ w, B *ᵥ w = v) :
    ∀ v, A.map T *ᵥ v = 0 ↔ ∃ w, B.map T *ᵥ w = v := by
  intro v
  have hA : (fun j => T ((A *ᵥ (fun j => T (v j))) j)) = A.map T *ᵥ v := by
    simp only [twistAction, ht _]
  constructor
  · intro h
    have hv : A *ᵥ (fun j => T (v j)) = 0 := by
      funext i
      apply ht.injective
      simpa using congrFun (hA.trans h) i
    obtain ⟨w,hw⟩ := (hex _).mp hv
    exact ⟨fun j => T (w j), by rw [← twistAction, hw]; simp only [ht _]⟩
  · rintro ⟨w,rfl⟩
    have hw := (hex _).mpr ⟨fun j => T (w j), rfl⟩
    rw [← hA, untwistAction T ht B w]
    simp only [hw, Pi.zero_apply, map_zero]
    rfl

omit [StarRing ℝ[G]] in
lemma twistAugment (σ : G →* ℝ) (T : ℝ[G] →ₐ[ℝ] ℝ[G]) (ht : Function.Involutive T)
    (hT : ∀ x, MonoidAlgebra.lift ℝ ℝ G 1 (T x) = MonoidAlgebra.lift ℝ ℝ G σ x)
    (A : Matrix (Fin n) (Fin m) ℝ[G])
    (ha : ∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, A *ᵥ w = v) :
    ∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G 1 (v j)) = 0 ↔ ∃ w, A.map T *ᵥ w = v := by
  intro v
  have h := ha (fun i => T (v i))
  simp only [← hT, ht _] at h
  rw [h]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨fun j => T (w j), by rw [← twistAction, hw]; simp only [ht _]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨fun j => T (w j), (untwistAction T ht A w).symm⟩

lemma twistDensity {p : ℕ} (T : ℝ[G] →ₐ[ℝ] ℝ[G]) (ht : Function.Involutive T)
    (hstar : ∀ x, T (star x) = star (T x)) (hcoeff : ∀ x, (T x).coeff 1 = x.coeff 1)
    (A : Matrix (Fin n) (Fin m) ℝ[G]) (B : Matrix (Fin p) (Fin n) ℝ[G])
    (a : Fin n) (ε : ℝ)
    (h : ∃ u v, let w := Pi.single a 1 - A.map T *ᵥ u - (B.map T)ᴴ *ᵥ v
                (∑ j, (star (w j) * w j).coeff 1) < ε) :
    ∃ u v, let w := Pi.single a 1 - A *ᵥ u - Bᴴ *ᵥ v
           (∑ j, (star (w j) * w j).coeff 1) < ε := by
  have hb : (B.map T)ᴴ = Bᴴ.map T := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, hstar]
  rw [hb] at h
  obtain ⟨u,v,h⟩ := h
  let w := Pi.single a (1 : ℝ[G]) - A.map T *ᵥ u - Bᴴ.map T *ᵥ v
  have hw : (fun i => T (w i)) =
      Pi.single a 1 - A *ᵥ (fun i => T (u i)) - Bᴴ *ᵥ (fun i => T (v i)) := by
    rw [← untwistAction T ht A u, ← untwistAction T ht Bᴴ v]
    funext i
    by_cases h : i = a <;> simp [w, h]
  refine ⟨fun i => T (u i),fun i => T (v i),?_⟩
  dsimp only
  rw [← hw]
  simpa only [← hstar, ← map_mul, hcoeff] using
    (show (∑ j, (star (w j) * w j).coeff 1) < ε from h)

include hs in
lemma twistedLower {d : ℕ}
    (low :
      ∀ (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G]),
      0 < b 1 →
      (∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G 1 (v j)) = 0 ↔ ∃ w, D 1 *ᵥ w = v) →
      ∀ i, 1 ≤ i → i < d → Odd (d+i) →
      (∀ j, 1 ≤ j → j ≤ i → ∀ v, D j *ᵥ v = 0 ↔ ∃ w, D (j+1) *ᵥ w = v) →
      ∀ a : Fin (b (i+1)), ∀ ε : ℝ, 0 < ε →
        ∃ u v, let w := (Pi.single a 1 : Fin (b (i+1)) → ℝ[G]) - D (i+1) *ᵥ u - (D i)ᴴ *ᵥ v
               (∑ j, (star (w j) * w j).coeff 1) < ε) :
    ∀ (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G]),
    ∀ (σ : G →* ℝ), (∀ s, σ s ^ 2 = 1) → 0 < b 1 →
    (∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, D 1 *ᵥ w = v) →
    ∀ i, 1 ≤ i → i < d → Odd (d+i) →
    (∀ j, 1 ≤ j → j ≤ i → ∀ v, D j *ᵥ v = 0 ↔ ∃ w, D (j+1) *ᵥ w = v) →
    ∀ a : Fin (b (i+1)), ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := (Pi.single a 1 : Fin (b (i+1)) → ℝ[G]) - D (i+1) *ᵥ u - (D i)ᴴ *ᵥ v
             (∑ j, (star (w j) * w j).coeff 1) < ε := by
  intro b D σ hσ hb ha i hi hi' ho hprefix a ε hε
  obtain ⟨T,ht,hT,hs',hc⟩ := twistRing hs σ hσ
  have h := low b (fun i => (D i).map T) hb (twistAugment σ T ht hT (D 1) ha) i hi hi' ho
    (fun j hj hj' => twistExact T ht (D j) (D (j+1)) (hprefix j hj hj')) a ε hε
  exact twistDensity T ht hs' hc (D (i+1)) (D i) a ε h

omit [Group G] [StarRing ℝ[G]] in
lemma movePair (P : ∀ m n p : ℕ, Matrix (Fin m) (Fin n) ℝ[G] →
    Matrix (Fin n) (Fin p) ℝ[G] → Prop)
    {l m n l' m' n' : ℕ} {A : Matrix (Fin l) (Fin m) ℝ[G]}
    {B : Matrix (Fin m) (Fin n) ℝ[G]} {A' : Matrix (Fin l') (Fin m') ℝ[G]}
    {B' : Matrix (Fin m') (Fin n') ℝ[G]}
    (hl : l = l') (hm : m = m') (hn : n = n') (ha : HEq A A') (hb : HEq B B') :
    P l m n A B ↔ P l' m' n' A' B' := by
  subst l' m' n'
  rw [eq_of_heq ha, eq_of_heq hb]

-- Reverse the complex using the adjoints and transport the changing sizes.
lemma reversePrefix (N : ℕ) (b : ℕ → ℕ)
    (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G]) :
    let c := fun j => b (N+2-j)
    ∃ E : ∀ i, Matrix (Fin (c i)) (Fin (c (i+1))) ℝ[G],
      ∀ j k : ℕ, j+k = N+1 → HEq (E j) (D k)ᴴ := by
  intro c
  have h (j : ℕ) (hj : j ≤ N+1) :
      Matrix (Fin (b (N+1-j+1))) (Fin (b (N+1-j))) ℝ[G] =
      Matrix (Fin (c j)) (Fin (c (j+1))) ℝ[G] := by
    dsimp [c]
    rw [show N+2-j = N+1-j+1 by omega, show N+2-(j+1) = N+1-j by omega]
  refine ⟨fun j => if hj : j ≤ N+1 then cast (h j hj) (D (N+1-j))ᴴ else 0, ?_⟩
  intro j k hjk
  dsimp only
  rw [dif_pos (show j ≤ N+1 by omega)]
  have hke : k = N+1-j := by omega
  subst k
  exact cast_heq _ _

lemma dualDensity {d : ℕ} (hd : 3 ≤ d)
    (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G])
    (σ : G →* ℝ) (hb : 0 < b (2*d+1))
    (ha : ∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, (D (2*d))ᴴ *ᵥ w = v)
    (hex : ∀ i < 2*d, ∀ v, (D (i+1))ᴴ *ᵥ v = 0 ↔ ∃ w, (D i)ᴴ *ᵥ w = v)
    (low : ∀ (c : ℕ → ℕ) (E : ∀ j, Matrix (Fin (c j)) (Fin (c (j+1))) ℝ[G]),
      0 < c 1 →
      (∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, E 1 *ᵥ w = v) →
      ∀ j, 1 ≤ j → j < d → Odd (d+j) →
      (∀ l, 1 ≤ l → l ≤ j → ∀ v, E l *ᵥ v = 0 ↔ ∃ w, E (l+1) *ᵥ w = v) →
      ∀ a : Fin (c (j+1)), ∀ ε : ℝ, 0 < ε →
        ∃ u v, let w := Pi.single a 1 - E (j+1) *ᵥ u - (E j)ᴴ *ᵥ v
               (∑ r, (star (w r) * w r).coeff 1) < ε)
    (i : ℕ) (hi : d < i) (hi' : i < 2*d) (ho : Odd (d+i)) :
    ∀ a : Fin (b (i+1)), ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := Pi.single a 1 - D (i+1) *ᵥ u - (D i)ᴴ *ᵥ v
             (∑ j, (star (w j) * w j).coeff 1) < ε := by
  let c := fun j => b (2*d+2-j)
  obtain ⟨E,hE⟩ := reversePrefix (2*d) b D
  have he1 : E 1 = (D (2*d))ᴴ := eq_of_heq (hE 1 (2*d) (by omega))
  let j := 2*d-i
  have hj : Odd (d+j) := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨2*d-k-1, by omega⟩
  have transfer (l k : ℕ) (he : l+k = 2*d)
      (P : ∀ u v w : ℕ, Matrix (Fin u) (Fin v) ℝ[G] → Matrix (Fin v) (Fin w) ℝ[G] → Prop) :
      P (c l) (c (l+1)) (c (l+1+1)) (E l) (E (l+1)) ↔
      P (b (k+1+1)) (b (k+1)) (b k) (D (k+1))ᴴ (D k)ᴴ :=
    movePair P (congrArg b (by omega)) (congrArg b (by omega)) (congrArg b (by omega))
      (hE l (k+1) (by omega)) (hE (l+1) k (by omega))
  have hlow := low c E hb (by rw [he1]; exact ha) j (by omega) (by omega) hj (by
    intro l hl hlj
    apply (transfer l (2*d-l) (by omega)
      (fun _ _ _ A B => ∀ v, A *ᵥ v = 0 ↔ ∃ w, B *ᵥ w = v)).mpr
    exact hex (2*d-l) (by omega))
  have h := (transfer j i (by omega) (fun _ r _ A B =>
    ∀ a : Fin r, ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := Pi.single a 1 - B *ᵥ u - Aᴴ *ᵥ v
             (∑ z, (star (w z) * w z).coeff 1) < ε)).mp hlow
  rw [conjTranspose_conjTranspose] at h
  intro a ε hε
  obtain ⟨u,v,huv⟩ := h a ε hε
  exact ⟨v,u, by dsimp only at huv ⊢; rw [sub_right_comm]; exact huv⟩

include hs in
lemma allDensity [Infinite G] {d : ℕ} (hd : 3 ≤ d)
    (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G])
    (h0 : 0 < b 1)
    (ha : ∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G 1 (v j)) = 0 ↔ ∃ w, D 1 *ᵥ w = v)
    (hex : ∀ i, 1 ≤ i → i ≤ 2*d → ∀ v, D i *ᵥ v = 0 ↔ ∃ w, D (i+1) *ᵥ w = v)
    (σ : G →* ℝ) (hσ : ∀ s, σ s ^ 2 = 1) (hb : 0 < b (2*d+1))
    (ha' : ∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, (D (2*d))ᴴ *ᵥ w = v)
    (hex' : ∀ i < 2*d, ∀ v, (D (i+1))ᴴ *ᵥ v = 0 ↔ ∃ w, (D i)ᴴ *ᵥ w = v)
    (low : ∀ (b : ℕ → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (b (i+1))) ℝ[G]),
      ∀ (σ : G →* ℝ), (∀ s, σ s ^ 2 = 1) → 0 < b 1 →
      (∀ v, (∑ j, MonoidAlgebra.lift ℝ ℝ G σ (v j)) = 0 ↔ ∃ w, D 1 *ᵥ w = v) →
      ∀ i, 1 ≤ i → i < d → Odd (d+i) →
      (∀ j, 1 ≤ j → j ≤ i → ∀ v, D j *ᵥ v = 0 ↔ ∃ w, D (j+1) *ᵥ w = v) →
      ∀ a : Fin (b (i+1)), ∀ ε : ℝ, 0 < ε →
        ∃ u v, let w := Pi.single a 1 - D (i+1) *ᵥ u - (D i)ᴴ *ᵥ v
               (∑ j, (star (w j) * w j).coeff 1) < ε) :
    ∀ i ≤ 2*d, Odd (d+i) → ∀ a : Fin (b (i+1)), ∀ ε : ℝ, 0 < ε →
      ∃ u v, let w := Pi.single a 1 - D (i+1) *ᵥ u - (D i)ᴴ *ᵥ v
             (∑ j, (star (w j) * w j).coeff 1) < ε := by
  intro i hi ho
  by_cases hbot : i = 0
  · subst i
    intro a ε hε
    obtain ⟨u,hu⟩ := endDensity hs 1 (by simp) (D 1) ha a ε hε
    exact ⟨u,0,by simpa using hu⟩
  by_cases htop : i = 2*d
  · subst i
    intro a ε hε
    obtain ⟨v,hv⟩ := endDensity hs σ hσ (D (2*d))ᴴ ha' a ε hε
    exact ⟨0,v,by simpa using hv⟩
  rcases lt_trichotomy i d with h | h | h
  · exact low b D 1 (by simp) h0 ha i (by omega) h ho (fun j hj hj' => hex j hj (by omega))
  · obtain ⟨k,hk⟩ := ho
    omega
  · exact dualDensity hd b D σ hb ha' hex' (fun c E => low c E σ hσ) i h (by omega) ho


theorem main : H1 → H2 → H3 → OMA.R_wp_hopf_conjecture_R2.H3 := by
  intro model vanish detect d M _ _ _ _ _ _ _ hd g hg
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let Γ := FundamentalGroup M p
  obtain ⟨s,hs⟩ := groupRingStar Γ
  obtain ⟨hInf,b,D,hbot,htop,hD,hcount,h0,ha,hex,σ,hσ,hb,ha',hex'⟩ :=
    model d M hd g hg p hs
  have hdens := allDensity hs hd b D h0 ha hex σ hσ hb ha' hex'
    (twistedLower hs (d := d) (vanish d M hd g hg p hs))
  have hdet := detect d M hd g hg p hs b D h0 hbot htop ha hex
  have hpos := chainSign hs D d (2*d) hbot htop hD
    (fun i => D (i+1) * (D (i+1))ᴴ + (D i)ᴴ * D i) (fun _ => rfl) hdens hdet
  let a := MonoidAlgebra.lift ℝ ℝ Γ 1
  let r := fun i => ((D i).map a).rank
  let β := fun i => Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of M))
  have hr : r 0 = 0 := by simp [r, hbot]
  have hr' : r (2*d+1) = 0 := by simp [r, htop]
  rw [baseCounts d (2*d) b r β hr hr' hcount] at hpos
  simp only [eulerCharacteristic, Finset.mul_sum, ← mul_assoc, ← pow_add]
  unfold β at hpos
  exact_mod_cast hpos

end OMA.R_wp_hopf_conjecture_R2_H3_R2
