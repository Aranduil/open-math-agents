import OMAStatements.S_strong_tate_conjecture_over_finite_fields

-- Reduction strong-tate-conjecture-over-finite-fields.R1 of Strong Tate conjecture over finite fields
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_strong_tate_conjecture_over_finite_fields_R1

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open OMA.S_strong_tate_conjecture_over_finite_fields
open PowerSeries

/-! ### Geometric inputs

Write q for the size of k. The correspondence space is N on Y = X × X over k.
The two projections are p and t. The generic point description of G n gives the graph
of the (n+1)-st power of q-Frobenius, in the order (identity, Frobenius).
The sum E x y collects the generic points of the exterior product. Over a perfect
field the product of the two integral subvarieties is reduced, even when it splits. -/

/-- Rationality alone. The proof below cancels common factors. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)) (d : ℕ),
    SmoothOfRelativeDimension d f → GeometricallyIntegral f → IsProjective f →
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ (Q : PowerSeries ℚ) * zeta f = P

/-- Intersection and action of correspondences. The intended T m pairs with the
transpose graph of the m-th Frobenius power. S acts by pullback on numerical classes.
On a proper product its action factors through one linear form. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)) (d : ℕ),
    SmoothOfRelativeDimension d f → GeometricallyIntegral f → IsProjective f →
    ∀ r s : ℕ, r + s = d →
    let Y := pullback f f
    let p := pullback.fst f f
    let t := pullback.snd f f
    let N := NumericalGroup (p ≫ f) d d
    let c : CodimPoint Y d → N := fun z => Submodule.Quotient.mk (Finsupp.single z 1)
    let a := (Nat.card k : ℚ) ^ r
    let E := fun (x : CodimPoint X r) (y : CodimPoint X s) =>
      ∑ᶠ z : {z : CodimPoint Y d // p z.1 = x.1 ∧ t z.1 = y.1}, c z.1
    let M := NumericalGroup f r s
    ∃ (G : ℕ → N) (T : ℕ → N →ₗ[ℚ] ℚ) (S : N →ₗ[ℚ] M →ₗ[ℚ] M),
      (∀ n, ∃ (z : CodimPoint Y d) (x : X) (e : X.residueField x ⟶ X.residueField x)
        (u : Spec (X.residueField x) ⟶ Y), IsGenericPoint x Set.univ ∧
        (∀ b : X.residueField x, e b = b ^ (Nat.card k ^ (n+1))) ∧
        u ≫ p = X.fromSpecResidueField x ∧ u ≫ t = Spec.map e ≫ X.fromSpecResidueField x ∧
        (∃ w, u w = z.1) ∧ G n = c z) ∧
      (∀ m n, T m (G n) = (pointCount f (m+n+1) : ℚ)) ∧
      (∀ n, S (G n) = (a ^ (n+1)) • (LinearMap.id : M →ₗ[ℚ] M)) ∧
      ∀ (x : CodimPoint X r) (y : CodimPoint X s), MeetProperly x.1 y.1 →
        ∃ l : M →ₗ[ℚ] ℚ, ∃ v : M, S (E x y) = l.smulRight v ∧
          ∀ m, T m (E x y) = a ^ m * l v

/-- Descent of a functional whose graph values form a nonzero geometric progression.
For the first test it kills all proper products. In minimal dimension the second test
asks it to kill all cycles missing dominance on at least one side, after allowing
transposition. A route is to factor supported correspondences through alterations
of their images and to use transpose duality to exchange r and s. -/
def H3 : Prop :=
  let obstruction := fun (d r s : ℕ) (killSupported : Bool) =>
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)),
    SmoothOfRelativeDimension d f ∧ GeometricallyIntegral f ∧ IsProjective f ∧
    let Y := pullback f f
    let p := pullback.fst f f
    let t := pullback.snd f f
    let N := NumericalGroup (p ≫ f) d d
    let c : CodimPoint Y d → N := fun z => Submodule.Quotient.mk (Finsupp.single z 1)
    let a := (Nat.card k : ℚ) ^ r
    let E := fun (x : CodimPoint X r) (y : CodimPoint X s) =>
      ∑ᶠ z : {z : CodimPoint Y d // p z.1 = x.1 ∧ t z.1 = y.1}, c z.1
    ∃ (G : ℕ → N) (L : N →ₗ[ℚ] ℚ),
      (∀ n, ∃ (z : CodimPoint Y d) (x : X) (e : X.residueField x ⟶ X.residueField x)
        (u : Spec (X.residueField x) ⟶ Y), IsGenericPoint x Set.univ ∧
        (∀ b : X.residueField x, e b = b ^ (Nat.card k ^ (n+1))) ∧
        u ≫ p = X.fromSpecResidueField x ∧ u ≫ t = Spec.map e ≫ X.fromSpecResidueField x ∧
        (∃ w, u w = z.1) ∧ G n = c z) ∧
      L (G 0) ≠ 0 ∧ (∀ n, L (G (n+1)) = a * L (G n)) ∧
      (if killSupported then ∀ z : CodimPoint Y d,
        (¬IsGenericPoint (p z.1) Set.univ ∨ ¬IsGenericPoint (t z.1) Set.univ) → L (c z) = 0
       else ∀ (x : CodimPoint X r) (y : CodimPoint X s),
         MeetProperly x.1 y.1 → L (E x y) = 0)
  ∀ d r s, r + s = d → obstruction d r s false →
    (∃ e < d, ∃ i j, i + j = e ∧ obstruction e i j false) ∨
    (0 < min r s ∧ obstruction d (min r s) (max r s) true)

/-- Find one polynomial b with b(q^r) nonzero such that the combination of graphs
with coefficients b is supported over proper subsets on either side, up to numerical
equivalence. Only the range 0 < 2r ≤ d occurs. -/
def H4 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)) (d : ℕ),
    SmoothOfRelativeDimension d f → GeometricallyIntegral f → IsProjective f →
    ∀ r : ℕ, 0 < r → r + r ≤ d →
    let Y := pullback f f
    let p := pullback.fst f f
    let t := pullback.snd f f
    let N := NumericalGroup (p ≫ f) d d
    let c : CodimPoint Y d → N := fun z => Submodule.Quotient.mk (Finsupp.single z 1)
    let a := (Nat.card k : ℚ) ^ r
    ∀ G : ℕ → N,
      (∀ n, ∃ (z : CodimPoint Y d) (x : X) (e : X.residueField x ⟶ X.residueField x)
        (u : Spec (X.residueField x) ⟶ Y), IsGenericPoint x Set.univ ∧
        (∀ b : X.residueField x, e b = b ^ (Nat.card k ^ (n+1))) ∧
        u ≫ p = X.fromSpecResidueField x ∧ u ≫ t = Spec.map e ≫ X.fromSpecResidueField x ∧
        (∃ w, u w = z.1) ∧ G n = c z) →
      ∃ b : ℕ →₀ ℚ, b.sum (fun i v => v * a ^ i) ≠ 0 ∧
        Finsupp.linearCombination ℚ G b ∈ Submodule.span ℚ
          {w : N | ∃ z : CodimPoint Y d,
            (¬IsGenericPoint (p z.1) Set.univ ∨ ¬IsGenericPoint (t z.1) Set.univ) ∧ w = c z}

/-! ### Recovering a multiplicity from a formal logarithmic derivative -/

/-- Clear a linear factor from the logarithmic derivative while retaining its multiplicity. -/
lemma strip_root (p : Polynomial ℚ) (hp : p ≠ 0) (x : ℚ) :
    ∃ u : Polynomial ℚ, u.eval x ≠ 0 ∧
      (Polynomial.X - Polynomial.C x) * p.derivative * u =
      p * (Polynomial.C (p.rootMultiplicity x : ℚ) * u +
        (Polynomial.X - Polynomial.C x) * u.derivative) := by
  obtain ⟨u, hu, hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  refine ⟨u, mt Polynomial.dvd_iff_isRoot.mpr hn, ?_⟩
  generalize p.rootMultiplicity x = n at *
  rw [hu, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
  cases n with
  | zero =>
    simp
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring

lemma log_relation (P Q : Polynomial ℚ) (Z A : PowerSeries ℚ)
    (hz : (Q : PowerSeries ℚ) * Z = P) (hd : derivative ℚ Z = Z * A) :
    (Q : PowerSeries ℚ) * (P.derivative : PowerSeries ℚ) =
      (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) +
      (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * A := by
  have h := congrArg (derivative ℚ) hz
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_coe, derivative_coe, hd] at h
  rw [← h, ← hz]
  ring

/-- A telescoping identity detects evaluation at x from a coefficient past the degree. -/
lemma vanishing_eval {x : ℚ} {R : Polynomial ℚ} (V : PowerSeries ℚ)
    (he : (PowerSeries.X - C x) * V = (R : PowerSeries ℚ))
    (m : ℕ) (hm : R.natDegree < m) (hv : coeff m V = 0) :
    R.eval x = 0 := by
  have hs (n : ℕ) : ∑ i ∈ Finset.range (n+1), R.coeff i * x ^ i =
      - x ^ (n+1) * coeff n V := by
    induction n with
    | zero =>
      have h := congrArg (coeff 0) he
      rw [sub_mul, map_sub, coeff_C_mul, Polynomial.coeff_coe] at h
      rw [Finset.sum_range_succ, Finset.sum_range_zero, ← h]
      simp
    | succ n ih =>
      have h := congrArg (coeff (n+1)) he
      rw [sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, Polynomial.coeff_coe] at h
      rw [Finset.sum_range_succ, ih, ← h]
      ring
  rw [Polynomial.eval_eq_sum_range' (n := m+1) (by omega), hs, hv, mul_zero]

lemma coeff_poly_tail {B : PowerSeries ℚ} (u : Polynomial ℚ)
    (M n : ℕ) (hu : u.natDegree ≤ M) :
    coeff (M+n) ((u : PowerSeries ℚ) * B) =
      ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i * coeff (M-i+n) B := by
  conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ M := by
    have := Finset.mem_range.mp hi
    omega
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_C, mul_assoc,
    coeff_C_mul, mul_comm _ B, coeff_mul_X_pow', if_pos (by omega), show M+n-i = M-i+n by omega]

lemma coe_series_ne {p : Polynomial ℚ} (hp : p ≠ 0) : (p : PowerSeries ℚ) ≠ 0 := by
  intro h
  exact hp (Polynomial.coe_injective ℚ (h.trans Polynomial.coe_zero.symm))

lemma reduce_fraction {Z : PowerSeries ℚ} {p q : Polynomial ℚ} (hq : q ≠ 0)
    (hz : (q : PowerSeries ℚ) * Z = p) :
    ∃ P Q : Polynomial ℚ, IsCoprime P Q ∧ Q ≠ 0 ∧ (Q : PowerSeries ℚ) * Z = P := by
  let g := gcd p q
  have hg : g ≠ 0 := by
    intro h
    have : g ∣ q := gcd_dvd_right p q
    exact hq (zero_dvd_iff.mp (h ▸ this))
  have hpg : g * (p / g) = p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)
  have hqg : g * (q / g) = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)
  refine ⟨p / g, q / g, isCoprime_div_gcd_div_gcd hq, ?_, ?_⟩
  · intro h
    exact hq (hqg.symm.trans (by rw [h, mul_zero]))
  · apply mul_left_cancel₀ (coe_series_ne hg)
    rw [← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.coe_mul, hqg, hpg, hz]

lemma order_coprime {p q : Polynomial ℚ} (h : IsCoprime p q) (hp : p ≠ 0)
    (hq : q ≠ 0) (x : ℚ) (b : ℕ)
    (he : (p.rootMultiplicity x : ℚ) - q.rootMultiplicity x + b = 0) :
    q.rootMultiplicity x = b := by
  have ht : p.rootMultiplicity x + b = q.rootMultiplicity x := by
    exact_mod_cast (show (p.rootMultiplicity x : ℚ) + b = q.rootMultiplicity x by linarith)
  by_cases hu : p.rootMultiplicity x = 0
  · omega
  have h1 : p.eval x = 0 := (Polynomial.rootMultiplicity_pos hp).mp (by omega)
  have h2 : q.eval x = 0 := (Polynomial.rootMultiplicity_pos hq).mp (by omega)
  obtain ⟨u,v,hb⟩ := h
  have heval := congrArg (Polynomial.eval x) hb
  simp [h1, h2] at heval

lemma geom_count (a : ℚ) :
    ((1 : PowerSeries ℚ) - PowerSeries.C a * PowerSeries.X) *
      PowerSeries.mk (fun n => a ^ (n+1)) = PowerSeries.C a := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp [pow_succ, mul_comm]

lemma residual_step {a : ℚ} (ha : a ≠ 0) (A : PowerSeries ℚ) (b : ℕ) :
    (PowerSeries.X - C a⁻¹) * (A - C (b : ℚ) * mk (fun n => a ^ (n+1))) =
    (PowerSeries.X - C a⁻¹) * A + C (b : ℚ) := by
  have hm : C a * C a⁻¹ = (1 : PowerSeries ℚ) := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  apply mul_left_cancel₀ (show C a ≠ (0 : PowerSeries ℚ) from left_ne_zero_of_mul_eq_one hm)
  linear_combination C (b : ℚ) * geom_count a + C (b : ℚ) * mk (fun n => a ^ (n+1)) * hm

lemma residue_identity (P Q U V U' V' A B L c e h : PowerSeries ℚ)
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hp : L * U' * U = P * c) (hq : L * V' * V = Q * e)
    (hr : Q * U' = P * V' + P * Q * A) (hb : L * B = L * A + h) :
    L * ((U*V) * B) = c * V - e * U + h * (U * V) := by
  apply mul_left_cancel₀ (mul_ne_zero hP hQ)
  linear_combination Q * V * hp - P * U * hq - L * U * V * hr + P * Q * U * V * hb

/-- For a residual series B, suppose D m reads its m-th shift on the graphs and
vanishes on W. If (X - 1/a) u B is polynomial, its tail recurrence gives a single
linear functional on the graphs with ratio a. The test forces this tail to vanish. -/
lemma extract_tail {N : Type} [AddCommGroup N] [Module ℚ N]
    {a : ℚ} (ha : a ≠ 0) {G : ℕ → N} {W : Set N}
    (test : ∀ L : N →ₗ[ℚ] ℚ, (∀ n, L (G (n+1)) = a * L (G n)) →
      (∀ w ∈ W, L w = 0) → L (G 0) = 0)
    (B : PowerSeries ℚ) (D : ℕ → N →ₗ[ℚ] ℚ)
    (hd : ∀ m n, D m (G n) = coeff (m+n) B)
    (hw : ∀ m, ∀ w ∈ W, D m w = 0)
    (u R : Polynomial ℚ)
    (he : (PowerSeries.X - C a⁻¹) * ((u : PowerSeries ℚ) * B) = (R : PowerSeries ℚ)) :
    R.eval a⁻¹ = 0 := by
  let M := u.natDegree + R.natDegree + 1
  have hm : R.natDegree < M := by
    unfold M
    omega
  have hu : u.natDegree ≤ M := by
    unfold M
    omega
  let V := (u : PowerSeries ℚ) * B
  let L : N →ₗ[ℚ] ℚ := ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • D (M-i)
  have hl (n : ℕ) : L (G n) = coeff (M+n) V := by
    unfold L V
    rw [coeff_poly_tail u M n hu, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, hd]
  have hs (n : ℕ) : L (G (n+1)) = a * L (G n) := by
    rw [hl, hl, ← Nat.add_assoc]
    have ht := congrArg (coeff (M+n+1)) he
    rw [sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at ht
    change coeff (M+n) V - a⁻¹ * coeff (M+n+1) V = 0 at ht
    rw [sub_eq_zero.mp ht, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hz : L (G 0) = 0 := by
    apply test L hs
    intro w h
    unfold L
    rw [LinearMap.sum_apply]
    simp [hw _ w h]
  rw [hl, Nat.add_zero] at hz
  exact vanishing_eval V he M hm hz

/-- Subtract the expected geometric contribution. Clearing the remaining factors
and evaluating gives the signed difference of root multiplicities. -/
lemma order_from_residual {Z A : PowerSeries ℚ} {P Q : Polynomial ℚ}
    {a : ℚ} (ha : a ≠ 0) (b : ℕ)
    (hZ : Z ≠ 0) (hz : (Q : PowerSeries ℚ) * Z = P) (hd : derivative ℚ Z = Z * A)
    (hcop : IsCoprime P Q) (hq : Q ≠ 0)
    (hreg : ∀ u R : Polynomial ℚ, (PowerSeries.X - C a⁻¹) *
        ((u : PowerSeries ℚ) * (A - C (b : ℚ) * mk (fun n => a ^ (n+1)))) =
        (R : PowerSeries ℚ) → R.eval a⁻¹ = 0) :
    Q.rootMultiplicity a⁻¹ = b := by
  have hp : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coe_zero] at hz
    exact mul_ne_zero (coe_series_ne hq) hZ hz
  obtain ⟨U,hU,hu⟩ := strip_root P hp a⁻¹
  obtain ⟨V,hV,hv⟩ := strip_root Q hq a⁻¹
  let L := Polynomial.X - Polynomial.C a⁻¹
  let c := Polynomial.C (P.rootMultiplicity a⁻¹ : ℚ) * U + L * U.derivative
  let e := Polynomial.C (Q.rootMultiplicity a⁻¹ : ℚ) * V + L * V.derivative
  have hp' : (PowerSeries.X - C a⁻¹) * (P.derivative : PowerSeries ℚ) * (U : PowerSeries ℚ) =
      (P : PowerSeries ℚ) * (c : PowerSeries ℚ) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
      Polynomial.coe_add, c, L] using congrArg Polynomial.toPowerSeries hu
  have hq' : (PowerSeries.X - C a⁻¹) * (Q.derivative : PowerSeries ℚ) * (V : PowerSeries ℚ) =
      (Q : PowerSeries ℚ) * (e : PowerSeries ℚ) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
      Polynomial.coe_add, e, L] using congrArg Polynomial.toPowerSeries hv
  have ht : (c * V - e * U + Polynomial.C (b : ℚ) * (U * V)).eval a⁻¹ = 0 := by
    apply hreg (U*V)
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]
    exact residue_identity _ _ _ _ _ _ _ _ _ _ _ _ (coe_series_ne hp) (coe_series_ne hq)
      hp' hq' (log_relation P Q Z A hz hd) (residual_step ha A b)
  simp [c, e, L] at ht
  apply order_coprime hcop hp hq
  apply mul_right_cancel₀ (mul_ne_zero hU hV)
  rw [zero_mul]
  linear_combination ht

/-! ### Graph relations and traces -/

/-- Pair a supported relation with a linear form that vanishes on its support. -/
lemma supported_vanish {N : Type} [AddCommGroup N] [Module ℚ N] {W : Set N}
    {G : ℕ → N} {a : ℚ} {b : ℕ →₀ ℚ}
    (hb : b.sum (fun i v => v * a ^ i) ≠ 0)
    (hg : Finsupp.linearCombination ℚ G b ∈ Submodule.span ℚ W)
    (L : N →ₗ[ℚ] ℚ) (hs : ∀ n, L (G (n+1)) = a * L (G n))
    (hw : ∀ w ∈ W, L w = 0) : L (G 0) = 0 := by
  have hk : Submodule.span ℚ W ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (fun w h => LinearMap.mem_ker.mpr (hw w h))
  have hz := LinearMap.mem_ker.mp (hk hg)
  have hl (i : ℕ) : L (G i) = a ^ i * L (G 0) := by
    induction i with
    | zero => simp
    | succ n ih =>
      rw [hs, ih, pow_succ]
      ring
  apply (mul_eq_zero.mp _).resolve_left hb
  rw [← hz, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hl i, mul_assoc]

/-- Separation forces the identity to be a finite sum of operators of rank at most one.
Consequently the underlying space is finite dimensional. -/
lemma finite_of_products {N M : Type} [AddCommGroup N] [Module ℚ N] [AddCommGroup M]
    [Module ℚ M] {a : ℚ} {W : Set N}
    (ha : a ≠ 0) (G : ℕ → N) (S : N →ₗ[ℚ] M →ₗ[ℚ] M)
    (hS : ∀ n, S (G n) = a ^ (n+1) • (LinearMap.id : M →ₗ[ℚ] M))
    (hW : ∀ w ∈ W, ∃ l : M →ₗ[ℚ] ℚ, ∃ v : M, S w = l.smulRight v)
    (test : ∀ L : N →ₗ[ℚ] ℚ, (∀ n, L (G (n+1)) = a * L (G n)) →
      (∀ w ∈ W, L w = 0) → L (G 0) = 0) : Module.Finite ℚ M := by
  let U := Submodule.span ℚ (S '' W)
  have hid : (LinearMap.id : M →ₗ[ℚ] M) ∈ U := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U),
      Submodule.mem_dualCoannihilator]
    intro φ hφ
    have hz : φ.comp S (G 0) = 0 := by
      apply test
      · intro n
        simp only [LinearMap.comp_apply, hS, map_smul, smul_eq_mul]
        ring
      · intro w hw
        exact ((Submodule.mem_dualAnnihilator φ).mp hφ) (S w) (Submodule.subset_span ⟨w,hw,rfl⟩)
    simpa [hS, ha] using hz
  have hf (T : M →ₗ[ℚ] M) (ht : T ∈ U) :
      ∃ P : Submodule ℚ M, P.FG ∧ ∀ x, T x ∈ P := by
    induction ht using Submodule.span_induction with
    | mem t h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨l,v,hv⟩ := hW w hw
      refine ⟨Submodule.span ℚ {v}, Submodule.fg_span_singleton _, ?_⟩
      intro x
      rw [hv, LinearMap.smulRight_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | add t u _ _ ht hu =>
      obtain ⟨P,hP,hp⟩ := ht
      obtain ⟨Q,hQ,hq⟩ := hu
      exact ⟨P ⊔ Q, hP.sup hQ, fun x => Submodule.add_mem_sup (hp x) (hq x)⟩
    | smul a t _ ht =>
      obtain ⟨P,hP,hp⟩ := ht
      exact ⟨P, hP, fun x => P.smul_mem a (hp x)⟩
  obtain ⟨P,hP,h⟩ := hf _ hid
  have htop : P = ⊤ := top_unique (fun x _ => h x)
  exact Module.finite_def.mpr (htop ▸ hP)

/-- Subtract the ordinary trace on numerical classes from the graph pairing.
The difference vanishes on products and reads the shifted residual coefficients. -/
lemma trace_extract {N M : Type} [AddCommGroup N] [Module ℚ N] [AddCommGroup M]
    [Module ℚ M] {a : ℚ} {W : Set N}
    (ha : a ≠ 0) (G : ℕ → N) (T : ℕ → N →ₗ[ℚ] ℚ) (S : N →ₗ[ℚ] M →ₗ[ℚ] M)
    (A : PowerSeries ℚ)
    (hT : ∀ m n, T m (G n) = coeff (m+n) A)
    (hS : ∀ n, S (G n) = a ^ (n+1) • (LinearMap.id : M →ₗ[ℚ] M))
    (hW : ∀ w ∈ W, ∃ l : M →ₗ[ℚ] ℚ, ∃ v : M, S w = l.smulRight v ∧
          ∀ m : ℕ, T m w = a ^ m * l v)
    (test : ∀ L : N →ₗ[ℚ] ℚ, (∀ n, L (G (n+1)) = a * L (G n)) →
      (∀ w ∈ W, L w = 0) → L (G 0) = 0)
    (u R : Polynomial ℚ) (he : (PowerSeries.X - C a⁻¹) *
        ((u : PowerSeries ℚ) * (A - C (Module.finrank ℚ M : ℚ) * mk (fun n => a ^ (n+1)))) =
        (R : PowerSeries ℚ)) : R.eval a⁻¹ = 0 := by
  have : Module.Finite ℚ M := by
    apply finite_of_products ha G S hS _ test
    intro w hw
    obtain ⟨l,v,hv,_⟩ := hW w hw
    exact ⟨l,v,hv⟩
  let D : ℕ → N →ₗ[ℚ] ℚ := fun m => T m - (a ^ m) • (LinearMap.trace ℚ M).comp S
  refine extract_tail ha test _ D ?_ ?_ u R he
  · intro m n
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, hT, hS,
      map_smul, LinearMap.trace_id, smul_eq_mul, map_sub, coeff_C_mul, coeff_mk]
    rw [Nat.add_assoc, pow_add]
    ring
  · intro m w hw
    obtain ⟨l,v,hv,ht⟩ := hW w hw
    simp [D, hv, ht, LinearMap.trace_smulRight]

variable {k : Type} [Field k] [Finite k] {X : Scheme} (f : X ⟶ Spec (CommRingCat.of k))

/-- Differentiate the defining exponential to recover the positive extension counts. -/
lemma counts_deriv :
    PowerSeries.derivative ℚ (zeta f) =
      (zeta f) * (PowerSeries.mk fun n => (pointCount f (n+1) : ℚ)) := by
  let g : PowerSeries ℚ := PowerSeries.mk fun m =>
    if hm : m = 0 then (0 : ℚ) else
      haveI : NeZero m := ⟨hm⟩
      (pointCount f m : ℚ) / (m : ℚ)
  have hg : PowerSeries.HasSubst g := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff g = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g]
  have hd : PowerSeries.derivative ℚ g =
      (PowerSeries.mk fun n => (pointCount f (n+1) : ℚ)) := by
    ext n
    rw [PowerSeries.coeff_derivative]
    simp [g]
    field_simp
  change PowerSeries.derivative ℚ ((PowerSeries.exp ℚ).subst g) = _
  rw [PowerSeries.derivative_subst hg, PowerSeries.derivative_exp, hd]
  rfl

lemma zeta_ne : zeta f ≠ 0 := by
  let g : PowerSeries ℚ := PowerSeries.mk fun m =>
    if hm : m = 0 then (0 : ℚ) else
      haveI : NeZero m := ⟨hm⟩
      (pointCount f m : ℚ) / (m : ℚ)
  have hg : MvPowerSeries.constantCoeff g = 0 := by
    change PowerSeries.constantCoeff g = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g]
  have hc : MvPowerSeries.constantCoeff (zeta f) = 1 := by
    change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst g) = _
    rw [PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg)]
    rw [finsum_eq_single _ 0]
    · simp
    · intro n hn
      simp [hg, zero_pow hn]
  intro hz
  simp [hz] at hc

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_strong_tate_conjecture_over_finite_fields.main := by
  intro h1 h2 h3 h4
  unfold H3 at h3
  extract_lets obstruction at h3
  have htest (d : ℕ) : ∀ r s, r + s = d → ¬ obstruction d r s false := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r s hrs hbad
      rcases h3 d r s hrs hbad with ⟨e,he,i,j,hij,hij'⟩ | ⟨hr,ho⟩
      · exact ih e he i j hij hij'
      · obtain ⟨k, kf, kfin, X, f, hf, hi, hp, G, L, hG, hn, hs, hw⟩ := ho
        obtain ⟨b, hb, hg⟩ := h4 k X f d hf hi hp (min r s) hr (by omega) G hG
        apply hn
        apply supported_vanish hb hg L hs
        rintro _ ⟨z, hz, rfl⟩
        exact hw z hz
  intro k _ _ X f d hf hi hp r s hrs
  obtain ⟨P₀,Q₀,hq₀,hz₀⟩ := h1 k X f d hf hi hp
  obtain ⟨P,Q,hcop,hq,hz⟩ := reduce_fraction hq₀ hz₀
  refine ⟨P,Q,hcop,hq,hz,?_⟩
  have ha : (Nat.card k : ℚ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.card_pos.ne')
  apply order_from_residual ha _ (zeta_ne f) hz (counts_deriv f) hcop hq
  have h := h2 k X f d hf hi hp r s hrs
  extract_lets Y p t N c a E M at h
  obtain ⟨G,T,S,hG,hT,hS,hE⟩ := h
  let W : Set N := {w | ∃ (x : CodimPoint X r) (y : CodimPoint X s),
    MeetProperly x.1 y.1 ∧ w = E x y}
  refine trace_extract (W := W) ha G T S _ ?_ hS ?_ ?_
  · intro m n
    rw [PowerSeries.coeff_mk, hT]
  · rintro _ ⟨x,y,hxy,rfl⟩
    exact hE x y hxy
  · intro L hs hw
    by_contra hn
    apply htest d r s hrs
    refine ⟨k, inferInstance, inferInstance, X, f, hf, hi, hp, G, L, hG, hn, hs, ?_⟩
    exact fun x y hxy => hw _ ⟨x,y,hxy,rfl⟩

end OMA.R_strong_tate_conjecture_over_finite_fields_R1
