import OMAStatements.S_mo_168940

-- Reduction mo-168940.R1 of Is there an algorithm to decide whether or not two algebraic surfaces are birationally equivalent?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_168940_R1

open OMA.S_mo_168940 MvPolynomial

/- The geometric search may accept extra pairs. After it succeeds, bound the
   degree of a correcting automorphism. A Galois-fixed image of each generator
   then has rational representatives without increasing its degree. The proof
   also descends the inverse and runs two searches at the resulting bound. -/

-- A degree bound for some geometric map and inverse is needed only when a
-- map with rational forward coordinates exists. The bounded map may differ.
def H1 : Prop :=
  ∃ bound : List (ℕ × ℕ × ℕ × ℤ × ℕ) × List (ℕ × ℕ × ℕ × ℤ × ℕ) → ℕ,
    Computable bound ∧ ∀ c₁ c₂,
    IsGeometricallyIrreducible (decodeSurface c₁) →
    IsGeometricallyIrreducible (decodeSurface c₂) →
    let E := AlgebraicClosure ℚ
    let P := MvPolynomial (Fin 3) E
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    let f := m (decodeSurface c₁)
    let g := m (decodeSurface c₂)
    let K := FractionRing (P ⧸ Ideal.span {f})
    let L := FractionRing (P ⧸ Ideal.span {g})
    let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
    let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
    (∃ φ : K ≃ₐ[E] L, ∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) ℚ,
        B (m d) ≠ 0 ∧ B (m n) = φ (A (X i)) * B (m d)) →
    let D := bound (c₁,c₂)
    ∃ ψ : K ≃ₐ[E] L,
      (∀ i : Fin 3, ∃ n d : P, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
        B d ≠ 0 ∧ B n = ψ (A (X i)) * B d) ∧
      (∀ i : Fin 3, ∃ n d : P, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
        A d ≠ 0 ∧ A n = ψ.symm (B (X i)) * A d)

-- Height zero asks for geometric substitutions. Positive height restricts
-- all numerator and denominator coefficients to a finite rational box.
def H2 : Prop :=
  ∃ test : ((List (ℕ × ℕ × ℕ × ℤ × ℕ) × List (ℕ × ℕ × ℕ × ℤ × ℕ)) × ℕ) × ℕ → Bool,
    Computable test ∧ ∀ c₁ c₂ D H, test (((c₁,c₂),D),H) = true ↔
    IsGeometricallyIrreducible (decodeSurface c₁) ∧
    IsGeometricallyIrreducible (decodeSurface c₂) ∧
    let E := AlgebraicClosure ℚ
    let P := MvPolynomial (Fin 3) E
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    let f := m (decodeSurface c₁)
    let g := m (decodeSurface c₂)
    let K := FractionRing (P ⧸ Ideal.span {f})
    let L := FractionRing (P ⧸ Ideal.span {g})
    let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
    let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
    let S (R : Type) [Field R] (j : MvPolynomial (Fin 3) R → P)
        (ok : MvPolynomial (Fin 3) R → Prop) :=
      ∃ (u : P →ₐ[E] L) (v : P →ₐ[E] K), u f = 0 ∧ v g = 0 ∧
        (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, ok n ∧ ok d ∧
          B (j d) ≠ 0 ∧ B (j n) = u (X i) * B (j d) ∧ v (j d) ≠ 0 ∧ v (j n) = A (X i) * v (j d)) ∧
        (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, ok n ∧ ok d ∧
          A (j d) ≠ 0 ∧ A (j n) = v (X i) * A (j d) ∧ u (j d) ≠ 0 ∧ u (j n) = B (X i) * u (j d))
    if H = 0 then S E id (fun p => p.totalDegree ≤ D)
    else S ℚ m (fun p => p.totalDegree ≤ D ∧
      ∀ j ∈ p.support, (coeff j p).num.natAbs ≤ H ∧ (coeff j p).den ≤ H)

-- On geometrically matched inputs, return a degree even if descent fails.
-- When correction is possible, bound a correcting self-map in both directions.
-- The fixed condition is imposed only on forward images, modulo the relation.
def H3 : Prop :=
  ∃ b : (List (ℕ × ℕ × ℕ × ℤ × ℕ) × List (ℕ × ℕ × ℕ × ℤ × ℕ)) × ℕ →. ℕ,
    Partrec b ∧ ∀ c₁ c₂ D,
    IsGeometricallyIrreducible (decodeSurface c₁) →
    IsGeometricallyIrreducible (decodeSurface c₂) →
    let E := AlgebraicClosure ℚ
    let P := MvPolynomial (Fin 3) E
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    let f := m (decodeSurface c₁)
    let g := m (decodeSurface c₂)
    let K := FractionRing (P ⧸ Ideal.span {f})
    let L := FractionRing (P ⧸ Ideal.span {g})
    let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
    let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
    let small {T : Type} [CommSemiring T] (C : P → T) (y : Fin 3 → T) (k : ℕ) :=
      ∀ i, ∃ p q : P, p.totalDegree ≤ k ∧ q.totalDegree ≤ k ∧
        C q ≠ 0 ∧ C p = y i * C q
    ∀ ψ : K ≃ₐ[E] L,
    small B (fun i => ψ (A (X i))) D → small A (fun i => ψ.symm (B (X i))) D →
    let fix (τ : L ≃ₐ[E] L) :=
      ∀ (i : Fin 3) (p q : P), B p = τ (ψ (A (X i))) * B q →
        ∀ σ : E ≃ₐ[ℚ] E, let s := MvPolynomial.map (σ := Fin 3) σ.toRingEquiv.toRingHom
        B (s p) = τ (ψ (A (X i))) * B (s q)
    ∃ M, b ((c₁,c₂),D) = Part.some M ∧
      ((∃ τ, fix τ) → ∃ τ, fix τ ∧ small B (fun i => τ (B (X i))) M ∧
        small B (fun i => τ.symm (B (X i))) M)

-- Enumerate obstructions only on geometrically matched inputs. An obstruction
-- excludes rational substitutions at this degree. Require one only when
-- rational substitutions are impossible at every degree.
def H4 : Prop :=
  ∃ no : ((List (ℕ × ℕ × ℕ × ℤ × ℕ) × List (ℕ × ℕ × ℕ × ℤ × ℕ)) × ℕ) × ℕ → Bool,
    Computable no ∧ ∀ c₁ c₂ D,
    IsGeometricallyIrreducible (decodeSurface c₁) →
    IsGeometricallyIrreducible (decodeSurface c₂) →
    let E := AlgebraicClosure ℚ
    let P := MvPolynomial (Fin 3) E
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    let f := m (decodeSurface c₁)
    let g := m (decodeSurface c₂)
    let K := FractionRing (P ⧸ Ideal.span {f})
    let L := FractionRing (P ⧸ Ideal.span {g})
    let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
    let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
    let S (R : Type) [Field R] (j : MvPolynomial (Fin 3) R → P) (N : ℕ) :=
      ∃ (u : P →ₐ[E] L) (v : P →ₐ[E] K), u f = 0 ∧ v g = 0 ∧
        (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ N ∧ d.totalDegree ≤ N ∧
          B (j d) ≠ 0 ∧ B (j n) = u (X i) * B (j d) ∧ v (j d) ≠ 0 ∧ v (j n) = A (X i) * v (j d)) ∧
        (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ N ∧ d.totalDegree ≤ N ∧
          A (j d) ≠ 0 ∧ A (j n) = v (X i) * A (j d) ∧ u (j d) ≠ 0 ∧ u (j n) = B (X i) * u (j d))
    S E id D →
    let obstruction := ∃ j, no (((c₁,c₂),D),j) = true
    (obstruction → ¬ S ℚ m D) ∧ ((¬ ∃ N, S ℚ m N) → obstruction)

-- Clear the same denominators before and after the proposed reverse substitution.
lemma clear_substitution {R : Type} [Field R] {K L : Type} [Field K] [Field L] [Algebra R K] [Algebra R L]
    (a : MvPolynomial (Fin 3) R →ₐ[R] K) (b : MvPolynomial (Fin 3) R →ₐ[R] L)
    (u : MvPolynomial (Fin 3) R →ₐ[R] L) (v : MvPolynomial (Fin 3) R →ₐ[R] K)
    (h : ∀ i : Fin 3, ∃ n d, b n = u (X i) * b d ∧ v d ≠ 0 ∧ v n = a (X i) * v d)
    (p : MvPolynomial (Fin 3) R) :
    ∃ n d, b n = u p * b d ∧ v d ≠ 0 ∧ v n = a p * v d := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r, 1, ?_, by simp, ?_⟩
    · simp only [map_one, mul_one]
      exact (b.commutes r).trans (u.commutes r).symm
    · simp only [map_one, mul_one]
      exact (v.commutes r).trans (a.commutes r).symm
  | add p q hp hq =>
    obtain ⟨n, d, hn, hd, hn'⟩ := hp
    obtain ⟨m, e, hm, he, hm'⟩ := hq
    refine ⟨n * e + m * d, d * e, ?_, by rw [map_mul]; exact mul_ne_zero hd he, ?_⟩
    · simp only [map_add, map_mul, hn, hm]
      ring
    · simp only [map_add, map_mul, hn', hm']
      ring
  | mul_X p i hp =>
    obtain ⟨n, d, hn, hd, hn'⟩ := hp
    obtain ⟨m, e, hm, he, hm'⟩ := h i
    refine ⟨n * m, d * e, ?_, by rw [map_mul]; exact mul_ne_zero hd he, ?_⟩
    · simp only [map_mul, hn, hm]
      ring
    · simp only [map_mul, hn', hm']
      ring

-- The reverse identities prove injectivity before passing to fractions.
lemma lift_substitution {R : Type} [Field R] {f g : MvPolynomial (Fin 3) R}
    [hf : (Ideal.span {f}).IsPrime] [hg : (Ideal.span {g}).IsPrime]
    (a : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})))
    (b : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})))
    (ha : ∀ p, a p = algebraMap _ ((FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f}))) (Ideal.Quotient.mk (Ideal.span {f}) p))
    (hb : ∀ p, b p = algebraMap _ ((FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}))) (Ideal.Quotient.mk (Ideal.span {g}) p))
    (u : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})))
    (v : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})))
    (hu : u f = 0) (hv : v g = 0)
    (h : ∀ i : Fin 3, ∃ n d, b n = u (X i) * b d ∧ v d ≠ 0 ∧ v n = a (X i) * v d) :
    ∃ F : (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})) →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})), ∀ p, F (a p) = u p := by
  have hI : Ideal.span {f} ≤ RingHom.ker u :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hu)
  have hJ : Ideal.span {g} ≤ RingHom.ker v :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hv)
  let U := Ideal.Quotient.liftₐ (Ideal.span {f}) u (fun _ h0 => RingHom.mem_ker.mp (hI h0))
  have hU (p) : U (Ideal.Quotient.mk (Ideal.span {f}) p) = u p := rfl
  have hi : Function.Injective U := by
    apply (injective_iff_map_eq_zero U).mpr
    intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hU] at hz
    obtain ⟨n, d, hn, hd, hn'⟩ := clear_substitution a b u v h p
    rw [hz, zero_mul, hb, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem] at hn
    have hzero : v n = 0 := RingHom.mem_ker.mp (hJ hn)
    rw [hn'] at hzero
    have hp := (mul_eq_zero.mp hzero).resolve_right hd
    rwa [ha, IsFractionRing.to_map_eq_zero_iff] at hp
  refine ⟨IsFractionRing.liftAlgHom hi, fun p => ?_⟩
  rw [ha, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact hU p

lemma left_inverse {R : Type} [Field R] {f g : MvPolynomial (Fin 3) R}
    [hf : (Ideal.span {f}).IsPrime]
    (a : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})))
    (b : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})))
    (ha : ∀ p, a p = algebraMap _ ((FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f}))) (Ideal.Quotient.mk (Ideal.span {f}) p))
    (F : (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})) →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}))) (G : (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})) →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})))
    (h : ∀ i : Fin 3, ∃ n d, b n = F (a (X i)) * b d ∧
      G (b d) ≠ 0 ∧ G (b n) = a (X i) * G (b d)) :
    G.comp F = AlgHom.id R ((FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f}))) := by
  have hgen : (G.comp F).comp a = a := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨n, d, hn, hd, hn'⟩ := h i
    rw [hn, map_mul] at hn'
    exact mul_right_cancel₀ hd hn'
  apply IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial (Fin 3) R ⧸ Ideal.span {f}))
  apply AlgHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hh : G (F (a p)) = a p := DFunLike.congr_fun hgen p
  rw [ha] at hh
  exact hh

lemma substitutions_give_iso {R : Type} [Field R] {f g : MvPolynomial (Fin 3) R}
    [hf : (Ideal.span {f}).IsPrime] [hg : (Ideal.span {g}).IsPrime]
    (a : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})))
    (b : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})))
    (ha : ∀ p, a p = algebraMap _ ((FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f}))) (Ideal.Quotient.mk (Ideal.span {f}) p))
    (hb : ∀ p, b p = algebraMap _ ((FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}))) (Ideal.Quotient.mk (Ideal.span {g}) p))
    (u : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})))
    (v : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f})))
    (hu : u f = 0) (hv : v g = 0)
    (h : ∀ i : Fin 3, ∃ n d, b n = u (X i) * b d ∧ v d ≠ 0 ∧ v n = a (X i) * v d)
    (k : ∀ i : Fin 3, ∃ n d, a n = v (X i) * a d ∧ u d ≠ 0 ∧ u n = b (X i) * u d) :
    ∃ e : FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f}) ≃ₐ[R]
      FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}),
      (∀ p, e (a p) = u p) ∧ (∀ p, e.symm (b p) = v p) := by
  obtain ⟨F, hF⟩ := lift_substitution a b ha hb u v hu hv h
  obtain ⟨G, hG⟩ := lift_substitution b a hb ha v u hv hu k
  refine ⟨AlgEquiv.ofAlgHom F G (left_inverse b a hb G F ?_) (left_inverse a b ha F G ?_), hF, hG⟩
  · simp only [hF, hG]
    exact k
  · simp only [hF, hG]
    exact h

lemma represent_generator {R : Type} [Field R] {g : MvPolynomial (Fin 3) R} [(Ideal.span {g}).IsPrime]
    (b : MvPolynomial (Fin 3) R →ₐ[R] (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g})))
    (hb : ∀ p, b p = algebraMap _ ((FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}))) (Ideal.Quotient.mk (Ideal.span {g}) p))
    (x : (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}))) : ∃ n d, b d ≠ 0 ∧ b n = x * b d := by
  obtain ⟨y, z, hz, e⟩ :=
    IsFractionRing.div_surjective (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}) x
  obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hd := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := (FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {g}))) hz
  refine ⟨n, d, by rw [hb]; exact hd, ?_⟩
  rw [hb, hb]
  exact (div_eq_iff hd).mp e

lemma surface_prime {f : MvPolynomial (Fin 3) ℚ} (hf : IsGeometricallyIrreducible f) :
    (Ideal.span {f}).IsPrime := by
  have : IsLocalHom (MvPolynomial.map (σ := Fin 3) (algebraMap ℚ (AlgebraicClosure ℚ))) := by
    constructor
    intro p hp
    simp only [MvPolynomial.isUnit_iff, coeff_map, isNilpotent_iff_eq_zero,
      isUnit_iff_ne_zero, map_eq_zero] at hp ⊢
    exact ⟨fun h => hp.1 (by rw [h, map_zero]), hp.2⟩
  have hirr : Irreducible f := Irreducible.of_map (f := MvPolynomial.map
    (algebraMap ℚ (AlgebraicClosure ℚ))) hf
  exact (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime

-- Coefficientwise rational linear projections commute with multiplication by rational polynomials.
lemma make_projection (E : Type) [Field E] [Algebra ℚ E] :
    ∃ P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ,
    ∀ L p i, coeff i (P L p) = L (coeff i p) := by
  refine ⟨fun L p => ∑ m ∈ p.support, monomial m (L (coeff m p)), fun L p i => ?_⟩
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hi
    simp only [mem_support_iff, not_not] at hi
    simp [hi]

lemma project_mul {E : Type} [Field E] [Algebra ℚ E]
    (P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ)
    (hP : ∀ L p i, coeff i (P L p) = L (coeff i p))
    (L : E →ₗ[ℚ] ℚ) (p : MvPolynomial (Fin 3) E) (r : MvPolynomial (Fin 3) ℚ) :
    P L (p * MvPolynomial.map (algebraMap ℚ E) r) = P L p * r := by
  apply MvPolynomial.ext
  intro i
  rw [hP, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hP, coeff_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma project_add {E : Type} [Field E] [Algebra ℚ E]
    (P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ)
    (hP : ∀ L p i, coeff i (P L p) = L (coeff i p))
    (L : E →ₗ[ℚ] ℚ) (p q : MvPolynomial (Fin 3) E) :
    P L (p + q) = P L p + P L q := by
  apply MvPolynomial.ext
  intro i
  rw [hP, coeff_add, map_add, coeff_add, hP, hP]

lemma project_C {E : Type} [Field E] [Algebra ℚ E]
    (P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ)
    (hP : ∀ L p i, coeff i (P L p) = L (coeff i p)) (L : E →ₗ[ℚ] ℚ) (r : E) :
    P L (C r) = C (L r) := by
  apply MvPolynomial.ext
  intro i
  rw [hP, coeff_C, coeff_C]
  split <;> simp

lemma divisibility_descends {E : Type} [Field E] [Algebra ℚ E]
    {p f : MvPolynomial (Fin 3) ℚ}
    (h : MvPolynomial.map (algebraMap ℚ E) f ∣ MvPolynomial.map (algebraMap ℚ E) p) :
    f ∣ p := by
  obtain ⟨L, hL⟩ := (Algebra.linearMap ℚ E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ E).injective)
  have hL' (q : ℚ) : L (algebraMap ℚ E q) = q := DFunLike.congr_fun hL q
  obtain ⟨P, hP⟩ := make_projection E
  have hp : P L (MvPolynomial.map (algebraMap ℚ E) p) = p := by
    apply MvPolynomial.ext
    intro i
    rw [hP, coeff_map, hL']
  obtain ⟨w, hw⟩ := h
  refine ⟨P L w, ?_⟩
  rw [hw, mul_comm, project_mul P hP, mul_comm] at hp
  exact hp.symm

lemma coords_zero {R : Type} [Field R] {f : MvPolynomial (Fin 3) R}
    (a : MvPolynomial (Fin 3) R →ₐ[R] FractionRing (MvPolynomial (Fin 3) R ⧸ Ideal.span {f}))
    (ha : ∀ p, a p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) p))
    {p : MvPolynomial (Fin 3) R} : a p = 0 ↔ f ∣ p := by
  rw [ha, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

lemma extend_embedding {E : Type} [Field E] [Algebra ℚ E]
    {f : MvPolynomial (Fin 3) ℚ} [(Ideal.span {f}).IsPrime]
    {f' : MvPolynomial (Fin 3) E} [(Ideal.span {f'}).IsPrime]
    (hf : MvPolynomial.map (algebraMap ℚ E) f = f')
    (a : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] FunField f)
    (A : MvPolynomial (Fin 3) E →ₐ[E] FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}))
    (ha : ∀ p, a p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) p))
    (hA : ∀ p, A p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f'}) p)) :
    ∃ j : FunField f →+* FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}),
      ∀ p, j (a p) = A (MvPolynomial.map (algebraMap ℚ E) p) := by
  let u := A.toRingHom.comp (MvPolynomial.map (algebraMap ℚ E))
  have hu (p) : u p = 0 ↔ f ∣ p := by
    change A _ = 0 ↔ _
    rw [coords_zero A hA, ← hf]
    exact ⟨divisibility_descends, fun h => map_dvd _ h⟩
  let U := Ideal.Quotient.lift (Ideal.span {f}) u
    (fun p hp => (hu p).mpr (Ideal.mem_span_singleton.mp hp))
  have hi : Function.Injective U := by
    apply (injective_iff_map_eq_zero U).mpr
    intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((hu p).mp hz))
  refine ⟨IsFractionRing.lift hi, fun p => ?_⟩
  rw [ha, IsFractionRing.lift_algebraMap]
  rfl

lemma send_poly {E K L : Type} [Field E] [Algebra ℚ E] [Field K] [Algebra ℚ K]
    [Field L] [Algebra E L] (a : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] K) (j : K →+* L)
    (p : MvPolynomial (Fin 3) ℚ) :
    aeval (fun i => j (a (X i))) (MvPolynomial.map (algebraMap ℚ E) p) = j (a p) := by
  let : Algebra ℚ L := ((algebraMap E L).comp (algebraMap ℚ E)).toAlgebra
  let : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [aeval_map_algebraMap]
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C]
    exact (j.map_rat_algebraMap q).symm.trans (congrArg j (a.commutes q).symm)
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, map_mul, map_mul]

-- Extend an isomorphism by evaluating both sets of generators over the larger field.
lemma ascend {E : Type} [Field E] [Algebra ℚ E]
    {f g : MvPolynomial (Fin 3) ℚ} [(Ideal.span {f}).IsPrime] [(Ideal.span {g}).IsPrime]
    {f' g' : MvPolynomial (Fin 3) E} [(Ideal.span {f'}).IsPrime] [(Ideal.span {g'}).IsPrime]
    (hf : MvPolynomial.map (algebraMap ℚ E) f = f')
    (hg : MvPolynomial.map (algebraMap ℚ E) g = g')
    (a : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] FunField f)
    (b : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] FunField g)
    (A : MvPolynomial (Fin 3) E →ₐ[E] FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}))
    (B : MvPolynomial (Fin 3) E →ₐ[E] FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {g'}))
    (ha : ∀ p, a p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) p))
    (hb : ∀ p, b p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {g}) p))
    (hA : ∀ p, A p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f'}) p))
    (hB : ∀ p, B p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {g'}) p))
    (e : FunField f ≃ₐ[ℚ] FunField g) :
    ∃ φ : FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}) ≃ₐ[E]
      FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {g'}),
      ∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) ℚ,
      B (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      B (MvPolynomial.map (algebraMap ℚ E) n) =
        φ (A (X i)) * B (MvPolynomial.map (algebraMap ℚ E) d) := by
  obtain ⟨j, hj⟩ := extend_embedding hf a A ha hA
  obtain ⟨k, hk⟩ := extend_embedding hg b B hb hB
  let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
  let u := aeval (R := E) fun i => k (e (a (X i)))
  let v := aeval (R := E) fun i => j (e.symm (b (X i)))
  have hu (p) : u (m p) = k (e (a p)) := send_poly a (k.comp e.toRingEquiv.toRingHom) p
  have hv (p) : v (m p) = j (e.symm (b p)) := send_poly b (j.comp e.symm.toRingEquiv.toRingHom) p
  have huf : u f' = 0 := by
    rw [← hf, show MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E) = m from rfl,
      hu, (coords_zero a ha).mpr (dvd_refl f), map_zero, map_zero]
  have hvg : v g' = 0 := by
    rw [← hg, show MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E) = m from rfl,
      hv, (coords_zero b hb).mpr (dvd_refl g), map_zero, map_zero]
  have ux (i) : u (X i) = k (e (a (X i))) := aeval_X _ _
  have vx (i) : v (X i) = j (e.symm (b (X i))) := aeval_X _ _
  have hx (i) : j (a (X i)) = A (X i) := by rw [hj, map_X]
  have hy (i) : k (b (X i)) = B (X i) := by rw [hk, map_X]
  have h (i) : ∃ n d, B n = u (X i) * B d ∧ v d ≠ 0 ∧ v n = A (X i) * v d := by
    obtain ⟨n, d, hd, hn⟩ := represent_generator b hb (e (a (X i)))
    refine ⟨m n, m d, ?_, ?_, ?_⟩
    · rw [ux, ← hk, ← hk, hn, map_mul]
    · rw [hv, map_ne_zero, map_ne_zero]
      exact hd
    · rw [hv, hv, hn, map_mul, e.symm_apply_apply, map_mul, hx]
  have h' (i) : ∃ n d, A n = v (X i) * A d ∧ u d ≠ 0 ∧ u n = B (X i) * u d := by
    obtain ⟨n, d, hd, hn⟩ := represent_generator a ha (e.symm (b (X i)))
    refine ⟨m n, m d, ?_, ?_, ?_⟩
    · rw [vx, ← hj, ← hj, hn, map_mul]
    · rw [hu, map_ne_zero, map_ne_zero]
      exact hd
    · rw [hu, hu, hn, map_mul, e.apply_symm_apply, map_mul, hy]
  obtain ⟨φ, hφ, _⟩ := substitutions_give_iso A B hA hB u v huf hvg h h'
  refine ⟨φ, fun i => ?_⟩
  obtain ⟨n, d, hd, hn⟩ := represent_generator b hb (e (a (X i)))
  exact ⟨n, d, by rw [← hk, map_ne_zero]; exact hd,
    by rw [← hk, ← hk, hφ, ux, hn, map_mul]⟩

-- Some coordinate of a nonzero denominator survives evaluation in the quotient.
lemma project_nonzero {E : Type} [Field E] [Algebra ℚ E]
    (P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ)
    (hP : ∀ L p i, coeff i (P L p) = L (coeff i p))
    {K : Type} [Field K] [Algebra E K] (u : MvPolynomial (Fin 3) E →ₐ[E] K)
    {s : MvPolynomial (Fin 3) E} (hs : u s ≠ 0) :
    ∃ L, u (MvPolynomial.map (algebraMap ℚ E) (P L s)) ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ E
  let S := s.support.biUnion fun i => (b.repr (coeff i s)).support
  have expn :
      ∑ j ∈ S, C (b j) * MvPolynomial.map (algebraMap ℚ E) (P (b.coord j) s) = s := by
    apply MvPolynomial.ext
    intro i
    have hsub : (b.repr (coeff i s)).support ⊆ S := by
      by_cases h : i ∈ s.support
      · exact Finset.subset_biUnion_of_mem (fun k => (b.repr (coeff k s)).support) h
      · simp only [mem_support_iff, not_not] at h
        simp [h]
    have hx := b.linearCombination_repr (coeff i s)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
    rw [coeff_sum, ← hx]
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_).symm
    · apply Finset.sum_congr rfl
      intro j _
      rw [coeff_C_mul, coeff_map, hP, Module.Basis.coord_apply, Algebra.smul_def, mul_comm]
    · intro j _ hj
      simp only [Finsupp.mem_support_iff, not_not] at hj
      simp [hj]
  by_contra! h
  apply hs
  conv_lhs => rw [← expn]
  simp only [map_sum, map_mul, h, mul_zero, Finset.sum_const_zero]

lemma project_fraction {E : Type} [Field E] [Algebra ℚ E]
    (P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ)
    (hP : ∀ L p i, coeff i (P L p) = L (coeff i p))
    {K : Type} [Field K] [Algebra E K]
    (B u : MvPolynomial (Fin 3) E →ₐ[E] K)
    (m : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) E)
    (hm : m = MvPolynomial.map (algebraMap ℚ E))
    (h : ∀ i : Fin 3, ∃ n d, B (m d) ≠ 0 ∧ B (m n) = u (X i) * B (m d))
    (p : MvPolynomial (Fin 3) E) :
    ∃ n d, B (m d) ≠ 0 ∧ B n = u p * B (m d) ∧
      ∀ L, B (m (P L n)) = u (m (P L p)) * B (m d) := by
  subst m
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r, 1, by simp, ?_, fun L => ?_⟩
    · rw [map_one, map_one, mul_one]
      exact (B.commutes r).trans (u.commutes r).symm
    · rw [project_C P hP, map_C, map_one, map_one, mul_one]
      exact (B.commutes _).trans (u.commutes _).symm
  | add p q hp hq =>
    obtain ⟨n, d, hd, hn, hn'⟩ := hp
    obtain ⟨r, t, ht, hr, hr'⟩ := hq
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    refine ⟨n * m t + r * m d, d * t, ?_, ?_, fun L => ?_⟩
    · rw [map_mul, map_mul]
      exact mul_ne_zero hd ht
    · simp only [m, map_add, map_mul, hn, hr]
      ring
    · simp only [m, project_add P hP, project_mul P hP, map_add, map_mul, hn', hr']
      ring
  | mul_X p i hp =>
    obtain ⟨n, d, hd, hn, hn'⟩ := hp
    obtain ⟨r, t, ht, hr⟩ := h i
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    refine ⟨n * m r, d * t, ?_, ?_, fun L => ?_⟩
    · rw [map_mul, map_mul]
      exact mul_ne_zero hd ht
    · simp only [m, map_mul, hn, hr]
      ring
    · have hx : P L (p * X i) = P L p * X i := by
        simpa only [map_X] using project_mul P hP L p (X i)
      simp only [m, hx, project_mul P hP, map_mul, map_X, hn', hr]
      ring

lemma project_relation {E : Type} [Field E] [Algebra ℚ E]
    (P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ)
    (hP : ∀ L p i, coeff i (P L p) = L (coeff i p))
    {K : Type} [Field K] [Algebra E K]
    (B u : MvPolynomial (Fin 3) E →ₐ[E] K)
    (m : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) E)
    (hm : m = MvPolynomial.map (algebraMap ℚ E))
    (g : MvPolynomial (Fin 3) ℚ) (hb : ∀ p, B p = 0 ↔ m g ∣ p)
    (h : ∀ i : Fin 3, ∃ n d, B (m d) ≠ 0 ∧ B (m n) = u (X i) * B (m d))
    (p q : MvPolynomial (Fin 3) E) (x : MvPolynomial (Fin 3) ℚ)
    (he : u p = B (m x) * u q) (L : E →ₗ[ℚ] ℚ) :
    u (m (P L p)) = B (m x) * u (m (P L q)) := by
  obtain ⟨n, d, hd, hn, hn'⟩ := project_fraction P hP B u m hm h p
  obtain ⟨r, t, ht, hr, hr'⟩ := project_fraction P hP B u m hm h q
  have hzero : B (n * m t - r * m (x*d)) = 0 := by
    rw [map_sub, map_mul, hn, map_mul, hr, map_mul, map_mul, he]
    ring
  obtain ⟨w, hw⟩ := (hb _).mp hzero
  have hp : P L (n * m t - r * m (x*d)) = P L n * t - P L r * (x*d) := by
    have hsub (c e) : P L (c - e) = P L c - P L e := by
      apply MvPolynomial.ext
      intro i
      rw [hP, coeff_sub, map_sub, coeff_sub, hP, hP]
    rw [hsub, hm, project_mul P hP, project_mul P hP]
  rw [hw, mul_comm (m g), hm, project_mul P hP] at hp
  have hh : B (m (P L n * t - P L r * (x*d))) = 0 := by
    rw [← hp, map_mul, map_mul, (hb _).mpr (dvd_refl _), mul_zero]
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hn', hr',
    map_mul, map_mul, sub_eq_zero] at hh
  apply mul_right_cancel₀ (mul_ne_zero hd ht)
  calc
    _ = (u (m (P L p)) * B (m d)) * B (m t) := by ring
    _ = _ := hh
    _ = _ := by ring

lemma degree_project {E : Type} [Field E] [Algebra ℚ E]
    (P : (E →ₗ[ℚ] ℚ) → MvPolynomial (Fin 3) E → MvPolynomial (Fin 3) ℚ)
    (hP : ∀ L p i, coeff i (P L p) = L (coeff i p))
    (L : E →ₗ[ℚ] ℚ) (p : MvPolynomial (Fin 3) E) :
    (P L p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  apply Finset.sup_le
  intro i h
  refine le_totalDegree ?_
  rw [mem_support_iff, hP] at h
  rw [mem_support_iff]
  exact fun he => h (by rw [he, map_zero])

lemma rational_fixed {E L : Type} [Field E] [Algebra ℚ E] [Field L] [Algebra E L]
    (g : MvPolynomial (Fin 3) ℚ) (B : MvPolynomial (Fin 3) E →ₐ[E] L)
    (hB : ∀ p, B p = 0 ↔ MvPolynomial.map (algebraMap ℚ E) g ∣ p)
    (x : L) (h : ∃ n d : MvPolynomial (Fin 3) ℚ,
      B (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      B (MvPolynomial.map (algebraMap ℚ E) n) = x * B (MvPolynomial.map (algebraMap ℚ E) d))
    (p q : MvPolynomial (Fin 3) E) (e : B p = x * B q) (σ : E ≃ₐ[ℚ] E) :
    B (MvPolynomial.map σ.toRingEquiv.toRingHom p) =
      x * B (MvPolynomial.map σ.toRingEquiv.toRingHom q) := by
  let s := MvPolynomial.map (σ := Fin 3) σ.toRingEquiv.toRingHom
  let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
  have hs (r) : s (m r) = m r := by
    unfold s m
    ext i
    rw [coeff_map, coeff_map]
    exact σ.commutes _
  obtain ⟨n,d,hd,hn⟩ := h
  have he : m g ∣ p * m d - q * m n := by
    apply (hB _).mp
    rw [map_sub, map_mul, map_mul, e, hn]
    ring
  have hz := map_dvd s he
  rw [hs, map_sub, map_mul, map_mul, hs, hs] at hz
  have hb := (hB _).mpr hz
  rw [map_sub, map_mul, map_mul, hn, sub_eq_zero] at hb
  apply mul_right_cancel₀ hd
  exact hb.trans (by unfold s; ring)

-- Project an inverse relation and keep the original degree in both numerator and denominator.
lemma inverse_is_rational {E : Type} [Field E] [Algebra ℚ E]
    {f' g' : MvPolynomial (Fin 3) E} [(Ideal.span {f'}).IsPrime] [(Ideal.span {g'}).IsPrime]
    (g : MvPolynomial (Fin 3) ℚ)
    (hg : MvPolynomial.map (algebraMap ℚ E) g = g')
    (A : MvPolynomial (Fin 3) E →ₐ[E] FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}))
    (B : MvPolynomial (Fin 3) E →ₐ[E] FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {g'}))
    (hB : ∀ p, B p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {g'}) p))
    (φ : FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}) ≃ₐ[E]
      FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {g'}))
    (h : ∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) ℚ,
      B (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      B (MvPolynomial.map (algebraMap ℚ E) n) =
        φ (A (X i)) * B (MvPolynomial.map (algebraMap ℚ E) d))
    (i : Fin 3) (p q : MvPolynomial (Fin 3) E)
    (hq : A q ≠ 0) (hp : A p = φ.symm (B (X i)) * A q) :
    ∃ n d : MvPolynomial (Fin 3) ℚ, n.totalDegree ≤ p.totalDegree ∧ d.totalDegree ≤ q.totalDegree ∧
      A (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      A (MvPolynomial.map (algebraMap ℚ E) n) =
        φ.symm (B (X i)) * A (MvPolynomial.map (algebraMap ℚ E) d) := by
  let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
  let u := φ.toAlgHom.comp A
  obtain ⟨P, hP⟩ := make_projection E
  have he : u p = B (m (X i)) * u q := by
    change φ (A p) = B (MvPolynomial.map _ (X i)) * φ (A q)
    rw [hp, map_mul, φ.apply_symm_apply, map_X]
  have hq' : u q ≠ 0 := (map_ne_zero φ).mpr hq
  obtain ⟨L, hL⟩ := project_nonzero P hP u hq'
  have hb (r) : B r = 0 ↔ m g ∣ r := by
    rw [coords_zero B hB, show m g = g' from hg]
  have hrel := project_relation P hP B u m rfl g hb h p q (X i) he L
  refine ⟨P L p, P L q, degree_project P hP L p, degree_project P hP L q,
    (map_ne_zero φ).mp hL, φ.injective ?_⟩
  rw [map_mul, φ.apply_symm_apply]
  simp only [m, map_X] at hrel
  exact hrel

lemma recover_substitution {E K L : Type} [Field E] [Algebra ℚ E] [Field K] [Algebra ℚ K]
    [Field L] [Algebra E L]
    (j : K →+* L) (b : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] K)
    (B U : MvPolynomial (Fin 3) E →ₐ[E] L)
    (hj : ∀ p, j (b p) = B (MvPolynomial.map (algebraMap ℚ E) p))
    (h : ∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) ℚ,
      B (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      B (MvPolynomial.map (algebraMap ℚ E) n) =
        U (X i) * B (MvPolynomial.map (algebraMap ℚ E) d)) :
    ∃ u : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] K,
      ∀ p, j (u p) = U (MvPolynomial.map (algebraMap ℚ E) p) := by
  choose n d hd hn using h
  let u := aeval (R := ℚ) fun i => b (n i) / b (d i)
  have hx (i) : j (u (X i)) = U (X i) := by
    rw [show u (X i) = b (n i) / b (d i) from aeval_X _ _, map_div₀, hj, hj]
    exact (div_eq_iff (hd i)).mpr (hn i)
  refine ⟨u, fun p => ?_⟩
  have hh : aeval (R := E) (fun i => j (u (X i))) = U := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, hx]
  rw [← send_poly (E := E) u j p, hh]

lemma descend {E : Type} [Field E] [Algebra ℚ E]
    {f g : MvPolynomial (Fin 3) ℚ} [(Ideal.span {f}).IsPrime] [(Ideal.span {g}).IsPrime]
    {f' g' : MvPolynomial (Fin 3) E} [(Ideal.span {f'}).IsPrime] [(Ideal.span {g'}).IsPrime]
    (hf : MvPolynomial.map (algebraMap ℚ E) f = f')
    (hg : MvPolynomial.map (algebraMap ℚ E) g = g')
    (a : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] FunField f)
    (b : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] FunField g)
    (A : MvPolynomial (Fin 3) E →ₐ[E] FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}))
    (B : MvPolynomial (Fin 3) E →ₐ[E] FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {g'}))
    (ha : ∀ p, a p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) p))
    (hb : ∀ p, b p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {g}) p))
    (hA : ∀ p, A p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f'}) p))
    (hB : ∀ p, B p = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {g'}) p))
    (φ : FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {f'}) ≃ₐ[E]
      FractionRing (MvPolynomial (Fin 3) E ⧸ Ideal.span {g'}))
    (h : ∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) ℚ,
      B (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      B (MvPolynomial.map (algebraMap ℚ E) n) =
        φ (A (X i)) * B (MvPolynomial.map (algebraMap ℚ E) d))
    (h' : ∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) ℚ,
      A (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      A (MvPolynomial.map (algebraMap ℚ E) n) =
        φ.symm (B (X i)) * A (MvPolynomial.map (algebraMap ℚ E) d)) :
    Nonempty (FunField f ≃ₐ[ℚ] FunField g) := by
  obtain ⟨j, hj⟩ := extend_embedding hf a A ha hA
  obtain ⟨k, hk⟩ := extend_embedding hg b B hb hB
  obtain ⟨u, hu⟩ := recover_substitution k b B (φ.toAlgHom.comp A) hk h
  obtain ⟨v, hv⟩ := recover_substitution j a A (φ.symm.toAlgHom.comp B) hj h'
  have hku (p) : k (u p) = φ (j (a p)) := by rw [hu, hj]; rfl
  have hjv (p) : j (v p) = φ.symm (k (b p)) := by rw [hv, hk]; rfl
  have huf : u f = 0 := by
    apply k.injective
    rw [hku, (coords_zero a ha).mpr (dvd_refl _), map_zero, map_zero, map_zero]
  have hvg : v g = 0 := by
    apply j.injective
    rw [hjv, (coords_zero b hb).mpr (dvd_refl _), map_zero, map_zero, map_zero]
  have h1 (i) : ∃ n d, b n = u (X i) * b d ∧ v d ≠ 0 ∧ v n = a (X i) * v d := by
    obtain ⟨n, d, hd, hn⟩ := represent_generator b hb (u (X i))
    refine ⟨n, d, hn, ?_, j.injective ?_⟩
    · rw [← map_ne_zero j, hjv, map_ne_zero, map_ne_zero]
      exact hd
    · rw [hjv, hn, map_mul, hku, map_mul, φ.symm_apply_apply, map_mul, hjv]
  have h2 (i) : ∃ n d, a n = v (X i) * a d ∧ u d ≠ 0 ∧ u n = b (X i) * u d := by
    obtain ⟨n, d, hd, hn⟩ := represent_generator a ha (v (X i))
    refine ⟨n, d, hn, ?_, k.injective ?_⟩
    · rw [← map_ne_zero k, hku, map_ne_zero, map_ne_zero]
      exact hd
    · rw [hku, hn, map_mul, hjv, map_mul, φ.apply_symm_apply, map_mul, hku]
  obtain ⟨e, _⟩ := substitutions_give_iso a b ha hb u v huf hvg h1 h2
  exact ⟨e⟩

lemma decide_by_guard {α : Type} [Primcodable α] (test : α → Bool) (t : α →. Bool)
    (htest : Computable test) (ht : Partrec t)
    (h : ∀ p, test p = true → ∃ r, t p = Part.some r) :
    ∃ dec : α → Bool, Computable dec ∧
      ∀ p, Part.some (dec p) = (bif test p then t p else Part.some false) := by
  let f := fun p => bif test p then t p else Part.some false
  have hf : Partrec f := Partrec.cond htest ht (Computable.const false).partrec
  have hall (p) : ∃ r, f p = Part.some r := by
    unfold f
    cases hp : test p with
    | false => exact ⟨false, rfl⟩
    | true => exact h p hp
  choose d hd using hall
  exact ⟨d, hf.of_eq hd, fun p => (hd p).symm⟩

lemma rational_rescale {E : Type} [Field E] [Algebra ℚ E] [IsGalois ℚ E]
    (p : MvPolynomial (Fin 3) E) (a : E)
    (h : ∀ σ : E ≃ₐ[ℚ] E, ∀ i, σ (a * coeff i p) = a * coeff i p) :
    ∃ r : MvPolynomial (Fin 3) ℚ, r.totalDegree ≤ p.totalDegree ∧
      MvPolynomial.map (algebraMap ℚ E) r = C a * p := by
  classical
  have hq (i) : ∃ q : ℚ, algebraMap ℚ E q = a * coeff i p :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => h σ i
  choose c hc using hq
  let r : MvPolynomial (Fin 3) ℚ := ∑ i ∈ p.support, monomial i (c i)
  have hcoeff (i) : coeff i r = c i := by
    unfold r
    rw [coeff_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [coeff_monomial, hj]
    · intro hi
      have h0 : coeff i p = 0 := not_not.mp (mt mem_support_iff.mpr hi)
      have hi' : c i = 0 := (algebraMap ℚ E).injective (by rw [hc, h0, mul_zero, map_zero])
      simp [hi']
  refine ⟨r, ?_, ?_⟩
  · unfold totalDegree
    apply Finset.sup_le
    intro i hi
    have hi' : i ∈ p.support := by
      rw [mem_support_iff] at hi ⊢
      rw [hcoeff] at hi
      intro he
      apply hi
      apply (algebraMap ℚ E).injective
      rw [hc, he, mul_zero, map_zero]
    exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hi'
  · ext i
    rw [coeff_map, hcoeff, hc, coeff_C_mul]

lemma diff_support {E : Type} [Field E] [Algebra ℚ E]
    (p : MvPolynomial (Fin 3) E) (σ : E ≃ₐ[ℚ] E) (a : E) :
    (C a * p - MvPolynomial.map σ.toRingEquiv.toRingHom p).support ⊆ p.support := by
  intro i hi
  rw [mem_support_iff, coeff_sub, coeff_C_mul, coeff_map] at hi
  rw [mem_support_iff]
  intro he
  exact hi (by rw [he, mul_zero, map_zero, sub_zero])

lemma diff_card {E : Type} [Field E] [Algebra ℚ E]
    (p : MvPolynomial (Fin 3) E) (σ : E ≃ₐ[ℚ] E) (a : E)
    (h : ∃ i, coeff i p ≠ 0 ∧ a * coeff i p = σ (coeff i p)) :
    (C a * p - MvPolynomial.map σ.toRingEquiv.toRingHom p).support.card < p.support.card := by
  obtain ⟨i, hi, he⟩ := h
  apply Finset.card_lt_card
  refine ⟨diff_support p σ a, fun hs => ?_⟩
  have hz := mem_support_iff.mp (hs (mem_support_iff.mpr hi))
  apply hz
  rw [coeff_sub, coeff_C_mul, coeff_map, he]
  exact sub_self _

-- Among conjugation-stable representations take one of least combined support.
-- Cancelling a coefficient against its conjugate must kill the denominator.
-- Hence all coefficient ratios to a fixed nonzero coefficient are rational.
set_option maxHeartbeats 650000 in
lemma fixed_fraction {E L : Type} [Field E] [Algebra ℚ E] [IsGalois ℚ E]
    [Field L] [Algebra E L] (B : MvPolynomial (Fin 3) E →ₐ[E] L) (x : L) (D : ℕ)
    (h : ∃ p q : MvPolynomial (Fin 3) E, p.totalDegree ≤ D ∧ q.totalDegree ≤ D ∧
      B q ≠ 0 ∧ ∀ σ : E ≃ₐ[ℚ] E, B (MvPolynomial.map σ.toRingEquiv.toRingHom p) =
        x * B (MvPolynomial.map σ.toRingEquiv.toRingHom q)) :
    ∃ n d : MvPolynomial (Fin 3) ℚ, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
      B (MvPolynomial.map (algebraMap ℚ E) d) ≠ 0 ∧
      B (MvPolynomial.map (algebraMap ℚ E) n) = x * B (MvPolynomial.map (algebraMap ℚ E) d) := by
  classical
  have hC (z : E) : B (C z) = algebraMap E L z := B.commutes z
  let m := fun σ : E ≃ₐ[ℚ] E => MvPolynomial.map (σ := Fin 3) σ.toRingEquiv.toRingHom
  let W := fun k : ℕ => ∃ p q : MvPolynomial (Fin 3) E,
    p.support.card + q.support.card = k ∧ p.totalDegree ≤ D ∧ q.totalDegree ≤ D ∧
    B q ≠ 0 ∧ ∀ σ, B (m σ p) = x * B (m σ q)
  have hw : ∃ k, W k := by
    obtain ⟨p,q,hp,hq,hd,he⟩ := h
    exact ⟨_,p,q,rfl,hp,hq,hd,he⟩
  obtain ⟨p,q,hk,hp,hq,hd,he⟩ := Nat.find_spec hw
  have compare (σ : E ≃ₐ[ℚ] E) (a : E)
      (ha : (∃ i, coeff i p ≠ 0 ∧ a * coeff i p = σ (coeff i p)) ∨
            (∃ i, coeff i q ≠ 0 ∧ a * coeff i q = σ (coeff i q))) :
      algebraMap E L a * B q = B (m σ q) := by
    let r := C a * p - m σ p
    let s := C a * q - m σ q
    have hr : r.support ⊆ p.support := diff_support p σ a
    have hs : s.support ⊆ q.support := diff_support q σ a
    have hlt : r.support.card + s.support.card < Nat.find hw := by
      rw [← hk]
      rcases ha with h | h
      · exact Nat.add_lt_add_of_lt_of_le (diff_card p σ a h) (Finset.card_le_card hs)
      · exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hr) (diff_card q σ a h)
    by_contra hn
    apply Nat.find_min hw hlt
    refine ⟨r,s,rfl,(totalDegree_le_of_support_subset hr).trans hp,
      (totalDegree_le_of_support_subset hs).trans hq,?_,?_⟩
    · rw [show s = C a * q - m σ q from rfl, map_sub, map_mul, hC, sub_ne_zero]
      exact hn
    · intro τ
      have mm (u) : m τ (m σ u) = m (σ.trans τ) u := by
        unfold m
        rw [MvPolynomial.map_map]
        rfl
      simp only [r,s,map_sub,map_mul,mm,he]
      ring
  obtain ⟨j,hj⟩ := support_nonempty.mpr (show q ≠ 0 from fun h0 => hd (by rw [h0,map_zero]))
  have hc := mem_support_iff.mp hj
  let a := (coeff j q)⁻¹
  have fix (σ : E ≃ₐ[ℚ] E) (b : E) (hb : b ≠ 0 → (∃ i, b = coeff i p) ∨ (∃ i, b = coeff i q)) :
      σ (a*b) = a*b := by
    by_cases h0 : b = 0
    · simp [h0]
    have ht : σ b / b * b = σ b := div_mul_cancel₀ _ h0
    have ht' := compare σ (σ b / b) (by
      rcases hb h0 with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact Or.inl ⟨i,hi ▸ h0,by rw [← hi]; exact ht⟩
      · exact Or.inr ⟨i,hi ▸ h0,by rw [← hi]; exact ht⟩)
    have hj' := compare σ (σ (coeff j q) / coeff j q)
      (Or.inr ⟨j,hc,div_mul_cancel₀ _ hc⟩)
    have eq := (algebraMap E L).injective (mul_right_cancel₀ hd (ht'.trans hj'.symm))
    rw [div_eq_div_iff h0 hc] at eq
    unfold a
    rw [map_mul, map_inv₀, inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff (map_ne_zero σ |>.mpr hc) hc, eq, mul_comm]
  obtain ⟨n,hn,en⟩ := rational_rescale p a (fun σ i => fix σ _ fun _ => Or.inl ⟨i,rfl⟩)
  obtain ⟨d,hD,ed⟩ := rational_rescale q a (fun σ i => fix σ _ fun _ => Or.inr ⟨i,rfl⟩)
  have h0 : B p = x * B q := by
    have e := he (AlgEquiv.refl : E ≃ₐ[ℚ] E)
    change B (MvPolynomial.map (RingHom.id E) p) = x * B (MvPolynomial.map (RingHom.id E) q) at e
    rwa [MvPolynomial.map_id,MvPolynomial.map_id] at e
  refine ⟨n,d,hn.trans hp,hD.trans hq,?_,?_⟩
  · rw [ed,map_mul,hC]
    exact mul_ne_zero ((map_ne_zero (algebraMap E L)).mpr (inv_ne_zero hc)) hd
  · rw [en,ed,map_mul,map_mul,h0]
    ring

lemma closure_galois (F : Type) [Field F] [CharZero F] :
    IsGalois F (AlgebraicClosure F) := by
  exact isGalois_iff.mpr ⟨⟨fun x => PerfectField.separable_of_irreducible
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))⟩, ⟨fun _ => IsAlgClosed.splits _⟩⟩

-- Multiply by the D-th power of the product of the three denominators.
-- Each monomial can then be substituted at cost at most 3DM in degree.
set_option maxHeartbeats 500000 in
lemma subst_degree {E L : Type} [Field E] [Field L] [Algebra E L]
    (B u : MvPolynomial (Fin 3) E →ₐ[E] L)
    (D M : ℕ) (n d : Fin 3 → MvPolynomial (Fin 3) E)
    (hn : ∀ i, (n i).totalDegree ≤ M) (hd : ∀ i, (d i).totalDegree ≤ M)
    (he : ∀ i, B (n i) = u (X i) * B (d i))
    (p : MvPolynomial (Fin 3) E) (hp : p.totalDegree ≤ D) :
    ∃ r : MvPolynomial (Fin 3) E, r.totalDegree ≤ 3 * (D*M) ∧
      B r = u p * (∏ i, B (d i)) ^ D := by
  let w (s : Fin 3 →₀ ℕ) (i : Fin 3) := (n i) ^ s i * (d i) ^ (D - s i)
  let v (s : Fin 3 →₀ ℕ) := C (coeff s p) * ∏ i, w s i
  have hs (s) (h : s ∈ p.support) (i : Fin 3) : s i ≤ D := by
    have hh := (le_totalDegree h).trans hp
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
    exact (Finset.single_le_sum (f := fun j => s j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hh
  refine ⟨∑ s ∈ p.support, v s, totalDegree_finsetSum_le ?_, ?_⟩
  · intro s h
    have hw (i) : (w s i).totalDegree ≤ D*M := by
      refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hn i)))
        ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hd i)))).trans ?_
      rw [← Nat.add_mul, Nat.add_sub_of_le (hs s h i)]
    unfold v
    rw [Fin.prod_univ_three]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have h01 := (totalDegree_mul _ _).trans (Nat.add_le_add (hw 0) (hw 1))
    exact ((totalDegree_mul _ _).trans (Nat.add_le_add h01 (hw 2))).trans (by omega)
  · conv_rhs => lhs; rw [p.as_sum]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s h => ?_
    have hh (i) : B (w s i) = u (X i) ^ s i * B (d i) ^ D := by
      unfold w
      rw [map_mul, map_pow, he, mul_pow, map_pow, mul_assoc, ← pow_add,
        Nat.add_sub_of_le (hs s h i)]
    have hc (z : E) : B (C z) = u (C z) := (B.commutes _).trans (u.commutes _).symm
    unfold v
    rw [map_mul, hc, map_prod, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      map_mul, map_prod, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => by rw [hh, map_pow])

lemma compose_degree {E K L T : Type} [Field E] [Field K] [Field L] [Field T]
    [Algebra E K] [Algebra E L] [Algebra E T]
    (A : MvPolynomial (Fin 3) E →ₐ[E] K)
    (B : MvPolynomial (Fin 3) E →ₐ[E] L)
    (F : MvPolynomial (Fin 3) E →ₐ[E] T)
    (ψ : K ≃ₐ[E] L) (τ : L ≃ₐ[E] T) (D M : ℕ)
    (h : ∀ i : Fin 3, ∃ n d, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
      B d ≠ 0 ∧ B n = ψ (A (X i)) * B d)
    (k : ∀ i : Fin 3, ∃ n d, n.totalDegree ≤ M ∧ d.totalDegree ≤ M ∧
      F d ≠ 0 ∧ F n = τ (B (X i)) * F d)
    (i : Fin 3) : ∃ n d, n.totalDegree ≤ 3 * (D*M) ∧ d.totalDegree ≤ 3 * (D*M) ∧
      F d ≠ 0 ∧ F n = τ (ψ (A (X i))) * F d := by
  choose n d hn hd hz he using k
  obtain ⟨p,q,hp,hq,hzq,heq⟩ := h i
  have subst := subst_degree F (τ.toAlgHom.comp B) D M n d hn hd he
  obtain ⟨r,hr,er⟩ := subst p hp
  obtain ⟨s,hs,es⟩ := subst q hq
  have hu (z) : (τ.toAlgHom.comp B) z = τ (B z) := rfl
  refine ⟨r,s,hr,hs,?_,?_⟩
  · rw [es, hu]
    exact mul_ne_zero ((map_ne_zero τ).mpr hzq) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun j _ => hz j)))
  · rw [er, es, hu, hu, heq, map_mul, mul_assoc]

lemma degree_step {α : Type} [Primcodable α]
    (b : α × ℕ →. ℕ) (t : α × ℕ →. Bool) (hb : Partrec b) (ht : Partrec t) :
    Partrec (fun x : α × ℕ => (b x).bind (fun m => t (x.1,x.2 + 3 * (x.2*m)))) := by
  refine hb.bind ?_
  have hd : Computable (fun y : (α × ℕ) × ℕ => y.1.2) := Computable.snd.comp Computable.fst
  have hm := Primrec.nat_mul.to_comp.comp hd (Computable.snd (α := α × ℕ) (β := ℕ))
  have hc := Primrec.nat_add.to_comp.comp hd (Primrec.nat_mul.to_comp.comp (Computable.const 3) hm)
  exact ht.comp ((Computable.fst.comp Computable.fst).pair hc)

-- A certificate for each generator suffices for a two-sided field isomorphism.
lemma bounded_substitutions
    (c₁ c₂ : List (ℕ × ℕ × ℕ × ℤ × ℕ))
    (h₁ : IsGeometricallyIrreducible (decodeSurface c₁))
    (h₂ : IsGeometricallyIrreducible (decodeSurface c₂))
    (R : Type) [Field R]
    (j : MvPolynomial (Fin 3) R → MvPolynomial (Fin 3) (AlgebraicClosure ℚ)) (D : ℕ) :
    let E := AlgebraicClosure ℚ
    let P := MvPolynomial (Fin 3) E
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    let f := m (decodeSurface c₁)
    let g := m (decodeSurface c₂)
    let K := FractionRing (P ⧸ Ideal.span {f})
    let L := FractionRing (P ⧸ Ideal.span {g})
    let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
    let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
    (∃ (u : P →ₐ[E] L) (v : P →ₐ[E] K), u f = 0 ∧ v g = 0 ∧
      (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
        B (j d) ≠ 0 ∧ B (j n) = u (X i) * B (j d) ∧ v (j d) ≠ 0 ∧ v (j n) = A (X i) * v (j d)) ∧
      (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
        A (j d) ≠ 0 ∧ A (j n) = v (X i) * A (j d) ∧ u (j d) ≠ 0 ∧ u (j n) = B (X i) * u (j d))) ↔
    ∃ ψ : K ≃ₐ[E] L,
      (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
        B (j d) ≠ 0 ∧ B (j n) = ψ (A (X i)) * B (j d)) ∧
      (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧
        A (j d) ≠ 0 ∧ A (j n) = ψ.symm (B (X i)) * A (j d)) := by
  let E := AlgebraicClosure ℚ
  let P := MvPolynomial (Fin 3) E
  let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
  let f := m (decodeSurface c₁)
  let g := m (decodeSurface c₂)
  let K := FractionRing (P ⧸ Ideal.span {f})
  let L := FractionRing (P ⧸ Ideal.span {g})
  let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
  let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
  have hf : Irreducible f := h₁
  have hg : Irreducible g := h₂
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime
  have hA (p) : A p = algebraMap _ K (Ideal.Quotient.mk (Ideal.span {f}) p) := rfl
  have hB (p) : B p = algebraMap _ L (Ideal.Quotient.mk (Ideal.span {g}) p) := rfl
  constructor
  · rintro ⟨u, v, hu, hv, h, k⟩
    obtain ⟨ψ, hψ, hψ'⟩ := substitutions_give_iso A B hA hB u v hu hv
      (fun i => by
        obtain ⟨n,d,_,_,_,hn,hd,hn'⟩ := h i
        exact ⟨j n,j d,hn,hd,hn'⟩)
      (fun i => by
        obtain ⟨n,d,_,_,_,hn,hd,hn'⟩ := k i
        exact ⟨j n,j d,hn,hd,hn'⟩)
    refine ⟨ψ, fun i => ?_, fun i => ?_⟩
    · obtain ⟨n,d,hn,hd,hd',he,_⟩ := h i
      exact ⟨n,d,hn,hd,hd', by rw [hψ]; exact he⟩
    · obtain ⟨n,d,hn,hd,hd',he,_⟩ := k i
      exact ⟨n,d,hn,hd,hd', by rw [hψ']; exact he⟩
  · rintro ⟨ψ, h, k⟩
    refine ⟨ψ.toAlgHom.comp A, ψ.symm.toAlgHom.comp B, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · change ψ (A f) = 0
      rw [(coords_zero A hA).mpr (dvd_refl _), map_zero]
    · change ψ.symm (B g) = 0
      rw [(coords_zero B hB).mpr (dvd_refl _), map_zero]
    · obtain ⟨n,d,hn,hd,hd',he⟩ := h i
      refine ⟨n,d,hn,hd,hd',he,(map_ne_zero ψ.symm).mpr hd',?_⟩
      change ψ.symm (B (j n)) = A (X i) * ψ.symm (B (j d))
      rw [he, map_mul, ψ.symm_apply_apply]
    · obtain ⟨n,d,hn,hd,hd',he⟩ := k i
      refine ⟨n,d,hn,hd,hd',he,(map_ne_zero ψ).mpr hd',?_⟩
      change ψ (A (j n)) = B (X i) * ψ (A (j d))
      rw [he, map_mul, ψ.apply_symm_apply]

-- Stop at the first stage witnessing either the positive or the negative alternative.
lemma search_both {α : Type} [Primcodable α] (yes no : α × ℕ → Bool)
    (hy : Computable yes) (hn : Computable no) :
    ∃ t : α →. Bool, Partrec t ∧
      ∀ (x : α) (P : Prop), ((∃ j, yes (x,j) = true) ↔ P) →
      ((∃ j, no (x,j) = true) ↔ ¬ P) →
      ∃ r, t x = Part.some r ∧ (r = true ↔ P) := by
  let hit := fun x j => bif yes (x,j) then true else no (x,j)
  let p := fun x j => Part.some (hit x j)
  have cp : Partrec₂ p := (Computable.cond hy (Computable.const true) hn).partrec
  refine ⟨_,(Partrec.rfind cp).map hy.to₂,fun x P yp np => ?_⟩
  have dom : (Nat.rfind (p x)).Dom := by
    apply Nat.rfind_dom.mpr
    by_cases h : P
    · obtain ⟨j,hj⟩ := yp.mpr h
      exact ⟨j, Part.mem_some_iff.mpr (by simp [hit, hj]), fun _ => trivial⟩
    · obtain ⟨j,hj⟩ := np.mpr h
      have h0 : yes (x,j) = false := Bool.eq_false_iff.mpr (fun he => h (yp.mp ⟨j,he⟩))
      exact ⟨j, Part.mem_some_iff.mpr (by simp [hit, hj, h0]), fun _ => trivial⟩
  let j := (Nat.rfind (p x)).get dom
  have hj : j ∈ Nat.rfind (p x) := Part.get_mem dom
  refine ⟨yes (x,j), Part.eq_some_iff.mpr ((Part.mem_map_iff _).mpr ⟨j,hj,rfl⟩),
    fun he => yp.mp ⟨j,he⟩, fun hp => ?_⟩
  have e : hit x j = true := (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm
  cases he : yes (x,j) with
  | true => rfl
  | false =>
    have hf : no (x,j) = true := by simpa [hit,he] using e
    exact False.elim (np.mp ⟨j,hf⟩ hp)

lemma height_cap (C : Fin 3 → MvPolynomial (Fin 3) ℚ → MvPolynomial (Fin 3) ℚ → Prop)
    (D : ℕ) (h : ∀ i, ∃ n d, n.totalDegree ≤ D ∧ d.totalDegree ≤ D ∧ C i n d) :
    ∃ K : ℕ, ∀ H : ℕ, K ≤ H → ∀ i,
    ∃ n d : MvPolynomial (Fin 3) ℚ,
      (n.totalDegree ≤ D ∧ ∀ j ∈ n.support, (coeff j n).num.natAbs ≤ H+1 ∧ (coeff j n).den ≤ H+1) ∧
      (d.totalDegree ≤ D ∧ ∀ j ∈ d.support, (coeff j d).num.natAbs ≤ H+1 ∧ (coeff j d).den ≤ H+1) ∧
      C i n d := by
  classical
  choose n d hn hd he using h
  let size := fun p : MvPolynomial (Fin 3) ℚ =>
    p.support.sup fun j => max (coeff j p).num.natAbs (coeff j p).den
  let K := Finset.univ.sup fun i => max (size (n i)) (size (d i))
  refine ⟨K,fun H hH i => ?_⟩
  have hmax : max (size (n i)) (size (d i)) ≤ H+1 :=
    (Finset.le_sup (f := fun j => max (size (n j)) (size (d j))) (Finset.mem_univ i)).trans
      (hH.trans (Nat.le_succ _))
  have small (p : MvPolynomial (Fin 3) ℚ) (hp : size p ≤ H+1) (j) (hj : j ∈ p.support) :
      (coeff j p).num.natAbs ≤ H+1 ∧ (coeff j p).den ≤ H+1 := by
    exact max_le_iff.mp ((Finset.le_sup (f := fun k => max (coeff k p).num.natAbs (coeff k p).den) hj).trans hp)
  exact ⟨n i,d i,⟨hn i,small _ (max_le_iff.mp hmax).1⟩,
    ⟨hd i,small _ (max_le_iff.mp hmax).2⟩,he i⟩

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_168940.main := by
  rintro ⟨bound, cb, hb⟩ ⟨check, ccheck, hcheck⟩ ⟨correct, pc, hc⟩ ⟨no, cn, hno⟩
  let test := fun x => check (x,0)
  have ct : Computable test := ccheck.comp (Computable.id.pair (Computable.const 0))
  let yes := fun x : ((List (ℕ × ℕ × ℕ × ℤ × ℕ) × List (ℕ × ℕ × ℕ × ℤ × ℕ)) × ℕ) × ℕ => check (x.1,x.2+1)
  have cy : Computable yes := ccheck.comp (Computable.fst.pair
    (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  obtain ⟨testQ,pq,hq⟩ := search_both yes no cy cn
  let run := fun x => (x, bound x)
  have cr : Computable run := Computable.id.pair cb
  let t := fun x => (correct x).bind (fun m => testQ (x.1, x.2 + 3 * (x.2*m)))
  have pt : Partrec t := degree_step correct testQ pc pq
  have solve (c₁ c₂ D) (hx : test ((c₁,c₂),D) = true) :
      ∃ r, t ((c₁,c₂),D) = Part.some r ∧
      (r = true ↔ Nonempty (FunField (decodeSurface c₁) ≃ₐ[ℚ] FunField (decodeSurface c₂))) := by
    obtain ⟨h₁,h₂,hs⟩ := (hcheck c₁ c₂ D 0).mp hx
    let E := AlgebraicClosure ℚ
    let P := MvPolynomial (Fin 3) E
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    let f := m (decodeSurface c₁)
    let g := m (decodeSurface c₂)
    let K := FractionRing (P ⧸ Ideal.span {f})
    let L := FractionRing (P ⧸ Ideal.span {g})
    let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
    let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
    let a := (IsScalarTower.toAlgHom ℚ _ (FunField (decodeSurface c₁))).comp
      (Ideal.Quotient.mkₐ ℚ (Ideal.span {decodeSurface c₁}))
    let b := (IsScalarTower.toAlgHom ℚ _ (FunField (decodeSurface c₂))).comp
      (Ideal.Quotient.mkₐ ℚ (Ideal.span {decodeSurface c₂}))
    have hf : Irreducible f := h₁
    have hg : Irreducible g := h₂
    have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
    have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime
    have := surface_prime h₁
    have := surface_prime h₂
    have : IsGalois ℚ E := closure_galois ℚ
    let S (R : Type) [Field R] (j : MvPolynomial (Fin 3) R → P) (N : ℕ) :=
      ∃ (u : P →ₐ[E] L) (v : P →ₐ[E] K), u f = 0 ∧ v g = 0 ∧
        (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ N ∧ d.totalDegree ≤ N ∧
          B (j d) ≠ 0 ∧ B (j n) = u (X i) * B (j d) ∧ v (j d) ≠ 0 ∧ v (j n) = A (X i) * v (j d)) ∧
        (∀ i : Fin 3, ∃ n d : MvPolynomial (Fin 3) R, n.totalDegree ≤ N ∧ d.totalDegree ≤ N ∧
          A (j d) ≠ 0 ∧ A (j n) = v (X i) * A (j d) ∧ u (j d) ≠ 0 ∧ u (j n) = B (X i) * u (j d))
    obtain ⟨ψ,h,k⟩ := (bounded_substitutions c₁ c₂ h₁ h₂ E id D).mp hs
    obtain ⟨M, hM, hfix⟩ := hc c₁ c₂ D h₁ h₂ ψ h k
    -- Keep the original geometric witness and allow the degree of the composite.
    let N := D + 3*(D*M)
    have hDN : D ≤ N := Nat.le_add_right _ _
    have hN : 3*(D*M) ≤ N := Nat.le_add_left _ _
    have geom : S E id N := by
      refine (bounded_substitutions c₁ c₂ h₁ h₂ E id N).mpr ⟨ψ,fun i => ?_,fun i => ?_⟩
      · obtain ⟨p,q,dp,dq,he⟩ := h i
        exact ⟨p,q,dp.trans hDN,dq.trans hDN,he⟩
      · obtain ⟨p,q,dp,dq,he⟩ := k i
        exact ⟨p,q,dp.trans hDN,dq.trans hDN,he⟩
    have down (n : ℕ) (hw : S ℚ m n) :
        Nonempty (FunField (decodeSurface c₁) ≃ₐ[ℚ] FunField (decodeSurface c₂)) := by
      obtain ⟨φ,hφ,hφ'⟩ := (bounded_substitutions c₁ c₂ h₁ h₂ ℚ m n).mp hw
      apply descend rfl rfl a b A B (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) φ
      · intro i
        obtain ⟨p,q,_,_,he⟩ := hφ i
        exact ⟨p,q,he⟩
      · intro i
        obtain ⟨p,q,_,_,he⟩ := hφ' i
        exact ⟨p,q,he⟩
    -- A rational map gives some correction. Replace it by a bounded one,
    -- recover rational coefficients, then project the inverse.
    have up : Nonempty (FunField (decodeSurface c₁) ≃ₐ[ℚ] FunField (decodeSurface c₂)) →
        S ℚ m N := by
      rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := ascend rfl rfl a b A B (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) e
      have hz (p) : B p = 0 ↔ m (decodeSurface c₂) ∣ p := coords_zero B (fun _ => rfl)
      obtain ⟨τ,fixing,fw,rv⟩ := hfix ⟨ψ.symm.trans φ, by
        intro i p q he σ
        rw [AlgEquiv.trans_apply, ψ.symm_apply_apply] at he ⊢
        exact rational_fixed _ B hz _ (hφ i) p q he σ⟩
      have forward (i : Fin 3) : ∃ p q : MvPolynomial (Fin 3) ℚ, p.totalDegree ≤ N ∧
          q.totalDegree ≤ N ∧ B (m q) ≠ 0 ∧ B (m p) = τ (ψ (A (X i))) * B (m q) := by
        obtain ⟨p,q,hp,hq',hz',he⟩ := compose_degree A B B ψ τ D M h fw i
        exact fixed_fraction B _ N ⟨p,q,hp.trans hN,hq'.trans hN,hz',fixing i p q he⟩
      refine (bounded_substitutions c₁ c₂ h₁ h₂ ℚ m N).mpr ⟨ψ.trans τ, forward, fun i => ?_⟩
      obtain ⟨p,q,hp,hq',hz',he⟩ := compose_degree B B A τ.symm ψ.symm M D rv k i
      rw [Nat.mul_comm M D] at hp hq'
      obtain ⟨r,s,hr,hs',eq⟩ := inverse_is_rational (decodeSurface c₂) rfl A B
        (fun _ => rfl) (ψ.trans τ) (fun j => by
          obtain ⟨r,s,_,_,hh⟩ := forward j
          exact ⟨r,s,hh⟩) i p q hz' he
      exact ⟨r,s,hr.trans (hp.trans hN),hs'.trans (hq'.trans hN),eq⟩
    -- Search rational boxes against the obstruction enumeration at this same degree.
    have yp : (∃ j, yes (((c₁,c₂),N),j) = true) ↔ S ℚ m N := by
      constructor
      · rintro ⟨j,hj⟩
        obtain ⟨_,_,hh⟩ := (hcheck c₁ c₂ N (j+1)).mp hj
        simp only [Nat.add_one_ne_zero, if_false] at hh
        obtain ⟨u,v,hu,hv,hp,hr⟩ := hh
        refine ⟨u,v,hu,hv,fun i => ?_,fun i => ?_⟩
        · obtain ⟨p,q,hp',hq',he⟩ := hp i
          exact ⟨p,q,hp'.1,hq'.1,he⟩
        · obtain ⟨p,q,hp',hq',he⟩ := hr i
          exact ⟨p,q,hp'.1,hq'.1,he⟩
      · rintro ⟨u,v,hu,hv,hp,hr⟩
        obtain ⟨a',ha'⟩ := height_cap _ N hp
        obtain ⟨b',hb'⟩ := height_cap _ N hr
        refine ⟨max a' b', (hcheck c₁ c₂ N (max a' b'+1)).mpr ⟨h₁,h₂,?_⟩⟩
        simp only [Nat.add_one_ne_zero, if_false]
        exact ⟨u,v,hu,hv,ha' _ (le_max_left _ _),hb' _ (le_max_right _ _)⟩
    obtain ⟨sound,complete⟩ := hno c₁ c₂ N h₁ h₂ geom
    have np : (∃ j, no (((c₁,c₂),N),j) = true) ↔ ¬ S ℚ m N := by
      refine ⟨sound,fun hn => complete ?_⟩
      rintro ⟨n,hw⟩
      exact hn (up (down n hw))
    obtain ⟨r, hr, er⟩ := hq ((c₁,c₂),N) (S ℚ m N) yp np
    refine ⟨r, ?_, er.trans ⟨down N, up⟩⟩
    unfold t
    rw [hM,Part.bind_some]
    exact hr
  have guard (x) (hx : test (run x) = true) : ∃ r, t (run x) = Part.some r := by
    obtain ⟨c₁,c₂⟩ := x
    obtain ⟨r,hr,_⟩ := solve c₁ c₂ _ hx
    exact ⟨r,hr⟩
  obtain ⟨dec, hdec, hd⟩ := decide_by_guard (fun x => test (run x)) (fun x => t (run x))
    (ct.comp cr) (pt.comp cr) guard
  refine ⟨dec,hdec,fun c₁ c₂ h₁ h₂ => ?_⟩
  let D := bound (c₁,c₂)
  have he : Part.some (dec (c₁,c₂)) =
      (bif test ((c₁,c₂),D) then t ((c₁,c₂),D) else Part.some false) := hd _
  cases hx : test ((c₁,c₂),D) with
  | true =>
    obtain ⟨r,hr,er⟩ := solve c₁ c₂ D hx
    rw [hx,cond_true,hr,Part.some_inj] at he
    exact he ▸ er
  | false =>
    rw [hx,cond_false,Part.some_inj] at he
    rw [he]
    refine ⟨by simp, ?_⟩
    rintro ⟨e⟩
    let E := AlgebraicClosure ℚ
    let P := MvPolynomial (Fin 3) E
    let m := MvPolynomial.map (σ := Fin 3) (algebraMap ℚ E)
    let f := m (decodeSurface c₁)
    let g := m (decodeSurface c₂)
    let K := FractionRing (P ⧸ Ideal.span {f})
    let L := FractionRing (P ⧸ Ideal.span {g})
    let A := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {f}) K).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))
    let B := (IsScalarTower.toAlgHom E (P ⧸ Ideal.span {g}) L).comp (Ideal.Quotient.mkₐ E (Ideal.span {g}))
    let a := (IsScalarTower.toAlgHom ℚ _ (FunField (decodeSurface c₁))).comp
      (Ideal.Quotient.mkₐ ℚ (Ideal.span {decodeSurface c₁}))
    let b := (IsScalarTower.toAlgHom ℚ _ (FunField (decodeSurface c₂))).comp
      (Ideal.Quotient.mkₐ ℚ (Ideal.span {decodeSurface c₂}))
    have hf : Irreducible f := h₁
    have hg : Irreducible g := h₂
    have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
    have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime
    have := surface_prime h₁
    have := surface_prime h₂
    obtain ⟨φ, hφ⟩ := ascend rfl rfl a b A B (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) e
    have hgeom := (bounded_substitutions c₁ c₂ h₁ h₂ E id D).mpr (hb c₁ c₂ h₁ h₂ ⟨φ,hφ⟩)
    exact hx.symm.trans ((hcheck c₁ c₂ D 0).mpr ⟨h₁,h₂,hgeom⟩)

end OMA.R_mo_168940_R1
