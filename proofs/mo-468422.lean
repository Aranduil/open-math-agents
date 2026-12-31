import OMAStatements.S_mo_468422

/-!
# Proof of `mo-468422`: Bounding `h_3(D)` by integral points on elliptic curves

Following Helfgott–Venkatesh (arXiv:math/0405180, §4, proof of Theorem 4.2, eq. (4.3)–(4.4))
with Minkowski's bound made completely explicit.

For any imaginary quadratic number field `K` of discriminant `-D < 0`:
1. Every ideal class `C ∈ Cl(𝓞 K)` contains a nonzero integral ideal `I` of minimal
   absolute norm `a = absNorm I`, which satisfies `a ≤ (2 / π) √D` by Minkowski's bound
   and is primitive (not divisible by `(p)` for any rational prime `p`).
2. Using a `ℤ`-basis `{e₀, e₁}` of `𝓞 K` and complex conjugation `x̄ = Tr(x) - x`, the
   element `θ = e₀ ē₁ - ē₀ e₁ ∈ 𝓞 K` satisfies `θ^2 = discr K = -D` and every `α ∈ 𝓞 K`
   writes uniquely as `2 α = t + v θ` with `t, v ∈ ℤ` and `4 N(α) = t^2 + D v^2`.
3. For any nontrivial 3-torsion class `C ∈ Cl(𝓞 K)[3] \ {1}`, `I^3 = (α)` is principal.
   Primitivity of `I` forces `v ≠ 0`; replacing `α` by `-α` if needed gives `v ≥ 1`.
   Setting `δ = 4 v`, `X = 4 a`, `Y = 4 t` yields an integral point `(X, Y)` on
   `E_{-D δ^2} : Y^2 = X^3 - D δ^2` with `1 ≤ δ ≤ 5 D^{1/4}`, `|X| ≤ 3 √D`, `|Y| ≤ 5 D^{3/4}`.
4. Since `(δ, X, Y)` uniquely determines `(t, v)`, hence `α`, hence `I^3 = (α)`, hence `I`
   (by unique factorization of ideals in the Dedekind domain `𝓞 K`), hence `C`, the map
   from `Cl(𝓞 K)[3] \ {1}` to `⨆_{1 ≤ δ ≤ 5 D^{1/4}} mordellBoxPoints (-D δ^2) ...` is
   injective, giving `h₃(K) ≤ 1 + ∑_{1 ≤ δ ≤ 5 D^{1/4}} #mordellBoxPoints ...`.
-/

namespace MO468422Proof

open scoped BigOperators NumberField nonZeroDivisors ComplexConjugate
open NumberField NumberField.InfinitePlace Ideal Module

section ImaginaryQuadratic

variable (K : Type) [Field K] [NumberField K]

private lemma nrComplexPlaces_eq_one (hdeg : finrank ℚ K = 2) (hdiscr : discr K < 0) :
    nrComplexPlaces K = 1 := by
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = 2 := by
    rw [card_add_two_mul_card_eq_rank, hdeg]
  have hsign : (discr K).sign = (-1 : ℤ) ^ nrComplexPlaces K := sign_discr K
  have hneg : (discr K).sign = -1 := Int.sign_eq_neg_one_of_neg hdiscr
  rw [hneg] at hsign
  have hle : nrComplexPlaces K ≤ 1 := by omega
  have hne : nrComplexPlaces K ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hsign
    norm_num at hsign
  omega

private lemma nrRealPlaces_eq_zero (hdeg : finrank ℚ K = 2) (hdiscr : discr K < 0) :
    nrRealPlaces K = 0 := by
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = 2 := by
    rw [card_add_two_mul_card_eq_rank, hdeg]
  have hc := nrComplexPlaces_eq_one K hdeg hdiscr
  omega

private lemma exists_nonreal_embedding (hdeg : finrank ℚ K = 2) (hdiscr : discr K < 0) :
    ∃ ι : K →+* ℂ, (starRingEnd ℂ).comp ι ≠ ι ∧
      (∀ φ : K →+* ℂ, φ = ι ∨ φ = (starRingEnd ℂ).comp ι) := by
  classical
  have hcard : Fintype.card (K →+* ℂ) = 2 := by
    rw [NumberField.Embeddings.card, hdeg]
  have hne : Nonempty (K →+* ℂ) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ι⟩ := hne
  have hnotreal : ¬ ComplexEmbedding.IsReal ι := by
    intro hr
    have hpos : 0 < nrRealPlaces K := by
      rw [nrRealPlaces, Fintype.card_pos_iff]
      exact ⟨⟨InfinitePlace.mk ι, InfinitePlace.isReal_mk_iff.mpr hr⟩⟩
    have h0 := nrRealPlaces_eq_zero K hdeg hdiscr
    omega
  have hdiff : (starRingEnd ℂ).comp ι ≠ ι := by
    intro h
    apply hnotreal
    exact ComplexEmbedding.isReal_iff.mpr h
  refine ⟨ι, hdiff, ?_⟩
  have hsub : ({ι, (starRingEnd ℂ).comp ι} : Finset (K →+* ℂ)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hdiff.symm, hcard]
  intro φ
  have hmem : φ ∈ ({ι, (starRingEnd ℂ).comp ι} : Finset (K →+* ℂ)) := by
    rw [hsub]; exact Finset.mem_univ φ
  simpa using hmem

private lemma trace_eq_add_conj
    (ι : K →+* ℂ) (hdiff : (starRingEnd ℂ).comp ι ≠ ι)
    (hall : ∀ φ : K →+* ℂ, φ = ι ∨ φ = (starRingEnd ℂ).comp ι) (x : 𝓞 K) :
    ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℂ) = ι x + conj (ι x) := by
  classical
  have htrQ : ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℚ) = Algebra.trace ℚ K (x : K) :=
    (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) x).symm
  have htrC : ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ K (x : K)) := by
    rw [← htrQ]; simp
  rw [htrC, trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ)]
  let e : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
    { toFun := AlgHom.toRingHom
      invFun := RingHom.toRatAlgHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e (fun σ : K →ₐ[ℚ] ℂ => σ (x : K)) (fun φ : K →+* ℂ => φ (x : K)) (fun _ => rfl)]
  have huniv : (Finset.univ : Finset (K →+* ℂ)) = {ι, (starRingEnd ℂ).comp ι} := by
    ext φ; simp [hall φ]
  rw [huniv, Finset.sum_pair hdiff.symm]
  rfl

private lemma norm_eq_mul_conj
    (ι : K →+* ℂ) (hdiff : (starRingEnd ℂ).comp ι ≠ ι)
    (hall : ∀ φ : K →+* ℂ, φ = ι ∨ φ = (starRingEnd ℂ).comp ι) (x : 𝓞 K) :
    ((Algebra.norm ℤ x : ℤ) : ℂ) = ι x * conj (ι x) := by
  classical
  have hnmQ : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : K) :=
    (Algebra.norm_localization ℤ (nonZeroDivisors ℤ) x).symm
  have hnmC : ((Algebra.norm ℤ x : ℤ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) := by
    rw [← hnmQ]; simp
  rw [hnmC, Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ)]
  let e : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
    { toFun := AlgHom.toRingHom
      invFun := RingHom.toRatAlgHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.prod_equiv e (fun σ : K →ₐ[ℚ] ℂ => σ (x : K)) (fun φ : K →+* ℂ => φ (x : K)) (fun _ => rfl)]
  have huniv : (Finset.univ : Finset (K →+* ℂ)) = {ι, (starRingEnd ℂ).comp ι} := by
    ext φ; simp [hall φ]
  rw [huniv, Finset.prod_pair hdiff.symm]
  rfl

private lemma norm_nonneg_of_imag_quad (hdeg : finrank ℚ K = 2) (hdiscr : discr K < 0)
    (x : 𝓞 K) : 0 ≤ Algebra.norm ℤ x := by
  obtain ⟨ι, hdiff, hall⟩ := exists_nonreal_embedding K hdeg hdiscr
  have h := norm_eq_mul_conj K ι hdiff hall x
  have hns : ι x * conj (ι x) = (Complex.normSq (ι x) : ℂ) := by
    rw [Complex.mul_conj]
  rw [hns] at h
  have hre : ((Algebra.norm ℤ x : ℤ) : ℝ) = Complex.normSq (ι x) := by
    have := congr_arg Complex.re h
    simpa using this
  have h0 : (0 : ℝ) ≤ ((Algebra.norm ℤ x : ℤ) : ℝ) := by
    rw [hre]; exact Complex.normSq_nonneg _
  exact_mod_cast h0

/-- Existence of the discriminant element `θ ∈ 𝓞 K` with `θ^2 = discr K = -D` such that
every `α ∈ 𝓞 K` satisfies `2 α = t + v θ` and `4 N(α) = t^2 + D v^2` for some `t, v ∈ ℤ`. -/
private lemma exists_discr_element (hdeg : finrank ℚ K = 2) (hdiscr : discr K < 0) :
    ∃ θ : 𝓞 K, θ ^ 2 = (discr K : 𝓞 K) ∧
      ∀ α : 𝓞 K, ∃ t v : ℤ,
        2 * α = (t : 𝓞 K) + (v : 𝓞 K) * θ ∧
        4 * Algebra.norm ℤ α = t ^ 2 + (-discr K) * v ^ 2 := by
  classical
  obtain ⟨ι, hdiff, hall⟩ := exists_nonreal_embedding K hdeg hdiscr
  let emb : 𝓞 K →+* ℂ := ι.comp (algebraMap (𝓞 K) K)
  have hemb_inj : Function.Injective emb :=
    ι.injective.comp (IsFractionRing.injective (𝓞 K) K)
  let bar : 𝓞 K → 𝓞 K := fun x => (Algebra.trace ℤ (𝓞 K) x : 𝓞 K) - x
  have hbar_emb : ∀ x : 𝓞 K, emb (bar x) = conj (emb x) := by
    intro x
    have htr := trace_eq_add_conj K ι hdiff hall x
    have h1 : emb (bar x) = ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℂ) - emb x := by
      simp [emb, bar]
    rw [h1, htr]
    change ι x + conj (ι x) - ι x = conj (ι x)
    ring
  have hbar_one : bar 1 = 1 := hemb_inj (by rw [hbar_emb, map_one, map_one])
  have hbar_add : ∀ x y, bar (x + y) = bar x + bar y := fun x y =>
    hemb_inj (by simp [hbar_emb, map_add])
  have hbar_mul : ∀ x y, bar (x * y) = bar x * bar y := fun x y =>
    hemb_inj (by simp [hbar_emb, map_mul])
  have hbar_int : ∀ z : ℤ, bar (z : 𝓞 K) = (z : 𝓞 K) := fun z =>
    hemb_inj (by simp [hbar_emb, map_intCast])
  have hbar_self : ∀ x, x + bar x = (Algebra.trace ℤ (𝓞 K) x : 𝓞 K) := fun x => by
    dsimp [bar]; ring
  have hmul_bar : ∀ x, x * bar x = (Algebra.norm ℤ x : 𝓞 K) := fun x => by
    apply hemb_inj
    rw [map_mul, hbar_emb, map_intCast]
    exact (norm_eq_mul_conj K ι hdiff hall x).symm
  -- Reindex the integral basis of `𝓞 K` to `Fin 2`.
  have hfinrank : finrank ℤ (𝓞 K) = 2 := by
    rw [RingOfIntegers.rank, hdeg]
  have hcard_idx : Fintype.card (Fin (finrank ℚ K)) = 2 := by simp [hdeg]
  let b0 := RingOfIntegers.basis K
  let b : Basis (Fin 2) ℤ (𝓞 K) :=
    b0.reindex (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis b0, hfinrank]))
  let e0 : 𝓞 K := b 0
  let e1 : 𝓞 K := b 1
  let θ : 𝓞 K := e0 * bar e1 - bar e0 * e1
  have hθ_sq : θ ^ 2 = (discr K : 𝓞 K) := by
    have hdiscr_eq : discr K = Algebra.discr ℤ b := (discr_eq_discr K b).symm
    rw [hdiscr_eq, Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Int.cast_sub, Int.cast_mul]
    have h00 : (Algebra.trace ℤ (𝓞 K) (e0 * e0) : 𝓞 K) = e0 * e0 + bar e0 * bar e0 := by
      rw [← hbar_self (e0 * e0), hbar_mul]
    have h11 : (Algebra.trace ℤ (𝓞 K) (e1 * e1) : 𝓞 K) = e1 * e1 + bar e1 * bar e1 := by
      rw [← hbar_self (e1 * e1), hbar_mul]
    have h01 : (Algebra.trace ℤ (𝓞 K) (e0 * e1) : 𝓞 K) = e0 * e1 + bar e0 * bar e1 := by
      rw [← hbar_self (e0 * e1), hbar_mul]
    have h10 : (Algebra.trace ℤ (𝓞 K) (e1 * e0) : 𝓞 K) = e0 * e1 + bar e0 * bar e1 := by
      rw [mul_comm e1 e0, h01]
    change θ ^ 2 = (Algebra.trace ℤ (𝓞 K) (e0 * e0) : 𝓞 K) *
      (Algebra.trace ℤ (𝓞 K) (e1 * e1) : 𝓞 K) -
      (Algebra.trace ℤ (𝓞 K) (e0 * e1) : 𝓞 K) *
      (Algebra.trace ℤ (𝓞 K) (e1 * e0) : 𝓞 K)
    rw [h00, h11, h01, h10]
    dsimp [θ]
    ring
  have hbar_θ : bar θ = -θ := by
    dsimp [θ]
    apply hemb_inj
    simp [hbar_emb, map_sub, map_mul]
  -- Express `1` in the basis `b`.
  let c0 : ℤ := b.repr 1 0
  let c1 : ℤ := b.repr 1 1
  have hone : (1 : 𝓞 K) = (c0 : 𝓞 K) * e0 + (c1 : 𝓞 K) * e1 := by
    have hsum := (b.sum_repr 1).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [c0, c1, e0, e1, zsmul_eq_mul] using hsum
  have hone_bar : (1 : 𝓞 K) = (c0 : 𝓞 K) * bar e0 + (c1 : 𝓞 K) * bar e1 := by
    calc (1 : 𝓞 K) = bar 1 := hbar_one.symm
      _ = bar ((c0 : 𝓞 K) * e0 + (c1 : 𝓞 K) * e1) := by rw [← hone]
      _ = (c0 : 𝓞 K) * bar e0 + (c1 : 𝓞 K) * bar e1 := by
        rw [hbar_add, hbar_mul, hbar_mul, hbar_int, hbar_int]
  have he0_sub : e0 - bar e0 = (c1 : 𝓞 K) * θ := by
    calc e0 - bar e0
        = e0 * ((c0 : 𝓞 K) * bar e0 + (c1 : 𝓞 K) * bar e1) -
          bar e0 * ((c0 : 𝓞 K) * e0 + (c1 : 𝓞 K) * e1) := by
            rw [← hone_bar, ← hone, mul_one, mul_one]
      _ = (c1 : 𝓞 K) * θ := by dsimp [θ]; ring
  have he1_sub : e1 - bar e1 = -(c0 : 𝓞 K) * θ := by
    calc e1 - bar e1
        = e1 * ((c0 : 𝓞 K) * bar e0 + (c1 : 𝓞 K) * bar e1) -
          bar e1 * ((c0 : 𝓞 K) * e0 + (c1 : 𝓞 K) * e1) := by
            rw [← hone_bar, ← hone, mul_one, mul_one]
      _ = -(c0 : 𝓞 K) * θ := by dsimp [θ]; ring
  refine ⟨θ, hθ_sq, fun α => ?_⟩
  let a0 : ℤ := b.repr α 0
  let a1 : ℤ := b.repr α 1
  have hα : α = (a0 : 𝓞 K) * e0 + (a1 : 𝓞 K) * e1 := by
    have hsum := (b.sum_repr α).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [a0, a1, e0, e1, zsmul_eq_mul] using hsum
  have hα_bar : bar α = (a0 : 𝓞 K) * bar e0 + (a1 : 𝓞 K) * bar e1 := by
    rw [hα, hbar_add, hbar_mul, hbar_mul, hbar_int, hbar_int]
  let t : ℤ := Algebra.trace ℤ (𝓞 K) α
  let v : ℤ := a0 * c1 - a1 * c0
  have h2α : 2 * α = (t : 𝓞 K) + (v : 𝓞 K) * θ := by
    have hsub : α - bar α = (v : 𝓞 K) * θ := by
      calc α - bar α
          = (a0 : 𝓞 K) * (e0 - bar e0) + (a1 : 𝓞 K) * (e1 - bar e1) := by
            rw [hα_bar, hα]; ring
        _ = (a0 : 𝓞 K) * ((c1 : 𝓞 K) * θ) + (a1 : 𝓞 K) * (-(c0 : 𝓞 K) * θ) := by
            rw [he0_sub, he1_sub]
        _ = (v : 𝓞 K) * θ := by dsimp [v]; push_cast; ring
    have hadd : α + bar α = (t : 𝓞 K) := hbar_self α
    linear_combination hadd + hsub
  have h2α_bar : 2 * bar α = (t : 𝓞 K) - (v : 𝓞 K) * θ := by
    have := congr_arg bar h2α
    rw [hbar_mul, show bar (2 : 𝓞 K) = 2 from by exact_mod_cast hbar_int 2,
      hbar_add, hbar_int, hbar_mul, hbar_int, hbar_θ] at this
    linear_combination this
  have hnorm_eq : (4 * Algebra.norm ℤ α : 𝓞 K) =
      ((t ^ 2 + (-discr K) * v ^ 2 : ℤ) : 𝓞 K) := by
    calc (4 * Algebra.norm ℤ α : 𝓞 K)
        = (2 * α) * (2 * bar α) := by
          rw [show (2 * α) * (2 * bar α) = 4 * (α * bar α) by ring, hmul_bar]
      _ = ((t : 𝓞 K) + (v : 𝓞 K) * θ) * ((t : 𝓞 K) - (v : 𝓞 K) * θ) := by
          rw [h2α, h2α_bar]
      _ = (t : 𝓞 K) ^ 2 - (v : 𝓞 K) ^ 2 * θ ^ 2 := by ring
      _ = (t : 𝓞 K) ^ 2 - (v : 𝓞 K) ^ 2 * (discr K : 𝓞 K) := by rw [hθ_sq]
      _ = ((t ^ 2 + (-discr K) * v ^ 2 : ℤ) : 𝓞 K) := by push_cast; ring
  have hnorm_int : 4 * Algebra.norm ℤ α = t ^ 2 + (-discr K) * v ^ 2 := by
    apply Int.cast_injective (α := 𝓞 K)
    simpa [Int.cast_mul] using hnorm_eq
  exact ⟨t, v, h2α, hnorm_int⟩

private lemma absNorm_span_int (hdeg : finrank ℚ K = 2) (m : ℤ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) = m.natAbs ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hnm : Algebra.norm ℤ (m : 𝓞 K) = m ^ 2 := by
    have hfr : finrank ℤ (𝓞 K) = 2 := by rw [RingOfIntegers.rank, hdeg]
    simpa [hfr] using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K) m
  rw [hnm, Int.natAbs_pow]

/-- Every ideal class contains a primitive nonzero integral ideal satisfying Minkowski's bound. -/
private lemma exists_primitive_ideal_in_class (hdeg : finrank ℚ K = 2) (hdiscr : discr K < 0)
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (2 / Real.pi) * Real.sqrt ((-discr K).toNat) ∧
      ∀ p : ℕ, Nat.Prime p → ¬ (Ideal.span {(p : 𝓞 K)} ∣ (I : Ideal (𝓞 K))) := by
  classical
  have hmink : ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (2 / Real.pi) * Real.sqrt ((-discr K).toNat) := by
    obtain ⟨I, hI_cl, hI_le⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    refine ⟨I, hI_cl, ?_⟩
    have hc := nrComplexPlaces_eq_one K hdeg hdiscr
    have hD : |((discr K : ℤ) : ℝ)| = ((-discr K).toNat : ℝ) := by
      have hneg : (discr K : ℝ) < 0 := Int.cast_lt_zero.mpr hdiscr
      rw [abs_of_neg hneg]
      have hpos : (0 : ℤ) ≤ -discr K := by omega
      have hto : ((-discr K).toNat : ℤ) = -discr K := Int.toNat_of_nonneg hpos
      exact_mod_cast hto.symm
    rw [hc, hdeg, pow_one, hD] at hI_le
    have hsimp : (4 / Real.pi) * ((Nat.factorial 2 : ℝ) / (2 : ℝ) ^ 2 * Real.sqrt ((-discr K).toNat)) =
        (2 / Real.pi) * Real.sqrt ((-discr K).toNat) := by
      norm_num [Nat.factorial]
      ring
    linarith
  have hex : ∃ n : ℕ, ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) = n := by
    obtain ⟨I, hI_cl, _⟩ := hmink
    exact ⟨Ideal.absNorm (I : Ideal (𝓞 K)), I, hI_cl, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨I, hI_cl, hI_nm⟩ := Nat.find_spec hex
  have hI_min : ∀ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C →
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ Ideal.absNorm (J : Ideal (𝓞 K)) := by
    intro J hJ_cl
    rw [hI_nm]
    exact Nat.find_min' hex ⟨J, hJ_cl, rfl⟩
  refine ⟨I, hI_cl, ?_, ?_⟩
  · obtain ⟨J, hJ_cl, hJ_le⟩ := hmink
    exact (Nat.cast_le.mpr (hI_min J hJ_cl)).trans hJ_le
  · intro p hp hdvd
    obtain ⟨J₀, hIJ⟩ := hdvd
    have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
    have hJ0 : J₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hIJ
      exact hI0 hIJ
    let J : (Ideal (𝓞 K))⁰ := ⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ0⟩
    have hp0 : (p : 𝓞 K) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    let P : (Ideal (𝓞 K))⁰ :=
      ⟨Ideal.span {(p : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero (by simp [hp0])⟩
    have hclJ : ClassGroup.mk0 J = C := by
      have hmul : I = P * J := Subtype.ext hIJ
      have hmk := congr_arg ClassGroup.mk0 hmul
      rw [map_mul, hI_cl] at hmk
      have hP1 : ClassGroup.mk0 P = 1 :=
        (ClassGroup.mk0_eq_one_iff (I := Ideal.span {(p : 𝓞 K)}) P.2).mpr ⟨⟨(p : 𝓞 K), rfl⟩⟩
      rw [hP1, one_mul] at hmk
      exact hmk.symm
    have hnm_eq : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ 2 * Ideal.absNorm J₀ := by
      rw [hIJ, map_mul]
      have hpn := absNorm_span_int K hdeg (p : ℤ)
      simpa using congr_arg (· * Ideal.absNorm J₀) hpn
    have hle := hI_min J hclJ
    change Ideal.absNorm (I : Ideal (𝓞 K)) ≤ Ideal.absNorm J₀ at hle
    rw [hnm_eq] at hle
    have hJpos : 0 < Ideal.absNorm J₀ := Ideal.absNorm_pos_of_nonZeroDivisors J
    have hp2 : 2 ≤ p := hp.two_le
    have hp4 : 4 ≤ p ^ 2 := by nlinarith
    nlinarith

/-- In a quadratic number field, if `(p) ∣ (m) = I^3` for a prime `p ∣ m`, then `(p) ∣ I`. -/
private lemma span_prime_dvd_of_pow_three_eq_span_int (hdeg : finrank ℚ K = 2)
    (I : (Ideal (𝓞 K))⁰) (m : ℤ) (hm : (I : Ideal (𝓞 K)) ^ 3 = Ideal.span {(m : 𝓞 K)})
    (p : ℕ) (hp : Nat.Prime p) (hpm : p ∣ m.natAbs) :
    Ideal.span {(p : 𝓞 K)} ∣ (I : Ideal (𝓞 K)) := by
  classical
  have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, Ideal.span_singleton_zero] at hm
    exact pow_ne_zero 3 hI0 hm
  have hp0 : Ideal.span {(p : 𝓞 K)} ≠ 0 := by
    simp [show (p : 𝓞 K) ≠ 0 from by exact_mod_cast hp.ne_zero]
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hp0 hI0]
  rw [Multiset.le_iff_count]
  intro P
  by_cases hPmem : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})
  · have hPprime : Prime P :=
      UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
    have hPdvd_p : P ∣ Ideal.span {(p : 𝓞 K)} :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem
    -- Bound the multiplicity `e` of `P` in `(p)` by 2 using `absNorm`.
    set e := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)}))
    have he_pos : 1 ≤ e := Multiset.count_pos.mpr hPmem
    have he_dvd : P ^ e ∣ Ideal.span {(p : 𝓞 K)} := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero e hPprime.ne_zero) hp0]
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible]
      have hnormP : normalize P = P :=
        UniqueFactorizationMonoid.normalize_normalized_factor P hPmem
      rw [hnormP, Multiset.le_iff_count]
      intro Q
      by_cases hQP : Q = P
      · subst hQP; simp [e]
      · simp [hQP]
    have hnormP_dvd : Ideal.absNorm P ∣ p ^ 2 := by
      have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hPdvd_p)
      have hpn : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
        simpa using absNorm_span_int K hdeg (p : ℤ)
      rwa [hpn] at h1
    have hnormP_ne1 : Ideal.absNorm P ≠ 1 := by
      intro h1
      have htop : P = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
      exact hPprime.not_isUnit (by rw [htop, ← Ideal.one_eq_top]; exact isUnit_one)
    have hp_dvd_normP : p ∣ Ideal.absNorm P := by
      rcases (Nat.dvd_prime_pow hp).mp hnormP_dvd with ⟨j, _, hj⟩
      have hjpos : 1 ≤ j := by
        by_contra hj0
        have : j = 0 := by omega
        rw [this, pow_zero] at hj
        exact hnormP_ne1 hj
      rw [hj]
      exact dvd_pow_self p (by omega)
    have hp_le_normP : p ≤ Ideal.absNorm P :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors
        ⟨P, mem_nonZeroDivisors_of_ne_zero hPprime.ne_zero⟩)) hp_dvd_normP
    have he_le2 : e ≤ 2 := by
      have hpe : (Ideal.absNorm P) ^ e ∣ p ^ 2 := by
        have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd he_dvd)
        rw [map_pow] at h1
        have hpn : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
          simpa using absNorm_span_int K hdeg (p : ℤ)
        rwa [hpn] at h1
      have hle : p ^ e ≤ p ^ 2 :=
        (Nat.pow_le_pow_left hp_le_normP e).trans (Nat.le_of_dvd (pow_pos hp.pos 2) hpe)
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    -- Compare counts in `I^3 = (m)`.
    have hcount_I3 :
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 K)})) =
          3 * Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))) := by
      rw [← hm, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    by_cases he1 : e = 1
    · have hp_dvd_m : Ideal.span {(p : 𝓞 K)} ∣ Ideal.span {(m : 𝓞 K)} := by
        obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr hpm
        refine ⟨Ideal.span {(q : 𝓞 K)}, ?_⟩
        rw [Ideal.span_singleton_mul_span_singleton]
        have hmq : (m : 𝓞 K) = (p : 𝓞 K) * (q : 𝓞 K) := by exact_mod_cast hq
        rw [hmq]
      have hm_ne0 : Ideal.span {(m : 𝓞 K)} ≠ 0 := by
        simp [show (m : 𝓞 K) ≠ 0 from by exact_mod_cast hm0]
      have hle_m := Multiset.le_iff_count.mp
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hp0 hm_ne0).mp hp_dvd_m) P
      rw [hcount_I3] at hle_m
      omega
    · have he2 : e = 2 := by omega
      -- Decompose `m.natAbs = p ^ k * r` with `k ≥ 1` and `¬ p ∣ r`.
      let k := m.natAbs.factorization p
      let r := m.natAbs / p ^ k
      have hk_pos : 1 ≤ k := by
        have : p ∈ m.natAbs.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, Int.natAbs_ne_zero.mpr hm0⟩
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
      have hmr : p ^ k * r = m.natAbs :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m.natAbs p)
      have hpr_ndvd : ¬ p ∣ r := by
        have h := Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.mpr hm0)
        simpa [r, k] using h
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmr
        exact Int.natAbs_ne_zero.mpr hm0 hmr.symm
      have hspan_m : Ideal.span {(m : 𝓞 K)} =
          (Ideal.span {(p : 𝓞 K)}) ^ k * Ideal.span {(r : 𝓞 K)} := by
        have hspan_abs : Ideal.span {(m : 𝓞 K)} = Ideal.span {((m.natAbs : ℕ) : 𝓞 K)} := by
          rcases Int.natAbs_eq m with h | h
          · conv_lhs => rw [h]
            simp
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Ideal.span_singleton_neg]
        rw [hspan_abs, ← hmr, Nat.cast_mul, Nat.cast_pow,
          ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
      have hP_ndvd_r : ¬ P ∣ Ideal.span {(r : 𝓞 K)} := by
        intro hd
        have hcop : IsCoprime (p : ℤ) (r : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by
            simpa using hp.coprime_iff_not_dvd.mpr hpr_ndvd)
        obtain ⟨u, v, huv⟩ := hcop
        have h1P : (1 : 𝓞 K) ∈ P := by
          have hpP : (p : 𝓞 K) ∈ P := Ideal.le_of_dvd hPdvd_p (Ideal.subset_span rfl)
          have hrP : (r : 𝓞 K) ∈ P := Ideal.le_of_dvd hd (Ideal.subset_span rfl)
          have h1eq : (1 : 𝓞 K) = (u : 𝓞 K) * (p : 𝓞 K) + (v : 𝓞 K) * (r : 𝓞 K) := by
            exact_mod_cast huv.symm
          rw [h1eq]
          exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hrP)
        exact hPprime.not_isUnit (by
          rw [Ideal.eq_top_of_isUnit_mem P h1P isUnit_one, ← Ideal.one_eq_top]; exact isUnit_one)
      have hcount_r :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(r : 𝓞 K)})) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        exact hP_ndvd_r (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
      have hspan_r0 : Ideal.span {(r : 𝓞 K)} ≠ 0 := by
        simp [show (r : 𝓞 K) ≠ 0 from by exact_mod_cast hr0]
      have hcount_m :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 K)})) =
            k * e := by
        rw [hspan_m, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k hp0) hspan_r0,
          Multiset.count_add, hcount_r, add_zero,
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
      rw [hcount_I3, he2] at hcount_m
      omega
  · simp [Multiset.count_eq_zero.mpr hPmem]

private lemma ideal_pow_three_inj {I J : (Ideal (𝓞 K))⁰}
    (h : (I : Ideal (𝓞 K)) ^ 3 = (J : Ideal (𝓞 K)) ^ 3) : I = J := by
  classical
  have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
  have hJ0 : (J : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero J
  have hnf : UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K)) =
      UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 K)) := by
    have hpow := congr_arg UniqueFactorizationMonoid.normalizedFactors h
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow] at hpow
    ext P
    have hc := congr_arg (Multiset.count P) hpow
    simp only [Multiset.count_nsmul] at hc
    omega
  apply Subtype.ext
  have hIeq := Ideal.prod_normalizedFactors_eq_self hI0
  have hJeq := Ideal.prod_normalizedFactors_eq_self hJ0
  rw [← hIeq, ← hJeq, hnf]

private lemma mordellBoxPoints_finite (k : ℤ) (Bx By : ℝ) :
    (OMA.S_mo_468422.mordellBoxPoints k Bx By).Finite := by
  let nx : ℤ := ⌈|Bx|⌉
  let ny : ℤ := ⌈|By|⌉
  have hsub : OMA.S_mo_468422.mordellBoxPoints k Bx By ⊆
      (((Finset.Icc (-nx) nx) ×ˢ (Finset.Icc (-ny) ny) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨_, hx, hy⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    have hx1 : |(x : ℝ)| ≤ (nx : ℝ) :=
      hx.trans ((le_abs_self Bx).trans (Int.le_ceil |Bx|))
    have hy1 : |(y : ℝ)| ≤ (ny : ℝ) :=
      hy.trans ((le_abs_self By).trans (Int.le_ceil |By|))
    have hx2 : -(nx : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (nx : ℝ) := abs_le.mp hx1
    have hy2 : -(ny : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (ny : ℝ) := abs_le.mp hy1
    exact ⟨⟨by exact_mod_cast hx2.1, by exact_mod_cast hx2.2⟩,
      ⟨by exact_mod_cast hy2.1, by exact_mod_cast hy2.2⟩⟩
  exact (Finset.finite_toSet _).subset hsub

private theorem main_proof (hdeg : finrank ℚ K = 2) (hdiscr : discr K < 0) :
    let D : ℕ := (-discr K).toNat
    OMA.S_mo_468422.h3 K ≤ 1 + ∑ δ ∈ Finset.Icc 1 ⌊5 * (D : ℝ) ^ (1 / 4 : ℝ)⌋₊,
      (OMA.S_mo_468422.mordellBoxPoints (-(D : ℤ) * (δ : ℤ) ^ 2)
        (3 * Real.sqrt D) (5 * (D : ℝ) ^ (3 / 4 : ℝ))).ncard := by
  classical
  intro D
  have hD_int : (D : ℤ) = -discr K := Int.toNat_of_nonneg (by omega)
  have hD_pos : 0 < D := by omega
  have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  obtain ⟨θ, hθ_sq, hθ_rep⟩ := exists_discr_element K hdeg hdiscr
  -- Define the target set of triples `(δ, (X, Y))`.
  let Δmax : ℕ := ⌊5 * (D : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let Bx : ℝ := 3 * Real.sqrt D
  let By : ℝ := 5 * (D : ℝ) ^ (3 / 4 : ℝ)
  let B (δ : ℕ) : Set (ℤ × ℤ) :=
    OMA.S_mo_468422.mordellBoxPoints (-(D : ℤ) * (δ : ℤ) ^ 2) Bx By
  let S : Set (ℕ × (ℤ × ℤ)) :=
    ⋃ δ ∈ (Finset.Icc 1 Δmax : Set ℕ), (fun p => (δ, p)) '' B δ
  have hS_fin : S.Finite :=
    (Finset.finite_toSet _).biUnion fun δ _ => (mordellBoxPoints_finite _ _ _).image _
  -- Bound the cardinality of `S` by the sum of `ncard (B δ)`.
  have hS_card : S.ncard ≤ ∑ δ ∈ Finset.Icc 1 Δmax, (B δ).ncard := by
    have hstep : ∀ s : Finset ℕ,
        (⋃ δ ∈ (s : Set ℕ), (fun p : ℤ × ℤ => (δ, p)) '' B δ).ncard ≤
          ∑ δ ∈ s, (B δ).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        have hfin1 : ((fun p : ℤ × ℤ => (a, p)) '' B a).Finite :=
          (mordellBoxPoints_finite _ _ _).image _
        have hfin2 : (⋃ δ ∈ (s : Set ℕ), (fun p : ℤ × ℤ => (δ, p)) '' B δ).Finite :=
          (Finset.finite_toSet _).biUnion fun δ _ => (mordellBoxPoints_finite _ _ _).image _
        calc ((fun p : ℤ × ℤ => (a, p)) '' B a ∪
                ⋃ δ ∈ (s : Set ℕ), (fun p : ℤ × ℤ => (δ, p)) '' B δ).ncard
            ≤ ((fun p : ℤ × ℤ => (a, p)) '' B a).ncard +
                (⋃ δ ∈ (s : Set ℕ), (fun p : ℤ × ℤ => (δ, p)) '' B δ).ncard :=
              Set.ncard_union_le _ _
          _ ≤ (B a).ncard + ∑ δ ∈ s, (B δ).ncard := by
              have himg : ((fun p : ℤ × ℤ => (a, p)) '' B a).ncard ≤ (B a).ncard :=
                Set.ncard_image_le (mordellBoxPoints_finite _ _ _)
              omega
    exact hstep (Finset.Icc 1 Δmax)
  -- For each nontrivial 3-torsion class `C`, construct its data `(I, α, t, v)` with `v > 0`.
  have hex_data : ∀ C : {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1},
      ∃ (I : (Ideal (𝓞 K))⁰) (α : 𝓞 K) (t v : ℤ),
        ClassGroup.mk0 I = C.1 ∧
        (I : Ideal (𝓞 K)) ^ 3 = Ideal.span {α} ∧
        2 * α = (t : 𝓞 K) + (v : 𝓞 K) * θ ∧
        0 < v ∧
        4 * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ) ^ 3 = t ^ 2 + (D : ℤ) * v ^ 2 ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (2 / Real.pi) * Real.sqrt D := by
    rintro ⟨C, hC3, hCne1⟩
    obtain ⟨I, hI_cl, hI_mink, hI_prim⟩ := exists_primitive_ideal_in_class K hdeg hdiscr C
    have hI3_cl : ClassGroup.mk0 (I ^ 3) = 1 := by
      rw [map_pow, hI_cl, hC3]
    have hI3_princ : ((I ^ 3 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).IsPrincipal :=
      (ClassGroup.mk0_eq_one_iff (I := ((I ^ 3 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) (I ^ 3).2).mp hI3_cl
    obtain ⟨α₀, hα₀⟩ := hI3_princ
    have hI3_span : (I : Ideal (𝓞 K)) ^ 3 = Ideal.span {α₀} := by
      simpa using hα₀
    obtain ⟨t₀, v₀, h2α₀, hnm₀⟩ := hθ_rep α₀
    have hnorm_eq : Algebra.norm ℤ α₀ = (Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ) ^ 3 := by
      have hnn : 0 ≤ Algebra.norm ℤ α₀ := norm_nonneg_of_imag_quad K hdeg hdiscr α₀
      have hnat : (Algebra.norm ℤ α₀).natAbs = Ideal.absNorm (I : Ideal (𝓞 K)) ^ 3 := by
        rw [← Ideal.absNorm_span_singleton, ← hI3_span, map_pow]
      rw [← Int.natAbs_of_nonneg hnn, hnat]
      push_cast
      rfl
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      rw [hv0, Int.cast_zero, zero_mul, add_zero] at h2α₀
      rw [hv0, zero_pow two_ne_zero, mul_zero, add_zero] at hnm₀
      have ht_even : 2 ∣ t₀ := by
        have h2sq : (2 : ℤ) ∣ t₀ ^ 2 := ⟨2 * Algebra.norm ℤ α₀, by linarith⟩
        exact Int.prime_two.dvd_or_dvd (by simpa [sq] using h2sq) |>.elim id id
      obtain ⟨m, rfl⟩ := ht_even
      have hα_m : α₀ = (m : 𝓞 K) := by
        have h2 : (2 : 𝓞 K) * α₀ = (2 : 𝓞 K) * (m : 𝓞 K) := by
          simpa [Int.cast_mul] using h2α₀
        exact mul_left_cancel₀ (by norm_num : (2 : 𝓞 K) ≠ 0) h2
      rw [hα_m] at hI3_span
      have hI_gt1 : 1 < Ideal.absNorm (I : Ideal (𝓞 K)) := by
        have hpos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) := Ideal.absNorm_pos_of_nonZeroDivisors I
        have hne1 : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 1 := by
          intro h1
          have htop : (I : Ideal (𝓞 K)) = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
          have hI1 : I = 1 := Subtype.ext (htop.trans Ideal.one_eq_top.symm)
          apply hCne1
          rw [← hI_cl, hI1, map_one]
        omega
      have hm_gt1 : 1 < m.natAbs := by
        have hnm_m : m.natAbs ^ 2 = Ideal.absNorm (I : Ideal (𝓞 K)) ^ 3 := by
          rw [← absNorm_span_int K hdeg m, ← hI3_span, map_pow]
        have h2 : 2 ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := hI_gt1
        have h8 : 8 ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ^ 3 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ^ 3 := Nat.pow_le_pow_left h2 3
        by_contra hle
        have h1 : m.natAbs ≤ 1 := by omega
        have hsq : m.natAbs ^ 2 ≤ 1 :=
          (Nat.pow_le_pow_left h1 2).trans_eq (one_pow 2)
        omega
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m.natAbs ≠ 1)
      exact hI_prim p hp (span_prime_dvd_of_pow_three_eq_span_int K hdeg I m hI3_span p hp hpm)
    -- Choose sign so `v > 0`.
    by_cases hvpos : 0 < v₀
    · exact ⟨I, α₀, t₀, v₀, hI_cl, hI3_span, h2α₀, hvpos,
        by rw [← hnorm_eq, hnm₀, hD_int], hI_mink⟩
    · have hvneg : 0 < -v₀ := by omega
      refine ⟨I, -α₀, -t₀, -v₀, hI_cl, ?_, ?_, hvneg, ?_, hI_mink⟩
      · rw [Ideal.span_singleton_neg]; exact hI3_span
      · push_cast; linear_combination -h2α₀
      · rw [← hnorm_eq, hnm₀, hD_int]; ring
  -- Define the map `f` from nontrivial 3-torsion classes into `S`.
  choose I_of α_of t_of v_of hI_cl hI3_span h2α hv_pos hdioph hmink using hex_data
  let f : {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1} → ℕ × (ℤ × ℤ) :=
    fun C => (4 * (v_of C).toNat, (4 * (Ideal.absNorm (I_of C : Ideal (𝓞 K)) : ℤ), 4 * t_of C))
  have hf_mem : ∀ C, f C ∈ S := by
    intro C
    let a : ℕ := Ideal.absNorm (I_of C : Ideal (𝓞 K))
    let t : ℤ := t_of C
    let v : ℤ := v_of C
    let δ : ℕ := 4 * v.toNat
    let X : ℤ := 4 * (a : ℤ)
    let Y : ℤ := 4 * t
    have hv_toNat : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (hv_pos C).le
    have hδ_int : (δ : ℤ) = 4 * v := by
      dsimp [δ]; push_cast; rw [hv_toNat]
    have hcurve : Y ^ 2 = X ^ 3 + (-(D : ℤ) * (δ : ℤ) ^ 2) := by
      have hd := hdioph C
      dsimp [Y, X]; rw [hδ_int]; linarith
    have ha_le : (a : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt D := by
      have h1 := hmink C
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h2pi : (2 : ℝ) / Real.pi ≤ 2 / 3 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
      exact h1.trans (mul_le_mul_of_nonneg_right h2pi (Real.sqrt_nonneg _))
    have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := by dsimp [X]; positivity
    have hX_bound : |(X : ℝ)| ≤ Bx := by
      rw [abs_of_nonneg hX_nonneg]
      dsimp [X, Bx]
      push_cast
      linarith [Real.sqrt_nonneg (D : ℝ)]
    -- `X^3 = 64 a^3 ≤ 64 * (8/27) * D^(3/2) ≤ 25 * D^(3/2)`.
    have hD32 : (Real.sqrt D) ^ 3 = ((D : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((D : ℝ) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hD_rpos.le,
        ← Real.rpow_natCast ((D : ℝ) ^ (3 / 4 : ℝ)),
        ← Real.rpow_mul hD_rpos.le]
      norm_num
    have hX3_le : (X : ℝ) ^ 3 ≤ 25 * (Real.sqrt D) ^ 3 := by
      have hX_le : (X : ℝ) ≤ (8 / 3 : ℝ) * Real.sqrt D := by
        dsimp [X]; push_cast; linarith
      have hpow := pow_le_pow_left₀ hX_nonneg hX_le 3
      calc (X : ℝ) ^ 3 ≤ ((8 / 3 : ℝ) * Real.sqrt D) ^ 3 := hpow
        _ = (512 / 27 : ℝ) * (Real.sqrt D) ^ 3 := by ring
        _ ≤ 25 * (Real.sqrt D) ^ 3 := by
          have hnn : 0 ≤ (Real.sqrt D) ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
          nlinarith
    have hY_bound : |(Y : ℝ)| ≤ By := by
      have hY2 : (Y : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := by
        have hcr : (Y : ℝ) ^ 2 = (X : ℝ) ^ 3 - (D : ℝ) * (δ : ℝ) ^ 2 := by
          exact_mod_cast (show Y ^ 2 = X ^ 3 - (D : ℤ) * (δ : ℤ) ^ 2 by linarith)
        have hnn : (0 : ℝ) ≤ (D : ℝ) * (δ : ℝ) ^ 2 := by positivity
        linarith
      have hY2_le : (Y : ℝ) ^ 2 ≤ By ^ 2 := by
        calc (Y : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := hY2
          _ ≤ 25 * (Real.sqrt D) ^ 3 := hX3_le
          _ = 25 * ((D : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by rw [hD32]
          _ = By ^ 2 := by dsimp [By]; ring
      have hBy_nn : 0 ≤ By := by dsimp [By]; positivity
      exact abs_le_of_sq_le_sq hY2_le hBy_nn
    have hδ_pos : 1 ≤ δ := by
      have hvp := hv_pos C
      have hv1 : 1 ≤ v.toNat := by dsimp [v]; omega
      dsimp [δ]; omega
    have hδ_le : δ ≤ Δmax := by
      have hDδ2 : (D : ℝ) * (δ : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := by
        have hcr : (Y : ℝ) ^ 2 = (X : ℝ) ^ 3 - (D : ℝ) * (δ : ℝ) ^ 2 := by
          exact_mod_cast (show Y ^ 2 = X ^ 3 - (D : ℤ) * (δ : ℤ) ^ 2 by linarith)
        nlinarith [sq_nonneg (Y : ℝ)]
      have hDsqrt : (Real.sqrt D) ^ 3 = (D : ℝ) * Real.sqrt D := by
        rw [pow_succ, Real.sq_sqrt hD_rpos.le]
      have hδ2_le : (δ : ℝ) ^ 2 ≤ 25 * Real.sqrt D := by
        have h1 : (D : ℝ) * (δ : ℝ) ^ 2 ≤ (D : ℝ) * (25 * Real.sqrt D) := by
          calc (D : ℝ) * (δ : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := hDδ2
            _ ≤ 25 * (Real.sqrt D) ^ 3 := hX3_le
            _ = (D : ℝ) * (25 * Real.sqrt D) := by rw [hDsqrt]; ring
        exact le_of_mul_le_mul_left h1 hD_rpos
      have hδ_real : (δ : ℝ) ≤ 5 * (D : ℝ) ^ (1 / 4 : ℝ) := by
        have h5sq : (5 * (D : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 25 * Real.sqrt D := by
          rw [mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ (1 / 4 : ℝ)),
            ← Real.rpow_mul hD_rpos.le, Real.sqrt_eq_rpow]
          norm_num
        have hsq : (δ : ℝ) ^ 2 ≤ (5 * (D : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          rw [h5sq]; exact hδ2_le
        have hnn : 0 ≤ 5 * (D : ℝ) ^ (1 / 4 : ℝ) := by positivity
        exact le_of_sq_le_sq hsq hnn
      exact Nat.le_floor hδ_real
    refine Set.mem_biUnion (show δ ∈ (Finset.Icc 1 Δmax : Set ℕ) by
      simp [hδ_pos, hδ_le]) ?_
    exact ⟨(X, Y), ⟨hcurve, hX_bound, hY_bound⟩, rfl⟩
  have hf_inj : Function.Injective f := by
    intro C₁ C₂ hfeq
    have hδeq : 4 * (v_of C₁).toNat = 4 * (v_of C₂).toNat := congr_arg Prod.fst hfeq
    have hYeq : 4 * t_of C₁ = 4 * t_of C₂ := congr_arg (fun p => p.2.2) hfeq
    have hv_eq : v_of C₁ = v_of C₂ := by
      have h1 : (v_of C₁).toNat = (v_of C₂).toNat := by omega
      have hp1 := hv_pos C₁
      have hp2 := hv_pos C₂
      omega
    have ht_eq : t_of C₁ = t_of C₂ := by omega
    have hα_eq : α_of C₁ = α_of C₂ := by
      have h2 : (2 : 𝓞 K) * α_of C₁ = (2 : 𝓞 K) * α_of C₂ := by
        rw [h2α C₁, h2α C₂, ht_eq, hv_eq]
      exact mul_left_cancel₀ (by norm_num : (2 : 𝓞 K) ≠ 0) h2
    have hI3_eq : (I_of C₁ : Ideal (𝓞 K)) ^ 3 = (I_of C₂ : Ideal (𝓞 K)) ^ 3 := by
      rw [hI3_span C₁, hI3_span C₂, hα_eq]
    have hI_eq : I_of C₁ = I_of C₂ := ideal_pow_three_inj K hI3_eq
    apply Subtype.ext
    rw [← hI_cl C₁, ← hI_cl C₂, hI_eq]
  -- Convert the injection into the cardinality bound on `h3 K`.
  have hcard_ne1 : Nat.card {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1} ≤ S.ncard := by
    have : Finite S := hS_fin.to_subtype
    let g : {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1} → S := fun C => ⟨f C, hf_mem C⟩
    have hg_inj : Function.Injective g := fun C₁ C₂ h => hf_inj (congr_arg Subtype.val h)
    have hle : Nat.card {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1} ≤ Nat.card S :=
      Nat.card_le_card_of_injective g hg_inj
    simpa [Set.ncard_def, Nat.card_coe_set_eq] using hle
  have hsplit : OMA.S_mo_468422.h3 K ≤
      1 + Nat.card {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1} := by
    dsimp [OMA.S_mo_468422.h3]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let e : {c : ClassGroup (𝓞 K) // c ^ 3 = 1} ≃
        Unit ⊕ {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1} :=
      { toFun := fun c =>
          if h : c.1 = 1 then Sum.inl () else Sum.inr ⟨c.1, c.2, h⟩
        invFun := fun s =>
          match s with
          | Sum.inl () => ⟨1, one_pow 3⟩
          | Sum.inr c => ⟨c.1, c.2.1⟩
        left_inv := fun c => by
          by_cases h : c.1 = 1
          · simp [h, Subtype.ext_iff]
          · simp [h]
        right_inv := fun s => by
          cases s with
          | inl u => cases u; simp
          | inr c => simp [c.2.2] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit]
  dsimp [Δmax, Bx, By, B] at hS_card
  omega

end ImaginaryQuadratic

end MO468422Proof

theorem OMA.solution : type_of% @OMA.S_mo_468422.main := by
  intro K _ _ hdeg hdiscr
  exact MO468422Proof.main_proof K hdeg hdiscr

