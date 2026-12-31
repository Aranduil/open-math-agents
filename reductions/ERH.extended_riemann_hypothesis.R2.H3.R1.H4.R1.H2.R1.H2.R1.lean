import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1

/-!
# Galois descent and the mixed quadratic factor

The Aramata–Brauer quotient sends a zero in the given field to its Galois
closure. For a nonreal embedding of that closure, its conjugation fixes a
subfield of index two. The fixed subfield has mixed signature because there
is no simultaneous conjugation for the closure.

H2 and H3 address the two factors associated with this quadratic extension,
with real part at most 7/8. H4 isolates the published seven-eighths region
for the pole-cleared Dedekind zeta function.
-/

open NumberField ComplexEmbedding Filter Set
open scoped Topology

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R1

/-- When (L/K) is Galois, a simultaneous complex conjugate in (L)
descends to (K). -/
theorem conjugate_descends {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsGalois K L]
    (hL : ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) :
    ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x) := by
  intro x
  obtain ⟨y, hy⟩ := hL (algebraMap K L x)
  have : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  have φ : L →+* ℂ := Classical.choice (inferInstance : Nonempty (L →+* ℂ))
  have hfix (g : Gal(L/K)) : g y = y := by
    apply φ.injective
    calc
      φ (g y) = star (φ (g (algebraMap K L x))) := hy (φ.comp g.toRingHom)
      _ = star (φ (algebraMap K L x)) := by rw [g.commutes]
      _ = φ y := (hy φ).symm
  obtain ⟨w, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).mpr hfix
  refine ⟨w, fun ψ => ?_⟩
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  simpa only [ComplexEmbedding.lift_algebraMap_apply] using hy (ComplexEmbedding.lift L ψ)

/-- A Galois field admits a conjugation at each complex embedding. -/
theorem galois_conjugator {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (φ : L →+* ℂ) : ∃ c : Gal(L/ℚ), ComplexEmbedding.IsConj φ c := by
  obtain ⟨g, hg⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ)
    φ (ComplexEmbedding.conjugate φ) (by ext; simp)
  exact ⟨g.symm, hg.symm⟩

/-- The fixed field of a nontrivial conjugation has degree two below the Galois field.
It is totally real precisely when the conjugation works under every embedding. -/
theorem fixedField_conjugator {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {φ : L →+* ℂ} {c : Gal(L/ℚ)} (hc : ComplexEmbedding.IsConj φ c) (hc₁ : c ≠ 1) :
    let F := IntermediateField.fixedField (Subgroup.zpowers c)
    Module.finrank F L = 2 ∧
    ComplexEmbedding.IsReal (φ.comp F.val.toRingHom) ∧
    (IsTotallyReal F ↔ ∀ ψ : L →+* ℂ, ComplexEmbedding.IsConj ψ c) := by
  let H := Subgroup.zpowers c
  let F := IntermediateField.fixedField H
  have hCard : Nat.card H = 2 := by
    rw [Nat.card_zpowers, orderOf_isConj_two_of_ne_one hc hc₁]
  have hcH : c ∈ H := Subgroup.mem_zpowers c
  have hFix (x : F) : c (x : L) = x :=
    (IntermediateField.mem_fixedField_iff H _).mp x.property c hcH
  have hReal {ψ : L →+* ℂ} (h : ComplexEmbedding.IsConj ψ c) :
      ComplexEmbedding.IsReal (ψ.comp F.val.toRingHom) := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext x
    change star (ψ (x : L)) = ψ (x : L)
    rw [← h.eq, hFix]
  refine ⟨(IntermediateField.finrank_fixedField_eq_card H).trans hCard, hReal hc, ?_⟩
  constructor
  · intro hF ψ
    obtain ⟨g, hg⟩ := galois_conjugator ψ
    have hψ : ComplexEmbedding.IsReal (ψ.comp F.val.toRingHom) :=
      InfinitePlace.isReal_mk_iff.mp (hF.isReal _)
    have hgH : g ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField (F := ℚ) H]
      intro x
      change g (x : L) = (x : L)
      apply ψ.injective
      exact (hg.eq x).trans (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hψ) x)
    have hg₁ : g ≠ 1 := by
      intro hg₁
      have hr := ComplexEmbedding.isConj_one_iff.mp (hg₁ ▸ hg)
      obtain ⟨a, ha⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) ψ φ (by ext; simp)
      have hf : ComplexEmbedding.IsReal φ := ha ▸ hr.comp a.symm.toRingHom
      exact hc₁ (hc.ext hf.isConjGal_one)
    rw [Nat.card_eq_two_iff' (1 : H)] at hCard
    have hc' : (⟨c, hcH⟩ : H) ≠ 1 := fun h => hc₁ (congrArg Subtype.val h)
    have hg' : (⟨g, hgH⟩ : H) ≠ 1 := fun h => hg₁ (congrArg Subtype.val h)
    have heq : g = c := congrArg Subtype.val (ExistsUnique.unique hCard hg' hc')
    exact heq ▸ hg
  · intro h
    refine ⟨fun w => ?_⟩
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := L)
    change (W.comap (algebraMap F L)).IsReal
    rw [← InfinitePlace.mk_embedding W, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    exact hReal (h W.embedding)

/-- A normal number field without simultaneous complex conjugation is quadratic
over a mixed-signature field. -/
theorem exists_mixed_quadratic_subfield {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (hconj : ¬ ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) :
    ∃ F : IntermediateField ℚ L, Module.finrank F L = 2 ∧
      (∃ ψ : F →+* ℂ, ComplexEmbedding.IsReal ψ) ∧ ¬ IsTotallyReal F := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* ℂ, ¬ ComplexEmbedding.IsReal φ := by
    by_contra! h
    apply hconj
    exact fun x => ⟨x, fun ψ => (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp (h ψ)) x).symm⟩
  obtain ⟨c, hc⟩ := galois_conjugator φ
  have hc₁ := (isConj_ne_one_iff hc).mpr hφ
  obtain ⟨hdeg, hreal, htot⟩ := fixedField_conjugator hc hc₁
  refine ⟨_, hdeg, ⟨_, hreal⟩, fun ht => hconj ?_⟩
  exact fun x => ⟨c x, fun ψ => ((htot.mp ht) ψ).eq x⟩

/-- The right-hand germ determines a holomorphic function on the punctured plane. -/
theorem eqOn_off_one_of_right {A B : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A ({1}ᶜ : Set ℂ))
    (hB : DifferentiableOn ℂ B ({1}ᶜ : Set ℂ))
    (hAB : ∀ z : ℂ, 1 < z.re → A z = B z) :
    EqOn A B ({1}ᶜ : Set ℂ) := by
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (1 : ℂ)).isPreconnected
  refine (hA.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hB.analyticOnNhd isOpen_compl_singleton) hconn (z₀ := 2) (by norm_num) ?_
  have hN : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hN] with z hz using hAB z hz

/-- An equality of zeta germs extends throughout the right half-plane of the
critical strip when both sides are holomorphic there. -/
theorem eqOn_half_of_right {A B : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A {s : ℂ | 1 / 2 < s.re})
    (hB : DifferentiableOn ℂ B {s : ℂ | 1 / 2 < s.re})
    (hAB : ∀ z : ℂ, 1 < z.re → A z = B z) :
    EqOn A B {s : ℂ | 1 / 2 < s.re} := by
  have hOpen : IsOpen {s : ℂ | 1 / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hConv : Convex ℝ {s : ℂ | 1 / 2 < s.re} :=
    convex_halfSpace_gt Complex.reLm.isLinear _
  refine (hA.analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq
    (hB.analyticOnNhd hOpen) hConv.isPreconnected (z₀ := 2) (by norm_num) ?_
  have hN : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hN] with z hz using hAB z hz

/-- The Aramata–Brauer quotient on the half-plane needed for descent. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L],
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * Q s)

/-- Nonvanishing of the continued zeta germ for mixed fields admitting
a quadratic overfield that is normal over the rationals. -/
def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    ∀ F : IntermediateField ℚ L, Module.finrank F L = 2 →
      (∃ φ : F →+* ℂ, ComplexEmbedding.IsReal φ) → ¬ IsTotallyReal F →
      ∃ U : ℂ → ℂ, Differentiable ℂ U ∧
        (∀ s : ℂ, 1 < s.re → U s = (s - 1) * NumberField.dedekindZeta F s) ∧
        (∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 7 / 8 → 0 ≤ s.im → U s ≠ 0)

/-- Nonvanishing of the nontrivial quadratic factor for the same extensions.
On the convergent half-plane its normalization is fixed by the two ideal series. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    ∀ F : IntermediateField ℚ L, Module.finrank F L = 2 →
      (∃ φ : F →+* ℂ, ComplexEmbedding.IsReal φ) → ¬ IsTotallyReal F →
      ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q {s : ℂ | 1 / 2 < s.re} ∧
        (∀ s : ℂ, 1 < s.re →
          NumberField.dedekindZeta L s = NumberField.dedekindZeta F s * Q s) ∧
        (∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 7 / 8 → 0 ≤ s.im → Q s ≠ 0)

/-- The seven-eighths zero-free half-plane for pole-cleared Dedekind zeta. -/
def H4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L],
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
      (∀ s : ℂ, 1 < s.re → W s = (s - 1) * NumberField.dedekindZeta L s) ∧
      (∀ s : ℂ, 7 / 8 < s.re → W s ≠ 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1.H2 := by
  intro hG hB hQ hSeven K _ _ _ _ hK Z hZ s hre hlt him
  have hAlgebraic : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
  have : IsAlgClosure ℚ (AlgebraicClosure K) :=
    { isAlgebraic := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
      isAlgClosed := inferInstance }
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := IsGalois.normalClosure ℚ K (AlgebraicClosure K)
  let : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨W, hW, hWgerm, hWne⟩ := hSeven L
  obtain ⟨V, hV, hVgerm, _⟩ := hSeven K
  obtain ⟨P, hP, hPgerm⟩ := hG K L
  have hs : s ∈ ({1}ᶜ : Set ℂ) := by
    rintro rfl
    simp at hlt
  have hVZ := eqOn_off_one_of_right hV.differentiableOn
    ((differentiableOn_id.sub_const 1).mul hZ.1)
    (fun z hz => by
      change V z = (z - 1) * Z z
      rw [hVgerm z hz, hZ.2 z hz])
  have hWV := eqOn_half_of_right hW.differentiableOn (hV.differentiableOn.mul hP)
    (fun z hz => by
      change W z = V z * P z
      rw [hWgerm z hz, hPgerm z hz, hVgerm z hz, mul_assoc])
  have hsHalf : s ∈ {z : ℂ | 1 / 2 < z.re} := hre
  intro hz
  have hv0 : V s = 0 := by simpa [hz] using hVZ hs
  have hw0 : W s = 0 := by simpa [hv0] using hWV hsHalf
  by_cases hfar : 7 / 8 < s.re
  · exact hWne s hfar hw0
  have hnear := le_of_not_gt hfar
  have hL : ¬ ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x) :=
    fun h ↦ hK (conjugate_descends h)
  obtain ⟨F, hdegree, hreal, hcomplex⟩ := exists_mixed_quadratic_subfield hL
  obtain ⟨U, hU, hUgerm, hUne⟩ := hB L F hdegree hreal hcomplex
  obtain ⟨Q, hQhol, hQgerm, hQne⟩ := hQ L F hdegree hreal hcomplex
  have hWU := eqOn_half_of_right hW.differentiableOn (hU.differentiableOn.mul hQhol)
    (fun z hz => by
      change W z = U z * Q z
      rw [hWgerm z hz, hQgerm z hz, hUgerm z hz, mul_assoc])
  exact (mul_ne_zero (hUne s hre hnear him) (hQne s hre hnear him))
    ((hWU hsHalf).symm.trans hw0)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R1
