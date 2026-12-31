import OMAReductions.R_mo_500472_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_500472_R1_H1_R1_H3_R1_H2

noncomputable def firstMvEmb {R : Type*} [CommRing R] {k n : ℕ} (hk : k ≤ n) :
    MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.rename (Fin.castLE hk)

section Layer12

open IntermediateField

lemma isIntegral_mvPoly_algClosure {F : Type*} [Field F] {k : ℕ}
    (P : MvPolynomial (Fin k) (AlgebraicClosure F)) :
    letI : Algebra (MvPolynomial (Fin k) F) (MvPolynomial (Fin k) (AlgebraicClosure F)) :=
      (MvPolynomial.map (algebraMap F (AlgebraicClosure F))).toAlgebra
    IsIntegral (MvPolynomial (Fin k) F) P := by
  let _ : Algebra (MvPolynomial (Fin k) F) (MvPolynomial (Fin k) (AlgebraicClosure F)) :=
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F))).toAlgebra
  induction P using MvPolynomial.induction_on with
  | C a =>
    have ha : IsIntegral F a := Algebra.IsIntegral.isIntegral a
    rcases ha with ⟨p, hpm, hpev⟩
    refine ⟨p.map (MvPolynomial.C.comp (RingHom.id F)), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : ((algebraMap (MvPolynomial (Fin k) F)
        (MvPolynomial (Fin k) (AlgebraicClosure F))).comp
        (MvPolynomial.C.comp (RingHom.id F))) =
        MvPolynomial.C.comp (algebraMap F (AlgebraicClosure F)) :=
      RingHom.ext fun x => MvPolynomial.map_C (algebraMap F (AlgebraicClosure F)) x
    rw [hcomp, ← Polynomial.hom_eval₂, hpev, map_zero]
  | add f g hf hg => exact hf.add hg
  | mul_X f i hf =>
    have hX : IsIntegral (MvPolynomial (Fin k) F)
        (MvPolynomial.X i : MvPolynomial (Fin k) (AlgebraicClosure F)) := by
      have heq : (MvPolynomial.X i : MvPolynomial (Fin k) (AlgebraicClosure F)) =
          algebraMap (MvPolynomial (Fin k) F) (MvPolynomial (Fin k) (AlgebraicClosure F))
            (MvPolynomial.X i) :=
        (MvPolynomial.map_X (algebraMap F (AlgebraicClosure F)) i).symm
      rw [heq]
      exact isIntegral_algebraMap
    exact hf.mul hX

lemma exists_nonzero_const_term_dvd {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {x : S} (hx : x ≠ 0) :
    ∀ (d : ℕ) (p : Polynomial R), p.natDegree ≤ d → p ≠ 0 → Polynomial.eval₂ φ x p = 0 →
      ∃ r : R, r ≠ 0 ∧ x ∣ φ r := by
  intro d
  induction d with
  | zero =>
    intro p hd hp0 hev
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hd
    have hc0 : p.coeff 0 ≠ 0 := fun h0 =>
      hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval₂_C] at hev
    exact ⟨p.coeff 0, hc0, 0, by rw [mul_zero, hev]⟩
  | succ d' ih =>
    intro p hd hp0 hev
    by_cases hc0 : p.coeff 0 ≠ 0
    · refine ⟨p.coeff 0, hc0, ?_⟩
      rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hdegpos
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval₂_C] at hev
        exact ⟨0, by rw [mul_zero, hev]⟩
      · rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ'] at hev
        simp only [pow_zero, mul_one] at hev
        have hsum : φ (p.coeff 0) = - ∑ i ∈ Finset.range p.natDegree,
            φ (p.coeff (i + 1)) * x ^ (i + 1) := eq_neg_of_add_eq_zero_right hev
        refine ⟨- ∑ i ∈ Finset.range p.natDegree, φ (p.coeff (i + 1)) * x ^ i, ?_⟩
        rw [hsum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']; ring
    · push Not at hc0
      rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h => hp0 (by rw [hq, h, mul_zero])
      have hqdeg : q.natDegree ≤ d' := by
        have : p.natDegree = q.natDegree + 1 := by
          rw [hq, mul_comm, Polynomial.natDegree_mul_X hq0]
        omega
      have hqev : Polynomial.eval₂ φ x q = 0 := by
        rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hev
        exact (mul_eq_zero.mp hev).resolve_left hx
      exact ih q hqdeg hq0 hqev

lemma descent_mvPoly_algClosure {F : Type*} [Field F] {k : ℕ}
    {DK : MvPolynomial (Fin k) (AlgebraicClosure F)} (hDK : DK ≠ 0) :
    ∃ D : MvPolynomial (Fin k) F, D ≠ 0 ∧
      ∀ c : Fin k → F, MvPolynomial.eval c D ≠ 0 →
        MvPolynomial.eval (fun i => algebraMap F (AlgebraicClosure F) (c i)) DK ≠ 0 := by
  have hint := isIntegral_mvPoly_algClosure DK
  let φ : MvPolynomial (Fin k) F →+* MvPolynomial (Fin k) (AlgebraicClosure F) :=
    MvPolynomial.map (algebraMap F (AlgebraicClosure F))
  rcases hint with ⟨p, hpm, hpev⟩
  obtain ⟨D, hD0, q, hq⟩ := exists_nonzero_const_term_dvd φ hDK p.natDegree p le_rfl hpm.ne_zero hpev
  refine ⟨D, hD0, fun c hc h0 => ?_⟩
  let cK : Fin k → AlgebraicClosure F := fun i => algebraMap F (AlgebraicClosure F) (c i)
  have hev : ∀ P : MvPolynomial (Fin k) F,
      MvPolynomial.eval cK (φ P) = algebraMap F (AlgebraicClosure F) (MvPolynomial.eval c P) :=
    fun P => by
      induction P using MvPolynomial.induction_on with
      | C a =>
        dsimp only [φ, cK]
        rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
      | add f g hf hg =>
        rw [map_add, map_add, map_add, map_add, hf, hg]
      | mul_X f i hf =>
        rw [map_mul, map_mul, map_mul, map_mul, hf, MvPolynomial.eval_X]
        congr 1
        dsimp only [φ, cK]
        rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  have h1 : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval c D) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hc
  rw [← hev D, hq, map_mul, h0, zero_mul] at h1
  exact h1 rfl

set_option maxHeartbeats 400000 in
lemma subset_sep_transcendence_basis_charP {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (H : ∀ s : Finset K, LinearIndepOn k _root_.id (s : Set K) → LinearIndepOn k (· ^ p) (s : Set K))
    {n : ℕ} (x : Fin n → K) (hx_gen : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ∃ s : Finset (Fin n),
      IsTranscendenceBasis k (fun i : (s : Set (Fin n)) => x i.1) ∧
      FiniteDimensional (IntermediateField.adjoin k (x '' (s : Set (Fin n)))) K ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (x '' (s : Set (Fin n)))) K := by
  classical
  haveI : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  haveI : Algebra.EssFiniteType k K := by
    have htop : (⊤ : IntermediateField k K).FG := ⟨Finset.univ.image x, by
      simpa [Finset.coe_image] using hx_gen⟩
    exact IntermediateField.fg_top_iff.mp htop
  let P : Set (Finset (Fin n)) :=
    {s | IsTranscendenceBasis k (fun i : (s : Set (Fin n)) => x i.1)}
  have hP_ne : P.Nonempty := by
    haveI halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K := by
      rw [← isAlgebraic_adjoin_iff_top, hx_gen, Algebra.isAlgebraic_iff_isIntegral]
      exact Algebra.isIntegral_of_surjective topEquiv.surjective
    obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
    lift t to Finset K using (Set.finite_range x).subset hts
    have hsub : ∀ y : (t : Set K), ∃ i : Fin n, x i = y.1 := fun y => hts y.2
    choose f hf using hsub
    have hfinj : Function.Injective f := fun y₁ y₂ h => Subtype.ext (by rw [← hf y₁, ← hf y₂, h])
    let s : Finset (Fin n) := Finset.univ.image f
    have hmem_s : ∀ i : Fin n, i ∈ (s : Set (Fin n)) ↔ ∃ y : (t : Set K), f y = i := by
      intro i; simp only [s, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    let e : (t : Set K) ≃ (s : Set (Fin n)) :=
      { toFun := fun y => ⟨f y, (hmem_s (f y)).mpr ⟨y, rfl⟩⟩
        invFun := fun i => Classical.choose ((hmem_s i.1).mp i.2)
        left_inv := fun y => hfinj (Classical.choose_spec ((hmem_s (f y)).mp ((hmem_s (f y)).mpr ⟨y, rfl⟩)))
        right_inv := fun i => Subtype.ext (Classical.choose_spec ((hmem_s i.1).mp i.2)) }
    refine ⟨s, ?_⟩
    show IsTranscendenceBasis k (fun i : (s : Set (Fin n)) => x i.1)
    have hfun : (fun i : (s : Set (Fin n)) => x i.1) = (fun y : (t : Set K) => y.1) ∘ e.symm := by
      ext i
      dsimp only [Function.comp_apply]
      have hy : f (e.symm i) = i.1 := Classical.choose_spec ((hmem_s i.1).mp i.2)
      rw [← hy, hf (e.symm i)]
    rw [hfun]
    exact ht.comp_equiv e.symm
  let fsep : Finset (Fin n) → IntermediateField k K := fun s =>
    (separableClosure (IntermediateField.adjoin k (x '' (s : Set (Fin n)))) K).restrictScalars k
  obtain ⟨s, hs, hmax⟩ := Set.Finite.exists_maximalFor fsep P (Set.toFinite P) hP_ne
  haveI hfin : FiniteDimensional (IntermediateField.adjoin k (x '' (s : Set (Fin n)))) K := by
    have himg : x '' (s : Set (Fin n)) = Set.range (fun i : (s : Set (Fin n)) => x i.1) := by
      ext; simp
    apply +allowSynthFailures Algebra.finite_of_essFiniteType_of_isAlgebraic
    · exact .of_comp k _ _
    · rw [himg]; exact hs.isAlgebraic_field
  refine ⟨s, hs, hfin, ?_⟩
  by_contra hnotsep
  have hex : ∃ j : Fin n, ¬ IsSeparable (IntermediateField.adjoin k (x '' (s : Set (Fin n)))) (x j) := by
    by_contra hall
    push Not at hall
    apply hnotsep
    rw [← separableClosure.eq_top_iff, ← (restrictScalars_injective k).eq_iff,
      restrictScalars_top, eq_top_iff, ← hx_gen, adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hall j
  rcases hex with ⟨j, hj⟩
  have hj_not_mem : j ∉ (s : Set (Fin n)) := fun hjs =>
    hj (le_restrictScalars_separableClosure _ (subset_adjoin _ _ ⟨j, hjs, rfl⟩))
  obtain ⟨i, hi₁, hi₂⟩ := exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'
    p hp (a := x) H (s : Set (Fin n)) j hs hj_not_mem
  let s' : Finset (Fin n) := insert j s \ {i}
  have hcoe : (s' : Set (Fin n)) = insert j (s : Set (Fin n)) \ {i} := by
    simp [s', Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton]
  have hs' : s' ∈ P := by
    show IsTranscendenceBasis k (fun t : (s' : Set (Fin n)) => x t.1)
    exact hi₁.comp_equiv (Equiv.setCongr hcoe)
  have hlt : (separableClosure (IntermediateField.adjoin k (x '' (s : Set (Fin n)))) K).restrictScalars k <
      (separableClosure (IntermediateField.adjoin k (x '' (s' : Set (Fin n)))) K).restrictScalars k := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨?_, x j, ?_, hj⟩
    · rw [separableClosure_le_separableClosure_iff, adjoin_le_iff]
      rintro _ ⟨u, hu, rfl⟩
      obtain rfl | hne := eq_or_ne u i
      · rw [hcoe]; exact hi₂
      · exact le_restrictScalars_separableClosure _
          (subset_adjoin _ _ ⟨u, by rw [hcoe]; exact ⟨Or.inr hu, hne⟩, rfl⟩)
    · obtain rfl | hne := eq_or_ne j i
      · rw [hcoe]; exact hi₂
      · exact le_restrictScalars_separableClosure _
          (subset_adjoin _ _ ⟨j, by rw [hcoe]; exact ⟨Or.inl rfl, hne⟩, rfl⟩)
  exact not_lt_of_ge (hmax hs' hlt.le) hlt

lemma sub_X_pow_coeff_pred {M : Type*} [Field M] (θ : M) :
    ∀ k : ℕ, 1 ≤ k → ((Polynomial.X - Polynomial.C θ) ^ k).coeff (k - 1) = - (k : M) * θ
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := sub_X_pow_coeff_pred θ (k + 1) (by omega)
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1] at ih
    rw [hsub2, pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, ih]
    have hmon : ((Polynomial.X - Polynomial.C θ) ^ (k + 1)).Monic :=
      (Polynomial.monic_X_sub_C θ).pow (k + 1)
    have hdeg : ((Polynomial.X - Polynomial.C θ) ^ (k + 1)).natDegree = k + 1 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hlead : ((Polynomial.X - Polynomial.C θ) ^ (k + 1)).coeff (k + 1) = 1 := by
      simpa only [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff
    rw [hlead]; push_cast; ring

lemma capelli_pow_prime_linIndep {E M : Type*} [Field E] [Field M] [Algebra E M]
    (p : ℕ) (hp : p.Prime) [CharP E p] {θ : M}
    (hθ_not : θ ∉ Set.range (algebraMap E M))
    (hθ_pow : ∃ a : E, algebraMap E M a = θ ^ p)
    (g : Fin p → E) (hsum : ∑ r : Fin p, algebraMap E M (g r) * θ ^ r.1 = 0) :
    ∀ r : Fin p, g r = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP M p := CharP.of_ringHom_of_ne_zero (algebraMap E M) p hp.ne_zero
  rcases hθ_pow with ⟨a, ha⟩
  let Q : Polynomial E := Polynomial.X ^ p - Polynomial.C a
  have hQ_mon : Q.Monic := Polynomial.monic_X_pow_sub_C a hp.ne_zero
  have hQ_ev : Polynomial.aeval θ Q = 0 := by
    simp [Q, ha]
  have hint : IsIntegral E θ := ⟨Q, hQ_mon, hQ_ev⟩
  let μ : Polynomial E := minpoly E θ
  have hμ_mon : μ.Monic := minpoly.monic hint
  have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hint
  have hμ_dvd_Q : μ ∣ Q := minpoly.dvd E θ hQ_ev
  have hQM : Q.map (algebraMap E M) = (Polynomial.X - Polynomial.C θ) ^ p := by
    simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ha]
    rw [sub_pow_char, Polynomial.C_pow]
  have hdvdM : μ.map (algebraMap E M) ∣ (Polynomial.X - Polynomial.C θ) ^ p := by
    rw [← hQM]; exact Polynomial.map_dvd (algebraMap E M) hμ_dvd_Q
  have hprime : Prime (Polynomial.X - Polynomial.C θ) :=
    (Polynomial.irreducible_X_sub_C θ).prime
  obtain ⟨k, hk_le, hassoc⟩ := (dvd_prime_pow hprime p).mp hdvdM
  have hμM_mon : (μ.map (algebraMap E M)).Monic := hμ_mon.map _
  have hpow_mon : ((Polynomial.X - Polynomial.C θ) ^ k).Monic :=
    (Polynomial.monic_X_sub_C θ).pow k
  have hμM_eq : μ.map (algebraMap E M) = (Polynomial.X - Polynomial.C θ) ^ k :=
    Polynomial.eq_of_monic_of_associated hμM_mon hpow_mon hassoc
  have hk_deg : μ.natDegree = k := by
    have h1 := congrArg Polynomial.natDegree hμM_eq
    rw [hμ_mon.natDegree_map,
      Polynomial.natDegree_pow' (by rw [(Polynomial.monic_X_sub_C θ).leadingCoeff, one_pow]; exact one_ne_zero),
      Polynomial.natDegree_X_sub_C, mul_one] at h1
    exact h1
  have hk_eq_p : k = p := by
    by_contra hne
    have hk_lt : k < p := lt_of_le_of_ne hk_le hne
    have hk1 : 1 ≤ k := by omega
    have hcoeff := congrArg (fun f => f.coeff (k - 1)) hμM_eq
    rw [Polynomial.coeff_map, sub_X_pow_coeff_pred θ k hk1] at hcoeff
    have hk_nz : (k : E) ≠ 0 := by
      intro hk0
      have hdvd : p ∣ k := (CharP.cast_eq_zero_iff E p k).mp hk0
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk_lt hdvd
    apply hθ_not
    refine ⟨- (k : E)⁻¹ * μ.coeff (k - 1), ?_⟩
    have hkM_nz : (k : M) ≠ 0 := by
      have : algebraMap E M (k : E) = (k : M) := map_natCast _ k
      rw [← this]
      exact (map_ne_zero_iff _ (algebraMap E M).injective).mpr hk_nz
    rw [map_mul, map_neg, map_inv₀, map_natCast, hcoeff]
    field_simp
  let P : Polynomial E := ∑ r : Fin p, Polynomial.monomial r.1 (g r)
  have hP_ev : Polynomial.aeval θ P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    exact hsum
  have hμ_dvd_P : μ ∣ P := minpoly.dvd E θ hP_ev
  have hP0 : P = 0 := by
    by_contra hP_nz
    have hle := Polynomial.natDegree_le_of_dvd hμ_dvd_P hP_nz
    have hPlt : P.natDegree ≤ p - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun r _ => if_neg (by have := r.2; omega)
    have := hp.pos
    omega
  intro r
  have hc := congrArg (fun f => f.coeff r.1) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single r (fun t _ htr => if_neg (Fin.val_ne_of_ne htr))
    (fun h => absurd (Finset.mem_univ r) h), if_pos rfl] at hc
  exact hc

lemma not_linear_form_mem_frob_mvPoly {𝓚 : Type*} [Field 𝓚] (p : ℕ) [Fact p.Prime] [CharP 𝓚 p]
    {n : ℕ} (x : Fin n → 𝓚) (j₀ : Fin n) (hj₀ : ¬ ∃ y : 𝓚, y ^ p = x j₀)
    (P Q : MvPolynomial (Fin n) (frobenius 𝓚 p).fieldRange) (hQ : Q ≠ 0) :
    MvPolynomial.map (frobenius 𝓚 p).fieldRange.subtype Q *
      (- ∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) ≠
      MvPolynomial.map (frobenius 𝓚 p).fieldRange.subtype P := by
  classical
  intro heq
  let Frob := (frobenius 𝓚 p).fieldRange
  let Q' : MvPolynomial (Fin n) 𝓚 := MvPolynomial.map Frob.subtype Q
  have hQ'_nz : Q' ≠ 0 := fun h0 => hQ (MvPolynomial.map_injective _ Frob.subtype_injective
    (h0.trans (map_zero _).symm))
  obtain ⟨s₀, hs₀, hmax⟩ := Q'.support.exists_max_image (fun s => s j₀)
    (MvPolynomial.support_nonempty.mpr hQ'_nz)
  let s₁ : Fin n →₀ ℕ := s₀ + Finsupp.single j₀ 1
  have hneg : Q' * (∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) =
      - MvPolynomial.map Frob.subtype P := by
    linear_combination - heq
  have hc := congrArg (MvPolynomial.coeff s₁) hneg
  rw [Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single j₀] at hc
  · have hterm : MvPolynomial.coeff s₁ (Q' * (MvPolynomial.C (x j₀) * MvPolynomial.X j₀)) =
        x j₀ * MvPolynomial.coeff s₀ Q' := by
      rw [← mul_assoc, mul_comm Q', mul_assoc, MvPolynomial.coeff_C_mul,
        show s₁ = s₀ + Finsupp.single j₀ 1 from rfl, MvPolynomial.coeff_mul_X]
    rw [hterm, MvPolynomial.coeff_neg, MvPolynomial.coeff_map] at hc
    have hcs₀ : MvPolynomial.coeff s₀ Q ≠ 0 := by
      have : (MvPolynomial.coeff s₀ Q).1 = MvPolynomial.coeff s₀ Q' :=
        (MvPolynomial.coeff_map Frob.subtype Q s₀).symm
      intro h0
      exact MvPolynomial.mem_support_iff.mp hs₀ (by rw [← this, h0]; rfl)
    have hmem : x j₀ ∈ Frob := by
      have h1 : x j₀ = (- (MvPolynomial.coeff s₁ P) * (MvPolynomial.coeff s₀ Q)⁻¹ : Frob).1 := by
        have hnz : (MvPolynomial.coeff s₀ Q).1 ≠ 0 :=
          (map_ne_zero_iff Frob.subtype Frob.subtype_injective).mpr hcs₀
        have hc' : x j₀ * (MvPolynomial.coeff s₀ Q).1 = - (MvPolynomial.coeff s₁ P).1 := by
          simpa [Q', MvPolynomial.coeff_map] using hc
        change x j₀ = - (MvPolynomial.coeff s₁ P).1 * ((MvPolynomial.coeff s₀ Q).1)⁻¹
        exact ((eq_div_iff hnz).mpr hc').trans (div_eq_mul_inv _ _)
      rw [h1]
      exact Subtype.coe_prop _
    rcases hmem with ⟨y, hy⟩
    exact hj₀ ⟨y, hy⟩
  · intro j _ hne
    rw [← mul_assoc, mul_comm Q', mul_assoc, MvPolynomial.coeff_C_mul]
    suffices h0 : MvPolynomial.coeff s₁ (Q' * MvPolynomial.X j) = 0 by rw [h0, mul_zero]
    by_contra hnz
    by_cases h1 : 1 ≤ s₁ j
    · let t : Fin n →₀ ℕ := s₁ - Finsupp.single j 1
      have ht : s₁ = t + Finsupp.single j 1 := Finsupp.ext fun u => by
        have h1' : 1 ≤ s₀ j + (Finsupp.single j₀ 1) j := by
          simpa only [s₁, Finsupp.add_apply] using h1
        simp only [t, s₁, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases huj : j = u
        · subst huj
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_apply (a := j) (a' := u) (b := 1), if_neg huj]
          omega
      rw [ht, MvPolynomial.coeff_mul_X] at hnz
      have htsupp : t ∈ Q'.support := MvPolynomial.mem_support_iff.mpr hnz
      have hlt := hmax t htsupp
      have htj₀ : t j₀ = s₀ j₀ + 1 := by
        dsimp only [t, s₁]
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, if_neg hne, Nat.sub_zero]
      omega
    · have hs₁0 : s₁ j = 0 := by omega
      rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial',
        if_neg (by intro h; have := h j; simp [hs₁0] at this)] at hnz
      exact hnz rfl
  · intro h; exact absurd (Finset.mem_univ j₀) h

lemma mem_range_of_isAlgebraic_algClosed {K L : Type*} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] {z : L} (halg : IsAlgebraic K z) :
    z ∈ Set.range (algebraMap K L) := by
  have hint : IsIntegral K z := isAlgebraic_iff_isIntegral.mp halg
  have hdeg1 : (minpoly K z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
  obtain ⟨a1, a0, hmin⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (le_of_eq (Polynomial.natDegree_eq_of_degree_eq_some hdeg1))
  have ha1 : a1 = 1 := by
    have hm := minpoly.monic hint
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_eq_of_degree_eq_some hdeg1, hmin] at hm
    simp [Polynomial.coeff_X, Polynomial.coeff_C] at hm
    exact hm
  have hev_min := minpoly.aeval K z
  rw [hmin, ha1] at hev_min
  simp only [map_one, one_mul, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev_min
  exact ⟨-a0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hev_min).symm⟩

set_option maxHeartbeats 600000 in
lemma exists_coord_not_pow_p {K : Type*} [Field K] [IsAlgClosed K]
    (p : ℕ) (hp : p.Prime) [CharP K p] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hdim : 1 < ringKrullDim (MvPolynomial (Fin n) K ⧸ I)) :
    let QK := MvPolynomial (Fin n) K ⧸ I
    let 𝓚 := FractionRing QK
    let x : Fin n → 𝓚 := fun j => algebraMap QK 𝓚 (Ideal.Quotient.mk I (MvPolynomial.X j))
    (∃ j : Fin n, x j ∉ Set.range (algebraMap K 𝓚)) ∧
    (∃ j : Fin n, ¬ ∃ y : 𝓚, y ^ p = x j) := by
  classical
  intro QK 𝓚 x
  have hnot_alg : ∃ j : Fin n, x j ∉ Set.range (algebraMap K 𝓚) := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective (algebraMap K QK) := fun q => by
      rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
      induction f using MvPolynomial.induction_on with
      | C c => exact ⟨c, rfl⟩
      | add f₁ f₂ h1 h2 =>
        rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add]⟩
      | mul_X f₁ j h1 =>
        rcases h1 with ⟨c₁, hc₁⟩
        rcases hall j with ⟨c₂, hc₂⟩
        refine ⟨c₁ * c₂, ?_⟩
        rw [map_mul, map_mul, hc₁]
        congr 1
        apply IsFractionRing.injective QK 𝓚
        rw [← IsScalarTower.algebraMap_apply K QK 𝓚, hc₂]
    let e : K ≃+* QK := RingEquiv.ofBijective (algebraMap K QK)
      ⟨(algebraMap K QK).injective, hsurj⟩
    have h0 : ringKrullDim QK = 0 := by
      rw [← ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]
    rw [h0] at hdim
    exact not_lt_of_ge zero_le_one hdim
  refine ⟨hnot_alg, ?_⟩
  by_contra hall_pow
  push Not at hall_pow
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP 𝓚 p := CharP.of_ringHom_of_ne_zero (algebraMap K 𝓚) p hp.ne_zero
  haveI : ExpChar 𝓚 p := .prime hp
  have hfrob_surj : Function.Surjective (frobenius 𝓚 p) := by
    let Frob := (frobenius 𝓚 p).fieldRange
    have hK_sub : ∀ c : K, algebraMap K 𝓚 c ∈ Frob := fun c => by
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c)
        (ne_of_gt (by rw [Polynomial.degree_X_pow_sub_C hp.pos c]; exact_mod_cast hp.pos))
      have hbp : b ^ p = c := by
        simpa [sub_eq_zero] using hb
      exact ⟨algebraMap K 𝓚 b, by change (algebraMap K 𝓚 b) ^ p = _; rw [← map_pow, hbp]⟩
    have hQK_sub : ∀ q : QK, algebraMap QK 𝓚 q ∈ Frob := fun q => by
      rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
      induction f using MvPolynomial.induction_on with
      | C c => exact hK_sub c
      | add f₁ f₂ h1 h2 =>
        rw [map_add, map_add]; exact Frob.add_mem h1 h2
      | mul_X f₁ j h1 =>
        rw [map_mul, map_mul]; exact Frob.mul_mem h1 (hall_pow j)
    intro z
    obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalization.surj (nonZeroDivisors QK) z
    have hs0 : algebraMap QK 𝓚 s.1 ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective QK 𝓚) s.2
    have hz : z = algebraMap QK 𝓚 q * (algebraMap QK 𝓚 s.1)⁻¹ :=
      ((eq_div_iff hs0).mpr hqs).trans (div_eq_mul_inv _ _)
    rw [hz]
    exact Frob.mul_mem (hQK_sub q) (Frob.inv_mem (hQK_sub s.1))
  haveI : Algebra.EssFiniteType K 𝓚 := by
    have hgen : IntermediateField.adjoin K (Set.range x) = ⊤ := eq_top_iff.mpr fun z _ => by
      let S := IntermediateField.adjoin K (Set.range x)
      have hQK : ∀ q : QK, algebraMap QK 𝓚 q ∈ S := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
        induction f using MvPolynomial.induction_on with
        | C c => exact S.algebraMap_mem c
        | add f₁ f₂ h1 h2 => rw [map_add, map_add]; exact S.add_mem h1 h2
        | mul_X f₁ j h1 =>
          rw [map_mul, map_mul]
          exact S.mul_mem h1 (IntermediateField.subset_adjoin K (Set.range x) ⟨j, rfl⟩)
      obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalization.surj (nonZeroDivisors QK) z
      have hs0 : algebraMap QK 𝓚 s.1 ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective QK 𝓚) s.2
      have hz : z = algebraMap QK 𝓚 q * (algebraMap QK 𝓚 s.1)⁻¹ :=
        ((eq_div_iff hs0).mpr hqs).trans (div_eq_mul_inv _ _)
      rw [hz]; exact S.mul_mem (hQK q) (S.inv_mem (hQK s.1))
    exact IntermediateField.fg_top_iff.mp ⟨Finset.univ.image x, by
      simpa [Finset.coe_image] using hgen⟩
  obtain ⟨t, ht, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K 𝓚
  have ht_ne : t.Nonempty := by
    by_contra hte
    rw [Finset.not_nonempty_iff_eq_empty] at hte
    subst hte
    rcases hnot_alg with ⟨j, hj⟩
    have himg : Set.range ((↑) : ((∅ : Finset 𝓚) : Set 𝓚) → 𝓚) = ∅ := by ext; simp
    have halg_bot : IsAlgebraic (Algebra.adjoin K (∅ : Set 𝓚)) (x j) := by
      rw [← himg]; exact ht.isAlgebraic.isAlgebraic (x j)
    rw [Algebra.adjoin_empty] at halg_bot
    have halg_K : IsAlgebraic K (x j) := by
      rcases halg_bot with ⟨P, hP0, hPev⟩
      let eBot : (⊥ : Subalgebra K 𝓚) ≃ₐ[K] K := Algebra.botEquiv K 𝓚
      refine ⟨P.map eBot.toRingHom, fun h0 => hP0 (Polynomial.map_injective _ eBot.injective
        (h0.trans (Polynomial.map_zero eBot.toRingHom).symm)), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap K 𝓚).comp eBot.toRingHom = algebraMap (⊥ : Subalgebra K 𝓚) 𝓚 :=
        RingHom.ext fun u => by
          rcases Algebra.mem_bot.mp u.2 with ⟨c, hc⟩
          have hu : u = algebraMap K (⊥ : Subalgebra K 𝓚) c := Subtype.ext hc.symm
          rw [hu, RingHom.comp_apply]
          change algebraMap K 𝓚 (eBot (algebraMap K (⊥ : Subalgebra K 𝓚) c)) =
            (algebraMap K (⊥ : Subalgebra K 𝓚) c).1
          rw [eBot.commutes c]
          rfl
      rw [hcomp, ← Polynomial.aeval_def, hPev]
    exact hj (mem_range_of_isAlgebraic_algClosed halg_K)
  rcases ht_ne with ⟨w, hw⟩
  obtain ⟨u, hu⟩ := hfrob_surj w
  let Ft := IntermediateField.adjoin K (t : Set 𝓚)
  have hwFt : w ∈ Ft := IntermediateField.subset_adjoin K (t : Set 𝓚) hw
  have hup_Ft : u ^ p ∈ Ft := by change frobenius 𝓚 p u ∈ Ft; rwa [hu]
  have hu_sep : IsSeparable Ft u := Algebra.IsSeparable.isSeparable Ft u
  let Q_u : Polynomial Ft := Polynomial.X ^ p - Polynomial.C ⟨u ^ p, hup_Ft⟩
  have hQu_ev : Polynomial.aeval u Q_u = 0 := by simp [Q_u]
  have hu_int : IsIntegral Ft u := ⟨Q_u, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, hQu_ev⟩
  have hdvd_u : (minpoly Ft u).map (algebraMap Ft 𝓚) ∣ (Polynomial.X - Polynomial.C u) ^ p := by
    have h1 := Polynomial.map_dvd (algebraMap Ft 𝓚) (minpoly.dvd Ft u hQu_ev)
    have h2 : Q_u.map (algebraMap Ft 𝓚) = (Polynomial.X - Polynomial.C u) ^ p := by
      simp only [Q_u, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      change Polynomial.X ^ p - Polynomial.C (u ^ p) = (Polynomial.X - Polynomial.C u) ^ p
      rw [map_pow Polynomial.C, ← sub_pow_char]
    rwa [h2] at h1
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C u).prime p).mp hdvd_u
  have hmin_eq : (minpoly Ft u).map (algebraMap Ft 𝓚) = (Polynomial.X - Polynomial.C u) ^ k :=
    Polynomial.eq_of_monic_of_associated ((minpoly.monic hu_int).map _) ((Polynomial.monic_X_sub_C u).pow k) hassoc
  have hk_le1 : k ≤ 1 := by
    by_contra hk2
    have hsq : (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u) ∣
        (minpoly Ft u).map (algebraMap Ft 𝓚) := by
      rw [hmin_eq, ← sq]
      exact pow_dvd_pow _ (by omega)
    have hunit := Polynomial.isUnit_of_self_mul_dvd_separable (Polynomial.Separable.map hu_sep) hsq
    exact (Polynomial.irreducible_X_sub_C u).not_isUnit hunit
  have hk_pos : 0 < k := by
    have h1 := congrArg Polynomial.natDegree hmin_eq
    rw [(minpoly.monic hu_int).natDegree_map,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
    have := minpoly.natDegree_pos hu_int
    omega
  have hk1 : k = 1 := by omega
  rw [hk1, pow_one] at hmin_eq
  have hu_Ft : u ∈ Ft := by
    have hc := congrArg (fun f => f.coeff 0) hmin_eq
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub] at hc
    have hneg : u = algebraMap Ft 𝓚 (- (minpoly Ft u).coeff 0) := by
      rw [map_neg, hc, neg_neg]
    rw [hneg]
    exact (- (minpoly Ft u).coeff 0).2
  let Rt := Algebra.adjoin K (t : Set 𝓚)
  have hFt_eq : ∀ z ∈ Ft, ∃ a b : Rt, b ≠ 0 ∧ (b : 𝓚) * z = (a : 𝓚) := by
    let Lsub0 : Subfield 𝓚 :=
      { carrier := {z | ∃ a b : Rt, b ≠ 0 ∧ (b : 𝓚) * z = (a : 𝓚)}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, h1⟩ ⟨a₂, b₂, hb₂, h2⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          linear_combination (b₂ : 𝓚) * h1 + (b₁ : 𝓚) * h2
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        neg_mem' := by
          rintro _ ⟨a, b, hb, h1⟩
          exact ⟨-a, b, hb, by push_cast; linear_combination -h1⟩
        mul_mem' := by
          rintro x₁ x₂ ⟨a₁, b₁, hb₁, h1⟩ ⟨a₂, b₂, hb₂, h2⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          calc ((b₁ : 𝓚) * (b₂ : 𝓚)) * (x₁ * x₂)
              = ((b₁ : 𝓚) * x₁) * ((b₂ : 𝓚) * x₂) := by ring
            _ = (a₁ : 𝓚) * (a₂ : 𝓚) := by rw [h1, h2]
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro z ⟨a, b, hb, h1⟩
          by_cases hz : z = 0
          · subst hz; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have ha : a ≠ 0 := fun ha0 => by
              rw [ha0] at h1
              exact mul_ne_zero (Subtype.coe_injective.ne hb) hz h1
            refine ⟨b, a, ha, ?_⟩
            rw [← h1, mul_assoc, mul_inv_cancel₀ hz, mul_one] }
    let Lsub : IntermediateField K 𝓚 :=
      Lsub0.toIntermediateField (fun c => ⟨algebraMap K Rt c, 1, one_ne_zero, by simp⟩)
    have hle : Ft ≤ Lsub := IntermediateField.adjoin_le_iff.mpr fun y hy =>
      ⟨⟨y, Algebra.subset_adjoin hy⟩, 1, one_ne_zero, by simp⟩
    exact fun z hz => hle hz
  obtain ⟨a, b, hb0, hab⟩ := hFt_eq u hu_Ft
  have hrng : Set.range (fun i : (t : Set 𝓚) => (i : 𝓚)) = (t : Set 𝓚) := Subtype.range_coe
  let eRt : MvPolynomial (t : Set 𝓚) K ≃ₐ[K] Rt :=
    ht.1.aevalEquiv.trans (Subalgebra.equivOfEq _ _ (congrArg (Algebra.adjoin K) hrng))
  let f : MvPolynomial (t : Set 𝓚) K := eRt.symm a
  let g : MvPolynomial (t : Set 𝓚) K := eRt.symm b
  have hg0 : g ≠ 0 := fun h0 => hb0 (eRt.symm.injective (h0.trans (map_zero _).symm))
  have ha_eq : (a : 𝓚) = MvPolynomial.aeval (fun i : (t : Set 𝓚) => i.1) f := by
    have : eRt f = a := eRt.apply_symm_apply a
    rw [← this]; rfl
  have hb_eq : (b : 𝓚) = MvPolynomial.aeval (fun i : (t : Set 𝓚) => i.1) g := by
    have : eRt g = b := eRt.apply_symm_apply b
    rw [← this]; rfl
  have hpoly_ev : MvPolynomial.aeval (fun i : (t : Set 𝓚) => i.1) (f ^ p) =
      MvPolynomial.aeval (fun i : (t : Set 𝓚) => i.1)
        (MvPolynomial.X ⟨w, hw⟩ * g ^ p) := by
    rw [map_pow, map_mul, map_pow, MvPolynomial.aeval_X, ← ha_eq, ← hb_eq]
    have hpow := congrArg (· ^ p) hab
    rw [mul_pow] at hpow
    have hup : u ^ p = w := hu
    rw [← hpow, hup, mul_comm]
  have hpoly_eq : f ^ p = MvPolynomial.X ⟨w, hw⟩ * g ^ p := ht.1 hpoly_ev
  have hf0 : f ≠ 0 := fun h0 => by
    rw [h0, zero_pow hp.ne_zero] at hpoly_eq
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) (pow_ne_zero p hg0) hpoly_eq.symm
  have hdeg := congrArg MvPolynomial.totalDegree hpoly_eq
  have hpow_deg : ∀ (q : MvPolynomial (t : Set 𝓚) K), q ≠ 0 → (q ^ p).totalDegree = p * q.totalDegree := by
    intro q hq
    induction p with
    | zero => exact absurd rfl hp.ne_zero
    | succ m _ =>
      have : ∀ r : ℕ, (q ^ r).totalDegree = r * q.totalDegree := fun r => by
        induction r with
        | zero => simp
        | succ r ihr =>
          by_cases hr0 : r = 0
          · subst hr0; simp
          · rw [pow_succ', MvPolynomial.totalDegree_mul_of_isDomain hq (pow_ne_zero r hq), ihr]
            ring
      exact this (m + 1)
  rw [hpow_deg f hf0,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) (pow_ne_zero p hg0),
    MvPolynomial.totalDegree_X, hpow_deg g hg0] at hdeg
  have hmod := congrArg (· % p) hdeg
  simp [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt] at hmod

lemma exists_coord_not_alg {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hdim : 1 < ringKrullDim (MvPolynomial (Fin n) K ⧸ I)) :
    let QK := MvPolynomial (Fin n) K ⧸ I
    let 𝓚 := FractionRing QK
    ∃ j : Fin n, algebraMap QK 𝓚 (Ideal.Quotient.mk I (MvPolynomial.X j)) ∉
      Set.range (algebraMap K 𝓚) := by
  intro QK 𝓚
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (algebraMap K QK) := fun q => by
    rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨c, rfl⟩
    | add f₁ f₂ h1 h2 =>
      rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
      exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add]⟩
    | mul_X f₁ j h1 =>
      rcases h1 with ⟨c₁, hc₁⟩
      rcases hall j with ⟨c₂, hc₂⟩
      refine ⟨c₁ * c₂, ?_⟩
      rw [map_mul, map_mul, hc₁]
      congr 1
      apply IsFractionRing.injective QK 𝓚
      rw [← IsScalarTower.algebraMap_apply K QK 𝓚, hc₂]
  let e : K ≃+* QK := RingEquiv.ofBijective (algebraMap K QK)
    ⟨(algebraMap K QK).injective, hsurj⟩
  have h0 : ringKrullDim QK = 0 := by
    rw [← ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]
  rw [h0] at hdim
  exact not_lt_of_ge zero_le_one hdim

noncomputable def psiA {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) (MvPolynomial (Fin n) K ⧸ I) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap K (MvPolynomial (Fin n) K ⧸ I)))
    (Fin.cases
      (- ∑ j : Fin n, MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X j)) * MvPolynomial.X j)
      MvPolynomial.X)

set_option maxHeartbeats 600000 in
lemma psiA_injective {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hdim : 1 < ringKrullDim (MvPolynomial (Fin n) K ⧸ I)) :
    Function.Injective (psiA I) := by
  classical
  let QK := MvPolynomial (Fin n) K ⧸ I
  let 𝓚 := FractionRing QK
  let x : Fin n → 𝓚 := fun j => algebraMap QK 𝓚 (Ideal.Quotient.mk I (MvPolynomial.X j))
  obtain ⟨j₀, hj₀⟩ := exists_coord_not_alg I hdim
  have ht0 : x j₀ ≠ 0 := fun h0 => hj₀ ⟨0, by rw [map_zero]; exact h0.symm⟩
  let psiK : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) 𝓚 :=
    (MvPolynomial.map (algebraMap QK 𝓚)).comp (psiA I)
  suffices hinjK : Function.Injective psiK from
    fun a b hab => hinjK (congrArg (MvPolynomial.map (algebraMap QK 𝓚)) hab)
  rw [injective_iff_map_eq_zero]
  intro P hP0
  by_contra hP_nz
  let toZeroPoly : MvPolynomial (Fin (n + 1)) K →+* Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (Fin.cases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)))
  let fromZeroPoly : Polynomial (MvPolynomial (Fin n) K) →+* MvPolynomial (Fin (n + 1)) K :=
    Polynomial.eval₂RingHom (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)
  have hfrom_to : fromZeroPoly (toZeroPoly P) = P := by
    change (fromZeroPoly.comp toZeroPoly) P = RingHom.id _ P
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c => by simp [toZeroPoly, fromZeroPoly])
      (fun i => ?_)) P
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [toZeroPoly, fromZeroPoly]
    · simp [toZeroPoly, fromZeroPoly]
  let q : Polynomial (MvPolynomial (Fin n) K) := toZeroPoly P
  have hq_nz : q ≠ 0 := fun h0 => hP_nz (by
    rw [← hfrom_to]
    change fromZeroPoly q = 0
    rw [h0, map_zero])
  obtain ⟨e₀, he₀⟩ := Polynomial.support_nonempty.mpr hq_nz
  have hce₀ : q.coeff e₀ ≠ 0 := Polynomial.mem_support_iff.mp he₀
  have hex_α : ∃ α : Fin n → K, MvPolynomial.eval α (q.coeff e₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hce₀ (MvPolynomial.funext fun α => by rw [hall α, map_zero])
  rcases hex_α with ⟨α, hα⟩
  let specK : MvPolynomial (Fin n) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = j₀ then Polynomial.X else Polynomial.C (α j))
  let spec𝓚 : MvPolynomial (Fin n) 𝓚 →+* Polynomial 𝓚 :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = j₀ then Polynomial.X else Polynomial.C (algebraMap K 𝓚 (α j)))
  have hspec_comm : ∀ f : MvPolynomial (Fin n) K,
      spec𝓚 (MvPolynomial.map (algebraMap K 𝓚) f) = (specK f).map (algebraMap K 𝓚) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp [specK, spec𝓚]
    | add f₁ f₂ h1 h2 => simp [h1, h2]
    | mul_X f₁ j h1 =>
      simp only [map_mul, MvPolynomial.map_X, h1]
      congr 1
      dsimp only [specK, spec𝓚]
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      split_ifs <;> simp
  have hge₀_nz : specK (q.coeff e₀) ≠ 0 := fun h0 => by
    have hev : Polynomial.eval (α j₀) (specK (q.coeff e₀)) = MvPolynomial.eval α (q.coeff e₀) := by
      change (Polynomial.evalRingHom (α j₀)).comp specK (q.coeff e₀) = MvPolynomial.eval α (q.coeff e₀)
      refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c => by simp [specK]) (fun j => ?_)) _
      dsimp only [RingHom.comp_apply, specK]
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      split_ifs with hjj <;> simp [hjj]
    rw [h0, Polynomial.eval_zero] at hev
    exact hα hev.symm
  have hpsiK_eq : psiK P = Polynomial.eval₂
      (MvPolynomial.map (algebraMap K 𝓚))
      (- ∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) q := by
    conv_lhs => rw [← hfrom_to]
    change psiK (fromZeroPoly q) = _
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h1 h2 => simp [map_add, Polynomial.eval₂_add, h1, h2]
    | monomial e g =>
      dsimp only [fromZeroPoly]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
        Polynomial.eval₂_monomial]
      congr 1
      · change psiK (MvPolynomial.rename Fin.succ g) = MvPolynomial.map (algebraMap K 𝓚) g
        induction g using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.rename_C, MvPolynomial.map_C]
          dsimp only [psiK, psiA, RingHom.comp_apply]
          rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C,
            IsScalarTower.algebraMap_apply K QK 𝓚]
        | add g₁ g₂ hg1 hg2 => simp [map_add, hg1, hg2]
        | mul_X g₁ j hg1 =>
          rw [map_mul, MvPolynomial.rename_X, map_mul, map_mul, hg1, MvPolynomial.map_X]
          congr 1
          dsimp only [psiK, psiA, RingHom.comp_apply]
          rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, MvPolynomial.map_X]
      · congr 1
        dsimp only [psiK, psiA, RingHom.comp_apply]
        rw [MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  have hspec0 : spec𝓚 (psiK P) = 0 := by rw [hP0, map_zero]
  rw [hpsiK_eq, Polynomial.hom_eval₂] at hspec0
  let b : 𝓚 := ∑ j ∈ Finset.univ.erase j₀, algebraMap K 𝓚 (α j) * x j
  have hlin_spec : spec𝓚 (- ∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) =
      - (Polynomial.C (x j₀) * Polynomial.X + Polynomial.C b) := by
    rw [map_neg, map_sum]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    · dsimp only [spec𝓚]
      rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', if_pos rfl]
    · dsimp only [b]
      rw [map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      dsimp only [spec𝓚]
      rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', if_neg hne,
        ← Polynomial.C_mul, mul_comm]
  rw [hlin_spec] at hspec0

  let Snz : Finset ℕ := q.support.filter (fun e => specK (q.coeff e) ≠ 0)
  have hSnz_ne : Snz.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hge₀_nz⟩⟩
  obtain ⟨emax, hemax_mem, hemax⟩ := Snz.exists_max_image
    (fun e => (specK (q.coeff e)).natDegree + e) hSnz_ne
  let Mdeg : ℕ := (specK (q.coeff emax)).natDegree + emax
  have hsum_u : ∑ e ∈ Snz, ((specK (q.coeff e)).map (algebraMap K 𝓚)) *
      (- (Polynomial.C (x j₀) * Polynomial.X + Polynomial.C b)) ^ e = 0 := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hspec0
    simp only [RingHom.comp_apply, hspec_comm] at hspec0
    rw [← hspec0]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
    have h0 : specK (q.coeff e) = 0 := by
      by_contra hnz
      exact hnot (Finset.mem_filter.mpr ⟨he, hnz⟩)
    rw [h0, Polynomial.map_zero, zero_mul]
  have hterm_deg : ∀ e ∈ Snz,
      let fe := ((specK (q.coeff e)).map (algebraMap K 𝓚)) *
        (- (Polynomial.C (x j₀) * Polynomial.X + Polynomial.C b)) ^ e
      fe.natDegree = (specK (q.coeff e)).natDegree + e ∧
      fe.coeff ((specK (q.coeff e)).natDegree + e) =
        algebraMap K 𝓚 (specK (q.coeff e)).leadingCoeff * (- x j₀) ^ e := by
    intro e he
    have hge_nz : specK (q.coeff e) ≠ 0 := (Finset.mem_filter.mp he).2
    let p1 := (specK (q.coeff e)).map (algebraMap K 𝓚)
    let L1 : Polynomial 𝓚 := - (Polynomial.C (x j₀) * Polynomial.X + Polynomial.C b)
    have hp1_deg : p1.natDegree = (specK (q.coeff e)).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K 𝓚).injective _
    have hp1_lc : p1.leadingCoeff = algebraMap K 𝓚 (specK (q.coeff e)).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective (algebraMap K 𝓚).injective _
    have hp1_nz : p1 ≠ 0 := fun h0 => hge_nz (Polynomial.map_injective _ (algebraMap K 𝓚).injective
      (h0.trans (Polynomial.map_zero (algebraMap K 𝓚)).symm))
    have hL1_eq : L1 = Polynomial.C (- x j₀) * Polynomial.X + Polynomial.C (- b) := by
      dsimp only [L1]; rw [Polynomial.C_neg, Polynomial.C_neg]; ring
    have hL1_deg : L1.natDegree = 1 := by
      rw [hL1_eq, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr ht0)]
    have hL1_lc : L1.leadingCoeff = - x j₀ := by
      rw [Polynomial.leadingCoeff, hL1_deg, hL1_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        Polynomial.coeff_C_of_ne_zero one_ne_zero, mul_one, add_zero]
    have hL1_nz : L1 ≠ 0 := fun h0 => by
      have := hL1_lc; rw [h0, Polynomial.leadingCoeff_zero] at this
      exact neg_ne_zero.mpr ht0 this.symm
    have hpow_deg : (L1 ^ e).natDegree = e := by
      rw [Polynomial.natDegree_pow, hL1_deg, mul_one]
    have hpow_lc : (L1 ^ e).leadingCoeff = (- x j₀) ^ e := by
      rw [Polynomial.leadingCoeff_pow, hL1_lc]
    have hmul_deg : (p1 * L1 ^ e).natDegree = (specK (q.coeff e)).natDegree + e := by
      rw [Polynomial.natDegree_mul hp1_nz (pow_ne_zero e hL1_nz), hp1_deg, hpow_deg]
    refine ⟨hmul_deg, ?_⟩
    rw [← hmul_deg]
    change (p1 * L1 ^ e).leadingCoeff = _
    rw [Polynomial.leadingCoeff_mul, hp1_lc, hpow_lc]
  let Stop : Finset ℕ := Snz.filter (fun e => (specK (q.coeff e)).natDegree + e = Mdeg)
  have hem_top : emax ∈ Stop := Finset.mem_filter.mpr ⟨hemax_mem, rfl⟩
  let H : Polynomial K := ∑ e ∈ Stop,
    Polynomial.monomial e ((-1 : K) ^ e * (specK (q.coeff e)).leadingCoeff)
  have hH_nz : H ≠ 0 := by
    intro h0
    have hc := congrArg (fun f => f.coeff emax) h0
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single emax (fun e _ he => if_neg he) (fun h => absurd hem_top h),
      if_pos rfl] at hc
    have hge_nz : specK (q.coeff emax) ≠ 0 := (Finset.mem_filter.mp hemax_mem).2
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Polynomial.leadingCoeff_ne_zero.mpr hge_nz) hc
  have hH_ev : Polynomial.aeval (x j₀) H = 0 := by
    have hc0 := congrArg (fun f => f.coeff Mdeg) hsum_u
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc0
    have hStop_sub : Stop ⊆ Snz := Finset.filter_subset _ Snz
    have hc0' : ∑ e ∈ Stop,
        (((specK (q.coeff e)).map (algebraMap K 𝓚)) *
          (- (Polynomial.C (x j₀) * Polynomial.X + Polynomial.C b)) ^ e).coeff Mdeg = 0 := by
      rw [← hc0]
      refine Finset.sum_subset hStop_sub fun e he hnot => ?_
      have hne : (specK (q.coeff e)).natDegree + e ≠ Mdeg := fun h =>
        hnot (Finset.mem_filter.mpr ⟨he, h⟩)
      have hlt : (specK (q.coeff e)).natDegree + e < Mdeg :=
        lt_of_le_of_ne (hemax e he) hne
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [(hterm_deg e he).1]
      exact hlt
    simp only [H, map_sum, Polynomial.aeval_monomial]
    rw [← hc0']
    refine Finset.sum_congr rfl fun e he => ?_
    have heSnz : e ∈ Snz := (Finset.mem_filter.mp he).1
    have heEq : (specK (q.coeff e)).natDegree + e = Mdeg := (Finset.mem_filter.mp he).2
    rw [← heEq, (hterm_deg e heSnz).2, map_mul, map_pow, map_neg, map_one]
    have hneg_pow : (- x j₀) ^ e = (-1 : 𝓚) ^ e * x j₀ ^ e := by
      rw [← mul_pow]; congr 1; ring
    rw [hneg_pow]; ring
  have halg : IsAlgebraic K (x j₀) := ⟨H, hH_nz, hH_ev⟩
  exact hj₀ (mem_range_of_isAlgebraic_algClosed halg)

noncomputable def univLinForm (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1)) K) :=
  MvPolynomial.C (MvPolynomial.X 0) +
    ∑ j : Fin n, MvPolynomial.C (MvPolynomial.X j.succ) * MvPolynomial.X j

noncomputable def psiSA {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1)) K) →+*
      MvPolynomial (Fin n) (MvPolynomial (Fin n) K ⧸ I) :=
  MvPolynomial.eval₂Hom (psiA I)
    (fun i : Fin n => MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i)))

lemma psiSA_map_C {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    psiSA I (MvPolynomial.map (MvPolynomial.C : K →+* MvPolynomial (Fin (n + 1)) K) p) =
      MvPolynomial.C (Ideal.Quotient.mk I p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C]
    dsimp only [psiSA, psiA]
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    rfl
  | add p₁ p₂ h1 h2 =>
    rw [map_add, map_add, h1, h2, ← map_add, ← map_add]
  | mul_X p₁ i h1 =>
    rw [map_mul, MvPolynomial.map_X, map_mul, h1]
    dsimp only [psiSA]
    rw [MvPolynomial.eval₂Hom_X', ← MvPolynomial.C_mul, ← map_mul]

lemma psiSA_surjective {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    Function.Surjective (psiSA I) := fun G => by
  induction G using MvPolynomial.induction_on with
  | C q =>
    rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
    exact ⟨MvPolynomial.map (MvPolynomial.C : K →+* MvPolynomial (Fin (n + 1)) K) p,
      psiSA_map_C I p⟩
  | add G₁ G₂ h1 h2 =>
    rcases h1 with ⟨F₁, rfl⟩; rcases h2 with ⟨F₂, rfl⟩
    exact ⟨F₁ + F₂, map_add _ _ _⟩
  | mul_X G₁ j h1 =>
    rcases h1 with ⟨F₁, rfl⟩
    refine ⟨F₁ * MvPolynomial.C (MvPolynomial.X j.succ), ?_⟩
    rw [map_mul]
    congr 1
    dsimp only [psiSA, psiA]
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Fin.cases_succ]

set_option maxHeartbeats 600000 in
lemma psiSA_ker_eq_span {K : Type*} [Field K] {n m : ℕ}
    (r' : Fin m → MvPolynomial (Fin n) K)
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : Ideal.span (Set.range r') = I) :
    let A := MvPolynomial (Fin (n + 1)) K
    let h0 : Fin (m + 1) → MvPolynomial (Fin n) A :=
      Matrix.vecCons (univLinForm K n)
        (fun i => MvPolynomial.map (MvPolynomial.C : K →+* A) (r' i))
    RingHom.ker (psiSA I) = Ideal.span (Set.range h0) := by
  classical
  intro A h0
  let JA : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range h0)
  have hL_mem : univLinForm K n ∈ JA := Ideal.subset_span ⟨0, by simp [h0]⟩
  have hr_mem : ∀ i : Fin m, MvPolynomial.map (MvPolynomial.C : K →+* A) (r' i) ∈ JA :=
    fun i => Ideal.subset_span ⟨i.succ, by simp [h0]⟩
  have hI_mem : ∀ p ∈ I, MvPolynomial.map (MvPolynomial.C : K →+* A) p ∈ JA := fun p hp => by
    rw [← hI] at hp
    refine Submodule.span_induction
      (by rintro _ ⟨i, rfl⟩; exact hr_mem i)
      (by simp [JA.zero_mem])
      (fun x y _ _ hx hy => by rw [map_add]; exact JA.add_mem hx hy)
      (fun f x _ hx => by rw [smul_eq_mul, map_mul]; exact JA.mul_mem_left _ hx) hp
  let swapVars : MvPolynomial (Fin n) (MvPolynomial (Fin n) K) →+* MvPolynomial (Fin n) A :=
    MvPolynomial.eval₂Hom (MvPolynomial.map (MvPolynomial.C : K →+* A))
      (fun j : Fin n => MvPolynomial.C (MvPolynomial.X j.succ))
  let elimT0_to_swap : A →+* MvPolynomial (Fin n) (MvPolynomial (Fin n) K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (Fin.cases (- ∑ j : Fin n, MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.X j)
        MvPolynomial.X)
  let elimSA_to_swap : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) (MvPolynomial (Fin n) K) :=
    MvPolynomial.eval₂Hom elimT0_to_swap (fun i => MvPolynomial.C (MvPolynomial.X i))
  have hdiff_A : ∀ a : A, MvPolynomial.C a - swapVars (elimT0_to_swap a) ∈ JA := fun a => by
    induction a using MvPolynomial.induction_on with
    | C c =>
      dsimp only [elimT0_to_swap, swapVars]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        MvPolynomial.map_C, sub_self]
      exact JA.zero_mem
    | add a₁ a₂ h1 h2 =>
      have : MvPolynomial.C (a₁ + a₂) - swapVars (elimT0_to_swap (a₁ + a₂)) =
          (MvPolynomial.C a₁ - swapVars (elimT0_to_swap a₁)) +
          (MvPolynomial.C a₂ - swapVars (elimT0_to_swap a₂)) := by
        simp only [map_add]; ring
      rw [this]; exact JA.add_mem h1 h2
    | mul_X a₁ k h1 =>
      have hXk : MvPolynomial.C (MvPolynomial.X k : A) -
          swapVars (elimT0_to_swap (MvPolynomial.X k)) ∈ JA := by
        refine Fin.cases ?_ (fun j => ?_) k
        · dsimp only [elimT0_to_swap]
          rw [MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_neg, map_sum, sub_neg_eq_add]
          have heq : MvPolynomial.C (MvPolynomial.X 0 : A) +
              ∑ x : Fin n, swapVars (MvPolynomial.C (MvPolynomial.X x) * MvPolynomial.X x) =
              univLinForm K n := by
            dsimp only [univLinForm, swapVars]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.map_X,
              MvPolynomial.eval₂Hom_X', mul_comm]
          rw [heq]; exact hL_mem
        · dsimp only [elimT0_to_swap, swapVars]
          rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, MvPolynomial.eval₂Hom_X', sub_self]
          exact JA.zero_mem
      have hsplit : MvPolynomial.C (a₁ * MvPolynomial.X k) -
          swapVars (elimT0_to_swap (a₁ * MvPolynomial.X k)) =
          MvPolynomial.C a₁ * (MvPolynomial.C (MvPolynomial.X k) -
            swapVars (elimT0_to_swap (MvPolynomial.X k))) +
          swapVars (elimT0_to_swap (MvPolynomial.X k)) *
            (MvPolynomial.C a₁ - swapVars (elimT0_to_swap a₁)) := by
        simp only [map_mul]; ring
      rw [hsplit]; exact JA.add_mem (JA.mul_mem_left _ hXk) (JA.mul_mem_left _ h1)
  have hdiff_all : ∀ H : MvPolynomial (Fin n) A, H - swapVars (elimSA_to_swap H) ∈ JA := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a =>
      dsimp only [elimSA_to_swap]
      rw [MvPolynomial.eval₂Hom_C]
      exact hdiff_A a
    | add F₁ F₂ h1 h2 =>
      have : (F₁ + F₂) - swapVars (elimSA_to_swap (F₁ + F₂)) =
          (F₁ - swapVars (elimSA_to_swap F₁)) + (F₂ - swapVars (elimSA_to_swap F₂)) := by
        simp only [map_add]; ring
      rw [this]; exact JA.add_mem h1 h2
    | mul_X F₁ i h1 =>
      have hXi : swapVars (elimSA_to_swap (MvPolynomial.X i)) = MvPolynomial.X i := by
        dsimp only [elimSA_to_swap, swapVars]
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.map_X]
      have : F₁ * MvPolynomial.X i - swapVars (elimSA_to_swap (F₁ * MvPolynomial.X i)) =
          (F₁ - swapVars (elimSA_to_swap F₁)) * MvPolynomial.X i := by
        rw [map_mul, map_mul, hXi]; ring
      rw [this]; exact JA.mul_mem_right _ h1
  have hpsi_swap : ∀ G : MvPolynomial (Fin n) (MvPolynomial (Fin n) K),
      psiSA I (swapVars G) = MvPolynomial.map (Ideal.Quotient.mk I) G := fun G => by
    change (psiSA I).comp swapVars G = MvPolynomial.map (Ideal.Quotient.mk I) G
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun p => ?_) (fun j => ?_)) G
    · dsimp only [RingHom.comp_apply, swapVars]
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      exact psiSA_map_C I p
    · dsimp only [RingHom.comp_apply, swapVars, psiSA, psiA]
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Fin.cases_succ, MvPolynomial.map_X]
  have hJA_le : JA ≤ RingHom.ker (psiSA I) := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    show psiSA I (h0 k) = 0
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [h0, Matrix.cons_val_zero, univLinForm, map_add, map_sum, map_mul]
      dsimp only [psiSA, psiA]
      simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Fin.cases_zero,
        Fin.cases_succ]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · simp only [h0, Matrix.cons_val_succ]
      rw [psiSA_map_C I (r' i),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.subset_span ⟨i, rfl⟩), map_zero]
  apply le_antisymm
  · intro F hF
    have hF0 : psiSA I F = 0 := hF
    have hdiff_F := hdiff_all F
    let G := elimSA_to_swap F
    have hG0 : MvPolynomial.map (Ideal.Quotient.mk I) G = 0 := by
      rw [← hpsi_swap G]
      have hd : psiSA I (F - swapVars G) = 0 := hJA_le hdiff_F
      rw [map_sub] at hd
      exact (sub_eq_zero.mp hd).symm.trans hF0
    have hG_JA : swapVars G ∈ JA := by
      rw [MvPolynomial.as_sum G, map_sum]
      refine JA.sum_mem fun u _ => ?_
      have hcu : G.coeff u ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
        have := congrArg (MvPolynomial.coeff u) hG0
        simpa [MvPolynomial.coeff_map] using this)
      rw [MvPolynomial.monomial_eq, map_mul]
      refine JA.mul_mem_right _ ?_
      dsimp only [swapVars]
      rw [MvPolynomial.eval₂Hom_C]
      exact hI_mem (G.coeff u) hcu
    have hsum := JA.add_mem hdiff_F hG_JA
    rwa [sub_add_cancel] at hsum
  · exact hJA_le

lemma mvPoly_frob_slice_decomp {K : Type*} [Field K] [IsAlgClosed K]
    (p : ℕ) (hp : p.Prime) [CharP K p] {m : ℕ}
    (P : MvPolynomial (Fin m) K) :
    ∃ slice : (Fin m → Fin p) → MvPolynomial (Fin m) K,
      P = ∑ r : Fin m → Fin p, (slice r) ^ p * ∏ i : Fin m, MvPolynomial.X i ^ (r i).1 ∧
      (∀ r, slice r = 0 → True) ∧
      ((∀ r, slice r = 0) → P = 0) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar K p := .prime hp
  haveI : CharP (MvPolynomial (Fin m) K) p := inferInstance
  haveI : ExpChar (MvPolynomial (Fin m) K) p := .prime hp
  let modExp : (Fin m →₀ ℕ) → (Fin m → Fin p) := fun σ i => ⟨σ i % p, Nat.mod_lt _ hp.pos⟩
  let divExp : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun σ => Finsupp.equivFunOnFinite.symm (fun i => σ i / p)
  let slice : (Fin m → Fin p) → MvPolynomial (Fin m) K := fun r =>
    ∑ σ ∈ P.support.filter (fun σ => modExp σ = r),
      MvPolynomial.monomial (divExp σ) ((frobeniusEquiv K p).symm (P.coeff σ))
  have hterm : ∀ (r : Fin m → Fin p) (σ : Fin m →₀ ℕ), modExp σ = r →
      (MvPolynomial.monomial (divExp σ) ((frobeniusEquiv K p).symm (P.coeff σ))) ^ p *
        (∏ i : Fin m, MvPolynomial.X i ^ (r i).1) =
      MvPolynomial.monomial σ (P.coeff σ) := fun r σ hmod => by
    rw [MvPolynomial.monomial_pow]
    have hc : ((frobeniusEquiv K p).symm (P.coeff σ)) ^ p = P.coeff σ :=
      (frobeniusEquiv K p).apply_symm_apply (P.coeff σ)
    rw [hc]
    have hprodX : (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ (r i).1) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (r i).1)) (1 : K) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      have h0 : (Finsupp.equivFunOnFinite.symm (fun j => (r j).1)) i = 0 :=
        Finsupp.notMem_support_iff.mp hi
      rw [h0, pow_zero]
    rw [hprodX, MvPolynomial.monomial_mul, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (P.coeff σ)) ?_
    ext i
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    change p * (σ i / p) + (r i).1 = σ i
    have hri : (r i).1 = σ i % p := (congrArg Fin.val (congrFun hmod i)).symm
    rw [hri]
    exact Nat.div_add_mod (σ i) p
  have hdecomp : P = ∑ r : Fin m → Fin p, (slice r) ^ p *
      ∏ i : Fin m, MvPolynomial.X i ^ (r i).1 := by
    have hsum_pow : ∀ r, (slice r) ^ p =
        ∑ σ ∈ P.support.filter (fun σ => modExp σ = r),
          (MvPolynomial.monomial (divExp σ) ((frobeniusEquiv K p).symm (P.coeff σ))) ^ p :=
      fun r => map_sum (frobenius (MvPolynomial (Fin m) K) p) _ _
    simp_rw [hsum_pow, Finset.sum_mul]
    have hpart : (∑ r : Fin m → Fin p, ∑ σ ∈ P.support.filter (fun σ => modExp σ = r),
        (MvPolynomial.monomial (divExp σ) ((frobeniusEquiv K p).symm (P.coeff σ))) ^ p *
          ∏ i : Fin m, MvPolynomial.X i ^ (r i).1) =
        ∑ r : Fin m → Fin p, ∑ σ ∈ P.support.filter (fun σ => modExp σ = r),
          MvPolynomial.monomial σ (P.coeff σ) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ hσ =>
        hterm r σ (Finset.mem_filter.mp hσ).2
    rw [hpart, ← Finset.sum_biUnion]
    · have hbi : Finset.univ.biUnion (fun r => P.support.filter (fun σ => modExp σ = r)) =
          P.support := by
        ext σ; simp
      rw [hbi]
      exact MvPolynomial.as_sum P
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
        hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
  refine ⟨slice, hdecomp, fun _ _ => trivial, fun hall => ?_⟩
  rw [hdecomp]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [hall r, zero_pow hp.ne_zero, zero_mul]

set_option maxHeartbeats 800000 in
lemma linearIndepOn_pow_generic_hyperplane {K : Type u} [Field K] [IsAlgClosed K]
    (p : ℕ) (hp : p.Prime) [CharP K p] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hdim : 1 < ringKrullDim (MvPolynomial (Fin n) K ⧸ I)) :
    let A := MvPolynomial (Fin (n + 1)) K
    let LA := FractionRing A
    let QK := MvPolynomial (Fin n) K ⧸ I
    let B := MvPolynomial (Fin n) QK
    let M := FractionRing B
    let gA : A →+* M := (algebraMap B M).comp (psiA I)
    let hpsi_u : ∀ s : nonZeroDivisors A, IsUnit (gA s.1) := fun s =>
      isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective B M)
        (mem_nonZeroDivisors_of_ne_zero (fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp s.2
          (psiA_injective I hdim (h0.trans (map_zero _).symm)))))
    let psiL : LA →+* M := IsLocalization.lift (M := nonZeroDivisors A) hpsi_u
    letI : Algebra LA M := psiL.toAlgebra
    ∀ s : Finset M, LinearIndepOn LA _root_.id (s : Set M) →
      LinearIndepOn LA (· ^ p) (s : Set M) := by
  classical
  intro A LA QK B M gA hpsi_u psiL s hs
  letI : Algebra LA M := psiL.toAlgebra
  have halg_LA : (algebraMap LA M : LA →+* M) = psiL := rfl
  haveI : Fact p.Prime := ⟨hp⟩
  let 𝓚 := FractionRing QK
  haveI : CharP QK p := CharP.of_ringHom_of_ne_zero (algebraMap K QK) p hp.ne_zero
  haveI : CharP 𝓚 p := CharP.of_ringHom_of_ne_zero (algebraMap K 𝓚) p hp.ne_zero
  haveI : ExpChar 𝓚 p := .prime hp
  haveI : CharP B p := inferInstance
  haveI : CharP M p := CharP.of_ringHom_of_ne_zero (algebraMap B M) p hp.ne_zero
  haveI : ExpChar M p := .prime hp
  let x : Fin n → 𝓚 := fun j => algebraMap QK 𝓚 (Ideal.Quotient.mk I (MvPolynomial.X j))
  obtain ⟨_, j₀, hj₀⟩ := exists_coord_not_pow_p p hp I hdim
  let SK := MvPolynomial (Fin n) 𝓚
  let MK := FractionRing SK
  let bToSK : B →+* SK := MvPolynomial.map (algebraMap QK 𝓚)
  have hbToSK_inj : Function.Injective bToSK :=
    MvPolynomial.map_injective _ (IsFractionRing.injective QK 𝓚)
  let gB : B →+* MK := (algebraMap SK MK).comp bToSK
  have hBMK_u : ∀ t : nonZeroDivisors B, IsUnit (gB t.1) := fun t =>
    isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective SK MK)
      (mem_nonZeroDivisors_of_ne_zero (fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp t.2
        (hbToSK_inj (h0.trans (map_zero _).symm)))))
  let mToMK : M →+* MK := IsLocalization.lift (M := nonZeroDivisors B) hBMK_u
  have hmToMK_eq : ∀ b : B, mToMK (algebraMap B M b) = algebraMap SK MK (bToSK b) :=
    IsLocalization.lift_eq (M := nonZeroDivisors B) hBMK_u
  have hpsiL_eq : ∀ a : A, psiL (algebraMap A LA a) = algebraMap B M (psiA I a) :=
    IsLocalization.lift_eq (M := nonZeroDivisors A) hpsi_u

  rw [linearIndepOn_finset_iff] at hs ⊢
  intro g hg

  have hdenA : ∀ y : M, ∃ (num den : A), den ≠ 0 ∧
      algebraMap A LA den * g y = algebraMap A LA num := fun y => by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) (g y)
    exact ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, by rwa [mul_comm]⟩
  choose numA denA hdenA_nz hdenA_eq using hdenA
  let DA : A := ∏ y ∈ s, denA y
  have hDA_nz : DA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hdenA_nz y
  let PA : M → A := fun y => (∏ z ∈ s.erase y, denA z) * numA y
  have hPA_eq : ∀ y ∈ s, algebraMap A LA (PA y) = algebraMap A LA DA * g y := fun y hy => by
    dsimp only [PA, DA]
    rw [← Finset.mul_prod_erase s denA hy]
    simp only [map_mul]
    rw [mul_comm (algebraMap A LA (denA y)), mul_assoc, hdenA_eq y]
  have hsum_PA : ∑ y ∈ s, algebraMap B M (psiA I (PA y)) * y ^ p = 0 := by
    have hmul := congrArg (psiL (algebraMap A LA DA) * ·) hg
    rw [Finset.mul_sum, mul_zero] at hmul
    rw [← hmul]
    refine Finset.sum_congr (M := M) rfl fun y hy => ?_
    change algebraMap B M (psiA I (PA y)) * y ^ p =
      psiL (algebraMap A LA DA) * (psiL (g y) * y ^ p)
    rw [← mul_assoc, ← map_mul psiL, ← hPA_eq y hy, hpsiL_eq]

  choose slicey hPA_decomp _ hPA_zero using fun y : M => mvPoly_frob_slice_decomp p hp (PA y)
  let z : (Fin (n + 1) → Fin p) → M := fun r =>
    ∑ y ∈ s, algebraMap B M (psiA I (slicey y r)) * y
  have hz_eq : ∑ r : Fin (n + 1) → Fin p,
      (z r) ^ p * algebraMap B M (psiA I (∏ i : Fin (n + 1), MvPolynomial.X i ^ (r i).1)) = 0 := by
    have h1 : ∀ y ∈ s, algebraMap B M (psiA I (PA y)) * y ^ p =
        ∑ r : Fin (n + 1) → Fin p,
          (algebraMap B M (psiA I (slicey y r)) * y) ^ p *
            algebraMap B M (psiA I (∏ i : Fin (n + 1), MvPolynomial.X i ^ (r i).1)) :=
      fun y _ => by
        conv_lhs => rw [hPA_decomp y]
        simp only [map_sum, map_mul, map_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring
    have h2 : (∑ y ∈ s, ∑ r : Fin (n + 1) → Fin p,
        (algebraMap B M (psiA I (slicey y r)) * y) ^ p *
          algebraMap B M (psiA I (∏ i : Fin (n + 1), MvPolynomial.X i ^ (r i).1))) = 0 := by
      rw [← hsum_PA]
      exact Finset.sum_congr rfl fun y hy => (h1 y hy).symm
    rw [Finset.sum_comm] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    dsimp only [z]
    exact map_sum (frobenius M p) _ _

  suffices hz_all : ∀ r, z r = 0 by
    intro y hy
    have hPAy0 : PA y = 0 := hPA_zero y fun r => by
      have hzr := hz_all r
      dsimp only [z] at hzr
      have hlin : ∑ w ∈ s, algebraMap A LA (slicey w r) • w = 0 := by
        simpa only [Algebra.smul_def, halg_LA, hpsiL_eq] using hzr
      have h0 := hs _ hlin y hy
      exact IsFractionRing.injective A LA (h0.trans (map_zero _).symm)
    have h0 := hPA_eq y hy
    rw [hPAy0, map_zero] at h0
    have hDA_LA : algebraMap A LA DA ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A LA)).mpr hDA_nz
    exact (mul_eq_zero.mp h0.symm).resolve_left hDA_LA

  have hz_MK : ∑ r : Fin (n + 1) → Fin p,
      (mToMK (z r)) ^ p *
        algebraMap SK MK
          ((- ∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) ^ (r 0).1 *
            ∏ j : Fin n, MvPolynomial.X j ^ (r j.succ).1) = 0 := by
    have hm := congrArg mToMK hz_eq
    simp only [map_sum, map_mul, map_pow, map_zero, hmToMK_eq] at hm
    rw [← hm]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    rw [Fin.prod_univ_succ]
    simp only [map_mul, map_pow, map_prod]
    congr 1
    · congr 1
      dsimp only [bToSK, psiA]
      rw [MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_neg, map_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      dsimp only [bToSK, psiA]
      rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, MvPolynomial.map_X]

  have hdenSK : ∀ r : Fin (n + 1) → Fin p, ∃ (num den : SK), den ≠ 0 ∧
      algebraMap SK MK den * mToMK (z r) = algebraMap SK MK num := fun r => by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.surj (nonZeroDivisors SK) (mToMK (z r))
    exact ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, by rwa [mul_comm]⟩
  choose numS denS hdenS_nz hdenS_eq using hdenSK
  let DS : SK := ∏ r : Fin (n + 1) → Fin p, denS r
  have hDS_nz : DS ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hdenS_nz r
  let ZS : (Fin (n + 1) → Fin p) → SK :=
    fun r => (∏ t ∈ Finset.univ.erase r, denS t) * numS r
  have hZS_eq : ∀ r, algebraMap SK MK (ZS r) = algebraMap SK MK DS * mToMK (z r) := fun r => by
    dsimp only [ZS, DS]
    rw [← Finset.mul_prod_erase Finset.univ denS (Finset.mem_univ r)]
    simp only [map_mul]
    rw [mul_comm (algebraMap SK MK (denS r)), mul_assoc, hdenS_eq r]
  have hpoly_SK : ∑ r : Fin (n + 1) → Fin p,
      (ZS r) ^ p *
        ((- ∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) ^ (r 0).1 *
          ∏ j : Fin n, MvPolynomial.X j ^ (r j.succ).1) = 0 := by
    apply IsFractionRing.injective SK MK
    rw [map_zero, map_sum]
    have hmul := congrArg ((algebraMap SK MK DS) ^ p * ·) hz_MK
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hZS_eq r, mul_pow, mul_assoc]

  let Frob := (frobenius 𝓚 p).fieldRange
  let SF := MvPolynomial (Fin n) Frob
  let EF := FractionRing SF
  have hSF_inj : Function.Injective (MvPolynomial.map Frob.subtype : SF →+* SK) :=
    MvPolynomial.map_injective _ Frob.subtype_injective
  let gSF : SF →+* MK := (algebraMap SK MK).comp (MvPolynomial.map Frob.subtype)
  have hEF_u : ∀ t : nonZeroDivisors SF, IsUnit (gSF t.1) := fun t =>
    isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective SK MK)
      (mem_nonZeroDivisors_of_ne_zero (fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp t.2
        (hSF_inj (h0.trans (map_zero _).symm)))))
  let efToMK : EF →+* MK := IsLocalization.lift (M := nonZeroDivisors SF) hEF_u
  have hefToMK_eq : ∀ q : SF,
      efToMK (algebraMap SF EF q) = algebraMap SK MK (MvPolynomial.map Frob.subtype q) :=
    IsLocalization.lift_eq (M := nonZeroDivisors SF) hEF_u
  letI : Algebra EF MK := efToMK.toAlgebra
  haveI : CharP Frob p := ⟨fun k => by
    rw [← map_eq_zero_iff Frob.subtype Frob.subtype_injective, map_natCast,
      CharP.cast_eq_zero_iff 𝓚 p]⟩
  haveI : CharP SF p := inferInstance
  haveI : CharP EF p := CharP.of_ringHom_of_ne_zero (algebraMap SF EF) p hp.ne_zero
  let θ_SK : SK := - ∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j
  let θ_MK : MK := algebraMap SK MK θ_SK
  have hθ_not_EF : θ_MK ∉ Set.range (algebraMap EF MK) := by
    rintro ⟨w, hw⟩
    obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors SF) w
    have hQ_nz : Q.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q.2
    have h1 := congrArg efToMK hPQ
    rw [map_mul] at h1
    change algebraMap EF MK w * efToMK (algebraMap SF EF Q.1) = efToMK (algebraMap SF EF P) at h1
    rw [hw, hefToMK_eq, hefToMK_eq, mul_comm, ← map_mul] at h1
    exact not_linear_form_mem_frob_mvPoly p x j₀ hj₀ P Q.1 hQ_nz
      (IsFractionRing.injective SK MK h1)
  have hθ_pow_EF : ∃ a : EF, algebraMap EF MK a = θ_MK ^ p := by
    let θp_SF : SF := (-1 : SF) ^ p * ∑ j : Fin n,
      MvPolynomial.C ⟨(x j) ^ p, ⟨x j, rfl⟩⟩ * MvPolynomial.X j ^ p
    refine ⟨algebraMap SF EF θp_SF, ?_⟩
    change efToMK (algebraMap SF EF θp_SF) = (algebraMap SK MK θ_SK) ^ p
    rw [hefToMK_eq, ← map_pow]
    congr 1
    dsimp only [θp_SF, θ_SK]
    have hneg : (- ∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) ^ p =
        (-1 : SK) ^ p * (∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) ^ p := by
      rw [← mul_pow]; congr 1; ring
    haveI : CharP SK p := inferInstance
    haveI : ExpChar SK p := .prime hp
    rw [hneg, show (∑ j : Fin n, MvPolynomial.C (x j) * MvPolynomial.X j) ^ p =
      ∑ j : Fin n, (MvPolynomial.C (x j) * MvPolynomial.X j) ^ p from
      map_sum (frobenius SK p) _ _]
    simp only [map_mul, map_pow, map_neg, map_one, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change MvPolynomial.C ((x j) ^ p) = (MvPolynomial.C (x j)) ^ p
    exact map_pow MvPolynomial.C (x j) p

  let ZSF : (Fin (n + 1) → Fin p) → SF := fun r =>
    ∑ σ ∈ (ZS r).support,
      MvPolynomial.monomial (p • σ) ⟨((ZS r).coeff σ) ^ p, ⟨(ZS r).coeff σ, rfl⟩⟩
  have hZSF_map : ∀ r, MvPolynomial.map Frob.subtype (ZSF r) = (ZS r) ^ p := fun r => by
    haveI : CharP SK p := inferInstance
    haveI : ExpChar SK p := .prime hp
    conv_rhs => rw [MvPolynomial.as_sum (ZS r)]
    rw [show (∑ σ ∈ (ZS r).support, MvPolynomial.monomial σ ((ZS r).coeff σ)) ^ p =
        ∑ σ ∈ (ZS r).support, (MvPolynomial.monomial σ ((ZS r).coeff σ)) ^ p from
      map_sum (frobenius SK p) _ _]
    dsimp only [ZSF]
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.monomial_pow]; rfl
  let G_SF : Fin p → SF := fun r₀ =>
    ∑ r' : Fin n → Fin p,
      ZSF (Fin.cases r₀ r') * ∏ j : Fin n, MvPolynomial.X j ^ (r' j).1
  have hsum_G : ∑ r₀ : Fin p, algebraMap EF MK (algebraMap SF EF (G_SF r₀)) * θ_MK ^ r₀.1 = 0 := by
    have h1 : ∀ r₀ : Fin p,
        algebraMap EF MK (algebraMap SF EF (G_SF r₀)) * θ_MK ^ r₀.1 =
        algebraMap SK MK ((MvPolynomial.map Frob.subtype (G_SF r₀)) * θ_SK ^ r₀.1) := fun r₀ => by
      change efToMK (algebraMap SF EF (G_SF r₀)) * (algebraMap SK MK θ_SK) ^ r₀.1 = _
      rw [hefToMK_eq, ← map_pow, ← map_mul]
    simp_rw [h1, ← map_sum]
    rw [← map_zero (algebraMap SK MK)]
    refine congrArg (algebraMap SK MK) ?_
    rw [← hpoly_SK]

    let eFin : (Fin p × (Fin n → Fin p)) ≃ (Fin (n + 1) → Fin p) :=
      { toFun := fun pr => Fin.cases pr.1 pr.2
        invFun := fun r => (r 0, fun j => r j.succ)
        left_inv := fun ⟨r₀, r'⟩ => Prod.ext (by simp) (funext fun j => by simp)
        right_inv := fun r => funext fun i => Fin.cases (by simp) (fun j => by simp) i }
    have heFin : ∀ r₀ r', eFin (r₀, r') = Fin.cases r₀ r' := fun _ _ => rfl
    rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    dsimp only [G_SF]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [heFin r₀ r']
    dsimp only
    rw [Fin.cases_zero, map_mul, hZSF_map, map_prod]
    simp_rw [Fin.cases_succ, map_pow, MvPolynomial.map_X]
    change ((ZS (Fin.cases r₀ r')) ^ p * ∏ j : Fin n, (MvPolynomial.X j : SK) ^ (r' j).1) *
        θ_SK ^ r₀.1 =
      (ZS (Fin.cases r₀ r')) ^ p *
        (θ_SK ^ r₀.1 * ∏ j : Fin n, (MvPolynomial.X j : SK) ^ (r' j).1)
    rw [mul_assoc, mul_comm (∏ j : Fin n, (MvPolynomial.X j : SK) ^ (r' j).1) (θ_SK ^ r₀.1)]
  have hG_zero := capelli_pow_prime_linIndep p hp hθ_not_EF hθ_pow_EF
    (fun r₀ => algebraMap SF EF (G_SF r₀)) hsum_G

  intro r
  have hGSF0 : G_SF (r 0) = 0 := IsFractionRing.injective SF EF
    ((hG_zero (r 0)).trans (map_zero _).symm)
  let r'₀ : Fin n → Fin p := fun j => r j.succ
  have hr_eq : Fin.cases (r 0) r'₀ = r := funext fun i => Fin.cases rfl (fun _ => rfl) i
  have hZS0 : ZS r = 0 := by
    ext σ
    rw [MvPolynomial.coeff_zero]
    let σ' : Fin n →₀ ℕ := p • σ + Finsupp.equivFunOnFinite.symm (fun j => (r'₀ j).1)
    have hc0 := congrArg (fun f => (MvPolynomial.coeff σ' f : 𝓚))
      (congrArg (MvPolynomial.map Frob.subtype) hGSF0)
    simp only [G_SF, map_sum, map_mul, map_prod, map_pow, MvPolynomial.map_X, hZSF_map,
      MvPolynomial.coeff_sum] at hc0
    rw [Finset.sum_eq_single r'₀] at hc0
    · rw [hr_eq] at hc0
      have hprodX : (∏ j : Fin n, (MvPolynomial.X j : SK) ^ (r'₀ j).1) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j => (r'₀ j).1)) (1 : 𝓚) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        have h0 : (Finsupp.equivFunOnFinite.symm (fun u => (r'₀ u).1)) j = 0 :=
          Finsupp.notMem_support_iff.mp hj
        rw [h0, pow_zero]
      rw [← hZSF_map r, hprodX] at hc0
      dsimp only [ZSF] at hc0
      rw [map_sum, Finset.sum_mul, MvPolynomial.coeff_sum] at hc0
      by_cases hσ : σ ∈ (ZS r).support
      · rw [Finset.sum_eq_single σ] at hc0
        · rw [MvPolynomial.map_monomial, MvPolynomial.monomial_mul, mul_one,
            MvPolynomial.coeff_monomial, if_pos rfl] at hc0
          exact eq_zero_of_pow_eq_zero hc0
        · intro τ _ hτ
          rw [MvPolynomial.map_monomial, MvPolynomial.monomial_mul, mul_one,
            MvPolynomial.coeff_monomial, if_neg]
          intro hστ
          apply hτ
          ext j
          have hj := congrArg (fun f => f j) hστ
          dsimp only [σ'] at hj
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul] at hj
          exact Nat.mul_left_cancel hp.pos (Nat.add_right_cancel hj)
        · intro hns; exact absurd hσ hns
      · exact MvPolynomial.notMem_support_iff.mp hσ
    · intro r' _ hne
      have hprodX : (∏ j : Fin n, (MvPolynomial.X j : SK) ^ (r' j).1) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j => (r' j).1)) (1 : 𝓚) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        have h0 : (Finsupp.equivFunOnFinite.symm (fun u => (r' u).1)) j = 0 :=
          Finsupp.notMem_support_iff.mp hj
        rw [h0, pow_zero]
      rw [← hZSF_map (Fin.cases (r 0) r'), hprodX]
      dsimp only [ZSF]
      rw [map_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun τ _ => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.monomial_mul, mul_one,
        MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hne
      refine funext fun j => Fin.ext ?_
      have hj := congrArg (fun f => f j % p) heq
      dsimp only [σ'] at hj
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul] at hj
      change (p * τ j + (r' j).1) % p = (p * σ j + (r'₀ j).1) % p at hj
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (r' j).2, Nat.mod_eq_of_lt (r'₀ j).2] at hj
      exact hj
    · intro h; exact absurd (Finset.mem_univ r'₀) h
  have h0 := hZS_eq r
  rw [hZS0, map_zero] at h0
  have hDS_MK : algebraMap SK MK DS ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective SK MK)).mpr hDS_nz
  have hm0 : mToMK (z r) = 0 := (mul_eq_zero.mp h0.symm).resolve_left hDS_MK
  exact mToMK.injective (hm0.trans (map_zero _).symm)

lemma clear_denom_mvPoly_local {A σ : Type*} [CommRing A] [IsDomain A]
    (f : MvPolynomial σ (FractionRing A)) :
    ∃ (a : A) (g : MvPolynomial σ A), a ≠ 0 ∧
      MvPolynomial.C (algebraMap A (FractionRing A) a) * f =
        MvPolynomial.map (algebraMap A (FractionRing A)) g := by
  classical
  let K := FractionRing A
  have hden : ∀ s : σ →₀ ℕ, ∃ (r d : A), d ≠ 0 ∧
      algebraMap A K d * f.coeff s = algebraMap A K r := fun s => by
    obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) (f.coeff s)
    exact ⟨r, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, by rwa [mul_comm]⟩
  choose nr dn hdn hdeq using hden
  let a : A := ∏ s ∈ f.support, dn s
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hdn s
  have hmul : ∀ s ∈ f.support, ∃ c : A,
      algebraMap A K a * f.coeff s = algebraMap A K c := fun s hs => by
    rcases Finset.dvd_prod_of_mem dn hs with ⟨q, hq⟩
    refine ⟨q * nr s, ?_⟩
    change algebraMap A K (∏ i ∈ f.support, dn i) * _ = _
    rw [hq, map_mul, mul_comm (algebraMap A K (dn s)), mul_assoc, hdeq s, ← map_mul]
  choose ca hca using hmul
  refine ⟨a, ∑ s ∈ f.support, MvPolynomial.monomial s
    (if hs : s ∈ f.support then ca s hs else 0), ha0, ?_⟩
  ext s
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ f.support
  · rw [Finset.sum_eq_single s (fun t _ ht => if_neg ht) (fun h => absurd hs h),
      if_pos rfl, dif_pos hs, hca s hs]
  · rw [Finset.sum_eq_zero (fun t ht => if_neg (fun h : t = s => hs (h ▸ ht))),
      MvPolynomial.notMem_support_iff.mp hs, mul_zero, map_zero]

set_option maxHeartbeats 800000 in
lemma generic_hyperplane_sep_basis {K : Type u} [Field K] [IsAlgClosed K] {n m : ℕ}
    (r' : Fin m → MvPolynomial (Fin n) K)
    (hI_prime : (Ideal.span (Set.range r')).IsPrime)
    (hdim : 1 < ringKrullDim (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range r'))) :
    let A := MvPolynomial (Fin (n + 1)) K
    let LA := FractionRing A
    let h0 : Fin (m + 1) → MvPolynomial (Fin n) A :=
      Matrix.vecCons (univLinForm K n)
        (fun i => MvPolynomial.map (MvPolynomial.C : K →+* A) (r' i))
    let 𝔭 : Ideal (MvPolynomial (Fin n) LA) :=
      Ideal.span (Set.range fun s => MvPolynomial.map (algebraMap A LA) (h0 s))
    ∃ (_ : 𝔭.IsPrime) (k : ℕ) (hkn : k ≤ n) (π : Equiv.Perm (Fin n))
      (DE : Type u) (_ : Field DE)
      (ιBD : (MvPolynomial (Fin n) LA ⧸ Ideal.map (MvPolynomial.rename π).toRingHom 𝔭) →+* DE),
      Function.Injective ιBD ∧
      (∀ z : DE, ∃ b s, ιBD s ≠ 0 ∧ z * ιBD s = ιBD b) ∧
      (∀ r : MvPolynomial (Fin k) LA,
        firstMvEmb hkn r ∈ Ideal.map (MvPolynomial.rename π).toRingHom 𝔭 → r = 0) ∧
      ∃ (alg : Algebra (FractionRing (MvPolynomial (Fin k) LA)) DE),
        (∀ r : MvPolynomial (Fin k) LA,
          @algebraMap (FractionRing (MvPolynomial (Fin k) LA)) DE _ _ alg (algebraMap _ _ r) =
            ιBD (Ideal.Quotient.mk _ (firstMvEmb hkn r))) ∧
        @FiniteDimensional (FractionRing (MvPolynomial (Fin k) LA)) DE _ _ alg.toModule ∧
        @Algebra.IsSeparable (FractionRing (MvPolynomial (Fin k) LA)) DE _ _ alg := by
  classical
  intro A LA h0 𝔭
  let I : Ideal (MvPolynomial (Fin n) K) := Ideal.span (Set.range r')
  have _ : I.IsPrime := hI_prime
  let QK := MvPolynomial (Fin n) K ⧸ I
  let B := MvPolynomial (Fin n) QK
  let M := FractionRing B
  let gA : A →+* M := (algebraMap B M).comp (psiA I)
  have hpsi_u : ∀ s : nonZeroDivisors A, IsUnit (gA s.1) := fun s =>
    isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective B M)
      (mem_nonZeroDivisors_of_ne_zero (fun h0' => mem_nonZeroDivisors_iff_ne_zero.mp s.2
        (psiA_injective I hdim (h0'.trans (map_zero _).symm)))))
  let psiL : LA →+* M := IsLocalization.lift (M := nonZeroDivisors A) hpsi_u
  have hpsiL_eq : ∀ a : A, psiL (algebraMap A LA a) = algebraMap B M (psiA I a) :=
    IsLocalization.lift_eq (M := nonZeroDivisors A) hpsi_u
  letI : Algebra LA M := psiL.toAlgebra
  haveI : FaithfulSMul LA M := (faithfulSMul_iff_algebraMap_injective LA M).mpr psiL.injective
  let yM : Fin n → M :=
    fun i => algebraMap B M (MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i)))
  let psiSL : MvPolynomial (Fin n) LA →+* M := MvPolynomial.eval₂Hom psiL yM
  have hpsiSL_map : ∀ F : MvPolynomial (Fin n) A,
      psiSL (MvPolynomial.map (algebraMap A LA) F) = algebraMap B M (psiSA I F) := fun F => by
    change (psiSL.comp (MvPolynomial.map (algebraMap A LA))) F = ((algebraMap B M).comp (psiSA I)) F
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)) F
    · simp [psiSL, psiSA, hpsiL_eq]
    · simp [psiSL, psiSA, yM]
  have hker_psiSL : RingHom.ker psiSL = 𝔭 := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      obtain ⟨a, F, ha0, hF⟩ := clear_denom_mvPoly_local f
      have hpsiF : psiSA I F = 0 := by
        apply IsFractionRing.injective B M
        rw [map_zero, ← hpsiSL_map F, ← hF, map_mul, MvPolynomial.eval₂Hom_C, hf, mul_zero]
      have hF_JA : F ∈ Ideal.span (Set.range h0) := by
        rw [← psiSA_ker_eq_span r' I rfl]; exact hpsiF
      have hmap_mem : MvPolynomial.map (algebraMap A LA) F ∈ 𝔭 := by
        have hle : Ideal.map (MvPolynomial.map (algebraMap A LA)) (Ideal.span (Set.range h0)) ≤ 𝔭 := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨s, rfl⟩
        exact hle (Ideal.mem_map_of_mem _ hF_JA)
      rw [← hF] at hmap_mem
      have ha_LA : algebraMap A LA a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A LA)).mpr ha0
      have hf_eq : f = MvPolynomial.C (algebraMap A LA a)⁻¹ *
          (MvPolynomial.C (algebraMap A LA a) * f) := by
        rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ ha_LA, map_one, one_mul]
      rw [hf_eq]
      exact 𝔭.mul_mem_left _ hmap_mem
    · rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      show psiSL (MvPolynomial.map (algebraMap A LA) (h0 s)) = 0
      rw [hpsiSL_map]
      have hs_ker : h0 s ∈ RingHom.ker (psiSA I) := by
        rw [psiSA_ker_eq_span r' I rfl]; exact Ideal.subset_span ⟨s, rfl⟩
      rw [RingHom.mem_ker.mp hs_ker, map_zero]
  have h𝔭_prime : 𝔭.IsPrime := by
    rw [← hker_psiSL]; exact RingHom.ker_isPrime psiSL

  have hyM_gen : IntermediateField.adjoin LA (Set.range yM) = ⊤ := eq_top_iff.mpr fun z _ => by
    let S := IntermediateField.adjoin LA (Set.range yM)
    have hQK_S : ∀ q : QK, algebraMap B M (MvPolynomial.C q) ∈ S := fun q => by
      rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap B M (MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.C c))) =
            algebraMap LA M (algebraMap A LA (MvPolynomial.C c)) := by
          change algebraMap B M _ = psiL (algebraMap A LA (MvPolynomial.C c))
          rw [hpsiL_eq]
          congr 1
          dsimp only [psiA]
          rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
          rfl
        rw [hc]; exact S.algebraMap_mem _
      | add p₁ p₂ h1 h2 => simp only [map_add]; exact S.add_mem h1 h2
      | mul_X p₁ i h1 =>
        simp only [map_mul]
        exact S.mul_mem h1 (IntermediateField.subset_adjoin LA (Set.range yM) ⟨i, rfl⟩)
    have hB_S : ∀ b : B, algebraMap B M b ∈ S := fun b => by
      induction b using MvPolynomial.induction_on with
      | C q => exact hQK_S q
      | add b₁ b₂ h1 h2 => rw [map_add]; exact S.add_mem h1 h2
      | mul_X b₁ j h1 =>
        rw [map_mul]
        refine S.mul_mem h1 ?_
        have hXj : algebraMap B M (MvPolynomial.X j) =
            algebraMap LA M (algebraMap A LA (MvPolynomial.X j.succ)) := by
          change algebraMap B M _ = psiL (algebraMap A LA (MvPolynomial.X j.succ))
          rw [hpsiL_eq]
          congr 1
          dsimp only [psiA]
          rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ]
        rw [hXj]; exact S.algebraMap_mem _
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj (nonZeroDivisors B) z
    have ht0 : algebraMap B M t.1 ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective B M) t.2
    have hz : z = algebraMap B M b * (algebraMap B M t.1)⁻¹ :=
      ((eq_div_iff ht0).mpr hbt).trans (div_eq_mul_inv _ _)
    rw [hz]; exact S.mul_mem (hB_S b) (S.inv_mem (hB_S t.1))

  have hex_s : ∃ s : Finset (Fin n),
      IsTranscendenceBasis LA (fun i : (s : Set (Fin n)) => yM i.1) ∧
      FiniteDimensional (IntermediateField.adjoin LA (yM '' (s : Set (Fin n)))) M ∧
      Algebra.IsSeparable (IntermediateField.adjoin LA (yM '' (s : Set (Fin n)))) M := by
    obtain hchar0 | ⟨p, hp_fact, hcharP⟩ := CharP.exists' K
    · haveI : CharZero A := charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin (n + 1)) K)
      haveI : CharZero LA := charZero_of_injective_algebraMap (IsFractionRing.injective A LA)
      haveI : CharZero M := charZero_of_injective_algebraMap psiL.injective
      haveI : Algebra.EssFiniteType LA M :=
        IntermediateField.fg_top_iff.mp ⟨Finset.univ.image yM, by
          simpa [Finset.coe_image] using hyM_gen⟩
      haveI halg : Algebra.IsAlgebraic (Algebra.adjoin LA (Set.range yM)) M := by
        rw [← isAlgebraic_adjoin_iff_top, hyM_gen, Algebra.isAlgebraic_iff_isIntegral]
        exact Algebra.isIntegral_of_surjective topEquiv.surjective
      obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := LA) (Set.range yM)
      lift t to Finset M using (Set.finite_range yM).subset hts
      have hsub : ∀ y : (t : Set M), ∃ i : Fin n, yM i = y.1 := fun y => hts y.2
      choose f hf using hsub
      have hfinj : Function.Injective f := fun y₁ y₂ h => Subtype.ext (by rw [← hf y₁, ← hf y₂, h])
      let s : Finset (Fin n) := Finset.univ.image f
      have hmem_s : ∀ i : Fin n, i ∈ (s : Set (Fin n)) ↔ ∃ y : (t : Set M), f y = i := by
        intro i; simp only [s, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      let e : (t : Set M) ≃ (s : Set (Fin n)) :=
        { toFun := fun y => ⟨f y, (hmem_s (f y)).mpr ⟨y, rfl⟩⟩
          invFun := fun i => Classical.choose ((hmem_s i.1).mp i.2)
          left_inv := fun y => hfinj (Classical.choose_spec ((hmem_s (f y)).mp ((hmem_s (f y)).mpr ⟨y, rfl⟩)))
          right_inv := fun i => Subtype.ext (Classical.choose_spec ((hmem_s i.1).mp i.2)) }
      have hs : IsTranscendenceBasis LA (fun i : (s : Set (Fin n)) => yM i.1) := by
        have hfun : (fun i : (s : Set (Fin n)) => yM i.1) = (fun y : (t : Set M) => y.1) ∘ e.symm := by
          ext i
          dsimp only [Function.comp_apply]
          have hy : f (e.symm i) = i.1 := Classical.choose_spec ((hmem_s i.1).mp i.2)
          rw [← hy, hf (e.symm i)]
        rw [hfun]; exact ht.comp_equiv e.symm
      have himg : yM '' (s : Set (Fin n)) = Set.range (fun i : (s : Set (Fin n)) => yM i.1) := by
        ext; simp
      haveI hfin : FiniteDimensional (IntermediateField.adjoin LA (yM '' (s : Set (Fin n)))) M := by
        apply +allowSynthFailures Algebra.finite_of_essFiniteType_of_isAlgebraic
        · exact .of_comp LA _ _
        · rw [himg]; exact hs.isAlgebraic_field
      haveI : CharZero (IntermediateField.adjoin LA (yM '' (s : Set (Fin n)))) :=
        charZero_of_injective_algebraMap
          (algebraMap LA (IntermediateField.adjoin LA (yM '' (s : Set (Fin n))))).injective
      haveI : Algebra.IsIntegral (IntermediateField.adjoin LA (yM '' (s : Set (Fin n)))) M :=
        Algebra.IsIntegral.of_finite _ M
      exact ⟨s, hs, hfin, Algebra.IsSeparable.of_integral _ M⟩
    · have hp : p.Prime := hp_fact.out
      haveI : CharP K p := hcharP
      haveI : CharP A p := inferInstance
      haveI : CharP LA p := CharP.of_ringHom_of_ne_zero (algebraMap A LA) p hp.ne_zero
      haveI : ExpChar LA p := .prime hp
      have H := linearIndepOn_pow_generic_hyperplane p hp I hdim
      exact subset_sep_transcendence_basis_charP p hp H yM hyM_gen
  obtain ⟨s, hs, hfin_Fs, hsep_Fs⟩ := hex_s

  let k : ℕ := s.card
  have hkn : k ≤ n := s.card_le_univ.trans (by simp)
  have hcard_set : ∀ t : Finset (Fin n), Fintype.card (t : Set (Fin n)) = t.card :=
    fun t => by simp
  let e1 : (s : Set (Fin n)) ≃ Fin k := Fintype.equivFinOfCardEq (hcard_set s)
  let e2 : ((sᶜ : Finset (Fin n)) : Set (Fin n)) ≃ Fin (n - k) :=
    Fintype.equivFinOfCardEq (by rw [hcard_set sᶜ, Finset.card_compl, Fintype.card_fin])
  let splitEquiv : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    { toFun := fun i => if hi : i ∈ s then Sum.inl (e1 ⟨i, hi⟩)
        else Sum.inr (e2 ⟨i, Finset.mem_compl.mpr hi⟩)
      invFun := Sum.elim (fun j => (e1.symm j).1) (fun j => (e2.symm j).1)
      left_inv := fun i => by
        by_cases hi : i ∈ s
        · simp [hi]
        · simp [hi]
      right_inv := fun x => by
        rcases x with j | j
        · have hj : (e1.symm j).1 ∈ s := (e1.symm j).2
          simp [hj]
        · have hj : (e2.symm j).1 ∉ s := Finset.mem_compl.mp (e2.symm j).2
          simp [hj] }
  let π : Equiv.Perm (Fin n) :=
    (splitEquiv.trans finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hkn))
  have hπ_first : ∀ j : Fin k, π.symm (Fin.castLE hkn j) = (e1.symm j).1 := fun j => by
    dsimp only [π]
    simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    have hcast : Fin.cast (Nat.add_sub_of_le hkn).symm (Fin.castLE hkn j) = Fin.castAdd (n - k) j := by
      ext; rfl
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]
    rfl
  let 𝔭' : Ideal (MvPolynomial (Fin n) LA) := Ideal.map (MvPolynomial.rename π).toRingHom 𝔭
  let psiSL' : MvPolynomial (Fin n) LA →+* M :=
    psiSL.comp (MvPolynomial.rename π.symm).toRingHom
  have hker_psiSL' : RingHom.ker psiSL' = 𝔭' := by
    ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hker_psiSL]
    constructor
    · intro hf
      have : f = (MvPolynomial.rename π).toRingHom ((MvPolynomial.rename π.symm).toRingHom f) := by
        change f = MvPolynomial.rename π (MvPolynomial.rename π.symm f)
        rw [MvPolynomial.rename_rename, π.self_comp_symm, MvPolynomial.rename_id_apply]
      rw [this]; exact Ideal.mem_map_of_mem _ hf
    · intro hf
      rcases (Ideal.mem_map_iff_of_surjective _
        (MvPolynomial.renameEquiv LA π).surjective).mp hf with ⟨g, hg, rfl⟩
      change MvPolynomial.rename π.symm (MvPolynomial.rename π g) ∈ 𝔭
      rwa [MvPolynomial.rename_rename, π.symm_comp_self, MvPolynomial.rename_id_apply]
  let ιBD : (MvPolynomial (Fin n) LA ⧸ 𝔭') →+* M :=
    Ideal.Quotient.lift 𝔭' psiSL' (fun f hf => RingHom.mem_ker.mp (hker_psiSL'.symm ▸ hf))
  have hιBD_inj : Function.Injective ιBD := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_psiSL' ▸ hx)
  have hsurj_BD : ∀ z : M, ∃ b t : MvPolynomial (Fin n) LA ⧸ 𝔭',
      ιBD t ≠ 0 ∧ z * ιBD t = ιBD b := fun z => by
    obtain ⟨⟨bB, tB⟩, hbt⟩ := IsLocalization.surj (nonZeroDivisors B) z
    obtain ⟨Fb, hFb⟩ := psiSA_surjective I bB
    obtain ⟨Ft, hFt⟩ := psiSA_surjective I tB.1
    let qb := Ideal.Quotient.mk 𝔭' (MvPolynomial.rename π (MvPolynomial.map (algebraMap A LA) Fb))
    let qt := Ideal.Quotient.mk 𝔭' (MvPolynomial.rename π (MvPolynomial.map (algebraMap A LA) Ft))
    have hqb : ιBD qb = algebraMap B M bB := by
      dsimp only [ιBD, qb, psiSL']
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
      change psiSL (MvPolynomial.rename π.symm (MvPolynomial.rename π _)) = _
      rw [MvPolynomial.rename_rename, π.symm_comp_self, MvPolynomial.rename_id_apply,
        hpsiSL_map, hFb]
    have hqt : ιBD qt = algebraMap B M tB.1 := by
      dsimp only [ιBD, qt, psiSL']
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
      change psiSL (MvPolynomial.rename π.symm (MvPolynomial.rename π _)) = _
      rw [MvPolynomial.rename_rename, π.symm_comp_self, MvPolynomial.rename_id_apply,
        hpsiSL_map, hFt]
    refine ⟨qb, qt, ?_, ?_⟩
    · rw [hqt]
      exact map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective B M) tB.2
    · rw [hqb, hqt]; exact hbt

  let v : Fin k → M := fun j => yM (π.symm (Fin.castLE hkn j))
  have hv_eq : v = (fun i : (s : Set (Fin n)) => yM i.1) ∘ e1.symm := by
    ext j; simp [v, hπ_first]
  have hv_indep : AlgebraicIndependent LA v := by
    rw [hv_eq]; exact hs.1.comp _ e1.symm.injective
  have hpsi_first : ∀ r : MvPolynomial (Fin k) LA,
      ιBD (Ideal.Quotient.mk 𝔭' (firstMvEmb hkn r)) = MvPolynomial.aeval v r := fun r => by
    dsimp only [ιBD, psiSL', firstMvEmb]
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
    change psiSL (MvPolynomial.rename π.symm (MvPolynomial.rename (Fin.castLE hkn) r)) = _
    rw [MvPolynomial.rename_rename]
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]
      dsimp only [psiSL]
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    | add r₁ r₂ h1 h2 => simp [map_add, h1, h2]
    | mul_X r₁ j h1 =>
      simp only [map_mul, MvPolynomial.rename_X, Function.comp_apply, h1, MvPolynomial.aeval_X]
      congr 1
      dsimp only [psiSL, v]
      rw [MvPolynomial.eval₂Hom_X']
  have hdisj : ∀ r : MvPolynomial (Fin k) LA, firstMvEmb hkn r ∈ 𝔭' → r = 0 := fun r hr => by
    have h0 : MvPolynomial.aeval v r = 0 := by
      rw [← hpsi_first, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    exact hv_indep h0

  let RK := MvPolynomial (Fin k) LA
  let E := FractionRing RK
  let Fs := IntermediateField.adjoin LA (yM '' (s : Set (Fin n)))
  have hv_mem_Fs : ∀ j : Fin k, v j ∈ Fs := fun j => by
    dsimp only [v]
    rw [hπ_first]
    exact IntermediateField.subset_adjoin LA _ ⟨(e1.symm j).1, (e1.symm j).2, rfl⟩
  let rkToFs : RK →+* Fs :=
    MvPolynomial.eval₂Hom (algebraMap LA Fs) (fun j => ⟨v j, hv_mem_Fs j⟩)
  have hrkToFs_coe : ∀ r : RK, (rkToFs r : M) = MvPolynomial.aeval v r := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a =>
      dsimp only [rkToFs]
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
      rfl
    | add r₁ r₂ h1 h2 => simp [map_add, h1, h2]
    | mul_X r₁ j h1 =>
      rw [map_mul, MulMemClass.coe_mul, h1, map_mul, MvPolynomial.aeval_X]
      dsimp only [rkToFs]
      rw [MvPolynomial.eval₂Hom_X']
  have hrkToFs_inj : Function.Injective rkToFs := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    apply hv_indep
    rw [← hrkToFs_coe, hr]; rfl
  have hRK_u : ∀ t : nonZeroDivisors RK, IsUnit (rkToFs t.1) := fun t =>
    isUnit_iff_ne_zero.mpr fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp t.2
      (hrkToFs_inj (h0.trans (map_zero _).symm))
  let eToFs : E →+* Fs := IsLocalization.lift (M := nonZeroDivisors RK) hRK_u
  have heToFs_eq : ∀ r : RK, eToFs (algebraMap RK E r) = rkToFs r :=
    IsLocalization.lift_eq (M := nonZeroDivisors RK) hRK_u
  have heToFs_surj : Function.Surjective eToFs := by
    let ImField : IntermediateField LA M :=
      { (Fs.val.toRingHom.comp eToFs).fieldRange with
        algebraMap_mem' := fun a => ⟨algebraMap RK E (MvPolynomial.C a), by
          dsimp only [RingHom.comp_apply]
          rw [heToFs_eq]
          change (rkToFs (MvPolynomial.C a) : M) = algebraMap LA M a
          rw [hrkToFs_coe, MvPolynomial.aeval_C]⟩ }
    have hFs_le : Fs ≤ ImField := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨algebraMap RK E (MvPolynomial.X (e1 ⟨i, hi⟩)), ?_⟩
      dsimp only [RingHom.comp_apply]
      rw [heToFs_eq]
      change (rkToFs (MvPolynomial.X (e1 ⟨i, hi⟩)) : M) = yM i
      rw [hrkToFs_coe, MvPolynomial.aeval_X]
      dsimp only [v]
      rw [hπ_first, Equiv.symm_apply_apply])
    intro y
    rcases hFs_le y.2 with ⟨w, hw⟩
    exact ⟨w, Subtype.ext hw⟩
  let eEFs : E ≃+* Fs := RingEquiv.ofBijective eToFs ⟨eToFs.injective, heToFs_surj⟩
  let algEM : Algebra E M := (Fs.val.toRingHom.comp eToFs).toAlgebra
  have hcomp_RK : ∀ r : RK,
      @algebraMap E M _ _ algEM (algebraMap RK E r) =
        ιBD (Ideal.Quotient.mk 𝔭' (firstMvEmb hkn r)) := fun r => by
    change (eToFs (algebraMap RK E r) : M) = _
    rw [heToFs_eq, hrkToFs_coe, hpsi_first]

  haveI : FiniteDimensional Fs M := hfin_Fs
  haveI : Algebra.IsSeparable Fs M := hsep_Fs
  have hfin_EM : @FiniteDimensional E M _ _ algEM.toModule := by
    letI : Algebra E M := algEM
    obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin (R := Fs) (M := M)
    have htop : Submodule.span E (Set.range f) = ⊤ := eq_top_iff.mpr fun z _ => by
      have hz : z ∈ Submodule.span Fs (Set.range f) := by rw [hf]; trivial
      refine Submodule.span_induction
        (fun x hx => Submodule.subset_span hx)
        (Submodule.zero_mem _)
        (fun x y _ _ hx hy => Submodule.add_mem _ hx hy)
        (fun (c : Fs) x _ hx => by
          have hc : c • x = @SMul.smul E M algEM.toModule.toSMul (eEFs.symm c) x := by
            change (c : M) * x = (eToFs (eEFs.symm c) : M) * x
            have : eToFs (eEFs.symm c) = c := eEFs.apply_symm_apply c
            rw [this]
          rw [hc]
          exact Submodule.smul_mem (Submodule.span E (Set.range f)) (eEFs.symm c) hx) hz
    exact ⟨htop ▸ Submodule.fg_span (Set.finite_range f)⟩
  have hsep_EM : @Algebra.IsSeparable E M _ _ algEM := by
    letI : Algebra E M := algEM
    refine ⟨fun z => ?_⟩
    have hz_sep : IsSeparable Fs z := Algebra.IsSeparable.isSeparable Fs z
    haveI : Algebra.IsIntegral Fs M := Algebra.IsIntegral.of_finite Fs M
    have hz_int_Fs : IsIntegral Fs z := Algebra.IsIntegral.isIntegral z
    let P : Polynomial E := (minpoly Fs z).map eEFs.symm.toRingHom
    have hP_sep : P.Separable := Polynomial.Separable.map hz_sep
    have hP_ev : Polynomial.aeval (R := E) z P = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp_eq : (algebraMap E M).comp eEFs.symm.toRingHom = algebraMap Fs M :=
        RingHom.ext fun c => by
          change (eToFs (eEFs.symm c) : M) = (c : M)
          have : eToFs (eEFs.symm c) = c := eEFs.apply_symm_apply c
          rw [this]
      rw [hcomp_eq, ← Polynomial.aeval_def, minpoly.aeval]
    exact hP_sep.of_dvd (minpoly.dvd E z hP_ev)
  exact ⟨h𝔭_prime, k, hkn, π, M, inferInstance, ιBD, hιBD_inj, hsurj_BD, hdisj,
    algEM, hcomp_RK, hfin_EM, hsep_EM⟩

end Layer12

section Layer34

open MvPolynomial Polynomial

noncomputable def toLastPoly {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
  MvPolynomial.aeval (Fin.lastCases Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i)))

noncomputable def initMvEmb {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename Fin.castSucc

noncomputable def fromLastPoly {R : Type*} [CommRing R] (m : ℕ)
    (p : Polynomial (MvPolynomial (Fin m) R)) : MvPolynomial (Fin (m + 1)) R :=
  Polynomial.eval₂ (initMvEmb m).toRingHom (MvPolynomial.X (Fin.last m)) p

lemma fromLastPoly_toLastPoly {R : Type*} [CommRing R] (m : ℕ)
    (f : MvPolynomial (Fin (m + 1)) R) :
    fromLastPoly m (toLastPoly m f) = f := by
  let ψ : Polynomial (MvPolynomial (Fin m) R) →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
    { Polynomial.eval₂RingHom (initMvEmb m).toRingHom (MvPolynomial.X (Fin.last m)) with
      commutes' := fun r => by simp [initMvEmb] }
  change (ψ.comp (toLastPoly m)) f = AlgHom.id R _ f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => ?_) f
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [ψ, toLastPoly, initMvEmb]
  · simp [ψ, toLastPoly, initMvEmb]

structure IntPolyAuto (n : ℕ) where
  fwd : Fin n → MvPolynomial (Fin n) ℤ
  bwd : Fin n → MvPolynomial (Fin n) ℤ
  bwd_fwd : ∀ i : Fin n, MvPolynomial.eval₂ MvPolynomial.C bwd (fwd i) = MvPolynomial.X i
  fwd_bwd : ∀ i : Fin n, MvPolynomial.eval₂ MvPolynomial.C fwd (bwd i) = MvPolynomial.X i

noncomputable def IntPolyAuto.fwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.map (Int.castRingHom R) (σ.fwd i))

noncomputable def IntPolyAuto.bwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.map (Int.castRingHom R) (σ.bwd i))

lemma intPoly_subst_map {n : ℕ} {R : Type*} [CommRing R]
    (τ : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => MvPolynomial.map (Int.castRingHom R) (τ i))
      (MvPolynomial.map (Int.castRingHom R) p) =
    MvPolynomial.map (Int.castRingHom R) (MvPolynomial.eval₂ MvPolynomial.C τ p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.map_C, MvPolynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  | add p₁ p₂ h1 h2 =>
    simp only [map_add, MvPolynomial.eval₂_add, h1, h2]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.aeval_X, hp]

lemma IntPolyAuto.bwdHom_fwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin n) R) :
    σ.bwdHom R (σ.fwdHom R f) = f := by
  change ((σ.bwdHom R).comp (σ.fwdHom R)) f = AlgHom.id R _ f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) f
  simp only [AlgHom.comp_apply, AlgHom.id_apply, fwdHom, bwdHom, MvPolynomial.aeval_X]
  rw [intPoly_subst_map, σ.bwd_fwd, MvPolynomial.map_X]

lemma IntPolyAuto.fwdHom_bwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin n) R) :
    σ.fwdHom R (σ.bwdHom R f) = f := by
  change ((σ.fwdHom R).comp (σ.bwdHom R)) f = AlgHom.id R _ f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) f
  simp only [AlgHom.comp_apply, AlgHom.id_apply, fwdHom, bwdHom, MvPolynomial.aeval_X]
  rw [intPoly_subst_map, σ.fwd_bwd, MvPolynomial.map_X]

noncomputable def IntPolyAuto.equiv {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom (σ.fwdHom R) (σ.bwdHom R)
    (AlgHom.ext (σ.fwdHom_bwdHom R)) (AlgHom.ext (σ.bwdHom_fwdHom R))

noncomputable def IntPolyAuto.nagata (m D : ℕ) : IntPolyAuto (m + 1) where
  fwd := Fin.lastCases (MvPolynomial.X (Fin.last m))
    (fun i => MvPolynomial.X i.castSucc + MvPolynomial.X (Fin.last m) ^ (D ^ (i.1 + 1)))
  bwd := Fin.lastCases (MvPolynomial.X (Fin.last m))
    (fun i => MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) ^ (D ^ (i.1 + 1)))
  bwd_fwd := fun j => by
    refine Fin.lastCases (by simp) (fun i => ?_) j
    simp [MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow]
  fwd_bwd := fun j => by
    refine Fin.lastCases (by simp) (fun i => ?_) j
    simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow]

lemma nagata_weight_inj {D : ℕ} :
    ∀ {k : ℕ} {a b : Fin k → ℕ}, (∀ i, a i < D) → (∀ i, b i < D) →
      (∑ i : Fin k, a i * D ^ i.1) = (∑ i : Fin k, b i * D ^ i.1) → a = b
  | 0, a, b, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, a, b, ha, hb, heq => by
    have hsplit : ∀ c : Fin (k + 1) → ℕ,
        (∑ i : Fin (k + 1), c i * D ^ i.1) =
          c 0 + D * ∑ j : Fin k, c j.succ * D ^ j.1 := fun c => by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      refine congrArg (c 0 + ·) (Finset.sum_congr rfl fun j _ => by ring)
    rw [hsplit a, hsplit b] at heq
    have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have h0 : a 0 = b 0 := by
      have hm := congrArg (· % D) heq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0),
        Nat.mod_eq_of_lt (hb 0)] at hm
      exact hm
    have hrest : (∑ j : Fin k, a j.succ * D ^ j.1) = ∑ j : Fin k, b j.succ * D ^ j.1 :=
      Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel (h0 ▸ heq))
    have htl := nagata_weight_inj (fun j => ha j.succ) (fun j => hb j.succ) hrest
    funext i
    refine Fin.cases h0 (fun j => congrFun htl j) i

lemma nagata_toLastPoly_last (R : Type*) [CommRing R] (m D : ℕ) :
    toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X (Fin.last m))) =
      Polynomial.X := by
  have h1 : (IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X (Fin.last m)) =
      MvPolynomial.X (Fin.last m) :=
    (MvPolynomial.aeval_X _ (Fin.last m)).trans (by
      change MvPolynomial.map _ (Fin.lastCases _ _ (Fin.last m)) = _
      rw [Fin.lastCases_last, MvPolynomial.map_X])
  rw [h1]; exact (MvPolynomial.aeval_X _ (Fin.last m)).trans Fin.lastCases_last

lemma nagata_toLastPoly_castSucc (R : Type*) [CommRing R] (m D : ℕ) (i : Fin m) :
    toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X i.castSucc)) =
      Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1)) := by
  have h1 : (IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X i.castSucc) =
      MvPolynomial.X i.castSucc + MvPolynomial.X (Fin.last m) ^ (D ^ (i.1 + 1)) :=
    (MvPolynomial.aeval_X _ i.castSucc).trans (by
      change MvPolynomial.map _ (Fin.lastCases _ _ i.castSucc) = _
      rw [Fin.lastCases_castSucc, map_add, map_pow, MvPolynomial.map_X, MvPolynomial.map_X])
  rw [h1, map_add, map_pow]
  dsimp only [toLastPoly]
  rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc, MvPolynomial.aeval_X, Fin.lastCases_last]

lemma nagata_monomial_expand {R : Type*} [CommRing R] (m D : ℕ) (s : Fin (m + 1) →₀ ℕ) (c : R) :
    toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.monomial s c)) =
      Polynomial.C (MvPolynomial.C c) *
        (Polynomial.X ^ s (Fin.last m) *
          ∏ i : Fin m,
            (Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1))) ^ s i.castSucc) := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, map_mul]
  have hC : toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.C c)) =
      Polynomial.C (MvPolynomial.C c) := by
    rw [show (IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.C c) = MvPolynomial.C c from
      AlgHom.commutes _ c]
    exact AlgHom.commutes (toLastPoly m) c
  rw [hC]; refine congrArg (Polynomial.C (MvPolynomial.C c) * ·) ?_
  rw [Finsupp.prod, map_prod, map_prod,
    Finset.prod_subset (Finset.subset_univ s.support)
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj, pow_zero, map_one, map_one]),
    Fin.prod_univ_castSucc, mul_comm]
  simp only [map_pow, nagata_toLastPoly_last, nagata_toLastPoly_castSucc]

lemma nagata_leading_coeff {R : Type*} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin (m + 1)) R} (hf : f ≠ 0) :
    ∃ (E : ℕ) (a₀ : R), a₀ ≠ 0 ∧
      (toLastPoly m ((IntPolyAuto.nagata m (f.totalDegree + 1)).fwdHom R f)).coeff E =
        MvPolynomial.C a₀ ∧
      ∀ j : ℕ, E < j →
        (toLastPoly m ((IntPolyAuto.nagata m (f.totalDegree + 1)).fwdHom R f)).coeff j = 0 := by
  classical
  let D : ℕ := f.totalDegree + 1
  let wt : (Fin (m + 1) →₀ ℕ) → ℕ := fun s =>
    s (Fin.last m) + ∑ i : Fin m, s i.castSucc * D ^ (i.1 + 1)
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨s₀, hs₀, hmax⟩ := f.support.exists_max_image wt hsupp
  have hwt_lt_of_ne : ∀ s ∈ f.support, s ≠ s₀ → wt s < wt s₀ := fun s hs hne => by
    refine lt_of_le_of_ne (hmax s hs) fun heq => hne ?_
    let vec : (Fin (m + 1) →₀ ℕ) → (Fin (m + 1) → ℕ) :=
      fun t => Fin.cases (t (Fin.last m)) (fun i => t i.castSucc)
    have hbd : ∀ t ∈ f.support, ∀ j : Fin (m + 1), vec t j < D := fun t ht j => by
      have htd : ∀ u : Fin (m + 1), t u ≤ f.totalDegree := fun u => by
        refine le_trans ?_ (MvPolynomial.le_totalDegree ht)
        by_cases hu : u ∈ t.support
        · exact Finset.single_le_sum (f := fun v => t v) (fun _ _ => Nat.zero_le _) hu
        · simp [Finsupp.notMem_support_iff.mp hu]
      refine Fin.cases ?_ (fun i => ?_) j
      · exact Nat.lt_succ_of_le (htd (Fin.last m))
      · exact Nat.lt_succ_of_le (htd i.castSucc)
    have hsum : ∀ t, (∑ j : Fin (m + 1), vec t j * D ^ j.1) = wt t := fun t => by
      rw [Fin.sum_univ_succ]
      simp [vec, wt]
    have hv := nagata_weight_inj (hbd s hs) (hbd s₀ hs₀) ((hsum s).trans (heq.trans (hsum s₀).symm))
    ext u
    refine Fin.lastCases ?_ (fun i => ?_) u
    · exact congrFun hv 0
    · exact congrFun hv i.succ
  have hpow_lead : ∀ (w e : ℕ) (g : MvPolynomial (Fin m) R), 0 < w →
      ((Polynomial.C g + Polynomial.X ^ w) ^ e).coeff (e * w) = 1 ∧
      ∀ j, e * w < j → ((Polynomial.C g + Polynomial.X ^ w) ^ e).coeff j = 0 := by
    intro w e g hw
    induction e with
    | zero =>
      refine ⟨by simp, fun j hj => ?_⟩
      simp only [pow_zero, Polynomial.coeff_one]
      exact if_neg (show j ≠ 0 by omega)
    | succ e ih =>
      have hmul_hi : ∀ (p : Polynomial (MvPolynomial (Fin m) R)) (N : ℕ),
          (∀ j, N < j → p.coeff j = 0) →
          (p * (Polynomial.C g + Polynomial.X ^ w)).coeff (N + w) = p.coeff N ∧
          ∀ j, N + w < j → (p * (Polynomial.C g + Polynomial.X ^ w)).coeff j = 0 := by
        intro p N hp
        simp only [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_X_pow]
        refine ⟨?_, fun j hj => ?_⟩
        · rw [hp (N + w) (by omega), zero_mul, zero_add]
        · rw [hp j (by omega), zero_mul, zero_add]
          rw [Polynomial.coeff_mul_X_pow']
          split_ifs with hle
          · exact hp (j - w) (by omega)
          · rfl
      have ⟨h1, h2⟩ := hmul_hi _ (e * w) ih.2
      rw [show (e + 1) * w = e * w + w by ring, pow_succ]
      exact ⟨h1.trans ih.1, h2⟩
  have hprod_lead : ∀ (l : List (Polynomial (MvPolynomial (Fin m) R) × ℕ)),
      (∀ q ∈ l, q.1.coeff q.2 = 1 ∧ ∀ j, q.2 < j → q.1.coeff j = 0) →
      (l.map Prod.fst).prod.coeff (l.map Prod.snd).sum = 1 ∧
      ∀ j, (l.map Prod.snd).sum < j → (l.map Prod.fst).prod.coeff j = 0 := by
    intro l
    induction l with
    | nil =>
      intro _; refine ⟨by simp, fun j hj => ?_⟩
      simp only [List.map_nil, List.prod_nil, Polynomial.coeff_one]
      exact if_neg hj.ne'
    | cons hd tl ih =>
      intro hl
      have ⟨hh1, hh2⟩ := hl hd List.mem_cons_self
      have ⟨ht1, ht2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem hd hq))
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (hd.2, (tl.map Prod.snd).sum)]
        · rw [hh1, ht1, mul_one]
        · rintro ⟨u, v⟩ huv hne
          have huv' : u + v = hd.2 + (tl.map Prod.snd).sum := by simpa using huv
          by_cases hu : hd.2 < u
          · rw [hh2 u hu, zero_mul]
          · rw [ht2 v (by have : u ≠ hd.2 := fun h => hne (Prod.ext h (by omega)); omega), mul_zero]
        · intro hnm; exact absurd (by simp) hnm
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
        have huv' : u + v = j := by simpa using huv
        by_cases hu : hd.2 < u
        · rw [hh2 u hu, zero_mul]
        · rw [ht2 v (by omega), mul_zero]
  have hD_pos : 0 < D := Nat.succ_pos _
  have hmon_lead : ∀ s : Fin (m + 1) →₀ ℕ,
      let ps := toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.monomial s (f.coeff s)))
      ps.coeff (wt s) = MvPolynomial.C (f.coeff s) ∧
      ∀ j, wt s < j → ps.coeff j = 0 := by
    intro s
    have hexp := nagata_monomial_expand m D s (f.coeff s)
    let l : List (Polynomial (MvPolynomial (Fin m) R) × ℕ) :=
      (Polynomial.X ^ s (Fin.last m), s (Fin.last m)) ::
      (List.finRange m).map (fun i : Fin m =>
        ((Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1))) ^ s i.castSucc,
         s i.castSucc * D ^ (i.1 + 1)))
    have hl_prod : (l.map Prod.fst).prod =
        Polynomial.X ^ s (Fin.last m) *
          ∏ i : Fin m,
            (Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1))) ^ s i.castSucc := by
      dsimp only [l]; rw [List.map_cons, List.prod_cons, List.map_map, Fin.prod_univ_def]; rfl
    have hl_sum : (l.map Prod.snd).sum = wt s := by
      dsimp only [l, wt]; rw [List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_def]; rfl
    have ⟨h1, h2⟩ := hprod_lead l (by
      intro q hq
      simp only [l, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨i, _, rfl⟩
      · exact ⟨by simp, fun j hj => by simp [Polynomial.coeff_X_pow, if_neg hj.ne.symm]⟩
      · exact hpow_lead _ _ _ (pow_pos hD_pos _))
    rw [hl_prod, hl_sum] at h1 h2
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hexp, Polynomial.coeff_C_mul, h1, mul_one]
    · rw [hexp, Polynomial.coeff_C_mul, h2 j hj, mul_zero]
  let P := toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R f)
  have hP_sum : P = ∑ s ∈ f.support,
      toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.monomial s (f.coeff s))) := by
    dsimp only [P]
    conv_lhs => rw [MvPolynomial.as_sum f]
    simp only [map_sum]
  refine ⟨wt s₀, f.coeff s₀, MvPolynomial.mem_support_iff.mp hs₀, ?_, fun j hj => ?_⟩
  · change P.coeff (wt s₀) = _; rw [hP_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single s₀]
    · exact (hmon_lead s₀).1
    · intro s hs hne; exact (hmon_lead s).2 (wt s₀) (hwt_lt_of_ne s hs hne)
    · intro hns; exact absurd hs₀ hns
  · change P.coeff j = 0; rw [hP_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun s hs =>
      (hmon_lead s).2 j (lt_of_le_of_lt (hmax s hs) hj)

lemma firstMvEmb_map {R S : Type*} [CommRing R] [CommRing S] {k n : ℕ} (hk : k ≤ n)
    (φ : R →+* S) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.map φ (firstMvEmb hk p) = firstMvEmb hk (MvPolynomial.map φ p) :=
  MvPolynomial.map_rename φ (Fin.castLE hk) p

lemma module_free_of_ses {R N M P : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.ker g = LinearMap.range f)
    (hN : Module.Free R N) (hP : Module.Free R P) :
    Module.Free R M := by
  have _ := hN; have _ := hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hgs : ∀ p, g (s p) = p := fun p => LinearMap.congr_fun hs p
  have hbij : Function.Bijective
      (LinearMap.coprod f s : N × P →ₗ[R] M) := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨n₁, p₁⟩ ⟨n₂, p₂⟩ heq
      simp only [LinearMap.coprod_apply] at heq
      have hgp : p₁ = p₂ := by
        have := congrArg g heq
        have hfn : ∀ n, g (f n) = 0 := fun n => LinearMap.mem_ker.mp (hex ▸ ⟨n, rfl⟩)
        simpa [map_add, hfn, hgs] using this
      subst hgp
      exact Prod.ext (hf (add_right_cancel heq)) rfl
    · have hk : x - s (g x) ∈ LinearMap.range f := by
        rw [← hex, LinearMap.mem_ker, map_sub, hgs, sub_self]
      rcases hk with ⟨n, hn⟩
      exact ⟨(n, g x), by simp [LinearMap.coprod_apply, hn]⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (LinearMap.coprod f s) hbij)

lemma module_free_away_mul_left {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {q₁ : A} (q₂ : A)
    (hfree : Module.Free (Localization.Away q₁) (LocalizedModule (Submonoid.powers q₁) M)) :
    Module.Free (Localization.Away (q₁ * q₂)) (LocalizedModule (Submonoid.powers (q₁ * q₂)) M) := by
  classical
  have _ := hfree
  let S₁ := Submonoid.powers q₁
  let S := Submonoid.powers (q₁ * q₂)
  let A₁ := Localization.Away q₁
  let Aq := Localization.Away (q₁ * q₂)
  have hS₁ : ∀ s : S₁, IsUnit (algebraMap A Aq s.1) := by
    rintro ⟨_, k, rfl⟩
    have hu : IsUnit (algebraMap A Aq (q₁ * q₂)) :=
      IsLocalization.map_units Aq (⟨q₁ * q₂, ⟨1, pow_one _⟩⟩ : S)
    rcases hu with ⟨u, hu⟩
    rw [map_pow]
    exact (isUnit_iff_exists_inv.mpr ⟨algebraMap A Aq q₂ * ↑(u⁻¹), by
      rw [← mul_assoc, ← map_mul, ← hu, Units.mul_inv]⟩).pow k
  let ρ : A₁ →+* Aq := IsLocalization.lift (M := S₁) hS₁
  have hρ : ∀ a : A, ρ (algebraMap A A₁ a) = algebraMap A Aq a :=
    IsLocalization.lift_eq (M := S₁) hS₁
  let b := Module.Free.chooseBasis A₁ (LocalizedModule S₁ M)
  let ι := Module.Free.ChooseBasisIndex A₁ (LocalizedModule S₁ M)

  have hto : ∀ w : LocalizedModule S₁ M, ∃ (m : M) (k : ℕ),
      w = LocalizedModule.mk m (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁) := fun w => by
    induction w using LocalizedModule.induction_on with
    | h m t => rcases t with ⟨_, k, rfl⟩; exact ⟨m, k, rfl⟩
  choose bm bk hbm using fun i : ι => hto (b i)
  let v : ι → LocalizedModule S M := fun i =>
    LocalizedModule.mk (q₂ ^ bk i • bm i) (⟨(q₁ * q₂) ^ bk i, ⟨bk i, rfl⟩⟩ : S)
  have hv_eq : ∀ (x : M) (k : ℕ),
      LocalizedModule.mk (q₂ ^ k • x) ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S) =
        ∑ i ∈ (b.repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁))).support,
          ρ (b.repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁)) i) • v i := by
    intro x k
    let c := b.repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁))
    have hrep := b.linearCombination_repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁))
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep

    have hci : ∀ i : ι, ∃ (a : A) (r : ℕ),
        c i = IsLocalization.mk' A₁ a (⟨q₁ ^ r, r, rfl⟩ : S₁) := fun i => by
      obtain ⟨p, ha⟩ := IsLocalization.surj S₁ (c i)
      rcases p.2.2 with ⟨r, hr⟩
      have ha' : c i * algebraMap A A₁ (⟨q₁ ^ r, ⟨r, rfl⟩⟩ : S₁).1 = algebraMap A A₁ p.1 := by
        simpa only [hr] using ha
      exact ⟨p.1, r, IsLocalization.eq_mk'_iff_mul_eq.mpr ha'⟩
    choose ca cr hca using hci
    let R : ℕ := k + c.support.sup (fun i => cr i + bk i)
    have hkR : k ≤ R := Nat.le_add_right k _
    have hmul_eq :
        LocalizedModule.mk (q₁ ^ (R - k) • x) (1 : S₁) =
        LocalizedModule.mk (∑ i ∈ c.support,
          (ca i * q₁ ^ (R - cr i - bk i)) • bm i) (1 : S₁) := by
      have hR : (q₁ ^ (R + k) : A) • (∑ i ∈ c.support, c i • b i) =
          LocalizedModule.mk (∑ i ∈ c.support,
            (ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k) • bm i) (1 : S₁) := by
        rw [Finset.smul_sum, show LocalizedModule.mk (∑ i ∈ c.support, (ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k) • bm i) (1 : S₁) = ∑ i ∈ c.support, LocalizedModule.mk ((ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k) • bm i) (1 : S₁) from map_sum (LocalizedModule.mkLinearMap S₁ M) _ _]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : cr i + bk i ≤ R :=
          le_trans (Finset.le_sup (f := fun i => cr i + bk i) hi) (Nat.le_add_left _ _)
        rw [hca i, hbm i]
        rw [← algebraMap_smul A₁ (q₁ ^ (R + k)), smul_smul]
        have ha1 : algebraMap A A₁ (q₁ ^ (R + k)) *
            IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) =
            algebraMap A A₁ (ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k * q₁ ^ bk i) := by
          rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
          refine congrArg (algebraMap A A₁) ?_
          have hex : R + k = (R - cr i - bk i) + k + bk i + cr i := by omega
          rw [hex, pow_add, pow_add, pow_add]; ring
        rw [ha1, algebraMap_smul]
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, by simp only [one_smul, Submonoid.smul_def]; rw [smul_smul]; exact congrArg (· • bm i) (by ring)⟩
      have hboth := congrArg ((q₁ ^ (R + k) : A) • ·) hrep
      dsimp only [c] at hR hboth
      rw [hR] at hboth
      have hL2 : (q₁ ^ (R + k) : A) • LocalizedModule.mk x ((⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁) : S₁) =
          LocalizedModule.mk ((q₁ ^ (R - k) * q₁ ^ k) • x) (1 : S₁) := by
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, by
          simp only [one_smul, Submonoid.smul_def, ← mul_smul]
          refine congrArg (· • x) ?_
          have hRk : R = R - k + k := by omega
          conv_lhs => rw [hRk]
          simp only [pow_add]; ring⟩
      rw [hL2] at hboth
      rcases LocalizedModule.mk_eq.mp hboth.symm with ⟨⟨_, t, rfl⟩, ht⟩
      simp only [one_smul] at ht
      rw [LocalizedModule.mk_eq]
      refine ⟨(⟨q₁ ^ (t + k), ⟨t + k, rfl⟩⟩ : S₁), ?_⟩
      simp only [one_smul]
      change (q₁ ^ (t + k) : A) • (q₁ ^ (R - k) • x) = (q₁ ^ (t + k) : A) • ∑ i ∈ c.support, _
      change (q₁ ^ t : A) • ((q₁ ^ (R - k) * q₁ ^ k) • x) =
        (q₁ ^ t : A) • ∑ i ∈ c.support, _ at ht
      rw [Finset.smul_sum] at ht ⊢
      refine Eq.trans ?_ (ht.trans ?_)
      · simp only [pow_add, ← mul_smul]; congr 1; ring
      · refine Finset.sum_congr rfl fun i _ => by simp only [pow_add, ← mul_smul]; congr 1; ring
    rcases LocalizedModule.mk_eq.mp hmul_eq with ⟨⟨_, t, rfl⟩, ht⟩
    simp only [one_smul] at ht

    have hunit : IsUnit (algebraMap A Aq ((q₁ * q₂) ^ (t + R))) :=
      IsLocalization.map_units Aq (⟨(q₁ * q₂) ^ (t + R), ⟨t + R, rfl⟩⟩ : S)
    refine hunit.smul_left_cancel.mp ?_
    have hLHS : algebraMap A Aq ((q₁ * q₂) ^ (t + R)) •
        LocalizedModule.mk (q₂ ^ k • x) (⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) =
        LocalizedModule.mk ((q₂ ^ (t + R) * q₁ ^ t * q₁ ^ (R - k)) • x) (1 : S) := by
      rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, by
        simp only [one_smul, Submonoid.smul_def, ← mul_smul]
        refine congrArg (· • x) ?_
        have hRk : t + R = t + (R - k) + k := by omega
        rw [hRk]
        simp only [mul_pow, pow_add]; ring⟩
    have hht : q₁ ^ t • (q₁ ^ (R - k) • x) =
        q₁ ^ t • ∑ i ∈ c.support, (ca i * q₁ ^ (R - cr i - bk i)) • bm i := ht
    rw [hLHS, show (q₂ ^ (t + R) * q₁ ^ t * q₁ ^ (R - k)) • x =
        q₂ ^ (t + R) • (q₁ ^ t • (q₁ ^ (R - k) • x)) by
          simp only [← mul_smul]; exact congrArg (· • x) (by ring),
      hht, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    have hms1 := map_sum (LocalizedModule.mkLinearMap S M)
      (fun i => q₂ ^ (t + R) • (q₁ ^ t • ((ca i * q₁ ^ (R - cr i - bk i)) • bm i))) c.support
    change LocalizedModule.mk _ (1 : S) = _ at hms1
    rw [hms1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : cr i + bk i ≤ R := le_trans (Finset.le_sup (f := fun i => cr i + bk i) hi) (Nat.le_add_left _ _)
    dsimp only [c, v]; rw [hca i, smul_smul]
    have hρ_eq : algebraMap A Aq ((q₁ * q₂) ^ (t + R)) *
        ρ (IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁)) =
        algebraMap A Aq (q₂ ^ (t + R) * q₁ ^ t * ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ bk i) := by
      have h1 : algebraMap A A₁ (q₁ ^ (t + R)) *
          IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) =
          algebraMap A A₁ (q₁ ^ t * ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ bk i) := by
        have hmul1 : algebraMap A A₁ (q₁ ^ (t + R)) *
              IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) =
            IsLocalization.mk' A₁ (q₁ ^ (t + R) * ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) :=
          IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _
        rw [hmul1, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
        refine congrArg (algebraMap A A₁) ?_
        have hex : t + R = t + (R - cr i - bk i) + bk i + cr i := by omega
        rw [hex, pow_add, pow_add, pow_add]; ring
      have h2 := congrArg (fun z => algebraMap A Aq (q₂ ^ (t + R)) * ρ z) h1
      simp only [map_mul, hρ, ← mul_assoc] at h2
      have hsw : algebraMap A Aq ((q₁ * q₂) ^ (t + R)) =
          algebraMap A Aq (q₂ ^ (t + R)) * algebraMap A Aq (q₁ ^ (t + R)) := by
        rw [← map_mul]; exact congrArg (algebraMap A Aq) (by rw [mul_pow, mul_comm])
      rw [hsw, mul_assoc]
      rw [mul_assoc] at h2
      rw [h2]; simp only [map_mul, map_pow]
    symm; rw [smul_smul, hρ_eq, algebraMap_smul, LocalizedModule.smul'_mk]
    change LocalizedModule.mk _ (⟨(q₁ * q₂) ^ bk i, ⟨bk i, rfl⟩⟩ : S) =
      LocalizedModule.mk _ (1 : S)
    rw [LocalizedModule.mk_eq]
    refine ⟨1, by simp only [one_smul, Submonoid.smul_def, ← mul_smul]
                  exact congrArg (· • bm i) (by simp only [mul_pow, pow_add]; ring)⟩
  have hsp : Submodule.span Aq (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ => by
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rcases s with ⟨_, k, rfl⟩
      have hz : LocalizedModule.mk m ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S) =
          IsLocalization.mk' Aq 1 ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S) •
            LocalizedModule.mk (q₂ ^ 0 • m) (⟨(q₁ * q₂) ^ 0, ⟨0, rfl⟩⟩ : S) := by
        simp only [pow_zero, one_smul]
        have hu := IsLocalization.map_units Aq ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S)
        refine hu.smul_left_cancel.mp ?_
        rw [smul_smul, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
          IsLocalization.mk'_self' Aq, one_smul]
        rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def]⟩
      rw [hz, hv_eq m 0]
      exact Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hli : LinearIndependent Aq v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi

    have hgj : ∀ j : ι, ∃ (a : A) (r : ℕ),
        g j = IsLocalization.mk' Aq a ((⟨(q₁ * q₂) ^ r, ⟨r, rfl⟩⟩ : S) : S) := fun j => by
      obtain ⟨p, ha⟩ := IsLocalization.surj S (g j)
      rcases p.2.2 with ⟨r, hr⟩
      have ha' : g j * algebraMap A Aq (⟨(q₁ * q₂) ^ r, ⟨r, rfl⟩⟩ : S).1 = algebraMap A Aq p.1 := by
        simpa only [hr] using ha
      exact ⟨p.1, r, IsLocalization.eq_mk'_iff_mul_eq.mpr ha'⟩
    choose ga gr hga using hgj
    let R : ℕ := s.sup (fun j => gr j + bk j)
    have hzero : LocalizedModule.mk
        (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j)
        (1 : S) = 0 := by
      have h1 := congrArg (algebraMap A Aq (q₁ ^ R * q₂ ^ (2 * R)) • ·) hsum
      rw [smul_zero, Finset.smul_sum] at h1
      have h2 : ∑ j ∈ s, algebraMap A Aq (q₁ ^ R * q₂ ^ (2 * R)) • (g j • v j) =
          LocalizedModule.mk
            (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R)) • bm j)
            (1 : S) := by
        rw [show LocalizedModule.mk (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R)) • bm j) (1 : S) = ∑ j ∈ s, LocalizedModule.mk ((ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R)) • bm j) (1 : S) from map_sum (LocalizedModule.mkLinearMap S M) _ _]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : gr j + bk j ≤ R := Finset.le_sup (f := fun j => gr j + bk j) hj
        dsimp only [v]; rw [hga j, smul_smul]
        have haq : algebraMap A Aq (q₁ ^ R * q₂ ^ (2 * R)) *
            IsLocalization.mk' Aq (ga j) (⟨(q₁ * q₂) ^ gr j, ⟨gr j, rfl⟩⟩ : S) =
            algebraMap A Aq
              (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R) * q₁ ^ bk j) := by
          rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
          refine congrArg (algebraMap A Aq) ?_
          have hR1 : R = (R - gr j - bk j) + bk j + gr j := by omega
          have hR2 : 2 * R = (R - gr j - bk j) + (bk j + R) + gr j := by omega
          rw [show q₁ ^ R * q₂ ^ (2 * R) = q₁ ^ ((R - gr j - bk j) + bk j + gr j) *
            q₂ ^ ((R - gr j - bk j) + (bk j + R) + gr j) by rw [← hR1, ← hR2]]
          simp only [mul_pow, pow_add]; ring
        rw [haq, algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, by simp only [one_smul, Submonoid.smul_def, ← mul_smul]
                      exact congrArg (· • bm j) (by simp only [mul_pow, pow_add]; ring)⟩
      rw [h2] at h1
      rw [← LocalizedModule.zero_mk (1 : S)] at h1
      rcases LocalizedModule.mk_eq.mp h1 with ⟨⟨_, t, rfl⟩, ht⟩
      simp only [one_smul, smul_zero] at ht
      have h0S : LocalizedModule.mk
          (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j)
          (1 : S) = 0 := by
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
        refine ⟨(⟨(q₁ * q₂) ^ (t + R), ⟨t + R, rfl⟩⟩ : S), ?_⟩
        simp only [one_smul, smul_zero, Submonoid.smul_def, Finset.smul_sum] at ht ⊢
        have hqr := congrArg (q₁ ^ R • ·) ht
        simp only [smul_zero, Finset.smul_sum] at hqr
        rw [← hqr]; refine Finset.sum_congr rfl fun j _ => ?_
        repeat rw [smul_smul]
        exact congrArg (· • bm j) (by simp only [mul_pow, pow_add]; ring)
      exact h0S
    rw [← LocalizedModule.zero_mk (1 : S)] at hzero
    rcases LocalizedModule.mk_eq.mp hzero with ⟨⟨_, t, rfl⟩, ht⟩
    simp only [one_smul, smul_zero, Finset.smul_sum] at ht

    have hsum1 : ∑ j ∈ s,
        algebraMap A A₁
          (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j * q₁ ^ bk j) •
          b j = 0 := by
      have heq1 : ∑ j ∈ s,
          algebraMap A A₁
            (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j * q₁ ^ bk j) •
            b j =
          LocalizedModule.mk
            (∑ j ∈ s,
              (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j)
            (1 : S₁) := by
        have hms3 := map_sum (LocalizedModule.mkLinearMap S₁ M)
          (fun j => (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j) s
        change LocalizedModule.mk _ (1 : S₁) = _ at hms3
        rw [hms3]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hbm j, algebraMap_smul, LocalizedModule.smul'_mk]
        change LocalizedModule.mk _ (⟨q₁ ^ bk j, ⟨bk j, rfl⟩⟩ : S₁) =
          LocalizedModule.mk _ (1 : S₁)
        rw [LocalizedModule.mk_eq]
        refine ⟨1, by simp only [one_smul, Submonoid.smul_def]; rw [smul_smul]; exact congrArg (· • bm j) (by ring)⟩
      rw [heq1, ← LocalizedModule.zero_mk (1 : S₁), LocalizedModule.mk_eq]
      refine ⟨(⟨q₁ ^ t, ⟨t, rfl⟩⟩ : S₁), ?_⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def, Finset.smul_sum] at ht ⊢
      rw [← ht]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul]; exact congrArg (· • bm j) (by simp only [mul_pow]; ring)
    have hi0 := linearIndependent_iff'.mp b.linearIndependent s _ hsum1 i hi
    rcases (IsLocalization.map_eq_zero_iff S₁ A₁ _).mp hi0 with ⟨⟨_, u, rfl⟩, hu⟩
    rw [hga i, IsLocalization.mk'_eq_zero_iff]
    refine ⟨(⟨(q₁ * q₂) ^ (u + t + R), ⟨u + t + R, rfl⟩⟩ : S), ?_⟩
    have hle : gr i + bk i ≤ R := Finset.le_sup (f := fun j => gr j + bk j) hi
    have hu' : q₁ ^ u *
        (q₂ ^ t * ga i * (q₁ * q₂) ^ (R - gr i - bk i) * q₂ ^ bk i * q₁ ^ bk i) = 0 := hu
    have hfact : (q₁ * q₂) ^ (u + t + R) * ga i =
        (q₁ ^ u * (q₂ ^ t * ga i * (q₁ * q₂) ^ (R - gr i - bk i) * q₂ ^ bk i * q₁ ^ bk i)) *
          (q₁ ^ (t + gr i) * q₂ ^ (u + gr i)) := by
      have : R = (R - gr i - bk i) + bk i + gr i := by omega
      conv_lhs => rw [this]
      simp only [mul_pow, pow_add]; ring
    rw [hfact, hu', zero_mul]
  exact Module.Free.of_basis (Module.Basis.mk hli hsp.ge)

lemma module_free_away_mul_right {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (q₁ : A) {q₂ : A}
    (hfree : Module.Free (Localization.Away q₂) (LocalizedModule (Submonoid.powers q₂) M)) :
    Module.Free (Localization.Away (q₁ * q₂)) (LocalizedModule (Submonoid.powers (q₁ * q₂)) M) := by
  have heq : q₂ * q₁ = q₁ * q₂ := mul_comm q₂ q₁
  exact heq ▸ module_free_away_mul_left q₁ hfree

noncomputable def locModMapAway {A X Y : Type*} [CommRing A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (q : A) (α : X →ₗ[A] Y) :
    LocalizedModule (Submonoid.powers q) X →ₗ[Localization.Away q]
      LocalizedModule (Submonoid.powers q) Y :=
  { LocalizedModule.map (Submonoid.powers q) α with
    map_smul' := fun c u => by
      let S := Submonoid.powers q
      let Aq := Localization.Away q
      obtain ⟨p, hc⟩ := IsLocalization.surj S c
      have hmapA : ∀ (r : A) (v : LocalizedModule S X),
          LocalizedModule.map S α (r • v) = r • LocalizedModule.map S α v := fun r v => by
        induction v using LocalizedModule.induction_on with | h z sz =>
        rw [LocalizedModule.smul'_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
          LocalizedModule.smul'_mk, map_smul]
      refine (IsLocalization.map_units Aq p.2).smul_left_cancel.mp ?_
      dsimp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, RingHom.id_apply]
      have hlhs : p.2.1 • (c • u) = p.1 • u := by
        rw [← algebraMap_smul Aq p.2.1 (c • u), smul_smul, mul_comm, hc, algebraMap_smul]
      have hrhs : algebraMap A Aq p.2.1 • (c • (LocalizedModule.map S α) u) =
          p.1 • (LocalizedModule.map S α) u := by
        rw [smul_smul, mul_comm, hc, algebraMap_smul]
      change algebraMap A Aq p.2.1 • (LocalizedModule.map S α) (c • u) =
        algebraMap A Aq p.2.1 • (c • (LocalizedModule.map S α) u)
      rw [algebraMap_smul Aq p.2.1 ((LocalizedModule.map S α) (c • u)), ← hmapA,
        hlhs, hmapA, hrhs] }

lemma locModMapAway_mk {A X Y : Type*} [CommRing A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (q : A) (α : X →ₗ[A] Y) (x : X) (s : Submonoid.powers q) :
    locModMapAway q α (LocalizedModule.mk x s) = LocalizedModule.mk (α x) s :=
  LocalizedModule.map_mk (Submonoid.powers q) α x s

lemma smul_mk_mvQuot {A σ : Type*} [CommRing A] (I : Ideal (MvPolynomial σ A))
    (a : A) (g : MvPolynomial σ A) :
    a • Ideal.Quotient.mk I g = Ideal.Quotient.mk I (MvPolynomial.C a * g) := by
  change Ideal.Quotient.mk I (a • g) = _
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem cyclic_generic_freeness_away {A : Type*} [CommRing A] [IsDomain A] :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) A)),
      ∃ q : A, q ≠ 0 ∧
        Module.Free (Localization.Away q)
          (LocalizedModule (Submonoid.powers q) (MvPolynomial (Fin n) A ⧸ I))
  | 0, I => by
    by_cases hbot : ∃ a : A, a ≠ 0 ∧ MvPolynomial.C a ∈ I
    · rcases hbot with ⟨a, ha, haI⟩
      refine ⟨a, ha, ?_⟩
      have : Subsingleton
          (LocalizedModule (Submonoid.powers a) (MvPolynomial (Fin 0) A ⧸ I)) :=
        ⟨fun z w => by
          suffices hz : ∀ u : LocalizedModule (Submonoid.powers a) (MvPolynomial (Fin 0) A ⧸ I),
              u = 0 from (hz z).trans (hz w).symm
          intro u
          induction u using LocalizedModule.induction_on with
          | h x s =>
            rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
            rw [← LocalizedModule.zero_mk (1 : Submonoid.powers a), LocalizedModule.mk_eq]
            refine ⟨⟨a, ⟨1, pow_one a⟩⟩, ?_⟩
            simp only [one_smul, smul_zero]
            rw [Submonoid.smul_def]; change Ideal.Quotient.mk I (a • g) = 0
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right g haI)⟩
      exact Module.Free.of_subsingleton (Localization.Away a)
        (LocalizedModule (Submonoid.powers a) (MvPolynomial (Fin 0) A ⧸ I))
    · push Not at hbot
      have hI : I = ⊥ := le_antisymm (fun g hg => by
        have hgC : g = MvPolynomial.C (MvPolynomial.coeff 0 g) := by
          ext s; rw [Subsingleton.elim s 0, MvPolynomial.coeff_C, if_pos rfl]
        by_cases hc : MvPolynomial.coeff 0 g = 0
        · rw [hgC, hc, map_zero]; exact Ideal.zero_mem ⊥
        · exact absurd (hgC ▸ hg) (hbot _ hc)) zero_le
      refine ⟨1, one_ne_zero, ?_⟩
      let S₁ := Submonoid.powers (1 : A)
      let A₁ := Localization.Away (1 : A)
      let e : A₁ ≃ₗ[A₁] LocalizedModule S₁ (MvPolynomial (Fin 0) A ⧸ I) :=
        LinearEquiv.ofBijective
          ((LinearMap.id : A₁ →ₗ[A₁] A₁).smulRight
              (LocalizedModule.mk (Ideal.Quotient.mk I 1) 1))
          ⟨fun u v huv => by
            obtain ⟨⟨a, _, _, rfl⟩, ha⟩ := IsLocalization.surj S₁ (u - v)
            have h0 : (u - v) • LocalizedModule.mk (Ideal.Quotient.mk I 1) (1 : S₁) = 0 := by
              have hmap := map_sub ((LinearMap.id : A₁ →ₗ[A₁] A₁).smulRight
                (LocalizedModule.mk (Ideal.Quotient.mk I 1) (1 : S₁))) u v
              simpa only [LinearMap.smulRight_apply, LinearMap.id_apply, huv, sub_self] using hmap
            have ha' : u - v = algebraMap A A₁ a := by simpa only [one_pow, map_one, mul_one] using ha
            rw [ha', algebraMap_smul, LocalizedModule.smul'_mk,
              ← LocalizedModule.zero_mk (1 : S₁)] at h0
            rcases LocalizedModule.mk_eq.mp h0 with ⟨⟨_, _, rfl⟩, ht⟩
            simp only [one_pow, one_smul, smul_zero] at ht
            have haI : MvPolynomial.C a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simp only [Submonoid.smul_def, one_smul] at ht; change Ideal.Quotient.mk I (a • 1) = 0 at ht; rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one] at ht)
            have ha0 : a = 0 := by
              rw [hI, Ideal.mem_bot] at haI
              simpa using congrArg (MvPolynomial.coeff 0) haI
            exact sub_eq_zero.mp (by rw [ha', ha0, map_zero]),
           fun z => by
            induction z using LocalizedModule.induction_on with
            | h x s =>
              rcases s with ⟨_, _, rfl⟩
              rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
              have hgC : g = MvPolynomial.C (MvPolynomial.coeff 0 g) := by
                ext t; rw [Subsingleton.elim t 0, MvPolynomial.coeff_C, if_pos rfl]
              refine ⟨algebraMap A A₁ (MvPolynomial.coeff 0 g), ?_⟩
              dsimp only [LinearMap.smulRight_apply, LinearMap.id_apply]
              rw [algebraMap_smul, LocalizedModule.smul'_mk,
                LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
              simp only [Submonoid.smul_def, one_pow, one_smul]
              change Ideal.Quotient.mk I (MvPolynomial.coeff 0 g • 1) = Ideal.Quotient.mk I g
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one, ← hgC]⟩
      exact Module.Free.of_equiv e
  | m + 1, I => by
    classical
    by_cases hIbot : I = ⊥
    ·
      subst hIbot
      refine ⟨1, one_ne_zero, ?_⟩
      let S₁ := Submonoid.powers (1 : A)
      let A₁ := Localization.Away (1 : A)
      let v : (Fin (m + 1) →₀ ℕ) → LocalizedModule S₁ (MvPolynomial (Fin (m + 1)) A ⧸ (⊥ : Ideal _)) :=
        fun s => LocalizedModule.mk (Ideal.Quotient.mk ⊥ (MvPolynomial.monomial s 1)) 1
      have hli : LinearIndependent A₁ v := by
        rw [linearIndependent_iff']; intro t g hsum s hs
        have hgj : ∀ u, ∃ a : A, g u = algebraMap A A₁ a := fun u => by
          obtain ⟨⟨a, _, _, rfl⟩, ha⟩ := IsLocalization.surj S₁ (g u)
          exact ⟨a, by simpa using ha⟩
        choose ga hga using hgj
        have heq : ∑ u ∈ t, g u • v u =
            LocalizedModule.mk
              (Ideal.Quotient.mk ⊥ (∑ u ∈ t, MvPolynomial.monomial u (ga u))) 1 := by
          have hms : LocalizedModule.mk (Ideal.Quotient.mk (⊥ : Ideal _) (∑ u ∈ t, MvPolynomial.monomial u (ga u))) (1 : S₁) =
              ∑ u ∈ t, LocalizedModule.mk (Ideal.Quotient.mk (⊥ : Ideal _) (MvPolynomial.monomial u (ga u))) (1 : S₁) := by
            rw [map_sum]; exact map_sum (LocalizedModule.mkLinearMap S₁ _) _ _
          rw [hms]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hga u]; dsimp only [v]
          rw [algebraMap_smul, LocalizedModule.smul'_mk]
          congr 1
          change Ideal.Quotient.mk ⊥ (ga u • MvPolynomial.monomial u 1) = _
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
        rw [heq] at hsum
        rw [← LocalizedModule.zero_mk (1 : S₁)] at hsum
        rcases LocalizedModule.mk_eq.mp hsum with ⟨⟨_, _, rfl⟩, h0⟩
        simp only [Submonoid.mk_smul, one_pow, one_smul, smul_zero] at h0
        replace h0 : ∑ u ∈ t, MvPolynomial.monomial u (ga u) = 0 := by
          simpa only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] using h0
        have hcs := congrArg (MvPolynomial.coeff s) h0
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcs
        rw [Finset.sum_eq_single s (fun u _ hu => if_neg hu) (fun h => absurd hs h), if_pos rfl] at hcs
        rw [hga s, hcs, map_zero]
      have hsp : Submodule.span A₁ (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ => by
        induction z using LocalizedModule.induction_on with
        | h x s =>
          rcases s with ⟨_, k, rfl⟩
          rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
          have hf : LocalizedModule.mk (Ideal.Quotient.mk (⊥ : Ideal _) f)
                (⟨1 ^ k, k, rfl⟩ : S₁) =
              ∑ u ∈ f.support, algebraMap A A₁ (f.coeff u) • v u := by
            conv_lhs => rw [MvPolynomial.as_sum f]
            rw [map_sum]
            have h1 : (⟨1 ^ k, k, rfl⟩ : S₁) = 1 := Subtype.ext (one_pow k)
            have hms := map_sum
              (LocalizedModule.mkLinearMap S₁
                (MvPolynomial (Fin (m + 1)) A ⧸ (⊥ : Ideal (MvPolynomial (Fin (m + 1)) A))))
              (fun u => Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin (m + 1)) A))
                (MvPolynomial.monomial u (f.coeff u))) f.support
            change LocalizedModule.mk _ (1 : S₁) = _ at hms
            rw [h1, hms]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [v]
            rw [algebraMap_smul, LocalizedModule.smul'_mk, smul_mk_mvQuot,
              MvPolynomial.C_mul_monomial, mul_one]
            rfl
          rw [hf]
          exact Submodule.sum_mem _ fun u _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
      exact Module.Free.of_basis (Module.Basis.mk hli hsp.ge)
    · obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hIbot (le_antisymm (fun g hg => hall g hg) zero_le)
      let σ := IntPolyAuto.nagata m (f.totalDegree + 1)
      obtain ⟨E, a₀, ha₀, hlead, hhi⟩ := nagata_leading_coeff hf0
      let I' : Ideal (MvPolynomial (Fin (m + 1)) A) := Ideal.map (σ.fwdHom A).toRingHom I
      let M' := MvPolynomial (Fin (m + 1)) A ⧸ I'

      let eRing : (MvPolynomial (Fin (m + 1)) A ⧸ I) ≃+* M' :=
        Ideal.quotEquivOfEq (rfl : I' = Ideal.map (σ.fwdHom A).toRingHom I) |> fun _ =>
          RingEquiv.ofBijective
            (Ideal.Quotient.lift I ((Ideal.Quotient.mk I').comp (σ.fwdHom A).toRingHom)
              fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hg))
            ⟨fun x y hxy => by
              rcases Ideal.Quotient.mk_surjective x with ⟨gx, rfl⟩
              rcases Ideal.Quotient.mk_surjective y with ⟨gy, rfl⟩
              have hm : σ.fwdHom A (gx - gy) ∈ I' := by
                rw [map_sub]; exact Ideal.Quotient.eq.mp hxy
              rcases (Ideal.mem_map_iff_of_surjective _ (σ.equiv A).surjective).mp hm
                with ⟨w, hw, heq⟩
              exact Ideal.Quotient.eq.mpr ((σ.equiv A).injective heq.symm ▸ hw),
             fun y => by
              rcases Ideal.Quotient.mk_surjective y with ⟨gy, rfl⟩
              exact ⟨Ideal.Quotient.mk I (σ.bwdHom A gy),
                congrArg (Ideal.Quotient.mk I') (IntPolyAuto.fwdHom_bwdHom σ A gy)⟩⟩
      let eM : (MvPolynomial (Fin (m + 1)) A ⧸ I) ≃ₗ[A] M' :=
        { eRing with
          map_smul' := fun a x => by
            rcases Ideal.Quotient.mk_surjective x with ⟨gx, rfl⟩
            change Ideal.Quotient.mk I' (σ.fwdHom A (a • gx)) =
              Ideal.Quotient.mk I' (a • σ.fwdHom A gx)
            rw [map_smul] }

      let Sm := MvPolynomial (Fin m) A
      let xm : M' := Ideal.Quotient.mk I' (MvPolynomial.X (Fin.last m))
      let F : ℕ → Submodule A M' := fun j =>
        { carrier := {z | ∃ p : Polynomial Sm, (∀ d, j ≤ d → p.coeff d = 0) ∧
            z = Ideal.Quotient.mk I' (fromLastPoly m p)}
          zero_mem' := ⟨0, fun _ _ => Polynomial.coeff_zero _, by simp [fromLastPoly]⟩
          add_mem' := by
            rintro _ _ ⟨p₁, h1, rfl⟩ ⟨p₂, h2, rfl⟩
            exact ⟨p₁ + p₂, fun d hd => by rw [Polynomial.coeff_add, h1 d hd, h2 d hd, add_zero],
              by simp [fromLastPoly, Polynomial.eval₂_add]⟩
          smul_mem' := by
            rintro a _ ⟨p, hp, rfl⟩
            refine ⟨Polynomial.C (MvPolynomial.C a) * p,
              fun d hd => by rw [Polynomial.coeff_C_mul, hp d hd, mul_zero], ?_⟩
            rw [smul_mk_mvQuot]; congr 1
            simp [fromLastPoly, initMvEmb] }
      have hF_mono : ∀ j, F j ≤ F (j + 1) := fun j _ ⟨p, hp, hz⟩ =>
        ⟨p, fun d hd => hp d (by omega), hz⟩

      let J : ℕ → Ideal Sm := fun j =>
        { carrier := {r | Ideal.Quotient.mk I'
            (initMvEmb m r * MvPolynomial.X (Fin.last m) ^ j) ∈ F j}
          zero_mem' := by simp [(F j).zero_mem]
          add_mem' := fun {r₁ r₂} h1 h2 => by
            change Ideal.Quotient.mk I'
              (initMvEmb m (r₁ + r₂) * MvPolynomial.X (Fin.last m) ^ j) ∈ F j
            rw [map_add, add_mul, map_add]; exact (F j).add_mem h1 h2
          smul_mem' := fun s {r} ⟨p, hp, hr⟩ => by
            refine ⟨Polynomial.C s * p,
              fun d hd => by rw [Polynomial.coeff_C_mul, hp d hd, mul_zero], ?_⟩
            have hm : Ideal.Quotient.mk I' (fromLastPoly m (Polynomial.C s * p)) =
                Ideal.Quotient.mk I' (initMvEmb m s) *
                  Ideal.Quotient.mk I' (fromLastPoly m p) := by
              simp [fromLastPoly, Polynomial.eval₂_mul]
            rw [hm, ← hr, ← map_mul]
            congr 1; simp [smul_eq_mul, map_mul, mul_assoc] }

      choose qj hqj hfree_j using fun j : Fin E => cyclic_generic_freeness_away m (J j.1)

      have hF_free : ∀ (t : ℕ) (ht : t ≤ E), ∃ qt : A, qt ≠ 0 ∧
          Module.Free (Localization.Away qt) (LocalizedModule (Submonoid.powers qt) (F t)) := by
        intro t; induction t with
        | zero =>
          intro _
          have : Subsingleton (F 0) := ⟨fun ⟨_, p, hp, hz⟩ ⟨_, q, hq, hw⟩ => Subtype.ext (by
            have hp0 : p = 0 := Polynomial.ext fun d => hp d (Nat.zero_le d)
            have hq0 : q = 0 := Polynomial.ext fun d => hq d (Nat.zero_le d)
            simp [hz, hw, hp0, hq0, fromLastPoly])⟩
          refine ⟨1, one_ne_zero, ?_⟩
          have : Subsingleton (LocalizedModule (Submonoid.powers (1 : A)) (F 0)) :=
            ⟨fun u v => by
              induction u using LocalizedModule.induction_on with | h x sx =>
              induction v using LocalizedModule.induction_on with | h y sy =>
              rcases sx with ⟨_, _, rfl⟩; rcases sy with ⟨_, _, rfl⟩
              rw [Subsingleton.elim x y, LocalizedModule.mk_eq]; exact ⟨1, by simp⟩⟩
          exact Module.Free.of_subsingleton (Localization.Away (1 : A)) _
        | succ t iht =>
          intro ht
          obtain ⟨qt, hqt, hft⟩ := iht (by omega)
          let j : Fin E := ⟨t, ht⟩
          let q : A := qt * qj j
          have hq0 : q ≠ 0 := mul_ne_zero hqt (hqj j)
          have hft_q : Module.Free (Localization.Away q)
              (LocalizedModule (Submonoid.powers q) (F t)) :=
            module_free_away_mul_left (qj j) hft
          have hfj_q : Module.Free (Localization.Away q)
              (LocalizedModule (Submonoid.powers q) (Sm ⧸ J t)) :=
            module_free_away_mul_right qt (hfree_j j)

          let inc : F t →ₗ[A] F (t + 1) := Submodule.inclusion (hF_mono t)
          have hpr_ex : ∀ y : F (t + 1), ∃! w : Sm ⧸ J t,
              ∃ r : Sm, w = Ideal.Quotient.mk (J t) r ∧
                y.1 - Ideal.Quotient.mk I' (initMvEmb m r * MvPolynomial.X (Fin.last m) ^ t) ∈
                  F t := by
            rintro ⟨z, p, hp, rfl⟩
            refine ⟨Ideal.Quotient.mk (J t) (p.coeff t), ⟨p.coeff t, rfl, ?_⟩, ?_⟩
            · refine ⟨p - Polynomial.monomial t (p.coeff t), fun d hd => ?_, ?_⟩
              · rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
                rcases eq_or_lt_of_le hd with rfl | hlt
                · simp
                · rw [hp d (by omega), if_neg hlt.ne, sub_zero]
              · simp [fromLastPoly, Polynomial.eval₂_sub, Polynomial.eval₂_monomial]
            · rintro _ ⟨r, rfl, hr⟩
              refine Ideal.Quotient.eq.mpr ?_
              change Ideal.Quotient.mk I'
                (initMvEmb m (r - p.coeff t) * MvPolynomial.X (Fin.last m) ^ t) ∈ F t
              have h1 : Ideal.Quotient.mk I' (fromLastPoly m p) -
                  Ideal.Quotient.mk I'
                    (initMvEmb m (p.coeff t) * MvPolynomial.X (Fin.last m) ^ t) ∈ F t :=
                ⟨p - Polynomial.monomial t (p.coeff t), fun d hd => by
                  rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
                  rcases eq_or_lt_of_le hd with rfl | hlt
                  · simp
                  · rw [hp d (by omega), if_neg hlt.ne, sub_zero],
                  by simp [fromLastPoly, Polynomial.eval₂_sub, Polynomial.eval₂_monomial]⟩
              have hsub := (F t).sub_mem h1 hr
              convert hsub using 1
              simp only [map_sub, sub_mul]; ring
          let pr : F (t + 1) →ₗ[A] (Sm ⧸ J t) :=
            { toFun := fun y => (hpr_ex y).exists.choose
              map_add' := fun y₁ y₂ => by
                rcases (hpr_ex y₁).exists.choose_spec with ⟨r₁, hr₁, h1⟩
                rcases (hpr_ex y₂).exists.choose_spec with ⟨r₂, hr₂, h2⟩
                exact ((hpr_ex (y₁ + y₂)).unique
                  (hpr_ex (y₁ + y₂)).exists.choose_spec
                  ⟨r₁ + r₂, by rw [hr₁, hr₂, map_add], by
                    have := (F t).add_mem h1 h2
                    convert this using 1
                    simp only [Submodule.coe_add, map_add, add_mul]; ring⟩)
              map_smul' := fun a y => by
                rcases (hpr_ex y).exists.choose_spec with ⟨r, hr, h1⟩
                exact ((hpr_ex (a • y)).unique
                  (hpr_ex (a • y)).exists.choose_spec
                  ⟨a • r, by rw [hr]; rfl, by
                    have := (F t).smul_mem a h1
                    convert this using 1
                    rw [smul_sub, Submodule.coe_smul]
                    congr 1
                    symm; rw [smul_mk_mvQuot]; congr 1
                    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, mul_assoc]
                    congr 1
                    exact (AlgHom.commutes (initMvEmb m) a).symm⟩) }
          have hpr_surj : Function.Surjective pr := fun w => by
            rcases Ideal.Quotient.mk_surjective w with ⟨r, rfl⟩
            let y : F (t + 1) :=
              ⟨Ideal.Quotient.mk I' (initMvEmb m r * MvPolynomial.X (Fin.last m) ^ t),
               Polynomial.monomial t r,
               fun d hd => by rw [Polynomial.coeff_monomial, if_neg (by omega)],
               by simp [fromLastPoly, Polynomial.eval₂_monomial]⟩
            refine ⟨y, ((hpr_ex y).unique (hpr_ex y).exists.choose_spec
              ⟨r, rfl, by change y.1 - _ ∈ F t; dsimp only [y]; rw [sub_self]; exact (F t).zero_mem⟩)⟩
          have hpr_ker : LinearMap.ker pr = LinearMap.range inc := by
            ext y; constructor
            · intro hy
              rcases (hpr_ex y).exists.choose_spec with ⟨r, hr, h1⟩
              change (hpr_ex y).exists.choose = 0 at hy
              rw [hy] at hr
              have hrJ : r ∈ J t := Ideal.Quotient.eq_zero_iff_mem.mp hr.symm
              have hyF : y.1 ∈ F t := by
                have := (F t).add_mem h1 hrJ; simpa using this
              exact ⟨⟨y.1, hyF⟩, rfl⟩
            · rintro ⟨x, rfl⟩
              exact (hpr_ex (inc x)).unique (hpr_ex (inc x)).exists.choose_spec
                ⟨0, by simp, by change x.1 - _ ∈ F t; simp [x.2]⟩

          let incL := locModMapAway q inc
          let prL := locModMapAway q pr
          refine ⟨q, hq0, module_free_of_ses incL prL ?_ ?_ ?_ hft_q hfj_q⟩
          · intro u v huv
            induction u using LocalizedModule.induction_on with | h x sx =>
            induction v using LocalizedModule.induction_on with | h y sy =>
            rw [locModMapAway_mk, locModMapAway_mk] at huv
            rcases LocalizedModule.mk_eq.mp huv with ⟨sz, hsz⟩
            exact LocalizedModule.mk_eq.mpr ⟨sz, Subtype.ext (by
              have hval := congrArg Subtype.val hsz
              simpa only [inc, Submodule.coe_inclusion, Submonoid.smul_def,
                Submodule.coe_smul_of_tower] using hval)⟩
          · intro w
            induction w using LocalizedModule.induction_on with | h z sz =>
            rcases hpr_surj z with ⟨y, rfl⟩
            exact ⟨LocalizedModule.mk y sz, locModMapAway_mk q pr y sz⟩
          · ext u; constructor
            · intro hu
              induction u using LocalizedModule.induction_on with | h y sy =>
              have hu0 : LocalizedModule.mk (pr y) sy = 0 :=
                (locModMapAway_mk q pr y sy).symm.trans (LinearMap.mem_ker.mp hu)
              rw [← LocalizedModule.zero_mk (1 : Submonoid.powers q)] at hu0
              rcases LocalizedModule.mk_eq.mp hu0 with ⟨sz, hsz⟩
              simp only [Submonoid.smul_def, one_smul, smul_zero, ← map_smul] at hsz
              rcases hpr_ker ▸ LinearMap.mem_ker.mpr hsz with ⟨x, hx⟩
              refine ⟨LocalizedModule.mk x (sz * sy), ?_⟩
              rw [locModMapAway_mk]
              rw [hx, LocalizedModule.mk_eq]
              refine ⟨1, by simp only [one_smul, Submonoid.smul_def]
                            rw [Submonoid.coe_mul, mul_comm sz.1 sy.1, mul_smul]⟩
            · rintro ⟨v, rfl⟩
              induction v using LocalizedModule.induction_on with | h x sx =>
              change prL (incL (LocalizedModule.mk x sx)) = 0
              rw [locModMapAway_mk, locModMapAway_mk]
              have h0 : pr (inc x) = 0 := LinearMap.mem_ker.mp (hpr_ker ▸ ⟨x, rfl⟩)
              rw [h0, LocalizedModule.zero_mk]
      obtain ⟨qE, hqE, hfreeE⟩ := hF_free E le_rfl
      let q : A := qE * a₀
      have hq0 : q ≠ 0 := mul_ne_zero hqE ha₀
      have hFE_q : Module.Free (Localization.Away q)
          (LocalizedModule (Submonoid.powers q) (F E)) :=
        module_free_away_mul_left a₀ hfreeE

      have hred : ∀ (d : ℕ) (p : Polynomial Sm), (∀ j, d ≤ j → p.coeff j = 0) →
          ∃ k : ℕ, (a₀ ^ k) • Ideal.Quotient.mk I' (fromLastPoly m p) ∈ F E := by
        intro d; induction d with
        | zero =>
          intro p hp; refine ⟨0, p, fun j _ => hp j (Nat.zero_le j), by simp⟩
        | succ d ihd =>
          intro p hp
          by_cases hdE : d < E
          · exact ⟨0, p, fun j hj => hp j (by omega), by simp⟩
          · push Not at hdE
            let gP : Polynomial Sm := toLastPoly m (σ.fwdHom A f)
            let p' : Polynomial Sm :=
              Polynomial.C (MvPolynomial.C a₀) * p -
                Polynomial.monomial (d - E) (p.coeff d) * gP
            have hp'_hi : ∀ j, d ≤ j → p'.coeff j = 0 := fun j hj => by
              dsimp only [p']
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow_mul']
              rcases eq_or_lt_of_le hj with rfl | hlt
              · rw [if_pos (by omega), show d - (d - E) = E by omega, hlead, mul_comm, sub_self]
              · rw [hp j hlt, mul_zero, zero_sub, neg_eq_zero]
                split_ifs with hle
                · rw [hhi (j - (d - E)) (by omega), mul_zero]
                · rw [mul_zero]
            obtain ⟨k, hk⟩ := ihd p' hp'_hi
            refine ⟨k + 1, ?_⟩
            have hgP_mem : fromLastPoly m gP ∈ I' := by
              dsimp only [gP]; rw [fromLastPoly_toLastPoly]
              exact Ideal.mem_map_of_mem _ hfI
            have hp'_mk : Ideal.Quotient.mk I' (fromLastPoly m p') =
                a₀ • Ideal.Quotient.mk I' (fromLastPoly m p) := by
              have hfl_sub : ∀ q₁ q₂ : Polynomial (MvPolynomial (Fin m) A),
                  fromLastPoly m (q₁ - q₂) = fromLastPoly m q₁ - fromLastPoly m q₂ :=
                fun _ _ => Polynomial.eval₂_sub (initMvEmb m).toRingHom
              have hfl_mul : ∀ q₁ q₂ : Polynomial (MvPolynomial (Fin m) A),
                  fromLastPoly m (q₁ * q₂) = fromLastPoly m q₁ * fromLastPoly m q₂ :=
                fun _ _ => Polynomial.eval₂_mul (initMvEmb m).toRingHom
                  (MvPolynomial.X (Fin.last m))
              dsimp only [p']
              rw [hfl_sub, hfl_mul, hfl_mul, map_sub, map_mul, map_mul,
                Ideal.Quotient.eq_zero_iff_mem.mpr hgP_mem, mul_zero, sub_zero, smul_mk_mvQuot]
              simp [fromLastPoly, initMvEmb]
            rw [pow_succ, mul_smul, ← hp'_mk]; exact hk
      let incE : F E →ₗ[A] M' := (F E).subtype
      let compE : F E →ₗ[A] (MvPolynomial (Fin (m + 1)) A ⧸ I) :=
        eM.symm.toLinearMap.comp incE
      let phiL := locModMapAway q compE
      have hphi_bij : Function.Bijective phiL := by
        refine ⟨fun u v huv => ?_, fun w => ?_⟩
        · induction u using LocalizedModule.induction_on with | h x sx =>
          induction v using LocalizedModule.induction_on with | h y sy =>
          rw [locModMapAway_mk, locModMapAway_mk] at huv
          rcases LocalizedModule.mk_eq.mp huv with ⟨sz, hsz⟩
          simp only [Submonoid.smul_def, ← map_smul] at hsz
          have hinj : Function.Injective compE := eM.symm.injective.comp Subtype.val_injective
          exact LocalizedModule.mk_eq.mpr ⟨sz, hinj hsz⟩
        · induction w using LocalizedModule.induction_on with | h z sz =>
          rcases Ideal.Quotient.mk_surjective (eM z) with ⟨gz, hgz⟩
          let pz := toLastPoly m gz
          obtain ⟨k, hk⟩ := hred (pz.natDegree + 1) pz
            (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
          have hgz_eq : Ideal.Quotient.mk I' (fromLastPoly m pz) = eM z := by
            dsimp only [pz]; rw [fromLastPoly_toLastPoly, hgz]
          rw [hgz_eq] at hk
          have hqk : q ^ k • eM z ∈ F E := by
            dsimp only [q]; rw [mul_pow, mul_smul]; exact (F E).smul_mem (qE ^ k) hk
          refine ⟨LocalizedModule.mk ⟨q ^ k • eM z, hqk⟩ (⟨q ^ k, k, rfl⟩ * sz), ?_⟩
          rw [locModMapAway_mk]
          change LocalizedModule.mk (eM.symm (q ^ k • eM z)) (⟨q ^ k, k, rfl⟩ * sz) =
            LocalizedModule.mk z sz
          rw [map_smul, eM.symm_apply_apply, LocalizedModule.mk_eq]
          exact ⟨1, by simp only [one_smul, Submonoid.smul_def]
                       rw [Submonoid.coe_mul, mul_comm (q ^ k) sz.1, mul_smul]⟩
      let ePhi : LocalizedModule (Submonoid.powers q) (F E) ≃ₗ[Localization.Away q]
          LocalizedModule (Submonoid.powers q) (MvPolynomial (Fin (m + 1)) A ⧸ I) :=
        LinearEquiv.ofBijective phiL hphi_bij
      exact ⟨q, hq0, Module.Free.of_equiv ePhi⟩

lemma nzd_fiber_psi_leftInv {A : Type*} [CommRing A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (q : A)
    {ι : Type*}
    (b : Module.Basis ι (Localization.Away q)
      (LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h))))
    {L : Type*} [Field L] (φ : A →+* L)
    (hS_unit : ∀ s : Submonoid.powers q, IsUnit (φ s.1))
    (Θ₀ : MvPolynomial (Fin n) L →ₗ[L] (ι →₀ L))
    (hΘ₀_map : ∀ g : MvPolynomial (Fin n) A,
      Θ₀ (MvPolynomial.map φ g) =
        Finsupp.mapRange (IsLocalization.lift (M := Submonoid.powers q) hS_unit)
          (map_zero _)
          (b.repr (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span (Set.range h)) g) 1))) :
    ∃ Ψ : (ι →₀ L) →ₗ[L]
        (MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))),
      ∀ w : MvPolynomial (Fin n) L,
        Ψ (Θ₀ w) =
          Ideal.Quotient.mk (Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))) w := by
  classical
  let SA := MvPolynomial (Fin n) A
  let I : Ideal SA := Ideal.span (Set.range h)
  let S := Submonoid.powers q
  let Aq := Localization.Away q
  let Mq := LocalizedModule S (SA ⧸ I)
  let SL := MvPolynomial (Fin n) L
  let IL : Ideal SL := Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))
  let φq : Aq →+* L := IsLocalization.lift (M := S) hS_unit
  have hφq_eq : ∀ a : A, φq (algebraMap A Aq a) = φ a :=
    IsLocalization.lift_eq (M := S) hS_unit
  let mkq : SA → Mq := fun g => LocalizedModule.mk (Ideal.Quotient.mk I g) 1
  let mapF : (ι →₀ Aq) → (ι →₀ L) := Finsupp.mapRange φq (map_zero φq)

  let _ : Module A (SL ⧸ IL) := Module.compHom (SL ⧸ IL) φ
  have hSu : ∀ s : S, IsUnit (Algebra.lsmul A A (SL ⧸ IL) s.1) := fun s => by
    have hs0 : φ s.1 ≠ 0 := (hS_unit s).ne_zero
    let invS : (SL ⧸ IL) →ₗ[A] (SL ⧸ IL) :=
      { toFun := fun y => (φ s.1)⁻¹ • y
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r y => by
          change (φ s.1)⁻¹ • (φ r • y) = φ r • ((φ s.1)⁻¹ • y)
          rw [smul_smul, smul_smul, mul_comm] }
    exact ⟨⟨Algebra.lsmul A A (SL ⧸ IL) s.1, invS,
      LinearMap.ext fun y => by
        change φ s.1 • ((φ s.1)⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ hs0, one_smul],
      LinearMap.ext fun y => by
        change (φ s.1)⁻¹ • (φ s.1 • y) = y
        rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩, rfl⟩
  let πφ : Mq →ₗ[A] (SL ⧸ IL) :=
    LocalizedModule.lift S
      { toFun := fun x => Ideal.Quotient.lift I
          ((Ideal.Quotient.mk IL).comp (MvPolynomial.map φ))
          (fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (by
            have : Ideal.map (MvPolynomial.map φ) I ≤ IL := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact Ideal.subset_span (Set.mem_range_self s)
            exact this (Ideal.mem_map_of_mem _ hg))) x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun a x => by
          rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
          rw [smul_mk_mvQuot]
          dsimp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.id_apply]
          rw [map_mul, MvPolynomial.map_C]
          change Ideal.Quotient.mk IL (MvPolynomial.C (φ a) * MvPolynomial.map φ g) =
            φ a • Ideal.Quotient.mk IL (MvPolynomial.map φ g)
          rw [smul_mk_mvQuot] }
      hSu
  let Ψ : (ι →₀ L) →ₗ[L] (SL ⧸ IL) := Finsupp.linearCombination L (fun i => πφ (b i))
  have hπφ_smul : ∀ (c : Aq) (z : Mq), πφ (c • z) = φq c • πφ z := fun c z => by
    obtain ⟨⟨a, s⟩, hc⟩ := IsLocalization.surj S c
    have hs0 : φ s.1 ≠ 0 := (hS_unit s).ne_zero
    have hsmA : ∀ (r : A) (w : Mq), πφ (r • w) = φ r • πφ w := fun r w => by
      dsimp only [πφ]; rw [map_smul]; rfl
    have h1 : φ s.1 • πφ (c • z) = φ a • πφ z := by
      rw [← hsmA, ← algebraMap_smul Aq s.1, smul_smul, mul_comm, hc, algebraMap_smul, hsmA]
    have h2 : φ s.1 * φq c = φ a := by
      have := congrArg φq hc; rwa [map_mul, hφq_eq, hφq_eq, mul_comm] at this
    calc πφ (c • z) = (φ s.1)⁻¹ • (φ s.1 • πφ (c • z)) := by
          rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = (φ s.1)⁻¹ • (φ a • πφ z) := by rw [h1]
      _ = φq c • πφ z := by rw [← h2, smul_smul, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hΨ_Θ₀ : ∀ w : SL, Ψ (Θ₀ w) = Ideal.Quotient.mk IL w := fun w => by
    conv_lhs => rw [MvPolynomial.as_sum w, map_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum w, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hm : MvPolynomial.monomial α (w.coeff α) = w.coeff α • MvPolynomial.monomial α 1 := by
      ext β; simp [MvPolynomial.coeff_monomial]
    rw [hm, map_smul, map_smul, show Ideal.Quotient.mk IL (w.coeff α • MvPolynomial.monomial α 1) =
      w.coeff α • Ideal.Quotient.mk IL (MvPolynomial.monomial α 1) from rfl]; congr 1
    have hmon1 : MvPolynomial.monomial α (1 : L) = MvPolynomial.map φ (MvPolynomial.monomial α 1) := by
      simp [MvPolynomial.map_monomial]
    rw [hmon1, hΘ₀_map]
    let z := mkq (MvPolynomial.monomial α 1)
    have h1 : mapF (b.repr z) = ∑ i ∈ (b.repr z).support,
        φq (b.repr z i) • Finsupp.single i 1 := by
      ext j
      simp only [mapF, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.coe_smul,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      split_ifs with hj
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hj, map_zero]
    change Ψ (mapF (b.repr z)) = _
    rw [h1, map_sum]
    have h2 : ∑ i ∈ (b.repr z).support, Ψ (φq (b.repr z i) • Finsupp.single i 1) =
        πφ (∑ i ∈ (b.repr z).support, b.repr z i • b i) := by
      rw [map_sum πφ]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_smul, hπφ_smul]; dsimp only [Ψ]; rw [Finsupp.linearCombination_single, one_smul]
    have hbz : (∑ i ∈ (b.repr z).support, b.repr z i • b i) = z := by
      have hlc := b.linearCombination_repr z
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc; exact hlc
    rw [h2, hbz]
    have hπ1 : ∀ g : SA, πφ (mkq g) = Ideal.Quotient.mk IL (MvPolynomial.map φ g) := fun g =>
      (LocalizedModule.lift_mk (S := S) _ hSu (Ideal.Quotient.mk I g) (1 : S)).trans (by
        have hact := LinearMap.congr_fun (hSu 1).mul_val_inv
          (Ideal.Quotient.mk IL (MvPolynomial.map φ g))
        have hact' : φ (1 : S).1 •
            ((↑(hSu 1).unit⁻¹ : Module.End A (SL ⧸ IL))
              (Ideal.Quotient.mk IL (MvPolynomial.map φ g))) =
            Ideal.Quotient.mk IL (MvPolynomial.map φ g) := hact
        have h1s : φ (1 : S).1 = 1 := map_one φ
        rw [h1s, one_smul] at hact'
        exact hact')
    rw [hπ1]
  exact ⟨Ψ, hΨ_Θ₀⟩

lemma nzd_fiber_of_retract_away {A : Type*} [CommRing A] [IsDomain A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (δ : MvPolynomial (Fin n) A) (q : A)
    [Module.Free (Localization.Away q)
      (LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)))]
    (μ : LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)) →ₗ[Localization.Away q]
      LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)))
    (hμ_mk : ∀ (g : MvPolynomial (Fin n) A) (s : Submonoid.powers q),
      μ (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span (Set.range h)) g) s) =
        LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span (Set.range h)) (δ * g)) s)
    (ρ : LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)) →ₗ[Localization.Away q]
      LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)))
    (hρ_μ : ∀ v, ρ (μ v) = v)
    {L : Type*} [Field L] (φ : A →+* L) (hφq : φ q ≠ 0)
    (f : MvPolynomial (Fin n) L)
    (hf : MvPolynomial.map φ δ * f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))) :
    f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s)) := by
  classical
  let SA := MvPolynomial (Fin n) A
  let I : Ideal SA := Ideal.span (Set.range h)
  let S := Submonoid.powers q
  let Aq := Localization.Away q
  let Mq := LocalizedModule S (SA ⧸ I)
  let b := Module.Free.chooseBasis Aq Mq
  have hS_unit : ∀ s : S, IsUnit (φ s.1) := by
    rintro ⟨_, k, rfl⟩; rw [map_pow]; exact (isUnit_iff_ne_zero.mpr hφq).pow k
  let φq : Aq →+* L := IsLocalization.lift (M := S) hS_unit
  have hφq_eq : ∀ a : A, φq (algebraMap A Aq a) = φ a :=
    IsLocalization.lift_eq (M := S) hS_unit
  let SL := MvPolynomial (Fin n) L
  let IL : Ideal SL := Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))
  let ι := Module.Free.ChooseBasisIndex Aq Mq
  let mkq : SA → Mq := fun g => LocalizedModule.mk (Ideal.Quotient.mk I g) 1

  let mapF : (ι →₀ Aq) → (ι →₀ L) := Finsupp.mapRange φq (map_zero φq)
  have hmapF_add : ∀ x y, mapF (x + y) = mapF x + mapF y := fun x y =>
    Finsupp.mapRange_add (map_add φq) x y
  have hmapF_smul : ∀ (c : Aq) (x : ι →₀ Aq), mapF (c • x) = φq c • mapF x := fun c x => by
    ext i; simp [mapF]
  let Θlin : ((Fin n →₀ ℕ) →₀ L) →ₗ[L] (ι →₀ L) :=
    Finsupp.linearCombination L
      (fun α : Fin n →₀ ℕ => mapF (b.repr (mkq (MvPolynomial.monomial α 1))))
  let Θ₀ : SL →ₗ[L] (ι →₀ L) :=
    { toFun := fun p => Θlin (p.support.sum fun α => MvPolynomial.coeff α p • Finsupp.single α (1 : L))
      map_add' := fun p q => by
        rw [← map_add]; congr 1; ext α
        simp only [Finsupp.finsetSum_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
        rw [MvPolynomial.coeff_add]
        by_cases hp : MvPolynomial.coeff α p = 0 <;>
          by_cases hq : MvPolynomial.coeff α q = 0 <;>
          by_cases hpq : MvPolynomial.coeff α p + MvPolynomial.coeff α q = 0 <;>
          simp [hp, hq, hpq]
      map_smul' := fun c p => by
        dsimp only [RingHom.id_apply]; rw [← map_smul]; congr 1; ext α
        simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          MvPolynomial.mem_support_iff]
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hp : MvPolynomial.coeff α p = 0 <;>
          by_cases hcp : c * MvPolynomial.coeff α p = 0 <;>
          simp [hp, hcp] }
  have hΘ₀_map : ∀ g : SA, Θ₀ (MvPolynomial.map φ g) = mapF (b.repr (mkq g)) := fun g => by
    conv_lhs => rw [MvPolynomial.as_sum g, map_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum g]
    have hmk_sum : mkq (∑ α ∈ g.support, MvPolynomial.monomial α (g.coeff α)) =
        ∑ α ∈ g.support, algebraMap A Aq (g.coeff α) • mkq (MvPolynomial.monomial α 1) := by
      dsimp only [mkq]
      have hms2 : LocalizedModule.mk (Ideal.Quotient.mk I (∑ α ∈ g.support, MvPolynomial.monomial α (g.coeff α))) (1 : S) =
          ∑ α ∈ g.support, LocalizedModule.mk (Ideal.Quotient.mk I (MvPolynomial.monomial α (g.coeff α))) (1 : S) := by
        rw [map_sum]; exact map_sum (LocalizedModule.mkLinearMap S _) _ _
      rw [hms2]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [algebraMap_smul, LocalizedModule.smul'_mk]
      congr 1
      change _ = Ideal.Quotient.mk I (g.coeff α • MvPolynomial.monomial α 1)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmk_sum, map_sum]
    have hmapF_sum : ∀ (t : Finset (Fin n →₀ ℕ)) (F : (Fin n →₀ ℕ) → (ι →₀ Aq)),
        mapF (∑ α ∈ t, F α) = ∑ α ∈ t, mapF (F α) := fun t F => by
      induction t using Finset.induction_on with
      | empty => ext i; simp [mapF]
      | insert a t hat ih => rw [Finset.sum_insert hat, hmapF_add, ih, Finset.sum_insert hat]
    rw [hmapF_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.map_monomial, map_smul, hmapF_smul, hφq_eq]
    rw [show MvPolynomial.monomial α (φ (g.coeff α)) =
        φ (g.coeff α) • (MvPolynomial.monomial α (1 : L) : SL) by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one],
      map_smul]; congr 1
    change Θlin ((MvPolynomial.monomial α (1 : L)).support.sum fun β =>
      MvPolynomial.coeff β (MvPolynomial.monomial α (1 : L)) • Finsupp.single β (1 : L)) = _
    have hsng : ((MvPolynomial.monomial α (1 : L)).support.sum fun β =>
        MvPolynomial.coeff β (MvPolynomial.monomial α (1 : L)) • Finsupp.single β (1 : L)) =
        Finsupp.single α (1 : L) := by
      ext β; simp [MvPolynomial.coeff_monomial, Finsupp.single_apply]
    rw [hsng, Finsupp.linearCombination_single, one_smul]
  let mulQ : SA → ((SA ⧸ I) →ₗ[A] (SA ⧸ I)) := fun p =>
    { toFun := fun x => Ideal.Quotient.mk I p * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun a x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
        have hsq : ∀ f : SA, a • Ideal.Quotient.mk I f =
            Ideal.Quotient.mk I (MvPolynomial.C a * f) := fun f => by
          change Ideal.Quotient.mk I (a • f) = _
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [hsq, RingHom.id_apply, ← map_mul, ← map_mul, hsq, mul_left_comm] }
  have hΘ₀_mul_map : ∀ (p : SA) (w : SL),
      Θ₀ (MvPolynomial.map φ p * w) =
        Finsupp.linearCombination L
          (fun i : ι => mapF (b.repr (locModMapAway q (mulQ p) (b i))))
          (Θ₀ w) := fun p w => by
    let Lp : Mq →ₗ[Aq] Mq := locModMapAway q (mulQ p)
    let LpL : (ι →₀ L) →ₗ[L] (ι →₀ L) :=
      Finsupp.linearCombination L (fun i => mapF (b.repr (Lp (b i))))
    have hLpL_mapF : ∀ z : Mq, LpL (mapF (b.repr z)) = mapF (b.repr (Lp z)) := fun z => by
      conv_rhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
      have h1 : mapF (b.repr z) = ∑ i ∈ (b.repr z).support,
          φq (b.repr z i) • Finsupp.single i 1 := by
        ext j
        simp only [mapF, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq']
        split_ifs with hj
        · rfl
        · rw [Finsupp.notMem_support_iff.mp hj, map_zero]
      rw [h1, map_sum]
      have hmapF_s : ∀ (t : Finset ι) (F : ι → (ι →₀ Aq)),
          mapF (∑ i ∈ t, F i) = ∑ i ∈ t, mapF (F i) := fun t F => by
        induction t using Finset.induction_on with
        | empty => ext i; simp [mapF]
        | insert a t hat ih => rw [Finset.sum_insert hat, hmapF_add, ih, Finset.sum_insert hat]
      rw [hmapF_s]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [LpL, map_smul, hmapF_smul]
    conv_lhs => rw [MvPolynomial.as_sum w, Finset.mul_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hm : MvPolynomial.monomial α (w.coeff α) = w.coeff α • MvPolynomial.monomial α 1 := by
      ext β; simp [MvPolynomial.coeff_monomial]
    rw [hm, mul_smul_comm, map_smul, map_smul, map_smul]; congr 1
    have hmon1 : MvPolynomial.monomial α (1 : L) = MvPolynomial.map φ (MvPolynomial.monomial α 1) := by
      simp [MvPolynomial.map_monomial]
    rw [hmon1, ← map_mul, hΘ₀_map, hΘ₀_map]
    have hLpm : Lp (mkq (MvPolynomial.monomial α 1)) = mkq (p * MvPolynomial.monomial α 1) := by
      dsimp only [Lp, mkq]; rw [locModMapAway_mk]
      change LocalizedModule.mk (Ideal.Quotient.mk I p * _) 1 = _; rw [← map_mul]
    rw [← hLpm]
    exact (hLpL_mapF (mkq (MvPolynomial.monomial α 1))).symm
  have hΘ₀_IL : ∀ w ∈ IL, Θ₀ w = 0 := fun w hw =>
    Submodule.span_induction
      (by rintro _ ⟨s, rfl⟩
          rw [hΘ₀_map]
          have : mkq (h s) = 0 := by
            dsimp only [mkq]
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self s)),
              LocalizedModule.zero_mk]
          simp [this, mapF])
      (map_zero Θ₀)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun u v _ hv => by
        rw [smul_eq_mul]

        rw [MvPolynomial.as_sum u, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        have hm : MvPolynomial.monomial α (u.coeff α) * v =
            u.coeff α • (MvPolynomial.map φ (MvPolynomial.monomial α 1) * v) := by
          rw [MvPolynomial.map_monomial, map_one, ← smul_mul_assoc]
          refine congrArg (· * v) ?_
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
        rw [hm, map_smul, hΘ₀_mul_map, hv, map_zero, smul_zero]) hw
  obtain ⟨Ψ, hΨ_Θ₀⟩ := nzd_fiber_psi_leftInv h q b φ hS_unit Θ₀ hΘ₀_map

  let μL : (ι →₀ L) →ₗ[L] (ι →₀ L) :=
    Finsupp.linearCombination L (fun i => mapF (b.repr (μ (b i))))
  let ρL : (ι →₀ L) →ₗ[L] (ι →₀ L) :=
    Finsupp.linearCombination L (fun i => mapF (b.repr (ρ (b i))))
  have hρL_μL : ρL.comp μL = LinearMap.id := Finsupp.lhom_ext' fun i =>
    LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, μL,
        Finsupp.linearCombination_single, one_smul]
      let z := μ (b i)
      change ρL (mapF (b.repr z)) = Finsupp.single i 1
      have h1 : mapF (b.repr z) = ∑ j ∈ (b.repr z).support,
          φq (b.repr z j) • Finsupp.single j 1 := by
        ext t
        simp only [mapF, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq']
        split_ifs with ht
        · rfl
        · rw [Finsupp.notMem_support_iff.mp ht, map_zero]
      have hmapF_s : ∀ (t : Finset ι) (F : ι → (ι →₀ Aq)),
          mapF (∑ j ∈ t, F j) = ∑ j ∈ t, mapF (F j) := fun t F => by
        induction t using Finset.induction_on with
        | empty => ext j; simp [mapF]
        | insert a t hat ih => rw [Finset.sum_insert hat, hmapF_add, ih, Finset.sum_insert hat]
      rw [h1, map_sum]
      have h2 : ∑ j ∈ (b.repr z).support, ρL (φq (b.repr z j) • Finsupp.single j 1) =
          mapF (b.repr (ρ (∑ j ∈ (b.repr z).support, b.repr z j • b j))) := by
        rw [map_sum, map_sum, hmapF_s]
        refine Finset.sum_congr rfl fun j _ => by
          rw [map_smul, map_smul, LinearEquiv.map_smul, hmapF_smul]
          dsimp only [ρL]; rw [Finsupp.linearCombination_single, one_smul]
      have hbz : (∑ j ∈ (b.repr z).support, b.repr z j • b j) = z := by
        have hlc := b.linearCombination_repr z
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc; exact hlc
      rw [h2, hbz, show ρ z = b i from hρ_μ (b i), Module.Basis.repr_self]
      ext t; by_cases hit : i = t <;> simp [mapF, hit])
  have hμ_eq : ∀ z : Mq, μ z = locModMapAway q (mulQ δ) z := fun z => by
    induction z using LocalizedModule.induction_on with
    | h x s =>
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      rw [hμ_mk, locModMapAway_mk]
      change _ = LocalizedModule.mk (Ideal.Quotient.mk I δ * Ideal.Quotient.mk I g) s
      rw [← map_mul]
  have hμf : μL (Θ₀ f) = 0 := by
    have h0 := (hΘ₀_mul_map δ f).symm.trans (hΘ₀_IL _ hf)
    simpa only [μL, hμ_eq] using h0
  have hΘf : Θ₀ f = 0 := by
    calc Θ₀ f = (ρL.comp μL) (Θ₀ f) := (LinearMap.congr_fun hρL_μL (Θ₀ f)).symm
      _ = ρL (μL (Θ₀ f)) := rfl
      _ = 0 := by rw [hμf, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((hΨ_Θ₀ f).symm.trans (by rw [hΘf, map_zero]))

theorem nzd_preserved_away {A : Type*} [CommRing A] [IsDomain A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (δ : MvPolynomial (Fin n) A)
    (hnzd : ∀ g : MvPolynomial (Fin n) A,
      (∃ a : A, a ≠ 0 ∧ MvPolynomial.C a * (δ * g) ∈ Ideal.span (Set.range h)) →
      ∃ b : A, b ≠ 0 ∧ MvPolynomial.C b * g ∈ Ideal.span (Set.range h)) :
    ∃ q : A, q ≠ 0 ∧
      ∀ {L : Type*} [Field L] (φ : A →+* L), φ q ≠ 0 →
        ∀ f : MvPolynomial (Fin n) L,
          MvPolynomial.map φ δ * f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s)) →
          f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s)) := by
  classical
  let SA := MvPolynomial (Fin n) A
  let I : Ideal SA := Ideal.span (Set.range h)
  let Iδ : Ideal SA := I ⊔ Ideal.span ({δ} : Set SA)
  obtain ⟨q₁, hq₁, hfree₁⟩ := cyclic_generic_freeness_away n I
  obtain ⟨q₂, hq₂, hfree₂⟩ := cyclic_generic_freeness_away n Iδ
  let q : A := q₁ * q₂
  have hq0 : q ≠ 0 := mul_ne_zero hq₁ hq₂
  have _ : Module.Free (Localization.Away q) (LocalizedModule (Submonoid.powers q) (SA ⧸ I)) :=
    module_free_away_mul_left q₂ hfree₁
  have _ : Module.Free (Localization.Away q) (LocalizedModule (Submonoid.powers q) (SA ⧸ Iδ)) :=
    module_free_away_mul_right q₁ hfree₂
  let S := Submonoid.powers q
  let Aq := Localization.Away q
  let Mq := LocalizedModule S (SA ⧸ I)
  let Cq := LocalizedModule S (SA ⧸ Iδ)

  let μ₀ : (SA ⧸ I) →ₗ[A] (SA ⧸ I) :=
    { toFun := fun x => Ideal.Quotient.mk I δ * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun a x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
        have hsm_q : ∀ h : SA, a • Ideal.Quotient.mk I h =
            Ideal.Quotient.mk I (MvPolynomial.C a * h) := fun h => by
          change Ideal.Quotient.mk I (a • h) = _
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [hsm_q, RingHom.id_apply, ← map_mul, ← map_mul, hsm_q, mul_left_comm] }
  let π₀ : (SA ⧸ I) →ₗ[A] (SA ⧸ Iδ) :=
    Submodule.mapQ I Iδ LinearMap.id le_sup_left
  let μ : Mq →ₗ[Aq] Mq := locModMapAway q μ₀
  let π : Mq →ₗ[Aq] Cq := locModMapAway q π₀
  let b := Module.Free.chooseBasis Aq Mq

  have _ : IsDomain Aq := IsLocalization.isDomain_localization (M := S)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq0))
  have hAq_inj : Function.Injective (algebraMap A Aq) :=
    IsLocalization.injective Aq (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq0))
  have hμ_inj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    induction u using LocalizedModule.induction_on with | h x sx =>
    rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
    have hu0 : LocalizedModule.mk (μ₀ (Ideal.Quotient.mk I g)) sx = 0 :=
      (locModMapAway_mk q μ₀ _ sx).symm.trans (LinearMap.mem_ker.mp hu)
    rw [← LocalizedModule.zero_mk (1 : S)] at hu0
    rcases LocalizedModule.mk_eq.mp hu0 with ⟨⟨_, k, rfl⟩, hk⟩
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hk
    have hmem : MvPolynomial.C (q ^ k) * (δ * g) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mk I ((q ^ k) • (δ * g)) = 0 at hk
      rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hk)
    obtain ⟨a, ha0, haI⟩ := hnzd g ⟨q ^ k, pow_ne_zero k hq0, hmem⟩
    have ha_smul : algebraMap A Aq a •
        (LocalizedModule.mk (Ideal.Quotient.mk I g) sx : Mq) = 0 := by
      rw [algebraMap_smul, LocalizedModule.smul'_mk]
      have : a • Ideal.Quotient.mk I g = 0 := by change Ideal.Quotient.mk I (a • g) = 0; rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr haI
      rw [this, LocalizedModule.zero_mk]
    have haq0 : algebraMap A Aq a ≠ 0 := fun h => ha0 (hAq_inj (h.trans (map_zero _).symm))
    exact b.repr.injective (Finsupp.ext fun i => by
      have := congrArg (fun w => b.repr w i) ha_smul
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at this
      simpa using (mul_eq_zero.mp this).resolve_left haq0)
  have hπ_surj : Function.Surjective π := fun w => by
    induction w using LocalizedModule.induction_on with | h y sy =>
    rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
    exact ⟨LocalizedModule.mk (Ideal.Quotient.mk I g) sy, locModMapAway_mk q π₀ _ sy⟩
  have hexact : LinearMap.ker π = LinearMap.range μ := by
    ext u; constructor
    · intro hu
      induction u using LocalizedModule.induction_on with | h x sx =>
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      have hu0 : LocalizedModule.mk (π₀ (Ideal.Quotient.mk I g)) sx = 0 :=
        (locModMapAway_mk q π₀ _ sx).symm.trans (LinearMap.mem_ker.mp hu)
      rw [← LocalizedModule.zero_mk (1 : S)] at hu0
      rcases LocalizedModule.mk_eq.mp hu0 with ⟨sz, hsz⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def] at hsz
      have hmem : MvPolynomial.C sz.1 * g ∈ Iδ := Ideal.Quotient.eq_zero_iff_mem.mp (by
        change Ideal.Quotient.mk Iδ (sz.1 • g) = 0 at hsz
        rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hsz)
      rcases Submodule.mem_sup.mp hmem with ⟨f₁, hf₁, f₂, hf₂, hf12⟩
      rcases Ideal.mem_span_singleton.mp hf₂ with ⟨w, rfl⟩
      refine ⟨LocalizedModule.mk (Ideal.Quotient.mk I w) (sz * sx), ?_⟩
      rw [locModMapAway_mk, LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
      rw [mul_comm sz.1 sx.1, mul_smul]
      refine congrArg (sx.1 • ·) ?_
      change Ideal.Quotient.mk I (δ * w) = Ideal.Quotient.mk I (sz.1 • g)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      refine Ideal.Quotient.eq.mpr ?_
      have : δ * w - MvPolynomial.C sz.1 * g = -f₁ := by
        calc δ * w - MvPolynomial.C sz.1 * g = δ * w - (f₁ + δ * w) := by rw [hf12]
          _ = -f₁ := by ring
      change δ * w - MvPolynomial.C sz.1 * g ∈ I
      rw [this]; exact I.neg_mem hf₁
    · rintro ⟨v, rfl⟩
      induction v using LocalizedModule.induction_on with | h x sx =>
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      change π (μ (LocalizedModule.mk (Ideal.Quotient.mk I g) sx)) = 0
      have hev : π (μ (LocalizedModule.mk (Ideal.Quotient.mk I g) sx)) =
          LocalizedModule.mk (Ideal.Quotient.mk Iδ (δ * g)) sx := by
        rw [locModMapAway_mk, locModMapAway_mk]; rfl
      have h0 : Ideal.Quotient.mk Iδ (δ * g) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩))
      rw [hev, h0, LocalizedModule.zero_mk]

  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hπ_sec : ∀ w, π (sec w) = w := fun w => LinearMap.congr_fun hsec w
  have hret_ex : ∀ z : Mq, ∃! v : Mq, μ v = z - sec (π z) := fun z => by
    have hk : z - sec (π z) ∈ LinearMap.range μ := by
      rw [← hexact, LinearMap.mem_ker, map_sub, hπ_sec, sub_self]
    rcases hk with ⟨v, hv⟩
    exact ⟨v, hv, fun v' hv' => hμ_inj (hv'.trans hv.symm)⟩
  let ρ : Mq →ₗ[Aq] Mq :=
    { toFun := fun z => (hret_ex z).exists.choose
      map_add' := fun z₁ z₂ => (hret_ex (z₁ + z₂)).unique (hret_ex (z₁ + z₂)).exists.choose_spec (by
        rw [map_add, (hret_ex z₁).exists.choose_spec, (hret_ex z₂).exists.choose_spec,
          map_add, map_add]; abel)
      map_smul' := fun c z => (hret_ex (c • z)).unique (hret_ex (c • z)).exists.choose_spec (by
        rw [map_smul, (hret_ex z).exists.choose_spec, map_smul, map_smul, smul_sub]; rfl) }
  have hρ_μ : ∀ v : Mq, ρ (μ v) = v := fun v =>
    (hret_ex (μ v)).unique (hret_ex (μ v)).exists.choose_spec (by
      have h0 : π (μ v) = 0 := LinearMap.mem_ker.mp (hexact ▸ ⟨v, rfl⟩)
      rw [h0, map_zero, sub_zero])

  exact ⟨q, hq0, fun {L} _ φ hφq f hf =>
    nzd_fiber_of_retract_away h δ q μ (fun g s => locModMapAway_mk q μ₀ g s) ρ hρ_μ φ hφq f hf⟩

lemma clear_denom_mvPoly {A σ : Type*} [CommRing A] [IsDomain A]
    (f : MvPolynomial σ (FractionRing A)) :
    ∃ (a : A) (g : MvPolynomial σ A), a ≠ 0 ∧
      MvPolynomial.C (algebraMap A (FractionRing A) a) * f =
        MvPolynomial.map (algebraMap A (FractionRing A)) g := by
  classical
  let K := FractionRing A
  have hden : ∀ s : σ →₀ ℕ, ∃ (r d : A), d ≠ 0 ∧
      algebraMap A K d * f.coeff s = algebraMap A K r := fun s => by
    obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) (f.coeff s)
    exact ⟨r, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, by rwa [mul_comm]⟩
  choose nr dn hdn hdeq using hden
  let a : A := ∏ s ∈ f.support, dn s
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hdn s
  have hmul : ∀ s ∈ f.support, ∃ c : A,
      algebraMap A K a * f.coeff s = algebraMap A K c := fun s hs => by
    rcases Finset.dvd_prod_of_mem dn hs with ⟨q, hq⟩
    refine ⟨q * nr s, ?_⟩
    change algebraMap A K (∏ i ∈ f.support, dn i) * _ = _
    rw [hq, map_mul, mul_comm (algebraMap A K (dn s)), mul_assoc, hdeq s, ← map_mul]
  choose ca hca using hmul
  refine ⟨a, ∑ s ∈ f.support, MvPolynomial.monomial s
    (if hs : s ∈ f.support then ca s hs else 0), ha0, ?_⟩
  ext s
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ f.support
  · rw [Finset.sum_eq_single s (fun t _ ht => if_neg ht) (fun h => absurd hs h),
      if_pos rfl, dif_pos hs, hca s hs]
  · rw [Finset.sum_eq_zero (fun t ht => if_neg (fun h : t = s => hs (h ▸ ht))),
      MvPolynomial.notMem_support_iff.mp hs, mul_zero, map_zero]

lemma clear_denom_poly_mvPoly {A : Type*} [CommRing A] [IsDomain A] {k : ℕ}
    (P : Polynomial (MvPolynomial (Fin k) (FractionRing A))) :
    ∃ (a : A) (Q : Polynomial (MvPolynomial (Fin k) A)), a ≠ 0 ∧
      Polynomial.C (MvPolynomial.C (algebraMap A (FractionRing A) a)) * P =
        Q.map (MvPolynomial.map (algebraMap A (FractionRing A))) := by
  classical
  choose da ga hda hga using fun d : ℕ => clear_denom_mvPoly (P.coeff d)
  let a : A := ∏ d ∈ Finset.range (P.natDegree + 1), da d
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hda d
  have hmul : ∀ d ∈ Finset.range (P.natDegree + 1), ∃ g : MvPolynomial (Fin k) A,
      MvPolynomial.C (algebraMap A (FractionRing A) a) * P.coeff d =
        MvPolynomial.map (algebraMap A (FractionRing A)) g := fun d hd => by
    rcases Finset.dvd_prod_of_mem da hd with ⟨q, hq⟩
    refine ⟨MvPolynomial.C q * ga d, ?_⟩
    change MvPolynomial.C (algebraMap A _ (∏ i ∈ Finset.range (P.natDegree + 1), da i)) * _ = _
    rw [hq, map_mul, MvPolynomial.C_mul, mul_comm (MvPolynomial.C (algebraMap A _ (da d))),
      mul_assoc, hga d, map_mul, MvPolynomial.map_C]
  choose G hG using hmul
  refine ⟨a, ∑ d ∈ Finset.range (P.natDegree + 1), Polynomial.monomial d
    (if hd : d ∈ Finset.range (P.natDegree + 1) then G d hd else 0), ha0, Polynomial.ext fun d => ?_⟩
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hd : d ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single d (fun t _ ht => if_neg ht) (fun h => absurd hd h),
      if_pos rfl, dif_pos hd, hG d hd]
  · have hgt : P.natDegree < d := by rw [Finset.mem_range] at hd; omega
    rw [Finset.sum_eq_zero (fun t ht => if_neg (fun h : t = d => hd (h ▸ ht))),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, map_zero]

lemma clear_denom_poly_ring {R : Type*} [CommRing R] [IsDomain R]
    (P : Polynomial (FractionRing R)) :
    ∃ (d : R) (Q : Polynomial R), d ≠ 0 ∧
      Polynomial.C (algebraMap R (FractionRing R) d) * P = Q.map (algebraMap R (FractionRing R)) := by
  classical
  let E := FractionRing R
  have hci : ∀ i : ℕ, ∃ (r d : R), d ≠ 0 ∧
      algebraMap R E d * P.coeff i = algebraMap R E r := fun i => by
    obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors R) (P.coeff i)
    exact ⟨r, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, by rwa [mul_comm]⟩
  choose nr dn hdn hdeq using hci
  let d : R := ∏ i ∈ Finset.range (P.natDegree + 1), dn i
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdn i
  have hmul : ∀ i ∈ Finset.range (P.natDegree + 1), ∃ c : R,
      algebraMap R E d * P.coeff i = algebraMap R E c := fun i hi => by
    rcases Finset.dvd_prod_of_mem dn hi with ⟨q, hq⟩
    refine ⟨q * nr i, ?_⟩
    change algebraMap R E (∏ j ∈ Finset.range (P.natDegree + 1), dn j) * _ = _
    rw [hq, map_mul, mul_comm (algebraMap R E (dn i)), mul_assoc, hdeq i, ← map_mul]
  choose cr hcr using hmul
  refine ⟨d, ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i
    (if hi : i ∈ Finset.range (P.natDegree + 1) then cr i hi else 0), hd0, Polynomial.ext fun i => ?_⟩
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hi : i ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single i (fun t _ ht => if_neg ht) (fun h => absurd hi h),
      if_pos rfl, dif_pos hi, hcr i hi]
  · have hgt : P.natDegree < i := by rw [Finset.mem_range] at hi; omega
    rw [Finset.sum_eq_zero (fun t ht => if_neg (fun h : t = i => hi (h ▸ ht))),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, map_zero]

lemma clear_denom_mem_span {A : Type*} [CommRing A] [IsDomain A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (g : MvPolynomial (Fin n) A)
    (hmem : MvPolynomial.map (algebraMap A (FractionRing A)) g ∈
      Ideal.span (Set.range fun s => MvPolynomial.map (algebraMap A (FractionRing A)) (h s))) :
    ∃ a : A, a ≠ 0 ∧ MvPolynomial.C a * g ∈ Ideal.span (Set.range h) := by
  classical
  let K := FractionRing A
  have hinj : Function.Injective (MvPolynomial.map (algebraMap A K) :
      MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) K) := fun p₁ p₂ hp => by
    ext s; exact IsFractionRing.injective A K (by
      simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff s) hp)
  suffices hgen : ∀ p ∈ Ideal.span (Set.range fun s => MvPolynomial.map (algebraMap A K) (h s)),
      ∃ (a : A) (w : MvPolynomial (Fin n) A), a ≠ 0 ∧ w ∈ Ideal.span (Set.range h) ∧
        MvPolynomial.C (algebraMap A K a) * p = MvPolynomial.map (algebraMap A K) w by
    obtain ⟨a, w, ha0, hw, heq⟩ := hgen _ hmem
    have hwg : MvPolynomial.C a * g = w := hinj (by rw [map_mul, MvPolynomial.map_C]; exact heq)
    exact ⟨a, ha0, hwg.symm ▸ hw⟩
  intro p hp
  refine Submodule.span_induction
    (by rintro _ ⟨s, rfl⟩; exact ⟨1, h s, one_ne_zero, Ideal.subset_span ⟨s, rfl⟩, by simp⟩)
    ⟨1, 0, one_ne_zero, Ideal.zero_mem _, by simp⟩
    (fun _ _ _ _ ⟨a₁, w₁, ha₁, hw₁, h1⟩ ⟨a₂, w₂, ha₂, hw₂, h2⟩ =>
      ⟨a₁ * a₂, MvPolynomial.C a₂ * w₁ + MvPolynomial.C a₁ * w₂, mul_ne_zero ha₁ ha₂,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw₁) (Ideal.mul_mem_left _ _ hw₂), by
          simp only [map_add, map_mul, MvPolynomial.map_C]
          rw [← h1, ← h2]; ring⟩)
    (fun r _ _ ⟨a, w, ha, hw, h1⟩ => by
      obtain ⟨b, rb, hb, hrb⟩ := clear_denom_mvPoly r
      refine ⟨b * a, rb * w, mul_ne_zero hb ha, Ideal.mul_mem_left _ _ hw, ?_⟩
      rw [smul_eq_mul, map_mul, MvPolynomial.C_mul, map_mul]
      linear_combination MvPolynomial.C (algebraMap A K b) * r * h1 + MvPolynomial.map (algebraMap A K) w * hrb) hp

noncomputable def substPolyHomog {R : Type*} [CommRing R] {n : ℕ}
    (Δ : R) (P : Fin n → Polynomial R) (D : ℕ) (f : MvPolynomial (Fin n) R) : Polynomial R :=
  ∑ s ∈ f.support,
    Polynomial.C (f.coeff s * Δ ^ (D - s.sum (fun _ e => e))) * ∏ i : Fin n, (P i) ^ (s i)

lemma substPolyHomog_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (Δ : R) (P : Fin n → Polynomial R) (D : ℕ) (f : MvPolynomial (Fin n) R) :
    (substPolyHomog Δ P D f).map φ =
      substPolyHomog (φ Δ) (fun i => (P i).map φ) D (MvPolynomial.map φ f) := by
  classical
  dsimp only [substPolyHomog]; rw [Polynomial.map_sum]
  have hsub : (MvPolynomial.map φ f).support ⊆ f.support := fun s hs => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hs
    exact MvPolynomial.mem_support_iff.mpr fun h0 => hs (by rw [h0, map_zero])
  rw [Finset.sum_subset hsub (fun s _ hns => by
    rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul, map_zero, zero_mul])]
  exact Finset.sum_congr rfl fun s _ => by simp [MvPolynomial.coeff_map, Polynomial.map_prod]

lemma substPolyHomog_eval {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (ι : R →+* S) (Δ : R) (P : Fin n → Polynomial R) (D : ℕ)
    (f : MvPolynomial (Fin n) R) (hD : f.totalDegree ≤ D)
    (y : S) (x : Fin n → S) (hx : ∀ i, ι Δ * x i = Polynomial.eval₂ ι y (P i)) :
    Polynomial.eval₂ ι y (substPolyHomog Δ P D f) =
      ι Δ ^ D * MvPolynomial.eval₂ ι x f := by
  classical
  dsimp only [substPolyHomog]; rw [Polynomial.eval₂_finsetSum]
  conv_rhs => rw [MvPolynomial.as_sum f, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsD : s.sum (fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hs).trans hD
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_finsetProd,
    MvPolynomial.eval₂_monomial]
  have h1 : s.sum (fun _ e => e) = ∑ i : Fin n, s i := by
    rw [Finsupp.sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  have h2 : s.prod (fun i e => x i ^ e) = ∏ i : Fin n, x i ^ s i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _)
      fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]
  have hprod : ∏ i : Fin n, Polynomial.eval₂ ι y ((P i) ^ s i) =
      ι Δ ^ (s.sum (fun _ e => e)) * s.prod (fun i e => x i ^ e) := by
    rw [h1, h2, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.eval₂_pow, ← mul_pow, hx i]
  rw [hprod, map_mul, map_pow]
  have hexp : D = (D - s.sum (fun _ e => e)) + s.sum (fun _ e => e) := by omega
  conv_rhs => rw [hexp, pow_add]
  ring

lemma poly_pseudo_div {R : Type*} [CommRing R] {μ : Polynomial R} {d : ℕ} {l : R}
    (hd : 0 < d) (hl : μ.coeff d = l) (hhi : ∀ j, d < j → μ.coeff j = 0) (f : Polynomial R) :
    ∃ (m : ℕ) (q r : Polynomial R),
      Polynomial.C (l ^ m) * f = q * μ + r ∧ ∀ j, d ≤ j → r.coeff j = 0 := by
  have _ := hd
  suffices hstep : ∀ (N : ℕ) (g : Polynomial R), (∀ j, N ≤ j → g.coeff j = 0) →
      ∃ (m : ℕ) (q r : Polynomial R),
        Polynomial.C (l ^ m) * g = q * μ + r ∧ ∀ j, d ≤ j → r.coeff j = 0 from
    hstep (f.natDegree + 1) f (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  intro N; induction N with
  | zero => intro g hg; exact ⟨0, 0, g, by simp, fun j _ => hg j (Nat.zero_le j)⟩
  | succ N ih =>
    intro g hg
    by_cases hNd : N < d
    · exact ⟨0, 0, g, by simp, fun j hj => hg j (by omega)⟩
    · push Not at hNd
      let g' : Polynomial R :=
        Polynomial.C l * g - Polynomial.monomial (N - d) (g.coeff N) * μ
      have hg' : ∀ j, N ≤ j → g'.coeff j = 0 := fun j hj => by
        dsimp only [g']
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
          mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [if_pos (by omega), show N - (N - d) = d by omega, hl, mul_comm, sub_self]
        · rw [hg j (by omega), mul_zero, zero_sub, neg_eq_zero]
          split_ifs with hle
          · rw [hhi (j - (N - d)) (by omega), mul_zero]
          · exact mul_zero _
      obtain ⟨m, q, r, hqr, hr⟩ := ih g' hg'
      refine ⟨m + 1, q + Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N), r, ?_, hr⟩
      have hmul : Polynomial.C (l ^ m) * g' = Polynomial.C (l ^ (m + 1)) * g -
          Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N) * μ := by
        dsimp only [g']; simp only [pow_succ, Polynomial.C_mul]; ring
      calc Polynomial.C (l ^ (m + 1)) * g
          = Polynomial.C (l ^ m) * g' +
            Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N) * μ := by
              rw [hmul]; ring
        _ = (q + Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N)) * μ + r := by
              rw [hqr]; ring

lemma dvd_of_dvd_sq_of_coprime_deriv {F : Type*} [Field F] {μ : Polynomial F}
    (hcop : IsCoprime μ μ.derivative) {p : Polynomial F} (hp2 : μ ∣ p ^ 2) : μ ∣ p := by
  by_cases hμ0 : μ = 0
  · subst hμ0; rw [eq_zero_of_pow_eq_zero (zero_dvd_iff.mp hp2)]
  · have hsqf : Squarefree μ := fun r hr => by
      by_contra hnu
      obtain ⟨π, hπ_irr, hπr⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun hr0 => hμ0 (by subst hr0; simpa using hr))
      rcases (mul_dvd_mul hπr hπr).trans hr with ⟨w, hw⟩
      have hπ_der : π ∣ μ.derivative := by
        rw [hw, Polynomial.derivative_mul, Polynomial.derivative_mul]
        exact dvd_add
          (dvd_mul_of_dvd_left
            (dvd_add (dvd_mul_of_dvd_right dvd_rfl _) (dvd_mul_of_dvd_left dvd_rfl _)) _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _)
      have hπ_μ : π ∣ μ := hw ▸ dvd_mul_of_dvd_left (dvd_mul_right π π) w
      rcases hcop with ⟨u, v, huv⟩
      exact hπ_irr.not_isUnit (isUnit_of_dvd_one
        (huv ▸ dvd_add (dvd_mul_of_dvd_right hπ_μ u) (dvd_mul_of_dvd_right hπ_der v)))
    classical
    let g := EuclideanDomain.gcd μ p
    rcases EuclideanDomain.gcd_dvd_left μ p with ⟨μ₁, hμ₁⟩
    rcases EuclideanDomain.gcd_dvd_right μ p with ⟨p₁, hp₁⟩
    have hg0 : g ≠ 0 := fun h0 => hμ0 (by change μ = g * μ₁ at hμ₁; rw [h0, zero_mul] at hμ₁; exact hμ₁)
    have hcop1 : IsCoprime μ₁ p₁ := by
      have hbez : g = μ * EuclideanDomain.gcdA μ p + p * EuclideanDomain.gcdB μ p :=
        EuclideanDomain.gcd_eq_gcd_ab μ p
      refine ⟨EuclideanDomain.gcdA μ p, EuclideanDomain.gcdB μ p, mul_left_cancel₀ hg0 ?_⟩
      change μ = g * μ₁ at hμ₁; change p = g * p₁ at hp₁
      calc g * (EuclideanDomain.gcdA μ p * μ₁ + EuclideanDomain.gcdB μ p * p₁)
          = (g * μ₁) * EuclideanDomain.gcdA μ p + (g * p₁) * EuclideanDomain.gcdB μ p := by ring
        _ = g * 1 := by rw [← hμ₁, ← hp₁, ← hbez, mul_one]
    have hdvd : μ₁ ∣ p₁ ^ 2 * g := by
      rcases hp2 with ⟨c, hc⟩
      change μ = g * μ₁ at hμ₁; change p = g * p₁ at hp₁
      refine ⟨c, mul_left_cancel₀ hg0 ?_⟩
      symm
      calc g * (μ₁ * c) = μ * c := by rw [← mul_assoc, ← hμ₁]
        _ = p ^ 2 := hc.symm
        _ = g * (p₁ ^ 2 * g) := by rw [hp₁]; ring
    have hμ₁_u : IsUnit μ₁ := hsqf μ₁ (by
      change μ = g * μ₁ at hμ₁; rw [hμ₁]
      exact mul_dvd_mul_right ((hcop1.pow_right (n := 2)).dvd_of_dvd_mul_left hdvd) μ₁)
    exact (show Associated g μ from ⟨hμ₁_u.unit, hμ₁.symm⟩).symm.dvd.trans ⟨p₁, hp₁⟩
lemma mvPoly_totalDegree_map {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_le fun s hs => Finset.le_sup (f := fun t => t.sum fun _ e => e)
    (MvPolynomial.mem_support_iff.mpr fun h0 =>
      MvPolynomial.mem_support_iff.mp hs (by rw [MvPolynomial.coeff_map, h0, map_zero]))

noncomputable def substPolyHomogC {A : Type*} [CommRing A] {n k : ℕ}
    (Δ : MvPolynomial (Fin k) A) (P : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (D : ℕ) (f : MvPolynomial (Fin n) A) : Polynomial (MvPolynomial (Fin k) A) :=
  substPolyHomog Δ P D (MvPolynomial.map MvPolynomial.C f)

lemma substPolyHomogC_map {A B : Type*} [CommRing A] [CommRing B] {n k : ℕ}
    (φ : A →+* B) (Δ : MvPolynomial (Fin k) A)
    (P : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (D : ℕ) (f : MvPolynomial (Fin n) A) :
    (substPolyHomogC Δ P D f).map (MvPolynomial.map φ) =
      substPolyHomogC (MvPolynomial.map φ Δ) (fun i => (P i).map (MvPolynomial.map φ))
        D (MvPolynomial.map φ f) := by
  dsimp only [substPolyHomogC]
  rw [substPolyHomog_map, MvPolynomial.map_map, MvPolynomial.map_map]
  have hcomp : (MvPolynomial.map φ : MvPolynomial (Fin k) A →+* MvPolynomial (Fin k) B).comp
      MvPolynomial.C = MvPolynomial.C.comp φ := RingHom.ext (MvPolynomial.map_C φ)
  rw [hcomp]

lemma substPolyHomogC_eval {A S : Type*} [CommRing A] [CommRing S] {n k : ℕ}
    (ι : MvPolynomial (Fin k) A →+* S) (Δ : MvPolynomial (Fin k) A)
    (P : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (D : ℕ) (f : MvPolynomial (Fin n) A) (hD : f.totalDegree ≤ D)
    (y : S) (x : Fin n → S) (hx : ∀ i, ι Δ * x i = Polynomial.eval₂ ι y (P i)) :
    Polynomial.eval₂ ι y (substPolyHomogC Δ P D f) =
      ι Δ ^ D * MvPolynomial.eval₂ (ι.comp MvPolynomial.C) x f := by
  dsimp only [substPolyHomogC]
  rw [substPolyHomog_eval ι Δ P D (MvPolynomial.map MvPolynomial.C f)
    ((mvPoly_totalDegree_map _ _).trans hD) y x hx, MvPolynomial.eval₂_map]
lemma evS_ker_eq_span {Qbar : Type*} [Field Qbar] {n k : ℕ} (hkn : k ≤ n)
    (I'φ : Ideal (MvPolynomial (Fin n) Qbar))
    (yφ : MvPolynomial (Fin n) Qbar)
    (Δμφ ΔPφ : MvPolynomial (Fin k) Qbar) (hΔμφ : Δμφ ≠ 0)
    (hΔμ_nzd : ∀ (m : ℕ) (f : MvPolynomial (Fin n) Qbar),
      firstMvEmb hkn Δμφ ^ m * f ∈ I'φ → f ∈ I'φ)
    (hΔP_nzd : ∀ (m : ℕ) (f : MvPolynomial (Fin n) Qbar),
      firstMvEmb hkn ΔPφ ^ m * f ∈ I'φ → f ∈ I'φ)
    (μRφ : Polynomial (MvPolynomial (Fin k) Qbar)) (dμ : ℕ) (hdμ : 0 < dμ)
    (hμRφ_lead : μRφ.coeff dμ = Δμφ ∧ ∀ j, dμ < j → μRφ.coeff j = 0)
    (hμ_in_I' : Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ μRφ ∈ I'φ)
    (Pφ : Fin n → Polynomial (MvPolynomial (Fin k) Qbar))
    (hP_in_I' : ∀ i : Fin n,
      firstMvEmb hkn ΔPφ * MvPolynomial.X i -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ (Pφ i) ∈ I'φ)
    {Fφ : Type*} [Field Fφ] [Algebra (MvPolynomial (Fin k) Qbar) Fφ]
    [IsFractionRing (MvPolynomial (Fin k) Qbar) Fφ]
    (evS : MvPolynomial (Fin n) Qbar →+*
      (Polynomial Fφ ⧸
        Ideal.span ({μRφ.map (algebraMap (MvPolynomial (Fin k) Qbar) Fφ)} :
          Set (Polynomial Fφ))))
    (hevS_first : ∀ r : MvPolynomial (Fin k) Qbar,
      evS (firstMvEmb hkn r) =
        Ideal.Quotient.mk
          (Ideal.span ({μRφ.map (algebraMap (MvPolynomial (Fin k) Qbar) Fφ)} :
            Set (Polynomial Fφ)))
          (Polynomial.C (algebraMap (MvPolynomial (Fin k) Qbar) Fφ r)))
    (hevS_I' : ∀ f ∈ I'φ, evS f = 0)
    (hevS_y : evS yφ =
      Ideal.Quotient.mk
        (Ideal.span ({μRφ.map (algebraMap (MvPolynomial (Fin k) Qbar) Fφ)} :
          Set (Polynomial Fφ))) Polynomial.X) :
    ∀ f : MvPolynomial (Fin n) Qbar, evS f = 0 ↔ f ∈ I'φ := by
  let Rφ := MvPolynomial (Fin k) Qbar
  let Sφ := MvPolynomial (Fin n) Qbar
  let μF : Polynomial Fφ := μRφ.map (algebraMap Rφ Fφ)
  let Jμ : Ideal (Polynomial Fφ) := Ideal.span ({μF} : Set (Polynomial Fφ))
  have hred_y : ∀ f : Sφ, ∃ (m : ℕ) (R : Polynomial Rφ),
      firstMvEmb hkn ΔPφ ^ m * f -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R ∈ I'φ := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨0, Polynomial.C (MvPolynomial.C c), by simp [firstMvEmb, I'φ.zero_mem]⟩
    | add f₁ f₂ h1 h2 =>
      rcases h1 with ⟨m₁, R₁, hR₁⟩; rcases h2 with ⟨m₂, R₂, hR₂⟩
      refine ⟨m₁ + m₂, Polynomial.C (ΔPφ ^ m₂) * R₁ + Polynomial.C (ΔPφ ^ m₁) * R₂, ?_⟩
      have heq : firstMvEmb hkn ΔPφ ^ (m₁ + m₂) * (f₁ + f₂) -
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ
            (Polynomial.C (ΔPφ ^ m₂) * R₁ + Polynomial.C (ΔPφ ^ m₁) * R₂) =
          firstMvEmb hkn ΔPφ ^ m₂ *
            (firstMvEmb hkn ΔPφ ^ m₁ * f₁ -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R₁) +
          firstMvEmb hkn ΔPφ ^ m₁ *
            (firstMvEmb hkn ΔPφ ^ m₂ * f₂ -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R₂) := by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_C, map_pow, map_pow, pow_add]
        dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
      rw [heq]; exact I'φ.add_mem (I'φ.mul_mem_left _ hR₁) (I'φ.mul_mem_left _ hR₂)
    | mul_X f i hf =>
      rcases hf with ⟨m, R, hR⟩
      refine ⟨m + 1, R * Pφ i, ?_⟩
      have heq : firstMvEmb hkn ΔPφ ^ (m + 1) * (f * MvPolynomial.X i) -
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ (R * Pφ i) =
          firstMvEmb hkn ΔPφ * MvPolynomial.X i *
            (firstMvEmb hkn ΔPφ ^ m * f -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R) +
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R *
            (firstMvEmb hkn ΔPφ * MvPolynomial.X i -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ (Pφ i)) := by
        simp only [Polynomial.eval₂_mul, pow_succ]; ring
      rw [heq]; exact I'φ.add_mem (I'φ.mul_mem_left _ hR) (I'φ.mul_mem_left _ (hP_in_I' i))
  have hΔμF : algebraMap Rφ Fφ Δμφ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective Rφ Fφ)
      (mem_nonZeroDivisors_of_ne_zero hΔμφ)
  have hμF_deg : μF.natDegree = dμ := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
      simp [μF, hμRφ_lead.2 d hd])
    (Polynomial.le_natDegree_of_ne_zero (by simp [μF, hμRφ_lead.1, hΔμF]))
  intro f; refine ⟨fun hf0 => ?_, hevS_I' f⟩
  obtain ⟨m, R, hR⟩ := hred_y f
  have hevR0 : evS (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R) = 0 := by
    have hs := hevS_I' _ hR
    rw [map_sub, map_mul, hf0, mul_zero, zero_sub, neg_eq_zero] at hs
    exact hs
  have hevR : evS (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R) =
      Ideal.Quotient.mk Jμ (R.map (algebraMap Rφ Fφ)) := by
    rw [Polynomial.hom_eval₂, hevS_y]
    refine Polynomial.induction_on' R (fun p₁ p₂ h1 h2 => ?_) (fun d r => ?_)
    · rw [Polynomial.eval₂_add, Polynomial.map_add, map_add, h1, h2]
    · rw [Polynomial.eval₂_monomial, RingHom.coe_comp, Function.comp_apply,
        show evS ((firstMvEmb hkn).toRingHom r) = Ideal.Quotient.mk Jμ
          (Polynomial.C (algebraMap Rφ Fφ r)) from hevS_first r,
        ← map_pow (Ideal.Quotient.mk Jμ), ← map_mul (Ideal.Quotient.mk Jμ),
        Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hdvdR : μF ∣ R.map (algebraMap Rφ Fφ) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hevR ▸ hevR0))
  obtain ⟨t, Q, rem, hqr, hrem_hi⟩ := poly_pseudo_div hdμ hμRφ_lead.1 hμRφ_lead.2 R
  have hrem0 : rem = 0 := Polynomial.map_injective _ (IsFractionRing.injective Rφ Fφ) (by
    rw [Polynomial.map_zero]; by_contra hnz
    have hm := congrArg (Polynomial.map (algebraMap Rφ Fφ)) hqr
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C] at hm
    have hdvd_rem : μF ∣ rem.map (algebraMap Rφ Fφ) := by
      rw [eq_sub_of_add_eq' hm.symm]
      exact dvd_sub (dvd_mul_of_dvd_right hdvdR _) (dvd_mul_left μF _)
    have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hnz
    have hge : dμ ≤ (rem.map (algebraMap Rφ Fφ)).natDegree := by omega
    exact hnz (Polynomial.leadingCoeff_eq_zero.mp (by
      rw [Polynomial.leadingCoeff, Polynomial.coeff_map, hrem_hi _ hge, map_zero])))
  rw [hrem0, add_zero] at hqr
  have hR_I' : Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R ∈ I'φ :=
    hΔμ_nzd t _ (by
      have h1 := congrArg (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ) hqr
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow] at h1
      have hmem : Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ Q *
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ μRφ ∈ I'φ :=
        I'φ.mul_mem_left _ hμ_in_I'
      exact h1.symm ▸ hmem)
  exact hΔP_nzd m f (by have hsum := I'φ.add_mem hR hR_I'; rwa [sub_add_cancel] at hsum)
lemma prim_elem_clear_to_A {A DE : Type*} [CommRing A] [IsDomain A] [Field DE] {n k : ℕ}
    (hkn : k ≤ n) (𝔭' : Ideal (MvPolynomial (Fin n) (FractionRing A)))
    (embRK : MvPolynomial (Fin k) (FractionRing A) →+*
      (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭'))
    (hembRK_def : embRK = (Ideal.Quotient.mk 𝔭').comp (firstMvEmb hkn).toRingHom)
    (ιBD : (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭') →+* DE)
    (hsurj_BD : ∀ z : DE, ∃ b s : MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭',
      ιBD s ≠ 0 ∧ z * ιBD s = ιBD b)
    [Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    (hcomp_RK : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))) r) =
      ιBD (embRK r))
    (α₀ : DE) :
    ∃ (yA : MvPolynomial (Fin n) A)
      (cE : FractionRing (MvPolynomial (Fin k) (FractionRing A))),
      cE ≠ 0 ∧
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE cE * α₀ =
        ιBD (Ideal.Quotient.mk 𝔭'
          (MvPolynomial.map (algebraMap A (FractionRing A)) yA)) := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  let RK := MvPolynomial (Fin k) K
  let E := FractionRing RK
  obtain ⟨b, s, hs0, hs⟩ := hsurj_BD α₀
  let zs : DE := ιBD s
  have hms_irr : Irreducible (minpoly E zs) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral zs)
  have hms0 : (minpoly E zs).coeff 0 ≠ 0 := fun h0 => by
    rcases Polynomial.X_dvd_iff.mpr h0 with ⟨q, hq⟩
    rcases hms_irr.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · have hev := minpoly.aeval E zs
      rw [hq, map_mul, Polynomial.aeval_X] at hev
      exact (hu.map (Polynomial.aeval zs).toRingHom.toMonoidHom).ne_zero
        ((mul_eq_zero.mp hev).resolve_left hs0)
  obtain ⟨ds, Qs, hds0, hQs⟩ := clear_denom_poly_ring (minpoly E zs)
  have hQs_ev : ιBD (embRK (Qs.coeff 0)) =
      zs * (- ∑ i ∈ Finset.range Qs.natDegree,
        ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i) := by
    have h0 : Polynomial.aeval zs (Qs.map (algebraMap RK E)) = 0 := by
      rw [← hQs, map_mul, minpoly.aeval E zs, mul_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Finset.sum_range_succ'] at h0
    simp only [pow_zero, mul_one, Function.comp_apply, RingHom.coe_comp] at h0
    have h0' : (∑ i ∈ Finset.range Qs.natDegree,
          ιBD (embRK (Qs.coeff (i + 1))) * zs ^ (i + 1)) + ιBD (embRK (Qs.coeff 0)) = 0 := by
      rw [← hcomp_RK (Qs.coeff 0), ← h0]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hcomp_RK]
    have hsp : ∑ i ∈ Finset.range Qs.natDegree,
        ιBD (embRK (Qs.coeff (i + 1))) * zs ^ (i + 1) =
        zs * ∑ i ∈ Finset.range Qs.natDegree,
          ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [hsp, add_comm] at h0'; simpa [mul_neg] using eq_neg_of_add_eq_zero_left h0'
  have hr0 : Qs.coeff 0 ≠ 0 := fun hr => by
    have := congrArg (fun p => p.coeff 0) hQs
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, hr, map_zero] at this
    exact mul_ne_zero (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective RK E)
      (mem_nonZeroDivisors_of_ne_zero hds0)) hms0 this
  let wBK := b * (- ∑ i ∈ Finset.range Qs.natDegree, embRK (Qs.coeff (i + 1)) * s ^ i)
  have hw_eq : algebraMap E DE (algebraMap RK E (Qs.coeff 0)) * α₀ = ιBD wBK := by
    have h1 : α₀ * zs = ιBD b := hs
    rw [hcomp_RK, hQs_ev]
    calc (zs * - ∑ i ∈ Finset.range Qs.natDegree,
            ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i) * α₀
        = (α₀ * zs) * (- ∑ i ∈ Finset.range Qs.natDegree,
            ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i) := by ring
      _ = ιBD wBK := by rw [h1]; simp [wBK, zs]
  rcases Ideal.Quotient.mk_surjective wBK with ⟨yK, hyK⟩
  obtain ⟨ay, yA, hay, hyA⟩ := clear_denom_mvPoly yK
  have hayK : MvPolynomial.C (ιK ay) ≠ (0 : RK) :=
    MvPolynomial.C_ne_zero.mpr ((map_ne_zero_iff ιK hιK_inj).mpr hay)
  refine ⟨yA, algebraMap RK E (MvPolynomial.C (ιK ay) * Qs.coeff 0),
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective RK E)
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hayK hr0)), ?_⟩
  rw [map_mul, map_mul, mul_assoc, hw_eq, hcomp_RK, ← map_mul, ← hyK, hembRK_def]
  dsimp only [RingHom.comp_apply, firstMvEmb, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← map_mul, MvPolynomial.rename_C, ← hyA]
lemma clear_poly_over_func_field {A : Type*} [CommRing A] [IsDomain A] {k : ℕ}
    (f : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) :
    ∃ (Δf : MvPolynomial (Fin k) A) (fA : Polynomial (MvPolynomial (Fin k) A)),
      MvPolynomial.map (algebraMap A (FractionRing A)) Δf ≠ 0 ∧
      (fA.map (MvPolynomial.map (algebraMap A (FractionRing A)))).map
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) =
        Polynomial.C
          (algebraMap (MvPolynomial (Fin k) (FractionRing A))
            (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
            (MvPolynomial.map (algebraMap A (FractionRing A)) Δf)) * f := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  obtain ⟨dfK, fRK, hdfK, hfRK⟩ := clear_denom_poly_ring f
  obtain ⟨af, fA₀, haf, hfA₀⟩ := clear_denom_poly_mvPoly fRK
  obtain ⟨adf, dfA, hadf, hdfA⟩ := clear_denom_mvPoly dfK
  let Δf : MvPolynomial (Fin k) A := MvPolynomial.C af * dfA
  have hΔf : MvPolynomial.map ιK Δf = MvPolynomial.C (ιK (af * adf)) * dfK := by
    have hdfA' : MvPolynomial.map ιK dfA = MvPolynomial.C (ιK adf) * dfK := hdfA.symm
    rw [show MvPolynomial.map ιK Δf = MvPolynomial.C (ιK af) * MvPolynomial.map ιK dfA by
      dsimp only [Δf]; rw [map_mul, MvPolynomial.map_C], hdfA', map_mul, MvPolynomial.C_mul,
      mul_assoc]
  refine ⟨Δf, Polynomial.C (MvPolynomial.C adf) * fA₀, by
    change MvPolynomial.map ιK Δf ≠ 0
    rw [hΔf]; exact mul_ne_zero
      (MvPolynomial.C_ne_zero.mpr ((map_ne_zero_iff ιK hιK_inj).mpr (mul_ne_zero haf hadf))) hdfK,
    ?_⟩
  change (((Polynomial.C (MvPolynomial.C adf) * fA₀).map (MvPolynomial.map ιK)).map
      (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K)))) =
    Polynomial.C (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K))
      (MvPolynomial.map ιK Δf)) * f
  have hfA₀' : fA₀.map (MvPolynomial.map ιK) = Polynomial.C (MvPolynomial.C (ιK af)) * fRK :=
    hfA₀.symm
  have hfRK' :
      fRK.map (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K))) =
        Polynomial.C
          (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K)) dfK) * f :=
    hfRK.symm
  simp only [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.map_C, hfA₀', hfRK', hΔf,
    map_mul]
  ring
lemma clear_prim_elem_to_A {A : Type*} [CommRing A] [IsDomain A] {n k : ℕ}
    (hkn : k ≤ n)
    (μE uE vE : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (PE : Fin n → Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (hμE_mon : μE.Monic) (huvE : uE * μE + vE * μE.derivative = 1)
    (hPE_first : ∀ (i : Fin n) (j : Fin k), Fin.castLE hkn j = i →
      PE i = Polynomial.C
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
          (MvPolynomial.X j))) :
    let ιK := algebraMap A (FractionRing A)
    let RK := MvPolynomial (Fin k) (FractionRing A)
    let E := FractionRing RK
    ∃ (Δμ Δsep ΔP : MvPolynomial (Fin k) A)
      (μA1 uA1 vA1 : Polynomial (MvPolynomial (Fin k) A))
      (PA1 : Fin n → Polynomial (MvPolynomial (Fin k) A)),
      MvPolynomial.map ιK Δμ ≠ 0 ∧ MvPolynomial.map ιK Δsep ≠ 0 ∧ MvPolynomial.map ιK ΔP ≠ 0 ∧
      (μA1.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δμ)) * μE ∧
      (μA1.coeff μE.natDegree = Δμ ∧ ∀ d, μE.natDegree < d → μA1.coeff d = 0) ∧
      uA1 * μA1 + vA1 * μA1.derivative = Polynomial.C Δsep ∧
      (∀ i : Fin n, ((PA1 i).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK ΔP)) * PE i) ∧
      (∀ j : Fin k, PA1 (Fin.castLE hkn j) = Polynomial.C (ΔP * MvPolynomial.X j)) := by
  classical
  intro ιK RK E
  let K := FractionRing A
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  let RA := MvPolynomial (Fin k) A
  have hmapRK_inj : Function.Injective (MvPolynomial.map ιK : RA →+* RK) := fun p₁ p₂ hp => by
    ext s; exact hιK_inj (by simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff s) hp)
  have hinjRE : Function.Injective ((algebraMap RK E).comp (MvPolynomial.map ιK)) :=
    (IsFractionRing.injective RK E).comp hmapRK_inj
  obtain ⟨Δμ, μA1, hΔμ_nz, hμA1_E⟩ := clear_poly_over_func_field (A := A) (k := k) μE
  obtain ⟨Δu, uA₀, hΔu_nz, huA₀_E⟩ := clear_poly_over_func_field (A := A) (k := k) uE
  obtain ⟨Δv, vA₀, hΔv_nz, hvA₀_E⟩ := clear_poly_over_func_field (A := A) (k := k) vE
  choose ΔPi PA₀ hΔPi_nz hPA₀_E using fun i : Fin n =>
    clear_poly_over_func_field (A := A) (k := k) (PE i)
  have hμA1_lead : μA1.coeff μE.natDegree = Δμ ∧ ∀ d, μE.natDegree < d → μA1.coeff d = 0 :=
    ⟨hinjRE (by
      dsimp only [RingHom.comp_apply]
      rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, hμA1_E, Polynomial.coeff_C_mul,
        show μE.coeff μE.natDegree = 1 from hμE_mon, mul_one]),
     fun d hd => hinjRE (by
      dsimp only [RingHom.comp_apply]
      rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, hμA1_E, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero, map_zero, map_zero])⟩
  let uA1 : Polynomial RA := Polynomial.C Δv * uA₀
  let vA1 : Polynomial RA := Polynomial.C Δu * vA₀
  let Δsep : RA := Δu * Δv * Δμ
  have hΔsep_nz : MvPolynomial.map ιK Δsep ≠ 0 := by
    simp only [Δsep, map_mul]; exact mul_ne_zero (mul_ne_zero hΔu_nz hΔv_nz) hΔμ_nz
  have hbez_A : uA1 * μA1 + vA1 * μA1.derivative = Polynomial.C Δsep := by
    apply Polynomial.map_injective _ hinjRE; rw [← Polynomial.map_map]
    have hder : (μA1.derivative.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δμ)) * μE.derivative := by
      rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, hμA1_E,
        Polynomial.derivative_C_mul]
    have hlhs : ((uA1 * μA1 + vA1 * μA1.derivative).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δsep)) *
          (uE * μE + vE * μE.derivative) := by
      have hμ' : (μA1.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
          Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δμ)) * μE := hμA1_E
      have hu' : (uA₀.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
          Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δu)) * uE := huA₀_E
      have hv' : (vA₀.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
          Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δv)) * vE := hvA₀_E
      simp only [uA1, vA1, Δsep, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        hu', hv', hμ', hder, map_mul]; ring
    rw [hlhs, huvE, mul_one, Polynomial.map_C]; rfl
  let ΔP : RA := ∏ i : Fin n, ΔPi i
  let PA1 : Fin n → Polynomial RA := fun i =>
    Polynomial.C (∏ j ∈ Finset.univ.erase i, ΔPi j) * PA₀ i
  have hΔP_nz : MvPolynomial.map ιK ΔP ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hΔPi_nz i
  have hPA1_E : ∀ i : Fin n, ((PA1 i).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
      Polynomial.C (algebraMap RK E (MvPolynomial.map ιK ΔP)) * PE i := fun i => by
    have hPi' : ((PA₀ i).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK (ΔPi i))) * PE i := hPA₀_E i
    dsimp only [PA1, ΔP]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hPi',
      ← mul_assoc, ← Polynomial.C_mul, ← map_mul, ← map_mul,
      Finset.prod_erase_mul Finset.univ ΔPi (Finset.mem_univ i)]
  have hPA1_first : ∀ j : Fin k,
      PA1 (Fin.castLE hkn j) = Polynomial.C (ΔP * MvPolynomial.X j) := fun j => by
    apply Polynomial.map_injective _ hinjRE
    rw [← Polynomial.map_map, hPA1_E, hPE_first (Fin.castLE hkn j) j rfl,
      ← Polynomial.C_mul, Polynomial.map_C]
    refine congrArg Polynomial.C ?_
    dsimp only [RingHom.comp_apply, RK, E, ιK]
    rw [map_mul, MvPolynomial.map_X, map_mul]
  exact ⟨Δμ, Δsep, ΔP, μA1, uA1, vA1, PA1, hΔμ_nz, hΔsep_nz, hΔP_nz,
    hμA1_E, hμA1_lead, hbez_A, hPA1_E, hPA1_first⟩

lemma isRadical_of_evS_ker {K : Type*} [Field K] {n : ℕ}
    (I'φ : Ideal (MvPolynomial (Fin n) K))
    {Fφ : Type*} [Field Fφ]
    (μF : Polynomial Fφ) (hcop_μF : IsCoprime μF μF.derivative)
    (evS : MvPolynomial (Fin n) K →+*
      (Polynomial Fφ ⧸ Ideal.span ({μF} : Set (Polynomial Fφ))))
    (hker_evS : ∀ f : MvPolynomial (Fin n) K, evS f = 0 ↔ f ∈ I'φ) :
    I'φ.IsRadical := by
  let Jμ : Ideal (Polynomial Fφ) := Ideal.span ({μF} : Set (Polynomial Fφ))
  have hpow2 : ∀ r : ℕ, ∀ p : Polynomial Fφ, μF ∣ p ^ (2 ^ r) → μF ∣ p := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      intro p hp
      exact ih p (dvd_of_dvd_sq_of_coprime_deriv hcop_μF
        (by rwa [← pow_mul, show 2 ^ r * 2 = 2 ^ (r + 1) by ring]))
  intro f ⟨m, hfm⟩
  rcases Ideal.Quotient.mk_surjective (evS f) with ⟨pf, hpf⟩
  have hpfm : Ideal.Quotient.mk Jμ (pf ^ m) = 0 := by
    rw [map_pow, hpf, ← map_pow]; exact (hker_evS _).mpr hfm
  have hdvd_m : μF ∣ pf ^ m :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hpfm)
  have hsp : 2 ^ m = m + (2 ^ m - m) := by
    have := Nat.lt_two_pow_self (n := m)
    omega
  have hdvd_2m : μF ∣ pf ^ (2 ^ m) := by
    rw [hsp, pow_add]; exact dvd_mul_of_dvd_left hdvd_m _
  exact (hker_evS f).mp (by
    rw [← hpf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hpow2 m pf hdvd_2m)))

set_option maxHeartbeats 800000 in
theorem spread_out_separable_prime_radical {A K : Type u} [CommRing A] [IsDomain A] [Field K]
    {n u₀ : ℕ} (h0 : Fin u₀ → MvPolynomial (Fin n) A)
    (h𝔭 : (Ideal.span (Set.range fun s =>
      MvPolynomial.map (algebraMap A (FractionRing A)) (h0 s))).IsPrime)
    (k : ℕ) (hkn : k ≤ n) (π : Equiv.Perm (Fin n))
    (DE : Type u) [Field DE]
    (ιBD : (MvPolynomial (Fin n) (FractionRing A) ⧸
      Ideal.map (MvPolynomial.rename π).toRingHom
        (Ideal.span (Set.range fun s =>
          MvPolynomial.map (algebraMap A (FractionRing A)) (h0 s)))) →+* DE)
    (hιBD_inj : Function.Injective ιBD)
    (hsurj_BD : ∀ z : DE, ∃ b s, ιBD s ≠ 0 ∧ z * ιBD s = ιBD b)
    (hdisj : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      firstMvEmb hkn r ∈
        Ideal.map (MvPolynomial.rename π).toRingHom
          (Ideal.span (Set.range fun s =>
            MvPolynomial.map (algebraMap A (FractionRing A)) (h0 s))) → r = 0)
    [Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    (hcomp_RK : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))) r) =
        ιBD (Ideal.Quotient.mk _ (firstMvEmb hkn r)))
    [FiniteDimensional (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    [Algebra.IsSeparable (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE] :
    ∃ q : A, q ≠ 0 ∧
      ∀ φ : A →+* K, φ q ≠ 0 →
        (Ideal.span (Set.range fun s => MvPolynomial.map φ (h0 s))).IsRadical := by
  classical
  let LA := FractionRing A
  let ιLA : A →+* LA := algebraMap A LA
  have hιLA_inj : Function.Injective ιLA := IsFractionRing.injective A LA
  let 𝔭 : Ideal (MvPolynomial (Fin n) LA) :=
    Ideal.span (Set.range fun s => MvPolynomial.map ιLA (h0 s))
  let 𝔭' : Ideal (MvPolynomial (Fin n) LA) := Ideal.map (MvPolynomial.rename π).toRingHom 𝔭
  have h𝔭' : 𝔭'.IsPrime := Ideal.map_isPrime_of_equiv (MvPolynomial.renameEquiv LA π).toRingEquiv
  let h0' : Fin u₀ → MvPolynomial (Fin n) A := fun s => MvPolynomial.rename π (h0 s)
  have hspan_h0' : Ideal.span (Set.range fun s => MvPolynomial.map ιLA (h0' s)) = 𝔭' := by
    dsimp only [𝔭', 𝔭, h0']
    rw [Ideal.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun s => ?_
    change MvPolynomial.map ιLA (MvPolynomial.rename π (h0 s)) = f ↔
      MvPolynomial.rename π (MvPolynomial.map ιLA (h0 s)) = f
    rw [MvPolynomial.map_rename]
  let RK := MvPolynomial (Fin k) LA
  let E := FractionRing RK
  have hcomp_RK' : ∀ r : RK,
      algebraMap E DE (algebraMap RK E r) = ιBD (Ideal.Quotient.mk 𝔭' (firstMvEmb hkn r)) :=
    hcomp_RK
  let embRK : RK →+* (MvPolynomial (Fin n) LA ⧸ 𝔭') :=
    (Ideal.Quotient.mk 𝔭').comp (firstMvEmb hkn).toRingHom
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element E DE
  obtain ⟨yA, cE, hcE0, hyA_eq⟩ :=
    prim_elem_clear_to_A hkn 𝔭' embRK rfl ιBD hsurj_BD hcomp_RK α₀
  let α : DE := ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map ιLA yA))
  let Sα : Subalgebra E DE := Algebra.adjoin E ({α} : Set DE)
  have hα_gen : Sα = ⊤ := eq_top_iff.mpr fun z _ => by
    have hα₀_mem : α₀ ∈ Sα := by
      have h1 : α₀ = algebraMap E DE cE⁻¹ * α := by
        dsimp only [α]
        rw [← hyA_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcE0, map_one, one_mul]
      rw [h1]; exact Sα.mul_mem (Sα.algebraMap_mem _) (Algebra.subset_adjoin rfl)
    have _ : FiniteDimensional E Sα :=
      (Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral α)).finite
    let Fα : IntermediateField E DE :=
      { Sα with
        inv_mem' := fun u hu => by
          by_cases hu0 : u = 0
          · rw [hu0, inv_zero]; exact Sα.zero_mem
          · have hsurj : Function.Surjective (LinearMap.mulLeft E (⟨u, hu⟩ : Sα)) :=
              LinearMap.injective_iff_surjective.mp fun v₁ v₂ hv =>
                Subtype.ext (mul_left_cancel₀ hu0 (congrArg Subtype.val hv))
            rcases hsurj 1 with ⟨v, hv⟩
            have huv : u * v.1 = 1 := congrArg Subtype.val hv
            have hinv : u⁻¹ = v.1 := by
              rw [← mul_one u⁻¹, ← huv, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
            rw [hinv]; exact v.2 }
    have hleF : IntermediateField.adjoin E ({α₀} : Set DE) ≤ Fα :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα₀_mem)
    exact hleF (by rw [hα₀]; exact IntermediateField.mem_top)
  let μE : Polynomial E := minpoly E α
  have hμE_mon : μE.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hμE_deg : 0 < μE.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  rcases (show IsCoprime μE μE.derivative from Algebra.IsSeparable.isSeparable E α)
    with ⟨uE, vE, huvE⟩
  let xDE : Fin n → DE := fun i => ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.X i))
  have hx_poly : ∀ i : Fin n, ∃ P : Polynomial E, Polynomial.aeval α P = xDE i ∧
      ∀ j : Fin k, Fin.castLE hkn j = i → P = Polynomial.C (algebraMap RK E (MvPolynomial.X j)) :=
    fun i => by
      by_cases hik : i.1 < k
      · refine ⟨Polynomial.C (algebraMap RK E (MvPolynomial.X ⟨i.1, hik⟩)), ?_, fun j hj => ?_⟩
        · rw [Polynomial.aeval_C, hcomp_RK']
          dsimp only [xDE, firstMvEmb]
          rw [MvPolynomial.rename_X]
          rfl
        · congr 3; exact Fin.ext (congrArg Fin.val hj).symm
      · have hm : xDE i ∈ (Algebra.adjoin E ({α} : Set DE) : Set DE) := by
          change xDE i ∈ (Sα : Set DE); rw [hα_gen]; exact Algebra.mem_top
        rcases Algebra.adjoin_singleton_eq_range_aeval E α ▸ hm with ⟨P, hP⟩
        exact ⟨P, hP, fun j hj => absurd (hj ▸ j.2) hik⟩
  choose PE hPE hPE_first using hx_poly
  obtain ⟨Δμ, Δsep, ΔP, μA1, uA1, vA1, PA1, hΔμ_nz, hΔsep_nz, hΔP_nz,
    hμA1_E, hμA1_lead, hbez_A, hPA1_E, hPA1_first⟩ :=
    clear_prim_elem_to_A hkn μE uE vE PE hμE_mon huvE hPE_first
  let RA := MvPolynomial (Fin k) A
  let SA := MvPolynomial (Fin n) A
  let gμ : SA := Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA μA1
  let gP : Fin n → SA := fun i =>
    firstMvEmb hkn ΔP * MvPolynomial.X i -
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA (PA1 i)
  have h_eval_in_DE : ∀ Q : Polynomial RA,
      ιBD (Ideal.Quotient.mk 𝔭'
        (MvPolynomial.map ιLA (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA Q))) =
      Polynomial.aeval α ((Q.map (MvPolynomial.map ιLA)).map (algebraMap RK E)) := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h1 h2 =>
      simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, h1, h2]
    | monomial d r =>
      simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, map_mul, map_pow,
        Polynomial.aeval_monomial]
      change ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map ιLA (firstMvEmb hkn r))) * α ^ d =
        algebraMap E DE (algebraMap RK E (MvPolynomial.map ιLA r)) * α ^ d
      rw [firstMvEmb_map, hcomp_RK']
  have hgμ_mem : MvPolynomial.map ιLA gμ ∈ 𝔭' := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hιBD_inj
    rw [map_zero, h_eval_in_DE, hμA1_E, map_mul, Polynomial.aeval_C, minpoly.aeval E α, mul_zero]
  have hgP_mem : ∀ i : Fin n, MvPolynomial.map ιLA (gP i) ∈ 𝔭' := fun i => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hιBD_inj
    dsimp only [gP]
    rw [map_zero, map_sub, map_mul, map_sub, map_mul, map_sub, map_mul,
      firstMvEmb_map, ← hcomp_RK',
      MvPolynomial.map_X, h_eval_in_DE, hPA1_E, map_mul, Polynomial.aeval_C, hPE i]
    dsimp only [xDE]; rw [sub_self]
  obtain ⟨aμ, haμ0, haμ_span⟩ := clear_denom_mem_span h0' gμ (hspan_h0'.symm ▸ hgμ_mem)
  choose aP haP0 haP_span using fun i : Fin n =>
    clear_denom_mem_span h0' (gP i) (hspan_h0'.symm ▸ hgP_mem i)
  have hdiv_μA1 : ∀ H : Polynomial RA,
      Polynomial.aeval α ((H.map (MvPolynomial.map ιLA)).map (algebraMap RK E)) = 0 →
      ∃ (ΔH : RA) (QH : Polynomial RA), MvPolynomial.map ιLA ΔH ≠ 0 ∧
        Polynomial.C ΔH * H = QH * μA1 := fun H hH0 => by
    rcases minpoly.dvd E α hH0 with ⟨qE, hqE⟩
    obtain ⟨Δq, qA1, hΔq_nz, hqA1_E⟩ := clear_poly_over_func_field (A := A) (k := k) qE
    refine ⟨Δq * Δμ, qA1, by rw [map_mul]; exact mul_ne_zero hΔq_nz hΔμ_nz, ?_⟩
    apply Polynomial.map_injective _ (MvPolynomial.map_injective ιLA hιLA_inj)
    apply Polynomial.map_injective _ (IsFractionRing.injective RK E)
    simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
    rw [hqA1_E, hμA1_E, hqE]; ring
  have hsubst_aeval : ∀ f : SA,
      Polynomial.aeval α
        (((substPolyHomogC ΔP PA1 f.totalDegree f).map (MvPolynomial.map ιLA)).map
          (algebraMap RK E)) =
      algebraMap E DE (algebraMap RK E (MvPolynomial.map ιLA ΔP)) ^ f.totalDegree *
        ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map ιLA f)) := fun f => by
    rw [Polynomial.aeval_def, substPolyHomogC_map, Polynomial.eval₂_map]
    rw [substPolyHomogC_eval ((algebraMap E DE).comp (algebraMap RK E))
      (MvPolynomial.map ιLA ΔP) (fun i => (PA1 i).map (MvPolynomial.map ιLA))
      f.totalDegree (MvPolynomial.map ιLA f) (mvPoly_totalDegree_map _ _) α xDE
      (fun i => by
        have h1 := congrArg (Polynomial.aeval α) (hPA1_E i)
        rw [map_mul, Polynomial.aeval_C, hPE i, Polynomial.aeval_def,
          Polynomial.eval₂_map] at h1
        exact h1.symm)]
    congr 1
    change MvPolynomial.eval₂Hom (((algebraMap E DE).comp (algebraMap RK E)).comp MvPolynomial.C)
        xDE (MvPolynomial.map ιLA f) =
      (ιBD.comp (Ideal.Quotient.mk 𝔭')) (MvPolynomial.map ιLA f)
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)) _
    · dsimp only [RingHom.comp_apply]
      rw [MvPolynomial.eval₂Hom_C]
      change algebraMap E DE (algebraMap RK E (MvPolynomial.C c)) =
        ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.C c))
      rw [hcomp_RK']
      dsimp only [firstMvEmb]
      rw [MvPolynomial.rename_C]
    · rw [MvPolynomial.eval₂Hom_X']; rfl
  choose Δhs Qhs hΔhs_nz hQhs using fun s : Fin u₀ => hdiv_μA1
    (substPolyHomogC ΔP PA1 (h0' s).totalDegree (h0' s)) (by
      rw [hsubst_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr (hspan_h0' ▸ Ideal.subset_span ⟨s, rfl⟩),
        map_zero, mul_zero])
  obtain ⟨Δy, Qy, hΔy_nz, hQy⟩ := hdiv_μA1
    (substPolyHomogC ΔP PA1 yA.totalDegree yA -
      Polynomial.C (ΔP ^ yA.totalDegree) * Polynomial.X) (by
      simp only [Polynomial.map_sub, map_sub, hsubst_aeval, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, α, sub_self])
  let Δ : RA := Δμ * Δsep * ΔP * Δy * ∏ s : Fin u₀, Δhs s
  have hΔ_nzLA : MvPolynomial.map ιLA Δ ≠ 0 := by
    simp only [Δ, map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hΔμ_nz hΔsep_nz) hΔP_nz) hΔy_nz)
      (Finset.prod_ne_zero_iff.mpr fun s _ => hΔhs_nz s)
  obtain ⟨sΔ, hsΔ⟩ := MvPolynomial.support_nonempty.mpr (fun h0Δ : Δ = 0 => hΔ_nzLA (by simp [h0Δ]))
  have hnzd_Δ : ∀ f : SA,
      (∃ a : A, a ≠ 0 ∧ MvPolynomial.C a * (firstMvEmb hkn Δ * f) ∈ Ideal.span (Set.range h0')) →
      ∃ b : A, b ≠ 0 ∧ MvPolynomial.C b * f ∈ Ideal.span (Set.range h0') :=
    fun f ⟨a, ha0, haI⟩ => by
      have hle : Ideal.map (MvPolynomial.map ιLA) (Ideal.span (Set.range h0')) ≤ 𝔭' := by
        rw [← hspan_h0', Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨s, rfl⟩
      have hm := hle (Ideal.mem_map_of_mem _ haI)
      simp only [map_mul, MvPolynomial.map_C] at hm
      have ha_n : MvPolynomial.C (ιLA a) ∉ 𝔭' := fun h => h𝔭'.ne_top
        (Ideal.eq_top_of_isUnit_mem 𝔭' h (isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (ιLA a)⁻¹,
          by rw [← MvPolynomial.C_mul, mul_inv_cancel₀ ((map_ne_zero_iff ιLA hιLA_inj).mpr ha0),
            map_one]⟩))
      have hΔ_n : MvPolynomial.map ιLA (firstMvEmb hkn Δ) ∉ 𝔭' := fun hmΔ =>
        hΔ_nzLA (hdisj _ (by rwa [firstMvEmb_map] at hmΔ))
      exact clear_denom_mem_span h0' f (hspan_h0'.symm ▸
        (h𝔭'.mem_or_mem ((h𝔭'.mem_or_mem hm).resolve_left ha_n)).resolve_left hΔ_n)
  obtain ⟨qΔ, hqΔ, hnzdΔ⟩ := nzd_preserved_away h0' (firstMvEmb hkn Δ) hnzd_Δ
  let aΔ : A := Δ.coeff sΔ
  have haΔ : aΔ ≠ 0 := MvPolynomial.mem_support_iff.mp hsΔ
  let q : A := aΔ * qΔ * aμ * (∏ i : Fin n, aP i)
  have hq0 : q ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero haΔ hqΔ) haμ0)
    (Finset.prod_ne_zero_iff.mpr fun i _ => haP0 i)
  refine ⟨q, hq0, fun φ hφq => ?_⟩
  have hφ_aΔ : φ aΔ ≠ 0 := fun h0 => hφq (by simp [q, h0])
  have hφ_qΔ : φ qΔ ≠ 0 := fun h0 => hφq (by simp [q, h0])
  have hφ_aμ : φ aμ ≠ 0 := fun h0 => hφq (by simp [q, h0])
  have hφ_aP : ∀ i : Fin n, φ (aP i) ≠ 0 := fun i h0 => hφq (by
    simp only [q, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])

  let Iφ : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range fun s => MvPolynomial.map φ (h0 s))
  let I'φ : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range fun s => MvPolynomial.map φ (h0' s))
  have hI'φ_eq : I'φ = Ideal.map (MvPolynomial.rename π).toRingHom Iφ := by
    dsimp only [I'φ, Iφ, h0']
    rw [Ideal.map_span]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact exists_congr fun s => by rw [MvPolynomial.map_rename]; rfl
  suffices hrad' : I'φ.IsRadical by
    intro f ⟨m, hfm⟩
    have hm' : (MvPolynomial.rename π f) ^ m ∈ I'φ := by
      rw [← map_pow, hI'φ_eq]; exact Ideal.mem_map_of_mem _ hfm
    have hf' : MvPolynomial.rename π f ∈ I'φ := hrad' ⟨m, hm'⟩
    rw [hI'φ_eq] at hf'
    rcases (Ideal.mem_map_iff_of_surjective _
      (MvPolynomial.renameEquiv K π).surjective).mp hf' with ⟨w, hw, hw_eq⟩
    have hfw : w = f := (MvPolynomial.renameEquiv K π).injective hw_eq
    rwa [← hfw]

  let Rφ := MvPolynomial (Fin k) K
  let Sφ := MvPolynomial (Fin n) K
  let Fφ := FractionRing Rφ
  have hmap_span_mem : ∀ w ∈ Ideal.span (Set.range h0'), MvPolynomial.map φ w ∈ I'φ := fun w hw => by
    have hle : Ideal.map (MvPolynomial.map φ) (Ideal.span (Set.range h0')) ≤ I'φ := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨s, rfl⟩
    exact hle (Ideal.mem_map_of_mem _ hw)
  have hμ_in_I' : Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
      (μA1.map (MvPolynomial.map φ)) ∈ I'φ := by
    have hm := hmap_span_mem _ haμ_span
    rw [map_mul, MvPolynomial.map_C] at hm
    have h1 : MvPolynomial.map φ gμ ∈ I'φ := by
      have : MvPolynomial.map φ gμ = MvPolynomial.C (φ aμ)⁻¹ * (MvPolynomial.C (φ aμ) * MvPolynomial.map φ gμ) := by
        rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hφ_aμ, map_one, one_mul]
      rw [this]; exact I'φ.mul_mem_left _ hm
    have heq : MvPolynomial.map φ gμ =
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
          (μA1.map (MvPolynomial.map φ)) := by
      dsimp only [gμ]
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
      exact congrArg (fun h => Polynomial.eval₂ h (MvPolynomial.map φ yA) μA1)
        (RingHom.ext fun p => firstMvEmb_map hkn φ p)
    rwa [← heq]
  have hPA_in_I' : ∀ i : Fin n,
      firstMvEmb hkn (MvPolynomial.map φ ΔP) * MvPolynomial.X i -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
          ((PA1 i).map (MvPolynomial.map φ)) ∈ I'φ := fun i => by
    have hm := hmap_span_mem _ (haP_span i)
    rw [map_mul, MvPolynomial.map_C] at hm
    have h1 : MvPolynomial.map φ (gP i) ∈ I'φ := by
      have : MvPolynomial.map φ (gP i) =
          MvPolynomial.C (φ (aP i))⁻¹ * (MvPolynomial.C (φ (aP i)) * MvPolynomial.map φ (gP i)) := by
        rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ (hφ_aP i), map_one, one_mul]
      rw [this]; exact I'φ.mul_mem_left _ hm
    have heq : MvPolynomial.map φ (gP i) =
        firstMvEmb hkn (MvPolynomial.map φ ΔP) * MvPolynomial.X i -
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
            ((PA1 i).map (MvPolynomial.map φ)) := by
      dsimp only [gP]
      rw [map_sub, map_mul, firstMvEmb_map, MvPolynomial.map_X,
        Polynomial.hom_eval₂, Polynomial.eval₂_map]
      exact congrArg (firstMvEmb hkn (MvPolynomial.map φ ΔP) * MvPolynomial.X i - ·)
        (congrArg (fun h => Polynomial.eval₂ h (MvPolynomial.map φ yA) (PA1 i))
          (RingHom.ext fun p => firstMvEmb_map hkn φ p))
    rwa [← heq]
  have hΔφ : MvPolynomial.map φ Δ ≠ 0 := fun z => hφ_aΔ (by
    simpa [MvPolynomial.coeff_map, aΔ] using congrArg (MvPolynomial.coeff sΔ) z)
  have hΔμφ : MvPolynomial.map φ Δμ ≠ 0 := fun z => hΔφ (by simp [Δ, z])
  have hΔsepφ : MvPolynomial.map φ Δsep ≠ 0 := fun z => hΔφ (by simp [Δ, z])
  have hΔPφ : MvPolynomial.map φ ΔP ≠ 0 := fun z => hΔφ (by simp [Δ, z])
  have hΔyφ : MvPolynomial.map φ Δy ≠ 0 := fun z => hΔφ (by simp [Δ, z])
  have hΔhsφ : ∀ s, MvPolynomial.map φ (Δhs s) ≠ 0 := fun s z => hΔφ (by
    simp only [Δ, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ s) z, mul_zero])
  have hdvd_nzd : ∀ δ₀ : RA, δ₀ ∣ Δ → ∀ (m : ℕ) (f : Sφ),
      firstMvEmb hkn (MvPolynomial.map φ δ₀) ^ m * f ∈ I'φ → f ∈ I'φ := by
    rintro δ₀ ⟨c, hc⟩ m; induction m with
    | zero => simp
    | succ m ih =>
      intro f hf; refine ih f (hnzdΔ φ hφ_qΔ _ ?_)
      rw [firstMvEmb_map, hc, map_mul, map_mul, mul_comm (firstMvEmb hkn (MvPolynomial.map φ δ₀)),
        mul_assoc]
      exact I'φ.mul_mem_left _ (by rwa [pow_succ', mul_assoc] at hf)
  have hΔP_nzd := hdvd_nzd ΔP ⟨Δμ * Δsep * Δy * ∏ s, Δhs s, by dsimp only [Δ]; ring⟩
  have hΔμ_nzd := hdvd_nzd Δμ ⟨Δsep * ΔP * Δy * ∏ s, Δhs s, by dsimp only [Δ]; ring⟩
  let μRφ : Polynomial Rφ := μA1.map (MvPolynomial.map φ)
  let μF : Polynomial Fφ := μRφ.map (algebraMap Rφ Fφ)
  let Jμ : Ideal (Polynomial Fφ) := Ideal.span ({μF} : Set (Polynomial Fφ))
  let QF := Polynomial Fφ ⧸ Jμ
  have hFφ_nz : ∀ {r : Rφ}, r ≠ 0 → algebraMap Rφ Fφ r ≠ 0 := fun hr =>
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective Rφ Fφ)
      (mem_nonZeroDivisors_of_ne_zero hr)
  have hcop_μF : IsCoprime μF μF.derivative := by
    have hb := congrArg
      (fun p : Polynomial RA => (p.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) hbez_A
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at hb
    have hc0 : algebraMap Rφ Fφ (MvPolynomial.map φ Δsep) ≠ 0 := hFφ_nz hΔsepφ
    refine ⟨Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δsep))⁻¹ *
        ((uA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)),
      Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δsep))⁻¹ *
        ((vA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)), ?_⟩
    calc _ = Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δsep))⁻¹ *
          (((uA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) * μF +
           ((vA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) * μF.derivative) := by ring
      _ = 1 := by rw [hb, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one]
  let xQF : Fin n → QF := fun i => Ideal.Quotient.mk Jμ
    (Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ ΔP))⁻¹ *
      ((PA1 i).map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ))
  let ιKQF : K →+* QF :=
    (Ideal.Quotient.mk Jμ).comp (Polynomial.C.comp ((algebraMap Rφ Fφ).comp MvPolynomial.C))
  let evS : Sφ →+* QF := MvPolynomial.eval₂Hom ιKQF xQF
  have hevS_first : ∀ r : Rφ,
      evS (firstMvEmb hkn r) = Ideal.Quotient.mk Jμ (Polynomial.C (algebraMap Rφ Fφ r)) := fun r => by
    induction r using MvPolynomial.induction_on with
    | C c =>
      change evS (MvPolynomial.rename (Fin.castLE hkn) (MvPolynomial.C c)) = _
      rw [MvPolynomial.rename_C]
      change MvPolynomial.eval₂Hom ιKQF xQF (MvPolynomial.C c) = _
      rw [MvPolynomial.eval₂Hom_C]; rfl
    | add r₁ r₂ h1 h2 => simp only [map_add, h1, h2]
    | mul_X r j hr =>
      have hΔPF := hFφ_nz hΔPφ
      have hx : xQF (Fin.castLE hkn j) =
          Ideal.Quotient.mk Jμ (Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.X j))) := by
        dsimp only [xQF]
        rw [hPA1_first j, Polynomial.map_C, Polynomial.map_C, ← Polynomial.C_mul]
        congr 2
        rw [map_mul, MvPolynomial.map_X, map_mul, ← mul_assoc, inv_mul_cancel₀ hΔPF, one_mul]
      rw [map_mul, map_mul, hr,
        show firstMvEmb hkn (MvPolynomial.X j) = MvPolynomial.X (Fin.castLE hkn j) from
          MvPolynomial.rename_X _ j,
        show evS (MvPolynomial.X (Fin.castLE hkn j)) = xQF (Fin.castLE hkn j) from
          MvPolynomial.eval₂Hom_X' _ _ _,
        hx, ← map_mul (Ideal.Quotient.mk Jμ), ← Polynomial.C_mul, ← map_mul]
  have hevS_subst : ∀ f : SA, evS (MvPolynomial.map φ f) = Ideal.Quotient.mk Jμ
      (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)⁻¹ *
        ((substPolyHomogC ΔP PA1 f.totalDegree f).map (MvPolynomial.map φ)).map
          (algebraMap Rφ Fφ)) := fun f => by
    have hΔPF := hFφ_nz hΔPφ
    let ιRQF : Rφ →+* QF := (Ideal.Quotient.mk Jμ).comp (Polynomial.C.comp (algebraMap Rφ Fφ))
    have hsub := substPolyHomogC_eval ιRQF (MvPolynomial.map φ ΔP)
      (fun i => (PA1 i).map (MvPolynomial.map φ)) f.totalDegree (MvPolynomial.map φ f)
      (mvPoly_totalDegree_map _ _) (Ideal.Quotient.mk Jμ Polynomial.X) xQF (fun i => by
        dsimp only [xQF, ιRQF, Function.comp_apply, RingHom.coe_comp]
        rw [← map_mul, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hΔPF, map_one, one_mul,
          ← Polynomial.hom_eval₂, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X])
    rw [← substPolyHomogC_map, ← Polynomial.hom_eval₂, ← Polynomial.eval₂_map,
      Polynomial.eval₂_C_X] at hsub
    have hevf : MvPolynomial.eval₂ (ιRQF.comp MvPolynomial.C) xQF (MvPolynomial.map φ f) =
        evS (MvPolynomial.map φ f) := rfl
    rw [hevf] at hsub
    calc evS (MvPolynomial.map φ f)
        = Ideal.Quotient.mk Jμ
            (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)⁻¹) *
            (ιRQF (MvPolynomial.map φ ΔP) ^ f.totalDegree * evS (MvPolynomial.map φ f)) := by
          have hinv : Ideal.Quotient.mk Jμ
                (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)⁻¹) *
              ιRQF (MvPolynomial.map φ ΔP) ^ f.totalDegree = 1 := by
            have hpow : ιRQF (MvPolynomial.map φ ΔP) ^ f.totalDegree =
                Ideal.Quotient.mk Jμ
                  (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)) := by
              change (Ideal.Quotient.mk Jμ
                (Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)))) ^ f.totalDegree = _
              rw [← map_pow, ← Polynomial.C_pow]
            rw [hpow, ← map_mul, ← Polynomial.C_mul,
              inv_mul_cancel₀ (pow_ne_zero _ hΔPF), map_one, map_one]
          rw [← mul_assoc, hinv, one_mul (evS _)]
      _ = _ := by
          rw [hsub.symm]
          exact (map_mul (Ideal.Quotient.mk Jμ) _ _).symm
  have hevS_I' : ∀ f ∈ I'φ, evS f = 0 := fun f hf => Submodule.span_induction
    (by rintro _ ⟨s, rfl⟩; rw [hevS_subst]
        have hq := congrArg
          (fun p : Polynomial RA => (p.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) (hQhs s)
        simp only [Polynomial.map_mul, Polynomial.map_C] at hq
        have hdvd : μF ∣ ((substPolyHomogC ΔP PA1 (h0' s).totalDegree (h0' s)).map
            (MvPolynomial.map φ)).map (algebraMap Rφ Fφ) :=
          ⟨Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ (Δhs s)))⁻¹ *
            ((Qhs s).map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ), by
            dsimp only [μF, μRφ]
            have hcomm : ∀ (x y z : Polynomial Fφ), x * (y * z) = y * (z * x) :=
              fun _ _ _ => by ring
            rw [hcomm, ← hq, ← mul_assoc, ← Polynomial.C_mul,
              inv_mul_cancel₀ (hFφ_nz (hΔhsφ s)), map_one, one_mul]⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right hdvd _)))
    (map_zero evS)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero (evS r)]) hf
  have hevS_yA : evS (MvPolynomial.map φ yA) = Ideal.Quotient.mk Jμ Polynomial.X := by
    rw [hevS_subst]
    have hq := congrArg
      (fun p : Polynomial RA => (p.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) hQy
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow,
      map_pow, Polynomial.map_X] at hq
    have hdvd : μF ∣ (((substPolyHomogC ΔP PA1 yA.totalDegree yA).map (MvPolynomial.map φ)).map
        (algebraMap Rφ Fφ) -
        Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ yA.totalDegree * Polynomial.X) :=
      ⟨Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δy))⁻¹ *
        (Qy.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ), by
        dsimp only [μF, μRφ]
        have hcomm : ∀ (x y z : Polynomial Fφ), x * (y * z) = y * (z * x) :=
          fun _ _ _ => by ring
        rw [hcomm, ← hq, ← mul_assoc, ← Polynomial.C_mul,
          inv_mul_cancel₀ (hFφ_nz hΔyφ), map_one, one_mul]⟩
    rw [map_mul, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd), ← map_mul (Ideal.Quotient.mk Jμ),
      ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (hFφ_nz hΔPφ)), map_one, one_mul]
  have hker_evS : ∀ f : Sφ, evS f = 0 ↔ f ∈ I'φ :=
    evS_ker_eq_span hkn I'φ (MvPolynomial.map φ yA)
      (MvPolynomial.map φ Δμ) (MvPolynomial.map φ ΔP) hΔμφ hΔμ_nzd hΔP_nzd
      μRφ μE.natDegree hμE_deg
      ⟨by rw [Polynomial.coeff_map, hμA1_lead.1],
       fun j hj => by rw [Polynomial.coeff_map, hμA1_lead.2 j hj, map_zero]⟩
      hμ_in_I' (fun i => (PA1 i).map (MvPolynomial.map φ)) hPA_in_I'
      evS hevS_first hevS_I' hevS_yA
  exact isRadical_of_evS_ker I'φ μF hcop_μF evS hker_evS

end Layer34

end OMA.P_mo_500472_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H3_R1.H2 := by
  intro F _ _ n m r I hI hdim
  let K : Type := AlgebraicClosure F
  let r' : Fin m → MvPolynomial (Fin n) K :=
    fun i => (r i).map (algebraMap F K)
  obtain ⟨h𝔭, k, hkn, π, DE, hFieldDE, ιBD, hιBD_inj, hsurj_BD, hdisj,
    algEDE, hcomp_RK, hfin_EDE, hsep_EDE⟩ :=
    OMA.P_mo_500472_R1_H1_R1_H3_R1_H2.generic_hyperplane_sep_basis r' hI hdim
  let A := MvPolynomial (Fin (n + 1)) K
  let h0 : Fin (m + 1) → MvPolynomial (Fin n) A :=
    Matrix.vecCons (OMA.P_mo_500472_R1_H1_R1_H3_R1_H2.univLinForm K n)
      (fun i => MvPolynomial.map (MvPolynomial.C : K →+* A) (r' i))
  letI : Field DE := hFieldDE
  letI : Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE := algEDE
  haveI : FiniteDimensional (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE := hfin_EDE
  haveI : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE := hsep_EDE
  obtain ⟨DK, hDK_nz, hDK_rad⟩ :=
    OMA.P_mo_500472_R1_H1_R1_H3_R1_H2.spread_out_separable_prime_radical (K := K)
      h0 h𝔭 k hkn π DE ιBD hιBD_inj hsurj_BD hdisj hcomp_RK
  obtain ⟨D, hD_nz, hD_desc⟩ :=
    OMA.P_mo_500472_R1_H1_R1_H3_R1_H2.descent_mvPoly_algClosure hDK_nz
  refine ⟨D, hD_nz, fun c hc => ?_⟩
  let cK : Fin (n + 1) → K := fun i => algebraMap F K (c i)
  have hcK : MvPolynomial.eval cK DK ≠ 0 := hD_desc c hc
  let φ : A →+* K := MvPolynomial.eval cK
  have hrad := hDK_rad φ hcK
  let L_F : MvPolynomial (Fin n) F :=
    MvPolynomial.C (c 0) + ∑ i : Fin n, MvPolynomial.C (c i.succ) * MvPolynomial.X i
  have hφX : ∀ j : Fin (n + 1), φ (MvPolynomial.X j) = cK j :=
    fun j => MvPolynomial.eval_X j
  have hmap_L : MvPolynomial.map φ (OMA.P_mo_500472_R1_H1_R1_H3_R1_H2.univLinForm K n) =
      L_F.map (algebraMap F K) := by
    dsimp only [OMA.P_mo_500472_R1_H1_R1_H3_R1_H2.univLinForm, L_F]
    simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hφX, cK]
  have hφC : φ.comp (MvPolynomial.C : K →+* A) = RingHom.id K :=
    RingHom.ext fun a => MvPolynomial.eval_C a
  have hmap_r : ∀ i : Fin m,
      MvPolynomial.map φ (MvPolynomial.map (MvPolynomial.C : K →+* A) (r' i)) = r' i :=
    fun i => by rw [MvPolynomial.map_map, hφC, MvPolynomial.map_id]
  have hset_eq : Set.range (fun s => MvPolynomial.map φ (h0 s)) =
      Set.range r' ∪ ({L_F.map (algebraMap F K)} : Set (MvPolynomial (Fin n) K)) := by
    ext f
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) s
      · exact Or.inr (by simp only [h0, Matrix.cons_val_zero]; exact hmap_L)
      · exact Or.inl ⟨i, by simp only [h0, Matrix.cons_val_succ]; exact (hmap_r i).symm⟩
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i.succ, by simp only [h0, Matrix.cons_val_succ]; exact hmap_r i⟩
      · exact ⟨0, by simp only [h0, Matrix.cons_val_zero]; exact hmap_L⟩
  rw [hset_eq, Ideal.span_union] at hrad
  exact hrad
