import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H1_R1
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.NumberTheory.NumberField.Basic

-- Author: Xavier Butler (with AI research assistance).
-- Reduction ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R2.H3.R1.H1.R1.H1.R1
--
-- Unconditionally reduces the entire quotient `ζ_L / ζ_K` for every solvable Galois extension
-- `L / K` of arbitrary degree (`[K : ℚ] ≤ 2`) to prime-degree cyclic extensions by strong
-- induction on `[L : K]` along a solvable composition tower:
--   1. Degree 1 (`[L : K] = 1`): `algebraMap K L` is an isomorphism, so `ζ_L = ζ_K` (`F = 1`).
--   2. Degree `> 1`: extracts a normal subgroup `N ◁ Gal(L/K)` of prime index `p` via the
--      nontrivial finite abelianization `Abelianization (L ≃ₐ[K] L)`, sets
--      `M = fixedField N`, proves `[M : K] = p` prime, `IsGalois K M`, `IsGalois M L`,
--      `Group.IsSolvable (L ≃ₐ[M] L)`, and `[L : M] < [L : K]`, and multiplies the entire
--      quotients along `K ⊆ M ⊆ L`.
-- Splits the prime-degree cyclic frontier cleanly into quadratic (`[M : K] = 2`, `H1`) and
-- odd-prime cyclic (`Nat.Prime [M : K] ∧ 2 < [M : K]`, `H2`) extensions.

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H1_R1_H1_R1

open NumberField

private lemma dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) :
    dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) :=
    (Ideal.relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm I = Ideal.absNorm (i I) :=
    Nat.card_congr (Ideal.quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} :=
    Nat.card_congr (Equiv.subtypeEquiv i fun I ↦ by rw [hnorm])
  funext s
  simp only [dedekindZeta, LSeries, LSeries.term]
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, hcard n]

private lemma exists_prime_index_of_commGroup :
    ∀ (n : ℕ) (Q : Type*) [CommGroup Q] [Finite Q],
      Nat.card Q = n → 1 < n → ∃ H : Subgroup Q, Nat.Prime H.index := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ hcard hn
    have hnt : Nontrivial Q := by
      rw [← Finite.one_lt_card_iff_nontrivial]
      omega
    obtain ⟨x, hx1⟩ := exists_ne (1 : Q)
    have hord_pos : 0 < orderOf x := orderOf_pos x
    have hord_ne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    obtain ⟨m, hm⟩ := hpdvd
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    let g : Q := x ^ m
    have hg : orderOf g = p := by
      rw [orderOf_pow' x (Nat.ne_of_gt hm_pos)]
      have hgcd : Nat.gcd (orderOf x) m = m := Nat.gcd_eq_right ⟨p, by rw [hm, mul_comm]⟩
      rw [hgcd, hm, Nat.mul_div_cancel _ hm_pos]
    let P : Subgroup Q := Subgroup.zpowers g
    have hPcard : Nat.card P = p := by
      rw [Nat.card_zpowers, hg]
    by_cases hPtop : P = ⊤
    · refine ⟨⊥, ?_⟩
      rw [Subgroup.index_bot]
      have htop : Nat.card (⊤ : Subgroup Q) = Nat.card Q := Subgroup.card_top
      rw [← hPtop, hPcard] at htop
      rw [← htop]
      exact hp
    · have hQquot_card : Nat.card (Q ⧸ P) * Nat.card P = Nat.card Q := by
        rw [mul_comm]
        exact Subgroup.card_mul_index P
      have hlt : Nat.card (Q ⧸ P) < n := by
        rw [hPcard] at hQquot_card
        have hp2 : 2 ≤ p := hp.two_le
        have hpos : 0 < Nat.card (Q ⧸ P) := Nat.card_pos
        nlinarith
      have hgt : 1 < Nat.card (Q ⧸ P) := by
        by_contra hle
        have heq1 : Nat.card (Q ⧸ P) = 1 := by
          have hpos : 0 < Nat.card (Q ⧸ P) := Nat.card_pos
          omega
        have hidx1 : P.index = 1 := by simpa [Subgroup.index] using heq1
        exact hPtop (Subgroup.index_eq_one.mp hidx1)
      obtain ⟨K, hK⟩ := ih (Nat.card (Q ⧸ P)) hlt (Q ⧸ P) rfl hgt
      refine ⟨K.comap (QuotientGroup.mk' P), ?_⟩
      have heq : (K.comap (QuotientGroup.mk' P)).index = K.index :=
        Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective P)
      rw [heq]
      exact hK

private lemma commutator_ne_top_of_solvable {G : Type*} [Group G] [Nontrivial G]
    [hS : Group.IsSolvable G] : commutator G ≠ ⊤ := by
  intro htop
  have hall : ∀ k : ℕ, derivedSeries G k = ⊤ := by
    intro k
    induction k with
    | zero => exact derivedSeries_zero G
    | succ k ih =>
      rw [derivedSeries_succ, ih]
      exact htop
  obtain ⟨n, hn⟩ := hS.solvable
  rw [hall n] at hn
  exact top_ne_bot hn

private lemma exists_normal_prime_index_of_solvable {G : Type*} [Group G] [Finite G]
    [Nontrivial G] [Group.IsSolvable G] :
    ∃ N : Subgroup G, N.Normal ∧ Nat.Prime N.index := by
  have hCne : commutator G ≠ ⊤ := commutator_ne_top_of_solvable
  have hsurj : Function.Surjective (Abelianization.of (G := G)) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Abelianization G) := Finite.of_surjective _ hsurj
  have hcard_gt : 1 < Nat.card (Abelianization G) := by
    by_contra hle
    have hpos : 0 < Nat.card (Abelianization G) := Nat.card_pos
    have heq1 : Nat.card (Abelianization G) = 1 := by omega
    have hidx1 : (commutator G).index = 1 := by simpa [Subgroup.index, Abelianization] using heq1
    exact hCne (Subgroup.index_eq_one.mp hidx1)
  obtain ⟨H, hH⟩ := exists_prime_index_of_commGroup
    (Nat.card (Abelianization G)) (Abelianization G) rfl hcard_gt
  refine ⟨H.comap (Abelianization.of (G := G)), Subgroup.normal_comap (Abelianization.of (G := G)), ?_⟩
  rw [Subgroup.index_comap_of_surjective H hsurj]
  exact hH

private lemma solvable_galois_quotient_of_prime_cyclic
    (h2 : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
        [Algebra K M] [IsGalois K M], Module.finrank K M = 2 →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z)
    (hodd : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
        [Algebra K M] [IsGalois K M], Nat.Prime (Module.finrank K M) → 2 < Module.finrank K M →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z) :
    ∀ (d : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L],
      Module.finrank K L = d → Group.IsSolvable (L ≃ₐ[K] L) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K L _ _ _ _ _ _ hd hsolv
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    by_cases hd1 : d = 1
    · have hfr1 : Module.finrank K L = 1 := hd.trans hd1
      have hbij : Function.Bijective (algebraMap K L) := by
        refine ⟨(algebraMap K L).injective, ?_⟩
        have hcard_aut : Nat.card (L ≃ₐ[K] L) = 1 := by
          rw [IsGalois.card_aut_eq_finrank, hfr1]
        have hfix : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := by
          rw [← IntermediateField.fixingSubgroup_bot]
          exact IsGalois.fixedField_fixingSubgroup ⊥
        intro y
        have hy : y ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
          intro g
          have : Subsingleton (L ≃ₐ[K] L) := (Nat.card_eq_one_iff_unique.mp hcard_aut).1
          have hg1 : g.1 = 1 := Subsingleton.elim g.1 1
          change g.1 y = y
          rw [hg1]; rfl
        rw [hfix, IntermediateField.mem_bot] at hy
        exact hy
      let e : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hbij
      refine ⟨fun _ => 1, differentiable_const 1, fun z _ => ?_⟩
      rw [dedekindZeta_eq_of_ringEquiv e, mul_one]
    · have hd_gt : 1 < d := by omega
      have hcard_aut : Nat.card (L ≃ₐ[K] L) = d := by
        rw [IsGalois.card_aut_eq_finrank, hd]
      have : Nontrivial (L ≃ₐ[K] L) := by
        rw [← Finite.one_lt_card_iff_nontrivial]
        omega
      obtain ⟨N, hNnorm, hNprime⟩ := exists_normal_prime_index_of_solvable (G := (L ≃ₐ[K] L))
      let M : IntermediateField K L := IntermediateField.fixedField N
      have hM_fd_Q : FiniteDimensional ℚ M :=
        Module.Finite.of_injective (M.val.toLinearMap.restrictScalars ℚ) M.val.injective
      let : NumberField M := ⟨⟩
      have : IsGalois K M := IsGalois.of_fixedField_normal_subgroup N
      have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
      have hfin_ML : Module.finrank M L = Nat.card N :=
        IntermediateField.finrank_fixedField_eq_card N
      have hmul_fin : Module.finrank K M * Module.finrank M L = Module.finrank K L :=
        Module.finrank_mul_finrank K M L
      have hmul_idx : Nat.card N * N.index = Nat.card (L ≃ₐ[K] L) :=
        Subgroup.card_mul_index N
      have hfin_KM : Module.finrank K M = N.index := by
        have hNpos : 0 < Nat.card N := Nat.card_pos
        rw [hfin_ML, hd] at hmul_fin
        rw [hcard_aut] at hmul_idx
        nlinarith
      have hlt_ML : Module.finrank M L < d := by
        have hp2 : 2 ≤ N.index := hNprime.two_le
        have hNpos : 0 < Nat.card N := Nat.card_pos
        rw [hfin_ML]
        rw [hcard_aut] at hmul_idx
        nlinarith
      have hsolv_ML : Group.IsSolvable (L ≃ₐ[M] L) := by
        let φ : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L) := {
          toFun := fun σ => σ.restrictScalars K
          map_one' := rfl
          map_mul' := fun _ _ => rfl
        }
        have hinj : Function.Injective φ := by
          intro σ τ h
          ext x
          exact congrArg (fun f : L ≃ₐ[K] L => f x) h
        have hker : φ.ker = ⊥ := (MonoidHom.ker_eq_bot_iff φ).mpr hinj
        exact Group.isSolvable_of_ker_le_range (1 : Unit →* (L ≃ₐ[M] L)) φ (by rw [hker]; exact bot_le)
      obtain ⟨F₁, hF₁diff, hF₁eq⟩ :
          ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
            ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z := by
        have hKMprime : Nat.Prime (Module.finrank K M) := hfin_KM ▸ hNprime
        by_cases h2eq : Module.finrank K M = 2
        · exact h2 K M h2eq
        · have hgt2 : 2 < Module.finrank K M := by
            have := hKMprime.two_le
            omega
          exact hodd K M hKMprime hgt2
      obtain ⟨F₂, hF₂diff, hF₂eq⟩ := ih (Module.finrank M L) hlt_ML M L rfl hsolv_ML
      refine ⟨fun z => F₁ z * F₂ z, hF₁diff.mul hF₂diff, fun z hz => ?_⟩
      rw [hF₂eq z hz, hF₁eq z hz, mul_assoc]

/-- Quadratic Dedekind zeta quotient: `ζ_M / ζ_K` is entire for every quadratic extension `M / K`. -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M], Module.finrank K M = 2 →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z

/-- Odd-prime cyclic Dedekind zeta quotient: `ζ_M / ζ_K` is entire for every Galois extension `M / K`
of odd prime degree. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M], Nat.Prime (Module.finrank K M) → 2 < Module.finrank K M →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z

theorem main :
    H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 K L _ _ _ _ _ _ _ _ hsolv
  exact solvable_galois_quotient_of_prime_cyclic h1 h2 (Module.finrank K L) K L rfl hsolv

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H1_R1_H1_R1
