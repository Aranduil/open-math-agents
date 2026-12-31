import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-
Reduction `wp-artin-conjecture-l-functions.R1.H2.R1.H2.R1.H1.R1`:
Reduces the two-dimensional faithful irreducible Artin conjecture over number fields `K` with
`2 < [K : ℚ]` to:
- `H1`: the abelian Artin conjecture in scalar form over number fields `E` with `4 < [E : ℚ]`
  (Hecke's theorem, 1920), and
- `H2`: the primitive (non-monomial) two-dimensional Artin conjecture over `2 < [K : ℚ]`, where
  no index-`2` subgroup of `Gal(M/K)` stabilizes a `1`-dimensional subspace of `ℂ²`.

Inside `theorem main` we prove unconditionally in Lean 4 the Quadratic Artin Induction Theorem
`L(s, Ind_E^K χ) = L(s, χbar)` for every monomial/dihedral 2D irreducible representation:
1. Extract the inducing index-`2` normal subgroup `H ◁ Gal(M/K)`, quadratic subfield `E = M^H`
   with `[E : ℚ] = 2 * [K : ℚ] ≤ 4`, nontrivial character `χ : H →* ℂ`, and faithful abelian
   quotient extension `L₀ = M^(ker χ) / E` with injective nontrivial character `χbar`.
2. Prove universal Frobenius existence, inertia surjectivity in Galois towers
   (`resL₀(I_{Q/E}) = I_{Q₀/E}`), and inflation invariance of abelian local Euler factors.
3. Compute `localFactor ρ 𝔭 Q σ s` explicitly via `2 × 2` determinants across all three
   splitting regimes of a prime `𝔭` in the quadratic extension `E / K` (split `r=2,e=1,f=1`,
   inert `r=1,e=1,f=2`, and ramified `r=1,e=2,f=1`), matching the fiber product of the abelian
   Euler factors `g 𝔮 s` above `𝔭`.
4. Prove absolute convergence (`Multipliable`) of the abelian Euler product over `𝓞 E` for
   `1 < s.re` and identify `∏' 𝔭, f 𝔭 s = ∏' 𝔮, g 𝔮 s` via `HasProd.tprod_fiberwise`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1_H2_R1_H2_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions
open scoped Pointwise Classical

section Helpers

-- ### Part 0: Index-2 Subgroup Helpers

private lemma index_two_exists_not_mem {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) :
    ∃ g : G, g ∉ H := by
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.mp hH
  rcases ha 1 with ⟨_, h1b⟩ | ⟨_, h1b⟩
  · exact absurd H.one_mem h1b
  · exact ⟨a, by simpa using h1b⟩

private lemma index_two_mul_inv_mem {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2)
    {x y : G} (hx : x ∉ H) (hy : y ∉ H) : x * y⁻¹ ∈ H := by
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.mp hH
  have hxa : x * a ∈ H := by
    rcases ha x with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1
    · exact absurd h2 hx
  have hya : y * a ∈ H := by
    rcases ha y with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1
    · exact absurd h2 hy
  have hprod : (x * a) * (y * a)⁻¹ ∈ H := H.mul_mem hxa (H.inv_mem hya)
  simpa [mul_assoc] using hprod

private lemma index_two_inv_mul_mem {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2)
    {x y : G} (hx : x ∉ H) (hy : y ∉ H) : x⁻¹ * y ∈ H := by
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  have h1 : y * x⁻¹ ∈ H := index_two_mul_inv_mem H hH hy hx
  have h2 := hHnorm.conj_mem (y * x⁻¹) h1 x⁻¹
  simpa [mul_assoc] using h2

private lemma index_two_sq_mem {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2)
    {x : G} (hx : x ∉ H) : x ^ 2 ∈ H := by
  have h1 : x⁻¹ ∉ H := fun h => hx (by simpa using H.inv_mem h)
  have h2 : x * (x⁻¹)⁻¹ ∈ H := index_two_mul_inv_mem H hH hx h1
  simpa [sq] using h2

-- ### Part 1: Linear Algebra of 2D Monomial Representations

private lemma exists_mem_ne_zero_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) (hW : Module.finrank ℂ W = 1) :
    ∃ v : V, v ∈ W ∧ v ≠ 0 := by
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : W)
  exact ⟨v, hv, fun h0 => hne (Subtype.ext h0)⟩

private lemma exists_smul_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) (hW : Module.finrank ℂ W = 1)
    {v : V} (hvW : v ∈ W) (hv0 : v ≠ 0) {w : V} (hwW : w ∈ W) :
    ∃ c : ℂ, w = c • v := by
  have hspan : Submodule.span ℂ ({⟨v, hvW⟩} : Set W) = ⊤ := by
    have : Module.Finite ℂ W := Module.finite_of_finrank_eq_succ hW
    apply Submodule.eq_top_of_finrank_eq
    rw [hW, finrank_span_singleton (show (⟨v, hvW⟩ : W) ≠ 0 from fun h => hv0 (congrArg Subtype.val h))]
  have hmem : (⟨w, hwW⟩ : W) ∈ Submodule.span ℂ ({⟨v, hvW⟩} : Set W) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

private lemma monomial_char_and_basis {G : Type*} [Group G] [Fintype G]
    (ρ : Representation ℂ G (Fin 2 → ℂ))
    (hirr : Nontrivial (Fin 2 → ℂ) ∧
      ∀ U : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (H : Subgroup G) (hH : H.index = 2)
    (W : Submodule ℂ (Fin 2 → ℂ)) (hW : Module.finrank ℂ W = 1)
    (hWstab : ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W) :
    ∃ (v₁ : Fin 2 → ℂ) (χ : H →* ℂ),
      v₁ ∈ W ∧ v₁ ≠ 0 ∧
      (∀ h : H, ρ h v₁ = χ h • v₁) ∧
      (∀ g : G, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁]) ∧
      (∃ h : H, χ h ≠ 1) := by
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  obtain ⟨v₁, hv₁W, hv₁0⟩ := exists_mem_ne_zero_of_finrank_eq_one W hW
  have hχex : ∀ h : H, ∃ c : ℂ, ρ h v₁ = c • v₁ := fun h =>
    exists_smul_of_finrank_eq_one W hW hv₁W hv₁0 (hWstab h h.2 v₁ hv₁W)
  let χfun : H → ℂ := fun h => Classical.choose (hχex h)
  have hχspec : ∀ h : H, ρ h v₁ = χfun h • v₁ := fun h => Classical.choose_spec (hχex h)
  let χ : H →* ℂ :=
    { toFun := χfun
      map_one' := by
        have h1 : χfun 1 • v₁ = (1 : ℂ) • v₁ := by
          rw [← hχspec 1, OneMemClass.coe_one, map_one, Module.End.one_apply, one_smul]
        exact smul_left_injective ℂ hv₁0 h1
      map_mul' := fun a b => by
        have h1 : χfun (a * b) • v₁ = (χfun a * χfun b) • v₁ := by
          rw [← hχspec (a * b), Subgroup.coe_mul, map_mul, Module.End.mul_apply,
            hχspec b, map_smul, hχspec a, smul_smul, mul_comm]
        exact smul_left_injective ℂ hv₁0 h1 }
  have hχ_act : ∀ h : H, ρ h v₁ = χ h • v₁ := hχspec
  have hli : ∀ g : G, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁] := by
    intro g hg
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₁ + c 1 • ρ g v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    by_cases hc1 : c 1 = 0
    · rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₁0
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    · exfalso
      have hgv₁W : ρ g v₁ ∈ W := by
        have heq : ρ g v₁ = (-(c 1)⁻¹ * c 0) • v₁ := by
          have : c 1 • ρ g v₁ = -(c 0 • v₁) := eq_neg_of_add_eq_zero_right hsum
          calc ρ g v₁ = (c 1)⁻¹ • (c 1 • ρ g v₁) := by rw [inv_smul_smul₀ hc1]
            _ = (c 1)⁻¹ • (-(c 0 • v₁)) := by rw [this]
            _ = (-(c 1)⁻¹ * c 0) • v₁ := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
        rw [heq]
        exact W.smul_mem _ hv₁W
      have hW_G : ∀ x : G, ∀ v ∈ W, ρ x v ∈ W := by
        intro x v hv
        obtain ⟨a, rfl⟩ := exists_smul_of_finrank_eq_one W hW hv₁W hv₁0 hv
        rw [map_smul]
        apply W.smul_mem
        by_cases hx : x ∈ H
        · exact hWstab x hx v₁ hv₁W
        · have hxg : x * g⁻¹ ∈ H := index_two_mul_inv_mem H hH hx hg
          have hx_eq : x = (x * g⁻¹) * g := by group
          rw [hx_eq, map_mul, Module.End.mul_apply]
          exact hWstab (x * g⁻¹) hxg (ρ g v₁) hgv₁W
      rcases hirr.2 W hW_G with hbot | htop
      · rw [hbot] at hW; simp at hW
      · rw [htop, finrank_top, Module.finrank_fin_fun] at hW; omega
  have hχ_ne : ∃ h : H, χ h ≠ 1 := by
    by_contra hall
    push Not at hall
    obtain ⟨g, hg⟩ := index_two_exists_not_mem H hH
    have hbasis_li := hli g hg
    have hspan : Submodule.span ℂ (Set.range ![v₁, ρ g v₁]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hbasis_li, Fintype.card_fin, Module.finrank_fin_fun]
    have hρH_id : ∀ h : H, ρ h = 1 := by
      intro h
      apply LinearMap.ext
      intro x
      have hx : x ∈ Submodule.span ℂ (Set.range ![v₁, ρ g v₁]) := by rw [hspan]; trivial
      refine Submodule.span_induction (p := fun u _ => ρ h u = (1 : Module.End ℂ (Fin 2 → ℂ)) u)
        ?_ ?_ ?_ ?_ hx
      · rintro u ⟨i, rfl⟩
        fin_cases i
        · simp [hχ_act h, hall h]
        · change ρ h (ρ g v₁) = (1 : Module.End ℂ (Fin 2 → ℂ)) (ρ g v₁)
          have hconj : g⁻¹ * (h : G) * g ∈ H := by
            simpa [mul_assoc] using hHnorm.conj_mem (h : G) h.2 g⁻¹
          have hstep : ρ h (ρ g v₁) = ρ g (ρ (g⁻¹ * (h : G) * g) v₁) := by
            change (ρ h * ρ g) v₁ = (ρ g * ρ (g⁻¹ * (h : G) * g)) v₁
            rw [← map_mul, ← map_mul]; congr 2; group
          rw [hstep, hχ_act ⟨g⁻¹ * (h : G) * g, hconj⟩, hall, one_smul]
          rfl
      · simp
      · intro u₁ u₂ _ _ hu₁ hu₂; simp [map_add, hu₁, hu₂]
      · intro a u _ hu; simp [map_smul, hu]
    -- Since g^2 ∈ H, ρ g (ρ g v₁) = v₁, so v₁ + ρ g v₁ or v₁ - ρ g v₁ is a nonzero eigenvector of ρ g
    have hg2 : ρ g (ρ g v₁) = v₁ := by
      have hsq : g ^ 2 ∈ H := index_two_sq_mem H hH hg
      have : ρ g (ρ g v₁) = ρ (g ^ 2) v₁ := by
        change (ρ g * ρ g) v₁ = ρ (g ^ 2) v₁; rw [← map_mul, sq]
      rw [this, hχ_act ⟨g ^ 2, hsq⟩, hall, one_smul]
    have hex_ev : ∃ (w : Fin 2 → ℂ) (μ : ℂ), w ≠ 0 ∧ ρ g w = μ • w := by
      by_cases hsum0 : v₁ + ρ g v₁ = 0
      · refine ⟨v₁, -1, hv₁0, ?_⟩
        have : ρ g v₁ = -v₁ := eq_neg_of_add_eq_zero_right hsum0
        simpa using this
      · refine ⟨v₁ + ρ g v₁, 1, hsum0, ?_⟩
        rw [map_add, hg2, add_comm, one_smul]
    obtain ⟨w, μ, hw0, hgw⟩ := hex_ev
    let L : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {w}
    have hL_G : ∀ x : G, ∀ v ∈ L, ρ x v ∈ L := by
      intro x v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [map_smul]
      apply L.smul_mem
      by_cases hx : x ∈ H
      · rw [hρH_id ⟨x, hx⟩, Module.End.one_apply]
        exact Submodule.subset_span (Set.mem_singleton w)
      · have hxg : x * g⁻¹ ∈ H := index_two_mul_inv_mem H hH hx hg
        have hx_eq : x = (x * g⁻¹) * g := by group
        rw [hx_eq, map_mul, Module.End.mul_apply, hgw, hρH_id ⟨x * g⁻¹, hxg⟩, Module.End.one_apply]
        exact L.smul_mem μ (Submodule.subset_span (Set.mem_singleton w))
    rcases hirr.2 L hL_G with hbot | htop
    · have : w ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) := hbot ▸ Submodule.subset_span (Set.mem_singleton w)
      exact hw0 ((Submodule.mem_bot ℂ).mp this)
    · have h1 : Module.finrank ℂ L = 1 := finrank_span_singleton hw0
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
  exact ⟨v₁, χ, hv₁W, hv₁0, hχ_act, hli, hχ_ne⟩

private lemma char_sum_subgroup {G : Type*} [Group G] [Fintype G]
    (I : Subgroup G) (φ : I →* ℂ) :
    (∑ τ : I, φ τ) = if (∀ τ : I, φ τ = 1) then (Fintype.card I : ℂ) else 0 := by
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    obtain ⟨τ₀, hτ₀⟩ := hall
    have hmul : φ τ₀ * ∑ τ : I, φ τ = ∑ τ : I, φ τ := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft τ₀) _ _ fun τ => ?_
      simp [map_mul]
    have hsub : (φ τ₀ - 1) * ∑ τ : I, φ τ = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hτ₀)

private lemma norm_char_eq_one {H : Type*} [Group H] [Fintype H] (χ : H →* ℂ) (h : H) :
    ‖χ h‖ = 1 := by
  have hpow : χ h ^ Fintype.card H = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hn : ‖χ h‖ ^ Fintype.card H = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hne0 : Fintype.card H ≠ 0 := Fintype.card_ne_zero
  have hnn : 0 ≤ ‖χ h‖ := norm_nonneg _
  rcases lt_trichotomy ‖χ h‖ 1 with hlt | heq | hgt
  · exact absurd hn (pow_lt_one₀ hnn hlt hne0).ne
  · exact heq
  · exact absurd hn (one_lt_pow₀ hgt hne0).ne'

private lemma linearMap_det_on_basis_two {v₁ v₂ : Fin 2 → ℂ}
    (hli : LinearIndependent ℂ ![v₁, v₂]) (T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (a b c d : ℂ) (h1 : T v₁ = a • v₁ + c • v₂) (h2 : T v₂ = b • v₁ + d • v₂) :
    LinearMap.det T = a * d - b * c := by
  have hspan : Submodule.span ℂ (Set.range ![v₁, v₂]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  let bas : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hb0 : bas 0 = v₁ := by simp [bas]
  have hb1 : bas 1 = v₂ := by simp [bas]
  rw [← LinearMap.det_toMatrix bas, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix bas bas T 0 0 = a := by
    rw [LinearMap.toMatrix_apply, hb0, h1, map_add, map_smul, map_smul, ← hb0, ← hb1,
      bas.repr_self, bas.repr_self]
    simp
  have h10 : LinearMap.toMatrix bas bas T 1 0 = c := by
    rw [LinearMap.toMatrix_apply, hb0, h1, map_add, map_smul, map_smul, ← hb0, ← hb1,
      bas.repr_self, bas.repr_self]
    simp
  have h01 : LinearMap.toMatrix bas bas T 0 1 = b := by
    rw [LinearMap.toMatrix_apply, hb1, h2, map_add, map_smul, map_smul, ← hb0, ← hb1,
      bas.repr_self, bas.repr_self]
    simp
  have h11 : LinearMap.toMatrix bas bas T 1 1 = d := by
    rw [LinearMap.toMatrix_apply, hb1, h2, map_add, map_smul, map_smul, ← hb0, ← hb1,
      bas.repr_self, bas.repr_self]
    simp
  rw [h00, h10, h01, h11]

private lemma localFactor_split_case {K M : Type} [Field K] [Field M] [NumberField K]
    [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (g₀ : M ≃ₐ[K] M) (hli : LinearIndependent ℂ ![v₁, ρ g₀ v₁])
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M)
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ, τ ∈ I ↔ IsInInertia τ Q)
    (hIH : I ≤ H) (hσH : σ ∈ H) (s : ℂ) :
    let hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
    let t : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
    localFactor ρ 𝔭 Q σ s =
      (if (∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1) then (1 - t * χ ⟨σ, hσH⟩)⁻¹ else 1) *
      (if (∀ τ : I, χ ⟨g₀⁻¹ * τ.1 * g₀, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) g₀⁻¹⟩ = 1)
        then (1 - t * χ ⟨g₀⁻¹ * σ * g₀, by simpa [mul_assoc] using hHnorm.conj_mem σ hσH g₀⁻¹⟩)⁻¹ else 1) := by
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  let t : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  let φ₁ : I →* ℂ :=
    { toFun := fun τ => χ ⟨τ.1, hIH τ.2⟩
      map_one' := by change χ 1 = 1; exact map_one χ
      map_mul' := fun a b => by
        change χ (⟨a.1, hIH a.2⟩ * ⟨b.1, hIH b.2⟩) = χ ⟨a.1, hIH a.2⟩ * χ ⟨b.1, hIH b.2⟩
        exact map_mul χ _ _ }
  let φ₂ : I →* ℂ :=
    { toFun := fun τ => χ ⟨g₀⁻¹ * τ.1 * g₀, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) g₀⁻¹⟩
      map_one' := by
        change χ _ = 1
        rw [← map_one χ]
        congr 1; apply Subtype.ext; simp
      map_mul' := fun a b => by
        change χ _ = χ _ * χ _
        rw [← map_mul χ]
        congr 1; apply Subtype.ext; simp [mul_assoc] }
  let c₁ : ℂ := if (∀ τ : I, φ₁ τ = 1) then 1 else 0
  let c₂ : ℂ := if (∀ τ : I, φ₂ τ = 1) then 1 else 0
  have hcard_ne : ((Finset.univ.filter fun τ : M ≃ₐ[K] M => IsInInertia τ Q).card : ℂ) ≠ 0 := by
    have h1mem : (1 : M ≃ₐ[K] M) ∈ Finset.univ.filter fun τ : M ≃ₐ[K] M => IsInInertia τ Q := by
      simp [← hI, I.one_mem]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, h1mem⟩).ne'
  have hcard_eq : (Finset.univ.filter fun τ : M ≃ₐ[K] M => IsInInertia τ Q).card = Fintype.card I := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
    simp [hI]
  have he_v₁ : inertiaProjection ρ Q v₁ = c₁ • v₁ := by
    unfold inertiaProjection
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : (∑ τ ∈ Finset.univ.filter (fun τ : M ≃ₐ[K] M => IsInInertia τ Q), ρ τ v₁) =
        (∑ τ : I, φ₁ τ) • v₁ := by
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun τ hτ => ⟨τ, (hI τ).mpr (Finset.mem_filter.mp hτ).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun τ _ => ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hI τ.1).mp τ.2⟩, rfl⟩)
        (fun τ hτ => hχ ⟨τ, hIH ((hI τ).mpr (Finset.mem_filter.mp hτ).2)⟩)
    rw [hsum, char_sum_subgroup I φ₁, hcard_eq]
    by_cases h1 : ∀ τ : I, φ₁ τ = 1
    · rw [if_pos h1, smul_smul, inv_mul_cancel₀ (by rw [← hcard_eq]; exact hcard_ne), one_smul]
      dsimp only [c₁]; rw [if_pos h1, one_smul]
    · rw [if_neg h1, zero_smul, smul_zero]
      dsimp only [c₁]; rw [if_neg h1, zero_smul]
  have he_v₂ : inertiaProjection ρ Q (ρ g₀ v₁) = c₂ • (ρ g₀ v₁) := by
    unfold inertiaProjection
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : (∑ τ ∈ Finset.univ.filter (fun τ : M ≃ₐ[K] M => IsInInertia τ Q), ρ τ (ρ g₀ v₁)) =
        (∑ τ : I, φ₂ τ) • (ρ g₀ v₁) := by
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun τ hτ => ⟨τ, (hI τ).mpr (Finset.mem_filter.mp hτ).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun τ _ => ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hI τ.1).mp τ.2⟩, rfl⟩)
        (fun τ hτ => ?_)
      have hτH : τ ∈ H := hIH ((hI τ).mpr (Finset.mem_filter.mp hτ).2)
      have hconj : g₀⁻¹ * τ * g₀ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem τ hτH g₀⁻¹
      have hstep : ρ τ (ρ g₀ v₁) = ρ g₀ (ρ (g₀⁻¹ * τ * g₀) v₁) := by
        change (ρ τ * ρ g₀) v₁ = (ρ g₀ * ρ (g₀⁻¹ * τ * g₀)) v₁
        rw [← map_mul, ← map_mul]; congr 2; group
      rw [hstep, hχ ⟨g₀⁻¹ * τ * g₀, hconj⟩, map_smul]; rfl
    rw [hsum, char_sum_subgroup I φ₂, hcard_eq]
    by_cases h2 : ∀ τ : I, φ₂ τ = 1
    · rw [if_pos h2, smul_smul, inv_mul_cancel₀ (by rw [← hcard_eq]; exact hcard_ne), one_smul]
      dsimp only [c₂]; rw [if_pos h2, one_smul]
    · rw [if_neg h2, zero_smul, smul_zero]
      dsimp only [c₂]; rw [if_neg h2, zero_smul]
  let d₁ : ℂ := c₁ * χ ⟨σ, hσH⟩
  let d₂ : ℂ := c₂ * χ ⟨g₀⁻¹ * σ * g₀, by simpa [mul_assoc] using hHnorm.conj_mem σ hσH g₀⁻¹⟩
  have hT1 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) v₁ = (1 - t * d₁) • v₁ + (0 : ℂ) • (ρ g₀ v₁) := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      he_v₁, map_smul, hχ ⟨σ, hσH⟩, zero_smul, add_zero, smul_smul, sub_smul, one_smul]
    rfl
  have hT2 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) (ρ g₀ v₁) =
      (0 : ℂ) • v₁ + (1 - t * d₂) • (ρ g₀ v₁) := by
    have hconj : g₀⁻¹ * σ * g₀ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem σ hσH g₀⁻¹
    have hstep : ρ σ (ρ g₀ v₁) = χ ⟨g₀⁻¹ * σ * g₀, hconj⟩ • (ρ g₀ v₁) := by
      have : ρ σ (ρ g₀ v₁) = ρ g₀ (ρ (g₀⁻¹ * σ * g₀) v₁) := by
        change (ρ σ * ρ g₀) v₁ = (ρ g₀ * ρ (g₀⁻¹ * σ * g₀)) v₁
        rw [← map_mul, ← map_mul]; congr 2; group
      rw [this, hχ ⟨g₀⁻¹ * σ * g₀, hconj⟩, map_smul]
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      he_v₂, map_smul, hstep, zero_smul, zero_add, smul_smul, sub_smul, one_smul]
    rfl
  unfold localFactor
  rw [linearMap_det_on_basis_two hli _ (1 - t * d₁) 0 0 (1 - t * d₂) hT1 hT2]
  simp only [mul_zero, sub_zero, mul_inv]
  dsimp only [d₁, d₂, c₁, c₂]
  by_cases h1 : ∀ τ : I, φ₁ τ = 1 <;> by_cases h2 : ∀ τ : I, φ₂ τ = 1
  · have h1' : ∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1 := h1
    have h2' : ∀ τ : I, χ ⟨g₀⁻¹ * τ.1 * g₀, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) g₀⁻¹⟩ = 1 := h2
    rw [if_pos h1, if_pos h2, if_pos h1', if_pos h2']; simp [t]
  · have h1' : ∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1 := h1
    have h2' : ¬ ∀ τ : I, χ ⟨g₀⁻¹ * τ.1 * g₀, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) g₀⁻¹⟩ = 1 := h2
    rw [if_pos h1, if_neg h2, if_pos h1', if_neg h2']; simp [t]
  · have h1' : ¬ ∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1 := h1
    have h2' : ∀ τ : I, χ ⟨g₀⁻¹ * τ.1 * g₀, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) g₀⁻¹⟩ = 1 := h2
    rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']; simp [t]
  · have h1' : ¬ ∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1 := h1
    have h2' : ¬ ∀ τ : I, χ ⟨g₀⁻¹ * τ.1 * g₀, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) g₀⁻¹⟩ = 1 := h2
    rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']; simp [t]

private lemma localFactor_inert_case {K M : Type} [Field K] [Field M] [NumberField K]
    [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M)
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ, τ ∈ I ↔ IsInInertia τ Q)
    (hIH : I ≤ H) (hσnH : σ ∉ H) (hσnormI : ∀ τ ∈ I, σ⁻¹ * τ * σ ∈ I)
    (hσ2H : σ ^ 2 ∈ H) (s : ℂ) :
    let t : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
    localFactor ρ 𝔭 Q σ s =
      if (∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1) then (1 - t ^ 2 * χ ⟨σ ^ 2, hσ2H⟩)⁻¹ else 1 := by
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  let t : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  have hli : LinearIndependent ℂ ![v₁, ρ σ v₁] := hli_all σ hσnH
  let φ₁ : I →* ℂ :=
    { toFun := fun τ => χ ⟨τ.1, hIH τ.2⟩
      map_one' := by change χ 1 = 1; exact map_one χ
      map_mul' := fun a b => by
        change χ (⟨a.1, hIH a.2⟩ * ⟨b.1, hIH b.2⟩) = χ ⟨a.1, hIH a.2⟩ * χ ⟨b.1, hIH b.2⟩
        exact map_mul χ _ _ }
  let φ₂ : I →* ℂ :=
    { toFun := fun τ => χ ⟨σ⁻¹ * τ.1 * σ, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) σ⁻¹⟩
      map_one' := by
        change χ _ = 1
        rw [← map_one χ]
        congr 1; apply Subtype.ext; simp
      map_mul' := fun a b => by
        change χ _ = χ _ * χ _
        rw [← map_mul χ]
        congr 1; apply Subtype.ext; simp [mul_assoc] }
  have hφ_iff : (∀ τ : I, φ₁ τ = 1) ↔ (∀ τ : I, φ₂ τ = 1) := by
    constructor
    · intro h τ
      exact h ⟨σ⁻¹ * τ.1 * σ, hσnormI τ.1 τ.2⟩
    · intro h τ
      have hmem : σ * τ.1 * σ⁻¹ ∈ I := by
        have hpow : ∀ n : ℕ, σ⁻¹ ^ n * τ.1 * σ ^ n ∈ I := by
          intro n
          induction n with
          | zero => simp [τ.2]
          | succ n ih =>
            have : σ⁻¹ ^ (n + 1) * τ.1 * σ ^ (n + 1) = σ⁻¹ * (σ⁻¹ ^ n * τ.1 * σ ^ n) * σ := by
              rw [pow_succ', pow_succ]; group
            rw [this]
            exact hσnormI _ ih
        have hord := hpow (orderOf σ - 1)
        have hpos : 0 < orderOf σ := orderOf_pos σ
        have hinv : σ⁻¹ ^ (orderOf σ - 1) = σ := by
          rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        have hpow1 : σ ^ (orderOf σ - 1) = σ⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rwa [hinv, hpow1] at hord
      have h1 := h ⟨σ * τ.1 * σ⁻¹, hmem⟩
      have heq : (⟨σ⁻¹ * (σ * τ.1 * σ⁻¹) * σ, by
          simpa [mul_assoc] using hHnorm.conj_mem (σ * τ.1 * σ⁻¹) (hIH hmem) σ⁻¹⟩ : H) = ⟨τ.1, hIH τ.2⟩ :=
        Subtype.ext (by group)
      change χ _ = 1 at h1
      rwa [heq] at h1
  have hcard_ne : ((Finset.univ.filter fun τ : M ≃ₐ[K] M => IsInInertia τ Q).card : ℂ) ≠ 0 := by
    have h1mem : (1 : M ≃ₐ[K] M) ∈ Finset.univ.filter fun τ : M ≃ₐ[K] M => IsInInertia τ Q := by
      simp [← hI, I.one_mem]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, h1mem⟩).ne'
  have hcard_eq : (Finset.univ.filter fun τ : M ≃ₐ[K] M => IsInInertia τ Q).card = Fintype.card I := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
    simp [hI]
  let c : ℂ := if (∀ τ : I, φ₁ τ = 1) then 1 else 0
  have he_v₁ : inertiaProjection ρ Q v₁ = c • v₁ := by
    unfold inertiaProjection
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : (∑ τ ∈ Finset.univ.filter (fun τ : M ≃ₐ[K] M => IsInInertia τ Q), ρ τ v₁) =
        (∑ τ : I, φ₁ τ) • v₁ := by
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun τ hτ => ⟨τ, (hI τ).mpr (Finset.mem_filter.mp hτ).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun τ _ => ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hI τ.1).mp τ.2⟩, rfl⟩)
        (fun τ hτ => hχ ⟨τ, hIH ((hI τ).mpr (Finset.mem_filter.mp hτ).2)⟩)
    rw [hsum, char_sum_subgroup I φ₁, hcard_eq]
    by_cases h1 : ∀ τ : I, φ₁ τ = 1
    · rw [if_pos h1, smul_smul, inv_mul_cancel₀ (by rw [← hcard_eq]; exact hcard_ne), one_smul]
      dsimp only [c]; rw [if_pos h1, one_smul]
    · rw [if_neg h1, zero_smul, smul_zero]
      dsimp only [c]; rw [if_neg h1, zero_smul]
  have he_v₂ : inertiaProjection ρ Q (ρ σ v₁) = c • (ρ σ v₁) := by
    unfold inertiaProjection
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : (∑ τ ∈ Finset.univ.filter (fun τ : M ≃ₐ[K] M => IsInInertia τ Q), ρ τ (ρ σ v₁)) =
        (∑ τ : I, φ₂ τ) • (ρ σ v₁) := by
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun τ hτ => ⟨τ, (hI τ).mpr (Finset.mem_filter.mp hτ).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun τ _ => ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hI τ.1).mp τ.2⟩, rfl⟩)
        (fun τ hτ => ?_)
      have hτH : τ ∈ H := hIH ((hI τ).mpr (Finset.mem_filter.mp hτ).2)
      have hconj : σ⁻¹ * τ * σ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem τ hτH σ⁻¹
      have hstep : ρ τ (ρ σ v₁) = ρ σ (ρ (σ⁻¹ * τ * σ) v₁) := by
        change (ρ τ * ρ σ) v₁ = (ρ σ * ρ (σ⁻¹ * τ * σ)) v₁
        rw [← map_mul, ← map_mul]; congr 2; group
      rw [hstep, hχ ⟨σ⁻¹ * τ * σ, hconj⟩, map_smul]; rfl
    rw [hsum, char_sum_subgroup I φ₂, hcard_eq]
    by_cases h1 : ∀ τ : I, φ₁ τ = 1
    · rw [if_pos (hφ_iff.mp h1), smul_smul, inv_mul_cancel₀ (by rw [← hcard_eq]; exact hcard_ne), one_smul]
      dsimp only [c]; rw [if_pos h1, one_smul]
    · rw [if_neg (mt hφ_iff.mpr h1), zero_smul, smul_zero]
      dsimp only [c]; rw [if_neg h1, zero_smul]
  have hT1 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) v₁ =
      (1 : ℂ) • v₁ + (-(t * c)) • (ρ σ v₁) := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      he_v₁, map_smul, one_smul, smul_smul, neg_smul]
    abel
  have hT2 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) (ρ σ v₁) =
      (-(t * c * χ ⟨σ ^ 2, hσ2H⟩)) • v₁ + (1 : ℂ) • (ρ σ v₁) := by
    have hσ2_act : ρ σ (ρ σ v₁) = χ ⟨σ ^ 2, hσ2H⟩ • v₁ := by
      have : ρ σ (ρ σ v₁) = ρ (σ ^ 2) v₁ := by
        change (ρ σ * ρ σ) v₁ = ρ (σ ^ 2) v₁; rw [← map_mul, sq]
      rw [this]
      exact hχ ⟨σ ^ 2, hσ2H⟩
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      he_v₂, map_smul, hσ2_act, one_smul, smul_smul, neg_smul]
    have hsc : t * (c * χ ⟨σ ^ 2, hσ2H⟩) = t * c * χ ⟨σ ^ 2, hσ2H⟩ := by ring
    rw [hsc]
    abel
  unfold localFactor
  rw [linearMap_det_on_basis_two hli _ 1 (-(t * c * χ ⟨σ ^ 2, hσ2H⟩)) (-(t * c)) 1 hT1 hT2]
  dsimp only [c]
  by_cases h1 : ∀ τ : I, φ₁ τ = 1
  · have h1' : ∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1 := h1
    rw [if_pos h1, if_pos h1']; congr 1; dsimp only [t]; ring
  · have h1' : ¬ ∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1 := h1
    rw [if_neg h1, if_neg h1']; norm_num

private lemma localFactor_ramified_case {K M : Type} [Field K] [Field M] [NumberField K]
    [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M)
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ, τ ∈ I ↔ IsInInertia τ Q)
    (τ₀ : M ≃ₐ[K] M) (hτ₀I : τ₀ ∈ I) (hτ₀nH : τ₀ ∉ H)
    (hσnormI : ∀ τ ∈ I, σ⁻¹ * τ * σ ∈ I)
    (σH : M ≃ₐ[K] M) (hσH_mem : σH ∈ H) (hσH_eq : σH = σ ∨ σH = σ * τ₀) (s : ℂ) :
    let t : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
    localFactor ρ 𝔭 Q σ s =
      if (∀ τ : I, (hτH : τ.1 ∈ H) → χ ⟨τ.1, hτH⟩ = 1)
      then (1 - t * χ ⟨σH, hσH_mem⟩)⁻¹ else 1 := by
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  let t : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  have hli : LinearIndependent ℂ ![v₁, ρ τ₀ v₁] := hli_all τ₀ hτ₀nH
  let IH : Subgroup (M ≃ₐ[K] M) := I ⊓ H
  have hIH_I : ∀ τ : IH, τ.1 ∈ I := fun τ => τ.2.1
  have hIH_H : ∀ τ : IH, τ.1 ∈ H := fun τ => τ.2.2
  have hτ₀2H : τ₀ ^ 2 ∈ H := index_two_sq_mem H hH hτ₀nH
  have hτ₀2IH : τ₀ ^ 2 ∈ IH := ⟨I.pow_mem hτ₀I 2, hτ₀2H⟩
  let S_I : Finset (M ≃ₐ[K] M) := Finset.univ.filter fun τ : M ≃ₐ[K] M => IsInInertia τ Q
  have hS_I_mem : ∀ τ, τ ∈ S_I ↔ τ ∈ I := fun τ => by simp [S_I, hI]
  have hsplit_sum : ∀ f : (M ≃ₐ[K] M) → (Fin 2 → ℂ),
      ∑ τ ∈ S_I, f τ = (∑ τ : IH, f τ.1) + (∑ τ : IH, f (τ₀ * τ.1)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not S_I (fun τ => τ ∈ H)]
    congr 1
    · refine Finset.sum_bij (fun τ hτ => ⟨τ, ⟨(hS_I_mem τ).mp (Finset.mem_filter.mp hτ).1,
        (Finset.mem_filter.mp hτ).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun τ _ => ⟨τ.1, Finset.mem_filter.mpr ⟨(hS_I_mem τ.1).mpr (hIH_I τ), hIH_H τ⟩, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.sum_bij (fun τ hτ => ⟨τ₀⁻¹ * τ, ⟨I.mul_mem (I.inv_mem hτ₀I)
        ((hS_I_mem τ).mp (Finset.mem_filter.mp hτ).1),
        index_two_inv_mul_mem H hH hτ₀nH (Finset.mem_filter.mp hτ).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => mul_left_cancel (congrArg Subtype.val h))
        (fun τ _ => ⟨τ₀ * τ.1, Finset.mem_filter.mpr ⟨(hS_I_mem _).mpr (I.mul_mem hτ₀I (hIH_I τ)),
          fun hmem => hτ₀nH (by simpa [mul_assoc] using H.mul_mem hmem (H.inv_mem (hIH_H τ)))⟩,
          by ext; group⟩)
        (fun τ _ => by simp)
  have hcard_S : S_I.card = 2 * Fintype.card IH := by
    have h1 := hsplit_sum (fun _ => ![1, 0])
    have h2 := congrArg (fun v : Fin 2 → ℂ => v 0) h1
    simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply,
      Matrix.cons_val_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at h2
    have h3 : (S_I.card : ℂ) = ((2 * Fintype.card IH : ℕ) : ℂ) := by
      push_cast; rw [h2]; ring
    exact Nat.cast_injective h3
  have hcard_IH_ne : (Fintype.card IH : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let φ₁ : IH →* ℂ :=
    { toFun := fun τ => χ ⟨τ.1, hIH_H τ⟩
      map_one' := by change χ 1 = 1; exact map_one χ
      map_mul' := fun a b => by
        change χ (⟨a.1, hIH_H a⟩ * ⟨b.1, hIH_H b⟩) = χ ⟨a.1, hIH_H a⟩ * χ ⟨b.1, hIH_H b⟩
        exact map_mul χ _ _ }
  let φ₂ : IH →* ℂ :=
    { toFun := fun τ => χ ⟨τ₀⁻¹ * τ.1 * τ₀, by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH_H τ) τ₀⁻¹⟩
      map_one' := by
        change χ _ = 1
        rw [← map_one χ]
        congr 1; apply Subtype.ext; simp
      map_mul' := fun a b => by
        change χ _ = χ _ * χ _
        rw [← map_mul χ]
        congr 1; apply Subtype.ext; simp [mul_assoc] }
  have hφ_iff : (∀ τ : IH, φ₁ τ = 1) ↔ (∀ τ : IH, φ₂ τ = 1) := by
    constructor
    · intro h τ
      exact h ⟨τ₀⁻¹ * τ.1 * τ₀, ⟨I.mul_mem (I.mul_mem (I.inv_mem hτ₀I) (hIH_I τ)) hτ₀I,
        by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH_H τ) τ₀⁻¹⟩⟩
    · intro h τ
      have hmem : τ₀ * τ.1 * τ₀⁻¹ ∈ IH :=
        ⟨I.mul_mem (I.mul_mem hτ₀I (hIH_I τ)) (I.inv_mem hτ₀I), hHnorm.conj_mem τ.1 (hIH_H τ) τ₀⟩
      have h1 := h ⟨τ₀ * τ.1 * τ₀⁻¹, hmem⟩
      have heq : (⟨τ₀⁻¹ * (τ₀ * τ.1 * τ₀⁻¹) * τ₀, by
          simpa [mul_assoc] using hHnorm.conj_mem (τ₀ * τ.1 * τ₀⁻¹) (hIH_H ⟨_, hmem⟩) τ₀⁻¹⟩ : H) = ⟨τ.1, hIH_H τ⟩ :=
        Subtype.ext (by group)
      change χ _ = 1 at h1
      rwa [heq] at h1
  have hcond_iff : (∀ τ : I, (hτH : τ.1 ∈ H) → χ ⟨τ.1, hτH⟩ = 1) ↔ (∀ τ : IH, φ₁ τ = 1) := by
    constructor
    · intro h τ; exact h ⟨τ.1, hIH_I τ⟩ (hIH_H τ)
    · intro h τ hτH; exact h ⟨τ.1, ⟨τ.2, hτH⟩⟩
  by_cases hall : ∀ τ : IH, φ₁ τ = 1
  · have hall₂ : ∀ τ : IH, φ₂ τ = 1 := hφ_iff.mp hall
    have hχ_τ₀2 : χ ⟨τ₀ ^ 2, hτ₀2H⟩ = 1 := hall ⟨τ₀ ^ 2, hτ₀2IH⟩
    have hinv_half : ((2 * Fintype.card IH : ℕ) : ℂ)⁻¹ * (Fintype.card IH : ℂ) = (2 : ℂ)⁻¹ := by
      push_cast; field_simp [hcard_IH_ne]
    have he_v₁ : inertiaProjection ρ Q v₁ = ((2 : ℂ)⁻¹) • (v₁ + ρ τ₀ v₁) := by
      unfold inertiaProjection
      simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      change ((S_I.card : ℂ)⁻¹) • ∑ τ ∈ S_I, ρ τ v₁ = _
      rw [hsplit_sum, hcard_S]
      have hs1 : (∑ τ : IH, ρ τ.1 v₁) = (Fintype.card IH : ℂ) • v₁ := by
        have : ∀ τ : IH, ρ τ.1 v₁ = v₁ := fun τ => by
          rw [hχ ⟨τ.1, hIH_H τ⟩]
          have h1 : χ ⟨τ.1, hIH_H τ⟩ = 1 := hall τ
          rw [h1, one_smul]
        simp only [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      have hs2 : (∑ τ : IH, ρ (τ₀ * τ.1) v₁) = (Fintype.card IH : ℂ) • (ρ τ₀ v₁) := by
        have : ∀ τ : IH, ρ (τ₀ * τ.1) v₁ = ρ τ₀ v₁ := fun τ => by
          rw [map_mul, Module.End.mul_apply, hχ ⟨τ.1, hIH_H τ⟩]
          have h1 : χ ⟨τ.1, hIH_H τ⟩ = 1 := hall τ
          rw [h1, one_smul]
        simp only [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      rw [hs1, hs2, ← smul_add, smul_smul, hinv_half]
    have he_v₂ : inertiaProjection ρ Q (ρ τ₀ v₁) = ((2 : ℂ)⁻¹) • (v₁ + ρ τ₀ v₁) := by
      unfold inertiaProjection
      simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      change ((S_I.card : ℂ)⁻¹) • ∑ τ ∈ S_I, ρ τ (ρ τ₀ v₁) = _
      rw [hsplit_sum, hcard_S]
      have hs1 : (∑ τ : IH, ρ τ.1 (ρ τ₀ v₁)) = (Fintype.card IH : ℂ) • (ρ τ₀ v₁) := by
        have : ∀ τ : IH, ρ τ.1 (ρ τ₀ v₁) = ρ τ₀ v₁ := fun τ => by
          have hconj : τ₀⁻¹ * τ.1 * τ₀ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH_H τ) τ₀⁻¹
          have hstep : ρ τ.1 (ρ τ₀ v₁) = ρ τ₀ (ρ (τ₀⁻¹ * τ.1 * τ₀) v₁) := by
            change (ρ τ.1 * ρ τ₀) v₁ = (ρ τ₀ * ρ (τ₀⁻¹ * τ.1 * τ₀)) v₁
            rw [← map_mul, ← map_mul]; congr 2; group
          rw [hstep, hχ ⟨τ₀⁻¹ * τ.1 * τ₀, hconj⟩]
          have h1 : χ ⟨τ₀⁻¹ * τ.1 * τ₀, hconj⟩ = 1 := hall₂ τ
          rw [h1, one_smul]
        simp only [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      have hs2 : (∑ τ : IH, ρ (τ₀ * τ.1) (ρ τ₀ v₁)) = (Fintype.card IH : ℂ) • v₁ := by
        have : ∀ τ : IH, ρ (τ₀ * τ.1) (ρ τ₀ v₁) = v₁ := fun τ => by
          have hconj : τ₀⁻¹ * τ.1 * τ₀ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH_H τ) τ₀⁻¹
          have hstep : ρ (τ₀ * τ.1) (ρ τ₀ v₁) = ρ (τ₀ ^ 2) (ρ (τ₀⁻¹ * τ.1 * τ₀) v₁) := by
            change (ρ (τ₀ * τ.1) * ρ τ₀) v₁ = (ρ (τ₀ ^ 2) * ρ (τ₀⁻¹ * τ.1 * τ₀)) v₁
            rw [← map_mul, ← map_mul]; congr 2; rw [sq]; group
          rw [hstep, hχ ⟨τ₀⁻¹ * τ.1 * τ₀, hconj⟩]
          have h1 : χ ⟨τ₀⁻¹ * τ.1 * τ₀, hconj⟩ = 1 := hall₂ τ
          rw [h1, one_smul, hχ ⟨τ₀ ^ 2, hτ₀2H⟩, hχ_τ₀2, one_smul]
        simp only [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      rw [hs1, hs2, add_comm, ← smul_add, smul_smul, hinv_half]
    have hτ₀_fix : ρ τ₀ (v₁ + ρ τ₀ v₁) = v₁ + ρ τ₀ v₁ := by
      rw [map_add]
      have h2 : ρ τ₀ (ρ τ₀ v₁) = v₁ := by
        have : ρ τ₀ (ρ τ₀ v₁) = ρ (τ₀ ^ 2) v₁ := by
          change (ρ τ₀ * ρ τ₀) v₁ = ρ (τ₀ ^ 2) v₁; rw [← map_mul, sq]
        rw [this, hχ ⟨τ₀ ^ 2, hτ₀2H⟩, hχ_τ₀2, one_smul]
      rw [h2, add_comm]
    have hσ_eq_σH : ρ σ (v₁ + ρ τ₀ v₁) = ρ σH (v₁ + ρ τ₀ v₁) := by
      rcases hσH_eq with rfl | rfl
      · rfl
      · rw [map_mul, Module.End.mul_apply, hτ₀_fix]
    have hσH_norm_τ₀ : σH⁻¹ * τ₀ * σH ∈ I := by
      rcases hσH_eq with rfl | rfl
      · exact hσnormI τ₀ hτ₀I
      · have : (σ * τ₀)⁻¹ * τ₀ * (σ * τ₀) = τ₀⁻¹ * (σ⁻¹ * τ₀ * σ) * τ₀ := by group
        rw [this]
        exact I.mul_mem (I.mul_mem (I.inv_mem hτ₀I) (hσnormI τ₀ hτ₀I)) hτ₀I
    have hcomm_mem : σH⁻¹ * (τ₀⁻¹ * σH * τ₀) ∈ IH := by
      constructor
      · have : σH⁻¹ * (τ₀⁻¹ * σH * τ₀) = (σH⁻¹ * τ₀ * σH)⁻¹ * τ₀ := by group
        rw [this]
        exact I.mul_mem (I.inv_mem hσH_norm_τ₀) hτ₀I
      · exact H.mul_mem (H.inv_mem hσH_mem) (by simpa [mul_assoc] using hHnorm.conj_mem σH hσH_mem τ₀⁻¹)
    have hχ_conj_σH : χ ⟨τ₀⁻¹ * σH * τ₀, by simpa [mul_assoc] using hHnorm.conj_mem σH hσH_mem τ₀⁻¹⟩ =
        χ ⟨σH, hσH_mem⟩ := by
      have h1 : χ ⟨σH⁻¹ * (τ₀⁻¹ * σH * τ₀), hcomm_mem.2⟩ = 1 := hall ⟨_, hcomm_mem⟩
      have hmul : χ ⟨σH, hσH_mem⟩ * χ ⟨σH⁻¹ * (τ₀⁻¹ * σH * τ₀), hcomm_mem.2⟩ =
          χ ⟨τ₀⁻¹ * σH * τ₀, by simpa [mul_assoc] using hHnorm.conj_mem σH hσH_mem τ₀⁻¹⟩ := by
        rw [← map_mul]; congr 1; apply Subtype.ext; simp [mul_assoc]
      rw [h1, mul_one] at hmul
      exact hmul.symm
    have hσ_act : ρ σ (v₁ + ρ τ₀ v₁) = χ ⟨σH, hσH_mem⟩ • (v₁ + ρ τ₀ v₁) := by
      rw [hσ_eq_σH, map_add, hχ ⟨σH, hσH_mem⟩]
      have h2 : ρ σH (ρ τ₀ v₁) = χ ⟨σH, hσH_mem⟩ • (ρ τ₀ v₁) := by
        have hconj : τ₀⁻¹ * σH * τ₀ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem σH hσH_mem τ₀⁻¹
        have hstep : ρ σH (ρ τ₀ v₁) = ρ τ₀ (ρ (τ₀⁻¹ * σH * τ₀) v₁) := by
          change (ρ σH * ρ τ₀) v₁ = (ρ τ₀ * ρ (τ₀⁻¹ * σH * τ₀)) v₁
          rw [← map_mul, ← map_mul]; congr 2; group
        rw [hstep, hχ ⟨τ₀⁻¹ * σH * τ₀, hconj⟩, hχ_conj_σH, map_smul]
      rw [h2, smul_add]
    let u : ℂ := t * ((2 : ℂ)⁻¹ * χ ⟨σH, hσH_mem⟩)
    have hT1 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) v₁ =
        (1 - u) • v₁ + (-u) • (ρ τ₀ v₁) := by
      simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        he_v₁, map_smul, hσ_act]
      dsimp only [u]
      module
    have hT2 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) (ρ τ₀ v₁) =
        (-u) • v₁ + (1 - u) • (ρ τ₀ v₁) := by
      simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        he_v₂, map_smul, hσ_act]
      dsimp only [u]
      module
    unfold localFactor
    rw [linearMap_det_on_basis_two hli _ (1 - u) (-u) (-u) (1 - u) hT1 hT2]
    dsimp only
    rw [if_pos (hcond_iff.mpr hall)]
    congr 1; dsimp only [u]; ring
  · have hnall₂ : ¬ ∀ τ : IH, φ₂ τ = 1 := mt hφ_iff.mpr hall
    have he_v₁ : inertiaProjection ρ Q v₁ = 0 := by
      unfold inertiaProjection
      simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      change ((S_I.card : ℂ)⁻¹) • ∑ τ ∈ S_I, ρ τ v₁ = 0
      rw [hsplit_sum]
      have hs1 : (∑ τ : IH, ρ τ.1 v₁) = 0 := by
        have : (∑ τ : IH, ρ τ.1 v₁) = (∑ τ : IH, φ₁ τ) • v₁ := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun τ _ => hχ ⟨τ.1, hIH_H τ⟩
        rw [this, char_sum_subgroup IH φ₁, if_neg hall, zero_smul]
      have hs2 : (∑ τ : IH, ρ (τ₀ * τ.1) v₁) = 0 := by
        have : (∑ τ : IH, ρ (τ₀ * τ.1) v₁) = (∑ τ : IH, φ₁ τ) • (ρ τ₀ v₁) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [map_mul, Module.End.mul_apply, hχ ⟨τ.1, hIH_H τ⟩, map_smul]; rfl
        rw [this, char_sum_subgroup IH φ₁, if_neg hall, zero_smul]
      rw [hs1, hs2, add_zero, smul_zero]
    have he_v₂ : inertiaProjection ρ Q (ρ τ₀ v₁) = 0 := by
      unfold inertiaProjection
      simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      change ((S_I.card : ℂ)⁻¹) • ∑ τ ∈ S_I, ρ τ (ρ τ₀ v₁) = 0
      rw [hsplit_sum]
      have hs1 : (∑ τ : IH, ρ τ.1 (ρ τ₀ v₁)) = 0 := by
        have : (∑ τ : IH, ρ τ.1 (ρ τ₀ v₁)) = (∑ τ : IH, φ₂ τ) • (ρ τ₀ v₁) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hconj : τ₀⁻¹ * τ.1 * τ₀ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH_H τ) τ₀⁻¹
          have hstep : ρ τ.1 (ρ τ₀ v₁) = ρ τ₀ (ρ (τ₀⁻¹ * τ.1 * τ₀) v₁) := by
            change (ρ τ.1 * ρ τ₀) v₁ = (ρ τ₀ * ρ (τ₀⁻¹ * τ.1 * τ₀)) v₁
            rw [← map_mul, ← map_mul]; congr 2; group
          rw [hstep, hχ ⟨τ₀⁻¹ * τ.1 * τ₀, hconj⟩, map_smul]; rfl
        rw [this, char_sum_subgroup IH φ₂, if_neg hnall₂, zero_smul]
      have hs2 : (∑ τ : IH, ρ (τ₀ * τ.1) (ρ τ₀ v₁)) = 0 := by
        have : (∑ τ : IH, ρ (τ₀ * τ.1) (ρ τ₀ v₁)) = (χ ⟨τ₀ ^ 2, hτ₀2H⟩ * ∑ τ : IH, φ₂ τ) • v₁ := by
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hconj : τ₀⁻¹ * τ.1 * τ₀ ∈ H := by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH_H τ) τ₀⁻¹
          have hstep : ρ (τ₀ * τ.1) (ρ τ₀ v₁) = ρ (τ₀ ^ 2) (ρ (τ₀⁻¹ * τ.1 * τ₀) v₁) := by
            change (ρ (τ₀ * τ.1) * ρ τ₀) v₁ = (ρ (τ₀ ^ 2) * ρ (τ₀⁻¹ * τ.1 * τ₀)) v₁
            rw [← map_mul, ← map_mul]; congr 2; rw [sq]; group
          rw [hstep, hχ ⟨τ₀⁻¹ * τ.1 * τ₀, hconj⟩, map_smul, hχ ⟨τ₀ ^ 2, hτ₀2H⟩, smul_smul, mul_comm]; rfl
        rw [this, char_sum_subgroup IH φ₂, if_neg hnall₂, mul_zero, zero_smul]
      rw [hs1, hs2, add_zero, smul_zero]
    have hT1 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) v₁ = (1 : ℂ) • v₁ + (0 : ℂ) • (ρ τ₀ v₁) := by
      simp [he_v₁]
    have hT2 : (1 - t • (ρ σ ∘ₗ inertiaProjection ρ Q)) (ρ τ₀ v₁) = (0 : ℂ) • v₁ + (1 : ℂ) • (ρ τ₀ v₁) := by
      simp [he_v₂]
    unfold localFactor
    rw [linearMap_det_on_basis_two hli _ 1 0 0 1 hT1 hT2]
    dsimp only
    rw [if_neg (mt hcond_iff.mp hall)]
    simp

-- ### Part 2: Galois Ring-of-Integers, Inertia Lifting & Abelian Euler Factors

private lemma isInInertia_iff_quot_eq {K M : Type} [Field K] [Field M] [NumberField K]
    [NumberField M] [Algebra K M] (τ : M ≃ₐ[K] M) (q : Ideal (𝓞 M)) :
    IsInInertia τ q ↔ ∀ x : 𝓞 M, τ • x - x ∈ q := by
  constructor
  · intro h x
    obtain ⟨y, hy, hyeq⟩ := h x
    have : y = τ • x - x := by
      apply Subtype.ext
      change (y : M) = τ (x : M) - (x : M)
      exact hyeq
    rwa [← this]
  · intro h x
    refine ⟨τ • x - x, h x, ?_⟩
    change (algebraMap (𝓞 M) M) (τ • x - x) = τ (algebraMap (𝓞 M) M x) - algebraMap (𝓞 M) M x
    rw [map_sub]; rfl

private lemma isFrobeniusAt_iff_quot_eq {K M : Type} [Field K] [Field M] [NumberField K]
    [NumberField M] [Algebra K M] (σ : M ≃ₐ[K] M) (q : Ideal (𝓞 M)) (N : ℕ) :
    IsFrobeniusAt σ q N ↔ ∀ x : 𝓞 M, σ • x - x ^ N ∈ q := by
  constructor
  · intro h x
    obtain ⟨y, hy, hyeq⟩ := h x
    have : y = σ • x - x ^ N := by
      apply Subtype.ext
      change (y : M) = σ (x : M) - (x : M) ^ N
      exact hyeq
    rwa [← this]
  · intro h x
    refine ⟨σ • x - x ^ N, h x, ?_⟩
    change (algebraMap (𝓞 M) M) (σ • x - x ^ N) =
      σ (algebraMap (𝓞 M) M x) - (algebraMap (𝓞 M) M x) ^ N
    rw [map_sub, map_pow]; rfl

private lemma inertia_subgroup {K M : Type} [Field K] [Field M] [NumberField K]
    [NumberField M] [Algebra K M] [FiniteDimensional K M]
    (q : Ideal (𝓞 M)) :
    ∃ I : Subgroup (M ≃ₐ[K] M), ∀ τ : M ≃ₐ[K] M, τ ∈ I ↔ IsInInertia τ q := by
  let I : Subgroup (M ≃ₐ[K] M) :=
    { carrier := {τ | IsInInertia τ q}
      one_mem' := by
        change IsInInertia 1 q
        rw [isInInertia_iff_quot_eq]
        intro x; simp
      mul_mem' := by
        intro a b ha hb
        change IsInInertia (a * b) q
        change IsInInertia a q at ha
        change IsInInertia b q at hb
        rw [isInInertia_iff_quot_eq] at ha hb ⊢
        intro x
        have hstab : ∀ y ∈ q, a • y ∈ q := by
          intro y hy
          have h1 := ha y
          have : a • y = (a • y - y) + y := by ring
          rw [this]
          exact q.add_mem h1 hy
        have h1 : a • (b • x - x) ∈ q := hstab _ (hb x)
        rw [smul_sub, ← mul_smul] at h1
        have h2 := ha x
        have : (a * b) • x - x = ((a * b) • x - a • x) + (a • x - x) := by ring
        rw [this]
        exact q.add_mem h1 h2
      inv_mem' := by
        intro a ha
        change IsInInertia a⁻¹ q
        change IsInInertia a q at ha
        rw [isInInertia_iff_quot_eq] at ha ⊢
        intro x
        have hpow : ∀ n : ℕ, ∀ y : 𝓞 M, a ^ n • y - y ∈ q := by
          intro n
          induction n with
          | zero => intro y; simp
          | succ n ih =>
            intro y
            have h1 := ih (a • y)
            have h2 := ha y
            have : a ^ (n + 1) • y - y = (a ^ n • (a • y) - a • y) + (a • y - y) := by
              rw [pow_succ, mul_smul]; ring
            rw [this]
            exact q.add_mem h1 h2
        have hpos : 0 < orderOf a := orderOf_pos a
        have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
          rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rw [hinv]
        exact hpow (orderOf a - 1) x }
  exact ⟨I, fun _ => Iff.rfl⟩

private lemma isFrobeniusAt_stabilizes {K M : Type} [Field K] [Field M] [NumberField K]
    [NumberField M] [Algebra K M] [FiniteDimensional K M]
    (σ : M ≃ₐ[K] M) (q : Ideal (𝓞 M)) (N : ℕ) (hN : 0 < N)
    (hσ : IsFrobeniusAt σ q N) :
    σ • q = q ∧ ∀ τ : M ≃ₐ[K] M, IsInInertia τ q → IsInInertia (σ⁻¹ * τ * σ) q := by
  rw [isFrobeniusAt_iff_quot_eq] at hσ
  have hle : σ • q ≤ q := by
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have hx : σ • (σ⁻¹ • y) - (σ⁻¹ • y) ^ N ∈ q := hσ (σ⁻¹ • y)
    rw [smul_inv_smul] at hx
    have hpow : (σ⁻¹ • y) ^ N ∈ q := Ideal.pow_mem_of_mem q hy N hN
    have : y = (y - (σ⁻¹ • y) ^ N) + (σ⁻¹ • y) ^ N := by ring
    rw [this]
    exact q.add_mem hx hpow
  have hstab : σ • q = q := by
    apply le_antisymm hle
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hpow_le : ∀ n : ℕ, σ ^ n • q ≤ q := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro y hy
        rw [pow_succ', mul_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
        exact hle (Ideal.mem_pointwise_smul_iff_inv_smul_mem.mpr (ih hy))
    have hinv_le : σ⁻¹ • q ≤ q := by
      have hinv : σ⁻¹ = σ ^ (orderOf σ - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      rw [hinv]
      exact hpow_le (orderOf σ - 1)
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hinv_le (Ideal.smul_mem_pointwise_smul _ _ _ hy)
  have hinv_stab : σ⁻¹ • q = q := by
    have := congrArg (fun J => σ⁻¹ • J) hstab
    simpa [inv_smul_smul] using this.symm
  refine ⟨hstab, fun τ hτ => ?_⟩
  rw [isInInertia_iff_quot_eq] at hτ ⊢
  intro x
  have h1 : τ • (σ • x) - σ • x ∈ q := hτ (σ • x)
  have h2 : σ⁻¹ • (τ • (σ • x) - σ • x) ∈ σ⁻¹ • q := Ideal.smul_mem_pointwise_smul _ _ _ h1
  rw [hinv_stab, smul_sub, inv_smul_smul] at h2
  simpa [mul_smul] using h2

private lemma exists_frobenius_at_prime (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) [hq : q.IsPrime]
    (hcomap : q.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal) :
    ∃ σ : M ≃ₐ[K] M, IsFrobeniusAt σ q (Ideal.absNorm 𝔭.asIdeal) := by
  have : q.LiesOver 𝔭.asIdeal := ⟨hcomap.symm⟩
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q 𝔭.asIdeal
  have : IsGaloisGroup (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) K M
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have hq_ne_bot : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot q
  have : Finite (𝓞 M ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq_ne_bot
  let : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  let : Fintype (𝓞 M ⧸ q) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field q
  let frob : (𝓞 M ⧸ q) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ q) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ q)
  obtain ⟨⟨σ, hσstab⟩, hσfrob⟩ :=
    Ideal.Quotient.stabilizerHom_surjective (M ≃ₐ[K] M) 𝔭.asIdeal q frob
  refine ⟨σ, (isFrobeniusAt_iff_quot_eq σ q (Ideal.absNorm 𝔭.asIdeal)).mpr fun x => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
  have h1 := congrArg (fun f : (𝓞 M ⧸ q) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ q) =>
    f (Ideal.Quotient.mk q x)) hσfrob
  rw [Ideal.Quotient.stabilizerHom_apply] at h1
  change Ideal.Quotient.mk q (σ • x) = frob (Ideal.Quotient.mk q x) at h1
  rw [h1, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rfl

private lemma inertia_surj_of_tower (E L₀ M : Type) [Field E] [Field L₀] [Field M]
    [NumberField E] [NumberField L₀] [NumberField M]
    [Algebra E L₀] [Algebra L₀ M] [Algebra E M] [IsScalarTower E L₀ M]
    [FiniteDimensional E L₀] [FiniteDimensional L₀ M] [FiniteDimensional E M]
    [IsGalois E L₀] [IsGalois E M]
    (𝔮 : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 M)) [Q.IsMaximal]
    [Q.LiesOver 𝔮.asIdeal]
    (τ₀ : L₀ ≃ₐ[E] L₀) (hτ₀ : IsInInertia τ₀ (Q.comap (algebraMap (𝓞 L₀) (𝓞 M)))) :
    ∃ τ : M ≃ₐ[E] M, AlgEquiv.restrictNormalHom L₀ τ = τ₀ ∧ IsInInertia τ Q := by
  have : IsGalois L₀ M := IsGalois.tower_top_of_isGalois E L₀ M
  have : IsGaloisGroup (M ≃ₐ[E] M) (𝓞 E) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[E] M) (𝓞 E) (𝓞 M) E M
  have : IsGaloisGroup (M ≃ₐ[L₀] M) (𝓞 L₀) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[L₀] M) (𝓞 L₀) (𝓞 M) L₀ M
  let Q₀ : Ideal (𝓞 L₀) := Q.comap (algebraMap (𝓞 L₀) (𝓞 M))
  have : Q₀.IsPrime := Ideal.IsPrime.comap _
  have : Q₀.LiesOver 𝔮.asIdeal := ⟨by
    change 𝔮.asIdeal = (Q.comap (algebraMap (𝓞 L₀) (𝓞 M))).comap (algebraMap (𝓞 E) (𝓞 L₀))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 L₀) (𝓞 M)).comp (algebraMap (𝓞 E) (𝓞 L₀)) = algebraMap (𝓞 E) (𝓞 M) :=
      RingHom.ext fun x => by
        apply Subtype.ext
        change algebraMap L₀ M (algebraMap E L₀ (x : E)) = algebraMap E M (x : E)
        exact (IsScalarTower.algebraMap_apply E L₀ M (x : E)).symm
    rw [hcomp]
    exact Ideal.over_def Q 𝔮.asIdeal⟩
  have : Q.LiesOver Q₀ := ⟨rfl⟩
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  have : Q₀.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q₀ 𝔮.asIdeal
  rw [isInInertia_iff_quot_eq] at hτ₀
  let σM : M ≃ₐ[E] M := AlgEquiv.liftNormal τ₀ M
  have hσM_res : AlgEquiv.restrictNormalHom L₀ σM = τ₀ := by
    ext x
    apply (algebraMap L₀ M).injective
    change algebraMap L₀ M (σM.restrictNormal L₀ x) = algebraMap L₀ M (τ₀ x)
    rw [AlgEquiv.restrictNormal_commutes σM L₀ x]
    exact AlgEquiv.liftNormal_commutes τ₀ M x
  let Q' : Ideal (𝓞 M) := σM • Q
  have hQ'_prime : Q'.IsPrime :=
    Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (M ≃ₐ[E] M) (𝓞 M) σM)
  have hQ'_over : Q'.LiesOver Q₀ := by
    constructor
    ext x
    change x ∈ Q₀ ↔ algebraMap (𝓞 L₀) (𝓞 M) x ∈ σM • Q
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : σM⁻¹ • algebraMap (𝓞 L₀) (𝓞 M) x = algebraMap (𝓞 L₀) (𝓞 M) (τ₀⁻¹ • x) := by
      apply Subtype.ext
      change σM⁻¹ (algebraMap L₀ M (x : L₀)) = algebraMap L₀ M (τ₀⁻¹ (x : L₀))
      have hres_inv : AlgEquiv.restrictNormalHom L₀ σM⁻¹ = τ₀⁻¹ := by rw [map_inv, hσM_res]
      rw [← hres_inv]
      exact (AlgEquiv.restrictNormal_commutes σM⁻¹ L₀ (x : L₀)).symm
    rw [hinv]
    have hτinv : τ₀⁻¹ • x - x ∈ Q₀ := by
      have h1 := hτ₀ (τ₀⁻¹ • x)
      rw [smul_inv_smul] at h1
      have : τ₀⁻¹ • x - x = -(x - τ₀⁻¹ • x) := by ring
      rw [this]
      exact Q₀.neg_mem h1
    constructor
    · intro hx
      change τ₀⁻¹ • x ∈ Q₀
      have : τ₀⁻¹ • x = (τ₀⁻¹ • x - x) + x := by ring
      rw [this]; exact Q₀.add_mem hτinv hx
    · intro hx
      change τ₀⁻¹ • x ∈ Q₀ at hx
      have : x = τ₀⁻¹ • x - (τ₀⁻¹ • x - x) := by ring
      rw [this]; exact Q₀.sub_mem hx hτinv
  have : Q'.IsPrime := hQ'_prime
  have : Q'.LiesOver Q₀ := hQ'_over
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := M ≃ₐ[L₀] M) (p := Q₀) Q' Q
  let gE : M ≃ₐ[E] M := g.restrictScalars E
  let σ₁ : M ≃ₐ[E] M := gE * σM
  have hσ₁_stab : σ₁ • Q = Q := by
    change (gE * σM) • Q = Q
    rw [mul_smul]
    exact hg
  have hσ₁_res : AlgEquiv.restrictNormalHom L₀ σ₁ = τ₀ := by
    rw [map_mul, hσM_res]
    have hg1 : AlgEquiv.restrictNormalHom L₀ gE = 1 := by
      ext x
      apply (algebraMap L₀ M).injective
      change algebraMap L₀ M (gE.restrictNormal L₀ x) = algebraMap L₀ M x
      rw [AlgEquiv.restrictNormal_commutes gE L₀ x]
      exact g.commutes x
    rw [hg1, one_mul]
  let φ : (𝓞 M ⧸ Q) ≃ₐ[𝓞 L₀ ⧸ Q₀] (𝓞 M ⧸ Q) :=
    { (Ideal.Quotient.stabilizerHom Q 𝔮.asIdeal (M ≃ₐ[E] M) ⟨σ₁, hσ₁_stab⟩).toRingEquiv with
      commutes' := fun ybar => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
        change Ideal.Quotient.mk Q (σ₁ • algebraMap (𝓞 L₀) (𝓞 M) y) =
          Ideal.Quotient.mk Q (algebraMap (𝓞 L₀) (𝓞 M) y)
        have hcomm : σ₁ • algebraMap (𝓞 L₀) (𝓞 M) y = algebraMap (𝓞 L₀) (𝓞 M) (τ₀ • y) := by
          apply Subtype.ext
          change σ₁ (algebraMap L₀ M (y : L₀)) = algebraMap L₀ M (τ₀ (y : L₀))
          rw [← hσ₁_res]
          exact (AlgEquiv.restrictNormal_commutes σ₁ L₀ (y : L₀)).symm
        rw [hcomm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← map_sub]
        exact hτ₀ y }
  obtain ⟨⟨δ, hδstab⟩, hδeq⟩ := Ideal.Quotient.stabilizerHom_surjective (M ≃ₐ[L₀] M) Q₀ Q φ
  let δE : M ≃ₐ[E] M := δ.restrictScalars E
  refine ⟨δE⁻¹ * σ₁, ?_, ?_⟩
  · rw [map_mul, map_inv, hσ₁_res]
    have hδ1 : AlgEquiv.restrictNormalHom L₀ δE = 1 := by
      ext x
      apply (algebraMap L₀ M).injective
      change algebraMap L₀ M (δE.restrictNormal L₀ x) = algebraMap L₀ M x
      rw [AlgEquiv.restrictNormal_commutes δE L₀ x]
      exact δ.commutes x
    rw [hδ1, inv_one, one_mul]
  · rw [isInInertia_iff_quot_eq]
    intro x
    have h1 := congrArg (fun f : (𝓞 M ⧸ Q) ≃ₐ[𝓞 L₀ ⧸ Q₀] (𝓞 M ⧸ Q) =>
      f (Ideal.Quotient.mk Q x)) hδeq
    rw [Ideal.Quotient.stabilizerHom_apply] at h1
    have h2 : δ • x - σ₁ • x ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact h1
    have h2' : σ₁ • x - δ • x ∈ Q := by
      have : σ₁ • x - δ • x = -(δ • x - σ₁ • x) := by ring
      rw [this]; exact Q.neg_mem h2
    have h3 : δ⁻¹ • (σ₁ • x - δ • x) ∈ δ⁻¹ • Q := Ideal.smul_mem_pointwise_smul _ _ _ h2'
    have hδinv_stab : δ⁻¹ • Q = Q := by
      have := congrArg (fun J => δ⁻¹ • J) hδstab
      simpa [inv_smul_smul] using this.symm
    rw [hδinv_stab, smul_sub, inv_smul_smul] at h3
    exact h3

private lemma abelian_local_factor_exists (E L₀ : Type) [Field E] [Field L₀]
    [NumberField E] [NumberField L₀] [Algebra E L₀] [FiniteDimensional E L₀] [IsGalois E L₀]
    (χbar : (L₀ ≃ₐ[E] L₀) →* ℂ) (hcomm : ∀ g h : L₀ ≃ₐ[E] L₀, g * h = h * g) :
    ∃ g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ,
      (∀ (𝔮 : HeightOneSpectrum (𝓞 E)) (Q₀ : Ideal (𝓞 L₀)) (σ₀ : L₀ ≃ₐ[E] L₀),
        Q₀.IsPrime → Q₀.comap (algebraMap (𝓞 E) (𝓞 L₀)) = 𝔮.asIdeal →
        IsFrobeniusAt σ₀ Q₀ (Ideal.absNorm 𝔮.asIdeal) → ∀ s : ℂ,
          ((∀ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₀ → τ = 1) →
            g 𝔮 s = (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χbar σ₀)⁻¹) ∧
          ((∃ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₀ ∧ τ ≠ 1) →
            g 𝔮 s = 1)) ∧
      (∀ 𝔮 s, g 𝔮 s = 1 ∨ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g 𝔮 s = (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * ζ)⁻¹) := by
  have : IsGaloisGroup (L₀ ≃ₐ[E] L₀) (𝓞 E) (𝓞 L₀) :=
    IsGaloisGroup.of_isFractionRing (L₀ ≃ₐ[E] L₀) (𝓞 E) (𝓞 L₀) E L₀
  have hex : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      ∃ (Q₀ : Ideal (𝓞 L₀)) (σ₀ : L₀ ≃ₐ[E] L₀),
        Q₀.IsPrime ∧ Q₀.comap (algebraMap (𝓞 E) (𝓞 L₀)) = 𝔮.asIdeal ∧
        IsFrobeniusAt σ₀ Q₀ (Ideal.absNorm 𝔮.asIdeal) := by
    intro 𝔮
    have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
    obtain ⟨Q₀, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L₀) 𝔮.asIdeal
    have : Q₀.IsPrime := hQmax.isPrime
    have hcom : Q₀.comap (algebraMap (𝓞 E) (𝓞 L₀)) = 𝔮.asIdeal := (Ideal.over_def Q₀ 𝔮.asIdeal).symm
    obtain ⟨σ₀, hσ₀⟩ := exists_frobenius_at_prime E L₀ 𝔮 Q₀ hcom
    exact ⟨Q₀, σ₀, inferInstance, hcom, hσ₀⟩
  let g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ := fun 𝔮 s =>
    let Q₁ := Classical.choose (hex 𝔮)
    let σ₁ := Classical.choose (Classical.choose_spec (hex 𝔮))
    if (∀ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₁ → τ = 1)
    then (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χbar σ₁)⁻¹
    else 1
  refine ⟨g, fun 𝔮 Q₀ σ₀ hQ₀prime hQ₀com hσ₀ s => ?_, fun 𝔮 s => ?_⟩
  · let Q₁ := Classical.choose (hex 𝔮)
    let σ₁ := Classical.choose (Classical.choose_spec (hex 𝔮))
    obtain ⟨hQ₁prime, hQ₁com, hσ₁⟩ := Classical.choose_spec (Classical.choose_spec (hex 𝔮))
    have : Q₀.IsPrime := hQ₀prime
    have : Q₁.IsPrime := hQ₁prime
    have : Q₀.LiesOver 𝔮.asIdeal := ⟨hQ₀com.symm⟩
    have : Q₁.LiesOver 𝔮.asIdeal := ⟨hQ₁com.symm⟩
    obtain ⟨γ, hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := L₀ ≃ₐ[E] L₀) (p := 𝔮.asIdeal) Q₁ Q₀
    have hIn_iff : ∀ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₁ ↔ IsInInertia τ Q₀ := by
      intro τ
      rw [isInInertia_iff_quot_eq, isInInertia_iff_quot_eq]
      constructor
      · intro hτ x
        have h1 : τ • (γ⁻¹ • x) - γ⁻¹ • x ∈ Q₁ := hτ (γ⁻¹ • x)
        have h2 : γ • (τ • (γ⁻¹ • x) - γ⁻¹ • x) ∈ γ • Q₁ := Ideal.smul_mem_pointwise_smul _ _ _ h1
        rw [hγ, smul_sub, smul_inv_smul, ← mul_smul, hcomm γ τ, mul_smul, smul_inv_smul] at h2
        exact h2
      · intro hτ x
        have h1 : τ • (γ • x) - γ • x ∈ Q₀ := hτ (γ • x)
        have h2 : γ⁻¹ • (τ • (γ • x) - γ • x) ∈ γ⁻¹ • Q₀ := Ideal.smul_mem_pointwise_smul _ _ _ h1
        have hγinv : γ⁻¹ • Q₀ = Q₁ := by rw [← hγ, inv_smul_smul]
        rw [hγinv, smul_sub, inv_smul_smul, ← mul_smul, hcomm γ⁻¹ τ, mul_smul, inv_smul_smul] at h2
        exact h2
    have hσ₁_Q₀ : IsFrobeniusAt σ₁ Q₀ (Ideal.absNorm 𝔮.asIdeal) := by
      rw [isFrobeniusAt_iff_quot_eq] at hσ₁ ⊢
      intro x
      have h1 : σ₁ • (γ⁻¹ • x) - (γ⁻¹ • x) ^ Ideal.absNorm 𝔮.asIdeal ∈ Q₁ := hσ₁ (γ⁻¹ • x)
      have h2 : γ • (σ₁ • (γ⁻¹ • x) - (γ⁻¹ • x) ^ Ideal.absNorm 𝔮.asIdeal) ∈ γ • Q₁ :=
        Ideal.smul_mem_pointwise_smul _ _ _ h1
      have hpow_smul : γ • ((γ⁻¹ • x) ^ Ideal.absNorm 𝔮.asIdeal) = x ^ Ideal.absNorm 𝔮.asIdeal := by
        apply Subtype.ext
        change γ ((γ⁻¹ (x : L₀)) ^ Ideal.absNorm 𝔮.asIdeal) = (x : L₀) ^ Ideal.absNorm 𝔮.asIdeal
        rw [map_pow]
        have : γ (γ⁻¹ (x : L₀)) = (x : L₀) := γ.apply_symm_apply (x : L₀)
        rw [this]
      rw [hγ, smul_sub, hpow_smul, ← mul_smul, hcomm γ σ₁, mul_smul, smul_inv_smul] at h2
      exact h2
    have hdiff_in : IsInInertia (σ₀⁻¹ * σ₁) Q₀ := by
      have hNpos : 0 < Ideal.absNorm 𝔮.asIdeal := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
        have : Finite (𝓞 E ⧸ 𝔮.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔮.ne_bot
        exact Nat.card_pos
      have hσ₀_stab := (isFrobeniusAt_stabilizes σ₀ Q₀ (Ideal.absNorm 𝔮.asIdeal) hNpos hσ₀).1
      have hσ₀_inv_stab : σ₀⁻¹ • Q₀ = Q₀ := by
        have := congrArg (fun J => σ₀⁻¹ • J) hσ₀_stab
        simpa [inv_smul_smul] using this.symm
      rw [isInInertia_iff_quot_eq]
      rw [isFrobeniusAt_iff_quot_eq] at hσ₀ hσ₁_Q₀
      intro x
      have h1 : σ₁ • x - σ₀ • x ∈ Q₀ := by
        have : σ₁ • x - σ₀ • x =
            (σ₁ • x - x ^ Ideal.absNorm 𝔮.asIdeal) - (σ₀ • x - x ^ Ideal.absNorm 𝔮.asIdeal) := by ring
        rw [this]
        exact Q₀.sub_mem (hσ₁_Q₀ x) (hσ₀ x)
      have h2 : σ₀⁻¹ • (σ₁ • x - σ₀ • x) ∈ σ₀⁻¹ • Q₀ := Ideal.smul_mem_pointwise_smul _ _ _ h1
      rw [hσ₀_inv_stab, smul_sub, inv_smul_smul, ← mul_smul] at h2
      exact h2
    have htriv_iff : (∀ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₁ → τ = 1) ↔
        (∀ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₀ → τ = 1) :=
      forall_congr' fun τ => imp_congr_left (hIn_iff τ)
    constructor
    · intro htriv
      have h1 : σ₀⁻¹ * σ₁ = 1 := htriv _ hdiff_in
      have hσeq : σ₁ = σ₀ := (eq_of_inv_mul_eq_one h1).symm
      dsimp only [g]
      rw [if_pos (htriv_iff.mpr htriv)]
      change (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χbar σ₁)⁻¹ = _
      rw [hσeq]
    · rintro ⟨τ, hτ, hτne⟩
      have hn : ¬ (∀ τ' : L₀ ≃ₐ[E] L₀, IsInInertia τ' Q₁ → τ' = 1) := by
        rw [htriv_iff]; intro h; exact hτne (h τ hτ)
      dsimp only [g]
      rw [if_neg hn]
  · dsimp only [g]
    split_ifs
    · right
      exact ⟨χbar _, norm_char_eq_one χbar _, rfl⟩
    · left; rfl

-- ### Part 3: Convergence of Abelian Euler Products Over Any Number Field

private noncomputable def heightOneToRatPrime (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) : Nat.Primes :=
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  have hpZ_prime : pZ.IsPrime := Ideal.IsPrime.comap _
  have hpZ_ne_bot : pZ ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot 𝔮.ne_bot
  let p : ℕ := Int.natAbs (Submodule.IsPrincipal.generator pZ)
  have hp_prime : p.Prime := by
    have hirr : Prime (Submodule.IsPrincipal.generator pZ) := by
      rw [← Ideal.span_singleton_prime]
      · rwa [Ideal.span_singleton_generator]
      · intro h0
        apply hpZ_ne_bot
        rw [← Ideal.span_singleton_generator pZ, h0, Ideal.span_singleton_zero]
    exact Int.prime_iff_natAbs_prime.mp hirr
  ⟨p, hp_prime⟩

private lemma heightOneToRatPrime_comap (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) :
    𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((heightOneToRatPrime E 𝔮).val : ℤ)} := by
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  change pZ = Ideal.span {(Int.natAbs (Submodule.IsPrincipal.generator pZ) : ℤ)}
  conv_lhs => rw [← Ideal.span_singleton_generator pZ]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs _)

private lemma summable_absNorm_rpow (E : Type) [Field E] [NumberField E] (r : ℝ) (hr : 1 < r) :
    Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)) := by
  have hZ : Summable (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have hZ' : Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-r)) := by
    have h1 : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ r)⁻¹) :=
      hZ.comp_injective Subtype.val_injective
    exact h1.congr fun p => (Real.rpow_neg (Nat.cast_nonneg p.val) r).symm
  let toPrime : HeightOneSpectrum (𝓞 E) → Nat.Primes := heightOneToRatPrime E
  have hcomap_span : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((toPrime 𝔮).val : ℤ)} :=
    heightOneToRatPrime_comap E
  have habs_ge_p : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) ≤ ((toPrime 𝔮).val : ℝ) ^ (-r) := by
    intro 𝔮
    have : 𝔮.asIdeal.LiesOver (Ideal.span {((toPrime 𝔮).val : ℤ)}) := ⟨(hcomap_span 𝔮).symm⟩
    have : (Ideal.span {((toPrime 𝔮).val : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp (toPrime 𝔮).prop).irreducible
    have hpow : Ideal.absNorm 𝔮.asIdeal = (toPrime 𝔮).val ^ (𝔮.asIdeal.inertiaDeg ℤ) := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg' 𝔮.asIdeal (toPrime 𝔮).prop,
        Ideal.inertiaDeg'_eq_inertiaDeg]
    have hpos : 0 < 𝔮.asIdeal.inertiaDeg ℤ := 𝔮.asIdeal.inertiaDeg_pos ℤ
    have hle : (toPrime 𝔮).val ≤ Ideal.absNorm 𝔮.asIdeal := by
      rw [hpow]
      exact Nat.le_self_pow hpos.ne' (toPrime 𝔮).val
    have hp_pos : (0 : ℝ) < ((toPrime 𝔮).val : ℝ) := by exact_mod_cast (toPrime 𝔮).prop.pos
    have hN_pos : (0 : ℝ) < (Ideal.absNorm 𝔮.asIdeal : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (toPrime 𝔮).prop.pos hle
    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _)
      (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hle) (by linarith))
  refine summable_of_sum_le (fun 𝔮 => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r)) fun t => ?_
  let ps : Finset Nat.Primes := t.image toPrime
  calc ∑ 𝔮 ∈ t, (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
      = ∑ p ∈ ps, ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) _).symm
    _ ≤ ∑ p ∈ ps, ((Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcard : (t.filter (fun 𝔮 => toPrime 𝔮 = p)).card ≤ Module.finrank ℚ E := by
          let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
          have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
            (Nat.prime_iff_prime_int.mp p.prop).irreducible
          have hpZ_ne : pZ ≠ ⊥ := by
            intro h0
            have : (p.val : ℤ) ∈ (⊥ : Ideal ℤ) := h0 ▸ Ideal.subset_span (Set.mem_singleton _)
            exact p.prop.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp this))
          have hle_fin : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card ≤ Module.finrank ℚ E := by
            have : Fintype (pZ.primesOver (𝓞 E)) := Set.Finite.fintype (by
              have hset : pZ.primesOver (𝓞 E) = (IsDedekindDomain.primesOverFinset pZ (𝓞 E) : Set (Ideal (𝓞 E))) := by
                ext P; exact (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).symm
              rw [hset]; exact Finset.finite_toSet _)
            have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 E) (p := pZ)
            have hrank : Module.finrank ℤ (𝓞 E) = Module.finrank ℚ E := NumberField.RingOfIntegers.rank E
            rw [hrank] at hsum
            have hcard_eq : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card =
                Fintype.card (pZ.primesOver (𝓞 E)) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr (Equiv.subtypeEquivRight fun P => ?_)
              exact IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)
            rw [hcard_eq, ← hsum, ← Finset.card_univ, Finset.card_eq_sum_ones]
            refine Finset.sum_le_sum fun P _ => ?_
            have : P.1.IsPrime := P.2.1
            have : P.1.LiesOver pZ := P.2.2
            exact Nat.mul_pos (P.1.ramificationIdx_pos ℤ) (P.1.inertiaDeg_pos ℤ)
          refine le_trans ?_ hle_fin
          refine Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal (fun 𝔮 h𝔮 => ?_)
            (fun _ _ _ _ h => HeightOneSpectrum.ext h)
          rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)]
          refine ⟨𝔮.isPrime, ⟨?_⟩⟩
          have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
          change Ideal.span {(p.val : ℤ)} = 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
          rw [← htp]
          exact (hcomap_span 𝔮).symm
        calc ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
            ≤ ∑ _𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (p.val : ℝ) ^ (-r) :=
              Finset.sum_le_sum fun 𝔮 h𝔮 => by
                have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
                simpa [htp] using habs_ge_p 𝔮
          _ = ((t.filter (fun 𝔮 => toPrime 𝔮 = p)).card : ℝ) * (p.val : ℝ) ^ (-r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (Module.finrank ℚ E : ℝ) * ∑ p ∈ ps, (p.val : ℝ) ^ (-r) := by rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_left (hZ'.sum_le_tsum ps fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Nat.cast_nonneg _)

private lemma summable_log_euler_of_norm_le_one (E : Type) [Field E] [NumberField E]
    (g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ) (s : ℂ) (hs : 1 < s.re)
    (hg : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      g 𝔮 s = 1 ∨ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g 𝔮 s = (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * ζ)⁻¹) :
    Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) => Complex.log (g 𝔮 s)) ∧
      ∀ 𝔮 : HeightOneSpectrum (𝓞 E), Complex.exp (Complex.log (g 𝔮 s)) = g 𝔮 s := by
  have habs_ge_two : ∀ 𝔮 : HeightOneSpectrum (𝓞 E), 2 ≤ Ideal.absNorm 𝔮.asIdeal := by
    intro 𝔮
    have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
    have : Finite (𝓞 E ⧸ 𝔮.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔮.ne_bot
    have : Nontrivial (𝓞 E ⧸ 𝔮.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr 𝔮.isPrime.ne_top
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Finite.one_lt_card (α := 𝓞 E ⧸ 𝔮.asIdeal)
  have hsum_absNorm : Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re)) :=
    summable_absNorm_rpow E s.re hs
  have hlog_sum : Summable (fun 𝔮 => Complex.log (g 𝔮 s)) := by
    refine Summable.of_norm_bounded (g := fun 𝔮 => (3 / 2 : ℝ) * (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re))
      (hsum_absNorm.mul_left (3 / 2)) fun 𝔮 => ?_
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔮.asIdeal : ℝ) := by exact_mod_cast habs_ge_two 𝔮
    have hNpos : (0 : ℝ) < (Ideal.absNorm 𝔮.asIdeal : ℝ) := by linarith
    rcases hg 𝔮 with h1 | ⟨ζ, hζ, hval⟩
    · rw [h1, Complex.log_one, norm_zero]; positivity
    · set a : ℂ := (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * ζ
      have ha_norm : ‖a‖ = (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) := by
        have hcpow : ‖(Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) := by
          rw [show (Ideal.absNorm 𝔮.asIdeal : ℂ) = ((Ideal.absNorm 𝔮.asIdeal : ℝ) : ℂ) by simp,
            Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
        rw [norm_mul, hζ, mul_one, hcpow]
      have ha_half : ‖a‖ ≤ 1 / 2 := by
        rw [ha_norm]
        calc (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re)
            ≤ (2 : ℝ) ^ (-s.re) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have hlog_inv : Complex.log (1 - a)⁻¹ = -Complex.log (1 - a) := by
        have hsub : 1 - a = 1 + (-a) := by ring
        rw [hsub, Complex.log_inv]
        exact Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith))
      rw [hval, hlog_inv, norm_neg]
      have hbd := Complex.norm_log_one_add_half_le_self (z := -a) (by simpa using ha_half)
      have hsub : 1 + (-a) = 1 - a := by ring
      rw [hsub, norm_neg, ha_norm] at hbd
      exact hbd
  refine ⟨hlog_sum, fun 𝔮 => Complex.exp_log ?_⟩
  rcases hg 𝔮 with h1 | ⟨ζ, hζ, hval⟩
  · rw [h1]; exact one_ne_zero
  · rw [hval]
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔮.asIdeal : ℝ) := by exact_mod_cast habs_ge_two 𝔮
    have hNpos : (0 : ℝ) < (Ideal.absNorm 𝔮.asIdeal : ℝ) := by linarith
    apply inv_ne_zero
    intro h0
    have h1 : ‖(Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * ζ‖ = 1 := by
      have : (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * ζ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    have hcpow : ‖(Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) := by
      rw [show (Ideal.absNorm 𝔮.asIdeal : ℂ) = ((Ideal.absNorm 𝔮.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
    rw [norm_mul, hζ, mul_one, hcpow] at h1
    have hlt : (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) < 1 := by
      calc (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re)
          ≤ (2 : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    linarith

-- ### Part 4: Quadratic Artin Induction Theorem (Split / Inert / Ramified Fiber Matching)

private lemma not_all_pow_eq_self_of_finrank_two {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype k] [Fintype F] (hfin : Module.finrank k F = 2)
    (h : ∀ x : F, x ^ Fintype.card k = x) : False := by
  let qN : ℕ := Fintype.card k
  have hqN_gt1 : 1 < qN := Fintype.one_lt_card
  have hlt : qN < Fintype.card F := by
    have hcard_mul := Module.natCard_eq_pow_finrank (K := k) (V := F)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hfin] at hcard_mul
    nlinarith
  let P : Polynomial F := Polynomial.X ^ qN - Polynomial.X
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial F => f.coeff qN) h0
    simp [P, Polynomial.coeff_X, hqN_gt1.ne] at hc
  have hdeg : P.natDegree ≤ qN := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_X_pow]
    exact max_le le_rfl (le_trans Polynomial.natDegree_X_le (by omega))
  have hroots : ∀ x : F, x ∈ P.roots := fun x => by
    rw [Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact h x
  have hle_card : Fintype.card F ≤ P.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr fun x _ => hroots x)
  have hle_deg := Polynomial.card_roots' P
  omega

private lemma eval_g_from_top_prime (E L₀ M : Type)
    [Field E] [Field L₀] [Field M]
    [NumberField E] [NumberField L₀] [NumberField M]
    [Algebra E L₀] [Algebra L₀ M] [Algebra E M] [IsScalarTower E L₀ M]
    [FiniteDimensional E L₀] [FiniteDimensional L₀ M] [FiniteDimensional E M]
    [IsGalois E L₀] [IsGalois E M]
    {G : Type*} [Group G] (eH : G ≃* (M ≃ₐ[E] M))
    (χ : G →* ℂ) (χbar : (L₀ ≃ₐ[E] L₀) →* ℂ)
    (hχbar_inj : Function.Injective χbar)
    (hχbar_res : ∀ σ : M ≃ₐ[E] M, χbar (AlgEquiv.restrictNormalHom L₀ σ) = χ (eH.symm σ))
    (g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ)
    (hg : ∀ (q : HeightOneSpectrum (𝓞 E)) (Q₀ : Ideal (𝓞 L₀)) (σ₀ : L₀ ≃ₐ[E] L₀),
      Q₀.IsPrime → Q₀.comap (algebraMap (𝓞 E) (𝓞 L₀)) = q.asIdeal →
      IsFrobeniusAt σ₀ Q₀ (Ideal.absNorm q.asIdeal) → ∀ s : ℂ,
        ((∀ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₀ → τ = 1) →
          g q s = (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s) * χbar σ₀)⁻¹) ∧
        ((∃ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₀ ∧ τ ≠ 1) →
          g q s = 1))
    (𝔮 : HeightOneSpectrum (𝓞 E)) (Q' : Ideal (𝓞 M)) [Q'.IsMaximal] [Q'.LiesOver 𝔮.asIdeal]
    (σE : M ≃ₐ[E] M) (hσE : IsFrobeniusAt σE Q' (Ideal.absNorm 𝔮.asIdeal)) (s : ℂ) :
    g 𝔮 s = if (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1)
            then (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χ (eH.symm σE))⁻¹ else 1 := by
  let Q₀ : Ideal (𝓞 L₀) := Q'.comap (algebraMap (𝓞 L₀) (𝓞 M))
  have : Q₀.IsPrime := Ideal.IsPrime.comap _
  have hQ₀_com : Q₀.comap (algebraMap (𝓞 E) (𝓞 L₀)) = 𝔮.asIdeal := by
    change (Q'.comap (algebraMap (𝓞 L₀) (𝓞 M))).comap (algebraMap (𝓞 E) (𝓞 L₀)) = 𝔮.asIdeal
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 L₀) (𝓞 M)).comp (algebraMap (𝓞 E) (𝓞 L₀)) = algebraMap (𝓞 E) (𝓞 M) :=
      RingHom.ext fun x => by
        apply Subtype.ext
        change algebraMap L₀ M (algebraMap E L₀ (x : E)) = algebraMap E M (x : E)
        exact (IsScalarTower.algebraMap_apply E L₀ M (x : E)).symm
    rw [hcomp]
    exact (Ideal.over_def Q' 𝔮.asIdeal).symm
  let σ₀ : L₀ ≃ₐ[E] L₀ := AlgEquiv.restrictNormalHom L₀ σE
  have hσ₀_frob : IsFrobeniusAt σ₀ Q₀ (Ideal.absNorm 𝔮.asIdeal) := by
    rw [isFrobeniusAt_iff_quot_eq] at hσE ⊢
    intro x
    change algebraMap (𝓞 L₀) (𝓞 M) (σ₀ • x - x ^ Ideal.absNorm 𝔮.asIdeal) ∈ Q'
    have hcomm : algebraMap (𝓞 L₀) (𝓞 M) (σ₀ • x) = σE • algebraMap (𝓞 L₀) (𝓞 M) x := by
      apply Subtype.ext
      change algebraMap L₀ M (σE.restrictNormal L₀ (x : L₀)) = σE (algebraMap L₀ M (x : L₀))
      exact AlgEquiv.restrictNormal_commutes σE L₀ (x : L₀)
    rw [map_sub, map_pow, hcomm]
    exact hσE (algebraMap (𝓞 L₀) (𝓞 M) x)
  have htriv_iff : (∀ τ₀ : L₀ ≃ₐ[E] L₀, IsInInertia τ₀ Q₀ → τ₀ = 1) ↔
      (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1) := by
    constructor
    · intro h0 τ hτ
      have hτ0 : IsInInertia (AlgEquiv.restrictNormalHom L₀ τ) Q₀ := by
        rw [isInInertia_iff_quot_eq] at hτ ⊢
        intro x
        change algebraMap (𝓞 L₀) (𝓞 M) ((AlgEquiv.restrictNormalHom L₀ τ) • x - x) ∈ Q'
        have hcomm : algebraMap (𝓞 L₀) (𝓞 M) ((AlgEquiv.restrictNormalHom L₀ τ) • x) =
            τ • algebraMap (𝓞 L₀) (𝓞 M) x := by
          apply Subtype.ext
          change algebraMap L₀ M (τ.restrictNormal L₀ (x : L₀)) = τ (algebraMap L₀ M (x : L₀))
          exact AlgEquiv.restrictNormal_commutes τ L₀ (x : L₀)
        rw [map_sub, hcomm]
        exact hτ (algebraMap (𝓞 L₀) (𝓞 M) x)
      have h1 : AlgEquiv.restrictNormalHom L₀ τ = 1 := h0 _ hτ0
      rw [← hχbar_res τ, h1, map_one]
    · intro hM τ₀ hτ₀
      obtain ⟨τ, hτres, hτin⟩ := inertia_surj_of_tower E L₀ M 𝔮 Q' τ₀ hτ₀
      apply hχbar_inj
      rw [map_one, ← hτres, hχbar_res τ]
      exact hM τ hτin
  have hspec := hg 𝔮 Q₀ σ₀ inferInstance hQ₀_com hσ₀_frob s
  by_cases hM : ∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1
  · rw [if_pos hM, hspec.1 (htriv_iff.mpr hM), hχbar_res σE]
  · rw [if_neg hM]
    have hn0 : ¬ ∀ τ₀ : L₀ ≃ₐ[E] L₀, IsInInertia τ₀ Q₀ → τ₀ = 1 := mt htriv_iff.mp hM
    push Not at hn0
    exact hspec.2 hn0

private lemma quadratic_fiber_split (K E M : Type)
    [Field K] [Field E] [Field M]
    [NumberField K] [NumberField E] [NumberField M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    [FiniteDimensional K E] [FiniteDimensional E M] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M] [IsGalois E M]
    [IsGaloisGroup (E ≃ₐ[K] E) (𝓞 K) (𝓞 E)]
    (hcardE : Nat.card (E ≃ₐ[K] E) = 2)
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (eH : H ≃* (M ≃ₐ[E] M))
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s)
    (g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ)
    (comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (hcomapSpec : ∀ 𝔮, (comapSpec 𝔮).asIdeal = 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)))
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮₁ : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 M))
    [𝔮₁.asIdeal.IsMaximal] [𝔮₁.asIdeal.LiesOver 𝔭.asIdeal]
    [Q.IsMaximal] [Q.LiesOver 𝔮₁.asIdeal]
    (h𝔮₁_comap : comapSpec 𝔮₁ = 𝔭) (hQ_comap_K : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal)
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ, τ ∈ I ↔ IsInInertia τ Q)
    (σ : M ≃ₐ[K] M) (hσ : IsFrobeniusAt σ Q (Ideal.absNorm 𝔭.asIdeal)) (hσQ : σ • Q = Q)
    (s : ℂ)
    (hg_from_M : ∀ (𝔮 : HeightOneSpectrum (𝓞 E)) (Q' : Ideal (𝓞 M)) [Q'.IsMaximal]
      [Q'.LiesOver 𝔮.asIdeal] (σE : M ≃ₐ[E] M),
      IsFrobeniusAt σE Q' (Ideal.absNorm 𝔮.asIdeal) →
      g 𝔮 s = if (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1)
              then (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χ (eH.symm σE))⁻¹ else 1)
    (hIn_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H), IsInInertia h.1 Q' ↔ IsInInertia (eH h) Q')
    (hFrob_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H) (N : ℕ),
      IsFrobeniusAt h.1 Q' N ↔ IsFrobeniusAt (eH h) Q' N)
    (hresE_eq_one_iff : ∀ g : M ≃ₐ[K] M, AlgEquiv.restrictNormalHom E g = 1 ↔ g ∈ H)
    (habs_q : ∀ 𝔮 : HeightOneSpectrum (𝓞 E), comapSpec 𝔮 = 𝔭 →
      Ideal.absNorm 𝔮.asIdeal = Ideal.absNorm 𝔭.asIdeal ^ (𝔭.asIdeal.inertiaDegIn (𝓞 E)))
    (hr2 : (𝔭.asIdeal.primesOver (𝓞 E)).ncard = 2) (hf1 : 𝔭.asIdeal.inertiaDegIn (𝓞 E) = 1) :
    f 𝔭 s = ∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s := by
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  have : 𝔮₁.asIdeal.IsPrime := 𝔮₁.isPrime
  have : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  obtain ⟨g₀, hg₀nH⟩ := index_two_exists_not_mem H hH
  let η : E ≃ₐ[K] E := AlgEquiv.restrictNormalHom E g₀
  have hη_ne1 : η ≠ 1 := fun h1 => hg₀nH ((hresE_eq_one_iff g₀).mp h1)
  have hgal_eq : ∀ φ : E ≃ₐ[K] E, φ = 1 ∨ φ = η := by
    have hcard2 : Fintype.card (E ≃ₐ[K] E) = 2 := by rw [← Nat.card_eq_fintype_card, hcardE]
    intro φ
    by_contra h
    push Not at h
    have h3 : ({1, η, φ} : Finset (E ≃ₐ[K] E)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h.2.symm]
      · simp [hη_ne1.symm, h.1.symm]
    have hle := Finset.card_le_univ ({1, η, φ} : Finset (E ≃ₐ[K] E))
    rw [h3, hcard2] at hle
    omega
  let q2I : Ideal (𝓞 E) := η • 𝔮₁.asIdeal
  have hq2_prime : q2I.IsPrime :=
    Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (E ≃ₐ[K] E) (𝓞 E) η)
  have hq2_over : q2I.LiesOver 𝔭.asIdeal := by
    constructor
    ext x
    change x ∈ 𝔭.asIdeal ↔ algebraMap (𝓞 K) (𝓞 E) x ∈ η • 𝔮₁.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hfix : η⁻¹ • algebraMap (𝓞 K) (𝓞 E) x = algebraMap (𝓞 K) (𝓞 E) x :=
      Subtype.ext (η⁻¹.commutes (x : K))
    rw [hfix]
    change x ∈ 𝔭.asIdeal ↔ x ∈ Ideal.under (𝓞 K) 𝔮₁.asIdeal
    rw [← Ideal.over_def 𝔮₁.asIdeal 𝔭.asIdeal]
  have hq2_ne_bot : q2I ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot q2I
  have hq2_ne_q1 : q2I ≠ 𝔮₁.asIdeal := by
    intro heq
    have hall_eq : ∀ P ∈ 𝔭.asIdeal.primesOver (𝓞 E), P = 𝔮₁.asIdeal := by
      intro P ⟨hPp, hPo⟩
      obtain ⟨φ, hφ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := E ≃ₐ[K] E) (p := 𝔭.asIdeal) 𝔮₁.asIdeal P
      rw [← hφ]
      rcases hgal_eq φ with rfl | rfl
      · simp
      · exact heq
    have hsub : 𝔭.asIdeal.primesOver (𝓞 E) = {𝔮₁.asIdeal} := by
      ext P
      simp only [Set.mem_singleton_iff]
      exact ⟨hall_eq P, fun h => h ▸ ⟨inferInstance, inferInstance⟩⟩
    rw [hsub, Set.ncard_singleton] at hr2
    omega
  let 𝔮₂ : HeightOneSpectrum (𝓞 E) := ⟨q2I, hq2_prime, hq2_ne_bot⟩
  have h𝔮₂_comap : comapSpec 𝔮₂ = 𝔭 := by
    apply HeightOneSpectrum.ext
    rw [hcomapSpec]
    exact (Ideal.over_def q2I 𝔭.asIdeal).symm
  have h𝔮₁_ne_𝔮₂ : 𝔮₁ ≠ 𝔮₂ := fun h => hq2_ne_q1 (congrArg HeightOneSpectrum.asIdeal h).symm
  have hfib_eq : ∀ 𝔮 : comapSpec ⁻¹' {𝔭}, 𝔮.1 = 𝔮₁ ∨ 𝔮.1 = 𝔮₂ := by
    intro 𝔮
    have hcom : 𝔮.1.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)) = 𝔭.asIdeal := by
      rw [← hcomapSpec 𝔮.1]; exact congrArg HeightOneSpectrum.asIdeal 𝔮.2
    have : 𝔮.1.asIdeal.LiesOver 𝔭.asIdeal := ⟨hcom.symm⟩
    have : 𝔮.1.asIdeal.IsPrime := 𝔮.1.isPrime
    obtain ⟨φ, hφ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := E ≃ₐ[K] E) (p := 𝔭.asIdeal) 𝔮₁.asIdeal 𝔮.1.asIdeal
    rcases hgal_eq φ with rfl | rfl
    · left; apply HeightOneSpectrum.ext; simpa using hφ.symm
    · right; apply HeightOneSpectrum.ext; exact hφ.symm
  have htprod_two : (∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s) = g 𝔮₁ s * g 𝔮₂ s := by
    let a₁ : comapSpec ⁻¹' {𝔭} := ⟨𝔮₁, h𝔮₁_comap⟩
    let a₂ : comapSpec ⁻¹' {𝔭} := ⟨𝔮₂, h𝔮₂_comap⟩
    have ha_ne : a₁ ≠ a₂ := fun h => h𝔮₁_ne_𝔮₂ (congrArg Subtype.val h)
    have hall_mem : ∀ x : comapSpec ⁻¹' {𝔭}, x ∈ ({a₁, a₂} : Finset (comapSpec ⁻¹' {𝔭})) := by
      intro x
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hfib_eq x with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    rw [tprod_eq_prod (s := ({a₁, a₂} : Finset (comapSpec ⁻¹' {𝔭})))
      (f := fun 𝔮 : comapSpec ⁻¹' {𝔭} => g 𝔮.1 s)
      (fun x hx => absurd (hall_mem x) hx)]
    rw [Finset.prod_pair ha_ne]
  have hstab_in_H : ∀ γ : M ≃ₐ[K] M, γ • Q = Q → γ ∈ H := by
    intro γ hγQ
    rw [← hresE_eq_one_iff]
    rcases hgal_eq (AlgEquiv.restrictNormalHom E γ) with h1 | hη
    · exact h1
    · exfalso
      apply hq2_ne_q1
      have hq1_eq : (AlgEquiv.restrictNormalHom E γ) • 𝔮₁.asIdeal = 𝔮₁.asIdeal := by
        ext x
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
        have hover := Ideal.over_def Q 𝔮₁.asIdeal
        have hmem_iff : ∀ y : 𝓞 E, y ∈ 𝔮₁.asIdeal ↔ algebraMap (𝓞 E) (𝓞 M) y ∈ Q := fun y => by
          rw [hover]; rfl
        rw [hmem_iff, hmem_iff]
        have hcomm : algebraMap (𝓞 E) (𝓞 M) ((AlgEquiv.restrictNormalHom E γ)⁻¹ • x) =
            γ⁻¹ • algebraMap (𝓞 E) (𝓞 M) x := by
          apply Subtype.ext
          rw [← map_inv (AlgEquiv.restrictNormalHom E) γ]
          change algebraMap E M ((γ⁻¹).restrictNormal E (x : E)) = γ⁻¹ (algebraMap E M (x : E))
          exact AlgEquiv.restrictNormal_commutes γ⁻¹ E (x : E)
        rw [hcomm, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hγQ]
      rwa [hη] at hq1_eq
  have hIH : I ≤ H := fun τ hτ => by
    apply hstab_in_H
    have hτin := (hI τ).mp hτ
    have hle : τ • Q ≤ Q := by
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      rw [isInInertia_iff_quot_eq] at hτin
      have h1 := hτin (τ⁻¹ • y)
      rw [smul_inv_smul] at h1
      have : y = (y - τ⁻¹ • y) + τ⁻¹ • y := by ring
      rw [this]; exact Q.add_mem h1 hy
    have hinv_in : IsInInertia τ⁻¹ Q := (hI τ⁻¹).mp (I.inv_mem hτ)
    apply le_antisymm hle
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [isInInertia_iff_quot_eq] at hinv_in
    have h1 := hinv_in y
    have : τ⁻¹ • y = (τ⁻¹ • y - y) + y := by ring
    rw [this]; exact Q.add_mem h1 hy
  have hσH : σ ∈ H := hstab_in_H σ hσQ
  have habs1 : Ideal.absNorm 𝔮₁.asIdeal = Ideal.absNorm 𝔭.asIdeal := by
    rw [habs_q 𝔮₁ h𝔮₁_comap, hf1, pow_one]
  have habs2 : Ideal.absNorm 𝔮₂.asIdeal = Ideal.absNorm 𝔭.asIdeal := by
    rw [habs_q 𝔮₂ h𝔮₂_comap, hf1, pow_one]
  have hσE1 : IsFrobeniusAt (eH ⟨σ, hσH⟩) Q (Ideal.absNorm 𝔮₁.asIdeal) := by
    rw [habs1, ← hFrob_H_iff]; exact hσ
  have hg1 := hg_from_M 𝔮₁ Q (eH ⟨σ, hσH⟩) hσE1
  rw [MulEquiv.symm_apply_apply, habs1] at hg1
  let Q₂ : Ideal (𝓞 M) := g₀ • Q
  have hQ₂_max : Q₂.IsMaximal :=
    Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv (M ≃ₐ[K] M) (𝓞 M) g₀)
  have hQ₂_over : Q₂.LiesOver q2I := by
    constructor
    ext x
    change x ∈ η • 𝔮₁.asIdeal ↔ algebraMap (𝓞 E) (𝓞 M) x ∈ g₀ • Q
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hcomm : g₀⁻¹ • algebraMap (𝓞 E) (𝓞 M) x = algebraMap (𝓞 E) (𝓞 M) (η⁻¹ • x) := by
      apply Subtype.ext
      change g₀⁻¹ (algebraMap E M (x : E)) = algebraMap E M ((AlgEquiv.restrictNormalHom E g₀)⁻¹ (x : E))
      rw [← map_inv (AlgEquiv.restrictNormalHom E) g₀]
      exact (AlgEquiv.restrictNormal_commutes g₀⁻¹ E (x : E)).symm
    rw [hcomm]
    have hover := Ideal.over_def Q 𝔮₁.asIdeal
    rw [hover]; rfl
  have : Q₂.IsMaximal := hQ₂_max
  have : Q₂.LiesOver 𝔮₂.asIdeal := hQ₂_over
  have hσ2_mem : g₀ * σ * g₀⁻¹ ∈ H := hHnorm.conj_mem σ hσH g₀
  have hσE2 : IsFrobeniusAt (eH ⟨g₀ * σ * g₀⁻¹, hσ2_mem⟩) Q₂ (Ideal.absNorm 𝔮₂.asIdeal) := by
    rw [habs2, ← hFrob_H_iff, isFrobeniusAt_iff_quot_eq]
    rw [isFrobeniusAt_iff_quot_eq] at hσ
    intro x
    change (g₀ * σ * g₀⁻¹) • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ g₀ • Q
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, ← mul_smul]
    have hpow : g₀⁻¹ • (x ^ Ideal.absNorm 𝔭.asIdeal) = (g₀⁻¹ • x) ^ Ideal.absNorm 𝔭.asIdeal :=
      map_pow (MulSemiringAction.toRingHom (M ≃ₐ[K] M) (𝓞 M) g₀⁻¹) x _
    rw [hpow]
    have : g₀⁻¹ * (g₀ * σ * g₀⁻¹) = σ * g₀⁻¹ := by group
    rw [this, mul_smul]
    exact hσ (g₀⁻¹ • x)
  have hg2 := hg_from_M 𝔮₂ Q₂ (eH ⟨g₀ * σ * g₀⁻¹, hσ2_mem⟩) hσE2
  rw [MulEquiv.symm_apply_apply, habs2] at hg2
  have hg₀inv_nH : g₀⁻¹ ∉ H := fun h => hg₀nH (by simpa using H.inv_mem h)
  have hloc := localFactor_split_case ρ H hH v₁ χ hχ g₀⁻¹ (hli_all g₀⁻¹ hg₀inv_nH)
    𝔭 Q σ I hI hIH hσH s
  rw [hf 𝔭 Q σ inferInstance hQ_comap_K hσ s, hloc, htprod_two, hg1, hg2]
  have hcond1 : (∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1) ↔
      (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q → χ (eH.symm τ) = 1) := by
    constructor
    · intro h τ hτ
      have hτin : (eH.symm τ).1 ∈ I := (hI _).mpr ((hIn_H_iff Q (eH.symm τ)).mpr (by simpa using hτ))
      exact h ⟨(eH.symm τ).1, hτin⟩
    · intro h τ
      have hτin : IsInInertia (eH ⟨τ.1, hIH τ.2⟩) Q := (hIn_H_iff Q ⟨τ.1, hIH τ.2⟩).mp ((hI τ.1).mp τ.2)
      simpa using h (eH ⟨τ.1, hIH τ.2⟩) hτin
  have hcond2 : (∀ τ : I, χ ⟨(g₀⁻¹)⁻¹ * τ.1 * g₀⁻¹,
        by simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) (g₀⁻¹)⁻¹⟩ = 1) ↔
      (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q₂ → χ (eH.symm τ) = 1) := by
    constructor
    · intro h τ hτ
      have hτK : IsInInertia (eH.symm τ).1 Q₂ := (hIn_H_iff Q₂ (eH.symm τ)).mpr (by simpa using hτ)
      have hconj_in : g₀⁻¹ * (eH.symm τ).1 * g₀ ∈ I := by
        rw [hI, isInInertia_iff_quot_eq]
        rw [isInInertia_iff_quot_eq] at hτK
        intro x
        have h1 : (eH.symm τ).1 • (g₀ • x) - g₀ • x ∈ g₀ • Q := hτK (g₀ • x)
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, inv_smul_smul, ← mul_smul] at h1
        simp [mul_smul] at h1
        exact h1
      have h1 := h ⟨g₀⁻¹ * (eH.symm τ).1 * g₀, hconj_in⟩
      have heq : (⟨(g₀⁻¹)⁻¹ * (g₀⁻¹ * (eH.symm τ).1 * g₀) * g₀⁻¹, by
          have := hHnorm.conj_mem _ (hIH hconj_in) (g₀⁻¹)⁻¹; rwa [inv_inv] at this⟩ : H) = eH.symm τ := by
        apply Subtype.ext; group
      rwa [heq] at h1
    · intro h τ
      have hconj_mem : (g₀⁻¹)⁻¹ * τ.1 * g₀⁻¹ ∈ H := by
        simpa [mul_assoc] using hHnorm.conj_mem τ.1 (hIH τ.2) (g₀⁻¹)⁻¹
      have hτin : IsInInertia (eH ⟨(g₀⁻¹)⁻¹ * τ.1 * g₀⁻¹, hconj_mem⟩) Q₂ := by
        rw [← hIn_H_iff, isInInertia_iff_quot_eq]
        have hτQ := (isInInertia_iff_quot_eq τ.1 Q).mp ((hI τ.1).mp τ.2)
        intro x
        change ((g₀⁻¹)⁻¹ * τ.1 * g₀⁻¹) • x - x ∈ g₀ • Q
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, ← mul_smul]
        have : g₀⁻¹ * ((g₀⁻¹)⁻¹ * τ.1 * g₀⁻¹) = τ.1 * g₀⁻¹ := by group
        rw [this, mul_smul]
        exact hτQ (g₀⁻¹ • x)
      simpa using h _ hτin
  have hσ2_eq : (⟨(g₀⁻¹)⁻¹ * σ * g₀⁻¹, by simpa [mul_assoc] using hHnorm.conj_mem σ hσH (g₀⁻¹)⁻¹⟩ : H) =
      ⟨g₀ * σ * g₀⁻¹, hσ2_mem⟩ := by apply Subtype.ext; group
  simp only [hcond1, hcond2, hσ2_eq]

private lemma quadratic_fiber_inert (K E M : Type)
    [Field K] [Field E] [Field M]
    [NumberField K] [NumberField E] [NumberField M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    [FiniteDimensional K E] [FiniteDimensional E M] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M] [IsGalois E M]
    [IsGaloisGroup (E ≃ₐ[K] E) (𝓞 K) (𝓞 E)]
    (hcardE : Nat.card (E ≃ₐ[K] E) = 2)
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (eH : H ≃* (M ≃ₐ[E] M))
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s)
    (g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ)
    (comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (hcomapSpec : ∀ 𝔮, (comapSpec 𝔮).asIdeal = 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)))
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮₁ : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 M))
    [𝔮₁.asIdeal.IsMaximal] [𝔮₁.asIdeal.LiesOver 𝔭.asIdeal]
    [Q.IsMaximal] [Q.LiesOver 𝔮₁.asIdeal]
    (h𝔮₁_comap : comapSpec 𝔮₁ = 𝔭) (hQ_comap_K : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal)
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ, τ ∈ I ↔ IsInInertia τ Q)
    (σ : M ≃ₐ[K] M) (hσ : IsFrobeniusAt σ Q (Ideal.absNorm 𝔭.asIdeal))
    (hσnormI : ∀ τ ∈ I, σ⁻¹ * τ * σ ∈ I) (s : ℂ)
    (hg_from_M : ∀ (𝔮 : HeightOneSpectrum (𝓞 E)) (Q' : Ideal (𝓞 M)) [Q'.IsMaximal]
      [Q'.LiesOver 𝔮.asIdeal] (σE : M ≃ₐ[E] M),
      IsFrobeniusAt σE Q' (Ideal.absNorm 𝔮.asIdeal) →
      g 𝔮 s = if (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1)
              then (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χ (eH.symm σE))⁻¹ else 1)
    (hIn_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H), IsInInertia h.1 Q' ↔ IsInInertia (eH h) Q')
    (hFrob_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H) (N : ℕ),
      IsFrobeniusAt h.1 Q' N ↔ IsFrobeniusAt (eH h) Q' N)
    (hresE_eq_one_iff : ∀ g : M ≃ₐ[K] M, AlgEquiv.restrictNormalHom E g = 1 ↔ g ∈ H)
    (habs_q : ∀ 𝔮 : HeightOneSpectrum (𝓞 E), comapSpec 𝔮 = 𝔭 →
      Ideal.absNorm 𝔮.asIdeal = Ideal.absNorm 𝔭.asIdeal ^ (𝔭.asIdeal.inertiaDegIn (𝓞 E)))
    (hr1 : (𝔭.asIdeal.primesOver (𝓞 E)).ncard = 1) (hf2 : 𝔭.asIdeal.inertiaDegIn (𝓞 E) = 2) :
    f 𝔭 s = ∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s := by
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : 𝔮₁.asIdeal.IsPrime := 𝔮₁.isPrime
  have : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hfib_uniq : ∀ 𝔮 : comapSpec ⁻¹' {𝔭}, 𝔮.1 = 𝔮₁ := by
    intro 𝔮
    obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp hr1
    have h1 : 𝔮₁.asIdeal ∈ 𝔭.asIdeal.primesOver (𝓞 E) := ⟨inferInstance, inferInstance⟩
    have hcom : 𝔮.1.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)) = 𝔭.asIdeal := by
      rw [← hcomapSpec 𝔮.1]; exact congrArg HeightOneSpectrum.asIdeal 𝔮.2
    have h2 : 𝔮.1.asIdeal ∈ 𝔭.asIdeal.primesOver (𝓞 E) := ⟨𝔮.1.isPrime, ⟨hcom.symm⟩⟩
    rw [hP₀, Set.mem_singleton_iff] at h1 h2
    exact HeightOneSpectrum.ext (h2.trans h1.symm)
  have htprod_one : (∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s) = g 𝔮₁ s := by
    let a₁ : comapSpec ⁻¹' {𝔭} := ⟨𝔮₁, h𝔮₁_comap⟩
    rw [tprod_eq_prod (s := ({a₁} : Finset (comapSpec ⁻¹' {𝔭})))
      (f := fun 𝔮 : comapSpec ⁻¹' {𝔭} => g 𝔮.1 s)
      (fun x hx => absurd (Finset.mem_singleton.mpr (Subtype.ext (hfib_uniq x))) hx),
      Finset.prod_singleton]
  have habs1 : Ideal.absNorm 𝔮₁.asIdeal = Ideal.absNorm 𝔭.asIdeal ^ 2 := by
    rw [habs_q 𝔮₁ h𝔮₁_comap, hf2]
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite (𝓞 E ⧸ 𝔮₁.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔮₁.ne_bot
  let : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  let : Fintype (𝓞 E ⧸ 𝔮₁.asIdeal) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let : Field (𝓞 E ⧸ 𝔮₁.asIdeal) := Ideal.Quotient.field 𝔮₁.asIdeal
  have hfin2 : Module.finrank (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 E ⧸ 𝔮₁.asIdeal) = 2 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := 𝔭.asIdeal) (q := 𝔮₁.asIdeal),
      ← Ideal.inertiaDegIn_eq_inertiaDeg 𝔭.asIdeal 𝔮₁.asIdeal (E ≃ₐ[K] E), hf2]
  have hIH : I ≤ H := by
    intro τ hτ
    rw [← hresE_eq_one_iff]
    let η : E ≃ₐ[K] E := AlgEquiv.restrictNormalHom E τ
    have hη_in : IsInInertia η 𝔮₁.asIdeal := by
      rw [isInInertia_iff_quot_eq]
      have hτQ := (isInInertia_iff_quot_eq τ Q).mp ((hI τ).mp hτ)
      intro x
      have hover := Ideal.over_def Q 𝔮₁.asIdeal
      rw [hover]
      change algebraMap (𝓞 E) (𝓞 M) (η • x - x) ∈ Q
      have hcomm : algebraMap (𝓞 E) (𝓞 M) (η • x) = τ • algebraMap (𝓞 E) (𝓞 M) x := by
        apply Subtype.ext
        change algebraMap E M (τ.restrictNormal E (x : E)) = τ (algebraMap E M (x : E))
        exact AlgEquiv.restrictNormal_commutes τ E (x : E)
      rw [map_sub, hcomm]
      exact hτQ (algebraMap (𝓞 E) (𝓞 M) x)
    let frobE : (𝓞 E ⧸ 𝔮₁.asIdeal) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 E ⧸ 𝔮₁.asIdeal) :=
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 E ⧸ 𝔮₁.asIdeal)
    have hfrobE_ne1 : frobE ≠ 1 := fun h1 =>
      not_all_pow_eq_self_of_finrank_two hfin2 fun x =>
        congrArg (fun φ : (𝓞 E ⧸ 𝔮₁.asIdeal) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 E ⧸ 𝔮₁.asIdeal) => φ x) h1
    obtain ⟨⟨γ, hγstab⟩, hγfrob⟩ :=
      Ideal.Quotient.stabilizerHom_surjective (E ≃ₐ[K] E) 𝔭.asIdeal 𝔮₁.asIdeal frobE
    have hγ_ne1 : γ ≠ 1 := fun h1 => hfrobE_ne1 (by
      rw [← hγfrob, show (⟨γ, hγstab⟩ : MulAction.stabilizer (E ≃ₐ[K] E) 𝔮₁.asIdeal) = 1 from Subtype.ext h1, map_one])
    by_contra hη_ne1
    have hη_eq_γ : η = γ := by
      have hcard2 : Fintype.card (E ≃ₐ[K] E) = 2 := by rw [← Nat.card_eq_fintype_card, hcardE]
      by_contra hne
      have h3 : ({1, γ, η} : Finset (E ≃ₐ[K] E)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hne]
        · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hγ_ne1.symm, fun h => hη_ne1 h.symm⟩
      have hle := Finset.card_le_univ ({1, γ, η} : Finset (E ≃ₐ[K] E))
      rw [h3, hcard2] at hle
      omega
    apply hfrobE_ne1
    ext xbar
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    rw [← hγfrob, Ideal.Quotient.stabilizerHom_apply]
    change Ideal.Quotient.mk 𝔮₁.asIdeal (γ • x) = Ideal.Quotient.mk 𝔮₁.asIdeal x
    rw [← hη_eq_γ, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact (isInInertia_iff_quot_eq η 𝔮₁.asIdeal).mp hη_in x
  have hσnH : σ ∉ H := by
    intro hσH
    have hres1 : AlgEquiv.restrictNormalHom E σ = 1 := (hresE_eq_one_iff σ).mpr hσH
    apply not_all_pow_eq_self_of_finrank_two hfin2
    intro xbar
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    symm
    rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hover := Ideal.over_def Q 𝔮₁.asIdeal
    rw [hover]
    change algebraMap (𝓞 E) (𝓞 M) (x - x ^ Fintype.card (𝓞 K ⧸ 𝔭.asIdeal)) ∈ Q
    have hfix : σ • algebraMap (𝓞 E) (𝓞 M) x = algebraMap (𝓞 E) (𝓞 M) x := by
      apply Subtype.ext
      change σ (algebraMap E M (x : E)) = algebraMap E M (x : E)
      rw [← AlgEquiv.restrictNormal_commutes σ E (x : E)]
      change algebraMap E M (AlgEquiv.restrictNormalHom E σ (x : E)) = algebraMap E M (x : E)
      rw [hres1]; rfl
    have hcard_p : Fintype.card (𝓞 K ⧸ 𝔭.asIdeal) = Ideal.absNorm 𝔭.asIdeal := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [map_sub, map_pow, hcard_p]
    nth_rw 1 [← hfix]
    exact (isFrobeniusAt_iff_quot_eq σ Q (Ideal.absNorm 𝔭.asIdeal)).mp hσ (algebraMap (𝓞 E) (𝓞 M) x)
  have hσ2H : σ ^ 2 ∈ H := index_two_sq_mem H hH hσnH
  have hσ2_frob : IsFrobeniusAt (eH ⟨σ ^ 2, hσ2H⟩) Q (Ideal.absNorm 𝔮₁.asIdeal) := by
    rw [habs1, ← hFrob_H_iff, isFrobeniusAt_iff_quot_eq]
    rw [isFrobeniusAt_iff_quot_eq] at hσ
    intro x
    dsimp only
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    have hstep : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (σ • y) =
        (Ideal.Quotient.mk Q y) ^ Ideal.absNorm 𝔭.asIdeal := fun y => by
      rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hσ y
    rw [sq, mul_smul, hstep (σ • x), hstep x, ← pow_mul, ← sq]
  have hg1 := hg_from_M 𝔮₁ Q (eH ⟨σ ^ 2, hσ2H⟩) hσ2_frob
  rw [MulEquiv.symm_apply_apply] at hg1
  have hloc := localFactor_inert_case ρ H hH v₁ χ hχ hli_all 𝔭 Q σ I hI hIH hσnH hσnormI hσ2H s
  rw [hf 𝔭 Q σ inferInstance hQ_comap_K hσ s, hloc, htprod_one, hg1]
  have hcond : (∀ τ : I, χ ⟨τ.1, hIH τ.2⟩ = 1) ↔
      (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q → χ (eH.symm τ) = 1) := by
    constructor
    · intro h τ hτ
      have hτin : (eH.symm τ).1 ∈ I := (hI _).mpr ((hIn_H_iff Q (eH.symm τ)).mpr (by simpa using hτ))
      exact h ⟨(eH.symm τ).1, hτin⟩
    · intro h τ
      have hτin : IsInInertia (eH ⟨τ.1, hIH τ.2⟩) Q := (hIn_H_iff Q ⟨τ.1, hIH τ.2⟩).mp ((hI τ.1).mp τ.2)
      simpa using h (eH ⟨τ.1, hIH τ.2⟩) hτin
  have hpow_cpow : ((Ideal.absNorm 𝔮₁.asIdeal : ℂ) ^ (-s)) =
      ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ 2 := by
    rw [habs1, Nat.cast_pow, sq,
      show (Ideal.absNorm 𝔭.asIdeal : ℂ) = ((Ideal.absNorm 𝔭.asIdeal : ℝ) : ℂ) by simp,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
  simp only [hcond, hpow_cpow]

private lemma quadratic_fiber_ramified (K E M : Type)
    [Field K] [Field E] [Field M]
    [NumberField K] [NumberField E] [NumberField M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    [FiniteDimensional K E] [FiniteDimensional E M] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M] [IsGalois E M]
    [IsGaloisGroup (E ≃ₐ[K] E) (𝓞 K) (𝓞 E)]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (eH : H ≃* (M ≃ₐ[E] M))
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s)
    (g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ)
    (comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (hcomapSpec : ∀ 𝔮, (comapSpec 𝔮).asIdeal = 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)))
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮₁ : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 M))
    [𝔮₁.asIdeal.IsMaximal] [𝔮₁.asIdeal.LiesOver 𝔭.asIdeal]
    [Q.IsMaximal] [Q.LiesOver 𝔮₁.asIdeal] [Q.LiesOver 𝔭.asIdeal]
    (h𝔮₁_comap : comapSpec 𝔮₁ = 𝔭)
    (hQ_comap_E : Q.comap (algebraMap (𝓞 E) (𝓞 M)) = 𝔮₁.asIdeal)
    (hQ_comap_K : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal)
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ, τ ∈ I ↔ IsInInertia τ Q)
    (σ : M ≃ₐ[K] M) (hσ : IsFrobeniusAt σ Q (Ideal.absNorm 𝔭.asIdeal))
    (hσQ : σ • Q = Q) (hσnormI : ∀ τ ∈ I, σ⁻¹ * τ * σ ∈ I) (s : ℂ)
    (hg_from_M : ∀ (𝔮 : HeightOneSpectrum (𝓞 E)) (Q' : Ideal (𝓞 M)) [Q'.IsMaximal]
      [Q'.LiesOver 𝔮.asIdeal] (σE : M ≃ₐ[E] M),
      IsFrobeniusAt σE Q' (Ideal.absNorm 𝔮.asIdeal) →
      g 𝔮 s = if (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1)
              then (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χ (eH.symm σE))⁻¹ else 1)
    (hIn_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H), IsInInertia h.1 Q' ↔ IsInInertia (eH h) Q')
    (hFrob_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H) (N : ℕ),
      IsFrobeniusAt h.1 Q' N ↔ IsFrobeniusAt (eH h) Q' N)
    (hresE_eq_one_iff : ∀ g : M ≃ₐ[K] M, AlgEquiv.restrictNormalHom E g = 1 ↔ g ∈ H)
    (habs_q : ∀ 𝔮 : HeightOneSpectrum (𝓞 E), comapSpec 𝔮 = 𝔭 →
      Ideal.absNorm 𝔮.asIdeal = Ideal.absNorm 𝔭.asIdeal ^ (𝔭.asIdeal.inertiaDegIn (𝓞 E)))
    (hr1 : (𝔭.asIdeal.primesOver (𝓞 E)).ncard = 1) (hf1 : 𝔭.asIdeal.inertiaDegIn (𝓞 E) = 1) :
    f 𝔭 s = ∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s := by
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : 𝔮₁.asIdeal.IsPrime := 𝔮₁.isPrime
  have : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hfib_uniq : ∀ 𝔮 : comapSpec ⁻¹' {𝔭}, 𝔮.1 = 𝔮₁ := by
    intro 𝔮
    obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp hr1
    have h1 : 𝔮₁.asIdeal ∈ 𝔭.asIdeal.primesOver (𝓞 E) := ⟨inferInstance, inferInstance⟩
    have hcom : 𝔮.1.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)) = 𝔭.asIdeal := by
      rw [← hcomapSpec 𝔮.1]; exact congrArg HeightOneSpectrum.asIdeal 𝔮.2
    have h2 : 𝔮.1.asIdeal ∈ 𝔭.asIdeal.primesOver (𝓞 E) := ⟨𝔮.1.isPrime, ⟨hcom.symm⟩⟩
    rw [hP₀, Set.mem_singleton_iff] at h1 h2
    exact HeightOneSpectrum.ext (h2.trans h1.symm)
  have htprod_one : (∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s) = g 𝔮₁ s := by
    let a₁ : comapSpec ⁻¹' {𝔭} := ⟨𝔮₁, h𝔮₁_comap⟩
    rw [tprod_eq_prod (s := ({a₁} : Finset (comapSpec ⁻¹' {𝔭})))
      (f := fun 𝔮 : comapSpec ⁻¹' {𝔭} => g 𝔮.1 s)
      (fun x hx => absurd (Finset.mem_singleton.mpr (Subtype.ext (hfib_uniq x))) hx),
      Finset.prod_singleton]
  have habs1 : Ideal.absNorm 𝔮₁.asIdeal = Ideal.absNorm 𝔭.asIdeal := by
    rw [habs_q 𝔮₁ h𝔮₁_comap, hf1, pow_one]
  obtain ⟨g₀, hg₀nH⟩ := index_two_exists_not_mem H hH
  let η : E ≃ₐ[K] E := AlgEquiv.restrictNormalHom E g₀
  have hη_ne1 : η ≠ 1 := fun h1 => hg₀nH ((hresE_eq_one_iff g₀).mp h1)
  have hη_in : IsInInertia η 𝔮₁.asIdeal := by
    have hdeg1 : 𝔮₁.asIdeal.inertiaDeg (𝓞 K) = 1 := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg 𝔭.asIdeal 𝔮₁.asIdeal (E ≃ₐ[K] E), hf1]
    let : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
    let : Field (𝓞 E ⧸ 𝔮₁.asIdeal) := Ideal.Quotient.field 𝔮₁.asIdeal
    have hfin1 : Module.finrank (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 E ⧸ 𝔮₁.asIdeal) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := 𝔭.asIdeal) (q := 𝔮₁.asIdeal), hdeg1]
    have hsurj : Function.Surjective (algebraMap (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 E ⧸ 𝔮₁.asIdeal)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Algebra.linearMap (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 E ⧸ 𝔮₁.asIdeal))
        (by rw [Module.finrank_self, hfin1])).mp (algebraMap (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 E ⧸ 𝔮₁.asIdeal)).injective
    have hη_stab : η • 𝔮₁.asIdeal = 𝔮₁.asIdeal := by
      obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp hr1
      have h1 : 𝔮₁.asIdeal ∈ 𝔭.asIdeal.primesOver (𝓞 E) := ⟨inferInstance, inferInstance⟩
      have h2 : η • 𝔮₁.asIdeal ∈ 𝔭.asIdeal.primesOver (𝓞 E) := by
        refine ⟨Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (E ≃ₐ[K] E) (𝓞 E) η), ⟨?_⟩⟩
        ext x
        change x ∈ 𝔭.asIdeal ↔ algebraMap (𝓞 K) (𝓞 E) x ∈ η • 𝔮₁.asIdeal
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
        have hfix : η⁻¹ • algebraMap (𝓞 K) (𝓞 E) x = algebraMap (𝓞 K) (𝓞 E) x :=
          Subtype.ext (η⁻¹.commutes (x : K))
        rw [hfix]
        change x ∈ 𝔭.asIdeal ↔ x ∈ Ideal.under (𝓞 K) 𝔮₁.asIdeal
        rw [← Ideal.over_def 𝔮₁.asIdeal 𝔭.asIdeal]
      rw [hP₀, Set.mem_singleton_iff] at h1 h2
      exact h2.trans h1.symm
    rw [isInInertia_iff_quot_eq]
    intro x
    obtain ⟨ybar, hybar⟩ := hsurj (Ideal.Quotient.mk 𝔮₁.asIdeal x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    have hxy : x - algebraMap (𝓞 K) (𝓞 E) y ∈ 𝔮₁.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hybar.symm
    have hηy : η • algebraMap (𝓞 K) (𝓞 E) y = algebraMap (𝓞 K) (𝓞 E) y := by
      apply Subtype.ext
      change η (algebraMap K E (y : K)) = algebraMap K E (y : K)
      exact η.commutes (y : K)
    have hηmem : η • (x - algebraMap (𝓞 K) (𝓞 E) y) ∈ 𝔮₁.asIdeal := by
      have : η • (x - algebraMap (𝓞 K) (𝓞 E) y) ∈ η • 𝔮₁.asIdeal :=
        Ideal.smul_mem_pointwise_smul _ _ _ hxy
      rwa [hη_stab] at this
    rw [smul_sub, hηy] at hηmem
    have hdiff : η • x - x =
        (η • x - algebraMap (𝓞 K) (𝓞 E) y) - (x - algebraMap (𝓞 K) (𝓞 E) y) := by ring
    rw [hdiff]
    exact 𝔮₁.asIdeal.sub_mem hηmem hxy
  obtain ⟨τ₀, hτ₀_res, hτ₀_in⟩ := inertia_surj_of_tower K E M 𝔭 Q η (by rwa [hQ_comap_E])
  have hτ₀I : τ₀ ∈ I := (hI τ₀).mpr hτ₀_in
  have hτ₀nH : τ₀ ∉ H := fun h => hη_ne1 (hτ₀_res.symm.trans ((hresE_eq_one_iff τ₀).mpr h))
  let σH : M ≃ₐ[K] M := if σ ∈ H then σ else σ * τ₀
  have hσH_mem : σH ∈ H := by
    dsimp only [σH]
    split_ifs with h
    · exact h
    · have hτ₀inv_nH : τ₀⁻¹ ∉ H := fun hm => hτ₀nH (by simpa using H.inv_mem hm)
      simpa using index_two_mul_inv_mem H hH h hτ₀inv_nH
  have hσH_eq : σH = σ ∨ σH = σ * τ₀ := by
    dsimp only [σH]; split_ifs <;> simp
  have hσH_frob : IsFrobeniusAt (eH ⟨σH, hσH_mem⟩) Q (Ideal.absNorm 𝔮₁.asIdeal) := by
    rw [habs1, ← hFrob_H_iff]
    dsimp only
    rcases hσH_eq with h1 | h2
    · rw [h1]; exact hσ
    · rw [h2, isFrobeniusAt_iff_quot_eq]
      rw [isFrobeniusAt_iff_quot_eq] at hσ
      rw [isInInertia_iff_quot_eq] at hτ₀_in
      intro x
      have h1 : σ • (τ₀ • x - x) ∈ Q := by
        have : σ • (τ₀ • x - x) ∈ σ • Q := Ideal.smul_mem_pointwise_smul _ _ _ (hτ₀_in x)
        rwa [hσQ] at this
      rw [smul_sub, ← mul_smul] at h1
      have h2 := hσ x
      have : (σ * τ₀) • x - x ^ Ideal.absNorm 𝔭.asIdeal =
          ((σ * τ₀) • x - σ • x) + (σ • x - x ^ Ideal.absNorm 𝔭.asIdeal) := by ring
      rw [this]
      exact Q.add_mem h1 h2
  have hg1 := hg_from_M 𝔮₁ Q (eH ⟨σH, hσH_mem⟩) hσH_frob
  rw [MulEquiv.symm_apply_apply, habs1] at hg1
  have hloc := localFactor_ramified_case ρ H hH v₁ χ hχ hli_all 𝔭 Q σ I hI
    τ₀ hτ₀I hτ₀nH hσnormI σH hσH_mem hσH_eq s
  rw [hf 𝔭 Q σ inferInstance hQ_comap_K hσ s, hloc, htprod_one, hg1]
  have hcond : (∀ τ : I, (hτH : τ.1 ∈ H) → χ ⟨τ.1, hτH⟩ = 1) ↔
      (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q → χ (eH.symm τ) = 1) := by
    constructor
    · intro h τ hτ
      have hτin : (eH.symm τ).1 ∈ I := (hI _).mpr ((hIn_H_iff Q (eH.symm τ)).mpr (by simpa using hτ))
      exact h ⟨(eH.symm τ).1, hτin⟩ (eH.symm τ).2
    · intro h τ hτH
      have hτin : IsInInertia (eH ⟨τ.1, hτH⟩) Q := (hIn_H_iff Q ⟨τ.1, hτH⟩).mp ((hI τ.1).mp τ.2)
      simpa using h (eH ⟨τ.1, hτH⟩) hτin
  simp only [hcond]

private lemma nat_mul_mul_eq_two {r e ff : ℕ} (h : r * (e * ff) = 2) :
    (r = 2 ∧ e = 1 ∧ ff = 1) ∨ (r = 1 ∧ e = 1 ∧ ff = 2) ∨ (r = 1 ∧ e = 2 ∧ ff = 1) := by
  have hr0 : r ≠ 0 := by intro h0; rw [h0, zero_mul] at h; omega
  have he0 : e ≠ 0 := by intro h0; rw [h0, zero_mul, mul_zero] at h; omega
  have hf0 : ff ≠ 0 := by intro h0; rw [h0, mul_zero, mul_zero] at h; omega
  have hr2 : r ≤ 2 := by
    have : 1 ≤ e * ff := Nat.mul_pos (Nat.pos_of_ne_zero he0) (Nat.pos_of_ne_zero hf0)
    nlinarith
  have he2 : e ≤ 2 := by
    have : 1 ≤ r * ff := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.pos_of_ne_zero hf0)
    have : r * (e * ff) = e * (r * ff) := by ring
    nlinarith
  have hf2 : ff ≤ 2 := by
    have : 1 ≤ r * e := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.pos_of_ne_zero he0)
    have : r * (e * ff) = ff * (r * e) := by ring
    nlinarith
  interval_cases r <;> interval_cases e <;> interval_cases ff <;> omega

private lemma quadratic_fiber_factor (K E L₀ M : Type)
    [Field K] [Field E] [Field L₀] [Field M]
    [NumberField K] [NumberField E] [NumberField L₀] [NumberField M]
    [Algebra K E] [Algebra E L₀] [Algebra L₀ M] [Algebra K M] [Algebra E M] [Algebra K L₀]
    [IsScalarTower K E M] [IsScalarTower E L₀ M] [IsScalarTower K E L₀] [IsScalarTower K L₀ M]
    [FiniteDimensional K E] [FiniteDimensional E L₀] [FiniteDimensional L₀ M]
    [FiniteDimensional K M] [FiniteDimensional E M]
    [IsGalois K E] [IsGalois E L₀] [IsGalois K M] [IsGalois E M]
    (hdegE : Module.finrank K E = 2)
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (eH : H ≃* (M ≃ₐ[E] M))
    (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (χbar : (L₀ ≃ₐ[E] L₀) →* ℂ)
    (hχbar_inj : Function.Injective χbar)
    (hχbar_res : ∀ σ : M ≃ₐ[E] M, χbar (AlgEquiv.restrictNormalHom L₀ σ) = χ (eH.symm σ))
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s)
    (g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ)
    (hg : ∀ (q : HeightOneSpectrum (𝓞 E)) (Q₀ : Ideal (𝓞 L₀)) (σ₀ : L₀ ≃ₐ[E] L₀),
      Q₀.IsPrime → Q₀.comap (algebraMap (𝓞 E) (𝓞 L₀)) = q.asIdeal →
      IsFrobeniusAt σ₀ Q₀ (Ideal.absNorm q.asIdeal) → ∀ s : ℂ,
        ((∀ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₀ → τ = 1) →
          g q s = (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s) * χbar σ₀)⁻¹) ∧
        ((∃ τ : L₀ ≃ₐ[E] L₀, IsInInertia τ Q₀ ∧ τ ≠ 1) →
          g q s = 1))
    (comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (hcomapSpec : ∀ 𝔮, (comapSpec 𝔮).asIdeal = 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)))
    (𝔭 : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    f 𝔭 s = ∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s := by
  have : IsGaloisGroup (E ≃ₐ[K] E) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing (E ≃ₐ[K] E) (𝓞 K) (𝓞 E) K E
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have hcardE : Nat.card (E ≃ₐ[K] E) = 2 := by rw [IsGalois.card_aut_eq_finrank, hdegE]
  have hmul_efr : (𝔭.asIdeal.primesOver (𝓞 E)).ncard *
      (𝔭.asIdeal.ramificationIdxIn (𝓞 E) * 𝔭.asIdeal.inertiaDegIn (𝓞 E)) = 2 := by
    rw [← hcardE]
    exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝔭.asIdeal (𝓞 E) (E ≃ₐ[K] E)
  obtain ⟨q1I, hq1max, hq1over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) 𝔭.asIdeal
  have : q1I.IsMaximal := hq1max
  have : q1I.IsPrime := hq1max.isPrime
  have : q1I.LiesOver 𝔭.asIdeal := hq1over
  have hq1_ne_bot : q1I ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot q1I
  let 𝔮₁ : HeightOneSpectrum (𝓞 E) := ⟨q1I, inferInstance, hq1_ne_bot⟩
  have : 𝔮₁.asIdeal.IsMaximal := hq1max
  have : 𝔮₁.asIdeal.LiesOver 𝔭.asIdeal := hq1over
  have h𝔮₁_comap : comapSpec 𝔮₁ = 𝔭 := by
    apply HeightOneSpectrum.ext
    rw [hcomapSpec]
    exact (Ideal.over_def q1I 𝔭.asIdeal).symm
  obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q1I
  have : Q.IsMaximal := hQmax
  have : Q.IsPrime := hQmax.isPrime
  have : Q.LiesOver 𝔮₁.asIdeal := hQover
  have hQ_comap_E : Q.comap (algebraMap (𝓞 E) (𝓞 M)) = 𝔮₁.asIdeal := (Ideal.over_def Q q1I).symm
  have hQ_comap_K : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal := by
    have hcomp : (algebraMap (𝓞 E) (𝓞 M)).comp (algebraMap (𝓞 K) (𝓞 E)) = algebraMap (𝓞 K) (𝓞 M) :=
      RingHom.ext fun x => by
        apply Subtype.ext
        change algebraMap E M (algebraMap K E (x : K)) = algebraMap K M (x : K)
        exact (IsScalarTower.algebraMap_apply K E M (x : K)).symm
    rw [← hcomp, ← Ideal.comap_comap, hQ_comap_E]
    exact (Ideal.over_def q1I 𝔭.asIdeal).symm
  have : Q.LiesOver 𝔭.asIdeal := ⟨hQ_comap_K.symm⟩
  have hg_from_M : ∀ (𝔮 : HeightOneSpectrum (𝓞 E)) (Q' : Ideal (𝓞 M)) [Q'.IsMaximal]
      [Q'.LiesOver 𝔮.asIdeal] (σE : M ≃ₐ[E] M),
      IsFrobeniusAt σE Q' (Ideal.absNorm 𝔮.asIdeal) →
      g 𝔮 s = if (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1)
              then (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * χ (eH.symm σE))⁻¹ else 1 :=
    fun 𝔮 Q' _ _ σE hσE => eval_g_from_top_prime E L₀ M eH χ χbar hχbar_inj hχbar_res g hg 𝔮 Q' σE hσE s
  have hIn_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H), IsInInertia h.1 Q' ↔ IsInInertia (eH h) Q' := by
    intro Q' h
    simp only [isInInertia_iff_quot_eq]
    refine forall_congr' fun x => ?_
    have hsmul : h.1 • x = eH h • x := Subtype.ext (heH_val h (x : M)).symm
    rw [hsmul]
  have hFrob_H_iff : ∀ (Q' : Ideal (𝓞 M)) (h : H) (N : ℕ),
      IsFrobeniusAt h.1 Q' N ↔ IsFrobeniusAt (eH h) Q' N := by
    intro Q' h N
    simp only [isFrobeniusAt_iff_quot_eq]
    refine forall_congr' fun x => ?_
    have hsmul : h.1 • x = eH h • x := Subtype.ext (heH_val h (x : M)).symm
    rw [hsmul]
  have hresE_eq_one_iff : ∀ g : M ≃ₐ[K] M, AlgEquiv.restrictNormalHom E g = 1 ↔ g ∈ H := by
    intro g
    constructor
    · intro h1
      have hfix : ∀ x : E, g (algebraMap E M x) = algebraMap E M x := fun x => by
        have := congrArg (fun φ : E ≃ₐ[K] E => algebraMap E M (φ x)) h1
        change algebraMap E M (g.restrictNormal E x) = algebraMap E M x at this
        rwa [AlgEquiv.restrictNormal_commutes g E x] at this
      let gE : M ≃ₐ[E] M := { g.toRingEquiv with commutes' := hfix }
      have hge : (eH.symm gE).1 = g := by
        ext x
        rw [← heH_val (eH.symm gE) x, MulEquiv.apply_symm_apply]
        rfl
      rw [← hge]
      exact (eH.symm gE).2
    · intro hg
      ext x
      apply (algebraMap E M).injective
      change algebraMap E M (g.restrictNormal E x) = algebraMap E M x
      rw [AlgEquiv.restrictNormal_commutes g E x]
      rw [← heH_val ⟨g, hg⟩ (algebraMap E M x)]
      exact (eH ⟨g, hg⟩).commutes x
  obtain ⟨I, hI⟩ := inertia_subgroup (K := K) (M := M) Q
  obtain ⟨σ, hσ⟩ := exists_frobenius_at_prime K M 𝔭 Q hQ_comap_K
  have hNp_pos : 0 < Ideal.absNorm 𝔭.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
    exact Nat.card_pos
  have hσ_stab_norm := isFrobeniusAt_stabilizes σ Q (Ideal.absNorm 𝔭.asIdeal) hNp_pos hσ
  have hσnormI : ∀ τ ∈ I, σ⁻¹ * τ * σ ∈ I := fun τ hτ =>
    (hI _).mpr (hσ_stab_norm.2 τ ((hI τ).mp hτ))
  have habs_q : ∀ 𝔮 : HeightOneSpectrum (𝓞 E), comapSpec 𝔮 = 𝔭 →
      Ideal.absNorm 𝔮.asIdeal = Ideal.absNorm 𝔭.asIdeal ^ (𝔭.asIdeal.inertiaDegIn (𝓞 E)) := by
    intro 𝔮 hq
    have hcom : 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)) = 𝔭.asIdeal := by
      rw [← hcomapSpec 𝔮, hq]
    have : 𝔮.asIdeal.LiesOver 𝔭.asIdeal := ⟨hcom.symm⟩
    have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
    rw [Ideal.inertiaDegIn_eq_inertiaDeg 𝔭.asIdeal 𝔮.asIdeal (E ≃ₐ[K] E),
      ← Ideal.inertiaDeg'_eq_inertiaDeg (p := 𝔭.asIdeal) (q := 𝔮.asIdeal)]
    exact Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔮.asIdeal 𝔭.asIdeal 𝔭.isPrime 𝔭.ne_bot
  have hcases := nat_mul_mul_eq_two hmul_efr
  rcases hcases with ⟨hr2, _, hf1⟩ | ⟨hr1, _, hf2⟩ | ⟨hr1, _, hf1⟩
  · exact quadratic_fiber_split K E M hcardE ρ H hH eH v₁ χ hχ hli_all f hf g comapSpec hcomapSpec
      𝔭 𝔮₁ Q h𝔮₁_comap hQ_comap_K I hI σ hσ hσ_stab_norm.1 s hg_from_M hIn_H_iff hFrob_H_iff
      hresE_eq_one_iff habs_q hr2 hf1
  · exact quadratic_fiber_inert K E M hcardE ρ H hH eH v₁ χ hχ hli_all f hf g comapSpec hcomapSpec
      𝔭 𝔮₁ Q h𝔮₁_comap hQ_comap_K I hI σ hσ hσnormI s hg_from_M hIn_H_iff hFrob_H_iff
      hresE_eq_one_iff habs_q hr1 hf2
  · exact quadratic_fiber_ramified K E M ρ H hH eH v₁ χ hχ hli_all f hf g comapSpec hcomapSpec
      𝔭 𝔮₁ Q h𝔮₁_comap hQ_comap_E hQ_comap_K I hI σ hσ hσ_stab_norm.1 hσnormI s hg_from_M hIn_H_iff
      hFrob_H_iff hresE_eq_one_iff habs_q hr1 hf1

private lemma descend_char_to_abelian_fixed (E M : Type) [Field E] [Field M]
    [NumberField E] [NumberField M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
    {G : Type*} [Group G] [Fintype G] (eH : G ≃* (M ≃ₐ[E] M))
    (χ : G →* ℂ) (hχne : ∃ h : G, χ h ≠ 1)
    (N_E : Subgroup (M ≃ₐ[E] M)) (hN_E : N_E = (χ.ker).map eH.toMonoidHom) [N_E.Normal]
    (L₀ : Type) [Field L₀] [Algebra E L₀] [Algebra L₀ M] [IsScalarTower E L₀ M]
    [FiniteDimensional E L₀] [FiniteDimensional L₀ M] [IsGalois E L₀]
    (hres_ker : ∀ σ : M ≃ₐ[E] M, AlgEquiv.restrictNormalHom L₀ σ = 1 ↔ χ (eH.symm σ) = 1) :
    ∃ χbar : (L₀ ≃ₐ[E] L₀) →* ℂ,
      Function.Injective χbar ∧
      (∀ σ : M ≃ₐ[E] M, χbar (AlgEquiv.restrictNormalHom L₀ σ) = χ (eH.symm σ)) ∧
      (∀ a b : L₀ ≃ₐ[E] L₀, a * b = b * a) ∧
      (∃ a : L₀ ≃ₐ[E] L₀, χbar a ≠ 1) := by
  let _ := hN_E
  let resL₀ : (M ≃ₐ[E] M) →* (L₀ ≃ₐ[E] L₀) := AlgEquiv.restrictNormalHom L₀
  have hres_surj : Function.Surjective resL₀ := AlgEquiv.restrictNormalHom_surjective M
  let χbarFun : (L₀ ≃ₐ[E] L₀) → ℂ := fun τ => χ (eH.symm (Classical.choose (hres_surj τ)))
  have hχbar_res : ∀ σ : M ≃ₐ[E] M, χbarFun (resL₀ σ) = χ (eH.symm σ) := by
    intro σ
    let σ' := Classical.choose (hres_surj (resL₀ σ))
    have hσ' : resL₀ σ' = resL₀ σ := Classical.choose_spec (hres_surj (resL₀ σ))
    have hquot : resL₀ (σ' * σ⁻¹) = 1 := by rw [map_mul, map_inv, hσ', mul_inv_cancel]
    have h1 : χ (eH.symm (σ' * σ⁻¹)) = 1 := (hres_ker _).mp hquot
    have h2 : χ (eH.symm σ') = χ (eH.symm (σ' * σ⁻¹)) * χ (eH.symm σ) := by
      rw [← map_mul, ← map_mul]
      congr 2
      group
    rw [h1, one_mul] at h2
    exact h2
  let χbar : (L₀ ≃ₐ[E] L₀) →* ℂ :=
    { toFun := χbarFun
      map_one' := by
        have := hχbar_res 1
        simpa using this
      map_mul' := fun a b => by
        obtain ⟨σa, rfl⟩ := hres_surj a
        obtain ⟨σb, rfl⟩ := hres_surj b
        rw [← map_mul, hχbar_res, hχbar_res, hχbar_res, map_mul, map_mul] }
  have hχbar_inj : Function.Injective χbar := by
    intro a b hab
    obtain ⟨σa, rfl⟩ := hres_surj a
    obtain ⟨σb, rfl⟩ := hres_surj b
    change χbarFun (resL₀ σa) = χbarFun (resL₀ σb) at hab
    rw [hχbar_res, hχbar_res] at hab
    have hχb_ne0 : χ (eH.symm σb) ≠ 0 := by
      intro h0
      have := norm_char_eq_one χ (eH.symm σb)
      rw [h0, norm_zero] at this
      norm_num at this
    have h1 : χ (eH.symm (σa * σb⁻¹)) = 1 := by
      apply mul_right_cancel₀ hχb_ne0
      rw [one_mul, ← map_mul, ← map_mul]
      have hmul : σa * σb⁻¹ * σb = σa := by group
      rw [hmul, hab]
    have h2 : resL₀ (σa * σb⁻¹) = 1 := (hres_ker _).mpr h1
    rw [map_mul, map_inv] at h2
    exact mul_inv_eq_one.mp h2
  have hcomm_L₀ : ∀ a b : L₀ ≃ₐ[E] L₀, a * b = b * a := fun a b =>
    hχbar_inj (by rw [map_mul, map_mul, mul_comm])
  have hχbar_ne : ∃ a : L₀ ≃ₐ[E] L₀, χbar a ≠ 1 := by
    obtain ⟨h, hh⟩ := hχne
    refine ⟨resL₀ (eH h), ?_⟩
    change χbarFun (resL₀ (eH h)) ≠ 1
    rwa [hχbar_res, MulEquiv.symm_apply_apply]
  exact ⟨χbar, hχbar_inj, hχbar_res, hcomm_L₀, hχbar_ne⟩

private lemma tprod_eq_of_fiber_match (K E : Type) [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E]
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ)
    (comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (s : ℂ) (hs : 1 < s.re)
    (hg_norm : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      g 𝔮 s = 1 ∨ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g 𝔮 s = (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) * ζ)⁻¹)
    (hmatch : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), f 𝔭 s = ∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s) :
    (∏' 𝔮, g 𝔮 s) = ∏' 𝔭, f 𝔭 s := by
  obtain ⟨hlog, hexp⟩ := summable_log_euler_of_norm_le_one E g s hs hg_norm
  have hprod_all : HasProd (fun 𝔮 => g 𝔮 s) (Complex.exp (∑' 𝔮, Complex.log (g 𝔮 s))) :=
    hlog.hasSum.cexp.congr_fun fun 𝔮 => (hexp 𝔮).symm
  have hprod_fib : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      HasProd (fun 𝔮 : comapSpec ⁻¹' {𝔭} => g 𝔮.1 s)
        (Complex.exp (∑' (𝔮 : comapSpec ⁻¹' {𝔭}), Complex.log (g 𝔮.1 s))) := fun 𝔭 =>
    (hlog.subtype (comapSpec ⁻¹' {𝔭})).hasSum.cexp.congr_fun fun 𝔮 => (hexp 𝔮.1).symm
  have hsig : HasProd (fun x : Σ 𝔭, comapSpec ⁻¹' {𝔭} => g x.2.1 s)
      (Complex.exp (∑' 𝔮, Complex.log (g 𝔮 s))) :=
    (Equiv.sigmaFiberEquiv comapSpec).hasProd_iff.mpr hprod_all
  have houter : HasProd (fun 𝔭 => Complex.exp (∑' (𝔮 : comapSpec ⁻¹' {𝔭}), Complex.log (g 𝔮.1 s)))
      (Complex.exp (∑' 𝔮, Complex.log (g 𝔮 s))) :=
    hsig.sigma hprod_fib
  have houter' : HasProd (fun 𝔭 => f 𝔭 s) (Complex.exp (∑' 𝔮, Complex.log (g 𝔮 s))) :=
    houter.congr_fun fun 𝔭 => by rw [← (hprod_fib 𝔭).tprod_eq, ← hmatch 𝔭]
  rw [hprod_all.tprod_eq, houter'.tprod_eq]

private lemma monomial_artin_on_tower
    (hAb4 : ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
      [FiniteDimensional E L] [IsGalois E L]
      (χ : (L ≃ₐ[E] L) →* ℂ), 4 < Module.finrank ℚ E → Function.Injective χ →
      (∀ g h : L ≃ₐ[E] L, g * h = h * g) → (∃ g, χ g ≠ 1) →
      ∀ g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ,
        (∀ (q : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[E] L),
          Q.IsPrime → Q.comap (algebraMap (𝓞 E) (𝓞 L)) = q.asIdeal →
          IsFrobeniusAt σ Q (Ideal.absNorm q.asIdeal) → ∀ s : ℂ,
            ((∀ τ : L ≃ₐ[E] L, IsInInertia τ Q → τ = 1) →
              g q s = (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
            ((∃ τ : L ≃ₐ[E] L, IsInInertia τ Q ∧ τ ≠ 1) →
              g q s = 1)) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' q, g q s)
    (K E L₀ M : Type) [Field K] [Field E] [Field L₀] [Field M]
    [NumberField K] [NumberField E] [NumberField L₀] [NumberField M]
    [Algebra K E] [Algebra E L₀] [Algebra L₀ M] [Algebra K M] [Algebra E M] [Algebra K L₀]
    [IsScalarTower K E M] [IsScalarTower E L₀ M] [IsScalarTower K E L₀] [IsScalarTower K L₀ M]
    [FiniteDimensional K E] [FiniteDimensional E L₀] [FiniteDimensional L₀ M]
    [FiniteDimensional K M] [FiniteDimensional E M]
    [IsGalois K E] [IsGalois E L₀] [IsGalois K M] [IsGalois E M]
    (hdegE : Module.finrank K E = 2) (hdimE : 4 < Module.finrank ℚ E)
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (eH : H ≃* (M ≃ₐ[E] M)) (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (hχne : ∃ h : H, χ h ≠ 1)
    (N_E : Subgroup (M ≃ₐ[E] M)) (hN_E : N_E = (χ.ker).map eH.toMonoidHom) [N_E.Normal]
    (hres_ker : ∀ σ : M ≃ₐ[E] M, AlgEquiv.restrictNormalHom L₀ σ = 1 ↔ χ (eH.symm σ) = 1)
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s := by
  obtain ⟨χbar, hχbar_inj, hχbar_res, hcomm_L₀, hχbar_ne⟩ :=
    descend_char_to_abelian_fixed E M eH χ hχne N_E hN_E L₀ hres_ker
  obtain ⟨g, hg_spec, hg_norm⟩ := abelian_local_factor_exists E L₀ χbar hcomm_L₀
  obtain ⟨F, hFdiff, hFeq⟩ := hAb4 E L₀ χbar hdimE hχbar_inj hcomm_L₀ hχbar_ne g hg_spec
  let comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K) := fun 𝔮 =>
    ⟨𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)), Ideal.IsPrime.comap _,
      mt Ideal.eq_bot_of_comap_eq_bot 𝔮.ne_bot⟩
  refine ⟨F, hFdiff, fun s hs => ?_⟩
  rw [hFeq s hs]
  exact tprod_eq_of_fiber_match K E f g comapSpec s hs (fun 𝔮 => hg_norm 𝔮 s) fun 𝔭 =>
    quadratic_fiber_factor K E L₀ M hdegE ρ H hH eH heH_val v₁ χ hχ hli_all
      χbar hχbar_inj hχbar_res f hf g hg_spec comapSpec (fun _ => rfl) 𝔭 s

private lemma monomial_artin_on_quadratic_field
    (hAb4 : ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
      [FiniteDimensional E L] [IsGalois E L]
      (χ : (L ≃ₐ[E] L) →* ℂ), 4 < Module.finrank ℚ E → Function.Injective χ →
      (∀ g h : L ≃ₐ[E] L, g * h = h * g) → (∃ g, χ g ≠ 1) →
      ∀ g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ,
        (∀ (q : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[E] L),
          Q.IsPrime → Q.comap (algebraMap (𝓞 E) (𝓞 L)) = q.asIdeal →
          IsFrobeniusAt σ Q (Ideal.absNorm q.asIdeal) → ∀ s : ℂ,
            ((∀ τ : L ≃ₐ[E] L, IsInInertia τ Q → τ = 1) →
              g q s = (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
            ((∃ τ : L ≃ₐ[E] L, IsInInertia τ Q ∧ τ ≠ 1) →
              g q s = 1)) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' q, g q s)
    (K E M : Type) [Field K] [Field E] [Field M]
    [NumberField K] [NumberField E] [NumberField M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    [FiniteDimensional K E] [FiniteDimensional E M] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M] [IsGalois E M]
    (hdegE : Module.finrank K E = 2) (hdimE : 4 < Module.finrank ℚ E)
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (hH : H.index = 2)
    (eH : H ≃* (M ≃ₐ[E] M)) (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (v₁ : Fin 2 → ℂ) (χ : H →* ℂ)
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁)
    (hli_all : ∀ g : M ≃ₐ[K] M, g ∉ H → LinearIndependent ℂ ![v₁, ρ g v₁])
    (hχne : ∃ h : H, χ h ≠ 1)
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s := by
  let N_E : Subgroup (M ≃ₐ[E] M) := (χ.ker).map eH.toMonoidHom
  have hN_E_norm : N_E.Normal :=
    Subgroup.Normal.map (MonoidHom.normal_ker χ) eH.toMonoidHom eH.surjective
  let L₀ : Type := IntermediateField.fixedField N_E
  let : Field L₀ := inferInstance
  let : Algebra E L₀ := inferInstance
  let : Algebra L₀ M := inferInstance
  have : IsScalarTower E L₀ M := inferInstance
  let : Algebra K L₀ := ((algebraMap E L₀).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E L₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K L₀ M := IsScalarTower.of_algebraMap_eq fun k => by
    change algebraMap K M k = algebraMap L₀ M (algebraMap E L₀ (algebraMap K E k))
    rw [← IsScalarTower.algebraMap_apply E L₀ M, ← IsScalarTower.algebraMap_apply K E M]
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap E L₀).injective
  have : FiniteDimensional E L₀ := Module.Finite.of_injective
    (IntermediateField.fixedField N_E).val.toLinearMap
    (IntermediateField.fixedField N_E).val.injective
  have : FiniteDimensional L₀ M := Module.Finite.right E L₀ M
  have : FiniteDimensional ℚ L₀ := Module.Finite.trans E L₀
  have : NumberField L₀ := NumberField.mk
  have hfixN : (IntermediateField.fixedField N_E).fixingSubgroup = N_E :=
    IntermediateField.fixingSubgroup_fixedField N_E
  have : IsGalois E L₀ := IsGalois.of_fixedField_normal_subgroup N_E
  have hres_ker : ∀ σ : M ≃ₐ[E] M, AlgEquiv.restrictNormalHom L₀ σ = 1 ↔ χ (eH.symm σ) = 1 := by
    intro σ
    constructor
    · intro h1
      have hmem : σ ∈ (IntermediateField.fixedField N_E).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have h2 := congrArg (fun φ : L₀ ≃ₐ[E] L₀ => algebraMap L₀ M (φ ⟨x, hx⟩)) h1
        change algebraMap L₀ M (σ.restrictNormal L₀ ⟨x, hx⟩) = algebraMap L₀ M ⟨x, hx⟩ at h2
        rwa [AlgEquiv.restrictNormal_commutes σ L₀ ⟨x, hx⟩] at h2
      rw [hfixN] at hmem
      obtain ⟨h, hhker, rfl⟩ := hmem
      simpa using hhker
    · intro h1
      have hmem : σ ∈ (IntermediateField.fixedField N_E).fixingSubgroup := by
        rw [hfixN]; exact ⟨eH.symm σ, h1, MulEquiv.apply_symm_apply eH σ⟩
      ext x
      change algebraMap L₀ M (σ.restrictNormal L₀ x) = algebraMap L₀ M x
      rw [AlgEquiv.restrictNormal_commutes σ L₀ x]
      exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hmem x.1 x.2
  exact monomial_artin_on_tower hAb4 K E L₀ M hdegE hdimE ρ H hH eH heH_val v₁ χ hχ hli_all
    hχne N_E rfl hres_ker f hf

private lemma monomial_artin_of_abelian
    (hAb4 : ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
      [FiniteDimensional E L] [IsGalois E L]
      (χ : (L ≃ₐ[E] L) →* ℂ), 4 < Module.finrank ℚ E → Function.Injective χ →
      (∀ g h : L ≃ₐ[E] L, g * h = h * g) → (∃ g, χ g ≠ 1) →
      ∀ g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ,
        (∀ (q : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[E] L),
          Q.IsPrime → Q.comap (algebraMap (𝓞 E) (𝓞 L)) = q.asIdeal →
          IsFrobeniusAt σ Q (Ideal.absNorm q.asIdeal) → ∀ s : ℂ,
            ((∀ τ : L ≃ₐ[E] L, IsInInertia τ Q → τ = 1) →
              g q s = (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
            ((∃ τ : L ≃ₐ[E] L, IsInInertia τ Q ∧ τ ≠ 1) →
              g q s = 1)) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' q, g q s)
    (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ))
    (hdimK : 2 < Module.finrank ℚ K) (hρirr : IsIrreducibleRep ρ)
    (H : Subgroup (M ≃ₐ[K] M)) (W : Submodule ℂ (Fin 2 → ℂ))
    (hH : H.index = 2) (hW : Module.finrank ℂ W = 1)
    (hWstab : ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W)
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s := by
  obtain ⟨v₁, χ, _, _, hχ, hli_all, hχne⟩ := monomial_char_and_basis ρ hρirr H hH W hW hWstab
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  let E : Type := IntermediateField.fixedField H
  let : Field E := inferInstance
  let : Algebra K E := inferInstance
  let : Algebra E M := inferInstance
  have : IsScalarTower K E M := inferInstance
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : IsScalarTower ℚ K E :=
    IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (algebraMap K E) q).symm
  have : FiniteDimensional K E := Module.Finite.of_injective
    (IntermediateField.fixedField H).val.toLinearMap
    (IntermediateField.fixedField H).val.injective
  have : FiniteDimensional E M := Module.Finite.right K E M
  have : FiniteDimensional ℚ E := Module.Finite.trans K E
  have : NumberField E := NumberField.mk
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  have hfixH : (IntermediateField.fixedField H).fixingSubgroup = H :=
    IntermediateField.fixingSubgroup_fixedField H
  let eH : H ≃* (M ≃ₐ[E] M) :=
    { toFun := fun h =>
        { h.1.toRingEquiv with
          commutes' := fun x => x.2 h }
      invFun := fun σ =>
        ⟨σ.restrictScalars K, by
          have hmem : σ.restrictScalars K ∈ (IntermediateField.fixedField H).fixingSubgroup := by
            rw [IntermediateField.mem_fixingSubgroup_iff]
            intro x hx
            exact σ.commutes ⟨x, hx⟩
          rwa [hfixH] at hmem⟩
      left_inv := fun h => by ext x; rfl
      right_inv := fun σ => by ext x; rfl
      map_mul' := fun a b => by ext x; rfl }
  have heH_val : ∀ (h : H) (x : M), eH h x = h.1 x := fun _ _ => rfl
  have hdegE : Module.finrank K E = 2 := by
    have hmul : Module.finrank K E * Module.finrank E M = Module.finrank K M :=
      Module.finrank_mul_finrank K E M
    have hEM : Module.finrank E M = Nat.card H := by
      rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr eH.toEquiv]
    have hKM : Module.finrank K M = H.index * Nat.card H := by
      rw [← IsGalois.card_aut_eq_finrank, ← Subgroup.index_mul_card H]
    rw [hEM, hKM, hH] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hdimE : 4 < Module.finrank ℚ E := by
    have hmul : Module.finrank ℚ K * Module.finrank K E = Module.finrank ℚ E :=
      Module.finrank_mul_finrank ℚ K E
    rw [hdegE] at hmul
    omega
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
  exact monomial_artin_on_quadratic_field hAb4 K E M hdegE hdimE ρ H hH eH heH_val v₁ χ hχ
    hli_all hχne f hf

end Helpers

/-- Abelian Artin conjecture in scalar form over number fields of degree greater than `4`
(Hecke's theorem for faithful nontrivial characters of finite abelian extensions). -/
def H1 : Prop :=
  ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    [FiniteDimensional E L] [IsGalois E L]
    (χ : (L ≃ₐ[E] L) →* ℂ), 4 < Module.finrank ℚ E → Function.Injective χ →
    (∀ g h : L ≃ₐ[E] L, g * h = h * g) → (∃ g, χ g ≠ 1) →
    ∀ g : HeightOneSpectrum (𝓞 E) → ℂ → ℂ,
      (∀ (q : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[E] L),
        Q.IsPrime → Q.comap (algebraMap (𝓞 E) (𝓞 L)) = q.asIdeal →
        IsFrobeniusAt σ Q (Ideal.absNorm q.asIdeal) → ∀ s : ℂ,
          ((∀ τ : L ≃ₐ[E] L, IsInInertia τ Q → τ = 1) →
            g q s = (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
          ((∃ τ : L ≃ₐ[E] L, IsInInertia τ Q ∧ τ ≠ 1) →
            g q s = 1)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' q, g q s

/-- Primitive (non-monomial) two-dimensional Artin conjecture over number fields of degree
greater than `2`: no index-`2` subgroup of `Gal(M/K)` stabilizes a `1`-dimensional subspace of `ℂ²`. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)),
    2 < Module.finrank ℚ K → Function.Injective ρ → IsIrreducibleRep ρ →
    (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) → 6 ≤ Nat.card (M ≃ₐ[K] M) →
    (¬ ∃ (H : Subgroup (M ≃ₐ[K] M)) (W : Submodule ℂ (Fin 2 → ℂ)),
      H.index = 2 ∧ Module.finrank ℂ W = 1 ∧ ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1_H2_R1.H2 := by
  intro hAb4 hPrim K M _ _ _ _ _ _ _ ρ hdimK hρinj hρirr hnonab hcard6 f hf
  by_cases hmon : ∃ (H : Subgroup (M ≃ₐ[K] M)) (W : Submodule ℂ (Fin 2 → ℂ)),
      H.index = 2 ∧ Module.finrank ℂ W = 1 ∧ ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W
  · obtain ⟨H, W, hH, hW, hWstab⟩ := hmon
    exact monomial_artin_of_abelian hAb4 K M ρ hdimK hρirr H W hH hW hWstab f hf
  · exact hPrim K M ρ hdimK hρinj hρirr hnonab hcard6 hmon f hf

end OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1_H2_R1_H2_R1
