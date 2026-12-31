-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H3_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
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
Reduction `wp-artin-conjecture-l-functions.R1.H3.R1.H2.R1.H2.R1`:
Reduces the faithful irreducible `d ≥ 3` Artin conjecture over number fields `K` with
`2 < [K : ℚ]` to:
- `H1`: the abelian Artin conjecture in scalar form over number fields `E` (Hecke 1920), and
- `H2`: the non-monomial faithful irreducible `d ≥ 3` Artin conjecture over `2 < [K : ℚ]`, where
  no index-`d` subgroup of `Gal(M/K)` stabilizes a `1`-dimensional subspace of `ℂ^d`.

Inside `theorem main`, we prove unconditionally in Lean 4 the general `d`-dimensional Monomial
Artin Induction Theorem `L(s, Ind_E^K χ) = L(s, χbar)` for arbitrary (not necessarily normal)
index-`d` subgroups `H ≤ Gal(M/K)` across all ramified and unramified primes via Mackey
double-coset decomposition, block-diagonal determinants, idempotent restriction, and cyclic
companion matrix determinants.
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1_H2_R1_H2_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions
open scoped Pointwise Classical

section Helpers

-- ### Part 1: General d-Dimensional Monomial Linear Algebra & Determinants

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

/-- For an irreducible `d`-dimensional (`2 ≤ d`) representation `ρ` and an index-`d` subgroup `H`
stabilizing a `1`-dimensional subspace `W`, any left-coset section `r : G ⧸ H → G` yields an
induced basis `b c = ρ (r c) v₁` of `Fin d → ℂ` and a nontrivial character `χ : H →* ℂ`. -/
private lemma monomial_char_and_basis_gen {G : Type*} [Group G] [Fintype G]
    (d : ℕ) (hd : 2 ≤ d)
    (ρ : Representation ℂ G (Fin d → ℂ))
    (hirr : Nontrivial (Fin d → ℂ) ∧
      ∀ U : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (H : Subgroup G) (hH : H.index = d)
    (W : Submodule ℂ (Fin d → ℂ)) (hW : Module.finrank ℂ W = 1)
    (hWstab : ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W)
    (r : G ⧸ H → G) (hr : ∀ c : G ⧸ H, (r c : G ⧸ H) = c) :
    ∃ (v₁ : Fin d → ℂ) (χ : H →* ℂ) (b : Module.Basis (G ⧸ H) ℂ (Fin d → ℂ)),
      v₁ ∈ W ∧ v₁ ≠ 0 ∧
      (∀ h : H, ρ h v₁ = χ h • v₁) ∧
      (∀ c : G ⧸ H, b c = ρ (r c) v₁) ∧
      (∃ h : H, χ h ≠ 1) := by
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
  have hcoset_mul : ∀ (g : G) (c : G ⧸ H), (r (g • c))⁻¹ * g * r c ∈ H := by
    intro g c
    have h1 : ((r (g • c) : G) : G ⧸ H) = ((g * r c : G) : G ⧸ H) := by
      rw [hr (g • c)]
      conv_lhs => rw [← hr c]
      rfl
    have h2 : (r (g • c))⁻¹ * (g * r c) ∈ H := (QuotientGroup.eq).mp h1
    simpa [mul_assoc] using h2
  have hact_gen : ∀ (g : G) (c : G ⧸ H),
      ρ g (ρ (r c) v₁) = χ ⟨(r (g • c))⁻¹ * g * r c, hcoset_mul g c⟩ • ρ (r (g • c)) v₁ := by
    intro g c
    have hmul : g * r c = r (g • c) * ((r (g • c))⁻¹ * g * r c) := by group
    change (ρ g * ρ (r c)) v₁ = _
    rw [← map_mul, hmul, map_mul, Module.End.mul_apply,
      hχ_act ⟨(r (g • c))⁻¹ * g * r c, hcoset_mul g c⟩, map_smul]
  let fvec : G ⧸ H → (Fin d → ℂ) := fun c => ρ (r c) v₁
  let U : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ (Set.range fvec)
  have hU_inv : ∀ g : G, ∀ v ∈ U, ρ g v ∈ U := by
    intro g v hv
    refine Submodule.span_induction (p := fun u _ => ρ g u ∈ U) ?_ ?_ ?_ ?_ hv
    · rintro u ⟨c, rfl⟩
      dsimp only [fvec]
      rw [hact_gen g c]
      exact U.smul_mem _ (Submodule.subset_span ⟨g • c, rfl⟩)
    · simp
    · intro u₁ u₂ _ _ hu₁ hu₂; rw [map_add]; exact U.add_mem hu₁ hu₂
    · intro a u _ hu; rw [map_smul]; exact U.smul_mem a hu
  let c1 : G ⧸ H := QuotientGroup.mk (1 : G)
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    have hr1 : r c1 ∈ H := by
      have h1 : (r c1)⁻¹ * 1 ∈ H := (QuotientGroup.eq).mp (hr c1)
      simpa using H.inv_mem h1
    have hv : ρ (r c1) v₁ ∈ (⊥ : Submodule ℂ (Fin d → ℂ)) :=
      hbot ▸ Submodule.subset_span ⟨c1, rfl⟩
    rw [Submodule.mem_bot, hχ_act ⟨r c1, hr1⟩, smul_eq_zero] at hv
    rcases hv with hχ0 | hv0
    · have h1 := norm_char_eq_one χ ⟨r c1, hr1⟩
      rw [hχ0, norm_zero] at h1
      norm_num at h1
    · exact hv₁0 hv0
  have hU_top : U = ⊤ := (hirr.2 U hU_inv).resolve_left hU_ne_bot
  have hcard_quot : Fintype.card (G ⧸ H) = d := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH]
  have hfin_eq : Fintype.card (G ⧸ H) = Module.finrank ℂ (Fin d → ℂ) := by
    rw [hcard_quot, Module.finrank_fin_fun]
  have hli : LinearIndependent ℂ fvec :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by
      change Fintype.card (G ⧸ H) = Module.finrank ℂ U
      rw [hU_top, finrank_top, hfin_eq])
  let b : Module.Basis (G ⧸ H) ℂ (Fin d → ℂ) := Module.Basis.mk hli (le_of_eq hU_top.symm)
  have hb_apply : ∀ c : G ⧸ H, b c = ρ (r c) v₁ := fun c => by simp [b, fvec]
  have hχ_ne : ∃ h : H, χ h ≠ 1 := by
    by_contra hall
    push Not at hall
    let v₀ : Fin d → ℂ := ∑ c : G ⧸ H, b c
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun u => b.repr u c1) h0
      simp only [v₀, map_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finsetSum,
        Finset.sum_apply, Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcoord
      exact one_ne_zero hcoord
    have hv₀_fix : ∀ g : G, ρ g v₀ = v₀ := by
      intro g
      dsimp only [v₀]
      rw [map_sum]
      have hterm : ∀ c : G ⧸ H, ρ g (b c) = b (g • c) := fun c => by
        rw [hb_apply, hb_apply, hact_gen g c, hall, one_smul]
      simp_rw [hterm]
      exact Equiv.sum_comp (MulAction.toPerm g) b
    let L : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ {v₀}
    have hL_inv : ∀ g : G, ∀ v ∈ L, ρ g v ∈ L := by
      intro g v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨a, rfl⟩ := hv
      rw [map_smul, hv₀_fix g]
      exact L.smul_mem a (Submodule.subset_span (Set.mem_singleton v₀))
    rcases hirr.2 L hL_inv with hbot | htop
    · have : v₀ ∈ (⊥ : Submodule ℂ (Fin d → ℂ)) := hbot ▸ Submodule.subset_span (Set.mem_singleton v₀)
      exact hv₀_ne ((Submodule.mem_bot ℂ).mp this)
    · have h1 : Module.finrank ℂ L = 1 := finrank_span_singleton hv₀_ne
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
  exact ⟨v₁, χ, b, hv₁W, hv₁0, hχ_act, hb_apply, hχ_ne⟩

/-- Block-diagonal determinant over an arbitrary finite partition `π : α → β`. -/
private lemma det_block_diagonal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (π : α → β) (M : Matrix α α ℂ)
    (hblock : ∀ i j : α, π i ≠ π j → M i j = 0) :
    M.det = ∏ y : β, (M.submatrix (fun i : {a : α // π a = y} => i.1)
      (fun i : {a : α // π a = y} => i.1)).det := by
  have hstep : ∀ S : Finset β,
      (M.submatrix (fun i : {a : α // π a ∈ S} => i.1)
        (fun i : {a : α // π a ∈ S} => i.1)).det =
      ∏ y ∈ S, (M.submatrix (fun i : {a : α // π a = y} => i.1)
        (fun i : {a : α // π a = y} => i.1)).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      have : IsEmpty {a : α // π a ∈ (∅ : Finset β)} := ⟨fun ⟨_, h⟩ => Finset.notMem_empty _ h⟩
      exact Matrix.det_isEmpty
    | insert y T hyT ih =>
      rw [Finset.prod_insert hyT, ← ih]
      let e : {a : α // π a ∈ insert y T} ≃ {a : α // π a = y} ⊕ {a : α // π a ∈ T} :=
        { toFun := fun ⟨a, ha⟩ =>
            if h : π a = y then Sum.inl ⟨a, h⟩
            else Sum.inr ⟨a, (Finset.mem_insert.mp ha).resolve_left h⟩
          invFun := fun x => match x with
            | Sum.inl ⟨a, h⟩ => ⟨a, Finset.mem_insert.mpr (Or.inl h)⟩
            | Sum.inr ⟨a, h⟩ => ⟨a, Finset.mem_insert.mpr (Or.inr h)⟩
          left_inv := fun ⟨a, ha⟩ => by by_cases h : π a = y <;> simp [h]
          right_inv := fun x => by
            cases x with
            | inl a => simp [a.2]
            | inr a =>
              have hne : π a.1 ≠ y := fun h => hyT (h ▸ a.2)
              simp [hne] }
      let A := M.submatrix (fun i : {a : α // π a = y} => i.1) (fun i : {a : α // π a = y} => i.1)
      let D := M.submatrix (fun i : {a : α // π a ∈ T} => i.1) (fun i : {a : α // π a ∈ T} => i.1)
      let M' := M.submatrix (fun i : {a : α // π a ∈ insert y T} => i.1)
        (fun i : {a : α // π a ∈ insert y T} => i.1)
      have hre : Matrix.reindex e e M' = Matrix.fromBlocks A 0 0 D := by
        ext i j
        cases i with
        | inl i =>
          cases j with
          | inl j => simp [M', A, e]
          | inr j =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
              Matrix.zero_apply]
            apply hblock
            intro heq
            change π i.1 = π j.1 at heq
            have : y ∈ T := by rw [← i.2, heq]; exact j.2
            exact hyT this
        | inr i =>
          cases j with
          | inl j =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply]
            apply hblock
            intro heq
            change π i.1 = π j.1 at heq
            have : y ∈ T := by rw [← j.2, ← heq]; exact i.2
            exact hyT this
          | inr j => simp [M', D, e]
      rw [← Matrix.det_reindex_self e M', hre, Matrix.det_fromBlocks_zero₁₂]
  have huniv := hstep Finset.univ
  let eAll : α ≃ {a : α // π a ∈ (Finset.univ : Finset β)} :=
    { toFun := fun a => ⟨a, Finset.mem_univ _⟩
      invFun := fun a => a.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hre : Matrix.reindex eAll eAll M =
      M.submatrix (fun i : {a : α // π a ∈ (Finset.univ : Finset β)} => i.1)
        (fun i : {a : α // π a ∈ (Finset.univ : Finset β)} => i.1) := by
    ext i j; rfl
  rw [← Matrix.det_reindex_self eAll M, hre, huniv]

/-- Determinant of the `k × k` cyclic companion matrix `I - t C_λ` equals `1 - t^k λ`. -/
private lemma det_cyclic_companion (k : ℕ) (hk : 0 < k) (t lam : ℂ) :
    (Matrix.of fun i j : Fin k =>
      (if i = j then (1 : ℂ) else 0) -
        t * (if j.val + 1 = i.val then 1 else if j.val + 1 = k ∧ i.val = 0 then lam else 0)).det =
      1 - t ^ k * lam := by
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ n =>
    cases n with
    | zero =>
      rw [Matrix.det_fin_one]
      simp
    | succ m =>
      let N : ℕ := m + 2
      let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j : Fin N =>
        (if i = j then (1 : ℂ) else 0) -
          t * (if j.val + 1 = i.val then 1 else if j.val + 1 = N ∧ i.val = 0 then lam else 0)
      change M.det = 1 - t ^ N * lam
      rw [Matrix.det_succ_row_zero]
      have hterm0 : M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det = 1 := by
        have hM00 : M 0 0 = 1 := by simp [M, N]
        have htri : (M.submatrix Fin.succ (Fin.succAbove 0)).IsLowerTriangular := by
          intro i j hij
          have hij' : i.val < j.val := hij
          simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ]
          have hne : i.succ ≠ j.succ := (Fin.succ_injective _).ne (Fin.lt_def.mpr hij').ne
          have hne1 : j.val + 1 ≠ i.val := by omega
          simp [hne, hne1]
        have hdet1 : (M.submatrix Fin.succ (Fin.succAbove 0)).det = 1 := by
          rw [Matrix.det_of_isLowerTriangular _ htri]
          refine Finset.prod_eq_one fun i _ => ?_
          simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ]
          simp
        rw [hM00, hdet1, mul_one]
      have htermLast : (-1 : ℂ) ^ (Fin.last (m + 1) : ℕ) * M 0 (Fin.last (m + 1)) *
          (M.submatrix Fin.succ (Fin.succAbove (Fin.last (m + 1)))).det = -(t ^ N * lam) := by
        have hM0L : M 0 (Fin.last (m + 1)) = -(t * lam) := by
          simp only [M, N, Matrix.of_apply, Fin.val_zero, Fin.val_last]
          have h0ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [h0ne]
        have htri : (M.submatrix Fin.succ (Fin.succAbove (Fin.last (m + 1)))).IsUpperTriangular := by
          intro i j hij
          have hij' : j.val < i.val := hij
          simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.succAbove_last, Fin.val_succ,
            Fin.val_castSucc]
          have hne : i.succ ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne1 : j.val ≠ i.val := by omega
          simp [hne, hne1]
        have hdetL : (M.submatrix Fin.succ (Fin.succAbove (Fin.last (m + 1)))).det = (-t) ^ (m + 1) := by
          rw [Matrix.det_of_isUpperTriangular htri]
          have hdiag : ∀ i : Fin (m + 1),
              (M.submatrix Fin.succ (Fin.succAbove (Fin.last (m + 1)))) i i = -t := by
            intro i
            simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.succAbove_last, Fin.val_succ,
              Fin.val_castSucc]
            have hne : i.succ ≠ i.castSucc := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [hne]
          rw [Finset.prod_congr rfl fun i _ => hdiag i]
          simp
        rw [hM0L, hdetL, Fin.val_last]
        have hpow : (-1 : ℂ) ^ (m + 1) * -(t * lam) * (-t) ^ (m + 1) = -(t ^ (m + 2) * lam) := by
          rw [neg_eq_neg_one_mul t, mul_pow]
          have hsq : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc (-1 : ℂ) ^ (m + 1) * -(t * lam) * ((-1 : ℂ) ^ (m + 1) * t ^ (m + 1))
              = -(((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) * (t * t ^ (m + 1)) * lam) := by ring
            _ = -(1 * (t * t ^ (m + 1)) * lam) := by rw [hsq]
            _ = -(t ^ (m + 2) * lam) := by rw [one_mul, ← pow_succ']
        exact hpow
      have hother : ∀ j : Fin N, j ≠ 0 → j ≠ Fin.last (m + 1) →
          (-1 : ℂ) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ (Fin.succAbove j)).det = 0 := by
        intro j hj0 hjL
        have hM0j : M 0 j = 0 := by
          simp only [M, Matrix.of_apply, Fin.val_zero]
          have h0ne : (0 : Fin N) ≠ j := hj0.symm
          have hneN : j.val + 1 ≠ N := by
            intro h
            apply hjL
            apply Fin.ext
            simp only [Fin.val_last]
            omega
          simp [h0ne, hneN]
        rw [hM0j, mul_zero, zero_mul]
      have h0neL : (0 : Fin N) ≠ Fin.last (m + 1) := by
        intro h; have := congrArg Fin.val h; simp [N] at this
      have hsum : ∑ j : Fin N, (-1 : ℂ) ^ (j : ℕ) * M 0 j *
          (M.submatrix Fin.succ (Fin.succAbove j)).det =
          (1 : ℂ) + -(t ^ N * lam) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0neL.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin N)).erase (Fin.last (m + 1)),
            (-1 : ℂ) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ (Fin.succAbove j)).det = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          exact hother j hj.2.1 hj.1
        rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hterm0, htermLast]
      rw [hsum, ← sub_eq_add_neg]

/-- For a commuting idempotent `e` (`e ∘ e = e`, `A ∘ e = e ∘ A`), `det (1 - t (A ∘ e))` equals
`det (1 - t A|_{range e})`. -/
private lemma det_one_sub_smul_comp_idemp {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A e : V →ₗ[ℂ] V)
    (he : e ∘ₗ e = e) (t : ℂ)
    (hA_range : ∀ v ∈ LinearMap.range e, A v ∈ LinearMap.range e) :
    LinearMap.det (1 - t • (A ∘ₗ e)) =
      LinearMap.det (1 - t • (A.restrict hA_range)) := by
  let U : Submodule ℂ V := LinearMap.range e
  let K : Submodule ℂ V := LinearMap.ker e
  have hcompl : IsCompl U K := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot, U, K, LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨w, rfl⟩, h0⟩
        have h1 : e (e w) = e w := congrArg (fun f : V →ₗ[ℂ] V => f w) he
        rwa [← h1]
      · rintro rfl; exact ⟨⟨0, map_zero e⟩, map_zero e⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = e v + (v - e v) := by abel
      rw [hv]
      apply Submodule.add_mem_sup
      · exact ⟨v, rfl⟩
      · rw [LinearMap.mem_ker, map_sub]
        have h1 : e (e v) = e v := congrArg (fun f : V →ₗ[ℂ] V => f v) he
        rw [h1, sub_self]
  let bU := Module.Basis.ofVectorSpace ℂ U
  let bK := Module.Basis.ofVectorSpace ℂ K
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℂ U) := Fintype.ofFinite _
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℂ K) := Fintype.ofFinite _
  let eSum : (U × K) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl U K hcompl
  let bV : Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ U ⊕ Module.Basis.ofVectorSpaceIndex ℂ K) ℂ V :=
    (bU.prod bK).map eSum
  let T : V →ₗ[ℂ] V := 1 - t • (A ∘ₗ e)
  let TU : U →ₗ[ℂ] U := 1 - t • (A.restrict hA_range)
  have hTU_eq : ∀ u : U, T u.1 = (TU u).1 := by
    intro u
    obtain ⟨w, hw⟩ := u.2
    have heu : e u.1 = u.1 := by
      rw [← hw]
      exact congrArg (fun f : V →ₗ[ℂ] V => f w) he
    simp only [T, TU, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, heu, Submodule.coe_sub, Submodule.coe_smul, LinearMap.restrict_apply]
  have hTK_eq : ∀ k : K, T k.1 = k.1 := by
    intro k
    have hek : e k.1 = 0 := k.2
    simp only [T, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hek, map_zero, smul_zero, sub_zero]
  have hmat : LinearMap.toMatrix bV bV T =
      Matrix.fromBlocks (LinearMap.toMatrix bU bU TU) 0 0 1 := by
    ext i j
    cases j with
    | inl j =>
      have hbvj : bV (Sum.inl j) = (bU j).1 := by
        have h1 : (bU.prod bK) (Sum.inl j) = (bU j, 0) :=
          Prod.ext (Module.Basis.prod_apply_inl_fst bU bK j)
            (Module.Basis.prod_apply_inl_snd bU bK j)
        change eSum ((bU.prod bK) (Sum.inl j)) = (bU j).1
        rw [h1]
        exact add_zero (bU j).1
      have hT : T (bV (Sum.inl j)) = eSum (TU (bU j), 0) := by
        rw [hbvj, hTU_eq (bU j)]
        exact (add_zero (TU (bU j)).1).symm
      rw [LinearMap.toMatrix_apply, hT, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]
      cases i with
      | inl i =>
        rw [Module.Basis.prod_repr_inl]
        simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      | inr i =>
        rw [Module.Basis.prod_repr_inr]
        simp
    | inr j =>
      have hbvj : bV (Sum.inr j) = (bK j).1 := by
        have h1 : (bU.prod bK) (Sum.inr j) = (0, bK j) :=
          Prod.ext (Module.Basis.prod_apply_inr_fst bU bK j)
            (Module.Basis.prod_apply_inr_snd bU bK j)
        change eSum ((bU.prod bK) (Sum.inr j)) = (bK j).1
        rw [h1]
        exact zero_add (bK j).1
      have hT : T (bV (Sum.inr j)) = eSum (0, bK j) := by
        rw [hbvj, hTK_eq (bK j)]
        exact (zero_add (bK j).1).symm
      rw [LinearMap.toMatrix_apply, hT, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]
      cases i with
      | inl i =>
        rw [Module.Basis.prod_repr_inl]
        simp
      | inr i =>
        rw [Module.Basis.prod_repr_inr, bK.repr_self, Finsupp.single_apply]
        simp [Matrix.one_apply, eq_comm]
  rw [← LinearMap.det_toMatrix bV, hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    LinearMap.det_toMatrix bU]

/-- Determinant of `1 - t • B` on a `k`-dimensional cyclic shift space `U` with wraparound scalar `lam`. -/
private lemma det_one_sub_smul_cyclic {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (k : ℕ) (hk : 0 < k)
    (w : Module.Basis (Fin k) ℂ U) (B : U →ₗ[ℂ] U) (t lam : ℂ)
    (hshift : ∀ (j : Fin k) (hj : j.val + 1 < k), B (w j) = w ⟨j.val + 1, hj⟩)
    (hwrap : B (w ⟨k - 1, Nat.sub_lt hk one_pos⟩) = lam • w ⟨0, hk⟩) :
    LinearMap.det (1 - t • B) = 1 - t ^ k * lam := by
  rw [← LinearMap.det_toMatrix w]
  have hmat : LinearMap.toMatrix w w (1 - t • B) =
      Matrix.of fun i j : Fin k =>
        (if i = j then (1 : ℂ) else 0) -
          t * (if j.val + 1 = i.val then 1 else if j.val + 1 = k ∧ i.val = 0 then lam else 0) := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, w.repr_self,
      Finsupp.single_apply, Matrix.of_apply]
    have h1 : (if j = i then (1 : ℂ) else 0) = if i = j then (1 : ℂ) else 0 := by
      by_cases h : i = j <;> simp [h, eq_comm]
    rw [h1]
    congr 2
    by_cases hj : j.val + 1 < k
    · rw [hshift j hj, w.repr_self, Finsupp.single_apply]
      have hne_k : j.val + 1 ≠ k := hj.ne
      by_cases hji : j.val + 1 = i.val
      · rw [if_pos (Fin.ext hji), if_pos hji]
      · rw [if_neg (fun h => hji (congrArg Fin.val h)), if_neg hji, if_neg (fun h => hne_k h.1)]
    · have hjk : j.val + 1 = k := by have := j.isLt; omega
      have hjeq : j = ⟨k - 1, Nat.sub_lt hk one_pos⟩ := Fin.ext (by dsimp only; omega)
      subst hjeq
      rw [hwrap, map_smul, Finsupp.smul_apply, smul_eq_mul, w.repr_self, Finsupp.single_apply]
      have hne_i : (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).val + 1 ≠ i.val := by
        have := i.isLt; dsimp only; omega
      by_cases hi0 : i.val = 0
      · have hieq : (⟨0, hk⟩ : Fin k) = i := Fin.ext hi0.symm
        rw [if_pos hieq, mul_one, if_neg hne_i, if_pos ⟨hjk, hi0⟩]
      · have hine : (⟨0, hk⟩ : Fin k) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
        rw [if_neg hine, mul_zero, if_neg hne_i, if_neg (fun h => hi0 h.2)]
  rw [hmat]
  exact det_cyclic_companion k hk t lam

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


-- ### Part 3: Universal d-Dimensional Mackey Double-Coset Fiber Matching

private lemma frob_generates_decomp_quot_inertia (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver 𝔭.asIdeal]
    (σ : M ≃ₐ[K] M) (hσ : IsFrobeniusAt σ Q (Ideal.absNorm 𝔭.asIdeal)) :
    ∀ d : M ≃ₐ[K] M, d • Q = Q → ∃ (m : ℕ) (τ : M ≃ₐ[K] M), IsInInertia τ Q ∧ d = σ ^ m * τ := by
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : IsGaloisGroup (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) K M
  have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite (𝓞 M ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ_ne
  let _ : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  let _ : Fintype (𝓞 M ⧸ Q) := Fintype.ofFinite _
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 M ⧸ Q) := Ideal.Quotient.field Q
  have hNp_pos : 0 < Ideal.absNorm 𝔭.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_pos
  have hNp_card : Fintype.card (𝓞 K ⧸ 𝔭.asIdeal) = Ideal.absNorm 𝔭.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hσstab : σ • Q = Q := (isFrobeniusAt_stabilizes σ Q _ hNp_pos hσ).1
  let fr : (𝓞 M ⧸ Q) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ Q) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ Q)
  have hσ_map : Ideal.Quotient.stabilizerHom Q 𝔭.asIdeal (M ≃ₐ[K] M) ⟨σ, hσstab⟩ = fr := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.stabilizerHom_apply]
    change Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x) ^ Fintype.card (𝓞 K ⧸ 𝔭.asIdeal)
    rw [hNp_card, ← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact (isFrobeniusAt_iff_quot_eq σ Q _).mp hσ x
  -- Show fr generates the finite-field Galois group Aut_{𝓞 K / 𝔭}(𝓞 M / Q)
  let qN : ℕ := Fintype.card (𝓞 K ⧸ 𝔭.asIdeal)
  let n : ℕ := Module.finrank (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ Q)
  have hqN_gt1 : 1 < qN := Fintype.one_lt_card
  have hn_pos : 0 < n := Module.finrank_pos
  have hcard_M : Fintype.card (𝓞 M ⧸ Q) = qN ^ n :=
    Module.card_eq_pow_finrank (K := 𝓞 K ⧸ 𝔭.asIdeal) (V := 𝓞 M ⧸ Q)
  have hfr_pow : ∀ (m : ℕ) (y : 𝓞 M ⧸ Q), (fr ^ m) y = y ^ (qN ^ m) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change (y ^ qN ^ m) ^ qN = y ^ qN ^ (m + 1)
      rw [← pow_mul, ← pow_succ]
  have hfr_ord : orderOf fr = n := by
    have hfr_n : fr ^ n = 1 := by
      apply AlgEquiv.ext
      intro y
      rw [hfr_pow, AlgEquiv.one_apply, ← hcard_M]
      exact FiniteField.pow_card y
    have hdvd : orderOf fr ∣ n := orderOf_dvd_of_pow_eq_one hfr_n
    have hle : orderOf fr ≤ n := Nat.le_of_dvd hn_pos hdvd
    by_contra hne
    have hlt : orderOf fr < n := lt_of_le_of_ne hle hne
    let k := orderOf fr
    have hk_pos : 0 < k := orderOf_pos fr
    have hfr_k : fr ^ k = 1 := pow_orderOf_eq_one fr
    have hall : ∀ y : 𝓞 M ⧸ Q, y ^ (qN ^ k) - y = 0 := fun y => by
      have h1 := congrArg (fun φ : (𝓞 M ⧸ Q) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ Q) => φ y) hfr_k
      rw [hfr_pow, AlgEquiv.one_apply] at h1
      exact sub_eq_zero.mpr h1
    let poly : Polynomial (𝓞 M ⧸ Q) := Polynomial.X ^ (qN ^ k) - Polynomial.X
    have hdeg : poly.natDegree = qN ^ k := by
      have hgt : 1 < qN ^ k := one_lt_pow₀ hqN_gt1 hk_pos.ne'
      dsimp only [poly]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hgt
    have hpoly0 : poly ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hdeg, Polynomial.natDegree_zero] at this
      exact (pow_pos (by omega : 0 < qN) k).ne' this
    have hsub : (Finset.univ : Finset (𝓞 M ⧸ Q)).val ⊆ poly.roots := by
      intro y _
      rw [Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def]
      simpa [poly] using hall y
    have hcard_le : Fintype.card (𝓞 M ⧸ Q) ≤ qN ^ k := by
      have h1 := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset (𝓞 M ⧸ Q)).nodup).mpr hsub)
      have h2 := Polynomial.card_roots' poly
      rw [hdeg] at h2
      exact le_trans h1 h2
    rw [hcard_M] at hcard_le
    have hpow_lt : qN ^ k < qN ^ n := Nat.pow_lt_pow_right hqN_gt1 hlt
    omega
  have hAut_card : Nat.card ((𝓞 M ⧸ Q) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ Q)) = n := by
    have : IsGalois (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ Q) := inferInstance
    exact IsGalois.card_aut_eq_finrank (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ Q)
  have htop : Subgroup.zpowers fr = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hfr_ord, hAut_card]
  intro d hd
  have hmem : Ideal.Quotient.stabilizerHom Q 𝔭.asIdeal (M ≃ₐ[K] M) ⟨d, hd⟩ ∈ Subgroup.zpowers fr := by
    rw [htop]; trivial
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨z, hz⟩ := hmem
  let m : ℕ := (z % (n : ℤ)).toNat
  have hpow_eq : fr ^ m = fr ^ z := by
    have hmod : fr ^ (z % (n : ℤ)) = fr ^ z := by
      have hdiv : (n : ℤ) * (z / (n : ℤ)) + z % (n : ℤ) = z := Int.mul_ediv_add_emod z (n : ℤ)
      have hfn : fr ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← hfr_ord, pow_orderOf_eq_one]
      conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hfn, one_zpow, one_mul]
    have hnn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hn_pos.ne')
    rw [← hmod, ← zpow_natCast, Int.toNat_of_nonneg hnn]
  refine ⟨m, (σ ^ m)⁻¹ * d, ?_, by group⟩
  rw [isInInertia_iff_quot_eq]
  intro x
  have hm_stab : σ ^ m ∈ MulAction.stabilizer (M ≃ₐ[K] M) Q := Subgroup.pow_mem _ hσstab m
  have hτ_stab : (σ ^ m)⁻¹ * d ∈ MulAction.stabilizer (M ≃ₐ[K] M) Q :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hm_stab) hd
  have hhom : Ideal.Quotient.stabilizerHom Q 𝔭.asIdeal (M ≃ₐ[K] M) ⟨(σ ^ m)⁻¹ * d, hτ_stab⟩ = 1 := by
    have hsplit : (⟨(σ ^ m)⁻¹ * d, hτ_stab⟩ : MulAction.stabilizer (M ≃ₐ[K] M) Q) =
        (⟨σ, hσstab⟩ ^ m)⁻¹ * ⟨d, hd⟩ := Subtype.ext rfl
    rw [hsplit, map_mul, map_inv, map_pow, hσ_map, hpow_eq, hz, inv_mul_cancel]
  have h1 := congrArg (fun φ : (𝓞 M ⧸ Q) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ Q) =>
    φ (Ideal.Quotient.mk Q x)) hhom
  rw [Ideal.Quotient.stabilizerHom_apply] at h1
  change Ideal.Quotient.mk Q (((σ ^ m)⁻¹ * d) • x) = Ideal.Quotient.mk Q x at h1
  rwa [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h1

/-- Single `D`-orbit arithmetic structure: for any `g₀ ∈ Gal(M/K)`, let `Q' = g₀⁻¹ • Q` and
`𝔮 = Q' ∩ 𝓞 E`, `k = f(𝔮 / 𝔭)`. Then `0 < k`, `N 𝔮 = N 𝔭 ^ k`, there exists `τ₀ ∈ I` with
`σ^k τ₀ ∈ g₀ H g₀⁻¹` giving a Frobenius at `Q'` over `𝔮`, and the `I`-orbits inside `D • (g₀ H)`
are precisely indexed without repetition by `j : Fin k` via `(σ^j * τ) • (g₀ H)`. -/
private lemma orbit_frob_and_inertia_deg (K E M : Type) [Field K] [Field E] [Field M]
    [NumberField K] [NumberField E] [NumberField M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    [FiniteDimensional K E] [FiniteDimensional E M] [FiniteDimensional K M]
    [IsGalois K M] [IsGalois E M]
    (H : Subgroup (M ≃ₐ[K] M)) (eH : H ≃* (M ≃ₐ[E] M))
    (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver 𝔭.asIdeal]
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ : M ≃ₐ[K] M, τ ∈ I ↔ IsInInertia τ Q)
    (σ : M ≃ₐ[K] M) (hσ : IsFrobeniusAt σ Q (Ideal.absNorm 𝔭.asIdeal))
    (g₀ : M ≃ₐ[K] M) :
    let Q' : Ideal (𝓞 M) := g₀⁻¹ • Q
    let qI : Ideal (𝓞 E) := Q'.comap (algebraMap (𝓞 E) (𝓞 M))
    let k : ℕ := qI.inertiaDeg (𝓞 K)
    0 < k ∧
    Ideal.absNorm qI = Ideal.absNorm 𝔭.asIdeal ^ k ∧
    (∃ (τ₀ : M ≃ₐ[K] M) (_ : τ₀ ∈ I) (hmem : g₀⁻¹ * (σ ^ k * τ₀) * g₀ ∈ H),
      IsFrobeniusAt (eH ⟨g₀⁻¹ * (σ ^ k * τ₀) * g₀, hmem⟩) Q' (Ideal.absNorm qI)) ∧
    (∀ (j₁ j₂ : Fin k) (τ : M ≃ₐ[K] M), τ ∈ I →
      (σ ^ j₁.val * τ) • (g₀ : (M ≃ₐ[K] M) ⧸ H) = (σ ^ j₂.val) • (g₀ : (M ≃ₐ[K] M) ⧸ H) →
      j₁ = j₂) ∧
    (∀ d : M ≃ₐ[K] M, d • Q = Q →
      ∃ (j : Fin k) (τ : M ≃ₐ[K] M), τ ∈ I ∧
        d • (g₀ : (M ≃ₐ[K] M) ⧸ H) = (σ ^ j.val * τ) • (g₀ : (M ≃ₐ[K] M) ⧸ H)) := by
  dsimp only
  let Q' : Ideal (𝓞 M) := g₀⁻¹ • Q
  let qI : Ideal (𝓞 E) := Q'.comap (algebraMap (𝓞 E) (𝓞 M))
  let k : ℕ := qI.inertiaDeg (𝓞 K)
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : IsGaloisGroup (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) K M
  have : IsGaloisGroup (M ≃ₐ[E] M) (𝓞 E) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[E] M) (𝓞 E) (𝓞 M) E M
  have hQ'_prime : Q'.IsPrime :=
    Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (M ≃ₐ[K] M) (𝓞 M) g₀⁻¹)
  have hQ'_over_p : Q'.LiesOver 𝔭.asIdeal := ⟨by
    ext x
    change x ∈ 𝔭.asIdeal ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ g₀⁻¹ • Q
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have hfix : g₀ • algebraMap (𝓞 K) (𝓞 M) x = algebraMap (𝓞 K) (𝓞 M) x := by
      apply Subtype.ext
      change g₀ (algebraMap K M (x : K)) = algebraMap K M (x : K)
      exact g₀.commutes (x : K)
    rw [hfix]
    exact SetLike.ext_iff.mp (Ideal.over_def Q 𝔭.asIdeal) x⟩
  have : Q'.IsPrime := hQ'_prime
  have : Q'.LiesOver 𝔭.asIdeal := hQ'_over_p
  have : Q'.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q' 𝔭.asIdeal
  have : qI.IsPrime := Ideal.IsPrime.comap _
  have : qI.LiesOver 𝔭.asIdeal := ⟨by
    change 𝔭.asIdeal = (Q'.comap (algebraMap (𝓞 E) (𝓞 M))).comap (algebraMap (𝓞 K) (𝓞 E))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 E) (𝓞 M)).comp (algebraMap (𝓞 K) (𝓞 E)) = algebraMap (𝓞 K) (𝓞 M) :=
      RingHom.ext fun x => by
        apply Subtype.ext
        change algebraMap E M (algebraMap K E (x : K)) = algebraMap K M (x : K)
        exact (IsScalarTower.algebraMap_apply K E M (x : K)).symm
    rw [hcomp]
    exact Ideal.over_def Q' 𝔭.asIdeal⟩
  have : Q'.LiesOver qI := ⟨rfl⟩
  have : qI.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal qI 𝔭.asIdeal
  have hqI_ne : qI ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot qI
  have hk_pos : 0 < k := qI.inertiaDeg_pos (𝓞 K)
  have habs_qI : Ideal.absNorm qI = Ideal.absNorm 𝔭.asIdeal ^ k := by
    dsimp only [k]
    rw [← Ideal.inertiaDeg'_eq_inertiaDeg (p := 𝔭.asIdeal) (q := qI)]
    exact Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver qI 𝔭.asIdeal 𝔭.isPrime 𝔭.ne_bot
  have hNp_pos : 0 < Ideal.absNorm 𝔭.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
    exact Nat.card_pos
  have hσ_sn := isFrobeniusAt_stabilizes σ Q _ hNp_pos hσ
  have hσ_stab : σ • Q = Q := hσ_sn.1
  have hσ_normI : ∀ τ ∈ I, σ⁻¹ * τ * σ ∈ I := fun τ hτ => (hI _).mpr (hσ_sn.2 τ ((hI τ).mp hτ))
  have hI_le_D : ∀ τ ∈ I, τ • Q = Q := by
    intro τ hτ
    have hτ' := (hI τ).mp hτ
    rw [isInInertia_iff_quot_eq] at hτ'
    have hle : τ • Q ≤ Q := by
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      have h1 := hτ' (τ⁻¹ • y)
      rw [smul_inv_smul] at h1
      have : y = (y - τ⁻¹ • y) + τ⁻¹ • y := by ring
      rw [this]; exact Q.add_mem h1 hy
    apply le_antisymm hle
    have hinv_le : τ⁻¹ • Q ≤ Q := by
      have hτinv := (hI τ⁻¹).mp (I.inv_mem hτ)
      rw [isInInertia_iff_quot_eq] at hτinv
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at hy
      have h1 := hτinv (τ • y)
      rw [inv_smul_smul] at h1
      have : y = (y - τ • y) + τ • y := by ring
      rw [this]; exact Q.add_mem h1 hy
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hinv_le (Ideal.smul_mem_pointwise_smul _ _ _ hy)
  -- Compute cardinalities of D, I, D_E, I_E via Galois theory
  let D : Subgroup (M ≃ₐ[K] M) := MulAction.stabilizer (M ≃ₐ[K] M) Q
  let D_E : Subgroup (M ≃ₐ[E] M) := MulAction.stabilizer (M ≃ₐ[E] M) Q'
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite (𝓞 E ⧸ qI) := Ring.HasFiniteQuotients.finiteQuotient hqI_ne
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 E ⧸ qI) := Ideal.Quotient.field qI
  have hI_eq_inertia : I = Q.inertia (M ≃ₐ[K] M) := by
    ext τ; rw [hI, isInInertia_iff_quot_eq]; rfl
  have hcard_D : Nat.card D = Nat.card I * Q.inertiaDeg (𝓞 K) := by
    rw [hI_eq_inertia]
    exact Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := M ≃ₐ[K] M) 𝔭.asIdeal Q
  have hcard_DE : Nat.card D_E = Nat.card (Q'.inertia (M ≃ₐ[E] M)) * Q'.inertiaDeg (𝓞 E) :=
    Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := M ≃ₐ[E] M) qI Q'
  have htower : k * Q'.inertiaDeg (𝓞 E) = Q.inertiaDeg (𝓞 K) := by
    dsimp only [k]
    have h1 := Ideal.inertiaDeg_tower (R := 𝓞 K) qI Q'
    have h2 : Q'.inertiaDeg (𝓞 K) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDeg_eq_of_isGaloisGroup 𝔭.asIdeal Q' Q (M ≃ₐ[K] M)
    rw [← h2, h1]
  -- Subgroup S_D = {d ∈ D | d ∈ I * (D ∩ g₀ H g₀⁻¹)}, i.e. elements of D stabilizing the I-orbit I • (g₀ H)
  let Hconj : Subgroup (M ≃ₐ[K] M) := H.map (MulAut.conj g₀).toMonoidHom
  have hHconj_mem : ∀ x : M ≃ₐ[K] M, x ∈ Hconj ↔ g₀⁻¹ * x * g₀ ∈ H := fun x => by
    simp only [Hconj, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨h, hh, rfl⟩; simpa [mul_assoc] using hh
    · intro hx; exact ⟨g₀⁻¹ * x * g₀, hx, by group⟩
  let D_H : Subgroup (M ≃ₐ[K] M) := D ⊓ Hconj
  let I_H : Subgroup (M ≃ₐ[K] M) := I ⊓ Hconj
  -- Bijection D_H ≃ D_E and I_H ≃ Q'.inertia (M ≃ₐ[E] M)
  have hcard_DH : Nat.card D_H = Nat.card D_E := by
    refine Nat.card_congr
      { toFun := fun ⟨x, hxD, hxH⟩ =>
          ⟨eH ⟨g₀⁻¹ * x * g₀, (hHconj_mem x).mp hxH⟩, by
            change eH ⟨g₀⁻¹ * x * g₀, _⟩ • (g₀⁻¹ • Q) = g₀⁻¹ • Q
            have hsmul : ∀ I : Ideal (𝓞 M), eH ⟨g₀⁻¹ * x * g₀, (hHconj_mem x).mp hxH⟩ • I =
                (g₀⁻¹ * x * g₀) • I := fun J => by
              ext z
              simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
              have hinv : (eH ⟨g₀⁻¹ * x * g₀, (hHconj_mem x).mp hxH⟩)⁻¹ • z =
                  (g₀⁻¹ * x * g₀)⁻¹ • z := by
                apply Subtype.ext
                change ((eH ⟨g₀⁻¹ * x * g₀, _⟩)⁻¹) (z : M) = (g₀⁻¹ * x * g₀)⁻¹ (z : M)
                rw [← map_inv, heH_val]
                rfl
              rw [hinv]
            rw [hsmul, ← mul_smul]
            have : (g₀⁻¹ * x * g₀) * g₀⁻¹ = g₀⁻¹ * x := by group
            rw [this, mul_smul, hxD]⟩
        invFun := fun ⟨σE, hσE⟩ =>
          ⟨g₀ * (eH.symm σE).1 * g₀⁻¹, by
            refine ⟨?_, (hHconj_mem _).mpr (by simp [mul_assoc])⟩
            change (g₀ * (eH.symm σE).1 * g₀⁻¹) • Q = Q
            rw [mul_assoc, mul_smul, mul_smul]
            have hsmul : (eH.symm σE).1 • (g₀⁻¹ • Q) = σE • (g₀⁻¹ • Q) := by
              ext z
              simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
              have hinv : ((eH.symm σE).1)⁻¹ • z = σE⁻¹ • z := by
                apply Subtype.ext
                have h1 := heH_val (eH.symm σE)⁻¹ (z : M)
                rw [map_inv, MulEquiv.apply_symm_apply] at h1
                exact h1.symm
              rw [hinv]
            rw [hsmul, hσE, smul_inv_smul]⟩
        left_inv := fun ⟨x, _, _⟩ => Subtype.ext (by
          change g₀ * (eH.symm (eH ⟨g₀⁻¹ * x * g₀, _⟩)).1 * g₀⁻¹ = x
          rw [MulEquiv.symm_apply_apply]; group)
        right_inv := fun ⟨σE, _⟩ => by
          apply Subtype.ext
          change eH ⟨g₀⁻¹ * (g₀ * (eH.symm σE).1 * g₀⁻¹) * g₀, _⟩ = σE
          have h1 : (⟨g₀⁻¹ * (g₀ * (eH.symm σE).1 * g₀⁻¹) * g₀, by
              simp [mul_assoc]⟩ : H) = eH.symm σE := Subtype.ext (by group)
          rw [h1, MulEquiv.apply_symm_apply] }
  have hcard_IH : Nat.card I_H = Nat.card (Q'.inertia (M ≃ₐ[E] M)) := by
    refine Nat.card_congr
      { toFun := fun ⟨x, hxI, hxH⟩ =>
          ⟨eH ⟨g₀⁻¹ * x * g₀, (hHconj_mem x).mp hxH⟩, by
            intro y
            have hsmul : eH ⟨g₀⁻¹ * x * g₀, (hHconj_mem x).mp hxH⟩ • y = (g₀⁻¹ * x * g₀) • y :=
              Subtype.ext (heH_val _ (y : M))
            rw [hsmul]
            change (g₀⁻¹ * x * g₀) • y - y ∈ g₀⁻¹ • Q
            rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul]
            have : g₀ * (g₀⁻¹ * x * g₀) = x * g₀ := by group
            rw [this, mul_smul]
            exact (isInInertia_iff_quot_eq x Q).mp ((hI x).mp hxI) (g₀ • y)⟩
        invFun := fun ⟨τE, hτE⟩ =>
          ⟨g₀ * (eH.symm τE).1 * g₀⁻¹, by
            refine ⟨(hI _).mpr ((isInInertia_iff_quot_eq _ Q).mpr fun y => ?_),
              (hHconj_mem _).mpr (by simp [mul_assoc])⟩
            have h1 : τE • (g₀⁻¹ • y) - g₀⁻¹ • y ∈ g₀⁻¹ • Q := hτE (g₀⁻¹ • y)
            have hsmul : τE • (g₀⁻¹ • y) = (eH.symm τE).1 • (g₀⁻¹ • y) := by
              apply Subtype.ext
              have := heH_val (eH.symm τE) (g₀⁻¹ • y : M)
              rwa [MulEquiv.apply_symm_apply] at this
            rw [hsmul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul,
              ← mul_smul, smul_inv_smul] at h1
            simpa [mul_assoc] using h1⟩
        left_inv := fun ⟨x, _, _⟩ => Subtype.ext (by
          change g₀ * (eH.symm (eH ⟨g₀⁻¹ * x * g₀, _⟩)).1 * g₀⁻¹ = x
          rw [MulEquiv.symm_apply_apply]; group)
        right_inv := fun ⟨τE, _⟩ => by
          apply Subtype.ext
          change eH ⟨g₀⁻¹ * (g₀ * (eH.symm τE).1 * g₀⁻¹) * g₀, _⟩ = τE
          have h1 : (⟨g₀⁻¹ * (g₀ * (eH.symm τE).1 * g₀⁻¹) * g₀, by
              simp [mul_assoc]⟩ : H) = eH.symm τE := Subtype.ext (by group)
          rw [h1, MulEquiv.apply_symm_apply] }
  -- Now work in D / I_D where I_D = I.subgroupOf D is normal in D!
  let I_D : Subgroup D := I.subgroupOf D
  have hI_D_norm : I_D.Normal := by
    constructor
    intro ⟨τ, hτD⟩ hτI ⟨d, hdD⟩
    change d * τ * d⁻¹ ∈ I
    obtain ⟨m, τ', hτ', rfl⟩ := frob_generates_decomp_quot_inertia K M 𝔭 Q σ hσ d hdD
    have hτ'I : τ' ∈ I := (hI τ').mpr hτ'
    have hconj_pow : ∀ (r : ℕ) (x : M ≃ₐ[K] M), x ∈ I → σ ^ r * x * (σ ^ r)⁻¹ ∈ I := by
      intro r
      induction r with
      | zero => intro x hx; simpa using hx
      | succ r ih =>
        intro x hx
        have hstep : σ * x * σ⁻¹ ∈ I := by
          have h1 := hσ_normI (σ * x * σ⁻¹)
          have hpos : 0 < orderOf σ := orderOf_pos σ
          have hinv : σ⁻¹ = σ ^ (orderOf σ - 1) := by
            rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
          have hiter : ∀ (s : ℕ) (z : M ≃ₐ[K] M), z ∈ I → (σ ^ s)⁻¹ * z * σ ^ s ∈ I := by
            intro s
            induction s with
            | zero => intro z hz; simpa using hz
            | succ s ihs =>
              intro z hz
              have h2 := hσ_normI _ (ihs z hz)
              have heq : σ⁻¹ * ((σ ^ s)⁻¹ * z * σ ^ s) * σ = (σ ^ (s + 1))⁻¹ * z * σ ^ (s + 1) := by
                rw [pow_succ, mul_inv_rev]; group
              rwa [heq] at h2
          have h2 := hiter (orderOf σ - 1) x hx
          have heq : (σ ^ (orderOf σ - 1))⁻¹ * x * σ ^ (orderOf σ - 1) = σ * x * σ⁻¹ := by
            rw [← hinv, inv_inv]
          rwa [heq] at h2
        have h2 := ih (σ * x * σ⁻¹) hstep
        have heq : σ ^ r * (σ * x * σ⁻¹) * (σ ^ r)⁻¹ = σ ^ (r + 1) * x * (σ ^ (r + 1))⁻¹ := by
          rw [pow_succ, mul_inv_rev]; group
        rwa [heq] at h2
    have hmid : τ' * τ * τ'⁻¹ ∈ I := I.mul_mem (I.mul_mem hτ'I hτI) (I.inv_mem hτ'I)
    have hfinal := hconj_pow m _ hmid
    have heq : σ ^ m * (τ' * τ * τ'⁻¹) * (σ ^ m)⁻¹ = (σ ^ m * τ') * τ * (σ ^ m * τ')⁻¹ := by
      rw [mul_inv_rev]; group
    rwa [heq] at hfinal
  let σD : D := ⟨σ, hσ_stab⟩
  let σbar : D ⧸ I_D := QuotientGroup.mk σD
  let S : Subgroup (D ⧸ I_D) := (D_H.subgroupOf D).map (QuotientGroup.mk' I_D)
  -- Show D ⧸ I_D is generated by σbar and compute [D ⧸ I_D : S] = k
  have hgen_quot : ∀ q : D ⧸ I_D, ∃ m : ℕ, σbar ^ m = q := by
    intro q
    obtain ⟨⟨d, hdD⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m, τ, hτ, rfl⟩ := frob_generates_decomp_quot_inertia K M 𝔭 Q σ hσ d hdD
    refine ⟨m, ?_⟩
    rw [← QuotientGroup.mk_pow]
    symm
    rw [QuotientGroup.eq]
    change (σ ^ m * τ)⁻¹ * σ ^ m ∈ I
    have : (σ ^ m * τ)⁻¹ * σ ^ m = τ⁻¹ := by group
    rw [this]
    exact I.inv_mem ((hI τ).mpr hτ)
  have hcard_quot : Nat.card (D ⧸ I_D) = Q.inertiaDeg (𝓞 K) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup I_D
    have hID_eq : Nat.card I_D = Nat.card I :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (fun τ hτ => hI_le_D τ hτ)).toEquiv
    rw [hcard_D, hID_eq, mul_comm] at hlag
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hlag.symm
  have hcard_S : Nat.card S = Q'.inertiaDeg (𝓞 E) := by
    let φ : D_H →* (D ⧸ I_D) := (QuotientGroup.mk' I_D).comp (Subgroup.inclusion (fun _ h => h.1))
    have hrange : φ.range = S := by
      ext y
      simp only [MonoidHom.mem_range, S, Subgroup.mem_map, QuotientGroup.mk'_apply, φ,
        MonoidHom.coe_comp, Function.comp_apply, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨⟨x, hxD, hxH⟩, rfl⟩; exact ⟨⟨x, hxD⟩, ⟨hxD, hxH⟩, rfl⟩
      · rintro ⟨⟨x, hxD⟩, ⟨_, hxH⟩, rfl⟩; exact ⟨⟨x, hxD, hxH⟩, rfl⟩
    have hker : Nat.card φ.ker = Nat.card I_H := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨x, _, hxH⟩, hkerx⟩ =>
            ⟨x, (QuotientGroup.eq_one_iff (⟨x, _⟩ : D)).mp hkerx, hxH⟩
          invFun := fun ⟨x, hxI, hxH⟩ =>
            ⟨⟨x, hI_le_D x hxI, hxH⟩, (QuotientGroup.eq_one_iff (⟨x, hI_le_D x hxI⟩ : D)).mpr hxI⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq_eq : Nat.card (D_H ⧸ φ.ker) = Nat.card S := by
      rw [← hrange]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq_eq, hker, hcard_DH, hcard_IH, hcard_DE, mul_comm] at hlag
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hlag.symm
  -- Since D ⧸ I_D is cyclic (generated by σbar), S is normal in D ⧸ I_D and σbar mod S has order k!
  have hcomm_quot : ∀ a b : D ⧸ I_D, a * b = b * a := by
    intro a b
    obtain ⟨m₁, rfl⟩ := hgen_quot a
    obtain ⟨m₂, rfl⟩ := hgen_quot b
    rw [← pow_add, ← pow_add, add_comm]
  have hS_norm : S.Normal := ⟨fun x hx y => by rw [hcomm_quot y x, mul_inv_cancel_right]; exact hx⟩
  have hindex_S : Nat.card ((D ⧸ I_D) ⧸ S) = k := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup S
    rw [hcard_quot, hcard_S, ← htower] at hlag
    exact Nat.eq_of_mul_eq_mul_right (Q'.inertiaDeg_pos (𝓞 E)) hlag.symm
  have hord_bar : orderOf (QuotientGroup.mk σbar : (D ⧸ I_D) ⧸ S) = k := by
    have hsurj : Subgroup.zpowers (QuotientGroup.mk σbar : (D ⧸ I_D) ⧸ S) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨m, rfl⟩ := hgen_quot q
      rw [Subgroup.mem_zpowers_iff]
      exact ⟨(m : ℤ), by rw [zpow_natCast, QuotientGroup.mk_pow]⟩
    rw [← Nat.card_zpowers, hsurj, Nat.card_congr Subgroup.topEquiv.toEquiv, hindex_S]
  have hpow_mem_S_iff : ∀ m : ℕ, σbar ^ m ∈ S ↔ k ∣ m := fun m => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, orderOf_dvd_iff_pow_eq_one.symm, hord_bar]
  have hσk_mem_S : σbar ^ k ∈ S := (hpow_mem_S_iff k).mpr (dvd_refl k)
  -- Extract τ₀ ∈ I such that σ^k * τ₀ ∈ D_H (so g₀⁻¹ * (σ^k * τ₀) * g₀ ∈ H)
  have hex_τ₀ : ∃ (τ₀ : M ≃ₐ[K] M) (_ : τ₀ ∈ I) (hmem : g₀⁻¹ * (σ ^ k * τ₀) * g₀ ∈ H),
      IsFrobeniusAt (eH ⟨g₀⁻¹ * (σ ^ k * τ₀) * g₀, hmem⟩) Q' (Ideal.absNorm qI) := by
    obtain ⟨⟨x, hxD⟩, hxDH, hxeq⟩ := hσk_mem_S
    have hmk : QuotientGroup.mk (⟨x, hxD⟩ : D) = σbar ^ k := hxeq
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq] at hmk
    have hτ₀_in : (σ ^ k)⁻¹ * x ∈ I := by
      have h1 := I_D.inv_mem hmk
      exact h1
    let τ₀ : M ≃ₐ[K] M := (σ ^ k)⁻¹ * x
    have hmul_eq : σ ^ k * τ₀ = x := by dsimp only [τ₀]; group
    have hmemH : g₀⁻¹ * (σ ^ k * τ₀) * g₀ ∈ H := by
      rw [hmul_eq]; exact (hHconj_mem x).mp hxDH.2
    refine ⟨τ₀, hτ₀_in, hmemH, ?_⟩
    rw [habs_qI, isFrobeniusAt_iff_quot_eq]
    intro y
    have hsmul : eH ⟨g₀⁻¹ * (σ ^ k * τ₀) * g₀, hmemH⟩ • y = (g₀⁻¹ * (σ ^ k * τ₀) * g₀) • y :=
      Subtype.ext (heH_val _ (y : M))
    rw [hsmul]
    change (g₀⁻¹ * (σ ^ k * τ₀) * g₀) • y - y ^ Ideal.absNorm 𝔭.asIdeal ^ k ∈ g₀⁻¹ • Q
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul]
    have h1 : g₀ * (g₀⁻¹ * (σ ^ k * τ₀) * g₀) = (σ ^ k * τ₀) * g₀ := by group
    have hpow_g₀ : g₀ • (y ^ Ideal.absNorm 𝔭.asIdeal ^ k) = (g₀ • y) ^ Ideal.absNorm 𝔭.asIdeal ^ k :=
      map_pow (MulSemiringAction.toRingEquiv (M ≃ₐ[K] M) (𝓞 M) g₀) y _
    rw [h1, mul_smul, hpow_g₀]
    -- Show (σ^k * τ₀) • z - z ^ (N 𝔭 ^ k) ∈ Q for all z : 𝓞 M
    let z : 𝓞 M := g₀ • y
    have hσpow : ∀ (r : ℕ) (w : 𝓞 M), σ ^ r • w - w ^ (Ideal.absNorm 𝔭.asIdeal ^ r) ∈ Q := by
      intro r
      induction r with
      | zero => intro w; simp
      | succ r ihr =>
        intro w
        have hstep1 : σ • (σ ^ r • w - w ^ (Ideal.absNorm 𝔭.asIdeal ^ r)) ∈ Q := by
          have : σ • (σ ^ r • w - w ^ (Ideal.absNorm 𝔭.asIdeal ^ r)) ∈ σ • Q :=
            Ideal.smul_mem_pointwise_smul _ _ _ (ihr w)
          rwa [hσ_stab] at this
        rw [smul_sub, ← mul_smul, ← pow_succ'] at hstep1
        have hstep2 : σ • (w ^ (Ideal.absNorm 𝔭.asIdeal ^ r)) -
            (w ^ (Ideal.absNorm 𝔭.asIdeal ^ r)) ^ Ideal.absNorm 𝔭.asIdeal ∈ Q :=
          (isFrobeniusAt_iff_quot_eq σ Q _).mp hσ _
        rw [← pow_mul, ← pow_succ] at hstep2
        have hsum : σ ^ (r + 1) • w - w ^ Ideal.absNorm 𝔭.asIdeal ^ (r + 1) =
            (σ ^ (r + 1) • w - σ • w ^ Ideal.absNorm 𝔭.asIdeal ^ r) +
            (σ • w ^ Ideal.absNorm 𝔭.asIdeal ^ r - w ^ Ideal.absNorm 𝔭.asIdeal ^ (r + 1)) := by ring
        rw [hsum]
        exact Q.add_mem hstep1 hstep2
    have hτz : τ₀ • z - z ∈ Q := (isInInertia_iff_quot_eq τ₀ Q).mp ((hI τ₀).mp hτ₀_in) z
    have hσk_stab : σ ^ k • Q = Q := Subgroup.pow_mem D hσ_stab k
    have h1z : σ ^ k • (τ₀ • z - z) ∈ Q := by
      have : σ ^ k • (τ₀ • z - z) ∈ σ ^ k • Q := Ideal.smul_mem_pointwise_smul _ _ _ hτz
      rwa [hσk_stab] at this
    rw [smul_sub, ← mul_smul] at h1z
    have h2z := hσpow k z
    have htot : (σ ^ k * τ₀) • z - z ^ Ideal.absNorm 𝔭.asIdeal ^ k =
        ((σ ^ k * τ₀) • z - σ ^ k • z) + (σ ^ k • z - z ^ Ideal.absNorm 𝔭.asIdeal ^ k) := by ring
    rw [htot]
    exact Q.add_mem h1z h2z
  -- Disjointness of I-orbits for j₁, j₂ : Fin k
  have hdisj : ∀ (j₁ j₂ : Fin k) (τ : M ≃ₐ[K] M), τ ∈ I →
      (σ ^ j₁.val * τ) • (g₀ : (M ≃ₐ[K] M) ⧸ H) = (σ ^ j₂.val) • (g₀ : (M ≃ₐ[K] M) ⧸ H) →
      j₁ = j₂ := by
    intro j₁ j₂ τ hτ heq
    have heq' : ((σ ^ j₁.val * τ * g₀ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ H) =
        ((σ ^ j₂.val * g₀ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ H) := heq
    have hmemH : (σ ^ j₁.val * τ * g₀)⁻¹ * (σ ^ j₂.val * g₀) ∈ H := (QuotientGroup.eq).mp heq'
    have hx_in_Hconj : (σ ^ j₁.val * τ)⁻¹ * σ ^ j₂.val ∈ Hconj := by
      rw [hHconj_mem]
      simpa [mul_assoc] using hmemH
    have hx_in_D : (σ ^ j₁.val * τ)⁻¹ * σ ^ j₂.val ∈ D :=
      D.mul_mem (D.inv_mem (D.mul_mem (D.pow_mem hσ_stab _) (hI_le_D τ hτ))) (D.pow_mem hσ_stab _)
    have hmkS : σbar ^ j₂.val * (σbar ^ j₁.val)⁻¹ ∈ S := by
      refine ⟨⟨(σ ^ j₁.val * τ)⁻¹ * σ ^ j₂.val, hx_in_D⟩, ⟨hx_in_D, hx_in_Hconj⟩, ?_⟩
      rw [hcomm_quot, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_mul]
      change QuotientGroup.mk _ = QuotientGroup.mk _
      rw [QuotientGroup.eq]
      change ((σ ^ j₁.val * τ)⁻¹ * σ ^ j₂.val)⁻¹ * ((σ ^ j₁.val)⁻¹ * σ ^ j₂.val) ∈ I
      have hconj_eq : ((σ ^ j₁.val * τ)⁻¹ * σ ^ j₂.val)⁻¹ * ((σ ^ j₁.val)⁻¹ * σ ^ j₂.val) =
          ((σ ^ j₂.val)⁻¹ * σ ^ j₁.val) * τ * ((σ ^ j₂.val)⁻¹ * σ ^ j₁.val)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [hconj_eq]
      exact hI_D_norm.conj_mem ⟨τ, hI_le_D τ hτ⟩ hτ
        ⟨(σ ^ j₂.val)⁻¹ * σ ^ j₁.val,
          D.mul_mem (D.inv_mem (D.pow_mem hσ_stab _)) (D.pow_mem hσ_stab _)⟩
    have hdiv : ∀ a b : ℕ, a ≤ b → b < k → σbar ^ b * (σbar ^ a)⁻¹ ∈ S → a = b := by
      intro a b hab hbk hmem
      have hsub : σbar ^ (b - a) ∈ S := by
        have : σbar ^ (b - a) = σbar ^ b * (σbar ^ a)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, ← pow_add, Nat.sub_add_cancel hab]
        rwa [this]
      have hdvd : k ∣ b - a := (hpow_mem_S_iff (b - a)).mp hsub
      rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
      · omega
      · have hle := Nat.le_of_dvd hpos hdvd
        omega
    rcases le_total j₁.val j₂.val with hle | hle
    · exact Fin.ext (hdiv j₁.val j₂.val hle j₂.isLt hmkS)
    · have hinv : σbar ^ j₁.val * (σbar ^ j₂.val)⁻¹ ∈ S := by
        have := S.inv_mem hmkS
        simpa [mul_inv_rev] using this
      exact Fin.ext (hdiv j₂.val j₁.val hle j₁.isLt hinv).symm
  -- Exhaustiveness: every d • (g₀ H) is (σ ^ j * τ) • (g₀ H) for some j : Fin k, τ ∈ I
  have hexh : ∀ d : M ≃ₐ[K] M, d • Q = Q →
      ∃ (j : Fin k) (τ : M ≃ₐ[K] M), τ ∈ I ∧
        d • (g₀ : (M ≃ₐ[K] M) ⧸ H) = (σ ^ j.val * τ) • (g₀ : (M ≃ₐ[K] M) ⧸ H) := by
    intro d hdD
    obtain ⟨m, τ₁, hτ₁, rfl⟩ := frob_generates_decomp_quot_inertia K M 𝔭 Q σ hσ d hdD
    let r : ℕ := m % k
    let q : ℕ := m / k
    have hr_lt : r < k := Nat.mod_lt m hk_pos
    have hm_eq : m = r + k * q := by
      dsimp only [r, q]; rw [add_comm]; exact (Nat.div_add_mod m k).symm
    have hσkq_S : σbar ^ (k * q) ∈ S := (hpow_mem_S_iff (k * q)).mpr (dvd_mul_right k q)
    obtain ⟨⟨x, hxD⟩, hxDH, hxeq⟩ := hσkq_S
    have hmk : QuotientGroup.mk (⟨x, hxD⟩ : D) = σbar ^ (k * q) := hxeq
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq] at hmk
    have hτ₂ : (σ ^ (k * q))⁻¹ * x ∈ I := by
      have h1 := I_D.inv_mem hmk
      exact h1
    have hτ₁_I : τ₁ ∈ I := (hI τ₁).mpr hτ₁
    -- Write σ^m * τ₁ = σ^r * (σ^(k*q) * τ₁) = σ^r * (x * ((x⁻¹ * σ^(k*q)) * τ₁))
    -- Wait: we want (σ^r * τ) • (g₀ H) = (σ^m * τ₁) • (g₀ H), i.e. put x on the RIGHT!
    -- Since σ^(k*q) = x * τ₂⁻¹ and x ∈ Hconj, we have σ^m * τ₁ = σ^r * (σ^(k*q) * τ₁ * x⁻¹) * x!
    -- And (σ^(k*q) * τ₁ * x⁻¹) = σ^(k*q) * τ₁ * τ₂⁻¹ * (σ^(k*q))⁻¹ ∈ I since I ◁ D!
    let τ_mid : M ≃ₐ[K] M := σ ^ (k * q) * (τ₁ * ((σ ^ (k * q))⁻¹ * x)⁻¹) * (σ ^ (k * q))⁻¹
    have hτ_mid_I : τ_mid ∈ I := by
      have h1 : ⟨τ₁ * ((σ ^ (k * q))⁻¹ * x)⁻¹,
          D.mul_mem (hI_le_D τ₁ hτ₁_I) (D.inv_mem (hI_le_D _ hτ₂))⟩ ∈ I_D :=
        I.mul_mem hτ₁_I (I.inv_mem hτ₂)
      exact hI_D_norm.conj_mem _ h1 ⟨σ ^ (k * q), D.pow_mem hσ_stab _⟩
    have hprod_eq : σ ^ m * τ₁ = σ ^ r * τ_mid * x := by
      dsimp only [τ_mid]
      rw [hm_eq, pow_add]
      group
    have hx_fix : x • (g₀ : (M ≃ₐ[K] M) ⧸ H) = (g₀ : (M ≃ₐ[K] M) ⧸ H) := by
      change ((x * g₀ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ H) = ((g₀ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ H)
      rw [QuotientGroup.eq]
      have : (x * g₀)⁻¹ * g₀ = (g₀⁻¹ * x * g₀)⁻¹ := by group
      rw [this]
      exact H.inv_mem ((hHconj_mem x).mp hxDH.2)
    refine ⟨⟨r, hr_lt⟩, τ_mid, hτ_mid_I, ?_⟩
    rw [hprod_eq, mul_smul, hx_fix]
  exact ⟨hk_pos, habs_qI, hex_τ₀, hdisj, hexh⟩

/-- Bijection between `D`-orbits on `G ⧸ H` and primes `𝔮` of `𝓞 E` above `𝔭`, sending
`⟦g H⟧ ↦ (g⁻¹ • Q) ∩ 𝓞 E`. Works for ANY (not necessarily normal) subgroup `H ≤ G`. -/
private noncomputable def orbitEquivPrimesAbove (K E M : Type) [Field K] [Field E] [Field M]
    [NumberField K] [NumberField E] [NumberField M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    [FiniteDimensional K E] [FiniteDimensional E M] [FiniteDimensional K M]
    [IsGalois K M] [IsGalois E M]
    (H : Subgroup (M ≃ₐ[K] M)) (eH : H ≃* (M ≃ₐ[E] M))
    (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (hcomapSpec : ∀ 𝔮, (comapSpec 𝔮).asIdeal = 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)))
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver 𝔭.asIdeal] :
    MulAction.orbitRel.Quotient (MulAction.stabilizer (M ≃ₐ[K] M) Q) ((M ≃ₐ[K] M) ⧸ H) ≃
      (comapSpec ⁻¹' {𝔭}) := by
  let G := M ≃ₐ[K] M
  let D : Subgroup G := MulAction.stabilizer G Q
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : IsGaloisGroup G (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 M) K M
  have : IsGaloisGroup (M ≃ₐ[E] M) (𝓞 E) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[E] M) (𝓞 E) (𝓞 M) E M
  have hQ_comap : ∀ g : G, ((g⁻¹ • Q).comap (algebraMap (𝓞 E) (𝓞 M))).comap
      (algebraMap (𝓞 K) (𝓞 E)) = 𝔭.asIdeal := by
    intro g
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 E) (𝓞 M)).comp (algebraMap (𝓞 K) (𝓞 E)) = algebraMap (𝓞 K) (𝓞 M) :=
      RingHom.ext fun x => by
        apply Subtype.ext
        change algebraMap E M (algebraMap K E (x : K)) = algebraMap K M (x : K)
        exact (IsScalarTower.algebraMap_apply K E M (x : K)).symm
    rw [hcomp]
    ext x
    change algebraMap (𝓞 K) (𝓞 M) x ∈ g⁻¹ • Q ↔ x ∈ 𝔭.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have hfix : g • algebraMap (𝓞 K) (𝓞 M) x = algebraMap (𝓞 K) (𝓞 M) x := by
      apply Subtype.ext
      change g (algebraMap K M (x : K)) = algebraMap K M (x : K)
      exact g.commutes (x : K)
    rw [hfix]
    exact (SetLike.ext_iff.mp (Ideal.over_def Q 𝔭.asIdeal) x).symm
  let toSpecG : G → (comapSpec ⁻¹' {𝔭}) := fun g =>
    let Q' : Ideal (𝓞 M) := g⁻¹ • Q
    have hQ'p : Q'.IsPrime := Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv G (𝓞 M) g⁻¹)
    let qI : Ideal (𝓞 E) := Q'.comap (algebraMap (𝓞 E) (𝓞 M))
    have hqIp : qI.IsPrime := Ideal.IsPrime.comap _
    have hqIne : qI ≠ ⊥ := fun h0 => 𝔭.ne_bot (by dsimp only [qI] at h0; rw [← hQ_comap g, h0]; simp)
    ⟨⟨qI, hqIp, hqIne⟩, by
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      apply HeightOneSpectrum.ext
      rw [hcomapSpec]
      exact hQ_comap g⟩
  have htoSpecG_H : ∀ (g : G) (h : H), toSpecG (g * h.1) = toSpecG g := by
    intro g h
    apply Subtype.ext; apply HeightOneSpectrum.ext
    ext x
    change algebraMap (𝓞 E) (𝓞 M) x ∈ (g * h.1)⁻¹ • Q ↔ algebraMap (𝓞 E) (𝓞 M) x ∈ g⁻¹ • Q
    rw [mul_inv_rev, mul_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have hfix : h.1 • algebraMap (𝓞 E) (𝓞 M) x = algebraMap (𝓞 E) (𝓞 M) x := by
      apply Subtype.ext
      change h.1 (algebraMap E M (x : E)) = algebraMap E M (x : E)
      rw [← heH_val h (algebraMap E M (x : E))]
      exact (eH h).commutes (x : E)
    rw [hfix]
  let toSpecC : (G ⧸ H) → (comapSpec ⁻¹' {𝔭}) :=
    Quotient.lift toSpecG fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply).mp hrel
      have h2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [h2]
      exact (htoSpecG_H g₁ ⟨g₁⁻¹ * g₂, hmem⟩).symm
  have htoSpecC_D : ∀ (d : D) (c : G ⧸ H), toSpecC (d • c) = toSpecC c := by
    intro ⟨d, hdD⟩ c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    apply Subtype.ext; apply HeightOneSpectrum.ext
    ext x
    change algebraMap (𝓞 E) (𝓞 M) x ∈ (d * g)⁻¹ • Q ↔ algebraMap (𝓞 E) (𝓞 M) x ∈ g⁻¹ • Q
    have hdinv : d⁻¹ • Q = Q := by
      have := congrArg (fun J => d⁻¹ • J) hdD
      simpa [inv_smul_smul] using this.symm
    rw [mul_inv_rev, mul_smul, hdinv]
  let toFun : MulAction.orbitRel.Quotient D (G ⧸ H) → (comapSpec ⁻¹' {𝔭}) :=
    Quotient.lift toSpecC fun c₁ c₂ ⟨d, hd⟩ => by rw [← hd, htoSpecC_D d c₂]
  have hbij : Function.Bijective toFun := by
    constructor
    · intro x₁ x₂ heq
      obtain ⟨c₁, rfl⟩ := Quotient.exists_rep x₁
      obtain ⟨c₂, rfl⟩ := Quotient.exists_rep x₂
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective c₂
      have hqeq : (g₁⁻¹ • Q).comap (algebraMap (𝓞 E) (𝓞 M)) =
          (g₂⁻¹ • Q).comap (algebraMap (𝓞 E) (𝓞 M)) :=
        congrArg (fun y : comapSpec ⁻¹' {𝔭} => y.1.asIdeal) heq
      let qI := (g₁⁻¹ • Q).comap (algebraMap (𝓞 E) (𝓞 M))
      have : (g₁⁻¹ • Q).IsPrime :=
        Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv G (𝓞 M) g₁⁻¹)
      have : (g₂⁻¹ • Q).IsPrime :=
        Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv G (𝓞 M) g₂⁻¹)
      have : (g₁⁻¹ • Q).LiesOver qI := ⟨rfl⟩
      have : (g₂⁻¹ • Q).LiesOver qI := ⟨hqeq⟩
      obtain ⟨σE, hσE⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := M ≃ₐ[E] M) (p := qI)
        (g₁⁻¹ • Q) (g₂⁻¹ • Q)
      let h : H := eH.symm σE
      have hsmul : h.1 • (g₁⁻¹ • Q) = g₂⁻¹ • Q := by
        have h1 : h.1 • (g₁⁻¹ • Q) = σE • (g₁⁻¹ • Q) := by
          ext z
          simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
          have hinv : h.1⁻¹ • z = σE⁻¹ • z := by
            apply Subtype.ext
            have := heH_val h⁻¹ (z : M)
            rw [map_inv, MulEquiv.apply_symm_apply] at this
            exact this.symm
          rw [hinv]
        rw [h1, hσE]
      let d : G := g₂ * h.1 * g₁⁻¹
      have hdD : d ∈ D := by
        change (g₂ * h.1 * g₁⁻¹) • Q = Q
        rw [mul_assoc, mul_smul, mul_smul, hsmul, smul_inv_smul]
      apply Quotient.sound
      refine ⟨⟨d⁻¹, D.inv_mem hdD⟩, ?_⟩
      change ((d⁻¹ * g₂ : G) : G ⧸ H) = ((g₁ : G) : G ⧸ H)
      rw [QuotientGroup.eq]
      have : (d⁻¹ * g₂)⁻¹ * g₁ = h.1 := by dsimp only [d]; group
      rw [this]
      exact h.2
    · rintro ⟨𝔮, h𝔮⟩
      have h𝔮_com : 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)) = 𝔭.asIdeal := by
        rw [← hcomapSpec 𝔮]
        exact congrArg HeightOneSpectrum.asIdeal (Set.mem_singleton_iff.mp h𝔮)
      have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
      obtain ⟨Q', hQ'max, hQ'over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) 𝔮.asIdeal
      have : Q'.IsPrime := hQ'max.isPrime
      have : Q'.LiesOver 𝔭.asIdeal := ⟨by
        have hcomp : (algebraMap (𝓞 E) (𝓞 M)).comp (algebraMap (𝓞 K) (𝓞 E)) = algebraMap (𝓞 K) (𝓞 M) :=
          RingHom.ext fun x => by
            apply Subtype.ext
            change algebraMap E M (algebraMap K E (x : K)) = algebraMap K M (x : K)
            exact (IsScalarTower.algebraMap_apply K E M (x : K)).symm
        change 𝔭.asIdeal = Q'.comap (algebraMap (𝓞 K) (𝓞 M))
        rw [← hcomp, ← Ideal.comap_comap]
        have hover : Q'.comap (algebraMap (𝓞 E) (𝓞 M)) = 𝔮.asIdeal := (Ideal.over_def Q' 𝔮.asIdeal).symm
        rw [hover]
        exact h𝔮_com.symm⟩
      obtain ⟨g', hg'⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := G) (p := 𝔭.asIdeal) Q Q'
      refine ⟨Quotient.mk _ ((g'⁻¹ : G) : G ⧸ H), ?_⟩
      apply Subtype.ext; apply HeightOneSpectrum.ext
      change ((g'⁻¹)⁻¹ • Q).comap (algebraMap (𝓞 E) (𝓞 M)) = 𝔮.asIdeal
      rw [inv_inv, hg']
      exact (Ideal.over_def Q' 𝔮.asIdeal).symm
  exact Equiv.ofBijective toFun hbij

/-- Properties of the inertia projector `eI = inertiaProjection ρ Q` on an induced representation,
and reduction of a single `D`-orbit submatrix determinant to `LinearMap.det (1 - t • A_U)` on
`LinearMap.range e_O`. -/
private lemma orbit_inertia_proj_facts {K M : Type} [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (d : ℕ) (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ))
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver 𝔭.asIdeal]
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ : M ≃ₐ[K] M, τ ∈ I ↔ IsInInertia τ Q) :
    let eI := inertiaProjection ρ Q
    let D := MulAction.stabilizer (M ≃ₐ[K] M) Q
    (∀ τ ∈ I, τ ∈ D) ∧
    (∀ v : Fin d → ℂ, eI v = ((Fintype.card I : ℂ)⁻¹) • ∑ τ : I, ρ τ.1 v) ∧
    (∀ τ : I, ρ τ.1 ∘ₗ eI = eI) ∧
    (∀ τ : I, eI ∘ₗ ρ τ.1 = eI) ∧
    (eI ∘ₗ eI = eI) ∧
    (∀ x : M ≃ₐ[K] M, x ∈ D → ρ x ∘ₗ eI = eI ∘ₗ ρ x) := by
  dsimp only
  let G := M ≃ₐ[K] M
  let D : Subgroup G := MulAction.stabilizer G Q
  let eI : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := inertiaProjection ρ Q
  have hI_le_D : ∀ τ ∈ I, τ ∈ D := by
    intro τ hτ
    have hτ' := (hI τ).mp hτ
    rw [isInInertia_iff_quot_eq] at hτ'
    change τ • Q = Q
    have hle : τ • Q ≤ Q := by
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      have h1 := hτ' (τ⁻¹ • y); rw [smul_inv_smul] at h1
      have : y = (y - τ⁻¹ • y) + τ⁻¹ • y := by ring
      rw [this]; exact Q.add_mem h1 hy
    apply le_antisymm hle
    have hinv_le : τ⁻¹ • Q ≤ Q := by
      have hτinv := (hI τ⁻¹).mp (I.inv_mem hτ)
      rw [isInInertia_iff_quot_eq] at hτinv
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at hy
      have h1 := hτinv (τ • y); rw [inv_smul_smul] at h1
      have : y = (y - τ • y) + τ • y := by ring
      rw [this]; exact Q.add_mem h1 hy
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hinv_le (Ideal.smul_mem_pointwise_smul _ _ _ hy)
  have heI_formula : ∀ v : Fin d → ℂ,
      eI v = ((Fintype.card I : ℂ)⁻¹) • ∑ τ : I, ρ τ.1 v := by
    intro v
    dsimp only [eI, inertiaProjection]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hS : (Finset.univ.filter fun τ : G => IsInInertia τ Q) =
        Finset.univ.filter fun τ : G => τ ∈ I := by
      ext τ; simp [hI]
    rw [hS, Fintype.card_subtype]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun τ : G => τ ∈ I)
      (fun τ : G => ρ τ v)]
    refine Finset.sum_equiv
      { toFun := fun τ => ⟨τ.1, (Finset.mem_filter.mp τ.2).2⟩
        invFun := fun τ => ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl } (fun _ => by simp) (fun _ _ => rfl)
  have heI_mul_left : ∀ τ : I, ρ τ.1 ∘ₗ eI = eI := by
    intro τ
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, heI_formula, map_smul, map_sum]
    congr 1
    have hterm : ∀ x : I, ρ τ.1 (ρ x.1 v) = ρ (τ * x).1 v := fun x => by
      change (ρ τ.1 * ρ x.1) v = ρ (τ.1 * x.1) v; rw [← map_mul]
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun x : I => ρ x.1 v)
  have heI_mul_right : ∀ τ : I, eI ∘ₗ ρ τ.1 = eI := by
    intro τ
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, heI_formula]
    congr 1
    have hterm : ∀ x : I, ρ x.1 (ρ τ.1 v) = ρ (x * τ).1 v := fun x => by
      change (ρ x.1 * ρ τ.1) v = ρ (x.1 * τ.1) v; rw [← map_mul]
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun x : I => ρ x.1 v)
  have heI_idem : eI ∘ₗ eI = eI := by
    apply LinearMap.ext; intro v
    change eI (eI v) = eI v
    conv_lhs => rw [heI_formula (eI v)]
    have hterm : ∀ τ : I, ρ τ.1 (eI v) = eI v := fun τ =>
      congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f v) (heI_mul_left τ)
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [inv_mul_cancel₀ hne, one_smul]
  have hD_norm_I : ∀ x : G, x ∈ D → ∀ τ ∈ I, x⁻¹ * τ * x ∈ I := by
    intro x hx τ hτ
    have hxinv : x⁻¹ • Q = Q := by
      have := congrArg (fun J => x⁻¹ • J) hx
      simpa [inv_smul_smul] using this.symm
    rw [hI, isInInertia_iff_quot_eq] at hτ ⊢
    intro y
    have h1 := hτ (x • y)
    have h2 : x⁻¹ • (τ • (x • y) - x • y) ∈ x⁻¹ • Q := Ideal.smul_mem_pointwise_smul _ _ _ h1
    rw [hxinv, smul_sub, inv_smul_smul] at h2
    simpa [mul_smul] using h2
  have heI_comm_D : ∀ x : G, x ∈ D → ρ x ∘ₗ eI = eI ∘ₗ ρ x := by
    intro x hx
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, heI_formula, map_smul, map_sum]
    congr 1
    let conjI : I ≃ I :=
      { toFun := fun τ => ⟨x⁻¹ * τ.1 * x, hD_norm_I x hx τ.1 τ.2⟩
        invFun := fun τ => ⟨x * τ.1 * x⁻¹, by
          have hxinv : x⁻¹ ∈ D := D.inv_mem hx
          have h1 := hD_norm_I x⁻¹ hxinv τ.1 τ.2
          have heq : (x⁻¹)⁻¹ * τ.1 * x⁻¹ = x * τ.1 * x⁻¹ := by rw [inv_inv]
          rwa [heq] at h1⟩
        left_inv := fun τ => Subtype.ext (by group)
        right_inv := fun τ => Subtype.ext (by group) }
    have hterm : ∀ τ : I, ρ x (ρ (conjI τ).1 v) = ρ τ.1 (ρ x v) := fun τ => by
      change (ρ x * ρ (x⁻¹ * τ.1 * x)) v = (ρ τ.1 * ρ x) v
      rw [← map_mul, ← map_mul]; congr 2; group
    rw [← Equiv.sum_comp conjI (fun τ : I => ρ x (ρ τ.1 v))]
    exact Finset.sum_congr rfl fun τ _ => hterm τ
  exact ⟨hI_le_D, heI_formula, heI_mul_left, heI_mul_right, heI_idem, heI_comm_D⟩

/-- Unramified single `D`-orbit block determinant: `LinearMap.det (1 - t • A_U) = 1 - t^k χ(σH)`. -/
private lemma orbit_block_det_unramified {G V_O : Type*} [Group G] [Fintype G]
    [AddCommGroup V_O] [Module ℂ V_O] [FiniteDimensional ℂ V_O]
    (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ))
    (H D I : Subgroup G) (σ : G) (hσD : σ ∈ D)
    (r : (G ⧸ H) → G) (hr : ∀ c, (r c : G ⧸ H) = c)
    (v₁ : Fin d → ℂ) (χ : H →* ℂ) (b : Module.Basis (G ⧸ H) ℂ (Fin d → ℂ))
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁) (hb : ∀ c, b c = ρ (r c) v₁)
    (eI : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (heI_formula : ∀ v, eI v = ((Fintype.card I : ℂ)⁻¹) • ∑ τ : I, ρ τ.1 v)
    (heI_mul_left : ∀ τ : I, ρ τ.1 ∘ₗ eI = eI)
    (heI_mul_right : ∀ τ : I, eI ∘ₗ ρ τ.1 = eI)
    (heI_comm_D : ∀ x ∈ D, ρ x ∘ₗ eI = eI ∘ₗ ρ x)
    (hI_le_D : ∀ τ ∈ I, τ ∈ D)
    (g₀ : G) (k : ℕ) (hk_pos : 0 < k) (τ₀ : G) (hτ₀I : τ₀ ∈ I)
    (hσH_mem : g₀⁻¹ * (σ ^ k * τ₀) * g₀ ∈ H)
    (hdisj : ∀ (j₁ j₂ : Fin k) (τ : G), τ ∈ I →
      (σ ^ j₁.val * τ) • (g₀ : G ⧸ H) = (σ ^ j₂.val) • (g₀ : G ⧸ H) → j₁ = j₂)
    (hexh : ∀ x ∈ D, ∃ (j : Fin k) (τ : G), τ ∈ I ∧
      x • (g₀ : G ⧸ H) = (σ ^ j.val * τ) • (g₀ : G ⧸ H))
    (htriv_IH : ∀ (τ : G), τ ∈ I → ∀ (hH : g₀⁻¹ * τ * g₀ ∈ H), χ ⟨g₀⁻¹ * τ * g₀, hH⟩ = 1)
    (inc : V_O →ₗ[ℂ] (Fin d → ℂ)) (hinc_inj : Function.Injective inc)
    (hinc_range : LinearMap.range inc = Submodule.span ℂ
      (Set.range fun i : {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c =
        Quotient.mk _ (g₀ : G ⧸ H)} => b i.1))
    (A_O e_O : V_O →ₗ[ℂ] V_O)
    (hA_O : ∀ v : V_O, inc (A_O v) = ρ σ (inc v))
    (he_O : ∀ v : V_O, inc (e_O v) = eI (inc v))
    (hA_O_range : ∀ v ∈ LinearMap.range e_O, A_O v ∈ LinearMap.range e_O)
    (t : ℂ) :
    LinearMap.det (1 - t • (A_O.restrict hA_O_range)) =
      1 - t ^ k * χ ⟨g₀⁻¹ * (σ ^ k * τ₀) * g₀, hσH_mem⟩ := by
  let A_U : LinearMap.range e_O →ₗ[ℂ] LinearMap.range e_O := A_O.restrict hA_O_range
  let σH : H := ⟨g₀⁻¹ * (σ ^ k * τ₀) * g₀, hσH_mem⟩
  have hρ_on_g : ∀ (x : G), ∃ α : ℂ, α ≠ 0 ∧ ρ x v₁ = α • b (x : G ⧸ H) := by
    intro x
    have hmem : (r (x : G ⧸ H))⁻¹ * x ∈ H := (QuotientGroup.eq).mp (hr (x : G ⧸ H))
    have hmul : x = r (x : G ⧸ H) * ((r (x : G ⧸ H))⁻¹ * x) := by group
    refine ⟨χ ⟨(r (x : G ⧸ H))⁻¹ * x, hmem⟩, ?_, ?_⟩
    · intro h0
      have := norm_char_eq_one χ ⟨(r (x : G ⧸ H))⁻¹ * x, hmem⟩
      rw [h0, norm_zero] at this; norm_num at this
    · rw [hb (x : G ⧸ H)]
      conv_lhs => rw [hmul]
      rw [map_mul, Module.End.mul_apply, hχ ⟨(r (x : G ⧸ H))⁻¹ * x, hmem⟩, map_smul]
  have hg₀_mem : ρ g₀ v₁ ∈ LinearMap.range inc := by
    obtain ⟨α, _, hα⟩ := hρ_on_g g₀
    rw [hα, hinc_range]
    exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨(g₀ : G ⧸ H), rfl⟩, rfl⟩)
  obtain ⟨v₀_O, hv₀_O⟩ := hg₀_mem
  let w₀ : LinearMap.range e_O := ⟨e_O v₀_O, ⟨v₀_O, rfl⟩⟩
  let wVec : Fin k → LinearMap.range e_O := fun j => (A_U ^ j.val) w₀
  have hpow_step : ∀ (m : ℕ), inc ((A_U ^ m) w₀).1 = ρ (σ ^ m) (eI (ρ g₀ v₁)) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, map_one]
      change inc (e_O v₀_O) = eI (ρ g₀ v₁)
      rw [he_O v₀_O, hv₀_O]
    | succ m ihm =>
      rw [pow_succ', Module.End.mul_apply]
      have h1 : inc (A_U ((A_U ^ m) w₀)).1 = ρ σ (inc ((A_U ^ m) w₀).1) :=
        hA_O ((A_U ^ m) w₀).1
      rw [h1, ihm, pow_succ', map_mul, Module.End.mul_apply]
  have hwVec_val : ∀ j : Fin k, inc (wVec j).1 = ρ (σ ^ j.val) (eI (ρ g₀ v₁)) :=
    fun j => hpow_step j.val
  have hshift : ∀ (j : Fin k) (hj : j.val + 1 < k), A_U (wVec j) = wVec ⟨j.val + 1, hj⟩ := by
    intro j hj
    dsimp only [wVec]
    rw [pow_succ', Module.End.mul_apply]
  have hwrap : A_U (wVec ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩) = χ σH • wVec ⟨0, hk_pos⟩ := by
    apply Subtype.ext; apply hinc_inj
    have h1a : inc (A_U (wVec ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩)).1 =
        ρ σ (inc (wVec ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩).1) :=
      hA_O (wVec ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩).1
    rw [h1a, Submodule.coe_smul, map_smul, hwVec_val, hwVec_val]
    simp only [pow_zero, map_one, Module.End.one_apply]
    have h1 : ρ σ (ρ (σ ^ (k - 1)) (eI (ρ g₀ v₁))) = ρ (σ ^ k) (eI (ρ g₀ v₁)) := by
      change (ρ σ * ρ (σ ^ (k - 1))) (eI (ρ g₀ v₁)) = _
      rw [← map_mul, ← pow_succ', Nat.sub_add_cancel hk_pos]
    rw [h1]
    have hτ₀_fix : ρ τ₀ (eI (ρ g₀ v₁)) = eI (ρ g₀ v₁) :=
      congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f (ρ g₀ v₁)) (heI_mul_left ⟨τ₀, hτ₀I⟩)
    have hskτ₀_D : σ ^ k * τ₀ ∈ D := D.mul_mem (D.pow_mem hσD k) (hI_le_D τ₀ hτ₀I)
    have h2 : ρ (σ ^ k) (eI (ρ g₀ v₁)) = ρ (σ ^ k * τ₀) (eI (ρ g₀ v₁)) := by
      rw [map_mul, Module.End.mul_apply, hτ₀_fix]
    rw [h2]
    have hcomm := congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f (ρ g₀ v₁))
      (heI_comm_D (σ ^ k * τ₀) hskτ₀_D)
    change ρ (σ ^ k * τ₀) (eI (ρ g₀ v₁)) = eI (ρ (σ ^ k * τ₀) (ρ g₀ v₁)) at hcomm
    rw [hcomm]
    have hmul : (σ ^ k * τ₀) * g₀ = g₀ * σH.1 := by dsimp only [σH]; group
    have h3 : ρ (σ ^ k * τ₀) (ρ g₀ v₁) = χ σH • ρ g₀ v₁ := by
      change (ρ (σ ^ k * τ₀) * ρ g₀) v₁ = _
      rw [← map_mul, hmul, map_mul, Module.End.mul_apply, hχ σH, map_smul]
    rw [h3, map_smul]
  have hspan_U : ⊤ ≤ Submodule.span ℂ (Set.range wVec) := by
    rintro ⟨v, ⟨u, rfl⟩⟩ _
    have hu_in : inc u ∈ Submodule.span ℂ
        (Set.range fun i : {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c =
          Quotient.mk _ (g₀ : G ⧸ H)} => b i.1) := by
      rw [← hinc_range]; exact ⟨u, rfl⟩
    have hstep : ∀ y ∈ Submodule.span ℂ
        (Set.range fun i : {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c =
          Quotient.mk _ (g₀ : G ⧸ H)} => b i.1),
        ∀ u0 : V_O, inc u0 = y →
        (⟨e_O u0, ⟨u0, rfl⟩⟩ : LinearMap.range e_O) ∈ Submodule.span ℂ (Set.range wVec) := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ => ∀ u0 : V_O, inc u0 = y →
        (⟨e_O u0, ⟨u0, rfl⟩⟩ : LinearMap.range e_O) ∈ Submodule.span ℂ (Set.range wVec)) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨⟨c, hc⟩, rfl⟩ u0 hu0
        have hrel : MulAction.orbitRel D (G ⧸ H) c (g₀ : G ⧸ H) := Quotient.exact hc
        obtain ⟨⟨d0, hd0D⟩, hd0eq⟩ := hrel
        obtain ⟨j, τ, hτI, hjeq⟩ := hexh d0 hd0D
        have hceq : c = (σ ^ j.val * τ) • (g₀ : G ⧸ H) := by
          rw [← hjeq]; exact hd0eq.symm
        obtain ⟨α, hαne, hα⟩ := hρ_on_g (σ ^ j.val * τ * g₀)
        have hb_eq : b c = α⁻¹ • ρ (σ ^ j.val * τ) (ρ g₀ v₁) := by
          have hc' : ((σ ^ j.val * τ * g₀ : G) : G ⧸ H) = c := by rw [hceq]; rfl
          rw [← hc']; symm; rw [inv_smul_eq_iff₀ hαne]
          change (ρ (σ ^ j.val * τ) * ρ g₀) v₁ = α • b _
          rw [← map_mul]; exact hα
        have heI_bc : eI (b c) = α⁻¹ • inc (wVec j).1 := by
          rw [hb_eq, map_smul, hwVec_val j]
          congr 1
          have h1 := congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f (ρ τ (ρ g₀ v₁)))
            (heI_comm_D (σ ^ j.val) (D.pow_mem hσD j.val))
          change ρ (σ ^ j.val) (eI (ρ τ (ρ g₀ v₁))) = eI (ρ (σ ^ j.val) (ρ τ (ρ g₀ v₁))) at h1
          have h2 := congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f (ρ g₀ v₁))
            (heI_mul_right ⟨τ, hτI⟩)
          change eI (ρ τ (ρ g₀ v₁)) = eI (ρ g₀ v₁) at h2
          rw [map_mul, Module.End.mul_apply, ← h1, h2]
        have hsub_eq : (⟨e_O u0, ⟨u0, rfl⟩⟩ : LinearMap.range e_O) = α⁻¹ • wVec j := by
          apply Subtype.ext; apply hinc_inj
          rw [he_O u0, hu0, Submodule.coe_smul, map_smul]
          exact heI_bc
        rw [hsub_eq]
        exact Submodule.smul_mem _ α⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
      · intro u0 hu0
        have hu00 : u0 = 0 := hinc_inj (by rw [hu0, map_zero])
        subst hu00
        have h0 : (⟨e_O 0, ⟨0, rfl⟩⟩ : LinearMap.range e_O) = 0 := by apply Subtype.ext; simp
        rw [h0]; exact zero_mem _
      · intro y₁ y₂ hy₁ hy₂ h1 h2 u0 hu0
        have hy₁r : y₁ ∈ LinearMap.range inc := by rw [hinc_range]; exact hy₁
        have hy₂r : y₂ ∈ LinearMap.range inc := by rw [hinc_range]; exact hy₂
        obtain ⟨u₁, hu₁⟩ := hy₁r
        obtain ⟨u₂, hu₂⟩ := hy₂r
        have hu0eq : u0 = u₁ + u₂ := hinc_inj (by rw [hu0, map_add, hu₁, hu₂])
        subst hu0eq
        have hadd : (⟨e_O (u₁ + u₂), ⟨u₁ + u₂, rfl⟩⟩ : LinearMap.range e_O) =
            (⟨e_O u₁, ⟨u₁, rfl⟩⟩ : LinearMap.range e_O) + (⟨e_O u₂, ⟨u₂, rfl⟩⟩ : LinearMap.range e_O) := by
          apply Subtype.ext; exact map_add e_O u₁ u₂
        rw [hadd]; exact add_mem (h1 u₁ hu₁) (h2 u₂ hu₂)
      · intro a y hy h1 u0 hu0
        have hyr : y ∈ LinearMap.range inc := by rw [hinc_range]; exact hy
        obtain ⟨u₁, hu₁⟩ := hyr
        have hu0eq : u0 = a • u₁ := hinc_inj (by rw [hu0, map_smul, hu₁])
        subst hu0eq
        have hsm : (⟨e_O (a • u₁), ⟨a • u₁, rfl⟩⟩ : LinearMap.range e_O) =
            a • (⟨e_O u₁, ⟨u₁, rfl⟩⟩ : LinearMap.range e_O) := by
          apply Subtype.ext; exact map_smul e_O a u₁
        rw [hsm]; exact Submodule.smul_mem _ a (h1 u₁ hu₁)
    exact hstep (inc u) hu_in u rfl
  let I_H : Subgroup G := I ⊓ H.map (MulAut.conj g₀).toMonoidHom
  have hI_H_mem : ∀ x : G, x ∈ I_H ↔ x ∈ I ∧ g₀⁻¹ * x * g₀ ∈ H := fun x => by
    simp only [I_H, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hxI, h, hh, rfl⟩; exact ⟨hxI, by simpa [mul_assoc] using hh⟩
    · rintro ⟨hxI, hxH⟩; exact ⟨hxI, g₀⁻¹ * x * g₀, hxH, by group⟩
  have hli_U : LinearIndependent ℂ wVec := by
    rw [linearIndependent_iff']
    intro S coeff hsum j₀ hj₀
    let c₀ : G ⧸ H := (σ ^ j₀.val) • (g₀ : G ⧸ H)
    have hcoord := congrArg (fun z : LinearMap.range e_O => b.repr (inc z.1) c₀) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, map_sum, map_smul,
      map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hcoord
    have hmem_c0 : (r c₀)⁻¹ * (σ ^ j₀.val * g₀) ∈ H := (QuotientGroup.eq).mp (hr c₀)
    have hdiag : ∀ j : Fin k, b.repr (inc (wVec j).1) c₀ =
        if j = j₀ then
          ((Fintype.card I : ℂ)⁻¹) * (Fintype.card I_H : ℂ) *
            χ ⟨(r c₀)⁻¹ * (σ ^ j₀.val * g₀), hmem_c0⟩
        else 0 := by
      intro j
      rw [hwVec_val j, heI_formula, map_smul (ρ (σ ^ j.val)), map_sum (ρ (σ ^ j.val)),
        map_smul b.repr, map_sum b.repr]
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm_calc : ∀ τ : I,
          b.repr (ρ (σ ^ j.val) (ρ τ.1 (ρ g₀ v₁))) c₀ =
            if (σ ^ j.val * τ.1) • (g₀ : G ⧸ H) = c₀ then
              χ ⟨(r ((σ ^ j.val * τ.1) • (g₀ : G ⧸ H)))⁻¹ * (σ ^ j.val * τ.1 * g₀),
                (QuotientGroup.eq).mp (hr ((σ ^ j.val * τ.1) • (g₀ : G ⧸ H)))⟩
            else 0 := by
        intro τ
        have hact : ρ (σ ^ j.val) (ρ τ.1 (ρ g₀ v₁)) = ρ (σ ^ j.val * τ.1 * g₀) v₁ := by
          change (ρ (σ ^ j.val) * (ρ τ.1 * ρ g₀)) v₁ = _; rw [← map_mul, ← map_mul, mul_assoc]
        rw [hact]
        let c_τ : G ⧸ H := (σ ^ j.val * τ.1) • (g₀ : G ⧸ H)
        have hmem_τ : (r c_τ)⁻¹ * (σ ^ j.val * τ.1 * g₀) ∈ H := (QuotientGroup.eq).mp (hr c_τ)
        have hvec : ρ (σ ^ j.val * τ.1 * g₀) v₁ =
            χ ⟨(r c_τ)⁻¹ * (σ ^ j.val * τ.1 * g₀), hmem_τ⟩ • b c_τ := by
          rw [hb c_τ]
          have hmul : σ ^ j.val * τ.1 * g₀ = r c_τ * ((r c_τ)⁻¹ * (σ ^ j.val * τ.1 * g₀)) := by group
          conv_lhs => rw [hmul]
          rw [map_mul, Module.End.mul_apply, hχ ⟨(r c_τ)⁻¹ * (σ ^ j.val * τ.1 * g₀), hmem_τ⟩, map_smul]
        rw [hvec, map_smul b.repr, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
        by_cases hceq : c_τ = c₀
        · rw [if_pos hceq, if_pos hceq, mul_one]
        · rw [if_neg hceq, if_neg hceq, mul_zero]
      by_cases hjj : j = j₀
      · subst hjj
        rw [if_pos rfl, mul_assoc]
        congr 1
        have hiff : ∀ τ : I, ((σ ^ j.val * τ.1) • (g₀ : G ⧸ H) = c₀) ↔ τ.1 ∈ I_H := fun τ => by
          constructor
          · intro heq
            have h1 : τ.1 • (g₀ : G ⧸ H) = (g₀ : G ⧸ H) := by
              have := congrArg (fun x : G ⧸ H => (σ ^ j.val)⁻¹ • x) heq
              simpa [mul_smul, inv_smul_smul, c₀] using this
            have hmemH : g₀⁻¹ * τ.1 * g₀ ∈ H := by
              have h2 : (τ.1 * g₀)⁻¹ * g₀ ∈ H := (QuotientGroup.eq).mp h1
              have : g₀⁻¹ * τ.1 * g₀ = ((τ.1 * g₀)⁻¹ * g₀)⁻¹ := by group
              rw [this]; exact H.inv_mem h2
            exact (hI_H_mem τ.1).mpr ⟨τ.2, hmemH⟩
          · intro hmem
            have hτH := ((hI_H_mem τ.1).mp hmem).2
            change ((σ ^ j.val * τ.1 * g₀ : G) : G ⧸ H) = ((σ ^ j.val * g₀ : G) : G ⧸ H)
            rw [QuotientGroup.eq]
            have : (σ ^ j.val * τ.1 * g₀)⁻¹ * (σ ^ j.val * g₀) = (g₀⁻¹ * τ.1 * g₀)⁻¹ := by group
            rw [this]; exact H.inv_mem hτH
        have hterm' : ∀ τ : I, b.repr (ρ (σ ^ j.val) (ρ τ.1 (ρ g₀ v₁))) c₀ =
            if τ.1 ∈ I_H then χ ⟨(r c₀)⁻¹ * (σ ^ j.val * g₀), hmem_c0⟩ else 0 := by
          intro τ
          rw [hterm_calc τ]
          by_cases hτIH : τ.1 ∈ I_H
          · have hceq : (σ ^ j.val * τ.1) • (g₀ : G ⧸ H) = c₀ := (hiff τ).mpr hτIH
            rw [if_pos hceq, if_pos hτIH]
            have hτH : g₀⁻¹ * τ.1 * g₀ ∈ H := ((hI_H_mem τ.1).mp hτIH).2
            have hφ1 : χ ⟨g₀⁻¹ * τ.1 * g₀, hτH⟩ = 1 := htriv_IH τ.1 τ.2 hτH
            have hmul : (⟨(r ((σ ^ j.val * τ.1) • (g₀ : G ⧸ H)))⁻¹ * (σ ^ j.val * τ.1 * g₀),
                (QuotientGroup.eq).mp (hr _)⟩ : H) =
                ⟨(r c₀)⁻¹ * (σ ^ j.val * g₀), hmem_c0⟩ * ⟨g₀⁻¹ * τ.1 * g₀, hτH⟩ := by
              apply Subtype.ext
              change (r ((σ ^ j.val * τ.1) • (g₀ : G ⧸ H)))⁻¹ * (σ ^ j.val * τ.1 * g₀) =
                ((r c₀)⁻¹ * (σ ^ j.val * g₀)) * (g₀⁻¹ * τ.1 * g₀)
              rw [hceq]; group
            rw [hmul, map_mul, hφ1, mul_one]
          · rw [if_neg (mt (hiff τ).mp hτIH), if_neg hτIH]
        simp_rw [hterm']
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter fun τ : I => τ.1 ∈ I_H).card = Fintype.card I_H := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨τ, hτ⟩ => ⟨τ.1, (Finset.mem_filter.mp hτ).2⟩
              invFun := fun x => ⟨⟨x.1, ((hI_H_mem x.1).mp x.2).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [hcard]
      · rw [if_neg hjj]
        have hsum0 : ∑ τ : I, b.repr (ρ (σ ^ j.val) (ρ τ.1 (ρ g₀ v₁))) c₀ = 0 := by
          refine Finset.sum_eq_zero fun τ _ => ?_
          rw [hterm_calc τ, if_neg]
          intro heq
          exact hjj (hdisj j j₀ τ.1 τ.2 heq)
        rw [hsum0, mul_zero]
    simp_rw [hdiag] at hcoord
    rw [Finset.sum_eq_single j₀] at hcoord
    · rw [if_pos rfl] at hcoord
      have hI0 : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hIH0 : (Fintype.card I_H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hχ0 : χ ⟨(r c₀)⁻¹ * (σ ^ j₀.val * g₀), hmem_c0⟩ ≠ 0 := by
        intro h0
        have := norm_char_eq_one χ ⟨(r c₀)⁻¹ * (σ ^ j₀.val * g₀), hmem_c0⟩
        rw [h0, norm_zero] at this; norm_num at this
      have hfac0 : ((Fintype.card I : ℂ)⁻¹) * (Fintype.card I_H : ℂ) *
          χ ⟨(r c₀)⁻¹ * (σ ^ j₀.val * g₀), hmem_c0⟩ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (inv_ne_zero hI0) hIH0) hχ0
      exact (mul_eq_zero.mp hcoord).resolve_right hfac0
    · intro j _ hne; rw [if_neg hne, mul_zero]
    · intro h; exact absurd hj₀ h
  let bU : Module.Basis (Fin k) ℂ (LinearMap.range e_O) := Module.Basis.mk hli_U hspan_U
  have hbU_apply : ∀ j : Fin k, bU j = wVec j := fun j => by simp [bU]
  exact det_one_sub_smul_cyclic k hk_pos bU A_U t (χ σH)
    (fun j hj => by rw [hbU_apply, hbU_apply]; exact hshift j hj)
    (by rw [hbU_apply, hbU_apply]; exact hwrap)

/-- Ramified single `D`-orbit block determinant: when `χ|_{I_H} ≠ 1`, `e_O = 0` so `det = 1`. -/
private lemma orbit_block_det_ramified {G V_O : Type*} [Group G] [Fintype G]
    [AddCommGroup V_O] [Module ℂ V_O] [FiniteDimensional ℂ V_O]
    (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ))
    (H D I : Subgroup G)
    (r : (G ⧸ H) → G) (hr : ∀ c, (r c : G ⧸ H) = c)
    (v₁ : Fin d → ℂ) (χ : H →* ℂ) (b : Module.Basis (G ⧸ H) ℂ (Fin d → ℂ))
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁) (hb : ∀ c, b c = ρ (r c) v₁)
    (eI : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (heI_formula : ∀ v, eI v = ((Fintype.card I : ℂ)⁻¹) • ∑ τ : I, ρ τ.1 v)
    (heI_comm_D : ∀ x ∈ D, ρ x ∘ₗ eI = eI ∘ₗ ρ x)
    (g₀ : G)
    (hnot_IH : ¬ ∀ (τ : G), τ ∈ I → ∀ (hH : g₀⁻¹ * τ * g₀ ∈ H), χ ⟨g₀⁻¹ * τ * g₀, hH⟩ = 1)
    (inc : V_O →ₗ[ℂ] (Fin d → ℂ)) (hinc_inj : Function.Injective inc)
    (hinc_range : LinearMap.range inc = Submodule.span ℂ
      (Set.range fun i : {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c =
        Quotient.mk _ (g₀ : G ⧸ H)} => b i.1))
    (A_O e_O : V_O →ₗ[ℂ] V_O)
    (he_O : ∀ v : V_O, inc (e_O v) = eI (inc v))
    (hA_O_range : ∀ v ∈ LinearMap.range e_O, A_O v ∈ LinearMap.range e_O)
    (t : ℂ) :
    LinearMap.det (1 - t • (A_O.restrict hA_O_range)) = 1 := by
  let I_H : Subgroup G := I ⊓ H.map (MulAut.conj g₀).toMonoidHom
  have hI_H_mem : ∀ x : G, x ∈ I_H ↔ x ∈ I ∧ g₀⁻¹ * x * g₀ ∈ H := fun x => by
    simp only [I_H, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hxI, h, hh, rfl⟩; exact ⟨hxI, by simpa [mul_assoc] using hh⟩
    · rintro ⟨hxI, hxH⟩; exact ⟨hxI, g₀⁻¹ * x * g₀, hxH, by group⟩
  let φ_IH : I_H →* ℂ :=
    { toFun := fun x => χ ⟨g₀⁻¹ * x.1 * g₀, ((hI_H_mem x.1).mp x.2).2⟩
      map_one' := by change χ _ = 1; rw [← map_one χ]; congr 1; apply Subtype.ext; simp
      map_mul' := fun a b => by
        change χ _ = χ _ * χ _
        rw [← map_mul χ]
        congr 1; apply Subtype.ext
        change g₀⁻¹ * (a.1 * b.1) * g₀ = (g₀⁻¹ * a.1 * g₀) * (g₀⁻¹ * b.1 * g₀)
        group }
  have hnot_φ : ¬ ∀ x : I_H, φ_IH x = 1 := fun hall =>
    hnot_IH fun τ hτ hH => hall ⟨τ, (hI_H_mem τ).mpr ⟨hτ, hH⟩⟩
  have hρ_on_g : ∀ (x : G), ∃ α : ℂ, α ≠ 0 ∧ ρ x v₁ = α • b (x : G ⧸ H) := by
    intro x
    have hmem : (r (x : G ⧸ H))⁻¹ * x ∈ H := (QuotientGroup.eq).mp (hr (x : G ⧸ H))
    have hmul : x = r (x : G ⧸ H) * ((r (x : G ⧸ H))⁻¹ * x) := by group
    refine ⟨χ ⟨(r (x : G ⧸ H))⁻¹ * x, hmem⟩, ?_, ?_⟩
    · intro h0
      have := norm_char_eq_one χ ⟨(r (x : G ⧸ H))⁻¹ * x, hmem⟩
      rw [h0, norm_zero] at this; norm_num at this
    · rw [hb (x : G ⧸ H)]
      conv_lhs => rw [hmul]
      rw [map_mul, Module.End.mul_apply, hχ ⟨(r (x : G ⧸ H))⁻¹ * x, hmem⟩, map_smul]
  have heI_v0 : eI (ρ g₀ v₁) = 0 := by
    rw [heI_formula]
    let I_H_sub : Subgroup I := I_H.subgroupOf I
    have hsum0 : ∑ τ : I, ρ τ.1 (ρ g₀ v₁) = 0 := by
      let cosetMap : I → (I ⧸ I_H_sub) := QuotientGroup.mk
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (I ⧸ I_H_sub)))
        (g := cosetMap) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun q _ => ?_
      obtain ⟨τ₁, rfl⟩ := QuotientGroup.mk_surjective q
      have hfib : (Finset.univ.filter fun τ : I => cosetMap τ = QuotientGroup.mk τ₁) =
          Finset.univ.image (fun x : I_H => τ₁ * ⟨x.1, ((hI_H_mem x.1).mp x.2).1⟩) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cosetMap]
        constructor
        · intro hq
          have hmem : τ₁⁻¹ * τ ∈ I_H_sub := QuotientGroup.eq.mp hq.symm
          exact ⟨⟨(τ₁⁻¹ * τ).1, hmem⟩, Subtype.ext (by change τ₁.1 * (τ₁.1⁻¹ * τ.1) = τ.1; group)⟩
        · rintro ⟨x, rfl⟩
          symm
          rw [QuotientGroup.eq]
          change (τ₁⁻¹ * (τ₁ * ⟨x.1, ((hI_H_mem x.1).mp x.2).1⟩)).1 ∈ I_H
          simp [x.2]
      rw [hfib, Finset.sum_image (fun x₁ _ x₂ _ heq => Subtype.ext (by
        have := congrArg (fun z : I => (τ₁⁻¹ * z).1) heq
        simpa [mul_assoc] using this))]
      have hterm : ∀ x : I_H, ρ (τ₁ * ⟨x.1, ((hI_H_mem x.1).mp x.2).1⟩).1 (ρ g₀ v₁) =
          φ_IH x • ρ τ₁.1 (ρ g₀ v₁) := fun x => by
        have hmul : (τ₁.1 * x.1) * g₀ = τ₁.1 * g₀ * (g₀⁻¹ * x.1 * g₀) := by group
        change (ρ (τ₁.1 * x.1) * ρ g₀) v₁ = _
        rw [← map_mul, hmul, map_mul, Module.End.mul_apply,
          hχ ⟨g₀⁻¹ * x.1 * g₀, ((hI_H_mem x.1).mp x.2).2⟩, map_smul, map_mul,
          Module.End.mul_apply]
        rfl
      simp_rw [hterm]
      rw [← Finset.sum_smul, char_sum_subgroup I_H φ_IH, if_neg hnot_φ, zero_smul]
    rw [hsum0, smul_zero]
  have he_O_zero : e_O = 0 := by
    apply LinearMap.ext; intro v
    apply hinc_inj
    change inc (e_O v) = inc 0
    rw [he_O v, map_zero]
    have hv : inc v ∈ Submodule.span ℂ
        (Set.range fun i : {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c =
          Quotient.mk _ (g₀ : G ⧸ H)} => b i.1) := by
      rw [← hinc_range]; exact ⟨v, rfl⟩
    refine Submodule.span_induction (p := fun u _ => eI u = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨c, hc⟩, rfl⟩
      have hrel : MulAction.orbitRel D (G ⧸ H) c (g₀ : G ⧸ H) := Quotient.exact hc
      obtain ⟨⟨d0, hd0D⟩, hd0eq⟩ := hrel
      obtain ⟨α, hαne, hα⟩ := hρ_on_g (d0 * g₀)
      have hc_eq : ((d0 * g₀ : G) : G ⧸ H) = c := hd0eq
      have hb_eq : b c = α⁻¹ • ρ d0 (ρ g₀ v₁) := by
        rw [← hc_eq]
        symm
        rw [inv_smul_eq_iff₀ hαne]
        change (ρ d0 * ρ g₀) v₁ = α • b _
        rw [← map_mul]; exact hα
      change eI (b c) = 0
      rw [hb_eq, map_smul]
      have hcomm := congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f (ρ g₀ v₁))
        (heI_comm_D d0 hd0D)
      change ρ d0 (eI (ρ g₀ v₁)) = eI (ρ d0 (ρ g₀ v₁)) at hcomm
      rw [← hcomm, heI_v0, map_zero, smul_zero]
    · exact map_zero eI
    · intro u₁ u₂ _ _ h1 h2; rw [map_add, h1, h2, add_zero]
    · intro a u _ h1; rw [map_smul, h1, smul_zero]
  have hsub : Subsingleton (LinearMap.range e_O) := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
    rcases hx with ⟨u, rfl⟩; rcases hy with ⟨w, rfl⟩
    simp [he_O_zero]
  have h1 : (1 - t • A_O.restrict hA_O_range : LinearMap.range e_O →ₗ[ℂ] LinearMap.range e_O) = 1 :=
    LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [h1, map_one]

/-- Single `D`-orbit block determinant formula for an induced representation `ρ = Ind_H^G χ`. -/
private lemma orbit_block_det_eq (K E L₀ M : Type)
    [Field K] [Field E] [Field L₀] [Field M]
    [NumberField K] [NumberField E] [NumberField L₀] [NumberField M]
    [Algebra K E] [Algebra E L₀] [Algebra L₀ M] [Algebra K M] [Algebra E M] [Algebra K L₀]
    [IsScalarTower K E M] [IsScalarTower E L₀ M] [IsScalarTower K E L₀] [IsScalarTower K L₀ M]
    [FiniteDimensional K E] [FiniteDimensional E L₀] [FiniteDimensional L₀ M]
    [FiniteDimensional K M] [FiniteDimensional E M]
    [IsGalois E L₀] [IsGalois K M] [IsGalois E M]
    (d : ℕ) (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (eH : H ≃* (M ≃ₐ[E] M))
    (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (r : ((M ≃ₐ[K] M) ⧸ H) → (M ≃ₐ[K] M)) (hr : ∀ c, (r c : (M ≃ₐ[K] M) ⧸ H) = c)
    (v₁ : Fin d → ℂ) (χ : H →* ℂ) (b : Module.Basis ((M ≃ₐ[K] M) ⧸ H) ℂ (Fin d → ℂ))
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁) (hb : ∀ c, b c = ρ (r c) v₁)
    (χbar : (L₀ ≃ₐ[E] L₀) →* ℂ) (hχbar_inj : Function.Injective χbar)
    (hχbar_res : ∀ σ : M ≃ₐ[E] M, χbar (AlgEquiv.restrictNormalHom L₀ σ) = χ (eH.symm σ))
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
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver 𝔭.asIdeal]
    (I : Subgroup (M ≃ₐ[K] M)) (hI : ∀ τ : M ≃ₐ[K] M, τ ∈ I ↔ IsInInertia τ Q)
    (σ : M ≃ₐ[K] M) (hσ : IsFrobeniusAt σ Q (Ideal.absNorm 𝔭.asIdeal))
    (s : ℂ) (g₀ : M ≃ₐ[K] M) :
    let G := M ≃ₐ[K] M
    let D : Subgroup G := MulAction.stabilizer G Q
    let orb : MulAction.orbitRel.Quotient D (G ⧸ H) := Quotient.mk _ (g₀ : G ⧸ H)
    let T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
      1 - ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) • (ρ σ ∘ₗ inertiaProjection ρ Q)
    let Mmat := LinearMap.toMatrix b b T
    (Mmat.submatrix
      (fun i : {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c = orb} => i.1)
      (fun i : {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c = orb} => i.1)).det =
      (g (orbitEquivPrimesAbove K E M H eH heH_val comapSpec hcomapSpec 𝔭 Q orb).1 s)⁻¹ := by
  dsimp only
  let G := M ≃ₐ[K] M
  let D : Subgroup G := MulAction.stabilizer G Q
  let orb : MulAction.orbitRel.Quotient D (G ⧸ H) := Quotient.mk _ (g₀ : G ⧸ H)
  let t : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  let eI : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := inertiaProjection ρ Q
  let T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := 1 - t • (ρ σ ∘ₗ eI)
  let Oidx := {c : G ⧸ H // Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c = orb}
  let V_O : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ (Set.range fun i : Oidx => b i.1)
  obtain ⟨hI_le_D, heI_formula, heI_mul_left, heI_mul_right, heI_idem, heI_comm_D⟩ :=
    orbit_inertia_proj_facts d ρ 𝔭 Q I hI
  have hNp_pos : 0 < Ideal.absNorm 𝔭.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
    exact Nat.card_pos
  have hσD : σ ∈ D := (isFrobeniusAt_stabilizes σ Q _ hNp_pos hσ).1
  have hcoset_mul : ∀ (x : G) (c : G ⧸ H), (r (x • c))⁻¹ * x * r c ∈ H := by
    intro x c
    have h1 : ((r (x • c) : G) : G ⧸ H) = ((x * r c : G) : G ⧸ H) := by
      rw [hr (x • c)]
      conv_lhs => rw [← hr c]
      rfl
    simpa [mul_assoc] using (QuotientGroup.eq).mp h1
  have hρ_on_b : ∀ (x : G) (c : G ⧸ H),
      ρ x (b c) = χ ⟨(r (x • c))⁻¹ * x * r c, hcoset_mul x c⟩ • b (x • c) := by
    intro x c
    rw [hb c, hb (x • c)]
    have hmul : x * r c = r (x • c) * ((r (x • c))⁻¹ * x * r c) := by group
    change (ρ x * ρ (r c)) v₁ = _
    rw [← map_mul, hmul, map_mul, Module.End.mul_apply,
      hχ ⟨(r (x • c))⁻¹ * x * r c, hcoset_mul x c⟩, map_smul]
  have hD_pres_O : ∀ (x : G), x ∈ D → ∀ c : G ⧸ H,
      Quotient.mk (MulAction.orbitRel D (G ⧸ H)) c = orb →
      Quotient.mk (MulAction.orbitRel D (G ⧸ H)) (x • c) = orb := by
    intro x hx c hc
    rw [← hc]
    exact Quotient.sound ⟨⟨x, hx⟩, rfl⟩
  have hD_pres_VO : ∀ (x : G), x ∈ D → ∀ v ∈ V_O, ρ x v ∈ V_O := by
    intro x hx v hv
    refine Submodule.span_induction (p := fun u _ => ρ x u ∈ V_O) ?_ ?_ ?_ ?_ hv
    · rintro u ⟨⟨c, hc⟩, rfl⟩
      rw [hρ_on_b x c]
      exact V_O.smul_mem _ (Submodule.subset_span ⟨⟨x • c, hD_pres_O x hx c hc⟩, rfl⟩)
    · simp
    · intro u₁ u₂ _ _ h1 h2; rw [map_add]; exact V_O.add_mem h1 h2
    · intro a u _ h1; rw [map_smul]; exact V_O.smul_mem a h1
  have heI_pres_VO : ∀ v ∈ V_O, eI v ∈ V_O := by
    intro v hv
    rw [heI_formula]
    exact V_O.smul_mem _ (V_O.sum_mem fun τ _ => hD_pres_VO τ.1 (hI_le_D τ.1 τ.2) v hv)
  have hT_pres_VO : ∀ v ∈ V_O, T v ∈ V_O := fun v hv => by
    dsimp only [T]
    exact V_O.sub_mem hv (V_O.smul_mem t (hD_pres_VO σ hσD _ (heI_pres_VO v hv)))
  have hbO_li : LinearIndependent ℂ (fun i : Oidx => (⟨b i.1, Submodule.subset_span ⟨i, rfl⟩⟩ : V_O)) := by
    have h1 : LinearIndependent ℂ (fun i : Oidx => b i.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [linearIndependent_iff'] at h1 ⊢
    intro S c hsum i hi
    apply h1 S c _ i hi
    have := congrArg Subtype.val hsum
    simpa [Submodule.coe_sum, Submodule.coe_smul] using this
  have hbO_span : ⊤ ≤ Submodule.span ℂ
      (Set.range fun i : Oidx => (⟨b i.1, Submodule.subset_span ⟨i, rfl⟩⟩ : V_O)) := by
    intro ⟨v, hv⟩ _
    refine Submodule.span_induction (p := fun u hu => (⟨u, hu⟩ : V_O) ∈ _) ?_ ?_ ?_ ?_ hv
    · rintro u ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    · exact zero_mem _
    · intro u₁ u₂ hu₁ hu₂ h1 h2; exact add_mem h1 h2
    · intro a u hu h1; exact Submodule.smul_mem _ a h1
  let bO : Module.Basis Oidx ℂ V_O := Module.Basis.mk hbO_li hbO_span
  have hsub_eq_toMat : (LinearMap.toMatrix b b T).submatrix (fun i : Oidx => i.1) (fun i : Oidx => i.1) =
      LinearMap.toMatrix bO bO (T.restrict hT_pres_VO) := by
    ext i j
    simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply]
    have hbj : (bO j).1 = b j.1 := by simp [bO]
    have hval : T (b j.1) = ((T.restrict hT_pres_VO) (bO j)).1 := by rw [← hbj]; rfl
    have hexp := bO.sum_repr ((T.restrict hT_pres_VO) (bO j))
    have hexp_val : T (b j.1) = ∑ k : Oidx, (bO.repr ((T.restrict hT_pres_VO) (bO j)) k) • b k.1 := by
      conv_lhs => rw [hval, ← hexp, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hbk : (bO k).1 = b k.1 := by simp [bO]
      rw [Submodule.coe_smul, hbk]
    rw [hexp_val, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      b.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : k.1 ≠ i.1 := fun h => hki (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub_eq_toMat, LinearMap.det_toMatrix bO]
  let A_O : V_O →ₗ[ℂ] V_O := (ρ σ).restrict (hD_pres_VO σ hσD)
  let e_O : V_O →ₗ[ℂ] V_O := eI.restrict heI_pres_VO
  have hT_rest : T.restrict hT_pres_VO = 1 - t • (A_O ∘ₗ e_O) := by
    apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; rfl
  have he_O_idem : e_O ∘ₗ e_O = e_O := by
    apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
    exact congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f v) heI_idem
  have hA_O_comm : A_O ∘ₗ e_O = e_O ∘ₗ A_O := by
    apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
    exact congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f v) (heI_comm_D σ hσD)
  have hA_O_range : ∀ v ∈ LinearMap.range e_O, A_O v ∈ LinearMap.range e_O := by
    rintro v ⟨w, rfl⟩
    refine ⟨A_O w, ?_⟩
    exact (congrArg (fun f : V_O →ₗ[ℂ] V_O => f w) hA_O_comm).symm
  rw [hT_rest, det_one_sub_smul_comp_idemp A_O e_O he_O_idem t hA_O_range]
  -- Connect with orbit_frob_and_inertia_deg and eval_g_from_top_prime!
  let Q' : Ideal (𝓞 M) := g₀⁻¹ • Q
  let 𝔮 : HeightOneSpectrum (𝓞 E) :=
    (orbitEquivPrimesAbove K E M H eH heH_val comapSpec hcomapSpec 𝔭 Q orb).1
  have h𝔮_asIdeal : 𝔮.asIdeal = Q'.comap (algebraMap (𝓞 E) (𝓞 M)) := rfl
  have hQ'_prime : Q'.IsPrime :=
    Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv G (𝓞 M) g₀⁻¹)
  have : Q'.IsPrime := hQ'_prime
  have : Q'.LiesOver 𝔮.asIdeal := ⟨h𝔮_asIdeal.symm⟩
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  have : Q'.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q' 𝔮.asIdeal
  obtain ⟨hk_pos, habs_qI, ⟨τ₀, hτ₀I, hσH_mem, hσH_frob⟩, hdisj, hexh⟩ :=
    orbit_frob_and_inertia_deg K E M H eH heH_val 𝔭 Q I hI σ hσ g₀
  let k : ℕ := 𝔮.asIdeal.inertiaDeg (𝓞 K)
  let σH : H := ⟨g₀⁻¹ * (σ ^ k * τ₀) * g₀, hσH_mem⟩
  have hg_val := eval_g_from_top_prime E L₀ M eH χ χbar hχbar_inj hχbar_res g hg 𝔮 Q' (eH σH) hσH_frob s
  rw [MulEquiv.symm_apply_apply] at hg_val
  have htriv_iff : (∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1) ↔
      (∀ (τ : G), τ ∈ I → ∀ (hH : g₀⁻¹ * τ * g₀ ∈ H), χ ⟨g₀⁻¹ * τ * g₀, hH⟩ = 1) := by
    constructor
    · intro h τ hτ hH
      let hE : H := ⟨g₀⁻¹ * τ * g₀, hH⟩
      have hin : IsInInertia (eH hE) Q' := by
        rw [isInInertia_iff_quot_eq]
        intro y
        have hsmul : eH hE • y = hE.1 • y := Subtype.ext (heH_val hE (y : M))
        rw [hsmul]
        change (g₀⁻¹ * τ * g₀) • y - y ∈ g₀⁻¹ • Q
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul]
        have : g₀ * (g₀⁻¹ * τ * g₀) = τ * g₀ := by group
        rw [this, mul_smul]
        exact (isInInertia_iff_quot_eq τ Q).mp ((hI τ).mp hτ) (g₀ • y)
      have := h (eH hE) hin
      rwa [MulEquiv.symm_apply_apply] at this
    · intro h τ hτ
      let x : G := g₀ * (eH.symm τ).1 * g₀⁻¹
      have hxI : x ∈ I := by
        rw [hI, isInInertia_iff_quot_eq]
        intro y
        have h1 := (isInInertia_iff_quot_eq τ Q').mp hτ (g₀⁻¹ • y)
        have hsmul : τ • (g₀⁻¹ • y) = (eH.symm τ).1 • (g₀⁻¹ • y) := by
          apply Subtype.ext
          have := heH_val (eH.symm τ) (g₀⁻¹ • y : M)
          rwa [MulEquiv.apply_symm_apply] at this
        rw [hsmul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul,
          ← mul_smul, smul_inv_smul] at h1
        simpa [x, mul_assoc] using h1
      have hxH : g₀⁻¹ * x * g₀ ∈ H := by simp [x, mul_assoc]
      have h1 := h x hxI hxH
      have heq : (⟨g₀⁻¹ * x * g₀, hxH⟩ : H) = eH.symm τ := Subtype.ext (by dsimp only [x]; group)
      rwa [heq] at h1
  by_cases htriv : ∀ τ : M ≃ₐ[E] M, IsInInertia τ Q' → χ (eH.symm τ) = 1
  · rw [hg_val, if_pos htriv, inv_inv]
    have htk : t ^ k = (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) := by
      dsimp only [t]
      have heq1 : ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ k =
          ((Ideal.absNorm 𝔭.asIdeal ^ k : ℕ) : ℂ) ^ (-s) := by
        have hNp_ne : (Ideal.absNorm 𝔭.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp_pos.ne'
        have hNpk_ne : ((Ideal.absNorm 𝔭.asIdeal ^ k : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero k hNp_pos.ne')
        rw [Complex.cpow_def_of_ne_zero hNp_ne, Complex.cpow_def_of_ne_zero hNpk_ne,
          ← Complex.exp_nat_mul]
        congr 1
        have hlog : Complex.log ((Ideal.absNorm 𝔭.asIdeal ^ k : ℕ) : ℂ) =
            (k : ℂ) * Complex.log (Ideal.absNorm 𝔭.asIdeal : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (Ideal.absNorm 𝔭.asIdeal),
            ← Complex.ofReal_log (Nat.cast_nonneg _), ← Complex.ofReal_log (Nat.cast_nonneg _),
            Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
        rw [hlog]
        ring
      have habs_q : Ideal.absNorm 𝔮.asIdeal = Ideal.absNorm 𝔭.asIdeal ^ k := habs_qI
      rw [heq1, ← habs_q]
    rw [← htk]
    exact orbit_block_det_unramified d ρ H D I σ hσD r hr v₁ χ b hχ hb eI
      heI_formula heI_mul_left heI_mul_right heI_comm_D hI_le_D g₀ k hk_pos τ₀ hτ₀I hσH_mem
      hdisj hexh (htriv_iff.mp htriv) V_O.subtype Subtype.val_injective (Submodule.range_subtype V_O)
      A_O e_O (fun _ => rfl) (fun _ => rfl) hA_O_range t
  · rw [hg_val, if_neg htriv, inv_one]
    exact orbit_block_det_ramified d ρ H D I r hr v₁ χ b hχ hb eI
      heI_formula heI_comm_D g₀ (mt htriv_iff.mpr htriv) V_O.subtype Subtype.val_injective
      (Submodule.range_subtype V_O) A_O e_O (fun _ => rfl) hA_O_range t

/-- Universal `d`-dimensional fiber factor identity `f 𝔭 s = ∏' (𝔮 : comapSpec ⁻¹' {𝔭}), g 𝔮.1 s`. -/
private lemma monomial_fiber_factor_gen (K E L₀ M : Type)
    [Field K] [Field E] [Field L₀] [Field M]
    [NumberField K] [NumberField E] [NumberField L₀] [NumberField M]
    [Algebra K E] [Algebra E L₀] [Algebra L₀ M] [Algebra K M] [Algebra E M] [Algebra K L₀]
    [IsScalarTower K E M] [IsScalarTower E L₀ M] [IsScalarTower K E L₀] [IsScalarTower K L₀ M]
    [FiniteDimensional K E] [FiniteDimensional E L₀] [FiniteDimensional L₀ M]
    [FiniteDimensional K M] [FiniteDimensional E M]
    [IsGalois E L₀] [IsGalois K M] [IsGalois E M]
    (d : ℕ) (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ))
    (H : Subgroup (M ≃ₐ[K] M)) (eH : H ≃* (M ≃ₐ[E] M))
    (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (r : ((M ≃ₐ[K] M) ⧸ H) → (M ≃ₐ[K] M)) (hr : ∀ c, (r c : (M ≃ₐ[K] M) ⧸ H) = c)
    (v₁ : Fin d → ℂ) (χ : H →* ℂ) (b : Module.Basis ((M ≃ₐ[K] M) ⧸ H) ℂ (Fin d → ℂ))
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁) (hb : ∀ c, b c = ρ (r c) v₁)
    (χbar : (L₀ ≃ₐ[E] L₀) →* ℂ) (hχbar_inj : Function.Injective χbar)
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
  let G := M ≃ₐ[K] M
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) 𝔭.asIdeal
  have : Q.IsMaximal := hQmax
  have : Q.IsPrime := hQmax.isPrime
  have : Q.LiesOver 𝔭.asIdeal := hQover
  have hQ_comap : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal := (Ideal.over_def Q 𝔭.asIdeal).symm
  obtain ⟨I, hI⟩ := inertia_subgroup (K := K) (M := M) Q
  obtain ⟨σ, hσ⟩ := exists_frobenius_at_prime K M 𝔭 Q hQ_comap
  let D : Subgroup G := MulAction.stabilizer G Q
  let π : (G ⧸ H) → MulAction.orbitRel.Quotient D (G ⧸ H) := Quotient.mk _
  let eOrb := orbitEquivPrimesAbove K E M H eH heH_val comapSpec hcomapSpec 𝔭 Q
  have : Fintype (comapSpec ⁻¹' {𝔭}) := Fintype.ofEquiv _ eOrb
  rw [hf 𝔭 Q σ inferInstance hQ_comap hσ s, localFactor, ← LinearMap.det_toMatrix b]
  let T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    1 - ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) • (ρ σ ∘ₗ inertiaProjection ρ Q)
  -- Verify T is block-diagonal across D-orbits on G ⧸ H
  have hNp_pos : 0 < Ideal.absNorm 𝔭.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
    exact Nat.card_pos
  have hσD : σ ∈ D := (isFrobeniusAt_stabilizes σ Q _ hNp_pos hσ).1
  have hI_le_D : ∀ τ ∈ I, τ ∈ D := by
    intro τ hτ
    have hτ' := (hI τ).mp hτ
    rw [isInInertia_iff_quot_eq] at hτ'
    change τ • Q = Q
    have hle : τ • Q ≤ Q := by
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      have h1 := hτ' (τ⁻¹ • y); rw [smul_inv_smul] at h1
      have : y = (y - τ⁻¹ • y) + τ⁻¹ • y := by ring
      rw [this]; exact Q.add_mem h1 hy
    apply le_antisymm hle
    have hinv_le : τ⁻¹ • Q ≤ Q := by
      have hτinv := (hI τ⁻¹).mp (I.inv_mem hτ)
      rw [isInInertia_iff_quot_eq] at hτinv
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at hy
      have h1 := hτinv (τ • y); rw [inv_smul_smul] at h1
      have : y = (y - τ • y) + τ • y := by ring
      rw [this]; exact Q.add_mem h1 hy
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hinv_le (Ideal.smul_mem_pointwise_smul _ _ _ hy)
  have hcoset_mul : ∀ (x : G) (c : G ⧸ H), (r (x • c))⁻¹ * x * r c ∈ H := by
    intro x c
    have h1 : ((r (x • c) : G) : G ⧸ H) = ((x * r c : G) : G ⧸ H) := by
      rw [hr (x • c)]
      conv_lhs => rw [← hr c]
      rfl
    simpa [mul_assoc] using (QuotientGroup.eq).mp h1
  have hρ_on_b : ∀ (x : G) (c : G ⧸ H),
      ρ x (b c) = χ ⟨(r (x • c))⁻¹ * x * r c, hcoset_mul x c⟩ • b (x • c) := by
    intro x c
    rw [hb c, hb (x • c)]
    have hmul : x * r c = r (x • c) * ((r (x • c))⁻¹ * x * r c) := by group
    change (ρ x * ρ (r c)) v₁ = _
    rw [← map_mul, hmul, map_mul, Module.End.mul_apply,
      hχ ⟨(r (x • c))⁻¹ * x * r c, hcoset_mul x c⟩, map_smul]
  have hblock : ∀ i j : G ⧸ H, π i ≠ π j → LinearMap.toMatrix b b T i j = 0 := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    dsimp only [T, inertiaProjection]
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, map_sub, map_smul, map_sum, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
    have hji : j ≠ i := fun h => hij (h ▸ rfl)
    rw [if_neg hji]
    have hsum0 : ∑ τ ∈ Finset.univ.filter (fun τ : G => IsInInertia τ Q),
        b.repr (ρ σ (ρ τ (b j))) i = 0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hτD : τ ∈ D := hI_le_D τ ((hI τ).mpr (Finset.mem_filter.mp hτ).2)
      have hστD : σ * τ ∈ D := D.mul_mem hσD hτD
      have h1 : ρ σ (ρ τ (b j)) = ρ (σ * τ) (b j) := by
        change (ρ σ * ρ τ) (b j) = _; rw [← map_mul]
      rw [h1, hρ_on_b (σ * τ) j, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
        Finsupp.single_apply]
      have hne : (σ * τ) • j ≠ i := by
        intro heq
        apply hij
        rw [← heq]
        exact Quotient.sound ⟨⟨σ * τ, hστD⟩, rfl⟩
      rw [if_neg hne, mul_zero]
    rw [hsum0, mul_zero, mul_zero, sub_zero]
  rw [det_block_diagonal π (LinearMap.toMatrix b b T) hblock]
  have hdet_each : ∀ orb : MulAction.orbitRel.Quotient D (G ⧸ H),
      ((LinearMap.toMatrix b b T).submatrix
        (fun i : {c : G ⧸ H // π c = orb} => i.1)
        (fun i : {c : G ⧸ H // π c = orb} => i.1)).det = (g (eOrb orb).1 s)⁻¹ := by
    intro orb
    obtain ⟨c₀, rfl⟩ := Quotient.exists_rep orb
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective c₀
    exact orbit_block_det_eq K E L₀ M d ρ H eH heH_val r hr v₁ χ b hχ hb
      χbar hχbar_inj hχbar_res g hg comapSpec hcomapSpec 𝔭 Q I hI σ hσ s g₀
  simp_rw [hdet_each]
  rw [Finset.prod_inv_distrib, inv_inv, tprod_eq_prod (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
  exact Equiv.prod_comp eOrb (fun 𝔮 : comapSpec ⁻¹' {𝔭} => g 𝔮.1 s)

-- ### Part 4: Assembly of General d-Dimensional Monomial Artin Induction

private lemma monomial_artin_on_tower_gen
    (hAb : ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
      [FiniteDimensional E L] [IsGalois E L]
      (χ : (L ≃ₐ[E] L) →* ℂ), Function.Injective χ →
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
    [IsGalois E L₀] [IsGalois K M] [IsGalois E M]
    (d : ℕ) (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ))
    (H : Subgroup (M ≃ₐ[K] M))
    (eH : H ≃* (M ≃ₐ[E] M)) (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (r : ((M ≃ₐ[K] M) ⧸ H) → (M ≃ₐ[K] M)) (hr : ∀ c, (r c : (M ≃ₐ[K] M) ⧸ H) = c)
    (v₁ : Fin d → ℂ) (χ : H →* ℂ) (b : Module.Basis ((M ≃ₐ[K] M) ⧸ H) ℂ (Fin d → ℂ))
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁) (hb : ∀ c, b c = ρ (r c) v₁)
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
  obtain ⟨F, hFdiff, hFeq⟩ := hAb E L₀ χbar hχbar_inj hcomm_L₀ hχbar_ne g hg_spec
  let comapSpec : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K) := fun 𝔮 =>
    ⟨𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)), Ideal.IsPrime.comap _,
      mt Ideal.eq_bot_of_comap_eq_bot 𝔮.ne_bot⟩
  refine ⟨F, hFdiff, fun s hs => ?_⟩
  rw [hFeq s hs]
  exact tprod_eq_of_fiber_match K E f g comapSpec s hs (fun 𝔮 => hg_norm 𝔮 s) fun 𝔭 =>
    monomial_fiber_factor_gen K E L₀ M d ρ H eH heH_val r hr v₁ χ b hχ hb
      χbar hχbar_inj hχbar_res f hf g hg_spec comapSpec (fun _ => rfl) 𝔭 s

private lemma monomial_artin_on_subfield_gen
    (hAb : ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
      [FiniteDimensional E L] [IsGalois E L]
      (χ : (L ≃ₐ[E] L) →* ℂ), Function.Injective χ →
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
    [IsGalois K M] [IsGalois E M]
    (d : ℕ) (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ))
    (H : Subgroup (M ≃ₐ[K] M))
    (eH : H ≃* (M ≃ₐ[E] M)) (heH_val : ∀ (h : H) (x : M), eH h x = h.1 x)
    (r : ((M ≃ₐ[K] M) ⧸ H) → (M ≃ₐ[K] M)) (hr : ∀ c, (r c : (M ≃ₐ[K] M) ⧸ H) = c)
    (v₁ : Fin d → ℂ) (χ : H →* ℂ) (b : Module.Basis ((M ≃ₐ[K] M) ⧸ H) ℂ (Fin d → ℂ))
    (hχ : ∀ h : H, ρ h v₁ = χ h • v₁) (hb : ∀ c, b c = ρ (r c) v₁)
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
  let _ : Field L₀ := inferInstance
  let _ : Algebra E L₀ := inferInstance
  let _ : Algebra L₀ M := inferInstance
  have : IsScalarTower E L₀ M := inferInstance
  let _ : Algebra K L₀ := ((algebraMap E L₀).comp (algebraMap K E)).toAlgebra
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
  exact monomial_artin_on_tower_gen hAb K E L₀ M d ρ H eH heH_val r hr v₁ χ b hχ hb
    hχne N_E rfl hres_ker f hf

private lemma monomial_artin_of_abelian_gen
    (hAb : ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
      [FiniteDimensional E L] [IsGalois E L]
      (χ : (L ≃ₐ[E] L) →* ℂ), Function.Injective χ →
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
    (d : ℕ) (hd : 2 ≤ d) (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ))
    (hρirr : IsIrreducibleRep ρ)
    (H : Subgroup (M ≃ₐ[K] M)) (W : Submodule ℂ (Fin d → ℂ))
    (hH : H.index = d) (hW : Module.finrank ℂ W = 1)
    (hWstab : ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W)
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s := by
  let r : ((M ≃ₐ[K] M) ⧸ H) → (M ≃ₐ[K] M) := Quotient.out
  have hr : ∀ c : (M ≃ₐ[K] M) ⧸ H, (r c : (M ≃ₐ[K] M) ⧸ H) = c := Quotient.out_eq
  obtain ⟨v₁, χ, b, _, _, hχ, hb, hχne⟩ :=
    monomial_char_and_basis_gen d hd ρ hρirr H hH W hW hWstab r hr
  let E : Type := IntermediateField.fixedField H
  let _ : Field E := inferInstance
  let _ : Algebra K E := inferInstance
  let _ : Algebra E M := inferInstance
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
  exact monomial_artin_on_subfield_gen hAb K E M d ρ H eH heH_val r hr v₁ χ b hχ hb hχne f hf

end Helpers

/-- Abelian Artin conjecture in scalar form over arbitrary number fields `E`
(Hecke's theorem for faithful nontrivial characters of finite abelian extensions). -/
def H1 : Prop :=
  ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    [FiniteDimensional E L] [IsGalois E L]
    (χ : (L ≃ₐ[E] L) →* ℂ), Function.Injective χ →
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

/-- Non-monomial faithful irreducible `d ≥ 3` Artin conjecture over number fields of degree
greater than `2`: no index-`d` subgroup of `Gal(M/K)` stabilizes a `1`-dimensional subspace of `ℂ^d`. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (d : ℕ), 2 < Module.finrank ℚ K → 3 ≤ d →
    ∀ (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
      Function.Injective ρ → IsIrreducibleRep ρ →
      (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) →
      6 ≤ Nat.card (M ≃ₐ[K] M) → d + 1 ≤ Nat.card (M ≃ₐ[K] M) →
      (¬ ∃ (H : Subgroup (M ≃ₐ[K] M)) (W : Submodule ℂ (Fin d → ℂ)),
        H.index = d ∧ Module.finrank ℂ W = 1 ∧ ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W) →
      ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
        (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
          q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
          IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1_H2_R1.H2 := by
  intro hAb hNonMon K M _ _ _ _ _ _ _ d hdimK hd3 ρ hρinj hρirr hnonab hcard6 hcardd f hf
  by_cases hmon : ∃ (H : Subgroup (M ≃ₐ[K] M)) (W : Submodule ℂ (Fin d → ℂ)),
      H.index = d ∧ Module.finrank ℂ W = 1 ∧ ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W
  · obtain ⟨H, W, hH, hW, hWstab⟩ := hmon
    exact monomial_artin_of_abelian_gen hAb K M d (by omega) ρ hρirr H W hH hW hWstab f hf
  · exact hNonMon K M d hdimK hd3 ρ hρinj hρirr hnonab hcard6 hcardd hmon f hf

end OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1_H2_R1_H2_R1
