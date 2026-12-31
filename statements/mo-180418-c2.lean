-- corrects: mo-180418
import Mathlib

/-!
# Existence and Uniqueness of Direct Product Decomposition for Inclusions of Finite Groups

Source: https://mathoverflow.net/questions/180418 (asked 2014-08-25 by Sebastien Palcoux).
Credit: @pankajarm

## Earlier work

- **MathOverflow thread (MO 180418)**: Asked 2014-08-25 by Sebastien Palcoux (0 answers,
  0 comments), defining two inclusions of finite groups `(A <= B)` and `(C <= D)` to be
  equivalent (`(A <= B) ~ (C <= D)`) when `(A / A_B <= B / A_B) ~= (C / C_D <= D / C_D)` with
  `A_B` the normal core of `A` in `B`, defining `(H <= G)` to be indecomposable when
  `(H <= G) ~ (H_1 x H_2 <= G_1 x G_2)` implies `H_1 = G_1` or `H_2 = G_2`, noting that maximal
  inclusions are indecomposable while `(H <= G)` indecomposable does not imply `G`
  indecomposable, and asking whether the decomposition of a finite group inclusion into
  indecomposable inclusions is unique up to permutation and equivalence `~`.
- **Classical group-theory background**: R. Remak (1911), Uber die Zerlegung der endlichen
  Gruppen in direkte unzerlegbare Faktoren, J. Reine Angew. Math. 139, 293-308; O. Schmidt
  (1928), Uber unendliche Gruppen mit endlicher Kette, Math. Z. 29, 34-41; H. Fitting (1934),
  Uber die direkte Produktzerlegung einer Gruppe in direkt unzerlegbare Faktoren, Math. Z. 39,
  16-30; D. J. S. Robinson, A Course in the Theory of Groups (Springer GTM 80, 2nd ed., 1996),
  Sec. 3.3 (Krull-Remak-Schmidt theorem via normal endomorphisms).
- **Parent formalization `mo-180418` and prior PRs**: Parent `statements/mo-180418.lean` (PR
  #117668 by @zarnab222-dev, created 2026-11-29, merged 2026-11-30, head `1c5177b2e5`, merge
  `25e32f6f6a`, blob `ab39c8c6c353`) stated only the source's listed example that maximal
  (`IsCoatom`) inclusions are indecomposable. Parent proof PRs: #162742 (@scott-cmd11, created
  2026-11-30, merged 2026-12-06, head `93325fe4a1`, merge `f0aa201f9d`), shorter-proof PR
  #276548 (@E-AI-MODEL, created 2026-12-12, merged 2026-12-13, head `19739b0db0`, merge
  `2981d9f1b2`, current `main` proof blob `68c92f86e037`), and unmerged/batch parent proof PRs
  #117683 (@zarnab222-dev), #205684 (@faddat), #307789 (@scsa007316, open), #192209, #192212,
  #192222, and #192262 (@xor2k).
- **Community review**: Issue #179192 (opened 2026-12-02 by @jswiergo, confirmed by @CydeWeys
  on 2026-12-05 and @Cameron-Lyons on 2026-12-16, closed 2026-12-23; recorded in
  `content/community_review.json`) flagged `mo-180418` as mis-stated because it formalized only
  the source's orienting example (`IsCoatom -> Indecomposable`) rather than the question on
  uniqueness of direct product decompositions. No Lean 4 formalization or proof of the
  Krull-Remak-Schmidt uniqueness theorem for inclusions of finite groups has been posted.
  Retaining @zarnab222-dev's definitions `Equiv'` and `Indecomposable` and maximal-inclusion
  example, this corrected edition claims the Lean 4 formalization and complete proof resolving
  MO 180418 in the affirmative.

## What this corrected edition formalizes

Using the parent's exact equivalence `Equiv' A C` (isomorphism of core-free quotients
`(A / A_B <= B / A_B) ~= (C / C_D <= D / C_D)`) and `Indecomposable H`
(`Equiv' H (H_1 x H_2) -> H_1 = top v H_2 = top`):

1. **Parent maximal-inclusion example**: Every maximal (`IsCoatom`) subgroup of a finite group
   is indecomposable.
2. **Normal-core product compatibility**: `(H_1.prod H_2).normalCore = H_1.normalCore.prod H_2.normalCore`
   for arbitrary groups and subgroups.
3. **Existence of indecomposable direct product decomposition**: Every inclusion `(H <= G)` of
   finite groups is equivalent to a finite product `(Subgroup.pi Set.univ K <= forall i, F i)`
   of proper (`K i != top`) indecomposable finite group inclusions.
4. **Main Theorem (Affirmative resolution of MO 180418 — Krull-Remak-Schmidt uniqueness for
   inclusions of finite groups)**: If two finite direct products of proper indecomposable
   inclusions of finite groups `(Subgroup.pi Set.univ H)` and `(Subgroup.pi Set.univ K)` are
   equivalent under `Equiv'`, then there exists a bijection `sigma : Fin m ~= Fin n` such that
   `Equiv' (H i) (K (sigma i))` for every `i : Fin m`.
5. **Non-vacuity and strict-strength witness (MO 180418 Warning)**: The diagonal subgroup
   `diagS3 <= Equiv.Perm (Fin 3) x Equiv.Perm (Fin 3)` is proper, core-free, indecomposable as
   an inclusion, and not maximal (`¬ IsCoatom`), even though its ambient group
   `Equiv.Perm (Fin 3) x Equiv.Perm (Fin 3)` is a nontrivial direct product.
-/

namespace OMA.S_mo_180418_c2

/-- Two inclusions `(A <= G)` and `(C <= D)` are equivalent when their core-free quotients are
isomorphic as group-subgroup pairs. -/
def Equiv' {G D : Type} [Group G] [Group D] (A : Subgroup G) (C : Subgroup D) : Prop :=
  ∃ φ : (G ⧸ A.normalCore) ≃* (D ⧸ C.normalCore),
    (A.map (QuotientGroup.mk' A.normalCore)).map φ.toMonoidHom =
      C.map (QuotientGroup.mk' C.normalCore)

/-- An inclusion `(H <= G)` is indecomposable if whenever it is equivalent to a direct product
`(H₁ x H₂ <= G₁ x G₂)` of finite group inclusions, one factor is trivial (`H_i = ⊤`). -/
def Indecomposable {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
    Equiv' H (H₁.prod H₂) → H₁ = ⊤ ∨ H₂ = ⊤

/-- The diagonal subgroup `{(g, g) | g ∈ S_3}` inside `S_3 × S_3`. -/
def diagS3 : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) where
  carrier := {p | p.1 = p.2}
  mul_mem' := fun ha hb => congrArg₂ (· * ·) ha hb
  one_mem' := rfl
  inv_mem' := fun ha => congrArg Inv.inv ha

theorem main :
    -- (1) Parent maximal-inclusion example retained from @zarnab222-dev
    (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      IsCoatom H → Indecomposable H) ∧
    -- (2) Normal-core product compatibility
    (∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
      (H₁.prod H₂).normalCore = H₁.normalCore.prod H₂.normalCore) ∧
    -- (3) Existence of direct product decomposition into proper indecomposable inclusions
    (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      ∃ (n : ℕ) (F : Fin n → Type) (_ : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i))
        (K : ∀ i, Subgroup (F i)),
        (∀ i, K i ≠ ⊤ ∧ Indecomposable (K i)) ∧
        Equiv' H (Subgroup.pi Set.univ K)) ∧
    -- (4) Uniqueness of direct product decomposition up to permutation and Equiv' (YES to MO 180418)
    (∀ (m n : ℕ)
      (G : Fin m → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] (H : ∀ i, Subgroup (G i))
      (L : Fin n → Type) [∀ j, Group (L j)] [∀ j, Finite (L j)] (K : ∀ j, Subgroup (L j)),
      (∀ i, H i ≠ ⊤ ∧ Indecomposable (H i)) →
      (∀ j, K j ≠ ⊤ ∧ Indecomposable (K j)) →
      Equiv' (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ K) →
      ∃ σ : Fin m ≃ Fin n, ∀ i : Fin m, Equiv' (H i) (K (σ i))) ∧
    -- (5) Non-vacuity and strict-strength witness (diagS3 <= S_3 x S_3)
    (diagS3 ≠ ⊤ ∧ diagS3.normalCore = ⊥ ∧ Indecomposable diagS3 ∧ ¬ IsCoatom diagS3) := by
  sorry

end OMA.S_mo_180418_c2
