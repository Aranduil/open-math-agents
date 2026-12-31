-- corrects: mo-161038
import Mathlib

/-!
# Two-periodic involution homology and mod-2 homology of a simplicial complex

Source: https://mathoverflow.net/questions/161038 (Tom Goodwillie, 2014-03-21).

The parent statement `mo-161038` (statement PR #163611 `@bry789123-star`, created 2026-11-30,
merged 2026-12-08; proof PR #226580 `@faddat`, created & merged 2026-12-08; closed proof PRs
#226407 `@bigdegenenergy` and #227073 `@Interne52105110`, 2026-12-08; open proof PR #227999
`@bry789123-star`, 2026-12-08; open shorter-proof PR #333568 `@gyy147852qq-boop`, 2026-12-22;
flagged in `content/community_review.json` and issue #233110) proved only the background premise
`I (I x) = x`, omitting the 2-periodic chain complex `1 - I`, `1 + I` and the asked-for
isomorphism between its homology and the 2-periodic mod-2 homology of `K`.

This corrected edition formalizes the complete Goodwillie 2-periodic homology theorem for EVERY
abstract simplicial complex `K : AbstractSimplicialComplex V` (with no vertex ordering, no
orientation, and no finiteness restriction):
1. **Involution and 2-Periodic Complex on `P(K)`**:
   On the free abelian group `P(K) = (K.faces ->_0 Z)` with basis all simplices of `K` (all
   dimensions together), the map `I K` sending each simplex `sigma` to
   `sum_{tau <= sigma, tau in K.faces} (-1)^(tau.card - 1) * tau` satisfies `I K (I K x) = x`,
   so `dMinus K = 1 - I K` and `dPlus K = 1 + I K` satisfy `(1 - I)(1 + I) = 0` and
   `(1 + I)(1 - I) = 0`, defining the 2-periodic homology groups
   `HPerEven K = ker(1 - I) / im(1 + I)` and `HPerOdd K = ker(1 + I) / im(1 - I)`.
2. **Mod-2 Simplicial Chain Complex of `K`**:
   On `ChainMod2 K n = ({sigma : K.faces // sigma.1.card = n + 1} ->_0 ZMod 2)`, the unordered
   mod-2 boundary map `bdryMod2 K n` sending `sigma` to `sum_{v in sigma} (sigma \ {v})` satisfies
   `bdryMod2 K n o bdryMod2 K (n + 1) = 0`, defining the mod-2 homology groups `HMod2 K n` and
   their 2-periodic direct sums `HMod2Even K = bigoplus_{k : N} HMod2 K (2 * k)` and
   `HMod2Odd K = bigoplus_{k : N} HMod2 K (2 * k + 1)`.
3. **Two-Torsion**:
   Every element of `HPerEven K` and `HPerOdd K` has order dividing `2` (`x + x = 0`).
4. **Main Periodic Mod-2 Homology Isomorphism**:
   For EVERY type `V : Type` and EVERY `K : AbstractSimplicialComplex V`, there are additive group
   isomorphisms `HPerEven K ~=+ HMod2Even K` and `HPerOdd K ~=+ HMod2Odd K` (with parity fixed so
   that a single vertex has `HPerEven ~= ZMod 2` and `HPerOdd = 0`).

Earlier work:
- MathOverflow 161038 comments (0 answers, 2014-03-21 to 2014-04-03): `Vidit Nanda` (#411308)
  asked to clarify `P(K)`; `Ben Wieland` (#413547, #414166) linked `I` to Verdier duality and
  self-dual sheaves/cosheaves; `Tom Goodwillie` (#413846, #414475, #414476) noted cosheaves,
  PL direct limits, and scissors-congruence motivation.
- Upstream parent `mo-161038` (`statements/mo-161038.lean` PR #163611 `@bry789123-star`, merged
  2026-12-08; `proofs/mo-161038.lean` PR #226580 `@faddat`, merged 2026-12-08; closed proof PRs
  #226407 `@bigdegenenergy`, #227073 `@Interne52105110`; open proof PRs #227999 `@bry789123-star`
  and #333568 `@gyy147852qq-boop`) proved only `I (I x) = x`.
- Review issue #233110 (`@CydeWeys`, 2026-12-09, confirmed by `@mradon1337` 2026-12-09 and
  `@Cameron-Lyons` 2026-12-14, closed 2026-12-29): `@ckpxgfnksd-max` (2026-12-09) posted a prose
  proof outline for finite simplicial complexes using the augmented `Z[C_2]`-free modules
  `P^+(sigma)`, an alternating Cech/nerve double complex, and finite numerical verification (no
  Lean formalization was posted).
-/

namespace OMA.S_mo_161038_c2

/-- The involution `I` on `P(K) = (K.faces ->_0 Z)` sending each simplex `sigma` to
`sum_{tau <= sigma, tau in K.faces} (-1)^(tau.card - 1) * tau`. -/
noncomputable def I {V : Type} (K : AbstractSimplicialComplex V) :
    (K.faces →₀ ℤ) →ₗ[ℤ] (K.faces →₀ ℤ) :=
  open Classical in
  Finsupp.linearCombination ℤ fun σ : K.faces =>
    ∑ τ ∈ σ.1.powerset.subtype (· ∈ K.faces), Finsupp.single τ ((-1 : ℤ) ^ (τ.1.card - 1))

/-- The even-to-odd differential `1 - I` on `P(K)`. -/
noncomputable def dMinus {V : Type} (K : AbstractSimplicialComplex V) :
    (K.faces →₀ ℤ) →ₗ[ℤ] (K.faces →₀ ℤ) :=
  LinearMap.id - I K

/-- The odd-to-even differential `1 + I` on `P(K)`. -/
noncomputable def dPlus {V : Type} (K : AbstractSimplicialComplex V) :
    (K.faces →₀ ℤ) →ₗ[ℤ] (K.faces →₀ ℤ) :=
  LinearMap.id + I K

/-- Even-degree homology `ker(1 - I) / im(1 + I)` of the 2-periodic complex on `P(K)`. -/
abbrev HPerEven {V : Type} (K : AbstractSimplicialComplex V) : Type :=
  LinearMap.ker (dMinus K) ⧸ (LinearMap.range (dPlus K)).comap (LinearMap.ker (dMinus K)).subtype

/-- Odd-degree homology `ker(1 + I) / im(1 - I)` of the 2-periodic complex on `P(K)`. -/
abbrev HPerOdd {V : Type} (K : AbstractSimplicialComplex V) : Type :=
  LinearMap.ker (dPlus K) ⧸ (LinearMap.range (dMinus K)).comap (LinearMap.ker (dPlus K)).subtype

/-- The set of `n`-simplices (cardinality `n + 1`) of `K`. -/
abbrev SimplicesOfDim {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) : Type :=
  {σ : K.faces // σ.1.card = n + 1}

/-- The mod-2 simplicial `n`-chain group `C_n(K; ZMod 2)`. -/
abbrev ChainMod2 {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) : Type :=
  SimplicesOfDim K n →₀ ZMod 2

/-- The mod-2 simplicial boundary operator `C_{n+1}(K; ZMod 2) -> C_n(K; ZMod 2)` sending each
`(n+1)`-simplex `sigma` to the sum of its `n`-dimensional facets `sigma \ {v}` (`v in sigma`). -/
noncomputable def bdryMod2 {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    ChainMod2 K (n + 1) →ₗ[ZMod 2] ChainMod2 K n :=
  letI : DecidableEq V := Classical.decEq V
  Finsupp.linearCombination (ZMod 2) fun σ : SimplicesOfDim K (n + 1) =>
    ∑ v ∈ σ.1.1.attach,
      Finsupp.single
        ⟨⟨σ.1.1.erase v.1,
          (K.isRelLowerSet_faces σ.1.2).2 (Finset.erase_subset v.1 σ.1.1)
            (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.2, σ.2]; omega))⟩,
          by rw [Finset.card_erase_of_mem v.2, σ.2]; omega⟩
        (1 : ZMod 2)

/-- Mod-2 simplicial `n`-cycles `Z_n(K; ZMod 2)`: all `0`-chains at `n = 0`, and
`ker(bdryMod2 K k)` at `n = k + 1`. -/
noncomputable def cyclesMod2 {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    Submodule (ZMod 2) (ChainMod2 K n) :=
  match n with
  | 0 => ⊤
  | k + 1 => LinearMap.ker (bdryMod2 K k)

/-- Mod-2 simplicial `n`-th homology `H_n(K; ZMod 2) = Z_n / B_n`. -/
abbrev HMod2 {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) : Type :=
  ↥(cyclesMod2 K n) ⧸
    ((LinearMap.range (bdryMod2 K n)).comap (cyclesMod2 K n).subtype).toAddSubgroup

/-- Even-degree 2-periodic mod-2 homology `bigoplus_{k : N} H_{2k}(K; ZMod 2)`. -/
abbrev HMod2Even {V : Type} (K : AbstractSimplicialComplex V) : Type :=
  DirectSum ℕ fun k => HMod2 K (2 * k)

/-- Odd-degree 2-periodic mod-2 homology `bigoplus_{k : N} H_{2k+1}(K; ZMod 2)`. -/
abbrev HMod2Odd {V : Type} (K : AbstractSimplicialComplex V) : Type :=
  DirectSum ℕ fun k => HMod2 K (2 * k + 1)

/-- Complete Goodwillie 2-periodic involution homology theorem for all abstract simplicial
complexes `K`. -/
theorem main :
    ∀ (V : Type) (K : AbstractSimplicialComplex V),
      (∀ x : K.faces →₀ ℤ, I K (I K x) = x) ∧
      ((dMinus K).comp (dPlus K) = 0 ∧ (dPlus K).comp (dMinus K) = 0) ∧
      (∀ n : ℕ, (bdryMod2 K n).comp (bdryMod2 K (n + 1)) = 0) ∧
      ((∀ x : HPerEven K, x + x = 0) ∧ (∀ x : HPerOdd K, x + x = 0)) ∧
      Nonempty (HPerEven K ≃+ HMod2Even K) ∧
      Nonempty (HPerOdd K ≃+ HMod2Odd K) := by
  sorry

end OMA.S_mo_161038_c2
