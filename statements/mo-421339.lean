import Mathlib

/-!
# Relationship between S^ν V ⊗ S^λ(V*) and S^{ν/λ} V

Source: https://mathoverflow.net/questions/421339

For partitions `λ ⊆ ν` and a finite-dimensional vector space `V = K^n` over a field `K` of
characteristic 0 with `ℓ(ν) ≤ n` (so `S^ν V ≠ 0`; if `ℓ(ν) > n` then `S^ν V = 0` while `S^{ν/λ} V`
can be nonzero, e.g. `n = 2`, `ν = (2, 1, 1)`, `λ = (1, 1)`), realize:
- `Λ^S V` as the column-antisymmetric tensors `V^{⊗ S} · b_S`, isomorphic to the tensor product
  of exterior powers of the columns of `S`;
- `S^μ V = V^{⊗ μ} · c_μ* ⊆ Λ^μ V` with `c_μ* = a_μ b_μ` (row symmetrizer followed by column
  antisymmetrizer);
- `S^λ(V*) = (V*)^{⊗ λ} · c_λ* ⊆ Λ^λ(V*)` with the dual `GL_n(K)`-action `g ↦ (g⁻¹)ᵀ`;
- `S^{ν/λ} V = Λ^{ν/λ} V · a_{ν/λ}` where `a_{ν/λ} = ∑_{σ ∈ Row(ν/λ)} σ` is the row symmetrizer
  on the skew diagram `ν \ λ`.

Under the standard antisymmetrization embedding `Λ^r V ↪ V^{⊗ r}`, the column-wise exterior
coproduct `Δ : Λ^ν V → Λ^{ν/λ} V ⊗ Λ^λ V` is the restriction of the tensor splitting
`V^{⊗ ν} ≃ V^{⊗ (ν/λ)} ⊗ V^{⊗ λ}` projected onto `Λ^{ν/λ} V ⊗ Λ^λ V`.

We state that the explicit four-step map
`Φ : S^ν V ⊗ S^λ(V*) ↪ Λ^ν V ⊗ S^λ(V*) → Λ^{ν/λ} V ⊗ Λ^λ V ⊗ S^λ(V*) → Λ^{ν/λ} V → S^{ν/λ} V`
is `GL_n(K)`-equivariant and restricts to a `GL_n(K)`-equivariant linear isomorphism from the
polynomial part of `S^ν V ⊗ S^λ(V*)` onto `S^{ν/λ} V`.
-/

namespace OMA.S_mo_421339

open scoped TensorProduct BigOperators Matrix

/-- The coordinate model of the tensor power `V^{⊗ S}` for `V = Fin n → K`. -/
abbrev TensorSpace (K : Type*) (n : ℕ) (S : Finset (ℕ × ℕ)) : Type _ :=
  (S → Fin n) → K

/-- Permutations of `S` preserving the row (first) coordinate. -/
def RowPerm (S : Finset (ℕ × ℕ)) : Subgroup (Equiv.Perm S) where
  carrier := {σ | ∀ x : S, (σ x).1.1 = x.1.1}
  mul_mem' {_σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  one_mem' _ := rfl
  inv_mem' {σ} hσ x :=
    (hσ (σ⁻¹ x)).symm.trans (congrArg (fun y : S => y.1.1) (σ.apply_symm_apply x))

/-- Permutations of `S` preserving the column (second) coordinate. -/
def ColPerm (S : Finset (ℕ × ℕ)) : Subgroup (Equiv.Perm S) where
  carrier := {τ | ∀ x : S, (τ x).1.2 = x.1.2}
  mul_mem' {_σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  one_mem' _ := rfl
  inv_mem' {σ} hσ x :=
    (hσ (σ⁻¹ x)).symm.trans (congrArg (fun y : S => y.1.2) (σ.apply_symm_apply x))

/-- Right action of `σ : Equiv.Perm S` on `TensorSpace K n S`. -/
def rightPerm (K : Type*) [Semiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
    (σ : Equiv.Perm S) : TensorSpace K n S →ₗ[K] TensorSpace K n S where
  toFun T f := T (f ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right action of a group algebra element `z : MonoidAlgebra K (Equiv.Perm S)`. -/
def rightAct (K : Type*) [CommSemiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
    (z : MonoidAlgebra K (Equiv.Perm S)) : TensorSpace K n S →ₗ[K] TensorSpace K n S :=
  z.coeff.sum fun σ c => c • rightPerm K n S σ

/-- The row symmetrizer `a_S = ∑_{σ ∈ RowPerm S} σ`. -/
noncomputable def aElem (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
    MonoidAlgebra K (Equiv.Perm S) :=
  open Classical in
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm S => σ ∈ RowPerm S),
    MonoidAlgebra.single σ (1 : K)

/-- The column antisymmetrizer `b_S = ∑_{τ ∈ ColPerm S} sgn(τ) · τ`. -/
noncomputable def bElem (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
    MonoidAlgebra K (Equiv.Perm S) :=
  open Classical in
  ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm S => τ ∈ ColPerm S),
    MonoidAlgebra.single τ ((Equiv.Perm.sign τ : ℤ) : K)

/-- Left action of `g ∈ GL_n(K)` on `V^{⊗ S}`. -/
def glAct (K : Type*) [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    TensorSpace K n S →ₗ[K] TensorSpace K n S where
  toFun T f := ∑ f' : S → Fin n, (∏ x : S, g.val (f x) (f' x)) * T f'
  map_add' _ _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
  map_smul' c _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_left_comm _ c _).trans (Finset.mul_sum _ _ c).symm

/-- Dual left action of `g ∈ GL_n(K)` on `(V*)^{⊗ S}`, via `(g⁻¹)ᵀ`. -/
def glDualAct (K : Type*) [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    TensorSpace K n S →ₗ[K] TensorSpace K n S where
  toFun T f := ∑ f' : S → Fin n, (∏ x : S, (g⁻¹).val (f' x) (f x)) * T f'
  map_add' _ _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
  map_smul' c _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_left_comm _ c _).trans (Finset.mul_sum _ _ c).symm

/-- Column-antisymmetric tensors `Λ^S V = V^{⊗ S} · b_S`. -/
noncomputable def ExtProd (K : Type*) [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ)) :
    Submodule K (TensorSpace K n S) :=
  LinearMap.range (rightAct K n S (bElem K S))

/-- Schur module `S^μ V = V^{⊗ μ} · (a_μ b_μ) ⊆ Λ^μ V` (applying `a_μ` then `b_μ`). -/
noncomputable def SchurMod (K : Type*) [CommRing K] (n : ℕ) (μ : YoungDiagram) :
    Submodule K (TensorSpace K n μ.cells) :=
  LinearMap.range
    ((rightAct K n μ.cells (bElem K μ.cells)).comp (rightAct K n μ.cells (aElem K μ.cells)))

/-- Skew Schur module `S^{ν/λ} V = Λ^{ν/λ} V · a_{ν/λ}`. -/
noncomputable def SkewSchurMod (K : Type*) [CommRing K] (n : ℕ)
    (ν lam : YoungDiagram) : Submodule K (TensorSpace K n (ν.cells \ lam.cells)) :=
  Submodule.map (rightAct K n (ν.cells \ lam.cells) (aElem K (ν.cells \ lam.cells)))
    (ExtProd K n (ν.cells \ lam.cells))

/-- Canonical equivalence splitting `ν.cells` into `(ν.cells \ lam.cells)` and `lam.cells`. -/
def cellSplit (ν lam : YoungDiagram) (hsub : lam ≤ ν) :
    (ν.cells \ lam.cells : Finset (ℕ × ℕ)) ⊕ (lam.cells : Finset (ℕ × ℕ)) ≃ ν.cells where
  toFun
    | Sum.inl x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
    | Sum.inr y => ⟨y.1, hsub y.2⟩
  invFun z :=
    open Classical in
    if hz : z.1 ∈ lam.cells then Sum.inr ⟨z.1, hz⟩
    else Sum.inl ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩
  left_inv s :=
    open Classical in
    match s with
    | Sum.inl x => dif_neg (Finset.mem_sdiff.mp x.2).2
    | Sum.inr y => dif_pos y.2
  right_inv z :=
    open Classical in
    dite_induction_aux z.2
  where
    dite_induction_aux {z : ℕ × ℕ} (hzν : z ∈ ν.cells) :
        open Classical in
        (match (if hz : z ∈ lam.cells then
                  (Sum.inr ⟨z, hz⟩ : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) ⊕ lam.cells)
                else Sum.inl ⟨z, Finset.mem_sdiff.mpr ⟨hzν, hz⟩⟩) with
          | Sum.inl x => (⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ : ν.cells)
          | Sum.inr y => ⟨y.1, hsub y.2⟩) = ⟨z, hzν⟩ :=
      open Classical in
      if hz : z ∈ lam.cells then
        (dif_pos hz).symm ▸ rfl
      else
        (dif_neg hz).symm ▸ rfl

/-- Combine indices on `ν \ λ` and `λ` into an index on `ν`. -/
def combineIdx {n : ℕ} {ν lam : YoungDiagram} (hsub : lam ≤ ν)
    (f₁ : ((ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n))
    (f₂ : (lam.cells → Fin n)) : ν.cells → Fin n :=
  Sum.elim f₁ f₂ ∘ (cellSplit ν lam hsub).symm

/-- Column-wise exterior coproduct `Δ : Λ^ν V → Λ^{ν/λ} V ⊗ Λ^λ V`, realized on coordinates
by splitting `ν = (ν \ λ) ⊔ λ` and applying the normalized column antisymmetrizers. -/
noncomputable def colCoproduct (K : Type*) [Field K] (n : ℕ)
    (ν lam : YoungDiagram) (hsub : lam ≤ ν) :
    ExtProd K n ν.cells →ₗ[K]
      ExtProd K n (ν.cells \ lam.cells) ⊗[K] ExtProd K n lam.cells :=
  let c₁ : K :=
    open Classical in
    ((Finset.univ.filter (fun τ : Equiv.Perm (ν.cells \ lam.cells : Finset (ℕ × ℕ)) =>
      τ ∈ ColPerm (ν.cells \ lam.cells))).card : K)⁻¹
  let c₂ : K :=
    open Classical in
    ((Finset.univ.filter (fun τ : Equiv.Perm lam.cells =>
      τ ∈ ColPerm lam.cells)).card : K)⁻¹
  let proj₁ : TensorSpace K n (ν.cells \ lam.cells) →ₗ[K] ExtProd K n (ν.cells \ lam.cells) :=
    (c₁ • rightAct K n (ν.cells \ lam.cells) (bElem K (ν.cells \ lam.cells))).codRestrict
      (ExtProd K n (ν.cells \ lam.cells))
      (fun T => ⟨c₁ • T, map_smul (rightAct K n (ν.cells \ lam.cells)
        (bElem K (ν.cells \ lam.cells))) c₁ T⟩)
  let proj₂ : TensorSpace K n lam.cells →ₗ[K] ExtProd K n lam.cells :=
    (c₂ • rightAct K n lam.cells (bElem K lam.cells)).codRestrict
      (ExtProd K n lam.cells)
      (fun T => ⟨c₂ • T, map_smul (rightAct K n lam.cells (bElem K lam.cells)) c₂ T⟩)
  { toFun := fun x =>
      open Classical in
      ∑ f₁ : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n,
        ∑ f₂ : lam.cells → Fin n,
          x.1 (combineIdx hsub f₁ f₂) •
            (proj₁ (Pi.single f₁ 1) ⊗ₜ[K] proj₂ (Pi.single f₂ 1))
    map_add' := fun _ _ =>
      open Classical in
      (Finset.sum_congr rfl fun _ _ =>
        (Finset.sum_congr rfl fun _ _ => add_smul _ _ _).trans Finset.sum_add_distrib).trans
        Finset.sum_add_distrib
    map_smul' := fun r _ =>
      open Classical in
      (Finset.sum_congr rfl fun _ _ =>
        (Finset.sum_congr rfl fun _ _ => mul_smul r _ _).trans
          (Finset.smul_sum).symm).trans (Finset.smul_sum).symm }

/-- The natural pairing `Λ^λ V ⊗ S^λ(V*) → K` via dual-basis contraction. -/
noncomputable def naturalPair (K : Type*) [CommRing K] (n : ℕ) (lam : YoungDiagram) :
    ExtProd K n lam.cells ⊗[K] SchurMod K n lam →ₗ[K] K :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => ∑ f : lam.cells → Fin n, x.1 f * y.1 f
          map_add' := fun _ _ =>
            (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
          map_smul' := fun r _ =>
            (Finset.sum_congr rfl fun _ _ => mul_left_comm _ r _).trans
              (Finset.mul_sum _ _ r).symm }
      map_add' := fun _ _ => LinearMap.ext fun _ =>
        (Finset.sum_congr rfl fun _ _ => add_mul _ _ _).trans Finset.sum_add_distrib
      map_smul' := fun r _ => LinearMap.ext fun _ =>
        (Finset.sum_congr rfl fun _ _ => mul_assoc r _ _).trans
          (Finset.mul_sum _ _ r).symm }

/-- Step 1: inclusion `S^ν V ↪ Λ^ν V`. -/
noncomputable def inclSchurExt (K : Type*) [CommRing K] (n : ℕ) (ν : YoungDiagram) :
    SchurMod K n ν →ₗ[K] ExtProd K n ν.cells :=
  Submodule.inclusion (LinearMap.range_comp_le_range _ _)

/-- Step 4: row symmetrization `· a_{ν/λ} : Λ^{ν/λ} V → S^{ν/λ} V`. -/
noncomputable def skewSymm (K : Type*) [CommRing K] (n : ℕ) (ν lam : YoungDiagram) :
    ExtProd K n (ν.cells \ lam.cells) →ₗ[K] SkewSchurMod K n ν lam :=
  ((rightAct K n (ν.cells \ lam.cells) (aElem K (ν.cells \ lam.cells))).comp
    (ExtProd K n (ν.cells \ lam.cells)).subtype).codRestrict
    (SkewSchurMod K n ν lam)
    (fun x => ⟨x.1, x.2, rfl⟩)

/-- The explicit four-step map
`S^ν V ⊗ S^λ(V*) ↪ Λ^ν V ⊗ S^λ(V*) → Λ^{ν/λ} V ⊗ Λ^λ V ⊗ S^λ(V*) → Λ^{ν/λ} V → S^{ν/λ} V`. -/
noncomputable def opMap (K : Type*) [Field K] (n : ℕ)
    (ν lam : YoungDiagram) (hsub : lam ≤ ν) :
    SchurMod K n ν ⊗[K] SchurMod K n lam →ₗ[K] SkewSchurMod K n ν lam :=
  let step1 := TensorProduct.map (inclSchurExt K n ν) LinearMap.id
  let step2 := TensorProduct.map (colCoproduct K n ν lam hsub) LinearMap.id
  let assoc := (TensorProduct.assoc K
    (ExtProd K n (ν.cells \ lam.cells)) (ExtProd K n lam.cells) (SchurMod K n lam)).toLinearMap
  let step3 := (TensorProduct.rid K (ExtProd K n (ν.cells \ lam.cells))).toLinearMap.comp
    (TensorProduct.map LinearMap.id (naturalPair K n lam))
  let step4 := skewSymm K n ν lam
  step4.comp (step3.comp (assoc.comp (step2.comp step1)))

/-- Ambient inclusion `S^ν V ⊗ S^λ(V*) → V^{⊗ ν} ⊗ (V*)^{⊗ λ}`. -/
noncomputable def embedSrc (K : Type*) [CommRing K] (n : ℕ) (ν lam : YoungDiagram) :
    SchurMod K n ν ⊗[K] SchurMod K n lam →ₗ[K]
      TensorSpace K n ν.cells ⊗[K] TensorSpace K n lam.cells :=
  TensorProduct.map (SchurMod K n ν).subtype (SchurMod K n lam).subtype

/-- Ambient `GL_n(K)`-action on `V^{⊗ ν} ⊗ (V*)^{⊗ λ}`. -/
def ambientAct (K : Type*) [CommRing K] (n : ℕ) (ν lam : YoungDiagram)
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    TensorSpace K n ν.cells ⊗[K] TensorSpace K n lam.cells →ₗ[K]
      TensorSpace K n ν.cells ⊗[K] TensorSpace K n lam.cells :=
  TensorProduct.map (glAct K n ν.cells g) (glDualAct K n lam.cells g)

/-- The polynomial part of `S^ν V ⊗ S^λ(V*)`: all tensors `u` whose `GL_n(K)`-matrix
coefficients `g ↦ φ(g • u)` are given by multivariate polynomials in the entries of `g`. -/
def polyPart (K : Type*) [CommRing K] (n : ℕ) (ν lam : YoungDiagram) :
    Submodule K (SchurMod K n ν ⊗[K] SchurMod K n lam) where
  carrier := {u | ∀ φ : Module.Dual K (TensorSpace K n ν.cells ⊗[K] TensorSpace K n lam.cells),
    ∃ p : MvPolynomial (Fin n × Fin n) K,
      ∀ g : Matrix.GeneralLinearGroup (Fin n) K,
        φ (ambientAct K n ν lam g (embedSrc K n ν lam u)) =
          MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p}
  add_mem' {u v} hu hv φ :=
    (hu φ).elim fun pu hpu => (hv φ).elim fun pv hpv =>
      ⟨pu + pv, fun g =>
        (congrArg (fun w => φ (ambientAct K n ν lam g w))
            (map_add (embedSrc K n ν lam) u v)).trans
          ((congrArg φ (map_add (ambientAct K n ν lam g) _ _)).trans
            ((map_add φ _ _).trans
              ((congrArg₂ (· + ·) (hpu g) (hpv g)).trans
                (map_add (MvPolynomial.eval _) pu pv).symm)))⟩
  zero_mem' φ := ⟨0, fun _ =>
    (congrArg φ (map_zero _)).trans
      ((map_zero φ).trans (map_zero (MvPolynomial.eval _)).symm)⟩
  smul_mem' c u hu φ :=
    (hu φ).elim fun p hp =>
      ⟨MvPolynomial.C c * p, fun g =>
        (congrArg (fun w => φ (ambientAct K n ν lam g w))
            (map_smul (embedSrc K n ν lam) c u)).trans
          ((congrArg φ (map_smul (ambientAct K n ν lam g) c _)).trans
            ((map_smul φ c _).trans
              ((congrArg (c * ·) (hp g)).trans
                ((congrArg (· * MvPolynomial.eval _ p) (MvPolynomial.eval_C c).symm).trans
                  (map_mul (MvPolynomial.eval _) (MvPolynomial.C c) p).symm))))⟩

/-- MO 421339: For any field `K` of characteristic 0, partitions `λ ⊆ ν` with `ℓ(ν) ≤ n`,
the explicit four-step map `opMap : S^ν V ⊗ S^λ(V*) → S^{ν/λ} V` is `GL_n(K)`-equivariant
and restricts to a `GL_n(K)`-equivariant linear isomorphism from the polynomial part of
`S^ν V ⊗ S^λ(V*)` onto `S^{ν/λ} V`. -/
theorem main :
    ∀ {K : Type*} [Field K] [CharZero K]
      (n : ℕ) (ν lam : YoungDiagram) (hsub : lam ≤ ν) (hlen : ν.colLen 0 ≤ n),
      (∀ (g : Matrix.GeneralLinearGroup (Fin n) K)
          (u : SchurMod K n ν ⊗[K] SchurMod K n lam),
        ∃ v : SchurMod K n ν ⊗[K] SchurMod K n lam,
          embedSrc K n ν lam v = ambientAct K n ν lam g (embedSrc K n ν lam u) ∧
          (opMap K n ν lam hsub v).1 =
            glAct K n (ν.cells \ lam.cells) g (opMap K n ν lam hsub u).1) ∧
      ∃ e : polyPart K n ν lam ≃ₗ[K] SkewSchurMod K n ν lam,
        (∀ u, e u = opMap K n ν lam hsub u.1) ∧
        (∀ (g : Matrix.GeneralLinearGroup (Fin n) K) (u : polyPart K n ν lam),
          ∃ v : polyPart K n ν lam,
            embedSrc K n ν lam v.1 = ambientAct K n ν lam g (embedSrc K n ν lam u.1) ∧
            (e v).1 = glAct K n (ν.cells \ lam.cells) g (e u).1) := by
  sorry

end OMA.S_mo_421339
