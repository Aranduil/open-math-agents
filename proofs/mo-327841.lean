import OMAStatements.S_mo_327841

open scoped MonoidAlgebra
open Representation

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (G ⧸ H)
  let := Fintype.ofFinite G
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let : Invertible (Fintype.card H : ℂ) := invertibleOfNonzero hcard
  let σ : Representation ℂ H V := ρ.comp H.subtype
  let P : Module.End ℂ V := σ.averageMap
  let C (g : G) : Module.End ℂ V := ρ g * P * ρ g⁻¹
  have hP : P = (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ (h : G) := by
    simp [P, σ, Representation.averageMap, GroupAlgebra.average, map_sum, invOf_eq_inv]
  have hsum : ρ.asAlgebraHom (OMA.S_mo_327841.cosetAverage H r) = ∑ q : G ⧸ H, C (r q) := by
    simp only [OMA.S_mo_327841.cosetAverage, map_smul, map_sum, asAlgebraHom_single_one,
      Finset.smul_sum, C, hP, map_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul]
  have hinv (g : G) : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have htrace (g : G) : LinearMap.trace ℂ V (C g) = LinearMap.trace ℂ V P := by
    change LinearMap.trace ℂ V (ρ g * P * ρ g⁻¹) = _
    rw [LinearMap.trace_mul_cycle, hinv, one_mul]
  have htotal_trace :
      LinearMap.trace ℂ V (∑ q : G ⧸ H, C (r q)) =
        (H.index : ℂ) * Module.finrank ℂ (invariants (ρ.comp H.subtype)) := by
    rw [map_sum]
    simp only [htrace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, H.index_eq_card,
      Fintype.card_eq_nat_card, P, (isProj_averageMap σ).trace]
    rfl
  have hleft (h : H) : ρ (h : G) * P = P := by
    change σ h * σ.asAlgebraHom (GroupAlgebra.average ℂ H) = _
    rw [← asAlgebraHom_single_one σ h, ← map_mul, GroupAlgebra.mul_average_left]
    rfl
  have hright (h : H) : P * ρ (h : G) = P := by
    change σ.asAlgebraHom (GroupAlgebra.average ℂ H) * σ h = _
    rw [← asAlgebraHom_single_one σ h, ← map_mul, GroupAlgebra.mul_average_right]
    rfl
  have hcoset (g : G) (h : H) : C (g * h) = C g := by
    calc
      C (g * h) = ρ g * ((ρ (h : G) * P) * ρ (↑(h⁻¹) : G)) * ρ g⁻¹ := by
        simp only [C, mul_inv_rev, map_mul, Subgroup.coe_inv, mul_assoc]
      _ = C g := by rw [hleft, hright]
  -- Each coset contributes once for each element of the subgroup in the sum over the group.
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p => r p.1 * p.2
      invFun := fun x => (↑x, ⟨(r (x : G ⧸ H))⁻¹ * x, QuotientGroup.eq.mp (hr x)⟩)
      left_inv := by
        rintro ⟨q, h⟩
        have hq : ((r q * h : G) : G ⧸ H) = q :=
          (QuotientGroup.mk_mul_of_mem (r q) h.property).trans (hr q)
        refine Prod.ext hq (Subtype.ext ?_)
        change (r ((r q * h : G) : G ⧸ H))⁻¹ * (r q * h) = (h : G)
        rw [hq, inv_mul_cancel_left]
      right_inv := fun x => mul_inv_cancel_left _ _ }
  have hwhole : (∑ x : G, C x) = (Fintype.card H : ℂ) • ∑ q : G ⧸ H, C (r q) := by
    rw [← Equiv.sum_comp e C, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, hcoset, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum]
  have hcomm (g : G) : (∑ q : G ⧸ H, C (r q)) * ρ g = ρ g * ∑ q : G ⧸ H, C (r q) := by
    apply smul_right_injective (M := Module.End ℂ V) hcard
    dsimp only
    rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← hwhole, Finset.sum_mul,
      Finset.mul_sum, ← (Group.mulLeft_bijective g).sum_comp (fun x => C x * ρ g)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [C, mul_inv_rev, map_mul, mul_assoc, hinv, mul_one]
  -- adapted from `isTrivial_of_coprime_conjClass` in Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H3.lean
  let T : IntertwiningMap ρ ρ :=
    (∑ q : G ⧸ H, C (r q)).intertwiningMap_of_isIntertwiningMap ρ ρ
      (fun g v => congrArg (fun f : Module.End ℂ V => f v) (hcomm g))
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
  have hscalar : (∑ q : G ⧸ H, C (r q)) = c • (1 : Module.End ℂ V) := by
    ext v
    have hv := congrArg (fun f : IntertwiningMap ρ ρ => f v) hc.symm
    simpa [T, Algebra.algebraMap_eq_smul_one] using hv
  rw [hsum, hscalar]
  rw [hscalar, map_smul, LinearMap.trace_one, smul_eq_mul] at htotal_trace
  let : Nontrivial V := IsSimpleModule.nontrivial (R := ℂ[G]) (M := ρ.asModule)
  rw [← htotal_trace, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
