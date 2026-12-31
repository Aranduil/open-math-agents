import OMAStatements.S_mo_230612
import Mathlib

-- Problem: mo-230612
-- Upstream: https://mathoverflow.net/questions/230612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_230612

open Module Matrix

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K]

theorem embedding_norm (σ : K →ₐ[ℚ_[p]] PadicAlgCl p) (x : K) : ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] x, NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact congrArg spectralValue (minpoly.algHom_eq σ σ.injective x)

theorem norm_eq_pow (x : K) : ‖Algebra.norm ℚ_[p] x‖ = ‖x‖ ^ finrank ℚ_[p] K := by
  rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings _ (PadicAlgCl p)]
  simp [norm_prod, embedding_norm]

theorem trace_le (x y : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖Algebra.trace ℚ_[p] K (x * y)‖ ≤ 1 := by
  rw [← norm_algebraMap' (PadicAlgCl p), trace_eq_sum_embeddings]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => by
    rw [embedding_norm, norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy

theorem det_le_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ_[p]) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ 1 :=
  let M : Matrix (Fin d) (Fin d) ℤ_[p] := .of fun i j => ⟨A i j, hA i j⟩
  (congrArg norm (PadicInt.Coe.ringHom.map_det M)).symm.trans_le M.det.2

theorem norm_pow_inv (c : ℚ_[p]) (h0 : c ≠ 0) (h1 : ‖c‖ ≤ 1) : ∃ D : ℕ, ‖c‖ = ((p : ℝ) ^ D)⁻¹ :=
  ⟨PadicInt.valuation ⟨c, h1⟩,
    (PadicInt.norm_eq_zpow_neg_valuation (x := ⟨c, h1⟩) fun h => h0 (congrArg Subtype.val h)).trans
      (by rw [_root_.zpow_neg, zpow_natCast])⟩

end OMA.Aux_mo_230612

open Module Matrix OMA.S_mo_230612 OMA.Aux_mo_230612 in
theorem OMA.solution : type_of% @OMA.S_mo_230612.main := by
  classical
  intro p n _ _ K _ _ _ z a hz ha hgen
  let : NormedField K := spectralNorm.normedField ℚ_[p] K
  let : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  have : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := K))
  have hp1 : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := by positivity
  have hm := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨g, hg, hs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ_[p]
    {x : K | ∃ e f : Fin (p ^ n), x = z ^ e.val * a ^ f.val}
  let B := Basis.mk hi <| by
    have h : Algebra.adjoin ℚ_[p] ({z, a} : Set K) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra, hgen]
      rfl
    rw [hs, ← Algebra.top_toSubmodule, ← h, Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    obtain ⟨e, f, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hx
    rw [show z ^ e * a ^ f = (p : ℚ_[p]) ^ (f / p ^ n) • (z ^ (e % p ^ n) * a ^ (f % p ^ n)) by
      rw [Algebra.smul_def, map_pow, map_natCast, ← ha, ← pow_mul, mul_left_comm, ← pow_add,
        Nat.div_add_mod, ← pow_eq_pow_mod e hz.pow_eq_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, Nat.mod_lt e hm⟩, ⟨_, Nat.mod_lt f hm⟩, rfl⟩)
  have hB : ⇑B = g := Basis.coe_mk _ _
  have hB1 i : ‖B i‖ ≤ 1 := by
    obtain ⟨e, f, he⟩ := hg i
    rw [hB, he, norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) <| (pow_le_one_iff_of_nonneg (norm_nonneg _)
        hm.ne').mp <| by rw [← norm_pow, hz.pow_eq_one, norm_one]) (by positivity)
      (pow_le_one₀ (norm_nonneg _) <| (pow_le_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp <| by
        rw [← norm_pow, ha]; exact IsUltrametricDist.norm_natCast_le_one K p)
  obtain ⟨D, hD⟩ := norm_pow_inv _ (Algebra.discr_not_zero_of_basis ℚ_[p] B)
    (det_le_one _ fun i j => trace_le _ _ (hB1 i) (hB1 j))
  have hπ : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
  have hπ0 : 0 < ‖(p : K)‖ := by rw [hπ]; positivity
  have hπ1 : ‖(p : K)‖ < 1 := hπ ▸ inv_lt_one_of_one_lt₀ hp1
  have hd : finrank ℚ_[p] K ≠ 0 := finrank_pos.ne'
  have key (y : K) (hy0 : 0 < ‖y‖) (hy1 : ‖y‖ < 1) :
      ∃ m : ℕ, ‖y‖ ^ finrank ℚ_[p] K = ((p : ℝ) ^ m)⁻¹ := by
    rw [← norm_eq_pow]
    exact norm_pow_inv _ (Algebra.norm_ne_zero_iff.mpr (norm_pos_iff.mp hy0))
      ((norm_eq_pow y).trans_le (pow_le_one₀ (norm_nonneg _) hy1.le))
  have hP : ∃ m, ∃ x : K, 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖ ^ finrank ℚ_[p] K = ((p : ℝ) ^ m)⁻¹ :=
    (key _ hπ0 hπ1).imp fun _ h => ⟨_, hπ0, hπ1, h⟩
  obtain ⟨x, hx0, hx1, hx⟩ := Nat.find_spec hP
  have hbest (y : K) (hy0 : 0 < ‖y‖) (hy1 : ‖y‖ < 1) : ‖y‖ ≤ ‖x‖ := by
    obtain ⟨m, hm⟩ := key y hy0 hy1
    refine le_of_pow_le_pow_left₀ hd (norm_nonneg _) ?_
    rw [hm, hx]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le (Nat.find_min' hP ⟨y, hy0, hy1, hm⟩))
  have hxp : (p : ℝ)⁻¹ ≤ ‖x‖ := hπ ▸ hbest _ hπ0 hπ1
  have hb i : ‖(p : ℚ_[p]) ^ D * B.equivFun x i‖ ≤ 1 := by
    have h : (Algebra.traceMatrix ℚ_[p] B).cramer (Algebra.traceMatrix ℚ_[p] B *ᵥ B.equivFun x)
        = Algebra.discr ℚ_[p] B • B.equivFun x := by
      rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      rfl
    rw [Algebra.traceMatrix_of_basis_mulVec] at h
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← hD, ← norm_mul]
    refine (congrArg norm (congrFun h i)).symm.trans_le ?_
    rw [cramer_apply]
    refine det_le_one _ fun j k => ?_
    rw [updateCol_apply]
    split_ifs
    exacts [trace_le _ _ hx1.le (hB1 j), trace_le _ _ (hB1 j) (hB1 k)]
  let t i : ℤ_[p] := ⟨_, hb i⟩
  let c i : Fin (p ^ (D + 2)) := ⟨_, (t i).appr_lt _⟩
  refine ⟨_, B, hB ▸ hg, D, hD, c, ?_⟩
  have hu : ‖x - sample B D c‖ < ‖x‖ := by
    have hP : (p : ℚ_[p]) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))
    rw [show x - sample B D c = ∑ i, ((p : ℚ_[p]) ^ D)⁻¹ •
        ((p : ℚ_[p]) ^ D * B.equivFun x i - (c i).val) • B i by
      simp only [sample, ← map_inv₀, ← Algebra.smul_def, sub_smul, smul_sub, mul_smul,
        inv_smul_smul₀ hP, Finset.sum_sub_distrib, ← Finset.smul_sum, B.sum_equivFun,
        Nat.cast_smul_eq_nsmul]]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := (p : ℝ)⁻¹ ^ 2)
      (by positivity) fun i _ => ?_).trans_lt ((pow_lt_self_of_lt_one₀ (by positivity)
        (inv_lt_one_of_one_lt₀ hp1) one_lt_two).trans_le hxp)
    rw [norm_smul, norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) (hB1 i)).trans
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec (D + 2) (t i))))
      (by positivity)).trans_eq ?_
    rw [_root_.zpow_neg, zpow_natCast, pow_add, _root_.mul_inv,
      mul_inv_cancel_left₀ (by positivity), inv_pow]
  have h : ‖x‖ = ‖-sample B D c‖ := IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (lt_max_of_lt_left (by rwa [← sub_eq_add_neg]))
  rw [norm_neg] at h
  simp only [normValue, norm_eq_pow, ← h]
  exact ⟨pow_pos hx0 _, pow_lt_one₀ (norm_nonneg _) hx1 hd, fun y hy0 hy1 =>
    pow_le_pow_left₀ (norm_nonneg _) (hbest y (lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) ((zero_pow hd).trans_lt hy0))
      ((pow_lt_one_iff_of_nonneg (norm_nonneg _) hd).mp hy1)) _⟩
