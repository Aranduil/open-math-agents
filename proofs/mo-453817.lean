import OMAStatements.S_mo_453817
open OMA.S_mo_453817

open scoped InnerProductSpace
open Filter Topology Submodule
open ContinuousLinearMap renaming mul_apply → μap, sub_apply → δap

namespace OMA.Aux453817

noncomputable section

universe u

abbrev ι := ULift.{u} ℤ
abbrev H := lp (λ _ : ι => ℂ) 2

def b : HilbertBasis ι ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

instance sep : TopologicalSpace.SeparableSpace H := by
  have h := ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
  rw [← topologicalClosure_coe, b.dense_span] at h
  exact TopologicalSpace.isSeparable_univ_iff.mp (by simpa using h)

-- Translation permutes the integer basis without a fixed point.
def σ : ι ≃ ι := Equiv.addRight 1

def b' : HilbertBasis ι ℂ H :=
  HilbertBasis.mk (v := b ∘ σ) (b.orthonormal.comp σ σ.injective) (by
    rw [EquivLike.range_comp, b.dense_span])

def a : B H := (b'.repr.trans b.repr.symm : H ≃ₗᵢ[ℂ] H)

lemma a_apply (n : ι) : a (b (σ n)) = b n := by
  change b.repr.symm (b'.repr _) = _
  rw [← show b' n = b (σ n) by simp [b', HilbertBasis.coe_mk], HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single]

def R (n : ι) : H ≃ₗᵢ[ℂ] H := (ℂ ∙ b n)ᗮ.reflection

def W (n : ι) : U H := Unitary.linearIsometryEquiv.symm (R n)

lemma R_sub (n : ι) (x : H) : R n x - x = -((2:ℂ) * ⟪b n, x⟫_ℂ) • b n := by
  rw [R, reflection_orthogonal_apply, reflection_singleton_apply,
    b.orthonormal.1 n]
  simp only [RCLike.ofReal_one, one_pow, div_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

lemma W_tendsto (x : H) : Tendsto (λ m : ι => (W m : H →L[ℂ] H) x) cofinite (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (b.orthonormal.inner_products_summable (x:=x)).tendsto_cofinite_zero
  change Tendsto (λ m ↦ ‖R m x - x‖) _ _
  simpa [Function.comp_def,R_sub,norm_smul,b.orthonormal.1,Real.sqrt_sq (norm_nonneg _)] using
    (((Real.continuous_sqrt.tendsto 0).comp h).const_mul 2)

lemma key (n : ι) : 2 ≤ ‖(project H (W n)).val a - a‖ := by
  let u : B H := W n
  have e : u (b (σ n)) = b (σ n) := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right]
    exact b.orthonormal.2 (show σ n ≠ n by change n + 1 ≠ n; simp).symm
  have t : (star u) (b (σ n)) = b (σ n) := by
    rw [← e, show (star u) (u (b (σ n))) = b (σ n) from
      DFunLike.congr_fun (Unitary.coe_star_mul_self (W n)) _, e]
  have r : u (b n) = -b n := reflection_orthogonalComplement_singleton_eq_neg _
  have m := (u * a * star u - a).le_opNorm (b (σ n))
  rw [δap, μap, t,
    μap, a_apply, r, show -b n - b n = -(2:ℂ) • b n by module,
    norm_smul, b.orthonormal.1, b.orthonormal.1] at m
  simpa [project,conjugation,Unitary.conjStarAlgAut_apply,u] using m

end
end OMA.Aux453817

open OMA.Aux453817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  letI : TopologicalSpace (U H) := strong H
  letI : TopologicalSpace (PU H) := quotientStrong H
  have hU : Tendsto (λ m : ι => W m) cofinite (𝓝 (1 : U H)) := by
    rw [nhds_induced, tendsto_comap_iff, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    exact W_tendsto
  have hq : Tendsto (λ m : ι => project H (W m)) cofinite (@nhds _ (quotientStrong H) (project H 1)) :=
    (continuous_coinduced_rng.tendsto 1).comp hU
  rw [← (h H).2.1] at hq
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def] at hq
  obtain ⟨n,p⟩ := (Metric.tendsto_nhds.mp (hq a) 1 one_pos).exists
  rw [dist_eq_norm, show (project H 1).val a = a by simp [project,conjugation]] at p
  exact p.not_ge (one_le_two.trans (key _))
