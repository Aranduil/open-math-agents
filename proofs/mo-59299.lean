import OMAStatements.S_mo_59299
import Mathlib

namespace OMA.H59299
open scoped TensorProduct
open Representation QuotientGroup

section
variable {k G V : Type} [CommRing k] [StarRing k] [Group G] (H : Subgroup G)
  [AddCommGroup V] [Module k V] (ρ : Representation k H V)

open Classical in
noncomputable def R (a : G) : V →ₗ[k] V := if h : a ∈ H then ρ ⟨a, h⟩ else 0

lemma R_coe (h : H) : R H ρ h = ρ h := dif_pos h.2

lemma R_one : R H ρ 1 = 1 := (R_coe H ρ 1).trans (map_one ρ)

lemma R_mul (c d : H) (a : G) : R H ρ (c * a * d) = ρ c * R H ρ a * ρ d := by
  by_cases h : a ∈ H
  · lift a to H using h
    exact (R_coe H ρ (c * a * d)).trans (by simp [R_coe])
  · rw [R, R, dif_neg h,
      dif_neg (by simpa [H.mul_mem_cancel_right d.2, H.mul_mem_cancel_left c.2] using h)]
    simp

noncomputable def L {W : Type} [AddCommGroup W] [Module k W] (f : G → V →ₗ[k] W)
    (hf : ∀ (h : H) a v, f (h * a) (ρ h v) = f a v) : IndV H.subtype ρ →ₗ[k] W :=
  Coinvariants.lift _ (TensorProduct.lift (Finsupp.linearCombination k f ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) fun h ↦ by
    ext a v
    simp [hf]

lemma L_mk {W : Type} [AddCommGroup W] [Module k W] (f : G → V →ₗ[k] W) (hf) (a v) :
    L H ρ f hf (Coinvariants.mk _ (MonoidAlgebra.single a 1 ⊗ₜ v)) = f a v := by
  simp [L]

noncomputable def E (g : G) : IndV H.subtype ρ →ₗ[k] V :=
  L H ρ (fun a ↦ R H ρ (g * a⁻¹)) fun h a v ↦ by
    have := congr($(R_mul H ρ 1 h⁻¹ (g * a⁻¹)) (ρ h v))
    simpa [mul_assoc] using this

lemma E_left (h : H) (a : G) : E H ρ (h * a) = ρ h ∘ₗ E H ρ a := by
  ext b v
  have := congr($(R_mul H ρ h 1 (a * b⁻¹)) v)
  simpa [E, L_mk, mul_assoc] using this

lemma E_ind (a g : G) : E H ρ a ∘ₗ ind H.subtype ρ g = E H ρ (a * g) := by
  ext b v
  simp [E, L_mk, mul_assoc]

variable (B : V →ₗ[k] V →ₛₗ[starRingEnd k] k)
  (hinv : ∀ (h : H) (v w : V), B (ρ h v) w = B v (ρ h⁻¹ w))

noncomputable def BG : IndV H.subtype ρ →ₗ[k] IndV H.subtype ρ →ₛₗ[starRingEnd k] k :=
  L H ρ (fun a ↦ B.compl₂ (E H ρ a)) fun h a v ↦ by
    ext y
    simp [E_left, hinv]

lemma BG_mk (a : G) (v : V) (y) : BG H ρ B hinv (IndV.mk H.subtype ρ a v) y = B v (E H ρ a y) := by
  simp [BG, L_mk]

lemma BG_right (a : G) (v : V) (y) : BG H ρ B hinv y (IndV.mk H.subtype ρ a v) = B (E H ρ a y) v := by
  have : (BG H ρ B hinv).flip (IndV.mk H.subtype ρ a v) = B.flip v ∘ₗ E H ρ a := by
    ext b w
    suffices B w (R H ρ (b * a⁻¹) v) = B (R H ρ (a * b⁻¹) w) v by simpa [BG, E, L_mk]
    rw [show b * a⁻¹ = (a * b⁻¹)⁻¹ by group]
    generalize a * b⁻¹ = c
    by_cases h : c ∈ H
    · lift c to H using h
      rw [← Subgroup.coe_inv, R_coe, R_coe, hinv]
    · simp [R, h]
  exact congr($this y)

noncomputable def Θ : (Quotient (rightRel H) →₀ V) →ₗ[k] IndV H.subtype ρ :=
  Finsupp.lsum k fun q ↦ IndV.mk H.subtype ρ q.out

lemma Θ_surj : Function.Surjective (Θ H ρ) := by
  rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range (Θ H ρ)), LinearMap.ker_eq_top]
  ext a v
  have h : (Quotient.mk (rightRel H) a).out * a⁻¹ ∈ H :=
    rightRel_apply.1 (Quotient.exact (Quotient.out_eq _).symm)
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Finsupp.single (Quotient.mk _ a) (ρ ⟨_, h⟩ v), ?_⟩
  simp only [Θ, Finsupp.lsum_single]
  exact (Coinvariants.mk_eq_iff _).2
    (Coinvariants.mem_ker_of_eq ⟨_, h⟩ (MonoidAlgebra.single a 1 ⊗ₜ v) _ (by simp))

lemma E_Θ (q : Quotient (rightRel H)) (f) : E H ρ q.out (Θ H ρ f) = f q := by
  have : E H ρ q.out ∘ₗ Θ H ρ = Finsupp.lapply q := by
    ext p v
    suffices R H ρ (q.out * p.out⁻¹) v = Finsupp.single p v q by simpa [Θ, E, L_mk]
    obtain rfl | h := eq_or_ne p q
    · simp [R_one]
    · rw [Finsupp.single_eq_of_ne h.symm, R,
        dif_neg fun hm ↦ h (Quotient.out_equiv_out.1 (rightRel_apply.2 hm))]
      rfl
  exact congr($this f)

end

end OMA.H59299

open OMA.H59299 Representation in
theorem OMA.solution : type_of% @OMA.S_mo_59299.main := by
  intro k G V _ _ _ H _ _ ρ B hB hinv
  refine ⟨BG H ρ B hinv, fun x y ↦ ?_, fun g x y ↦ ?_, fun v w ↦ ?_, fun hnd x hx ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := Θ_surj H ρ x
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, star_add, hf, hg]
    | single q v => rw [Θ, Finsupp.lsum_single, BG_mk, BG_right, hB]
  · have : BG H ρ B hinv ∘ₗ ind H.subtype ρ g = (BG H ρ B hinv).compl₂ (ind H.subtype ρ g⁻¹) := by
      ext a v y
      show BG H ρ B hinv (ind H.subtype ρ g (IndV.mk H.subtype ρ a v)) y =
        BG H ρ B hinv (IndV.mk H.subtype ρ a v) (ind H.subtype ρ g⁻¹ y)
      rw [ind_mk, BG_mk, BG_mk, ← E_ind]; rfl
    exact congr($this x y)
  · rw [BG_mk]; simp [E, L_mk, R_one]
  · obtain ⟨f, rfl⟩ := Θ_surj H ρ x
    suffices f = 0 by simp [this]
    ext q
    refine hnd _ fun w ↦ ?_
    rw [← E_Θ H ρ q f, ← BG_right H ρ B hinv]
    exact hx _
