import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1
import Mathlib
/-!
重合点集的二阶矩界。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89
-- Motions
abbrev Segment := ℂ × ℂ
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq
namespace Motion
def act (g : Motion) (z : ℂ) : ℂ := g.u * z + g.v
theorem eq_of_agree {g h : Motion} {x y : ℂ} (hxy : x ≠ y)
    (hx : g.act x = h.act x) (hy : g.act y = h.act y) : g = h := by
  have du : g.u = h.u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_sub,mul_sub]
    unfold act at hx hy
    linear_combination hx - hy
  have dv : g.v = h.v := by
    unfold act at hx
    rw [du] at hx
    exact add_left_cancel hx
  cases g
  cases h
  exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
end Motion
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
-- Shrink
theorem det_update (x : V) (f : V →ₗ[ℂ] ℂ) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  let b := Module.finBasis ℂ V
  let u := fun i => b.repr x i
  let v := fun i => f (b i)
  have he : LinearMap.toMatrix b b (f.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  have h : v ⬝ᵥ u = f x := by
    have h' := congrArg f (b.sum_repr x)
    rw [map_sum] at h'
    simpa [v,u,dotProduct,mul_comm] using h'
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
    Matrix.det_one_add_replicateCol_mul_replicateRow,h]
def shrink (x : V) : V →ₗ[ℂ] V := LinearMap.id +
  (innerₛₗ ℂ x).smulRight ((-1/2 : ℂ) • x)
theorem det_shrink {x : V} (hx : ‖x‖ = 1) :
    LinearMap.det (shrink x) = 1/2 := by
  rw [shrink,det_update,map_smul,smul_eq_mul]
  change 1 + -1 / 2 * inner ℂ x x = (1:ℂ) / 2
  rw [inner_self_eq_norm_sq_to_K,hx]
  norm_num
omit [FiniteDimensional ℂ V] in
theorem shrink_norm {x : V} (hx : ‖x‖ = 1) (y : V) :
    ‖shrink x y‖^2 = ‖y‖^2 - 3/4 * ‖inner ℂ x y‖^2 := by
  have he : shrink x y = y - (inner ℂ x y / 2) • x := by
    change y + inner ℂ x y • ((-1/2:ℂ) • x) = _
    rw [smul_smul,sub_eq_add_neg,← neg_smul,show inner ℂ x y * (-1/2) =
      -(inner ℂ x y/2) by ring]
  rw [he,norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm y x,norm_smul,hx,mul_one,
    div_mul_eq_mul_div,RCLike.mul_conj,norm_div]
  simp [← Complex.ofReal_pow]
  ring
def rescale (d : ℕ) : ℝ := 2 ^ ((d:ℝ)⁻¹)
theorem rescale_one (d : ℕ) : 1 ≤ rescale d :=
  Real.one_le_rpow (by norm_num) (by positivity)
def step (x : V) : V →ₗ[ℂ] V := (rescale (Module.finrank ℂ V) : ℂ) • shrink x
theorem step_det {x : V} (hx : ‖x‖ = 1) (hd : 0 < Module.finrank ℂ V) :
    LinearMap.det (step x) = 1 := by
  rw [step,LinearMap.det_smul,det_shrink hx,← Complex.ofReal_pow,rescale,
    Real.rpow_inv_natCast_pow (by norm_num) hd.ne']
  norm_num
def direction (y : V) := ((‖y‖:ℂ)⁻¹) • y
omit [FiniteDimensional ℂ V] in
theorem norm_direction {y : V} (hy : 1 ≤ ‖y‖) : ‖direction y‖ = 1 := by
  rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (one_pos.trans_le hy).ne']
def cost (y : V) := Real.log (1 + ‖y‖^2)
omit [FiniteDimensional ℂ V] [InnerProductSpace ℂ V] in
theorem cost_nonneg (y : V) : 0 ≤ cost y :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
omit [FiniteDimensional ℂ V] in
theorem shrink_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (shrink x y) - cost y ≤
      -(if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  unfold cost
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [shrink_norm hx,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  split
  · rename_i hy
    have hy' := one_pos.trans_le hy
    rw [direction,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
    nlinarith only [sq_nonneg ‖inner ℂ x y‖,
      mul_nonneg (show 0 ≤ ‖y‖^2-1 by nlinarith) (sq_nonneg ‖inner ℂ x y‖)]
  · linarith [sq_nonneg ‖inner ℂ x y‖]
omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 1600000 in
theorem step_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (step x y) - cost y ≤ 2 / (Module.finrank ℂ V:ℝ) -
      (if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  let d := Module.finrank ℂ V
  have r := rescale_one d
  have hr := one_pos.trans_le r
  have hh : cost (step x y) ≤ 2/(d:ℝ) + cost (shrink x y) := by
    have h₁ : 1 + ‖step x y‖^2 ≤ (rescale d)^2 * (1 + ‖shrink x y‖^2) := by
      rw [step,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
        mul_pow]
      nlinarith
    unfold cost
    apply (Real.log_le_log (by positivity) h₁).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,rescale,
      Real.log_rpow (by norm_num)]
    apply add_le_add _ le_rfl
    push_cast
    rw [div_eq_mul_inv]
    nlinarith [Real.log_two_lt_d9,inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) d)]
  unfold d at hh
  linarith only [hh,shrink_cost hx y]
end Erdos89.Beck
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V] in
-- Isotropy
theorem bounded_in_span {S : Set V} {x : V} (h : x ∈ Submodule.span ℂ S) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → ‖A x‖ ≤ R := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,fun _ ha => ha x hx⟩
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,fun A hA => ?_⟩
    rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (ha _ hA) (hb _ hA))
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨‖c‖*a,fun A hA => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (ha A hA) (norm_nonneg _)
set_option maxHeartbeats 1600000 in
theorem det_bound (S : Set V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → Submodule.span ℂ S = ⊤ →
    ‖LinearMap.det A‖ ≤ R := by
  by_cases hs : Submodule.span ℂ S = ⊤
  · let b := stdOrthonormalBasis ℂ V
    have h (i) : b i ∈ Submodule.span ℂ S := by rw [hs]; exact Submodule.mem_top
    choose f hf using fun i => bounded_in_span (h i)
    obtain ⟨R,hR⟩ := Finite.exists_le f
    refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
      (Fin (Module.finrank ℂ V)),fun A ha _ => ?_⟩
    rw [← LinearMap.det_toMatrix b.toBasis]
    apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
    intro i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
    change ‖inner ℂ (b i) (A (b j))‖ ≤ R
    apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    rw [b.norm_eq_one,one_mul]
    exact (hf j A ha).trans (hR j)
  · exact ⟨0,fun _ _ h => (hs h).elim⟩
variable {ι : Type}
theorem exceptional_bound (P : Finset ι) (v : ι → V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, R < ‖LinearMap.det A‖ →
    Submodule.span ℂ (v '' (↑(P.filter fun i => ¬1 ≤ ‖A (v i)‖) : Set ι)) ≠ ⊤ := by
  choose f hf using (fun Q : ↥P.powerset => det_bound (v '' (Q.val : Set ι)))
  obtain ⟨R,hR⟩ := Finite.exists_le f
  refine ⟨R,?_⟩
  intro A ha hs
  let Q : ↥P.powerset := ⟨P.filter (fun i => ¬1 ≤ ‖A (v i)‖),mem_powerset.mpr (filter_subset ..)⟩
  apply ha.not_ge
  apply le_trans _ (hR Q)
  apply hf Q A _ hs
  rintro _ ⟨i,hi,rfl⟩
  exact le_of_not_ge (mem_filter.mp hi).2
set_option maxHeartbeats 1600000 in
theorem radial (P : Finset ι) (v : ι → V) (hd : 0 < Module.finrank ℂ V)
    (hp : P.Nonempty) :
    ∃ (A : V →ₗ[ℂ] V) (G : Finset ι), G ⊆ P ∧
      Submodule.span ℂ (v '' (↑(P \ G) : Set ι)) ≠ ⊤ ∧
      (∀ i ∈ G, ‖direction (A (v i))‖ = 1) ∧
      ∀ x : V, ‖x‖ = 1 → (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2) ≤
        12 * P.card / (Module.finrank ℂ V : ℝ) := by
  let d := Module.finrank ℂ V
  obtain ⟨R,hR⟩ := exceptional_bound P v
  let Φ (A : V →ₗ[ℂ] V) := ∑ i ∈ P, cost (A (v i))
  let S := Φ '' {A | R < ‖LinearMap.det A‖}
  have he : S.Nonempty := by
    let r := max R 1 + 1
    have hr : 1 ≤ r := by unfold r; linarith [le_max_right R 1]
    refine ⟨_,⟨(r:ℂ) • LinearMap.id,?_,rfl⟩⟩
    change R < ‖LinearMap.det ((r:ℂ) • LinearMap.id : V →ₗ[ℂ] V)‖
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hr)]
    have hr' : R < r := by unfold r; linarith [le_max_left R 1]
    exact hr'.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ Module.finrank ℂ V from hd))
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨A,_,rfl⟩
    exact sum_nonneg (fun i _ => cost_nonneg _)
  have hε : 0 < (P.card:ℝ) / d := div_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_pos.mpr hd)
  obtain ⟨_,⟨A,ha,rfl⟩,hA⟩ := exists_lt_of_csInf_lt he (lt_add_of_pos_right _ hε)
  let G := P.filter fun i => 1 ≤ ‖A (v i)‖
  refine ⟨A,G,filter_subset ..,?_,fun _ hi => norm_direction (mem_filter.mp hi).2,?_⟩
  · have h : P \ G = P.filter fun i => ¬1 ≤ ‖A (v i)‖ := by
      ext i
      simp [G]
      tauto
    rw [h]
    exact hR A ha
  intro x hx
  let B := (step x).comp A
  have hB : sInf S ≤ Φ B := by
    apply csInf_le hb
    refine ⟨B,?_,rfl⟩
    change R < ‖LinearMap.det ((step x).comp A)‖
    rw [LinearMap.det_comp,step_det hx hd,one_mul]
    exact ha
  have hh := sum_le_sum (s:=P) (fun i _ => step_cost hx (A (v i)))
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_filter] at hh
  change Φ B - Φ A ≤ (P.card:ℝ)*(2/d) -
    (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2)/4 at hh
  change _ ≤ 12 * P.card / (d:ℝ)
  simp only [div_eq_mul_inv] at hA hh ⊢
  linarith only [hh,hA,hB]
end Erdos89.Beck
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
variable {ι : Type}
-- Welch
def frame (S : Finset ι) (v : ι → V) (x : V) : V :=
  ∑ i ∈ S, inner ℂ (v i) x • v i
omit [FiniteDimensional ℂ V] in
theorem mul_inner (x y : V) : inner ℂ x y * inner ℂ y x = (‖inner ℂ x y‖:ℂ)^2 := by
  rw [← inner_conj_symm y x,RCLike.mul_conj]
  rfl
omit [FiniteDimensional ℂ V] in
theorem frame_diag (S : Finset ι) (v : ι → V) (x : V) :
    ‖inner ℂ (frame S v x) x‖ = ∑ i ∈ S, ‖inner ℂ (v i) x‖^2 := by
  have he : inner ℂ (frame S v x) x = (↑(∑ i ∈ S, ‖inner ℂ (v i) x‖^2) : ℂ) := by
    rw [frame,sum_inner,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,inner_conj_symm,mul_comm,mul_inner,Complex.ofReal_pow]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
omit [FiniteDimensional ℂ V] in
theorem frame_sum (S : Finset ι) (v : ι → V) {α : Type} [Fintype α]
    (b : OrthonormalBasis α ℂ V) :
    (∑ j, ‖frame S v (b j)‖^2) = ∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2 := by
  apply Complex.ofReal_injective
  have hn (x : V) : (‖x‖:ℂ)^2 = inner ℂ x x := (inner_self_eq_norm_sq_to_K x).symm
  simp_rw [Complex.ofReal_sum,Complex.ofReal_pow,hn]
  simp_rw [frame,sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (∑ j, inner ℂ (v k) (b j) * inner ℂ (b j) (v i)) * inner ℂ (v i) (v k) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]
theorem welch (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ V:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let b := stdOrthonormalBasis ℂ V
  have ht : (S.card:ℝ) = ∑ j, ‖inner ℂ (frame S v (b j)) (b j)‖ := by
    simp_rw [frame_diag]
    rw [sum_comm]
    simp_rw [b.sum_sq_norm_inner_left]
    rw [sum_congr rfl (g:= fun _ => (1:ℝ)) (fun i hi => by rw [hv i hi,one_pow])]
    simp
  conv_lhs => rw [ht]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [card_univ,Fintype.card_fin,← frame_sum S v b]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,mul_one])) 2
theorem welch_subspace (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ W:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let u : ι → W := fun i => if h : i ∈ S then ⟨v i,hw i h⟩ else 0
  have he (i) (hi : i ∈ S) : (u i : V) = v i := by simp [u,hi]
  have hh := welch S u (fun i hi => by change ‖(u i : V)‖ = _; rw [he i hi,hv i hi])
  apply hh.trans_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  change ‖inner ℂ (u i : V) (u k : V)‖^2 = _
  rw [he i hi,he k hk]
def correlation (v : ι → V) (a : ι × ι) : ℝ := ‖inner ℂ (v a.1) (v a.2)‖^2
set_option maxHeartbeats 1600000 in
theorem welch_pairs (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) {r : ℕ}
    (hr : Module.finrank ℂ W ≤ r) (hs : 2*r ≤ S.card) :
    (S.card:ℝ)^2 ≤ 2*r*∑ a ∈ S.offDiag, correlation v a := by
  have h₁ := welch_subspace S v hv W hw
  have he : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
      S.card + ∑ a ∈ S.offDiag, correlation v a := by
    have he' : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
        ∑ a ∈ S ×ˢ S, correlation v a := (sum_product S S (correlation v)).symm
    rw [he',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
    congr 1
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (by
      intro i hi
      simp [correlation,inner_self_eq_norm_sq_to_K,hv i hi])]
    simp
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr)
    (sum_nonneg (fun i _ => sum_nonneg (fun k _ => sq_nonneg _))))
  rw [he] at h₂
  have hs' : 2*(r:ℝ) ≤ S.card := by exact_mod_cast hs
  linarith only [h₂,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg S.card)]
omit [FiniteDimensional ℂ V] in
theorem correlation_total (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    {c : ℝ} (h : ∀ x : V, ‖x‖ = 1 → (∑ i ∈ S, ‖inner ℂ x (v i)‖^2) ≤ c) :
    ∑ a ∈ S ×ˢ S, correlation v a ≤ S.card * c := by
  rw [sum_product]
  exact (sum_le_card_nsmul S _ c (fun i hi => h _ (hv _ hi))).trans_eq (nsmul_eq_mul ..)
end Erdos89.Beck
end
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Beck
-- Lift
abbrev Idx (t : ℕ) := Fin t × Fin t
abbrev Space (t : ℕ) := EuclideanSpace ℂ (Idx t)
variable {t : ℕ}
def basis (t : ℕ) := (EuclideanSpace.basisFun (Idx t) ℂ).toBasis
theorem dim_space (t : ℕ) : Module.finrank ℂ (Space t) = t^2 := by
  rw [Module.finrank_eq_card_basis (basis t)]
  simp [Idx,sq]
def lift (t : ℕ) (x y : ℂ) : Space t :=
  ∑ i : Idx t, (x^i.1.val * y^i.2.val) • basis t i
def linePoly (g : Motion) (i : Idx t) : ℂ[X] := X^i.1.val * (C g.u * X+C g.v)^i.2.val
theorem line_degree (g : Motion) (i : Idx t) : (linePoly g i).natDegree < 2*t := by
  have h : (C g.u * X+C g.v).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      simp
    · simp
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow,natDegree_pow]
  have := Nat.mul_le_mul_left i.2.val h
  omega
@[simp] theorem line_eval (g : Motion) (i : Idx t) (x : ℂ) :
    (linePoly g i).eval x = x^i.1.val * (g.act x)^i.2.val := by
  simp [linePoly,Motion.act]
def col (t : ℕ) (g : Motion) (k : ℕ) : Space t :=
  ∑ i : Idx t, (linePoly g i).coeff k • basis t i
theorem expand (g : Motion) (x : ℂ) :
    lift t x (g.act x) = ∑ k ∈ range (2*t), x^k • col t g k := by
  unfold col lift
  simp_rw [Finset.smul_sum]
  rw [sum_comm (s:=range (2*t))]
  apply sum_congr rfl
  intro i _
  rw [← line_eval,eval_eq_sum_range' (line_degree g i),sum_smul]
  apply sum_congr rfl
  intro k _
  rw [smul_smul,mul_comm]
theorem line_space (A : Space t →ₗ[ℂ] Space t) (g : Motion) :
    ∃ W : Submodule ℂ (Space t), Module.finrank ℂ W ≤ 2*t ∧
      ∀ x : ℂ, direction (A (lift t x (g.act x))) ∈ W := by
  let S := (range (2*t)).image (fun k => A (col t g k))
  let W := Submodule.span ℂ (S : Set (Space t))
  have hs : S.card ≤ 2*t := card_image_le.trans (card_range _).le
  refine ⟨W,(finrank_span_finset_le_card _).trans hs,?_⟩
  intro x
  unfold direction
  apply W.smul_mem
  rw [expand,map_sum]
  apply W.sum_mem
  intro k hk
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hk))
def testPoly (a : Space t →ₗ[ℂ] ℂ) (g : Motion) :=
  ∑ i : Idx t, C (a (basis t i)) * linePoly g i
theorem test_degree (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (ht : 0 < t) :
    (testPoly a g).natDegree < 2*t := by
  apply lt_of_le_of_lt (b:=2*t-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  have := line_degree g i
  omega
theorem test_eval (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (x : ℂ) :
    (testPoly a g).eval x = a (lift t x (g.act x)) := by
  simp [testPoly,lift,eval_finsetSum,mul_comm]
theorem identically_zero (a : Space t →ₗ[ℂ] ℂ) (g : Motion)
    {S : Finset ℂ} (h : 2*t < S.card) (ht : 0 < t)
    (hS : ∀ x ∈ S, a (lift t x (g.act x)) = 0) (z : ℂ) : a (lift t z (g.act z)) = 0 := by
  have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (testPoly a g) S
    (fun x hx => by rw [test_eval,hS x hx]) ((test_degree a g ht).trans h)
  rw [← test_eval,he,eval_zero]
def series (f : Fin t → ℂ) : ℂ[X] := ∑ i, C (f i) * X^i.val
theorem series_degree (f : Fin t → ℂ) : (series f).natDegree ≤ t := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact i.isLt.le
theorem series_coeff {f : Fin t → ℂ} (h : series f = 0) (i : Fin t) : f i = 0 := by
  have hh := congrArg (fun p : ℂ[X] => p.coeff i.val) h
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    if_neg (fun e => hji (Fin.ext e.symm))),if_pos rfl] at hh
  exact hh
def rowPoly (a : Space t →ₗ[ℂ] ℂ) (j : Fin t) : ℂ[X] :=
  series (fun i => a (basis t (i,j)))
def vertical (a : Space t →ₗ[ℂ] ℂ) (x : ℂ) : ℂ[X] :=
  series (fun j => (rowPoly a j).eval x)
theorem vertical_eval (a : Space t →ₗ[ℂ] ℂ) (x y : ℂ) :
    (vertical a x).eval y = a (lift t x y) := by
  simp only [vertical,rowPoly,series,lift,eval_finsetSum,eval_mul,eval_C,eval_pow,
    eval_X,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
  rw [sum_comm (f:= fun i : Fin t => fun j : Fin t =>
    x^i.val * y^j.val * a (basis t (i,j)))]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring
set_option maxHeartbeats 1600000 in
theorem few_lines_through (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0)
    {x y : ℂ} (G : Finset Motion) (hg : ∀ g ∈ G, g.act x = y)
    (hz : ∀ g ∈ G, ∀ z, a (lift t z (g.act z)) = 0) : G.card ≤ t := by
  by_contra! ht
  have hv (z : ℂ) (hzx : z ≠ x) : vertical a z = 0 := by
    let f (g : G) := g.val.act z
    have hinj : Function.Injective f := by
      intro g h he
      exact Subtype.ext (Motion.eq_of_agree hzx he
        ((hg g.val g.property).trans (hg h.val h.property).symm))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro g
      rw [vertical_eval]
      exact hz _ g.property z
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (series_degree _) ht
  have hr (j : Fin t) : rowPoly a j = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton x).infinite_compl.mono
    intro z hzx
    rw [Set.mem_ofPred,eval_zero]
    exact series_coeff (hv z hzx) j
  apply ha
  apply (basis t).ext
  rintro ⟨i,j⟩
  exact series_coeff (hr j) i
end Erdos89.Beck
end
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Beck
-- RichLines
def sectionOf (P : Finset ℂ) (f : ℂ → ℂ) (g : Motion) :=
  P.filter fun x => g.act x = f x
variable {P G : Finset ℂ} {f : ℂ → ℂ} {g : Motion} {x : ℂ} {t m : ℕ}
@[simp] theorem mem_section {x} : x ∈ sectionOf P f g ↔ x ∈ P ∧ g.act x = f x := mem_filter
set_option maxHeartbeats 1600000 in
theorem many_good (A : Space t →ₗ[ℂ] Space t)
    (h : ∀ x ∈ G, ‖direction (A (lift t x (f x)))‖ = 1)
    (hsize : 8*t ≤ (sectionOf P f g).card)
    (hb : (sectionOf (P \ G) f g).card ≤ 2*t) :
    ((sectionOf P f g).card:ℝ)^2 ≤ 16*t * ∑ a ∈ (sectionOf G f g).offDiag,
      correlation (fun x => direction (A (lift t x (f x)))) a := by
  have hh : sectionOf P f g ⊆ sectionOf (P \ G) f g ∪ sectionOf G f g := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_section.mp hx
    by_cases hg : x ∈ G
    · exact mem_union_right _ (mem_section.mpr ⟨hg,he⟩)
    exact mem_union_left _ (mem_section.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
  have hc := (card_le_card hh).trans (card_union_le ..)
  have hs : ((sectionOf P f g).card:ℝ) ≤ 2*(sectionOf G f g).card := by
    exact_mod_cast (show (sectionOf P f g).card ≤ 2*(sectionOf G f g).card by omega)
  obtain ⟨W,hw,hmem⟩ := line_space A g
  let u (x : ℂ) := direction (A (lift t x (f x)))
  have he (x) (hx : x ∈ sectionOf G f g) : u x ∈ W := by
    unfold u
    rw [← (mem_section.mp hx).2]
    exact hmem x
  have hp := welch_pairs (sectionOf G f g) u (fun x hx => h _ (mem_section.mp hx).1)
    W he hw (by omega)
  push_cast at hp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
  unfold u at hp
  linarith only [hp]
theorem line_sums (U : Finset Motion) (G : Finset ℂ) (f : ℂ → ℂ)
    (w : Segment → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ g ∈ U, ∑ a ∈ (sectionOf G f g).offDiag, w a) ≤ ∑ a ∈ G ×ˢ G, w a := by
  have hd : (U : Set Motion).PairwiseDisjoint (fun g => (sectionOf G f g).offDiag) := by
    intro g _ h _ hne
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨hx,hy,hne'⟩ := mem_offDiag.mp ha
    obtain ⟨hx',hy',-⟩ := mem_offDiag.mp ha'
    exact hne (Motion.eq_of_agree hne'
      ((mem_section.mp hx).2.trans (mem_section.mp hx').2.symm)
      ((mem_section.mp hy).2.trans (mem_section.mp hy').2.symm))
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hw a)
  apply biUnion_subset.mpr
  intro g _ a ha
  obtain ⟨hx,hy,-⟩ := mem_offDiag.mp ha
  exact mem_product.mpr ⟨(mem_section.mp hx).1,(mem_section.mp hy).1⟩
set_option maxHeartbeats 1600000 in
theorem bad_sums (U : Finset Motion) (ht : 0 < t)
    (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0) (hz : ∀ x ∈ P \ G, a (lift t x (f x)) = 0)
    (hu : ∀ g ∈ U, 2*t < (sectionOf (P \ G) f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, (sectionOf P f g).card ^ 2) ≤ m * (P.card * t) := by
  have hzero (g) (hg : g ∈ U) (z) : a (lift t z (g.act z)) = 0 := by
    apply identically_zero a g (hu g hg) ht _ z
    intro y hy
    obtain ⟨hy,he⟩ := mem_section.mp hy
    rw [he]
    exact hz y hy
  have hn : ∑ g ∈ U, (sectionOf P f g).card ≤ P.card*t := by
    unfold sectionOf
    simp_rw [card_filter]
    rw [sum_comm]
    apply (sum_le_card_nsmul P _ t ?_).trans_eq (smul_eq_mul ..)
    intro x _
    rw [← card_filter]
    exact few_lines_through a ha _ (fun _ h => (mem_filter.mp h).2)
      (fun _ h => hzero _ (mem_filter.mp h).1)
  apply le_trans _ (Nat.mul_le_mul_left m hn)
  rw [mul_sum]
  exact sum_le_sum fun g hg => by rw [sq]; exact Nat.mul_le_mul_right _ (hm g hg)
set_option maxHeartbeats 1600000 in
theorem rich_lines (hp : P.Nonempty) (ht : 0 < t) (U : Finset Motion)
    (hu : ∀ g ∈ U, 8*t ≤ (sectionOf P f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, ((sectionOf P f g).card:ℝ)^2) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  obtain ⟨A,G,hG,hbad,h₁,h₂⟩ := radial P (fun x => lift t x (f x))
    (by rw [dim_space]; positivity) hp
  let d (g : Motion) := (sectionOf (P \ G) f g).card ≤ 2*t
  let I := U.filter d
  let J := U.filter (fun g => ¬d g)
  let u (x) := direction (A (lift t x (f x)))
  have hi : ∑ g ∈ I, ((sectionOf P f g).card:ℝ)^2 ≤ 192 * P.card^2 / t := by
    have hw := correlation_total G u h₁ h₂
    rw [dim_space,Nat.cast_pow] at hw
    have hle : (G.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hG)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    calc
      _ ≤ ∑ g ∈ I, 16*t * ∑ a ∈ (sectionOf G f g).offDiag, correlation u a :=
        sum_le_sum fun g h => many_good A h₁ (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
      _ ≤ 16*t * ((G.card:ℝ) * (12*P.card/(t:ℝ)^2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((line_sums I G f _ (fun _ => sq_nonneg _)).trans hw) (by positivity)
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ 12*P.card/(t:ℝ)^2)) (by positivity : 0 ≤ 16*(t:ℝ))).trans_eq
        field_simp
        ring
  obtain ⟨a,ha,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hbad)
  have hj : ∑ g ∈ J, ((sectionOf P f g).card:ℝ)^2 ≤ m * ((P.card:ℝ)*t) := by
    have hj' : ∑ g ∈ J, (sectionOf P f g).card^2 ≤ m * (P.card*t) :=
      bad_sums (G:=G) J ht a ha (fun x hx => hker (Submodule.subset_span ⟨x,hx,rfl⟩))
        (fun g h => lt_of_not_ge (mem_filter.mp h).2) (fun g h => hm g (mem_filter.mp h).1)
    exact_mod_cast hj'
  rw [← sum_filter_add_sum_filter_not U d]
  exact add_le_add hi hj
end Erdos89.Beck
end
end

open Finset Erdos89
open scoped Classical
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1.H2 := by
  intro P f t m U c hp ht hu hm
  let j (g : ℂ × ℂ) : Motion := ⟨g.1,g.2⟩
  have hj : Function.Injective j := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (congrArg Motion.u h) (congrArg Motion.v h)
  have h := Beck.rich_lines (m:=m) (f:=f) hp ht (U.image j)
    (by intro g hg; obtain ⟨p,hp,rfl⟩ := mem_image.mp hg; exact hu p hp)
    (by intro g hg; obtain ⟨p,hp,rfl⟩ := mem_image.mp hg; exact hm p hp)
  rw [sum_image hj.injOn] at h
  exact h
