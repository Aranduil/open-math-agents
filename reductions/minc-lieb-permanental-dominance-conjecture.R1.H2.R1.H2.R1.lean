import OMAReductions.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1

/-!
# A discrete test for the zero-sum face in Lieb's inequality

-- Credit: @iKzN
-- Source: https://yair-lavi.com/mincs-list/conjecture-42/

For a fixed anchor k let D take x to x minus the constant x k.
The test matrices Dᴴ D + (Z D)ᴴ (Z D) have exactly the constants as
kernel for every Gaussian-integer matrix Z. No PSD or kernel checks
remain in H2. Column k of Z does not affect the test.

Use H1 to write the original matrix as (C D)ᴴ (C D). Rounding both
parts of s C down and scaling the new Gram matrix by s⁻² gives a
sequence converging to the target, with the regularizer tending to zero.
All terms of the gap scale together. The discrete test is unbounded.
-/
open Matrix Finset Filter
open scoped Topology
open OMA.S_minc_lieb_permanental_dominance_conjecture
namespace OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1
variable {n : ℕ}

private lemma scale_term (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i, ((diagonal d)ᴴ * A * diagonal d) i (σ i)) =
      (∏ i, (Complex.normSq (d i) : ℂ)) * (∏ i, A i (σ i)) := by
  simp only [diagonal_conjTranspose,mul_diagonal,diagonal_mul,prod_mul_distrib,
    Complex.normSq_eq_conj_mul_self,Complex.star_def,Pi.star_apply]
  rw [Equiv.prod_comp σ d]
  ring

private lemma preserve (G : Subgroup (Equiv.Perm (Fin n))) [Fintype ↥G] (χ : G → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    0 ≤ (χ 1 * perC ((diagonal d)ᴴ * A * diagonal d)).re -
      (generalizedMatrixFunction G χ ((diagonal d)ᴴ * A * diagonal d)).re →
    0 ≤ (χ 1 * perC A).re - (generalizedMatrixFunction G χ A).re := by
  let c := ∏ i, Complex.normSq (d i)
  have hc : 0 < c := prod_pos fun i _ => Complex.normSq_pos.mpr (hd i)
  let B := (diagonal d)ᴴ * A * diagonal d
  have hp : χ 1 * perC B = c * (χ 1 * perC A) := by
    rw [mul_left_comm]
    simp only [B,perC,scale_term,c,Complex.ofReal_prod,← mul_sum]
  have hg : generalizedMatrixFunction G χ B = c * generalizedMatrixFunction G χ A := by
    simp only [B,generalizedMatrixFunction,c,Complex.ofReal_prod,mul_sum,scale_term]
    exact sum_congr rfl fun σ _ => mul_left_comm _ _ _
  intro h
  change 0 ≤ (χ 1 * perC B).re - (generalizedMatrixFunction G χ B).re at h
  rw [hp,hg,Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_sub] at h
  exact nonneg_of_mul_nonneg_right h hc

private lemma floor_limit (a : ℝ) :
    Tendsto (fun s : ℝ => (⌊a*s⌋ : ℝ) / s) atTop (𝓝 a) := by
  have lower : Tendsto (fun s : ℝ => a - s⁻¹) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [le_div_iff₀ hs,sub_mul,inv_mul_cancel₀ hs.ne']
    linarith [Int.lt_floor_add_one (a*s)]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (div_le_iff₀ hs).mpr (Int.floor_le _)

private lemma grid_limit (C : Matrix (Fin n) (Fin n) ℂ) :
    let gauss := fun (L M : Matrix (Fin n) (Fin n) ℤ) => Matrix.of fun i j => (L i j : ℂ) + (M i j : ℂ) * Complex.I
    let U := fun s : ℝ => Matrix.of fun i j => ⌊(C i j).re * s⌋
    let V := fun s : ℝ => Matrix.of fun i j => ⌊(C i j).im * s⌋
    Tendsto (fun s : ℝ => ((s:ℂ)⁻¹) • gauss (U s) (V s)) atTop (𝓝 C) := by
  intro gauss U V
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have re := (Complex.continuous_ofReal.tendsto _).comp (floor_limit (C i j).re)
  have im := (Complex.continuous_ofReal.tendsto _).comp (floor_limit (C i j).im)
  have lim := re.add (im.mul_const Complex.I)
  rw [Complex.re_add_im] at lim
  refine lim.congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_intCast,Matrix.smul_apply,
    smul_eq_mul,gauss,U,V,of_apply]
  simp only [div_eq_mul_inv]
  ring

/-- Gram factors with the constant direction removed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (k : Fin n) (A : Matrix (Fin n) (Fin n) ℂ),
    IsHermitianPSD A → A *ᵥ (fun _ => 1) = 0 →
    let D := (1 : Matrix (Fin n) (Fin n) ℂ) - vecMulVec (fun _ => 1) (Pi.single k 1)
    ∃ C : Matrix (Fin n) (Fin n) ℂ, A = (C * D)ᴴ * (C * D)

/-- The remaining matrix parameters are integers without side conditions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (G : Subgroup (Equiv.Perm (Fin n))) [Fintype ↥G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (L M : Matrix (Fin n) (Fin n) ℤ),
    let k : Fin n := ⟨0, by omega⟩
    let D := (1 : Matrix (Fin n) (Fin n) ℂ) - vecMulVec (fun _ => 1) (Pi.single k 1)
    let Z := Matrix.of fun i j => (L i j : ℂ) + (M i j : ℂ) * Complex.I
    let A := Dᴴ * D + (Z * D)ᴴ * (Z * D)
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re

theorem main : H1 → H2 → OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1.H2 := by
  intro factor grid n hn G _ W _ _ _ _ ρ A ha hz _
  let k : Fin n := ⟨0, by omega⟩
  let D := (1 : Matrix (Fin n) (Fin n) ℂ) - vecMulVec (fun _ => 1) (Pi.single k 1)
  let gauss := fun (L M : Matrix (Fin n) (Fin n) ℤ) => Matrix.of fun i j => (L i j : ℂ) + (M i j : ℂ) * Complex.I
  let χ := reprChar W ρ
  let F (X : Matrix (Fin n) (Fin n) ℂ) :=
    (χ 1 * perC X).re - (generalizedMatrixFunction G χ X).re
  have cf : Continuous F := by
    unfold F perC generalizedMatrixFunction
    fun_prop
  obtain ⟨C,hC⟩ := factor n k A ha hz
  change A = (C * D)ᴴ * (C * D) at hC
  change (generalizedMatrixFunction G χ A).re ≤ (χ 1 * perC A).re
  apply sub_nonneg.mp
  let U := fun s : ℝ => Matrix.of fun i j => ⌊(C i j).re * s⌋
  let V := fun s : ℝ => Matrix.of fun i j => ⌊(C i j).im * s⌋
  let Z := fun s : ℝ => (s:ℂ)⁻¹ • gauss (U s) (V s)
  let Y := fun s : ℝ => (s:ℂ)⁻¹ • D
  let Phi (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    F (p.1ᴴ * p.1 + (p.2 * D)ᴴ * (p.2 * D))
  have cp : Continuous Phi := by unfold Phi; fun_prop
  have limit : Phi (0,C) = F A := by
    change F ((0 : Matrix (Fin n) (Fin n) ℂ)ᴴ * 0 + (C * D)ᴴ * (C * D)) = _
    rw [conjTranspose_zero,zero_mul,zero_add,← hC]
  have ly : Tendsto Y atTop (𝓝 0) := by
    have e : Tendsto (fun s : ℝ => (s:ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
    simpa only [zero_smul] using e.smul_const D
  have lz : Tendsto Z atTop (𝓝 C) := grid_limit C
  have lim : Tendsto (fun s => Phi (Y s,Z s)) atTop (𝓝 (F A)) := by
    rw [← limit]
    exact (cp.tendsto _).comp (ly.prodMk_nhds lz)
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let Q : Matrix (Fin n) (Fin n) ℂ := diagonal (fun _ => (s:ℂ))
  have right (W : Matrix (Fin n) (Fin n) ℂ) : ((s:ℂ)⁻¹ • W) * Q = W := by
    ext i j
    simp only [Q,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    field_simp
  have go (X : Matrix (Fin n) (Fin n) ℂ) : Qᴴ * (Xᴴ * X) * Q = (X * Q)ᴴ * (X * Q) := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  change 0 ≤ F ((Y s)ᴴ * Y s + (Z s * D)ᴴ * (Z s * D))
  apply preserve G χ _ (fun _ => (s:ℂ)) (fun _ => sn)
  change 0 ≤ F (Qᴴ * ((Y s)ᴴ * Y s + (Z s * D)ᴴ * (Z s * D)) * Q)
  rw [mul_add,add_mul,go,go,show Y s * Q = D from right D]
  have e : Z s * D * Q = gauss (U s) (V s) * D := by
    unfold Z
    rw [smul_mul_assoc,right]
  rw [e]
  exact sub_nonneg.mpr (grid n hn G W ρ (U s) (V s))

end OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1
