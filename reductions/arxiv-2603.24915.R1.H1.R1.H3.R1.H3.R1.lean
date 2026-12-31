import OMAReductions.R_arxiv_2603_24915_R1_H1_R1_H3_R1
import Mathlib

/-!
# From a single Frobenius to independence
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

H1 is the individual open image assertion. H2 asks only for two fixed
integers with unequal squares occurring as traces at the same element
with the same determinant. For example one common good prime with unequal
squared Frobenius traces works at every other residual characteristic.
H3 is a group theorem using unipotents, and H4 builds the representation
from the geometric action. The reduction never needs adelic independence.
-/
open Filter WeierstrassCurve Matrix OMA.S_arxiv_2603_24915
open scoped Classical MatrixGroups

namespace OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1

/-- Individual large images with no uniformity in the curve required. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJValues →
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ e : (Fin 2 → ZMod p) →+ Points E,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : SL(2,ZMod p), ∃ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ v,
          Affine.Point.map (W' := E) σ.toAlgHom (e v) = e (g.val *ᵥ v)

/-- A fixed pair of trace values, with no image conditions. -/
def H2 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic],
    E.j ∉ cmJValues → F.j ∉ cmJValues →
    IsEmpty (OMA.S_arxiv_2603_24915.FunctionField E →ₐ[Qbar]
      OMA.S_arxiv_2603_24915.FunctionField F) →
    ∃ a b : ℤ, a^2 ≠ b^2 ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
      let models := fun (W : WeierstrassCurve ℚ)
          (r : (Qbar ≃ₐ[ℚ] Qbar) →* GL (Fin 2) (ZMod p)) =>
        ∃ e : (Fin 2 → ZMod p) →+ Points W,
          (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
          ∀ σ v, Affine.Point.map (W' := W) σ.toAlgHom (e v) = e ((r σ).val *ᵥ v)
      ∀ r s, models F r → models E s →
        ∃ σ, (r σ).val.det = (s σ).val.det ∧
          (r σ).val.trace = (a : ZMod p) ∧ (s σ).val.trace = (b : ZMod p)

/-- Independence at one residual characteristic. -/
def H3 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p →
    ∀ r s : (Qbar ≃ₐ[ℚ] Qbar) →* GL (Fin 2) (ZMod p),
      (∀ g : SL(2,ZMod p), ∃ σ, r σ = g.toGL) →
      (∀ g : SL(2,ZMod p), ∃ σ, s σ = g.toGL) →
      ∀ z, (r z).val.det = (s z).val.det → (r z).val.trace^2 ≠ (s z).val.trace^2 →
      ∀ g : SL(2,ZMod p), ∃ σ, s σ = 1 ∧ r σ = g.toGL

/-- Extract the matrix action in prescribed coordinates. -/
def H4 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (E : WeierstrassCurve ℚ)
      (e : (Fin 2 → ZMod p) →+ Points E),
      (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) →
      ∃ r : (Qbar ≃ₐ[ℚ] Qbar) →* GL (Fin 2) (ZMod p),
        ∀ σ v, Affine.Point.map (W' := E) σ.toAlgHom (e v) = e ((r σ).val *ᵥ v)

theorem not_equal {a b : ℤ} (h : a^2 ≠ b^2) {p : ℕ} (hbig : (a^2-b^2).natAbs < p) :
    (a : ZMod p)^2 ≠ (b : ZMod p)^2 := by
  intro e
  have z : ((a^2-b^2 : ℤ) : ZMod p) = 0 := by push_cast; exact sub_eq_zero.mpr e
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  have w := Int.natAbs_dvd_natAbs.mpr d
  exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr h)) hbig) w

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1.H3 := by
  intro big trace_pair independent model E F hE hF e f sep
  obtain ⟨a,b,d,t⟩ := trace_pair E F e f sep
  filter_upwards [big E e,big F f,t,eventually_ge_atTop 5,
    eventually_gt_atTop (a^2-b^2).natAbs] with p A B T h5 hd hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi,ai⟩ := A hp
  obtain ⟨j,hj,aj⟩ := B hp
  obtain ⟨r,h⟩ := model p hp F j hj
  obtain ⟨s,k⟩ := model p hp E i hi
  obtain ⟨z,l,u,v⟩ := T hp r s ⟨j,hj,h⟩ ⟨i,hi,k⟩
  have ne : (r z).val.trace^2 ≠ (s z).val.trace^2 := by rw [u,v]; exact not_equal d hd
  have R (g : SL(2,ZMod p)) : ∃ σ, r σ = g.toGL := by
    obtain ⟨σ,m⟩ := aj g
    exact ⟨σ, Units.ext (Matrix.mulVec_injective (funext fun x =>
      hj.1 ((h σ x).symm.trans (m x))))⟩
  have S (g : SL(2,ZMod p)) : ∃ σ, s σ = g.toGL := by
    obtain ⟨σ,m⟩ := ai g
    exact ⟨σ, Units.ext (Matrix.mulVec_injective (funext fun x =>
      hi.1 ((k σ x).symm.trans (m x))))⟩
  let g : SL(2,ZMod p) := ⟨!![0,-1;1,0],by simp [det_fin_two]⟩
  obtain ⟨σ,es,er⟩ := independent p hp h5 r s R S z l ne g
  let x : Fin 2 → ZMod p := ![1,0]
  refine ⟨σ,j x,?_,?_,?_⟩
  · rw [← map_nsmul,show p • x = 0 by ext a; simp [nsmul_eq_mul],map_zero]
  · intro Y hy
    obtain ⟨w,rfl⟩ := hi.2 Y hy
    rw [k,es,Units.val_one,one_mulVec]
  · intro c hc
    rw [h,er,← map_zsmul] at hc
    have w := congrFun (hj.1 hc) 1
    change ((!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ x) 1 = (c • x) 1 at w
    simp [x,mulVec,dotProduct,Fin.sum_univ_two] at w

end OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1
