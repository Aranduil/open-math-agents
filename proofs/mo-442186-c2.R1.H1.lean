import OMAReductions.R_mo_442186_c2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open scoped Quaternion TensorProduct NumberField Matrix

namespace OMA.P_mo_442186_c2_R1_H1

/-! Explicit splitting and maximal order -/

noncomputable def splitMat (p : ℕ) (q : QuaternionAt ℚ ((p : ℚ), -2)) : RealMatrix :=
  let s := Real.sqrt p
  !![(q.re : ℝ) + (q.imI : ℝ) * s, (q.imJ : ℝ) + (q.imK : ℝ) * s;
     -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * s, (q.re : ℝ) - (q.imI : ℝ) * s]

lemma splitMat_zero (p : ℕ) : splitMat p 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMat]

lemma splitMat_one (p : ℕ) : splitMat p 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMat]

lemma splitMat_add (p : ℕ) (a b : QuaternionAt ℚ ((p : ℚ), -2)) :
    splitMat p (a + b) = splitMat p a + splitMat p b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMat] <;> ring

lemma splitMat_mul (p : ℕ) (a b : QuaternionAt ℚ ((p : ℚ), -2)) :
    splitMat p (a * b) = splitMat p a * splitMat p b := by
  have hs : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    push_cast
  · linear_combination -((a.imI : ℝ) * b.imI + 2 * a.imK * b.imK) * hs
  · linear_combination -((a.imI : ℝ) * b.imK - a.imK * b.imI) * hs
  · linear_combination 2 * ((a.imI : ℝ) * b.imK - a.imK * b.imI) * hs
  · linear_combination -((a.imI : ℝ) * b.imI + 2 * a.imK * b.imK) * hs

noncomputable def splitAlgHomQ (p : ℕ) : QuaternionAt ℚ ((p : ℚ), -2) →ₐ[ℚ] RealMatrix where
  toFun := splitMat p
  map_one' := splitMat_one p
  map_mul' := splitMat_mul p
  map_zero' := splitMat_zero p
  map_add' := splitMat_add p
  commutes' c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMat, Algebra.algebraMap_eq_smul_one]

noncomputable def splitFwd (p : ℕ) :
    (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) →ₐ[ℝ] RealMatrix :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ RealMatrix) (splitAlgHomQ p)
    (fun r a => by
      change algebraMap ℝ RealMatrix r * splitAlgHomQ p a =
        splitAlgHomQ p a * algebraMap ℝ RealMatrix r
      rw [Algebra.commutes])

noncomputable def splitInv (p : ℕ) :
    RealMatrix →ₗ[ℝ] (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) where
  toFun M :=
    let s := Real.sqrt p
    ((M 0 0 + M 1 1) / 2) ⊗ₜ[ℚ] (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
    ((M 0 0 - M 1 1) / (2 * s)) ⊗ₜ[ℚ] ⟨0, 1, 0, 0⟩ +
    ((2 * M 0 1 - M 1 0) / 4) ⊗ₜ[ℚ] ⟨0, 0, 1, 0⟩ +
    ((2 * M 0 1 + M 1 0) / (4 * s)) ⊗ₜ[ℚ] ⟨0, 0, 0, 1⟩
  map_add' M N := by
    simp only [Matrix.add_apply]
    have h1 : (M 0 0 + N 0 0 + (M 1 1 + N 1 1)) / 2 =
        (M 0 0 + M 1 1) / 2 + (N 0 0 + N 1 1) / 2 := by ring
    have h2 : (M 0 0 + N 0 0 - (M 1 1 + N 1 1)) / (2 * Real.sqrt p) =
        (M 0 0 - M 1 1) / (2 * Real.sqrt p) + (N 0 0 - N 1 1) / (2 * Real.sqrt p) := by ring
    have h3 : (2 * (M 0 1 + N 0 1) - (M 1 0 + N 1 0)) / 4 =
        (2 * M 0 1 - M 1 0) / 4 + (2 * N 0 1 - N 1 0) / 4 := by ring
    have h4 : (2 * (M 0 1 + N 0 1) + (M 1 0 + N 1 0)) / (4 * Real.sqrt p) =
        (2 * M 0 1 + M 1 0) / (4 * Real.sqrt p) + (2 * N 0 1 + N 1 0) / (4 * Real.sqrt p) := by ring
    rw [h1, h2, h3, h4]
    simp only [TensorProduct.add_tmul]
    abel
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add]
    have h1 : (r * M 0 0 + r * M 1 1) / 2 = r * ((M 0 0 + M 1 1) / 2) := by ring
    have h2 : (r * M 0 0 - r * M 1 1) / (2 * Real.sqrt p) =
        r * ((M 0 0 - M 1 1) / (2 * Real.sqrt p)) := by ring
    have h3 : (2 * (r * M 0 1) - r * M 1 0) / 4 = r * ((2 * M 0 1 - M 1 0) / 4) := by ring
    have h4 : (2 * (r * M 0 1) + r * M 1 0) / (4 * Real.sqrt p) =
        r * ((2 * M 0 1 + M 1 0) / (4 * Real.sqrt p)) := by ring
    rw [h1, h2, h3, h4]
    rfl

noncomputable def splitEquiv (p : ℕ) (hp : 0 < p) :
    (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix :=
  have hs_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'
  AlgEquiv.ofLinearEquiv
    { toLinearMap := (splitFwd p).toLinearMap
      invFun := splitInv p
      left_inv := fun t => by
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro r q
          have hq : q = q.re • (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
              q.imI • ⟨0, 1, 0, 0⟩ + q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
            ext <;> simp
          have hfwd : (splitFwd p).toLinearMap.toFun (r ⊗ₜ[ℚ] q) = r • splitMat p q := by
            change splitFwd p (r ⊗ₜ[ℚ] q) = r • splitMat p q
            simp [splitFwd, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
              splitAlgHomQ, Algebra.smul_def]
          rw [hfwd]
          have hsplit : splitInv p (r • splitMat p q) =
              (r * q.re) ⊗ₜ[ℚ] (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
              (r * q.imI) ⊗ₜ[ℚ] ⟨0, 1, 0, 0⟩ +
              (r * q.imJ) ⊗ₜ[ℚ] ⟨0, 0, 1, 0⟩ +
              (r * q.imK) ⊗ₜ[ℚ] ⟨0, 0, 0, 1⟩ := by
            simp only [splitInv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
              splitMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
            have h1 : (r * ((q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p) +
                r * ((q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p)) / 2 = r * (q.re : ℝ) := by ring
            have h2 : (r * ((q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p) -
                r * ((q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p)) / (2 * Real.sqrt p) =
                r * (q.imI : ℝ) := by field_simp [hs_ne]; ring
            have h3 : (2 * (r * ((q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p)) -
                r * (-2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p)) / 4 =
                r * (q.imJ : ℝ) := by ring
            have h4 : (2 * (r * ((q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p)) +
                r * (-2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p)) / (4 * Real.sqrt p) =
                r * (q.imK : ℝ) := by field_simp [hs_ne]; ring
            rw [h1, h2, h3, h4]
          rw [hsplit]
          have hcast (c : ℚ) (x : QuaternionAt ℚ ((p : ℚ), -2)) :
              (r * (c : ℝ)) ⊗ₜ[ℚ] x = r ⊗ₜ[ℚ] (c • x) := by
            have hsmul : c • r = r * (c : ℝ) := by
              rw [show (c • r : ℝ) = (c : ℝ) * r from Rat.smul_def c r, mul_comm]
            rw [← hsmul]
            exact TensorProduct.smul_tmul c r x
          rw [hcast, hcast, hcast, hcast]
          conv_rhs => rw [hq]
          exact (by simp only [TensorProduct.tmul_add] :
            r ⊗ₜ[ℚ] (q.re • (1 : QuaternionAt ℚ ((p : ℚ), -2))) +
            r ⊗ₜ[ℚ] (q.imI • ⟨0, 1, 0, 0⟩) +
            r ⊗ₜ[ℚ] (q.imJ • ⟨0, 0, 1, 0⟩) +
            r ⊗ₜ[ℚ] (q.imK • ⟨0, 0, 0, 1⟩) =
            r ⊗ₜ[ℚ] (q.re • (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
              q.imI • ⟨0, 1, 0, 0⟩ + q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩))
        · intro x y hx hy
          change splitInv p (splitFwd p (x + y)) = x + y
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) hx hy
      right_inv := fun M => by
        ext i j
        change (splitFwd p (splitInv p M)) i j = M i j
        simp only [splitInv, LinearMap.coe_mk, AddHom.coe_mk, map_add, splitFwd,
          Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, splitAlgHomQ,
          AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          splitMat, Matrix.add_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs_ne] <;> ring }
    (splitFwd p).map_one'
    (splitFwd p).map_mul'

def inMaxOrder (p : ℕ) (q : QuaternionAt ℚ ((p : ℚ), -2)) : Prop :=
  ∃ c0 c1 c2 c3 : ℤ,
    q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩

noncomputable def maxOrder (p : ℕ) (hp4 : p % 4 = 1) :
    Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)) where
  carrier := {q | inMaxOrder p q}
  mul_mem' := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    let m : ℤ := (p : ℤ) / 4
    have hp : (p : ℚ) = 4 * (m : ℚ) + 1 := by
      have h : (p : ℤ) = 4 * m + 1 := by omega
      exact_mod_cast h
    refine ⟨
      a0 * b0 + m * a1 * b1 - 2 * a2 * b2 + 2 * m * a3 * b3 - 2 * a2 * b3,
      a0 * b1 + a1 * b0 + a1 * b1 + 2 * a2 * b3 - 2 * a3 * b2,
      a0 * b2 + a2 * b0 + a2 * b1 + m * a1 * b3 - m * a3 * b1,
      a0 * b3 + a1 * b2 + a1 * b3 + a3 * b0 - a2 * b1,
      ?_⟩
    ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
      push_cast <;> (try rw [hp]) <;> ring
  one_mem' := ⟨1, 0, 0, 0, by ext <;> simp⟩
  add_mem' := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, by ext <;> simp <;> ring⟩
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> simp⟩
  algebraMap_mem' r := by
    refine ⟨Rat.ringOfIntegersEquiv r, 0, 0, 0, ?_⟩
    have hr : (r : ℚ) = ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) :=
      (Rat.ringOfIntegersEquiv_apply_coe r).symm
    have hmap : algebraMap (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)) r =
        algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) (r : ℚ) := rfl
    rw [hmap, hr]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-! Quadratic non-residues mod `p ≡ 13 [MOD 24]` -/

lemma not_isSquare_neg_two_mod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (-2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : p ≠ 2 := by omega
  have h4 : p % 4 = 1 := by omega
  have h8 : p % 8 = 5 := by omega
  have h_neg1 : legendreSym p (-1) = 1 := by
    rw [legendreSym.at_neg_one h2ne]
    exact ZMod.χ₄_nat_one_mod_four h4
  have h_two : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two h2ne, ZMod.χ₈_nat_mod_eight, h8]
    decide
  have h_neg2 : legendreSym p (-2) = -1 := by
    rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul, h_neg1, h_two]; norm_num
  intro hs
  have h0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro hc
    have hd : p ∣ 2 := by
      have : ((2 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.mp (by simpa using hc)
      exact (ZMod.natCast_eq_zero_iff 2 p).mp this
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have h1 : legendreSym p (-2) = 1 := (legendreSym.eq_one_iff p h0).mpr (by simpa using hs)
  omega

lemma not_isSquare_two_mod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : p ≠ 2 := by omega
  rw [ZMod.exists_sq_eq_two_iff h2ne]
  omega

lemma not_isSquare_six_mod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (6 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2ne : p ≠ 2 := by omega
  have h4 : p % 4 = 1 := by omega
  have h_two : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two h2ne, ZMod.χ₈_nat_mod_eight, show p % 8 = 5 by omega]
    decide
  have h_three : legendreSym p 3 = 1 := by
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : (3 : ℕ) ≠ 2)
    have h3eq : legendreSym p 3 = legendreSym 3 (p : ℤ) := by
      simpa using hrec.symm
    rw [h3eq, legendreSym.mod 3 (p : ℤ)]
    have hmod3 : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
    rw [hmod3]; exact legendreSym.at_one 3
  have h_six : legendreSym p 6 = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by ring, legendreSym.mul, h_two, h_three]; norm_num
  intro hs
  have h0 : ((6 : ℤ) : ZMod p) ≠ 0 := by
    intro hc
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using hc)
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have h1 : legendreSym p 6 = 1 := (legendreSym.eq_one_iff p h0).mpr (by simpa using hs)
  omega

lemma dvd_of_sq_add_two_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns := not_isSquare_neg_two_mod hp hmod
  have hz : (a : ZMod p) ^ 2 + 2 * (b : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have hb : (b : ZMod p) = 0 := by
    by_contra hbn
    apply hns
    refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hsq : (a : ZMod p) ^ 2 = -2 * (b : ZMod p) ^ 2 := by linear_combination hz
    field_simp [hbn]
    linear_combination -hsq
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simp at hz; exact hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

lemma dvd_of_two_sq_add_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ 2 * a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have h2 : (p : ℤ) ∣ b ^ 2 + 2 * a ^ 2 := by rwa [add_comm]
  exact (dvd_of_sq_add_two_sq hp hmod h2).symm

lemma dvd_of_two_sq_sub_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ 2 * a ^ 2 - b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns := not_isSquare_two_mod hp hmod
  have hz : 2 * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have ha : (a : ZMod p) = 0 := by
    by_contra han
    apply hns
    refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
    have hsq : (b : ZMod p) ^ 2 = 2 * (a : ZMod p) ^ 2 := by linear_combination -hz
    field_simp [han]
    linear_combination -hsq
  have hb : (b : ZMod p) = 0 := by
    rw [ha] at hz; simp at hz; exact hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

lemma dvd_of_two_sq_sub_three_sq {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ 2 * a ^ 2 - 3 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns := not_isSquare_six_mod hp hmod
  have hz : 2 * (a : ZMod p) ^ 2 - 3 * (b : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have hb : (b : ZMod p) = 0 := by
    by_contra hbn
    apply hns
    refine ⟨2 * (a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hsq : 2 * (a : ZMod p) ^ 2 = 3 * (b : ZMod p) ^ 2 := by linear_combination hz
    field_simp [hbn]
    linear_combination -2 * hsq
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simp at hz
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro hc
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hc)
      have := Nat.le_of_dvd (by norm_num) this; omega
    exact hz.resolve_left h2ne
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

/-! Helper for clearing rational denominators -/

lemma rat_mul_den_eq (q : ℚ) (k : ℕ) :
    ((q.num * (k : ℤ) : ℤ) : ℚ) = ((q.den * k : ℕ) : ℚ) * q := by
  push_cast
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h : (q.num : ℚ) = (q.den : ℚ) * q := by
    have hdiv := Rat.num_div_den q
    calc (q.num : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by field_simp [hd]
      _ = q * (q.den : ℚ) := by rw [hdiv]
      _ = (q.den : ℚ) * q := mul_comm _ _
  rw [h]; ring

/-! Reduced norm and division algebra property -/

def qnorm (p : ℕ) (x : QuaternionAt ℚ ((p : ℚ), -2)) : ℚ :=
  x.re ^ 2 - (p : ℚ) * x.imI ^ 2 + 2 * x.imJ ^ 2 - 2 * (p : ℚ) * x.imK ^ 2

lemma qnorm_mul (p : ℕ) (x y : QuaternionAt ℚ ((p : ℚ), -2)) :
    qnorm p (x * y) = qnorm p x * qnorm p y := by
  simp only [qnorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

lemma qnorm_char_eq (p : ℕ) (x : QuaternionAt ℚ ((p : ℚ), -2)) :
    x * x - (2 * x.re) • x + (qnorm p x) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) = 0 := by
  ext <;> simp [qnorm] <;> ring

lemma det_splitMat (p : ℕ) (x : QuaternionAt ℚ ((p : ℚ), -2)) :
    (splitMat p x).det = (qnorm p x : ℝ) := by
  have hs : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  simp only [splitMat, Matrix.det_fin_two_of, qnorm]
  push_cast
  linear_combination -((x.imI : ℝ) ^ 2 + 2 * x.imK ^ 2) * hs

lemma no_zero_int_norm {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∀ n : ℕ, ∀ a b c d : ℤ,
      a.natAbs + b.natAbs + c.natAbs + d.natAbs = n →
      a ^ 2 - (p : ℤ) * b ^ 2 + 2 * c ^ 2 - 2 * (p : ℤ) * d ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c d hn heq
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · exact h0
    have h1 : (p : ℤ) ∣ a ^ 2 + 2 * c ^ 2 := ⟨b ^ 2 + 2 * d ^ 2, by linarith⟩
    obtain ⟨⟨a', rfl⟩, ⟨c', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : (p : ℤ) * a' ^ 2 - b ^ 2 + 2 * (p : ℤ) * c' ^ 2 - 2 * d ^ 2 = 0 := by
      have hfac : (p : ℤ) * ((p : ℤ) * a' ^ 2 - b ^ 2 + 2 * (p : ℤ) * c' ^ 2 - 2 * d ^ 2) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hfac).resolve_left hp_ne
    have h2 : (p : ℤ) ∣ b ^ 2 + 2 * d ^ 2 := ⟨a' ^ 2 + 2 * c' ^ 2, by linarith⟩
    obtain ⟨⟨b', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : a' ^ 2 - (p : ℤ) * b' ^ 2 + 2 * c' ^ 2 - 2 * (p : ℤ) * d' ^ 2 = 0 := by
      have hfac : (p : ℤ) * (a' ^ 2 - (p : ℤ) * b' ^ 2 + 2 * c' ^ 2 - 2 * (p : ℤ) * d' ^ 2) = 0 := by
        linear_combination heq1
      exact (mul_eq_zero.mp hfac).resolve_left hp_ne
    have hlt : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < n := by
      rw [← hn]
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs := by
        by_contra hc; push Not at hc
        have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl⟩
        exact h0 ⟨by ring, by ring, by ring, by ring⟩
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ih _ hlt a' b' c' d' rfl heq2
    exact ⟨by ring, by ring, by ring, by ring⟩

lemma qnorm_eq_zero_iff {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (x : QuaternionAt ℚ ((p : ℚ), -2)) : qnorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    let D : ℕ := x.re.den * x.imI.den * x.imJ.den * x.imK.den
    have hD : (D : ℚ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero x.re.den_nz x.imI.den_nz) x.imJ.den_nz) x.imK.den_nz
    let a : ℤ := x.re.num * (x.imI.den * x.imJ.den * x.imK.den : ℕ)
    let b : ℤ := x.imI.num * (x.re.den * x.imJ.den * x.imK.den : ℕ)
    let c : ℤ := x.imJ.num * (x.re.den * x.imI.den * x.imK.den : ℕ)
    let d : ℤ := x.imK.num * (x.re.den * x.imI.den * x.imJ.den : ℕ)
    have ha : (a : ℚ) = (D : ℚ) * x.re := by
      have := rat_mul_den_eq x.re (x.imI.den * x.imJ.den * x.imK.den)
      simpa [a, D, mul_assoc] using this
    have hb : (b : ℚ) = (D : ℚ) * x.imI := by
      have := rat_mul_den_eq x.imI (x.re.den * x.imJ.den * x.imK.den)
      simpa [b, D, mul_assoc, mul_left_comm, mul_comm] using this
    have hc : (c : ℚ) = (D : ℚ) * x.imJ := by
      have := rat_mul_den_eq x.imJ (x.re.den * x.imI.den * x.imK.den)
      simpa [c, D, mul_assoc, mul_left_comm, mul_comm] using this
    have hd : (d : ℚ) = (D : ℚ) * x.imK := by
      have := rat_mul_den_eq x.imK (x.re.den * x.imI.den * x.imJ.den)
      simpa [d, D, mul_assoc, mul_left_comm, mul_comm] using this
    have heqQ : ((a ^ 2 - (p : ℤ) * b ^ 2 + 2 * c ^ 2 - 2 * (p : ℤ) * d ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast; rw [ha, hb, hc, hd]
      have : ((D : ℚ) * x.re) ^ 2 - (p : ℚ) * ((D : ℚ) * x.imI) ^ 2 +
          2 * ((D : ℚ) * x.imJ) ^ 2 - 2 * (p : ℚ) * ((D : ℚ) * x.imK) ^ 2 =
          (D : ℚ) ^ 2 * qnorm p x := by simp [qnorm]; ring
      rw [this, h, mul_zero]
    have heqZ : a ^ 2 - (p : ℤ) * b ^ 2 + 2 * c ^ 2 - 2 * (p : ℤ) * d ^ 2 = 0 := by
      exact_mod_cast heqQ
    obtain ⟨ha0, hb0, hc0, hd0⟩ := no_zero_int_norm hp hmod _ a b c d rfl heqZ
    ext
    · exact (mul_eq_zero.mp (by rw [← ha, ha0]; simp)).resolve_left hD
    · exact (mul_eq_zero.mp (by rw [← hb, hb0]; simp)).resolve_left hD
    · exact (mul_eq_zero.mp (by rw [← hc, hc0]; simp)).resolve_left hD
    · exact (mul_eq_zero.mp (by rw [← hd, hd0]; simp)).resolve_left hD
  · rintro rfl; simp [qnorm]

lemma mul_eq_zero_imp {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (x y : QuaternionAt ℚ ((p : ℚ), -2)) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hq : qnorm p x * qnorm p y = 0 := by
    rw [← qnorm_mul, h, (qnorm_eq_zero_iff hp hmod 0).mpr rfl]
  rcases mul_eq_zero.mp hq with hx | hy
  · left; exact (qnorm_eq_zero_iff hp hmod x).mp hx
  · right; exact (qnorm_eq_zero_iff hp hmod y).mp hy

/-! `IsOrder` and maximality of `maxOrder p hp4` -/

lemma isOrder_maxOrder (p : ℕ) (hp4 : p % 4 = 1) :
    IsOrder ℚ ((p : ℚ), -2) (maxOrder p hp4) := by
  constructor
  · let f : (Fin 4 → 𝓞 ℚ) →ₗ[𝓞 ℚ] maxOrder p hp4 :=
      { toFun := fun c =>
          let c0 := Rat.ringOfIntegersEquiv (c 0)
          let c1 := Rat.ringOfIntegersEquiv (c 1)
          let c2 := Rat.ringOfIntegersEquiv (c 2)
          let c3 := Rat.ringOfIntegersEquiv (c 3)
          ⟨⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩,
            show inMaxOrder p _ from ⟨c0, c1, c2, c3, rfl⟩⟩
        map_add' := fun a b => by
          ext <;> simp <;> ring
        map_smul' := fun r a => by
          apply Subtype.ext
          have h0 : (Rat.ringOfIntegersEquiv (r * a 0) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 0) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          have h1 : (Rat.ringOfIntegersEquiv (r * a 1) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 1) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          have h2 : (Rat.ringOfIntegersEquiv (r * a 2) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 2) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          have h3 : (Rat.ringOfIntegersEquiv (r * a 3) : ℚ) = (r : ℚ) * (Rat.ringOfIntegersEquiv (a 3) : ℚ) := by
            rw [map_mul, Int.cast_mul, Rat.ringOfIntegersEquiv_apply_coe]
          ext
          · change (Rat.ringOfIntegersEquiv (r * a 0) : ℚ) + (Rat.ringOfIntegersEquiv (r * a 1) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 0) : ℚ) + (Rat.ringOfIntegersEquiv (a 1) : ℚ) / 2)
            rw [h0, h1]; ring
          · change (Rat.ringOfIntegersEquiv (r * a 1) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 1) : ℚ) / 2)
            rw [h1]; ring
          · change (Rat.ringOfIntegersEquiv (r * a 2) : ℚ) + (Rat.ringOfIntegersEquiv (r * a 3) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 2) : ℚ) + (Rat.ringOfIntegersEquiv (a 3) : ℚ) / 2)
            rw [h2, h3]; ring
          · change (Rat.ringOfIntegersEquiv (r * a 3) : ℚ) / 2 =
              (r : ℚ) * ((Rat.ringOfIntegersEquiv (a 3) : ℚ) / 2)
            rw [h3]; ring }
    have hf : Function.Surjective f := by
      rintro ⟨q, hq⟩
      obtain ⟨c0, c1, c2, c3, rfl⟩ := show inMaxOrder p q from hq
      refine ⟨![Rat.ringOfIntegersEquiv.symm c0, Rat.ringOfIntegersEquiv.symm c1,
                Rat.ringOfIntegersEquiv.symm c2, Rat.ringOfIntegersEquiv.symm c3], ?_⟩
      ext <;> simp [f]
    exact Module.Finite.of_surjective f hf
  · rw [eq_top_iff]
    intro q _
    have he0 : (1 : QuaternionAt ℚ ((p : ℚ), -2)) ∈ Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (maxOrder p hp4).one_mem
    have he1 : (⟨1 / 2, 1 / 2, 0, 0⟩ : QuaternionAt ℚ ((p : ℚ), -2)) ∈
        Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (show inMaxOrder p _ from ⟨0, 1, 0, 0, by ext <;> simp⟩)
    have he2 : (⟨0, 0, 1, 0⟩ : QuaternionAt ℚ ((p : ℚ), -2)) ∈
        Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (show inMaxOrder p _ from ⟨0, 0, 1, 0, by ext <;> simp⟩)
    have he3 : (⟨0, 0, 1 / 2, 1 / 2⟩ : QuaternionAt ℚ ((p : ℚ), -2)) ∈
        Submodule.span ℚ (maxOrder p hp4 : Set _) :=
      Submodule.subset_span (show inMaxOrder p _ from ⟨0, 0, 0, 1, by ext <;> simp⟩)
    have hq : q = (q.re - q.imI) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) +
        (2 * q.imI) • ⟨1 / 2, 1 / 2, 0, 0⟩ +
        (q.imJ - q.imK) • ⟨0, 0, 1, 0⟩ +
        (2 * q.imK) • ⟨0, 0, 1 / 2, 1 / 2⟩ := by
      ext <;> simp <;> ring
    rw [hq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ he2)) (Submodule.smul_mem _ _ he3)

lemma integral_trace_norm_int {p : ℕ}
    (y : QuaternionAt ℚ ((p : ℚ), -2))
    (hy : IsIntegral ℤ y) :
    (∃ t : ℤ, 2 * y.re = (t : ℚ)) ∧ (∃ n : ℤ, qnorm p y = (n : ℚ)) := by
  -- Use complex roots of X^2 - 2*y.re*X + qnorm p y: every root is integral over ℤ!
  have hrat_int : ∀ (q : ℚ), (∃ f : Polynomial ℤ, f.Monic ∧ Polynomial.eval₂ (Int.castRingHom ℚ) q f = 0) →
      ∃ z : ℤ, q = (z : ℚ) := by
    intro q ⟨f, hmon, hev⟩
    have hq : IsIntegral ℤ q := ⟨f, hmon, hev⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨z, by simpa using hz.symm⟩
  by_cases hscal : y = algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) y.re
  · have hq : ∃ f : Polynomial ℤ, f.Monic ∧ Polynomial.eval₂ (Int.castRingHom ℚ) y.re f = 0 := by
      obtain ⟨f, hmon, hev⟩ := hy
      refine ⟨f, hmon, ?_⟩
      have h1 : Polynomial.eval₂ (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2)))
          (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) y.re) f = 0 := by
        rw [← hscal]; exact hev
      have hcomp : (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2))) =
          (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2))).comp (Int.castRingHom ℚ) := by
        apply RingHom.ext; intro n; simp
      rw [hcomp, ← Polynomial.hom_eval₂] at h1
      have h3 := congrArg QuaternionAlgebra.re h1
      have halg : ∀ q : ℚ, (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) q).re = q := fun q => by
        simp [Algebra.algebraMap_eq_smul_one]
      simpa only [halg, QuaternionAlgebra.re_zero] using h3
    obtain ⟨z, hz⟩ := hrat_int y.re hq
    refine ⟨⟨2 * z, ?_⟩, ⟨z ^ 2, ?_⟩⟩
    · rw [hz]; push_cast; ring
    · have hy0 : y.imI = 0 ∧ y.imJ = 0 ∧ y.imK = 0 := by
        rw [hscal]; simp [Algebra.algebraMap_eq_smul_one]
      simp only [qnorm, hy0.1, hy0.2.1, hy0.2.2, hz]; push_cast; ring
  · open Polynomial in
    let g : Polynomial ℚ := X ^ 2 - C (2 * y.re) * X + C (qnorm p y)
    have hg_mon : g.Monic := by
      have hg_eq : g = X ^ 2 + (C (qnorm p y) - C (2 * y.re) * X) := by simp only [g]; ring
      rw [hg_eq]
      apply monic_X_pow_add
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · compute_degree!
      · compute_degree!
    have hg_deg : g.natDegree = 2 := by
      have hg_eq : g = X ^ 2 + (C (qnorm p y) - C (2 * y.re) * X) := by simp only [g]; ring
      rw [hg_eq, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · calc (C (qnorm p y) - C (2 * y.re) * X).natDegree
            ≤ max (C (qnorm p y)).natDegree (C (2 * y.re) * X).natDegree := natDegree_sub_le _ _
          _ ≤ 1 := max_le (by simp) (by compute_degree!)
          _ < (X ^ 2 : Polynomial ℚ).natDegree := by simp
    have hg_eval : aeval y g = 0 := by
      simp only [g, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      have h := qnorm_char_eq p y
      rw [sq, ← map_mul (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)))]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.smul_mul_assoc, one_mul]
      exact h
    have hdiv : minpoly ℚ y ∣ g := minpoly.dvd ℚ y hg_eval
    have hmin_mon : (minpoly ℚ y).Monic := minpoly.monic hy.tower_top
    have hmin_deg_le : (minpoly ℚ y).natDegree ≤ 2 := by
      rw [← hg_deg]; exact natDegree_le_of_dvd hdiv hg_mon.ne_zero
    have hmin_deg_pos : 0 < (minpoly ℚ y).natDegree := minpoly.natDegree_pos hy.tower_top
    have hmin_deg_ne_one : (minpoly ℚ y).natDegree ≠ 1 := by
      intro hd1
      have hlin := eq_X_add_C_of_natDegree_le_one hd1.le
      have hc1 : (minpoly ℚ y).coeff 1 = 1 := by rw [← hd1]; exact hmin_mon.leadingCoeff
      rw [hc1, map_one, one_mul] at hlin
      have hev := minpoly.aeval ℚ y
      rw [hlin, map_add, aeval_X, aeval_C] at hev
      have hy_eq : y = algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) (-(minpoly ℚ y).coeff 0) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left hev
      have hre : y.re = -(minpoly ℚ y).coeff 0 := by
        have := congrArg QuaternionAlgebra.re hy_eq
        simpa [Algebra.algebraMap_eq_smul_one] using this
      exact hscal (hre ▸ hy_eq)
    have hmin_deg : (minpoly ℚ y).natDegree = 2 := by omega
    have hmin_eq : minpoly ℚ y = g :=
      eq_of_monic_of_associated hmin_mon hg_mon
        (by
          obtain ⟨q, hq⟩ := hdiv
          have hqd : q.natDegree = 0 := by
            have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hg_mon.ne_zero hq
            have := congrArg natDegree hq
            rw [natDegree_mul hmin_mon.ne_zero hqne, hmin_deg, hg_deg] at this
            omega
          rw [eq_C_of_natDegree_eq_zero hqd] at hq
          have hq1 : q.coeff 0 = 1 := by
            have := congrArg leadingCoeff hq
            rw [hg_mon.leadingCoeff, leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul,
              leadingCoeff_C] at this
            exact this.symm
          rw [hq1, map_one, mul_one] at hq
          exact hq ▸ Associated.refl _)
    -- Now g = minpoly ℚ y divides f.map (Int.castRingHom ℚ) for a monic f ∈ ℤ[X]!
    obtain ⟨f, hf_mon, hf_ev⟩ := hy
    have hg_dvd_f : g ∣ f.map (Int.castRingHom ℚ) := by
      rw [← hmin_eq]
      apply minpoly.dvd ℚ y
      change Polynomial.eval₂ (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2))) y
        (f.map (Int.castRingHom ℚ)) = 0
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2))).comp (Int.castRingHom ℚ) =
          algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2)) := by
        apply RingHom.ext; intro k; simp
      rw [hcomp]; exact hf_ev
    -- Every complex root of g is integral over ℤ; by Vieta, 2*y.re and qnorm p y are integral over ℤ!
    let gC : Polynomial ℂ := g.map (algebraMap ℚ ℂ)
    have hgC_mon : gC.Monic := hg_mon.map _
    have hgC_deg : gC.natDegree = 2 := by rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hg_deg]
    have hgC_dvd : gC ∣ f.map (Int.castRingHom ℂ) := by
      have h := Polynomial.map_dvd (algebraMap ℚ ℂ) hg_dvd_f
      rw [Polynomial.map_map] at h
      have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
        apply RingHom.ext; intro k; simp
      rwa [hc] at h
    have hsplit : gC.Splits := IsAlgClosed.splits gC
    have hprod := hsplit.eq_prod_roots_of_monic hgC_mon
    have hroots_card : gC.roots.card = 2 := by
      rw [← hsplit.natDegree_eq_card_roots, hgC_deg]
    obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hroots_card
    have hgC_eq : gC = X ^ 2 - C ((2 * y.re : ℚ) : ℂ) * X + C ((qnorm p y : ℚ) : ℂ) := by
      simp only [gC, g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, map_X, map_C]
      rfl
    have hgC_fac : gC = (X - C α) * (X - C β) := by
      rw [hprod, hroots]
      change (({α, β} : Multiset ℂ).map (fun x => X - C x)).prod = (X - C α) * (X - C β)
      simp
    have hmul : α * β = ((qnorm p y : ℚ) : ℂ) := by
      have h0 := congrArg (eval 0) (hgC_fac.symm.trans hgC_eq)
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0
      linear_combination h0
    have hsum : α + β = ((2 * y.re : ℚ) : ℂ) := by
      have h1 := congrArg (eval 1) (hgC_fac.symm.trans hgC_eq)
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h1
      linear_combination hmul - h1
    have hint_root : ∀ z : ℂ, z ∈ gC.roots → IsIntegral ℤ z := by
      intro z hz
      have hz0 : gC.eval z = 0 := (mem_roots hgC_mon.ne_zero).mp hz
      obtain ⟨q, hq⟩ := hgC_dvd
      refine ⟨f, hf_mon, ?_⟩
      have hf0 : (f.map (Int.castRingHom ℂ)).eval z = 0 := by
        rw [hq, eval_mul, hz0, zero_mul]
      rwa [Polynomial.eval_map] at hf0
    have hα : IsIntegral ℤ α := hint_root α (by rw [hroots]; simp)
    have hβ : IsIntegral ℤ β := hint_root β (by rw [hroots]; simp)
    have h_tC : IsIntegral ℤ ((2 * y.re : ℚ) : ℂ) := hsum ▸ hα.add hβ
    have h_nC : IsIntegral ℤ ((qnorm p y : ℚ) : ℂ) := hmul ▸ hα.mul hβ
    have pull : ∀ q : ℚ, IsIntegral ℤ ((q : ℚ) : ℂ) → ∃ z : ℤ, q = (z : ℚ) := by
      intro q ⟨r, hr_mon, hr_ev⟩
      apply hrat_int q ⟨r, hr_mon, ?_⟩
      apply (algebraMap ℚ ℂ).injective
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext k; simp
      rw [map_zero, Polynomial.hom_eval₂, hcomp]
      exact hr_ev
    exact ⟨pull _ h_tC, pull _ h_nC⟩

lemma isMaximal_maxOrder {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) (hp4 : p % 4 = 1) :
    ∀ O' : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)),
      IsOrder ℚ ((p : ℚ), -2) O' → maxOrder p hp4 ≤ O' → O' = maxOrder p hp4 := by
  intro O' hord hle
  apply le_antisymm _ hle
  intro x hx
  have hint : ∀ y ∈ O', IsIntegral ℤ y := by
    intro y hy
    have := hord.1
    have hiy : IsIntegral (𝓞 ℚ) (⟨y, hy⟩ : O') := Algebra.IsIntegral.isIntegral (⟨y, hy⟩ : O')
    obtain ⟨f, hf_mon, hf_ev⟩ := hiy
    let fZ : Polynomial ℤ := f.map Rat.ringOfIntegersEquiv.toRingHom
    refine ⟨fZ, hf_mon.map _, ?_⟩
    have h1 : Polynomial.eval₂ (algebraMap (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))) y f = 0 := by
      have h := congrArg O'.val.toRingHom hf_ev
      rw [map_zero, Polynomial.hom_eval₂] at h
      exact h
    change Polynomial.eval₂ (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2))) y
      (f.map Rat.ringOfIntegersEquiv.toRingHom) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap ℤ (QuaternionAt ℚ ((p : ℚ), -2))).comp
        Rat.ringOfIntegersEquiv.toRingHom =
        algebraMap (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)) := by
      apply RingHom.ext; intro r
      have hr : ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ r :=
        Rat.ringOfIntegersEquiv_apply_coe r
      rw [RingHom.comp_apply]
      have hcast : ((Rat.ringOfIntegersEquiv r : ℤ) : QuaternionAt ℚ ((p : ℚ), -2)) =
          algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) := by
        ext <;> simp [Algebra.algebraMap_eq_smul_one]
      change ((Rat.ringOfIntegersEquiv r : ℤ) : QuaternionAt ℚ ((p : ℚ), -2)) =
        algebraMap ℚ (QuaternionAt ℚ ((p : ℚ), -2)) (algebraMap (𝓞 ℚ) ℚ r)
      rw [hcast, hr]
    rw [hcomp]; exact h1
  let e1 : QuaternionAt ℚ ((p : ℚ), -2) := ⟨1 / 2, 1 / 2, 0, 0⟩
  let e2 : QuaternionAt ℚ ((p : ℚ), -2) := ⟨0, 0, 1, 0⟩
  let e3 : QuaternionAt ℚ ((p : ℚ), -2) := ⟨0, 0, 1 / 2, 1 / 2⟩
  have he1 : e1 ∈ O' := hle (show inMaxOrder p e1 from ⟨0, 1, 0, 0, by ext <;> simp [e1]⟩)
  have he2 : e2 ∈ O' := hle (show inMaxOrder p e2 from ⟨0, 0, 1, 0, by ext <;> simp [e2]⟩)
  have he3 : e3 ∈ O' := hle (show inMaxOrder p e3 from ⟨0, 0, 0, 1, by ext <;> simp [e3]⟩)
  obtain ⟨⟨T0, hT0⟩, ⟨N0, hN0⟩⟩ := integral_trace_norm_int x (hint x hx)
  obtain ⟨⟨T1, hT1⟩, _⟩ := integral_trace_norm_int (x * e1) (hint _ (O'.mul_mem hx he1))
  obtain ⟨⟨T2, hT2⟩, _⟩ := integral_trace_norm_int (x * e2) (hint _ (O'.mul_mem hx he2))
  obtain ⟨⟨T3, hT3⟩, _⟩ := integral_trace_norm_int (x * e3) (hint _ (O'.mul_mem hx he3))
  let m : ℤ := (p : ℤ) / 4
  have hpZ : (p : ℤ) = 4 * m + 1 := by omega
  have hpQ : (p : ℚ) = 4 * (m : ℚ) + 1 := by exact_mod_cast hpZ
  let c0 : ℚ := x.re - x.imI
  let c1 : ℚ := 2 * x.imI
  let c2 : ℚ := x.imJ - x.imK
  let c3 : ℚ := 2 * x.imK
  have hT0' : 2 * c0 + c1 = (T0 : ℚ) := by simp [c0, c1]; linarith
  have hT1' : c0 + (2 * (m : ℚ) + 1) * c1 = (T1 : ℚ) := by
    simp only [e1, QuaternionAlgebra.re_mul] at hT1
    simp only [c0, c1]; linear_combination hT1 - x.imI * hpQ
  have hT2' : -4 * c2 - 2 * c3 = (T2 : ℚ) := by
    simp only [e2, QuaternionAlgebra.re_mul] at hT2
    simp only [c2, c3]; linarith
  have hT3' : -2 * c2 + 4 * (m : ℚ) * c3 = (T3 : ℚ) := by
    simp only [e3, QuaternionAlgebra.re_mul] at hT3
    simp only [c2, c3]; linear_combination hT3 - 2 * x.imK * hpQ
  let u0 : ℤ := (2 * m + 1) * T0 - T1
  let u1 : ℤ := 2 * T1 - T0
  let u2 : ℤ := -2 * m * T2 - T3
  let u3 : ℤ := 2 * T3 - T2
  have hu0 : (p : ℚ) * c0 = (u0 : ℚ) := by
    simp only [u0]; push_cast; rw [hpQ]; linear_combination (2 * (m : ℚ) + 1) * hT0' - hT1'
  have hu1 : (p : ℚ) * c1 = (u1 : ℚ) := by
    simp only [u1]; push_cast; rw [hpQ]; linear_combination 2 * hT1' - hT0'
  have hu2 : 2 * (p : ℚ) * c2 = (u2 : ℚ) := by
    simp only [u2]; push_cast; rw [hpQ]; linear_combination -2 * (m : ℚ) * hT2' - hT3'
  have hu3 : 2 * (p : ℚ) * c3 = (u3 : ℚ) := by
    simp only [u3]; push_cast; rw [hpQ]; linear_combination 2 * hT3' - hT2'
  have hpQ_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnormZ : 2 * (2 * u0 + u1) ^ 2 - 2 * (p : ℤ) * u1 ^ 2 +
      (2 * u2 + u3) ^ 2 - (p : ℤ) * u3 ^ 2 = 8 * (p : ℤ) ^ 2 * N0 := by
    have hQ : ((2 * (2 * u0 + u1) ^ 2 - 2 * (p : ℤ) * u1 ^ 2 +
        (2 * u2 + u3) ^ 2 - (p : ℤ) * u3 ^ 2 : ℤ) : ℚ) = ((8 * (p : ℤ) ^ 2 * N0 : ℤ) : ℚ) := by
      push_cast
      rw [← hu0, ← hu1, ← hu2, ← hu3, ← hN0]
      simp only [qnorm, c0, c1, c2, c3]; ring
    exact_mod_cast hQ
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdvd1 : (p : ℤ) ∣ 2 * (2 * u0 + u1) ^ 2 + (2 * u2 + u3) ^ 2 :=
    ⟨2 * u1 ^ 2 + u3 ^ 2 + 8 * (p : ℤ) * N0, by linear_combination hnormZ⟩
  obtain ⟨⟨v0, hv0⟩, ⟨v2, hv2⟩⟩ := dvd_of_two_sq_add_sq hp hmod hdvd1
  have hnormZ2 : 2 * (p : ℤ) * v0 ^ 2 - 2 * u1 ^ 2 + (p : ℤ) * v2 ^ 2 - u3 ^ 2 =
      8 * (p : ℤ) * N0 := by
    have hfac : (p : ℤ) * (2 * (p : ℤ) * v0 ^ 2 - 2 * u1 ^ 2 + (p : ℤ) * v2 ^ 2 - u3 ^ 2 -
        8 * (p : ℤ) * N0) = 0 := by
      rw [hv0, hv2] at hnormZ; linear_combination hnormZ
    have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
    linarith
  have hdvd2 : (p : ℤ) ∣ 2 * u1 ^ 2 + u3 ^ 2 :=
    ⟨2 * v0 ^ 2 + v2 ^ 2 - 8 * N0, by linear_combination -hnormZ2⟩
  obtain ⟨⟨a1, ha1⟩, ⟨w3, hw3⟩⟩ := dvd_of_two_sq_add_sq hp hmod hdvd2
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr (by
        intro h
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h
        omega))
  obtain ⟨a0, ha0⟩ := hcop.dvd_of_dvd_mul_left (⟨v0 - a1, by linear_combination hv0 - ha1⟩ : (p : ℤ) ∣ 2 * u0)
  obtain ⟨w2, hw2⟩ := hcop.dvd_of_dvd_mul_left (⟨v2 - w3, by linear_combination hv2 - hw3⟩ : (p : ℤ) ∣ 2 * u2)
  have hc0 : c0 = (a0 : ℚ) := mul_left_cancel₀ hpQ_ne (by rw [hu0, ha0]; push_cast; ring)
  have hc1 : c1 = (a1 : ℚ) := mul_left_cancel₀ hpQ_ne (by rw [hu1, ha1]; push_cast; ring)
  have hc2 : c2 = (w2 : ℚ) / 2 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hpQ_ne) (by rw [hu2, hw2]; push_cast; ring)
  have hc3 : c3 = (w3 : ℚ) / 2 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hpQ_ne) (by rw [hu3, hw3]; push_cast; ring)
  have hnorm_half : w2 ^ 2 + w2 * w3 - m * w3 ^ 2 =
      2 * (N0 - (a0 ^ 2 + a0 * a1 - m * a1 ^ 2)) := by
    have hQ : ((w2 ^ 2 + w2 * w3 - m * w3 ^ 2 : ℤ) : ℚ) =
        ((2 * (N0 - (a0 ^ 2 + a0 * a1 - m * a1 ^ 2)) : ℤ) : ℚ) := by
      push_cast; rw [← hN0]
      simp only [c0, c1, c2, c3] at hc0 hc1 hc2 hc3
      have hre : x.re = (a0 : ℚ) + (a1 : ℚ) / 2 := by linarith
      have himI : x.imI = (a1 : ℚ) / 2 := by linarith
      have himJ : x.imJ = (w2 : ℚ) / 2 + (w3 : ℚ) / 4 := by linarith
      have himK : x.imK = (w3 : ℚ) / 4 := by linarith
      simp only [qnorm]; rw [hre, himI, himJ, himK, hpQ]; ring
    exact_mod_cast hQ
  have hm_odd : m % 2 = 1 := by omega
  have heven : 2 ∣ w2 ∧ 2 ∣ w3 := by
    have hmod2 : (w2 : ZMod 2) ^ 2 + (w2 : ZMod 2) * (w3 : ZMod 2) -
        (m : ZMod 2) * (w3 : ZMod 2) ^ 2 = 0 := by
      have hdvd : (2 : ℤ) ∣ w2 ^ 2 + w2 * w3 - m * w3 ^ 2 := ⟨_, hnorm_half⟩
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
    have hm2 : (m : ZMod 2) = 1 := by
      have : (m : ZMod 2) = ((m % 2 : ℤ) : ZMod 2) := by
        simpa using (ZMod.intCast_mod m 2).symm
      rw [this, hm_odd]; simp
    rw [hm2] at hmod2
    have hpair : ∀ (a b : ZMod 2), a ^ 2 + a * b - 1 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨h20, h30⟩ := hpair (w2 : ZMod 2) (w3 : ZMod 2) hmod2
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd w2 2).mp h20,
           (ZMod.intCast_zmod_eq_zero_iff_dvd w3 2).mp h30⟩
  obtain ⟨⟨a2, rfl⟩, ⟨a3, rfl⟩⟩ := heven
  show inMaxOrder p x
  refine ⟨a0, a1, a2, a3, ?_⟩
  ext
  · simp only [c0, c1] at hc0 hc1; linarith
  · simp only [c1] at hc1; linarith
  · simp only [c2, c3] at hc2 hc3; push_cast at hc2 hc3; linarith
  · simp only [c3] at hc3; push_cast at hc3; linarith

/-! Torsion-freeness of `projectiveNormOne` -/

lemma no_int_sol_trace0 {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∀ n : ℕ, ∀ y z w d : ℤ,
      d.natAbs = n → 0 < d →
      2 * z ^ 2 - d ^ 2 = (p : ℤ) * (y ^ 2 + 2 * w ^ 2) → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y z w d hn hd heq
    have h1 : (p : ℤ) ∣ 2 * z ^ 2 - d ^ 2 := ⟨y ^ 2 + 2 * w ^ 2, heq⟩
    obtain ⟨⟨z', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_two_sq_sub_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : (p : ℤ) * (2 * z' ^ 2 - d' ^ 2) = y ^ 2 + 2 * w ^ 2 := by
      have hfac : (p : ℤ) * ((p : ℤ) * (2 * z' ^ 2 - d' ^ 2) - (y ^ 2 + 2 * w ^ 2)) = 0 := by
        linear_combination heq
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have h2 : (p : ℤ) ∣ y ^ 2 + 2 * w ^ 2 := ⟨2 * z' ^ 2 - d' ^ 2, heq1.symm⟩
    obtain ⟨⟨y', rfl⟩, ⟨w', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : 2 * z' ^ 2 - d' ^ 2 = (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) := by
      have hfac : (p : ℤ) * ((2 * z' ^ 2 - d' ^ 2) - (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2)) = 0 := by
        linear_combination heq1
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have hd' : 0 < d' := by
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      nlinarith
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'.ne'
      nlinarith
    exact ih _ hlt y' z' w' d' rfl hd' heq2

lemma no_int_sol_trace1 {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∀ n : ℕ, ∀ y z w d : ℤ,
      d.natAbs = n → 0 < d →
      2 * z ^ 2 - 3 * d ^ 2 = (p : ℤ) * (y ^ 2 + 2 * w ^ 2) → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y z w d hn hd heq
    have h1 : (p : ℤ) ∣ 2 * z ^ 2 - 3 * d ^ 2 := ⟨y ^ 2 + 2 * w ^ 2, heq⟩
    obtain ⟨⟨z', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_two_sq_sub_three_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : (p : ℤ) * (2 * z' ^ 2 - 3 * d' ^ 2) = y ^ 2 + 2 * w ^ 2 := by
      have hfac : (p : ℤ) * ((p : ℤ) * (2 * z' ^ 2 - 3 * d' ^ 2) - (y ^ 2 + 2 * w ^ 2)) = 0 := by
        linear_combination heq
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have h2 : (p : ℤ) ∣ y ^ 2 + 2 * w ^ 2 := ⟨2 * z' ^ 2 - 3 * d' ^ 2, heq1.symm⟩
    obtain ⟨⟨y', rfl⟩, ⟨w', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : 2 * z' ^ 2 - 3 * d' ^ 2 = (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) := by
      have hfac : (p : ℤ) * ((2 * z' ^ 2 - 3 * d' ^ 2) - (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2)) = 0 := by
        linear_combination heq1
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have hd' : 0 < d' := by
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      nlinarith
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'.ne'
      nlinarith
    exact ih _ hlt y' z' w' d' rfl hd' heq2

lemma torsion_free_proj {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (hpos : 0 < p) (hp4 : p % 4 = 1)
    (x : projectiveNormOne ℚ (splitEquiv p hpos) (maxOrder p hp4))
    (hne : x ≠ 1) : ¬ IsOfFinOrder x := by
  intro hfin
  obtain ⟨k, hkpos, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨u, ⟨⟨q_sub, hu⟩, hdet⟩, hxmk⟩ := x.2
  let q : QuaternionAt ℚ ((p : ℚ), -2) := q_sub.val.1
  have hqmem : inMaxOrder p q := q_sub.val.2
  have hu_mat : (u : RealMatrix) = splitMat p q := by
    have h1 := congrArg Units.val hu.symm
    simpa [splitEquiv, splitFwd, splitAlgHomQ, Algebra.TensorProduct.lift_tmul,
      Algebra.ofId_apply] using h1
  have hdet_one : (u : RealMatrix).det = 1 := by
    have h1 : Matrix.GeneralLinearGroup.det u = 1 := hdet
    exact congrArg Units.val h1
  have hqnorm : qnorm p q = 1 := by
    have h1 : (splitMat p q).det = 1 := by rw [← hu_mat]; exact hdet_one
    rw [det_splitMat] at h1
    exact_mod_cast h1
  have hqk_cent : (u ^ k) ∈ Subgroup.center RealMatrixˣ := by
    rw [← QuotientGroup.eq_one_iff]
    have h1 : QuotientGroup.mk' (Subgroup.center RealMatrixˣ) (u ^ k) =
        (QuotientGroup.mk' (Subgroup.center RealMatrixˣ) u) ^ k := map_pow _ _ _
    change QuotientGroup.mk' (Subgroup.center RealMatrixˣ) (u ^ k) = 1
    rw [h1, hxmk]
    exact congrArg Subtype.val hxk
  have hu_ne_cent : u ∉ Subgroup.center RealMatrixˣ := by
    intro hc
    apply hne
    apply Subtype.ext
    change x.1 = 1
    rw [← hxmk, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff u).mpr hc
  have hu_pow_scalar : ∃ r : ℝ, (u ^ k : RealMatrixˣ).val = r • (1 : RealMatrix) := by
    have hcomm : ∀ v : RealMatrixˣ, (u ^ k : RealMatrixˣ) * v = v * (u ^ k : RealMatrixˣ) :=
      fun v => (Subgroup.mem_center_iff.mp hqk_cent v).symm
    let M : RealMatrix := (u ^ k : RealMatrixˣ).val
    refine ⟨M 0 0, ?_⟩
    have hE1 : !![(1 : ℝ), 1; 0, 1] * !![(1 : ℝ), -1; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hE2 : !![(1 : ℝ), -1; 0, 1] * !![(1 : ℝ), 1; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hD1 : !![(2 : ℝ), 0; 0, 1] * !![(1/2 : ℝ), 0; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hD2 : !![(1/2 : ℝ), 0; 0, 1] * !![(2 : ℝ), 0; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hcE := congrArg Units.val (hcomm ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], hE1, hE2⟩)
    have hcD := congrArg Units.val (hcomm ⟨!![2, 0; 0, 1], !![1/2, 0; 0, 1], hD1, hD2⟩)
    have h01 : M 0 1 = 0 := by
      have h := congrFun (congrFun hcD 0) 1
      change (M * !![(2 : ℝ), 0; 0, 1]) 0 1 = (!![(2 : ℝ), 0; 0, 1] * M) 0 1 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h; linarith
    have h10 : M 1 0 = 0 := by
      have h := congrFun (congrFun hcD 1) 0
      change (M * !![(2 : ℝ), 0; 0, 1]) 1 0 = (!![(2 : ℝ), 0; 0, 1] * M) 1 0 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h; linarith
    have h11 : M 1 1 = M 0 0 := by
      have h := congrFun (congrFun hcE 0) 1
      change (M * !![(1 : ℝ), 1; 0, 1]) 0 1 = (!![(1 : ℝ), 1; 0, 1] * M) 0 1 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h01] at h; linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, h01, h10, h11]
  obtain ⟨r, hr⟩ := hu_pow_scalar
  have hr2 : r ^ 2 = 1 := by
    have hd : (u ^ k : RealMatrixˣ).val.det = 1 := by
      rw [Units.val_pow_eq_pow_val, Matrix.det_pow, hdet_one, one_pow]
    rw [hr, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
    exact hd
  have hq2k : q ^ (2 * k) = 1 := by
    have hmat : splitMat p (q ^ (2 * k)) = 1 := by
      have h1 : (u ^ k : RealMatrixˣ).val ^ 2 = 1 := by
        rw [hr, smul_pow, one_pow, hr2, one_smul]
      rw [← h1]
      have hm : splitMat p (q ^ (2 * k)) = (splitMat p q) ^ (2 * k) :=
        map_pow (splitAlgHomQ p) q (2 * k)
      rw [hm, ← hu_mat, Units.val_pow_eq_pow_val, mul_comm 2 k, pow_mul]
    have hinj_mat : Function.Injective (splitMat p) := by
      intro a b hab
      have h1 : (1 : ℝ) ⊗ₜ[ℚ] a = (1 : ℝ) ⊗ₜ[ℚ] b := (splitEquiv p hpos).injective (by
        simpa [splitEquiv, splitFwd, splitAlgHomQ, Algebra.TensorProduct.lift_tmul,
          Algebra.ofId_apply] using hab)
      have h2 := congrArg (fun z : ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2) =>
        splitInv p (splitFwd p z)) h1
      -- Easier: check coordinates directly using splitMat!
      have hs_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
      have h00 := congrFun (congrFun hab 0) 0
      have h11 := congrFun (congrFun hab 1) 1
      have h01 := congrFun (congrFun hab 0) 1
      have h10 := congrFun (congrFun hab 1) 0
      simp only [splitMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h11 h01 h10
      ext
      · exact_mod_cast (by linarith : (a.re : ℝ) = (b.re : ℝ))
      · exact_mod_cast (mul_right_cancel₀ hs_ne (by linarith : (a.imI : ℝ) * Real.sqrt p = (b.imI : ℝ) * Real.sqrt p))
      · exact_mod_cast (by linarith : (a.imJ : ℝ) = (b.imJ : ℝ))
      · exact_mod_cast (mul_right_cancel₀ hs_ne (by linarith : (a.imK : ℝ) * Real.sqrt p = (b.imK : ℝ) * Real.sqrt p))
    exact hinj_mat (by rw [hmat, splitMat_one])
  have hq_ne_pm1 : q ≠ 1 ∧ q ≠ -1 := by
    constructor
    · intro hq1; apply hu_ne_cent
      have h1 : (u : RealMatrix) = 1 := by rw [hu_mat, hq1, splitMat_one]
      rw [Subgroup.mem_center_iff]; intro v; ext i j
      simp [h1]
    · intro hqm1; apply hu_ne_cent
      have h1 : (u : RealMatrix) = -1 := by
        rw [hu_mat, hqm1]
        ext i j; fin_cases i <;> fin_cases j <;> simp [splitMat]
      rw [Subgroup.mem_center_iff]; intro v; ext i j
      simp [h1]
  obtain ⟨c0, c1, c2, c3, hq_form⟩ := show inMaxOrder p q from hqmem
  let t : ℤ := 2 * c0 + c1
  have ht_eq : 2 * q.re = (t : ℚ) := by
    have hqre : q.re = (c0 : ℚ) + (c1 : ℚ) / 2 := congrArg QuaternionAlgebra.re hq_form
    rw [hqre]; simp only [t]; push_cast; ring
  have hdisc_neg : t ^ 2 < 4 := by
    by_contra hge; push Not at hge
    have hcases : t = 2 ∨ t = -2 ∨ 3 ≤ t ∨ t ≤ -3 := by
      by_cases h1 : 0 ≤ t
      · have h2 : 2 ≤ t := by nlinarith
        omega
      · have h2 : t ≤ -2 := by nlinarith
        omega
    rcases hcases with ht2 | htm2 | ht3 | htm3
    · have hsq : (q - 1) * (q - 1) = 0 := by
        have hch := qnorm_char_eq p q
        rw [hqnorm, ht_eq, ht2] at hch
        have h0 : q * q - (2 : ℚ) • q + (1 : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) = 0 := by
          simpa using hch
        have he : (q - 1) * (q - 1) = q * q - (2 : ℚ) • q + (1 : ℚ) • 1 := by
          ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
        rw [he, h0]
      rcases mul_eq_zero_imp hp hmod _ _ hsq with h | h <;> exact hq_ne_pm1.1 (sub_eq_zero.mp h)
    · have hsq : (q + 1) * (q + 1) = 0 := by
        have hch := qnorm_char_eq p q
        rw [hqnorm, ht_eq, htm2] at hch
        have h0 : q * q - (-2 : ℚ) • q + (1 : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) = 0 := by
          simpa using hch
        have he : (q + 1) * (q + 1) = q * q - (-2 : ℚ) • q + (1 : ℚ) • 1 := by
          ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
        rw [he, h0]
      rcases mul_eq_zero_imp hp hmod _ _ hsq with h | h <;>
        exact hq_ne_pm1.2 (eq_neg_of_add_eq_zero_left h)
    · have hch : q * q = (t : ℚ) • q - 1 := by
        have h := qnorm_char_eq p q
        rw [hqnorm, ht_eq] at h
        have h' : q * q - (t : ℚ) • q + 1 = 0 := by simpa using h
        exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h']; abel))
      have hcheb : ∀ m : ℕ, 1 ≤ m → ∃ a b : ℤ,
          q ^ m = (a : ℚ) • q - (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) ∧ b < a ∧ 0 ≤ b := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨1, 0, by simp, by omega, by omega⟩
          · obtain ⟨a, b, hqm, hba, hb0⟩ := ih (by omega)
            refine ⟨t * a - b, a, ?_, by nlinarith, by omega⟩
            rw [pow_succ, hqm, sub_mul, Algebra.smul_mul_assoc, hch, Algebra.smul_mul_assoc, one_mul]
            ext <;> simp <;> ring
      obtain ⟨a, b, hqm, hba, hb0⟩ := hcheb (2 * k) (by omega)
      rw [hq2k] at hqm
      have ha_pos : 0 < a := by omega
      have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hq_rat : q = ((b + 1 : ℤ) / (a : ℚ)) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) := by
        have h1 : (a : ℚ) • q = ((b + 1 : ℤ) : ℚ) • 1 := by
          have := congrArg (fun z => z + (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2))) hqm
          rw [sub_add_cancel] at this
          rw [← this]; push_cast; rw [add_smul, one_smul, add_comm]
        have h2 := congrArg (fun z => (a : ℚ)⁻¹ • z) h1
        simpa [smul_smul, inv_mul_cancel₀ ha_ne, div_eq_inv_mul] using h2
      have himI : q.imI = 0 := by rw [hq_rat]; simp
      have himJ : q.imJ = 0 := by rw [hq_rat]; simp
      have himK : q.imK = 0 := by rw [hq_rat]; simp
      have hre1 : q.re ^ 2 = 1 := by simpa [qnorm, himI, himJ, himK] using hqnorm
      rcases sq_eq_one_iff.mp hre1 with hr1 | hr1
      · exact hq_ne_pm1.1 (by ext <;> simp [hr1, himI, himJ, himK])
      · exact hq_ne_pm1.2 (by ext <;> simp [hr1, himI, himJ, himK])
    · let q' := -q
      have hq'norm : qnorm p q' = 1 := by simp [q', qnorm]; exact hqnorm
      have ht'_eq : 2 * q'.re = ((-t : ℤ) : ℚ) := by simp [q']; linarith
      have hch : q' * q' = ((-t : ℤ) : ℚ) • q' - 1 := by
        have h := qnorm_char_eq p q'
        rw [hq'norm, ht'_eq] at h
        have h' : q' * q' - ((-t : ℤ) : ℚ) • q' + 1 = 0 := by simpa using h
        exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h']; abel))
      have hcheb : ∀ m : ℕ, 1 ≤ m → ∃ a b : ℤ,
          q' ^ m = (a : ℚ) • q' - (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) ∧ b < a ∧ 0 ≤ b := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨1, 0, by simp, by omega, by omega⟩
          · obtain ⟨a, b, hqm, hba, hb0⟩ := ih (by omega)
            refine ⟨(-t) * a - b, a, ?_, by nlinarith, by omega⟩
            rw [pow_succ, hqm, sub_mul, Algebra.smul_mul_assoc, hch, Algebra.smul_mul_assoc, one_mul]
            ext <;> simp <;> ring
      obtain ⟨a, b, hqm, hba, hb0⟩ := hcheb (2 * k) (by omega)
      have hq'2k : q' ^ (2 * k) = 1 := by simp [q', Even.neg_pow (even_two_mul k), hq2k]
      rw [hq'2k] at hqm
      have ha_pos : 0 < a := by omega
      have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hq_rat : q' = ((b + 1 : ℤ) / (a : ℚ)) • (1 : QuaternionAt ℚ ((p : ℚ), -2)) := by
        have h1 : (a : ℚ) • q' = ((b + 1 : ℤ) : ℚ) • 1 := by
          have := congrArg (fun z => z + (b : ℚ) • (1 : QuaternionAt ℚ ((p : ℚ), -2))) hqm
          rw [sub_add_cancel] at this
          rw [← this]; push_cast; rw [add_smul, one_smul, add_comm]
        have h2 := congrArg (fun z => (a : ℚ)⁻¹ • z) h1
        simpa [smul_smul, inv_mul_cancel₀ ha_ne, div_eq_inv_mul] using h2
      have himI : q'.imI = 0 := by rw [hq_rat]; simp
      have himJ : q'.imJ = 0 := by rw [hq_rat]; simp
      have himK : q'.imK = 0 := by rw [hq_rat]; simp
      have hre1 : q'.re ^ 2 = 1 := by simpa [qnorm, himI, himJ, himK] using hq'norm
      rcases sq_eq_one_iff.mp hre1 with hr1 | hr1
      · exact hq_ne_pm1.2 (by ext <;> simp [q'] at hr1 himI himJ himK ⊢ <;> linarith)
      · exact hq_ne_pm1.1 (by ext <;> simp [q'] at hr1 himI himJ himK ⊢ <;> linarith)
  have ht_cases : t = 0 ∨ t = 1 ∨ t = -1 := by
    have hlo : -2 < t := by nlinarith
    have hhi : t < 2 := by nlinarith
    omega
  let D : ℕ := q.imI.den * q.imJ.den * q.imK.den
  have hDpos : (0 : ℤ) < D := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos q.imI.pos q.imJ.pos) q.imK.pos
  let Y : ℤ := q.imI.num * (q.imJ.den * q.imK.den : ℕ)
  let Z : ℤ := q.imJ.num * (q.imI.den * q.imK.den : ℕ)
  let W : ℤ := q.imK.num * (q.imI.den * q.imJ.den : ℕ)
  have hY : (Y : ℚ) = (D : ℚ) * q.imI := by
    have := rat_mul_den_eq q.imI (q.imJ.den * q.imK.den); simpa [Y, D, mul_assoc] using this
  have hZ : (Z : ℚ) = (D : ℚ) * q.imJ := by
    have := rat_mul_den_eq q.imJ (q.imI.den * q.imK.den)
    simpa [Z, D, mul_assoc, mul_left_comm, mul_comm] using this
  have hW : (W : ℚ) = (D : ℚ) * q.imK := by
    have := rat_mul_den_eq q.imK (q.imI.den * q.imJ.den)
    simpa [W, D, mul_assoc, mul_left_comm, mul_comm] using this
  rcases ht_cases with ht0 | ht1 | htm1
  · have hre : q.re = 0 := by rw [ht0] at ht_eq; norm_num at ht_eq; linarith
    have heq : 2 * Z ^ 2 - (D : ℤ) ^ 2 = (p : ℤ) * (Y ^ 2 + 2 * W ^ 2) := by
      have hQ : ((2 * Z ^ 2 - (D : ℤ) ^ 2 : ℤ) : ℚ) = (((p : ℤ) * (Y ^ 2 + 2 * W ^ 2) : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => (D : ℚ) ^ 2 * a) hqnorm
        rw [qnorm, hre] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_trace0 hp hmod _ Y Z W D rfl hDpos heq
  · have hre : q.re = 1 / 2 := by rw [ht1] at ht_eq; norm_num at ht_eq; linarith
    have heq : 2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 = (p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) := by
      have hQ : ((2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 : ℤ) : ℚ) =
          (((p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => 4 * (D : ℚ) ^ 2 * a) hqnorm
        rw [qnorm, hre] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_trace1 hp hmod _ (2 * Y) (2 * Z) (2 * W) D rfl hDpos heq
  · have hre : q.re = -1 / 2 := by rw [htm1] at ht_eq; norm_num at ht_eq; linarith
    have heq : 2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 = (p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) := by
      have hQ : ((2 * (2 * Z) ^ 2 - 3 * (D : ℤ) ^ 2 : ℤ) : ℚ) =
          (((p : ℤ) * ((2 * Y) ^ 2 + 2 * (2 * W) ^ 2) : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => 4 * (D : ℚ) ^ 2 * a) hqnorm
        rw [qnorm, hre] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_trace1 hp hmod _ (2 * Y) (2 * Z) (2 * W) D rfl hDpos heq

/-! Pairwise non-isomorphic Dirichlet sequence -/

lemma no_int_sol_sqrt_q {p q : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (hq : q ≡ 1 [MOD p]) :
    ∀ n : ℕ, ∀ y z w d : ℤ,
      d.natAbs = n → 0 < d →
      (p : ℤ) * (y ^ 2 + 2 * w ^ 2) = 2 * z ^ 2 + (q : ℤ) * d ^ 2 → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y z w d hn hd heq
    have hq_mod : (p : ℤ) ∣ (q : ℤ) - 1 := by
      have h1 : q % p = 1 := by
        have hp1 : 1 < p := by omega
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp1] using hq
      have hdiv : (q : ℤ) = (p : ℤ) * ((q / p : ℕ) : ℤ) + 1 := by
        have hn : q = p * (q / p) + 1 := by rw [← h1]; exact (Nat.div_add_mod q p).symm
        exact_mod_cast hn
      exact ⟨((q / p : ℕ) : ℤ), by linarith⟩
    have h1 : (p : ℤ) ∣ 2 * z ^ 2 + d ^ 2 := by
      obtain ⟨k, hk⟩ := hq_mod
      refine ⟨y ^ 2 + 2 * w ^ 2 - k * d ^ 2, ?_⟩
      linear_combination -heq - d ^ 2 * hk
    obtain ⟨⟨z', rfl⟩, ⟨d', rfl⟩⟩ := dvd_of_two_sq_add_sq hp hmod h1
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq1 : y ^ 2 + 2 * w ^ 2 = (p : ℤ) * (2 * z' ^ 2 + (q : ℤ) * d' ^ 2) := by
      have hfac : (p : ℤ) * ((y ^ 2 + 2 * w ^ 2) - (p : ℤ) * (2 * z' ^ 2 + (q : ℤ) * d' ^ 2)) = 0 := by
        linear_combination heq
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have h2 : (p : ℤ) ∣ y ^ 2 + 2 * w ^ 2 := ⟨2 * z' ^ 2 + (q : ℤ) * d' ^ 2, heq1⟩
    obtain ⟨⟨y', rfl⟩, ⟨w', rfl⟩⟩ := dvd_of_sq_add_two_sq hp hmod h2
    have heq2 : (p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) = 2 * z' ^ 2 + (q : ℤ) * d' ^ 2 := by
      have hfac : (p : ℤ) * ((p : ℤ) * (y' ^ 2 + 2 * w' ^ 2) - (2 * z' ^ 2 + (q : ℤ) * d' ^ 2)) = 0 := by
        linear_combination heq1
      have h0 := (mul_eq_zero.mp hfac).resolve_left hp_ne
      linarith
    have hd' : 0 < d' := by
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      nlinarith
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'.ne'
      nlinarith
    exact ih _ hlt y' z' w' d' rfl hd' heq2

lemma noniso_of_mod_one {p q : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (hq : q.Prime) (hqp : q ≡ 1 [MOD p]) :
    ¬ Nonempty (QuaternionAt ℚ ((p : ℚ), -2) ≃+* QuaternionAt ℚ ((q : ℚ), -2)) := by
  rintro ⟨φ⟩
  let x : QuaternionAt ℚ ((p : ℚ), -2) := φ.symm ⟨0, 1, 0, 0⟩
  have hx2 : x * x = (q : QuaternionAt ℚ ((p : ℚ), -2)) := by
    have hi : (⟨0, 1, 0, 0⟩ : QuaternionAt ℚ ((q : ℚ), -2)) * ⟨0, 1, 0, 0⟩ =
        (q : QuaternionAt ℚ ((q : ℚ), -2)) := by
      ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_natCast,
        QuaternionAlgebra.imI_natCast, QuaternionAlgebra.imJ_natCast,
        QuaternionAlgebra.imK_natCast] <;> ring
    rw [show x * x = φ.symm (⟨0, 1, 0, 0⟩ * ⟨0, 1, 0, 0⟩) from (map_mul φ.symm _ _).symm, hi]
    exact map_natCast φ.symm q
  have hre : x.re ^ 2 + (p : ℚ) * x.imI ^ 2 - 2 * x.imJ ^ 2 + 2 * (p : ℚ) * x.imK ^ 2 = (q : ℚ) := by
    have h := congrArg QuaternionAlgebra.re hx2
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_natCast] at h; linarith
  have hI : 2 * x.re * x.imI = 0 := by
    have h := congrArg QuaternionAlgebra.imI hx2
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_natCast] at h; linarith
  have hJ : 2 * x.re * x.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hx2
    simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_natCast] at h; linarith
  have hK : 2 * x.re * x.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imK hx2
    simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_natCast] at h; linarith
  by_cases hr : x.re = 0
  · let D : ℕ := x.imI.den * x.imJ.den * x.imK.den
    have hDpos : (0 : ℤ) < D := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos x.imI.pos x.imJ.pos) x.imK.pos
    let Y : ℤ := x.imI.num * (x.imJ.den * x.imK.den : ℕ)
    let Z : ℤ := x.imJ.num * (x.imI.den * x.imK.den : ℕ)
    let W : ℤ := x.imK.num * (x.imI.den * x.imJ.den : ℕ)
    have hY : (Y : ℚ) = (D : ℚ) * x.imI := by
      have h := rat_mul_den_eq x.imI (x.imJ.den * x.imK.den)
      simp only [Y, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h ⊢
      linear_combination h
    have hZ : (Z : ℚ) = (D : ℚ) * x.imJ := by
      have h := rat_mul_den_eq x.imJ (x.imI.den * x.imK.den)
      simp only [Z, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h ⊢
      linear_combination h
    have hW : (W : ℚ) = (D : ℚ) * x.imK := by
      have h := rat_mul_den_eq x.imK (x.imI.den * x.imJ.den)
      simp only [W, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h ⊢
      linear_combination h
    have heq : (p : ℤ) * (Y ^ 2 + 2 * W ^ 2) = 2 * Z ^ 2 + (q : ℤ) * (D : ℤ) ^ 2 := by
      have hQ : (((p : ℤ) * (Y ^ 2 + 2 * W ^ 2) : ℤ) : ℚ) =
          ((2 * Z ^ 2 + (q : ℤ) * (D : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast; rw [hY, hZ, hW]
        have hmul := congrArg (fun a => (D : ℚ) ^ 2 * a) hre
        rw [hr] at hmul
        linear_combination hmul
      exact_mod_cast hQ
    exact no_int_sol_sqrt_q hp hmod hqp _ Y Z W D rfl hDpos heq
  · have h2r : 2 * x.re ≠ 0 := mul_ne_zero (by norm_num) hr
    have hi0 : x.imI = 0 := (mul_eq_zero.mp hI).resolve_left h2r
    have hj0 : x.imJ = 0 := (mul_eq_zero.mp hJ).resolve_left h2r
    have hk0 : x.imK = 0 := (mul_eq_zero.mp hK).resolve_left h2r
    have hsq : x.re ^ 2 = (q : ℚ) := by simpa [hi0, hj0, hk0] using hre
    have hnat : (x.re.num.natAbs) ^ 2 = q * (x.re.den) ^ 2 := by
      have hQ : (x.re.num : ℚ) ^ 2 = (q : ℚ) * (x.re.den : ℚ) ^ 2 := by
        have h1 : (x.re.num : ℚ) = (x.re.den : ℚ) * x.re := by
          simpa using rat_mul_den_eq x.re 1
        rw [h1]; linear_combination (x.re.den : ℚ) ^ 2 * hsq
      have hZ : x.re.num ^ 2 = (q : ℤ) * (x.re.den : ℤ) ^ 2 := by exact_mod_cast hQ
      have hN := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hN
    obtain ⟨m, hm⟩ := hq.dvd_of_dvd_pow ⟨x.re.den ^ 2, hnat⟩
    have hred : x.re.den ^ 2 = q * m ^ 2 := by
      rw [hm] at hnat
      have : q * (x.re.den ^ 2) = q * (q * m ^ 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    have hdm : q ∣ x.re.den := hq.dvd_of_dvd_pow ⟨m ^ 2, hred⟩
    have hgcd : q ∣ Nat.gcd x.re.num.natAbs x.re.den := Nat.dvd_gcd ⟨m, hm⟩ hdm
    rw [x.re.reduced] at hgcd
    exact hq.not_dvd_one hgcd

lemma crt_list (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q % 24 = 13) :
    ∃ a : ℕ, a ≡ 13 [MOD 24] ∧ ∀ q ∈ L, a ≡ 1 [MOD q] := by
  induction L with
  | nil => exact ⟨13, rfl, by simp⟩
  | cons q qs ih =>
    obtain ⟨hq, hqmod⟩ := hL q (by simp)
    obtain ⟨a, ha24, haqs⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem q hr))
    let M : ℕ := 24 * qs.prod
    have hcop_q_24 : Nat.Coprime q 24 := by
      have hc2 : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hc3 : Nat.Coprime q 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
      exact (hc2.pow_right 3).mul_right hc3
    by_cases hmem : q ∈ qs
    · refine ⟨a, ha24, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrs
      · exact haqs r hmem
      · exact haqs r hrs
    · have hcop_q_prod : Nat.Coprime q qs.prod := by
        rw [Nat.coprime_list_prod_right_iff]
        intro r hr
        obtain ⟨hrp, _⟩ := hL r (List.mem_cons_of_mem q hr)
        exact (Nat.coprime_primes hq hrp).mpr (fun heq => hmem (heq ▸ hr))
      have hcop : Nat.Coprime M q := (hcop_q_24.mul_right hcop_q_prod).symm
      let crt := Nat.chineseRemainder hcop a 1
      refine ⟨crt.val, crt.property.1.of_dvd ⟨qs.prod, rfl⟩ |>.trans ha24, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrs
      · exact crt.property.2
      · have hdvd : r ∣ M := (List.dvd_prod hrs).trans ⟨24, by simp [M, mul_comm]⟩
        exact (crt.property.1.of_dvd hdvd).trans (haqs r hrs)

lemma exists_next_prime (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q % 24 = 13) :
    ∃ r : ℕ, r.Prime ∧ r % 24 = 13 ∧ ∀ q ∈ L, r ≡ 1 [MOD q] := by
  obtain ⟨a, ha24, haqs⟩ := crt_list L hL
  let M : ℕ := 24 * L.prod
  have hM : M ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact List.prod_ne_zero (fun h0 => by obtain ⟨hp, _⟩ := hL 0 h0; exact hp.ne_zero rfl)
  have hcop : Nat.Coprime a M := by
    apply Nat.Coprime.mul_right
    · have h13 : a % 24 = 13 := by simpa [Nat.ModEq] using ha24
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h13]
      decide
    · rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      have hq13 := (hL q hq).2
      have h1 : a % q = 1 := by
        have hq1 := Nat.mod_eq_of_lt (show 1 < q by omega)
        have h := haqs q hq
        rw [Nat.ModEq, hq1] at h; exact h
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h1]
      simp
  obtain ⟨r, _, hrp, hrmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hM hcop
  refine ⟨r, hrp, ?_, ?_⟩
  · exact (hrmod.of_dvd ⟨L.prod, rfl⟩).trans ha24
  · intro q hq
    exact (hrmod.of_dvd ((List.dvd_prod hq).trans ⟨24, by simp [M, mul_comm]⟩)).trans (haqs q hq)

lemma exists_inf_noniso_seq :
    ∃ p : ℕ → ℕ, (∀ n, (p n).Prime ∧ p n % 24 = 13) ∧
      ∀ i j, i ≠ j →
        ¬ Nonempty (QuaternionAt ℚ ((p i : ℚ), -2) ≃+* QuaternionAt ℚ ((p j : ℚ), -2)) := by
  let step : (L : List ℕ) → List ℕ := fun L =>
    if hL : ∀ q ∈ L, q.Prime ∧ q % 24 = 13 then
      L ++ [Classical.choose (exists_next_prime L hL)]
    else L
  let seq : ℕ → List ℕ := fun n => Nat.rec [] (fun _ L => step L) n
  have hinv : ∀ n : ℕ, (seq n).length = n ∧
      (∀ q ∈ seq n, q.Prime ∧ q % 24 = 13) ∧
      (seq n).Pairwise (fun a b => b ≡ 1 [MOD a]) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, by simp [seq], List.Pairwise.nil⟩
    | succ n ih =>
      obtain ⟨hlen, hprime, hpw⟩ := ih
      change (step (seq n)).length = n + 1 ∧
        (∀ q ∈ step (seq n), q.Prime ∧ q % 24 = 13) ∧
        (step (seq n)).Pairwise (fun a b => b ≡ 1 [MOD a])
      simp only [step, dif_pos hprime]
      set r := Classical.choose (exists_next_prime (seq n) hprime)
      obtain ⟨hrp, hrmod, hrcrt⟩ := Classical.choose_spec (exists_next_prime (seq n) hprime)
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hL | hr
        · exact hprime q hL
        · simp at hr; exact hr ▸ ⟨hrp, hrmod⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp at hb; exact hb ▸ hrcrt a ha
  have hpref : ∀ m n : ℕ, m ≤ n → (seq m).IsPrefix (seq n) := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; exact List.prefix_rfl
    | succ n ih =>
      by_cases heq : m = n + 1
      · subst heq; exact List.prefix_rfl
      · refine (ih (by omega)).trans ?_
        obtain ⟨_, hprime, _⟩ := hinv n
        change (seq n).IsPrefix (step (seq n))
        simp only [step, dif_pos hprime]
        exact List.prefix_append _ _
  let p : ℕ → ℕ := fun n => (seq (n + 1)).get ⟨n, by rw [(hinv (n + 1)).1]; omega⟩
  have hget : ∀ i m : ℕ, (him : i < m) →
      (seq m).get ⟨i, by rw [(hinv m).1]; exact him⟩ = p i := by
    intro i m him
    have hp_pref := hpref (i + 1) m (by omega)
    obtain ⟨t, ht⟩ := hp_pref
    change (seq m).get ⟨i, _⟩ = (seq (i + 1)).get ⟨i, _⟩
    simp only [List.get_eq_getElem]
    have : (seq m)[i]'(by rw [(hinv m).1]; exact him) =
        (seq (i + 1) ++ t)[i]'(by rw [ht, (hinv m).1]; exact him) := by
      congr 1; exact ht.symm
    rw [this, List.getElem_append_left (by rw [(hinv (i + 1)).1]; omega)]
  have hp_prime : ∀ n, (p n).Prime ∧ p n % 24 = 13 := by
    intro n
    exact (hinv (n + 1)).2.1 (p n) (List.get_mem _ _)
  have hp_mod : ∀ i j, i < j → p j ≡ 1 [MOD p i] := by
    intro i j hij
    have hpw := (hinv (j + 1)).2.2
    rw [List.pairwise_iff_get] at hpw
    have hres := hpw ⟨i, by rw [(hinv (j + 1)).1]; omega⟩
                     ⟨j, by rw [(hinv (j + 1)).1]; omega⟩
                     (by show i < j; exact hij)
    rw [hget i (j + 1) (by omega)] at hres
    exact hres
  refine ⟨p, hp_prime, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact noniso_of_mod_one (hp_prime i).1 (hp_prime i).2 (hp_prime j).1 (hp_mod i j hlt)
  · rintro ⟨φ⟩
    exact noniso_of_mod_one (hp_prime j).1 (hp_prime j).2 (hp_prime i).1 (hp_mod j i hgt) ⟨φ.symm⟩

end OMA.P_mo_442186_c2_R1_H1

theorem OMA.solution : OMA.R_mo_442186_c2_R1.H1 := by
  refine ⟨?_, OMA.P_mo_442186_c2_R1_H1.exists_inf_noniso_seq⟩
  intro p hp hmod
  have hpos : 0 < p := hp.pos
  have hp4 : p % 4 = 1 := by omega
  refine ⟨Nat.cast_ne_zero.mpr hp.ne_zero, by norm_num,
    OMA.P_mo_442186_c2_R1_H1.mul_eq_zero_imp hp hmod,
    fun w => by ext q; simp,
    OMA.P_mo_442186_c2_R1_H1.splitEquiv p hpos,
    OMA.P_mo_442186_c2_R1_H1.maxOrder p hp4,
    fun q => by
      simp [OMA.P_mo_442186_c2_R1_H1.splitEquiv, OMA.P_mo_442186_c2_R1_H1.splitFwd,
        OMA.P_mo_442186_c2_R1_H1.splitAlgHomQ, OMA.P_mo_442186_c2_R1_H1.splitMat,
        Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply],
    fun _ => Iff.rfl,
    OMA.P_mo_442186_c2_R1_H1.isOrder_maxOrder p hp4,
    OMA.P_mo_442186_c2_R1_H1.isMaximal_maxOrder hp hmod hp4,
    OMA.P_mo_442186_c2_R1_H1.torsion_free_proj hp hmod hpos hp4⟩
