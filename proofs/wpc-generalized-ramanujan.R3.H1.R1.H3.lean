import OMAReductions.R_wpc_generalized_ramanujan_R3_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open OMA.S_wpc_generalized_ramanujan
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace LocalHecke

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : HeightOneSpectrum (𝓞 K)}

def eval (v : HeightOneSpectrum (𝓞 K)) : Adeles K →+* v.adicCompletion K where
  toFun a := a.2 v
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem one (v : HeightOneSpectrum (𝓞 K)) :
    localMatrix v (1 : GLA K n) = 1 := (eval v).mapMatrix.map_one

theorem product (h : GLA K n) :
    localMatrix v h⁻¹ * localMatrix v h = 1 := by
  change (eval v).mapMatrix h.inv * (eval v).mapMatrix h.val = 1
  rw [← map_mul,h.inv_val,map_one]

theorem adj_integral (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (integ : ∀ i j, Valued.v (A i j) ≤ 1) (i j : Fin n) :
    Valued.v (A.adjugate i j) ≤ 1 := by
  let R := v.adicCompletionIntegers K
  let B : Matrix (Fin n) (Fin n) R := fun p q => ⟨A p q,integ p q⟩
  have e : B.adjugate.map R.subtype = A.adjugate := R.subtype.map_adjugate B
  rw [← e]
  exact (B.adjugate i j).property

theorem compact {h : GLA K n} (hh : IsInHeckeDoubleCosetAt v 0 h) :
    IsInMaximalCompactAt v h := by
  obtain ⟨supp,integ,_,det⟩ := hh
  refine ⟨supp,integ,?_⟩
  have unit : Valued.v (localMatrix v h).det = 1 := by simpa using det
  have e : (localMatrix v h).det • localMatrix v h⁻¹ = (localMatrix v h).adjugate := by
    calc
      _ = localMatrix v h⁻¹ * ((localMatrix v h).det • (1 : Matrix (Fin n) (Fin n) _)) := by
        rw [Matrix.mul_smul,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_adjugate,← Matrix.mul_assoc,product,Matrix.one_mul]
  intro i j
  change Valued.v (localMatrix v h⁻¹ i j) ≤ 1
  have aux := adj_integral (v := v) _ integ i j
  rw [← e,Matrix.smul_apply,smul_eq_mul,map_mul,unit,one_mul] at aux
  exact aux

theorem zero_reps (v : HeightOneSpectrum (𝓞 K)) :
    IsHeckeCosetReps v 0 ({1} : Finset (GLA K n)) := by
  constructor
  · intro h hh
    rw [Finset.mem_singleton] at hh
    subst h
    refine ⟨⟨?_,fun w _ => one w⟩,?_,?_,?_⟩
    · intro i j
      change ((1 : Matrix (Fin n) (Fin n) (Adeles K)) i j).1 = _
      by_cases he : i = j <;> simp [Matrix.one_apply,he] <;> rfl
    · intro i j
      rw [one,Matrix.one_apply]
      split <;> simp
    · intro i j
      rw [inv_one,one,Matrix.one_apply]
      split <;> simp
      rw [← WithZero.exp_zero,WithZero.exp_le_exp]
      norm_num
    · rw [one,Matrix.det_one,map_one]
      simp
  · intro h hh
    refine ⟨1,⟨Finset.mem_singleton_self _,?_⟩,fun r hr => Finset.mem_singleton.mp hr.1⟩
    simpa using compact hh

theorem constant {φ : GLA K n → ℂ} {c : ℕ → ℂ} (nz : ∃ g, φ g ≠ 0)
    (e : IsSphericalHeckeEigenformAt φ v c) : c 0 = 1 := by
  obtain ⟨g,hg⟩ := nz
  have r := e.2 0 (Nat.zero_le _) _ (zero_reps v) g
  exact mul_right_cancel₀ hg (by simpa using r.symm)

end LocalHecke
end
-- The inverse Vieta step follows the method of constantterm/gln, commit
-- 9924a353b78b2920c20fdf585ae0e302d6206451, Classicality.EsymmOfSumsAndRoots.exists_roots.
open Polynomial
namespace LocalHecke

theorem inverse_vieta (n : ℕ) (b : ℕ → ℂ) (b0 : b 0 = 1) :
    ∃ a : Multiset ℂ, a.card = n ∧ ∀ j ≤ n, a.esymm j = b j := by
  let d (i : Fin n) := (-1 : ℂ) ^ (n - i.val) * b (n - i.val)
  let Q := ∑ i : Fin n, C (d i) * X ^ i.val
  let P := X ^ n + Q
  have low : degree Q < n := degree_sum_fin_lt d
  have deg : natDegree P = n := by
    rw [show P = X ^ n + Q from rfl, natDegree_add_eq_left_of_degree_lt
      (by rwa [degree_X_pow]), natDegree_X_pow]
  have mon : P.Monic := monic_X_pow_add low
  have sp := IsAlgClosed.splits P
  refine ⟨P.roots, (splits_iff_card_roots.mp sp).trans deg, fun j hj => ?_⟩
  by_cases z : j = 0
  · simp [z,b0,Multiset.esymm]
  let t : Fin n := ⟨n-j,by omega⟩
  have he : P.coeff t = d t := by
    simp only [P,Q,coeff_add,coeff_X_pow,if_neg t.isLt.ne,zero_add,finsetSum_coeff,
      coeff_C_mul_X_pow]
    simp [← Fin.ext_iff]
  have rel := coeff_eq_esymm_roots_of_splits sp (k := t) (by rw [deg]; exact t.isLt.le)
  rw [he,mon.leadingCoeff,deg,one_mul] at rel
  have eq : n - t.val = j := Nat.sub_sub_self hj
  simp only [d,eq] at rel
  exact mul_left_cancel₀ (by simp : (-1 : ℂ)^j ≠ 0) rel.symm

theorem realize (n q : ℕ) (pos : 0 < q) (c : ℕ → ℂ) (h0 : c 0 = 1) :
    ∃ a : Multiset ℂ, a.card = n ∧ ∀ j ≤ n, c j =
      (Real.sqrt q : ℂ) ^ (j * (n - j)) * a.esymm j := by
  have r : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast pos)).ne'
  obtain ⟨a,ha,p⟩ := inverse_vieta n
    (fun j => c j / (Real.sqrt q : ℂ) ^ (j * (n - j))) (by simp [h0])
  exact ⟨a,ha,fun j hj => by rw [p j hj,mul_div_cancel₀ _ (pow_ne_zero _ r)]⟩

end LocalHecke

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R3_H1_R1.H3 := by
  intro K _ _ n φ nz v c e
  have hq := (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos
  exact LocalHecke.realize n _ hq c (LocalHecke.constant nz e)
