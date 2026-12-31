import OMAStatements.S_oeis_a392208
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A392208 (Paul D. Hanna, equations 1 and 2)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/28921 (@Volkopat)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/250998 (@keeperxy)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a392208.lean
-- We use the same initial differentiation. The auxiliary inverse U
-- closes the system under differentiation and gives a two-index recurrence.

namespace DerivativeCycle
open PowerSeries Function
noncomputable section
abbrev S := PowerSeries ℚ

private theorem system (A : S) (zero : constantCoeff A=0)
    (eq : derivative ℚ A = subst (A*(derivative ℚ A)^3) (exp ℚ)) :
    ∃ B U : S, derivative ℚ A = B ∧ constantCoeff B=1 ∧ constantCoeff U=1 ∧
      derivative ℚ B=B^5*U ∧ derivative ℚ U=3*B^4*U^3 := by
  let B := derivative ℚ A
  let V := 1-3*A*B^3
  let U := V⁻¹
  have z : constantCoeff (A*B^3)=0 := by simp [zero]
  have hs := HasSubst.of_constantCoeff_zero' z
  have hV : constantCoeff V=1 := by simp [V,zero]
  have inv : (1-3*A*B^3)*U=1 := PowerSeries.mul_inv_cancel _ (by rw [hV]; decide)
  have cB : constantCoeff B=1 := by
    rw [show B = subst (A*B^3) (exp ℚ) from eq]
    have h := PowerSeries.constantCoeff_subst hs (exp ℚ)
    change constantCoeff (subst (A*B^3) (exp ℚ)) = _ at h
    rw [h,finsum_eq_single _ 0]
    · simp
    · intro n hn
      change coeff n (exp ℚ) • constantCoeff ((A*B^3)^n) = 0
      rw [map_pow,z,zero_pow hn,smul_zero]
  have dB : derivative ℚ B=B^5*U := by
    have d := congrArg (derivative ℚ) eq
    rw [derivative_subst hs,derivative_exp,← eq] at d
    change derivative ℚ B=B*derivative ℚ (A*B^3) at d
    have dT : derivative ℚ (A*B^3) = B^4 + 3*A*B^2*derivative ℚ B := by
      simp only [B, Derivation.leibniz, derivative_pow, smul_eq_mul]
      ring
    rw [dT] at d
    linear_combination U*d - derivative ℚ B * inv
  refine ⟨B,U,rfl,cB,by rw [show U = V⁻¹ from rfl,constantCoeff_inv,hV,inv_one],dB,?_⟩
  have d3 : derivative ℚ (3:S) = 0 := by rw [← map_ofNat (C (R:=ℚ)),derivative_C]
  have dV : derivative ℚ V= -(3*B^4+9*A*B^7*U) := by
    unfold V
    rw [map_sub,derivative_one,Derivation.leibniz,Derivation.leibniz,derivative_pow,d3,dB]
    simp only [smul_eq_mul]
    dsimp only [B]
    norm_num
    ring
  change derivative ℚ V⁻¹ = _
  rw [derivative_inv',dV]
  change -U^2 * _ = _
  linear_combination -3*B^4*U^2*inv

def jet : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n+1, i, j => i*jet n (i+4) (j+1) + 3*j*jet n (i+4) (j+2)

private lemma iterSum (k m n : ℕ) (x y : S) :
    (derivative ℚ)^[k] (m • x + n • y) =
    m • (derivative ℚ)^[k] x + n • (derivative ℚ)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih,map_add,map_nsmul,map_nsmul,
      iterate_succ_apply',iterate_succ_apply']

theorem coefficient (a : ℕ → ℤ) (A : S)
    (ha : A = mk (fun n => (a n:ℚ) / (n.factorial:ℚ))) (z : a 0=0)
    (h : derivative ℚ A = subst (A*(derivative ℚ A)^3) (exp ℚ)) (n : ℕ) :
    a (n+1) = jet n 1 0 := by
  obtain ⟨B,U,db,b,u,db',du⟩ := system A (by simp [ha,z]) h
  have shift (i j : ℕ) :
      derivative ℚ (B^i*U^j) =
      i • (B^(i+4)*U^(j+1)) + (3*j) • (B^(i+4)*U^(j+2)) := by
    rw [Derivation.leibniz,derivative_pow,derivative_pow,db',du]
    cases i <;> cases j <;>
      simp only [smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_zero,Nat.cast_succ,pow_succ] <;> ring
  have trace (k i j : ℕ) :
      constantCoeff ((derivative ℚ)^[k] (B^i * U^j)) = (jet k i j : ℚ) := by
    induction k generalizing i j with
    | zero => simp [b,u,jet]
    | succ k ih =>
      rw [iterate_succ_apply,shift,iterSum,map_add,map_nsmul,map_nsmul,ih,ih,jet]
      simp [nsmul_eq_mul]
  have t := trace n 1 0
  rw [pow_one,pow_zero,mul_one,← db,← iterate_succ_apply,
    constantCoeff_iterate_derivative,ha,coeff_mk] at t
  have r : (a (n+1):ℚ) = (jet n 1 0:ℚ) := by
    rwa [mul_div_cancel₀ _ (by positivity)] at t
  exact_mod_cast r

private lemma reduce (n i j u v : ℕ) (hi : i ≡ u [MOD 8]) (hj : j ≡ v [MOD 8]) :
    jet n i j ≡ jet n u v [MOD 8] := by
  induction n generalizing i j u v with
  | zero => rfl
  | succ n ih =>
    rw [jet,jet]
    exact (hi.mul (ih _ _ _ _ (hi.add_right 4) (hj.add_right 1))).add
      ((hj.mul_left 3).mul (ih _ _ _ _ (hi.add_right 4) (hj.add_right 2)))

private theorem cycle (n i j : ℕ) (h : i%4=1) :
    jet (n+12) i j ≡ jet n i j [MOD 8] := by
  have seed : ∀ u v : Fin 8, u.val%4=1 → jet 12 u.val v.val % 8 = 1 := by
    decide +kernel
  induction n generalizing i j with
  | zero =>
    have e := reduce 12 i j (i%8) (j%8) (by simp [Nat.ModEq]) (by simp [Nat.ModEq])
    exact e.trans (seed ⟨i%8,by omega⟩ ⟨j%8,by omega⟩ (by dsimp; omega))
  | succ n ih =>
    rw [Nat.succ_add,jet,jet]
    exact ((ih _ _ (by omega)).mul_left i).add ((ih _ _ (by omega)).mul_left (3*j))

theorem period (n : ℕ) : jet n 1 0 % 8 = jet (n%12) 1 0 % 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n<12
    · rw [Nat.mod_eq_of_lt lt]
    obtain ⟨k,rfl⟩ : ∃ k, n=k+12 := ⟨n-12,by omega⟩
    exact (cycle k 1 0 rfl).trans ((ih k (by omega)).trans (by rw [Nat.add_mod_right]))

theorem optimal :
    IsLeast {p : ℕ | 0<p ∧ ∀ n, jet (n+p) 1 0 % 8 = jet n 1 0 % 8} 12 := by
  refine ⟨⟨by decide,fun n => cycle n 1 0 rfl⟩,?_⟩
  intro p hp
  by_contra! l
  have q : ∀ j : Fin 12, 0<j.val → ∃ k : Fin 12,
      jet ((k.val+j.val)%12) 1 0 % 8 ≠ jet k.val 1 0 % 8 := by decide +kernel
  obtain ⟨k,hk⟩ := q ⟨p,l⟩ hp.1
  exact hk ((period (k.val+p)).symm.trans (hp.2 k.val))

end
end DerivativeCycle

open DerivativeCycle in
theorem OMA.solution : type_of% @OMA.S_oeis_a392208.main := by
  intro a A h z e n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rw [coefficient a A h z e,Int.even_coe_nat,Nat.even_iff]
  have r := period k
  have t : ∀ i : Fin 12, jet i.val 1 0 % 8 % 2 = 0 ↔ 3 ∣ i.val+1 := by decide +kernel
  have b := t ⟨k%12,by omega⟩
  dsimp only at b
  rw [←r,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] at b
  exact b.trans (by omega)
