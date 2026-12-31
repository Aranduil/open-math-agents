import OMAStatements.S_oeis_a127276
import Mathlib

/-!
# Barry's endpoint-modified central-binomial Hankel determinants

Source: Paul Barry, OEIS A127275/A127276. R. J. Mathar proposed the
closed form and generating function. Credit: @connoranderson.
https://oeis.org/A127275
https://oeis.org/A127276

The shifted monic Chebyshev basis diagonalizes the central-binomial moment
functional. Here a double application of Pascal’s identity evaluates the
mixed moments directly. The two corrections at 0 and 4 have rank one each. Factoring
out the diagonal matrix reduces the remaining determinant to a 2 × 2 one.

The original Chebyshev and Jacobi-operator arguments were
adapted from the proof of MO442285 and the CiglerElevenPolynomials and
CiglerElevenMoments modules of The Omega Institute's TrureTuring project,
Apache License 2.0, revision c6adc5ebc6592e960b8eae4d9ac97ef3b07509d7.
https://github.com/The-Omega-Institute/trureturing/tree/c6adc5ebc6592e960b8eae4d9ac97ef3b07509d7/D5/S3/Combinatorics
-/
namespace OMA.S_oeis_a127276
noncomputable section
open Polynomial Matrix

def W (j : ℤ) : ℚ[X] := (Chebyshev.C ℚ j).comp (X-2)
def G (j : ℕ) : ℚ[X] := if j=0 then 1 else W j

theorem W_next (n : ℕ) : W ((n+2:ℕ):ℤ)=(X-2)*W ((n+1:ℕ):ℤ)-W (n:ℤ) := by
  simp only [W,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Chebyshev.C_add_two,sub_comp,mul_comp,X_comp]
theorem W_mul (i j : ℤ) : W i * W j = W (i+j) + W (i-j) := by
  rw [W,W,←mul_comp,Chebyshev.C_mul_C,add_comp]
  rfl
theorem G_deg (j : ℕ) : (G j).IsMonicOfDegree j := by
  have hl : (X-2 : ℚ[X]).IsMonicOfDegree 1 := by
    rw [← Polynomial.C_ofNat (R:=ℚ) (n:=2)]
    exact ⟨natDegree_X_sub_C _,monic_X_sub_C _⟩
  induction j using Nat.twoStepInduction with
  | zero => simp [G]
  | one => simpa [G,W,Chebyshev.C_one] using hl
  | more n a b =>
    rw [G,if_neg (by omega),W_next,mul_comm]
    simp only [G,Nat.succ_ne_zero,↓reduceIte] at b
    apply (b.mul hl).sub
    cases n with
    | zero => simp [W,Chebyshev.C_zero]
    | succ n =>
      simp only [G,Nat.succ_ne_zero,↓reduceIte] at a
      rw [a.natDegree_eq]; omega

theorem G_eval0 (i : ℕ) : (G i).eval 0 = (if i=0 then 1 else 2)*(-1)^i := by
  cases i with
  | zero => simp [G]
  | succ i =>
    have hh : ((i:ℤ)+1).natAbs=i+1 := by omega
    simp [G,W,Chebyshev.C_eval_neg_two,hh]
theorem G_eval4 (i : ℕ) : (G i).eval 4 = if i=0 then 1 else 2 := by
  cases i with
  | zero => simp [G]
  | succ i => simp [G,W,show (4:ℚ)-2=2 by norm_num,Chebyshev.C_eval_two]
end
end OMA.S_oeis_a127276

namespace OMA.S_oeis_a127276
noncomputable section
open Polynomial

theorem moments : ∃ L : ℚ[X] →ₗ[ℚ] ℚ,
    (∀ n : ℕ, L (X^n) = Nat.centralBinom n) ∧
    ∀ i j : ℕ, L (G i * G j) = if i=j then (if i=0 then 1 else 2) else 0 := by
  let L : ℚ[X] →ₗ[ℚ] ℚ := (basisMonomials ℚ).constr ℚ fun i => (Nat.centralBinom i : ℚ)
  have lx (i : ℕ) : L (X^i) = Nat.centralBinom i := by
    simpa [L,monomial_one_right_eq_X_pow] using
      (basisMonomials ℚ).constr_basis ℚ (fun j => (Nat.centralBinom j:ℚ)) i
  let A (t k : ℕ) : ℚ := ((2*t).choose (t+k) : ℚ)
  have twoPascal (a b : ℕ) : ((a+2).choose (b+2):ℚ) =
      a.choose b + 2*(a.choose (b+1):ℚ) + a.choose (b+2) := by
    rw [show a+2=(a+1)+1 by omega,show b+2=(b+1)+1 by omega,Nat.choose_succ_succ',
      Nat.choose_succ_succ',Nat.choose_succ_succ'];push_cast;ring
  have mix (n t : ℕ) : L (X^t*W (n:ℤ)) = 2*A t n := by
    induction n using Nat.twoStepInduction generalizing t with
    | zero =>
      rw [show W (0:ℕ)=2 by simp [W,Chebyshev.C_zero],mul_two,map_add,lx]
      simp [A,Nat.centralBinom,two_mul]
    | one =>
      have hs := Nat.choose_symm (n:=2*t+1) (k:=t+1) (by omega)
      rw [show 2*t+1-(t+1)=t by omega] at hs
      rw [show W (1:ℕ)=X-2 by simp [W,Chebyshev.C_one],mul_sub,← pow_succ,
        mul_two,map_sub,map_add,lx,lx]
      simp only [A,Nat.centralBinom,Nat.mul_succ,Nat.choose_succ_succ',hs]
      push_cast
      ring
    | more n g h =>
      rw [W_next,mul_sub,show X^t*((X-2)*W ((n+1:ℕ):ℤ)) =
          X^(t+1)*W ((n+1:ℕ):ℤ)-(X^t*W ((n+1:ℕ):ℤ)+X^t*W ((n+1:ℕ):ℤ)) by ring]
      rw [map_sub,map_sub,map_add,g,h,h]
      simp only [A,Nat.mul_succ]
      rw [show t+1+(n+1)=t+n+2 by omega,twoPascal]
      simp only [Nat.add_assoc]
      ring
  have natValue (j : ℕ) : L (W (j:ℤ)) = if j=0 then 2 else 0 := by
    have h := mix j 0
    cases j <;> simp [A] at h ⊢ <;> exact h
  have value (j : ℤ) : L (W j) = if j=0 then 2 else 0 := by
    have eq : Chebyshev.C ℚ |j| = Chebyshev.C ℚ j := by
      rcases le_total 0 j with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,Chebyshev.C_neg]
    simpa [W,eq] using natValue j.natAbs
  refine ⟨L,lx,?_⟩
  · intro i j
    have hg (t : ℕ) : G t = if t=0 then 1 else W (t:ℤ) := rfl
    have hone : L 1=1 := by simpa using lx 0
    cases i <;> cases j <;> simp [hg,hone,W_mul,map_add,value,sub_eq_zero] <;> omega
end
end OMA.S_oeis_a127276

namespace OMA.S_oeis_a127276
open Matrix Finset
noncomputable section

def weight (i : ℕ) : ℚ := if i=0 then 1 else 2

private theorem weights (n : ℕ) :
    (∑ i : Fin (n+1),weight i.val) = 2*n+1 ∧
    (∑ i : Fin (n+1),weight i.val*(-1)^i.val) = (-1)^n ∧
    (∏ i : Fin (n+1),weight i.val) = 2^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc,Fin.prod_univ_castSucc,Fin.val_castSucc,
      Fin.val_last,ih,show weight (n+1) = 2 by simp [weight],pow_succ,Nat.cast_succ]
    exact ⟨by ring,by ring,trivial⟩

def gram (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := Matrix.of fun i j =>
  (if i=j then weight i.val else 0) +
  (weight i.val*(-1)^i.val*(weight j.val*(-1)^j.val) - weight i.val*weight j.val)/4

theorem determinant_gram (n : ℕ) : (gram n).det = 2^n*(1-(n:ℚ)*(n+1)/4) := by
  classical
  let u : Matrix (Fin (n+1)) (Fin 2) ℚ := Matrix.of fun i j => if j=0 then (-1)^i.val else 1
  let v : Matrix (Fin 2) (Fin (n+1)) ℚ := Matrix.of fun j i =>
    if j=0 then weight i.val*(-1)^i.val/4 else -weight i.val/4
  let D := Matrix.diagonal fun i : Fin (n+1) => weight i.val
  have he : gram n = D*(1+u*v) := by
    ext i j
    rw [show D=Matrix.diagonal (fun i : Fin (n+1) => weight i.val) from rfl,diagonal_mul]
    simp only [Matrix.add_apply,one_apply,mul_apply,Fin.sum_univ_two,u,v,of_apply,
      gram,(by decide : (1:Fin 2)≠0),if_false,one_mul]
    split_ifs <;> ring
  have sq (k : ℕ) : (-1:ℚ)^k * (-1)^k = 1 := by rw [←mul_pow];norm_num
  have sw (k : ℕ) : weight k*(-1)^k*(-1)^k = weight k := by
    rw [mul_assoc,sq,mul_one]
  rw [he,det_mul,Matrix.det_one_add_mul_comm,det_fin_two,
    show D.det=2^n from (Matrix.det_diagonal).trans (weights n).2.2]
  norm_num [mul_apply,u,v,one_apply,div_mul_eq_mul_div,neg_mul,sw,← Finset.sum_div,
    Finset.sum_neg_distrib,weights]
  linear_combination 1/16 * sq n
end
end OMA.S_oeis_a127276

namespace OMA.S_oeis_a127276
open Polynomial Matrix
noncomputable section

theorem det_orthogonal_basis (F : ℚ[X] →ₗ[ℚ] ℚ) (N : ℕ) :
    (Matrix.of fun i j : Fin N => F (X^(i.val+j.val))).det =
    (Matrix.of fun i j : Fin N => F (G i.val*G j.val)).det := by
  classical
  let A := Matrix.of fun i j : Fin N => (G j.val).coeff i.val
  let H := Matrix.of fun i j : Fin N => F (X^(i.val+j.val))
  have ha : A.det=1 := det_matrixOfPolynomials (fun i : Fin N => G i.val)
    (fun i => (G_deg i.val).natDegree_eq) (fun i => (G_deg i.val).monic)
  have expand (i : Fin N) : G i.val = ∑ k : Fin N, (G i.val).coeff k.val • X^k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (G i.val).coeff a • (X : ℚ[X])^a)]
    simpa only [smul_eq_C_mul] using (G i.val).as_sum_range_C_mul_X_pow' (by rw [(G_deg _).natDegree_eq]; exact i.isLt)
  have change (w : ℚ[X]) (i : Fin N) :
      F (w*G i.val) = ∑ k : Fin N, F (w*X^k.val)*(G i.val).coeff k.val := by
    conv_lhs => rw [expand i,Finset.mul_sum]
    simp only [mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have haH (i j : Fin N) : (A.transpose*H) i j=F (G i.val*X^j.val) := by
    rw [mul_comm (G _),change,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    change (G i.val).coeff k.val * F (X^(k.val+j.val))=_
    rw [←pow_add,mul_comm (G i.val |>.coeff k.val),Nat.add_comm]
  have eq : A.transpose*H*A = Matrix.of fun i j : Fin N => F (G i.val*G j.val) := by
    ext i j
    rw [mul_apply,of_apply,change]
    simp_rw [haH]
    rfl
  change H.det = _
  rw [←eq,det_mul,det_mul,det_transpose,ha,one_mul,mul_one]
end
end OMA.S_oeis_a127276

namespace OMA.S_oeis_a127276
noncomputable section
open PowerSeries

private theorem stepZero (c : ℚ) (p : PowerSeries ℚ) :
    coeff 0 ((1-C c*X)*p) = coeff 0 p := by simp [sub_mul,mul_assoc]
private theorem stepSucc (c : ℚ) (p : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) ((1-C c*X)*p) = coeff (n+1) p-c*coeff n p := by simp [sub_mul,mul_assoc]

theorem closed_generating (f : ℕ→ℚ) (h : ∀ n, f n = 2^n*(1-(n:ℚ)*(n+1)/4)) :
    (1-2*X)^3 * PowerSeries.mk f = (1-4*X)*(1-X) := by
  let p := PowerSeries.mk f
  let l (c : ℚ) : PowerSeries ℚ := 1-C c*X
  have hl : (1-2*X)^3 * p = l 2 * (l 2 * (l 2 * p)) := by simp [l,pow_succ,mul_assoc,map_ofNat]
  have hr : (1-4*X)*(1-X) = l 4 * (l 1 * (1:PowerSeries ℚ)) := by simp [l,map_ofNat]
  change _ * p = _
  rw [hl,hr]
  ext (_|_|_|n) <;> norm_num [l,p,stepZero,stepSucc,coeff_one,coeff_X,h,pow_succ]
  ring_nf
  rw [if_neg (by omega)]
end
end OMA.S_oeis_a127276

namespace OMA.S_oeis_a127276
open Polynomial Matrix
noncomputable section

theorem hankel_formula (n : ℕ) : hankel n = 2^n*(1-(n:ℚ)*(n+1)/4) := by
  obtain ⟨L,hX,hG⟩ := moments
  let F : ℚ[X] →ₗ[ℚ] ℚ := L + (1/4:ℚ) • leval 0 - (1/4:ℚ) • leval 4
  have mon (t : ℕ) : F (X^t) = term t := by
    simp [F,term,hX,leval_apply,smul_eq_mul]
    ring
  have gv (i j : Fin (n+1)) : F (G i.val*G j.val) = gram n i j := by
    simp only [F,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      leval_apply,eval_mul,hG,G_eval0,G_eval4,gram,of_apply,weight,smul_eq_mul,Fin.val_inj]
    ring
  calc
    hankel n = (Matrix.of fun i j : Fin (n+1) => F (X^(i.val+j.val))).det := by simp [hankel,mon]
    _ = (Matrix.of fun i j : Fin (n+1) => F (G i.val*G j.val)).det := det_orthogonal_basis F _
    _ = (gram n).det := by congr 1; ext i j; exact gv i j
    _ = _ := determinant_gram n
end
end OMA.S_oeis_a127276

theorem OMA.solution : type_of% @OMA.S_oeis_a127276.main :=
  ⟨OMA.S_oeis_a127276.hankel_formula,
   OMA.S_oeis_a127276.closed_generating _ OMA.S_oeis_a127276.hankel_formula⟩
