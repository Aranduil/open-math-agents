import OMAStatements.S_oeis_a331474

/-!
# OEIS A331474

Use the alternating Jacobi recurrence of the original proof. Prepending a
zero to the moments gives a second functional whose values, together with
the constant terms, determine the Hankel determinant by a two-row expansion.

Source of the original Lean proof: the-omega-institute/trureturing, files
D5/S3/Constants/Moments/A331474HankelBridge.lean and
D5/S3/Constants/Moments/A331474HankelGeneratingFunction.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). This version replaces the continuants
and adjugate calculation with column series and a bordered determinant, and
proves the recurrence for the even and odd terms together.
-/

namespace OMA.S_oeis_a331474
noncomputable section

open Matrix Finset
def d (n : ℕ) : ℤ := if n%2=0 then 4 else 0

section
open PowerSeries

def c := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries
def F := derivative ℤ c

lemma F_coeff (n : ℕ) : coeff n F = ((2*n+2).choose n : ℤ) := by
  have e : (n+2)*catalan (n+1) = (2*n+2).choose (n+1) := by
    simpa [Nat.centralBinom,Nat.mul_succ] using succ_mul_catalan_eq_centralBinom (n+1)
  have h : (n+1)*catalan (n+1) = (2*n+2).choose n := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<n+2)
    rw [mul_comm (n+1),← mul_assoc,e,Nat.choose_succ_right_eq,show 2*n+2-n=n+2 by omega,mul_comm]
  simpa [F,c,coeff_derivative,coeff_map,catalanSeries_coeff,mul_comm]
    using congrArg (Nat.cast : ℕ → ℤ) h

def R (n : ℕ) := if n%2=0 then F else (1-4*X)*F

-- The two tails of the Jacobi fraction are obtained by differentiating
-- the Catalan equation.  Their product supplies the normalized columns.
lemma frac (n : ℕ) :
    R n * (1-C (d n)*X+X^2*R (n+1)) = 1 := by
  have hc : c^2*X+1 = c := by
    simpa [c] using congrArg (PowerSeries.map (Nat.castRingHom ℤ))
      catalanSeries_sq_mul_X_add_one
  have h : (1-2*X*c)*F = c^2 := by
    have h := congrArg (derivative ℤ) hc
    simp only [map_add,(derivative ℤ).leibniz,derivative_one,derivative_X,derivative_pow,
      smul_eq_mul, Nat.cast_ofNat, show 2-1=1 by rfl,pow_one] at h
    unfold F
    linear_combination -h
  have u : (1-4*X)*F*(1+X^2*F)=1 := by
    rw [show 1-4*X=(1-2*X*c)^2 by linear_combination -4*X*hc,
      sq,mul_assoc _ (1-2*X*c),h]
    have z : c-X*c^2=1 := by linear_combination -hc
    calc
      _ = (c-X*c^2)^2 := by linear_combination X^2*c^2*h
      _ = 1 := by rw [z,one_pow]
  unfold d R
  split_ifs <;> first | omega | simp only [map_ofNat,map_zero]; linear_combination u

def J (n : ℕ) := (X : ℤ⟦X⟧)^n * (C ((-1:ℤ)^n) * ∏ i ∈ range (n+1), R i)

lemma J_lead (i j : ℕ) (h : i≤j) : coeff i (J j) = if i=j then (-1)^j else 0 := by
  have hr (k) : constantCoeff (R k) = 1 := by
    simpa using congrArg constantCoeff (frac k)
  rw [J,coeff_X_pow_mul']
  rcases h.eq_or_lt with rfl|hlt
  · simp [map_prod,hr]
  simp [hlt.not_ge,hlt.ne]

lemma J0 : J 0 = F := by simp [J,R]
lemma Js (n) : J (n+1) = -(X * (R (n+1)*J n)) := by
  rw [J,J,prod_range_succ,pow_succ,pow_succ,map_mul,map_neg,map_one]; ring

lemma J1 : X*J 1 = F-C 4*(X*F)-1 := by
  rw [Js,J0]
  have h := frac 0
  rw [show R 0=F by rfl,show d 0=4 by rfl] at h
  linear_combination -h

lemma Jrec (n) : X*J (n+2) = J (n+1)-C (d (n+1))*(X*J (n+1))+X*J n := by
  rw [Js (n+1),Js n]
  linear_combination X*J n*frac (n+1)

end

open Polynomial

-- Prepend a zero to the given moments. Multiplication by X+1 cancels
-- the alternating partial sum, so B has generating function F.
def z : ℕ → ℤ
  | 0 => 0
  | n+1 => b n

def T : ℤ[X] →ₗ[ℤ] ℤ := (basisMonomials ℤ).constr ℤ z
def B := T.comp (LinearMap.mulLeft ℤ (X+1))

@[simp] lemma tx (i : ℕ) : T (X^i) = z i := by
  simpa [T,monomial_one_right_eq_X_pow] using (basisMonomials ℤ).constr_basis ℤ z i

lemma bx (i : ℕ) : B (X^i) = z (i+1)+z i := by
  rw [B,LinearMap.comp_apply,LinearMap.mulLeft_apply,add_mul,one_mul,← pow_succ',map_add,tx,tx]

lemma bm (i : ℕ) : B (X^i) = PowerSeries.coeff i F := by
  rw [bx,F_coeff]
  cases i with
  | zero => simp [z,b]
  | succ n =>
    rw [z,z,b,b,sum_range_succ]
    have h : ∑ j ∈ range (n+1), (-1:ℤ)^(n+1-j)*((2*j+2).choose j : ℤ) =
        -∑ j ∈ range (n+1), (-1:ℤ)^(n-j)*((2*j+2).choose j : ℤ) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [show n+1-j=n-j+1 by have := mem_range.mp hj; omega,pow_succ]
      ring
    rw [h,Nat.sub_self,pow_zero,one_mul]
    ring

def P : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X-C 4
  | n+2 => P (n+1)*X - (d (n+1) • P (n+1)-P n)

lemma monicP (j) : (P j).IsMonicOfDegree j := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨natDegree_one,monic_one⟩
  | one => exact ⟨natDegree_X_sub_C _,monic_X_sub_C _⟩
  | more n h g =>
    rw [P]
    apply (g.mul (isMonicOfDegree_X _)).sub
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    exact max_lt (lt_of_le_of_lt (natDegree_smul_le _ _) (by rw [g.natDegree_eq]; omega))
      (by rw [h.natDegree_eq]; omega)

lemma column (i j : ℕ) : B (X^i * P j) = PowerSeries.coeff i (J j) := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => rw [P,mul_one,bm,J0]
  | one =>
    have h := congrArg (PowerSeries.coeff (i+1)) J1
    simp only [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one,Nat.succ_ne_zero, ↓reduceIte,sub_zero] at h
    rw [P,mul_sub,← pow_succ,mul_comm _ (C _),← smul_eq_C_mul,map_sub,map_smul,
      smul_eq_mul,bm,bm,h]
  | more n a e =>
    have h := congrArg (PowerSeries.coeff (i+1)) (Jrec n)
    simp only [map_add,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul] at h
    rw [P,mul_sub,mul_sub,mul_smul_comm,mul_comm (P (n+1)),← mul_assoc,← pow_succ,
      map_sub,map_sub,map_smul,smul_eq_mul,e,e,a,h]
    ring

open Matrix Finset

def Δ (n : ℕ) := ∏ i : Fin n, (-1:ℤ)^i.val

-- Two Laplace expansions in the last columns leave the signed triangular block.
lemma border (n : ℕ) (M : Matrix (Fin (n+2)) (Fin (n+2)) ℤ)
    (h : ∀ (i : Fin n) (j : Fin (n+2)), i.val ≤ j.val →
      M i.succ.succ j = if i.val=j.val then (-1)^i.val else 0) :
    M.det = Δ n * (M 0 (Fin.last n).castSucc * M (0 : Fin (n+1)).succ (Fin.last _)
      - M 0 (Fin.last _) * M (0 : Fin (n+1)).succ (Fin.last n).castSucc) := by
  let Z := Matrix.of fun i j : Fin n => M i.succ.succ j.castSucc.castSucc
  have hz : Z.det = Δ n := by
    have hl : Z.IsLowerTriangular := by
      intro i j hij
      change M _ _ = _
      rw [h i j.castSucc.castSucc (le_of_lt hij),Fin.val_castSucc,Fin.val_castSucc,if_neg (ne_of_lt (show i.val<j.val from hij))]
    rw [det_of_isLowerTriangular _ hl]
    exact prod_congr rfl fun i _ => (h i i.castSucc.castSucc le_rfl).trans (if_pos rfl)
  have co (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
      (ha : ∀ (i : Fin n) j, A i.succ j = M i.succ.succ j.castSucc) :
      A.det = (-1)^n * A 0 (Fin.last n) * Δ n := by
    have hc : A.submatrix Fin.succ Fin.castSucc = Z := by ext i j; exact ha i _
    rw [det_succ_column A (Fin.last n),Fin.sum_univ_succ, Fin.succAbove_last,
      Fin.succAbove_zero,hc,hz,Fin.val_zero,Fin.val_last,zero_add]
    rw [sum_eq_zero,add_zero]
    intro i _
    have hi : i.val < n := i.isLt
    rw [ha,h i (Fin.last n).castSucc hi.le,Fin.val_castSucc,Fin.val_last,if_neg hi.ne,mul_zero,zero_mul]
  rw [det_succ_column M (Fin.last _),Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.succAbove_last,co _ (by intros; simp),co _ (by intros; simp)]
  have hr (i : Fin n) : M i.succ.succ (Fin.last _) = 0 := by
    rw [h _ _ (by simp; omega),if_neg (by simp; omega)]
  simp only [hr,mul_zero,zero_mul,sum_const_zero,add_zero,submatrix_apply,
    Fin.zero_succAbove,Fin.succ_succAbove_zero, Fin.val_succ,Fin.val_last,
    Fin.val_zero,zero_add,pow_add,pow_one]
  have e : ((-1:ℤ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  linear_combination Δ n * (M 0 (Fin.last n).castSucc * M (0 : Fin (n+1)).succ (Fin.last _)
    - M 0 (Fin.last _) * M (0 : Fin (n+1)).succ (Fin.last n).castSucc) * e

def p (n) := (P n).coeff 0
def t (n) := T (P n)

def row : ℕ → (ℤ[X] →ₗ[ℤ] ℤ)
  | 0 => lcoeff ℤ 0
  | 1 => T
  | i+2 => B.comp (LinearMap.mulLeft ℤ (X^i))

lemma hankel (n) : a n = Δ n * (p n*t (n+1)-p (n+1)*t n) := by
  let A := Matrix.of fun i j : Fin (n+2) => row i.val (X^j.val)
  have ha : A.det = a n := by
    rw [det_succ_row_zero,sum_eq_single (0 : Fin (n+2))]
    · have h : A 0 0 = 1 := by simp [A,row]
      rw [h,Fin.val_zero,pow_zero,one_mul,one_mul,Fin.succAbove_zero]
      symm
      unfold a
      apply det_eq_of_forall_row_eq_smul_add_pred (c:=fun _ => (-1:ℤ))
      · intro j
        simp [A,row,z]
      · intro i j
        simp only [A,submatrix_apply,of_apply,Fin.val_succ,Fin.val_castSucc,row,
          LinearMap.comp_apply,LinearMap.mulLeft_apply,← pow_add,bx,z]
        rw [show i.val+1+j.val=i.val+(j.val+1) by omega, show i.val+(j.val+1)=i.val+j.val+1 by omega]
        simp
    · intro j _ hj; simp [A,row,coeff_X_pow,(Fin.val_ne_zero_iff.mpr hj).symm]
    simp
  let K := Matrix.of fun i j : Fin (n+2) => (P j.val).coeff i.val
  have hk : K.det = 1 := det_matrixOfPolynomials (fun j => P j.val)
    (fun _ => (monicP _).natDegree_eq) (fun _ => (monicP _).monic)
  let M := Matrix.of fun i j : Fin (n+2) => row i.val (P j.val)
  have hm : A*K=M := by
    ext i j
    change (A*K) i j = row i.val (P j.val)
    have he := (P j.val).as_sum_range_C_mul_X_pow' (n:=n+2)
      (by rw [(monicP _).natDegree_eq]; exact j.isLt)
    rw [← Fin.sum_univ_eq_sum_range (fun k => C ((P j.val).coeff k)*X^k)] at he
    rw [he,map_sum,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
    rfl
  have hl (i : Fin n) (j : Fin (n+2)) (h : i.val≤j.val) :
      M i.succ.succ j = if i.val=j.val then (-1)^i.val else 0 := by
    simp only [M,of_apply,Fin.val_succ,row,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      column,J_lead _ _ h]
    split_ifs with e
    · rw [e]
    rfl
  rw [← ha,← mul_one A.det,← hk,← det_mul,hm,border n M hl]
  rfl

lemma steps (n) :
    p (n+2) = p n-d (n+1)*p (n+1) ∧
    t (n+2) = t n-(d (n+1)+1)*t (n+1) := by
  have e : B (P (n+1)) = 0 := by
    simpa using (column 0 (n+1)).trans (J_lead _ _ (Nat.zero_le _))
  rw [B,LinearMap.comp_apply,LinearMap.mulLeft_apply,add_mul,one_mul,
    mul_comm X,map_add] at e
  constructor
  · simp [p,P]
  · rw [t,P,t,t,map_sub,map_sub,map_smul,smul_eq_mul]
    linear_combination e

def u (m) := t (2*m)
def v (m) := t (2*m+1)

lemma uv (m : ℕ) :
    u (m+1) = u m-v m ∧ v (m+1) = 6*v m-5*u m := by
  have e := (steps (2*m)).2
  have f := (steps (2*m+1)).2
  simp [d,show (2*m+1)%2=1 by omega,show (2*m+1+1)%2=0 by omega] at e f
  unfold u v
  rw [Nat.mul_succ]
  constructor
  · exact e
  · linear_combination f - 5*e

lemma parity (m : ℕ) :
    a (2*m) = (-1)^m * (v m+4*(m+1:ℤ)*u m) ∧
    a (2*m+1) = (-1)^m * ((4*(m:ℤ)+3)*v m-4*(m+1:ℤ)*u m) := by
  have ds (n) : Δ (n+2) = -Δ n := by
    rw [Δ,Δ,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,pow_succ]
    have h : ((-1:ℤ)^n)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [mul_assoc,← mul_assoc ((-1:ℤ)^n),← sq,h]; ring
  have e (k : ℕ) : Δ (2*k) = (-1)^k ∧ Δ (2*k+1) = (-1)^k ∧
      p (2*k)=1 ∧ p (2*k+1) = -4*(k+1:ℤ) := by
    induction k with
    | zero => simp [Δ,p,P]
    | succ j ih =>
      have h := (steps (2*j)).1
      have f := (steps (2*j+1)).1
      simp [d,show (2*j+1)%2=1 by omega,show (2*j+1+1)%2=0 by omega,ih] at h f
      rw [Nat.mul_succ,ds,show 2*j+2+1=2*j+1+2 by omega,ds,ih.1,ih.2.1,pow_succ]
      push_cast
      refine ⟨by ring,by ring,h,?_⟩
      linear_combination f-4*h
  obtain ⟨h,g,k,l⟩ := e m
  have w := (e (m+1)).2.2.1
  rw [Nat.mul_succ] at w
  rw [hankel,hankel,h,g,k,l,show 2*m+1+1=2*m+2 by omega,w,
    show t (2*m+2) = u (m+1) by rw [u,Nat.mul_succ],(uv m).1]
  unfold u v
  constructor <;> ring

-- The two-state recurrence has characteristic polynomial x²−7x+1.
-- The linear coefficient in each parity formula squares the annihilator.
lemma recurrence (n : ℕ) (hn : 8 ≤ n) :
    a n + 14*a (n-2) + 51*a (n-4) + 14*a (n-6) + a (n-8) = 0 := by
  let ok (f : ℕ → ℤ) (m : ℕ) :=
    f (m+4) + 14*f (m+3) + 51*f (m+2) + 14*f (m+1) + f m = 0
  have h (m) : ok (fun i => a (2*i)) m ∧ ok (fun i => a (2*i+1)) m := by
    constructor <;> simp only [ok,parity,uv,pow_succ,Nat.cast_add,Nat.cast_ofNat,
      Nat.cast_one] <;> ring
  obtain ⟨m,e⟩ : ∃ m, n=2*m+8 ∨ n=2*m+9 := ⟨(n-8)/2,by omega⟩
  have p := h m
  simp only [ok,Nat.mul_add,Nat.reduceMul,mul_one,Nat.add_assoc,Nat.reduceAdd] at p
  rcases e with rfl|rfl
  · exact p.1
  · exact p.2

lemma initial : (a 0=1 ∧ a 1=3) ∧ (a 2=2 ∧ a 3= -50) ∧ (a 4= -43 ∧ a 5=535) ∧
    (a 6=487 ∧ a 7= -4983) := by
  have h : T 1=0 := by simpa [z] using tx 0
  have e : u 0=0 := h
  have f : v 0=1 := by
    have k : T X=1 := by simpa [z,b] using tx 1
    change T (X-C 4)=1
    rw [map_sub,← mul_one (C 4),← smul_eq_C_mul,map_smul,h,smul_zero,sub_zero,k]
  have r := And.intro (parity 0) (And.intro (parity 1) (And.intro (parity 2) (parity 3)))
  norm_num [uv,e,f] at r
  exact r

end
end OMA.S_oeis_a331474

open OMA.S_oeis_a331474 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a331474.main := by
  let H := PowerSeries.mk fun n => (a n : ℚ)
  rw [show H*(1+7*X^2+X^4)^2 = H + C 14*(X^2*H) + C 51*(X^4*H) +
        C 14*(X^6*H)+X^8*H by simp only [map_ofNat]; ring,
      show (1+3*X+16*X^2-8*X^3+36*X^4-12*X^5+X^6-X^7 : ℚ⟦X⟧) =
        1+C 3*X+C 16*X^2-C 8*X^3+C 36*X^4-C 12*X^5+X^6-X^7 by simp only [map_ofNat]]
  ext n
  simp only [H,map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',coeff_mk,coeff_one,
    coeff_X,coeff_X_pow]
  by_cases h : n < 8
  · interval_cases n <;> norm_num [initial]
  · simp (disch:=omega) only [if_pos,if_neg]
    norm_num
    exact_mod_cast recurrence n (by omega)
