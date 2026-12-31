import OMAStatements.S_oeis_a160702

/-!
# A160702 and its generalized Somos-4 recurrence

With t = r+s the shifted moment series is F = 1+(1-t)x+t x F+s x² F².
Its Jacobi fraction has tails (A-s+sF)/(1+B x). Exchanging roots of the
same quadratic in alternating variables produces the next pair (A,B).
Consequently consecutive pivots satisfy a multiplicative identity which
gives Somos-4 after taking products. Positivity is only used on the
region t≥2, s>0. A polynomial specialization removes these assumptions.
-/

namespace OMA.S_oeis_a160702
noncomputable section
open Finset Matrix

section
variable (t s : ℚ)

-- For a fixed a the two consecutive b's are roots of the same quadratic.
-- Exchanging the two roots in a next gives the next pivot.
def pair : ℕ → ℚ × ℚ
  | 0 => (t+s-1,1-t)
  | n+1 =>
    let (a,b) := pair n
    let y := s/a-t-b
    (2*s-a-y*(t+y),y)

def A (n) := (pair t s n).1
def B (n) := (pair t s n).2
def Q (a b : ℚ) := (a-s)^2 + (a*(t+b)-s)*b

lemma bs (n) : B t s (n+1) = s/A t s n-t-B t s n := by
  simp [B,A,pair]
lemma asuc (n) : A t s (n+1) = 2*s-A t s n-B t s (n+1)*(t+B t s (n+1)) := by
  simp [A,B,pair]

lemma relations (n) (h : Q t s (A t s n) (B t s n)=0) (p : 0 < A t s n) :
    A t s n*(t+B t s n+B t s (n+1))=s ∧
    (A t s n-s)^2=A t s n*B t s n*B t s (n+1) ∧
    (s-B t s n)*(s-B t s (n+1))=A t s n+s*(s+t-2) ∧
    A t s n*A t s (n+1)=s*(s-B t s (n+1)) := by
  have l : A t s n*(t+B t s n+B t s (n+1))=s := by
    rw [bs,show ∀ a b c : ℚ, a+b+(c-a-b)=c by intros; ring,mul_div_cancel₀ _ p.ne']
  refine ⟨l,?_,?_,?_⟩
  · unfold Q at h
    linear_combination h-B t s n*l
  · apply mul_left_cancel₀ p.ne'
    unfold Q at h
    linear_combination -h+(B t s n-s)*l
  · rw [asuc]; unfold Q at h
    linear_combination -h-(B t s (n+1)-B t s n)*l

variable (ht : 2 ≤ t) (hs : 0 < s)
include ht hs

lemma invariant (n : ℕ) :
    Q t s (A t s n) (B t s n) = 0 ∧ 0 < A t s n ∧ B t s n < s := by
  induction n with
  | zero =>
    simp only [Q,A,B,pair]
    refine ⟨by ring,by linarith,by linarith⟩
  | succ n ih =>
    obtain ⟨h,p,b⟩ := ih
    obtain ⟨l,_,v,m⟩ := relations t s n h p
    have r : B t s (n+1) < s := by
      have : 0 < s+t-2 := by linarith
      exact sub_pos.mp (pos_of_mul_pos_right (v.symm ▸ add_pos p (mul_pos hs this))
        (sub_nonneg.mpr b.le))
    refine ⟨?_,pos_of_mul_pos_right (m.symm ▸ mul_pos hs (sub_pos.mpr r)) p.le,r⟩
    rw [asuc]
    unfold Q at h ⊢
    linear_combination h+(B t s (n+1)-B t s n)*l

lemma pivot (n) :
    A t s n*A t s (n+1)^2*A t s (n+2)=s^2*(A t s (n+1)+s*(s+t-2)) := by
  have h (k) := relations t s k (invariant t s ht hs k).1 (invariant t s ht hs k).2.1
  obtain ⟨_,_,e,f⟩ := h (n+1)
  have h := (h n).2.2.2
  linear_combination A t s (n+1)*A t s (n+2)*h+s*(s-B t s (n+1))*f+s^2*e
end

section
variable {R : Type*} [CommRing R]

-- Shift the original moments once, writing t = r+s.
def b (t s : R) : ℕ → R
  | 0 => 1
  | 1 => 1
  | n+2 => t*b t s (n+1) + s*∑ k : Fin (n+1), b t s k*b t s (n-k)
decreasing_by all_goals omega

def H (t s : R) (n : ℕ) :=
  (Matrix.of fun i j : Fin (n+1) => b t s (i.val+j.val)).det

def E (t s : R) (n : ℕ) :=
  H t s (n+4)*H t s n-s^2*H t s (n+3)*H t s (n+1)-s^3*(s+t-2)*H t s (n+2)^2

lemma mapE {S : Type*} [CommRing S] (f : R →+* S) (t s : R) (m) :
    f (E t s m) = E (f t) (f s) m := by
  have h (n) : f (b t s n) = b (f t) (f s) n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · simp [b]
      · simp [b]
      simp only [b,map_add,map_mul,map_sum,ih (n+1) (by omega)]
      congr 2
      exact sum_congr rfl fun k _ => by rw [ih k.val (by omega),ih (n-k.val) (by omega)]
  have g (n) : f (H t s n) = H (f t) (f s) n := by
    rw [H,H,RingHom.map_det]
    congr 1; ext; simp [RingHom.mapMatrix_apply,h]
  simp only [E,map_sub,map_mul,map_pow,map_add,map_ofNat,g]

lemma shift (r s : ℤ) (n : ℕ) : H (r+s) s n = hankel r s n := by
  have h (m) : b (r+s) s m = gen r s (m+1) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _|_|m
      · simp [b,gen]
      · simp [b,gen]
      rw [gen, Fin.sum_univ_succ,b,ih (m+1) (by omega)]
      have e (k : Fin (m+1)) : b (r+s) s k*b (r+s) s (m-k) =
          gen r s k.succ*gen r s (m+2-k.succ.val) := by
        rw [ih k.val (by omega),ih (m-k.val) (by omega),Fin.val_succ,
          show m+2-(k.val+1)=m-k.val+1 by omega]
      simp only [e,Fin.val_zero,Nat.sub_zero,gen,one_mul]
      ring
  simp only [H,hankel,h]

end

section
open PowerSeries
variable (t s : ℚ)

def F := PowerSeries.mk (b t s)
lemma feq : F t s = 1+C (1-t)*X+C t*(X*F t s)+C s*(X^2*(F t s*F t s)) := by
  ext (_|_|n)
  · simp [F,b]
  · simp [F,b,coeff_X_pow_mul']
  simp [coeff_X_pow_mul',coeff_one]
  simp only [F,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_mk]
  rw [b,Fin.sum_univ_eq_sum_range (fun k => b t s k*b t s (n-k))]

-- A Jacobi fraction tail with constant term A n.  All denominators have
-- constant term one, including at parameters where a determinant vanishes.
def Z (n) := (C (A t s n-s)+C s*F t s)*(1+C (B t s n)*X)⁻¹
lemma zeq (n) : Z t s n*(1+C (B t s n)*X) = C (A t s n-s)+C s*F t s := by
  rw [Z,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]

lemma den (a : ℚ) : (1+C a*X : ℚ⟦X⟧) ≠ 0 :=
  fun h => by simpa using congrArg constantCoeff h

lemma start : F t s * (1-X-X^2*Z t s 0) = 1 := by
  have h := zeq t s 0
  have g := feq t s
  simp only [A,B,pair,map_sub,map_add,map_one] at h g
  apply mul_right_cancel₀ (den (1-t))
  rw [map_sub,map_one]
  linear_combination g - X^2*F t s*h

lemma tailRec (ht : 2 ≤ t) (hs : 0 < s) (n) :
    Z t s n*(1-C (t+B t s (n+1))*X-X^2*Z t s (n+1)) = C (A t s n) := by
  obtain ⟨e,h,_⟩ := relations t s n (invariant t s ht hs n).1 (invariant t s ht hs n).2.1
  have l := congrArg (C (R:=ℚ)) e
  have m := congrArg (C (R:=ℚ)) h
  have f := feq t s
  have u := zeq t s n
  have v := zeq t s (n+1)
  rw [asuc] at v
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at l m f u v ⊢
  apply mul_right_cancel₀ (den (B t s n))
  apply mul_right_cancel₀ (den (B t s (n+1)))
  linear_combination
    (1-C t*X+(C (A t s n)-C s-C s*F t s)*X^2)*u -
    X^2*Z t s n*(1+C (B t s n)*X)*v + C s*f - X*l + X^2*m

def D (n) := ∏ i ∈ range n, A t s i
def J (n) := X^n * (F t s * ∏ i ∈ range n, Z t s i)

lemma lead (i j : ℕ) (h : i≤j) :
    coeff i (J t s j) = if i=j then D t s j else 0 := by
  have hF : constantCoeff (F t s) = 1 := by simp [F,b]
  have hz (k) : constantCoeff (Z t s k) = A t s k := by
    simpa [hF] using congrArg constantCoeff (zeq t s k)
  rw [J,coeff_X_pow_mul']
  rcases h.eq_or_lt with rfl|hlt
  · simp [map_prod,hF,hz,D]
  simp [hlt.ne,hlt.not_ge]

lemma j0 : J t s 0 = F t s := by simp [J]
lemma js (n) : J t s (n+1) = X*(Z t s n*J t s n) := by
  rw [J,J,prod_range_succ,pow_succ]; ring
lemma j1 : X*J t s 1=F t s-X*F t s-1 := by
  rw [js,j0]
  linear_combination -start t s
lemma jrec (ht : 2 ≤ t) (hs : 0 < s) (n) : X*J t s (n+2)=J t s (n+1) -
    C (t+B t s (n+1))*(X*J t s (n+1))-C (A t s n)*(X*J t s n) := by
  rw [js t s (n+1),js t s n]
  linear_combination -X*J t s n*tailRec t s ht hs n

end

section
variable (t s : ℚ)
open Polynomial in
def L : ℚ[X] →ₗ[ℚ] ℚ := (basisMonomials ℚ).constr ℚ (b t s)

open Polynomial
@[simp] lemma lx (i) : L t s (X^i) = b t s i := by
  simpa [L,monomial_one_right_eq_X_pow] using (basisMonomials ℚ).constr_basis ℚ (b t s) i

variable (ht : 2 ≤ t) (hs : 0 < s)
include ht hs

-- Lift the series recurrence to a monic change of basis.
lemma monic_col (j : ℕ) : ∃ p : ℚ[X], p.IsMonicOfDegree j ∧
    ∀ i : ℕ, L t s (X^i*p) = PowerSeries.coeff i (J t s j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨1,⟨natDegree_one,monic_one⟩,fun i => by simp [j0,F]⟩
  | one =>
    refine ⟨X - C 1,⟨natDegree_X_sub_C _,monic_X_sub_C _⟩,fun i => ?_⟩
    have h := congrArg (PowerSeries.coeff (i+1)) (j1 t s)
    simp only [map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
    rw [map_one,mul_sub,← pow_succ,mul_one,map_sub,lx,lx]
    simp only [F,PowerSeries.coeff_mk] at h
    exact h.symm
  | more n f g =>
    obtain ⟨p,hp,e⟩ := f
    obtain ⟨q,hq,d⟩ := g
    refine ⟨q*X - ((t+B t s (n+1)) • q + A t s n • p), (hq.mul (isMonicOfDegree_X _)).sub ?_,
      fun i => ?_⟩
    · apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt
      · exact lt_of_le_of_lt (natDegree_smul_le _ _) (by rw [hq.natDegree_eq]; omega)
      exact lt_of_le_of_lt (natDegree_smul_le _ _) (by rw [hp.natDegree_eq]; omega)
    have h := congrArg (PowerSeries.coeff (i+1)) (jrec t s ht hs n)
    simp only [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul] at h
    rw [mul_sub,mul_add,mul_smul_comm,mul_smul_comm,mul_comm q,
      ← mul_assoc,← pow_succ,map_sub,map_add,map_smul,map_smul, d,d,e,smul_eq_mul,smul_eq_mul]
    rw [h,sub_add_eq_sub_sub]

lemma det_F (n) : H t s n = ∏ i ∈ range (n+1), D t s i := by
  choose p hp ep using monic_col t s ht hs
  let H := Matrix.of fun i j : Fin (n+1) => b t s (i.val+j.val)
  let T := Matrix.of fun i j : Fin (n+1) => (p j.val).coeff i.val
  have hT : T.det = 1 := det_matrixOfPolynomials (fun j => p j.val)
    (fun j => (hp _).natDegree_eq) (fun j => (hp _).monic)
  have h (i j : Fin (n+1)) (hij : i.val ≤ j.val) :
      (H*T) i j = if i.val=j.val then D t s j.val else 0 := by
    rw [← lead t s _ _ hij, ← ep, Matrix.mul_apply]
    have he := (p j.val).as_sum_range_C_mul_X_pow' (n:=n+1)
      (by rw [(hp _).natDegree_eq]; exact j.isLt)
    rw [← Fin.sum_univ_eq_sum_range (fun k => C ((p j.val).coeff k)*X^k)] at he
    conv_rhs => rw [he,Finset.mul_sum,map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm,← pow_add,← smul_eq_C_mul,map_smul,lx,smul_eq_mul,mul_comm]
    rfl
  have low : (H*T).IsLowerTriangular := fun i j hij => by
    rw [h i j (le_of_lt hij), if_neg (ne_of_lt (show i.val < j.val from hij))]
  change H.det = _
  rw [← mul_one H.det,← hT,← det_mul,det_of_isLowerTriangular _ low,
    ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => (h i i le_rfl).trans (if_pos rfl)
end


lemma vanish (t s : ℚ) (ht : 2 ≤ t) (hs : 0 < s) (n : ℕ) : E t s n = 0 := by
  have h (k) : H t s (k+1) = H t s k*D t s (k+1) := by
    rw [det_F t s ht hs,det_F t s ht hs,prod_range_succ]
  have d (k) : D t s (k+1) = D t s k*A t s k := prod_range_succ _ _
  rw [E,h (n+3),h (n+2),h (n+1),h n,d (n+3),d (n+2),d (n+1)]
  linear_combination H t s n^2*D t s (n+1)^4*A t s (n+1)^2*pivot t s ht hs (n+1)

-- The residual is polynomial in a simultaneous translation of t and s.
-- Evaluate sufficiently far to the right, then specialize back at zero.
open Polynomial in
lemma all_parameters (t s : ℤ) (n : ℕ) : E t s n = 0 := by
  let p := E (C (t:ℚ)+X) (C (s:ℚ)+X) n
  have ev (x : ℚ) : eval x p = E ((t:ℚ)+x) ((s:ℚ)+x) n := by
    change (evalRingHom x) (E (C (t:ℚ)+X) (C (s:ℚ)+X) n) = _
    rw [mapE,map_add,map_add]
    simp only [coe_evalRingHom,eval_C,eval_X]
  have h : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (max (2-(t:ℚ)) (-(s:ℚ)))).mono
    intro x hx
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (Set.mem_Ioi.mp hx)
    exact (ev x).trans (vanish _ _ (by linarith) (by linarith) _)
  have e : E (t:ℚ) (s:ℚ) n = 0 := by simpa [h] using (ev 0).symm
  have g := mapE (Int.castRingHom ℚ) t s n
  simp only [Int.coe_castRingHom,e] at g
  exact_mod_cast g

end
end OMA.S_oeis_a160702

open OMA.S_oeis_a160702 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160702.main := by
  intro r s n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
  have h := all_parameters (r+s) s k
  simp only [E,shift] at h
  change hankel r s (k+4)*hankel r s k = s^2*hankel r s (k+3)*hankel r s (k+1)+
    s^3*(2*s+r-2)*hankel r s (k+2)^2
  linear_combination h
