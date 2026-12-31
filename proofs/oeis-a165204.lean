import OMAStatements.S_oeis_a165204

/-!
# OEIS A165204

Use the same period-three pivots as in the banded factorization of the
original proof. A three-term recurrence produces monic polynomials whose
moment columns begin with precisely these pivots. The triangular determinant
then telescopes, without needing either of the two band matrices.
-/

namespace OMA.S_oeis_a165204
noncomputable section
open PowerSeries Finset Matrix

-- Successive ratios of a subsequence of the Fibonacci numbers.
def G : ℕ → ℚ
  | 0 => 1
  | 1 => 5
  | n+2 => 4*G (n+1)+G n

lemma gp (n) : 0 < G n := by
  induction n using Nat.twoStepInduction <;> rw [G] <;> positivity

def r (n) := G (n+1) / G n
lemma rn (n) : r n ≠ 0 := (div_pos (gp _) (gp _)).ne'
lemma rs (n) : r (n+1) = 4+(r n)⁻¹ := by
  rw [r, r, G, inv_div, add_div, mul_div_cancel_right₀ _ (gp _).ne']

def D (n : ℕ) : ℚ := if n%3=0 then 1 else if n%3=1 then -r (2*(n/3)) else r (2*(n/3)+1)
def U (n : ℕ) : ℚ := if n%3=0 then 3 else if n%3=1 then 1 else D n

@[simp] lemma d₀ (n) : D (3*n) = 1 := by simp [D]
@[simp] lemma d₁ (n) : D (3*n+1) = -r (2*n) := by
  simp [D, show (3*n+1)/3 = n by omega, show (3*n+1)%3=1 by omega]
@[simp] lemma d₂ (n) : D (3*n+2) = r (2*n+1) := by
  simp [D, show (3*n+2)/3 = n by omega, show (3*n+2)%3=2 by omega]
@[simp] lemma u₀ (n) : U (3*n) = 3 := by simp [U]
@[simp] lemma u₁ (n) : U (3*n+1) = 1 := by
  simp [U, show (3*n+1)%3=1 by omega]
@[simp] lemma u₂ (n) : U (3*n+2) = r (2*n+1) := by
  simp [U, show (3*n+2)%3=2 by omega]

def α (n) := 2 + U (n+1) - U (n+2)
def β (n) := D (n+1)/D n

def V (n) (w : ℚ⟦X⟧) := C (D n) + C (U n)*w + w^2

lemma V_rec (n) (w : ℚ⟦X⟧) :
    w^2*V (n+2) w = ((1+w)^2-C (α n)*w)*V (n+1) w-C (β n)*V n w := by
  have hi (j) : (C (r j) : ℚ⟦X⟧)*C ((r j)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (rn _), map_one]
  obtain ⟨k, hk⟩ : ∃ k, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := ⟨n/3, by omega⟩
  rcases hk with rfl|rfl|rfl
  · simp only [V, α, β, d₀, d₁, d₂, u₀, u₁, u₂, div_one, rs (2*k),
      map_sub, map_add, map_neg, map_one, map_ofNat]
    linear_combination w * hi (2*k)
  · rw [show 3*k+1+2=3*(k+1) by omega]
    simp only [V, α, β, show 3*k+1+2=3*(k+1) by omega,
      show 3*k+1+1=3*k+2 by omega, d₀,d₁,d₂,u₀,u₁,u₂, div_eq_mul_inv, inv_neg,
      rs (2*k), map_mul, map_sub, map_add, map_neg, map_one, map_ofNat]
    linear_combination (4+C ((r (2*k))⁻¹)) * hi (2*k)
  · simp only [V, α, β, show 3*k+2+1=3*(k+1) by omega,
      show 3*k+2+2=3*(k+1)+1 by omega, d₀,d₁,d₂,u₀,u₁,u₂, div_eq_mul_inv, one_mul,
      show 2*(k+1)=2*k+1+1 by omega, rs (2*k+1),
      map_sub, map_add, map_neg, map_one, map_ofNat]
    linear_combination (1+w) * hi (2*k+1)

-- Write x = w/(1+w)^2 using the Catalan series.  In this coordinate
-- each column is a monomial times a quadratic with a common factor.
abbrev c := catalanSeries
def w : ℚ⟦X⟧ := X*c^2

lemma cat : c = 1+w := by
  ext (_|n)
  · simp [c,catalanSeries,w]
  simp [w,sq,coeff_one]
  simp [c,catalanSeries,coeff_mul]
  exact_mod_cast catalan_succ' n

def F (n) := w^n * V n w * (c*(1-X*c^3)⁻¹)

lemma lead (i j : ℕ) (h : i ≤ j) : coeff i (F j) = if i=j then D j else 0 := by
  rw [F, show w^j = X^j*(c^2)^j by rw [w,mul_pow], mul_assoc, mul_assoc,
    coeff_X_pow_mul']
  rcases h.eq_or_lt with rfl|hi
  · simp [V,w,c,catalanSeries,constantCoeff_inv]
  simp [hi.not_ge,hi.ne]

lemma first : F 0 = bSeries := by
  change _ = (1+X)*c^3*(1-X*c^3)⁻¹
  have h : (1+X)*c^3 = (1+3*w+w^2)*c := by
    rw [show (1+X)*c^3 = (c^2+w)*c by unfold w; ring,cat]
    ring
  rw [h,F,V,show D 0 = 1 by rfl, show U 0 = 3 by rfl, map_one,map_ofNat,pow_zero]
  ring

lemma second : X * F 1 = bSeries - C 5 * (X*bSeries) - 1 := by
  have e : 1-X*c^3 = 1-w-w^2 := by
    rw [show X*c^3=w*c by unfold w; ring,cat]; ring
  have k : X*(1+w)^2=w := by rw [← cat]; rfl
  have hi := PowerSeries.mul_inv_cancel (1-X*c^3) (by simp)
  have d : D 1 = -5 := by norm_num [D,r,G]
  rw [← first,F,F,pow_zero,pow_one,one_mul,V,V,show D 0 = 1 by rfl,
    show U 0 = 3 by rfl,d,show U 1=1 by rfl]
  rw [e] at hi ⊢
  rw [cat]
  simp only [map_neg,map_one,map_ofNat]
  linear_combination (w^2+5*w+5)*(1-w-w^2)⁻¹*k - hi

lemma step (n) : X*F (n+2) =
    F (n+1) - C (α n)*(X*F (n+1)) - C (β n)*(X*F n) := by
  have h : X*((1+w)^2-C (α n)*w) = w-C (α n)*(X*w) := by
    rw [mul_sub, ← cat,show X*c^2=w by rfl]; ring
  simp only [F,pow_add,pow_one]
  linear_combination X*w^n*(c*(1-X*c^3)⁻¹)*V_rec n w +
    w^n*V (n+1) w*(c*(1-X*c^3)⁻¹)*h

open Polynomial in
def L : ℚ[X] →ₗ[ℚ] ℚ := (basisMonomials ℚ).constr ℚ b

section
open Polynomial
@[simp] lemma lx (i) : L (Polynomial.X^i) = b i := by
  simpa [L,monomial_one_right_eq_X_pow] using (basisMonomials ℚ).constr_basis ℚ b i

-- Lift the series recurrence to a monic change of basis.
lemma monic_col (j : ℕ) : ∃ p : ℚ[X], p.IsMonicOfDegree j ∧
    ∀ i : ℕ, L (Polynomial.X^i*p) = PowerSeries.coeff i (F j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨1,⟨natDegree_one,monic_one⟩,fun i => by simp [first,b]⟩
  | one =>
    refine ⟨Polynomial.X - Polynomial.C 5,⟨natDegree_X_sub_C _,monic_X_sub_C _⟩,fun i => ?_⟩
    have h := congrArg (PowerSeries.coeff (i+1)) second
    simp only [map_sub,coeff_succ_X_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
    rw [mul_sub,← pow_succ,mul_comm _ (Polynomial.C _),← Polynomial.smul_eq_C_mul,map_sub,map_smul,
      lx,lx,smul_eq_mul]
    exact h.symm
  | more n f g =>
    obtain ⟨p,hp,e⟩ := f
    obtain ⟨q,hq,d⟩ := g
    refine ⟨q*Polynomial.X - (α n • q + β n • p), (hq.mul (isMonicOfDegree_X _)).sub ?_,
      fun i => ?_⟩
    · apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt
      · exact lt_of_le_of_lt (natDegree_smul_le _ _) (by rw [hq.natDegree_eq]; omega)
      exact lt_of_le_of_lt (natDegree_smul_le _ _) (by rw [hp.natDegree_eq]; omega)
    have h := congrArg (PowerSeries.coeff (i+1)) (step n)
    simp only [map_sub,PowerSeries.coeff_C_mul,coeff_succ_X_mul] at h
    rw [mul_sub,mul_add,mul_smul_comm,mul_smul_comm,mul_comm q,
      ← mul_assoc,← pow_succ,map_sub,map_add,map_smul,map_smul, d,d,e,smul_eq_mul,smul_eq_mul]
    rw [h,sub_add_eq_sub_sub]

lemma det_F (n) : a n = ∏ i ∈ range (n+1), D i := by
  choose p hp ep using monic_col
  let H := Matrix.of fun i j : Fin (n+1) => b (i.val+j.val)
  let T := Matrix.of fun i j : Fin (n+1) => (p j.val).coeff i.val
  have ht : T.det = 1 := det_matrixOfPolynomials (fun j => p j.val)
    (fun j => (hp _).natDegree_eq) (fun j => (hp _).monic)
  have h (i j : Fin (n+1)) (hij : i.val ≤ j.val) :
      (H*T) i j = if i.val=j.val then D j.val else 0 := by
    rw [← lead _ _ hij, ← ep, Matrix.mul_apply]
    have he := (p j.val).as_sum_range_C_mul_X_pow' (n:=n+1)
      (by rw [(hp _).natDegree_eq]; exact j.isLt)
    rw [← Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((p j.val).coeff k)*Polynomial.X^k)] at he
    conv_rhs => rw [he,Finset.mul_sum,map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm,← pow_add,← Polynomial.smul_eq_C_mul,map_smul,lx,smul_eq_mul,mul_comm]
    rfl
  have low : (H*T).IsLowerTriangular := fun i j hij => by
    rw [h i j (le_of_lt hij), if_neg (ne_of_lt (show i.val < j.val from hij))]
  change H.det = _
  rw [← mul_one H.det,← ht,← det_mul,det_of_isLowerTriangular _ low,
    ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => (h i i le_rfl).trans (if_pos rfl)
end

lemma closed (k) :
    a (3*k) = (-1)^k*G (2*k) ∧
    a (3*k+1) = -(-1)^k*G (2*k+1) ∧
    a (3*k+2) = -(-1)^k*G (2*k+2) := by
  have h (n) : a (n+1) = a n * D (n+1) := by
    rw [det_F,det_F,prod_range_succ]
  have m (n) : G n*r n = G (n+1) := by rw [r,mul_div_cancel₀ _ (gp n).ne']
  have p (t) : a (3*t) = (-1)^t*G (2*t) := by
    induction t with
    | zero => rw [det_F]; simp [D,G]
    | succ j ih =>
      rw [show 3*(j+1)=3*j+2+1 by omega, h (3*j+2), show 3*j+2+1=3*(j+1) by omega,
        d₀, h (3*j+1),d₂,h (3*j),d₁,ih,Nat.mul_succ,pow_succ]
      simp only [mul_neg,neg_mul,mul_assoc,m,mul_one]
  rw [h (3*k+1),d₂,h (3*k),d₁,p]
  simp only [mul_neg,neg_mul,mul_assoc,m,true_and]

lemma recA : ∀ n > 3, a n = 3*a (n-1)-8*a (n-2)+3*a (n-3)-a (n-4) := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  change a (m+4) = 3*a (m+3)-8*a (m+2)+3*a (m+1)-a m
  obtain ⟨k,h⟩ : ∃ k, m=3*k ∨ m=3*k+1 ∨ m=3*k+2 := ⟨m/3,by omega⟩
  have e := closed k
  have f := closed (k+1)
  have g := (closed (k+2)).1
  simp only [Nat.mul_succ,pow_succ,Nat.add_assoc,Nat.reduceAdd] at f g
  rcases h with rfl|rfl|rfl <;>
    simp only [Nat.add_assoc,Nat.reduceAdd,e.1,e.2.1,e.2.2,f.1,f.2.1,f.2.2,g,G] <;> ring

end
end OMA.S_oeis_a165204

open PowerSeries OMA.S_oeis_a165204 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165204.main := by
  refine ⟨?_,recA⟩
  have h0 := closed 0
  have h3 := (closed 1).1
  norm_num [G] at h0 h3
  rw [show PowerSeries.mk a*(1-3*X+8*X^2-3*X^3+X^4) =
    PowerSeries.mk a - C 3*(X*PowerSeries.mk a) + C 8*(X^2*PowerSeries.mk a)
    - C 3*(X^3*PowerSeries.mk a) + X^4*PowerSeries.mk a by
      simp only [map_ofNat]; ring,
    show (1-8*X+2*X^2-X^3 : ℚ⟦X⟧) = 1 - C 8*X + C 2*X^2-X^3 by rw [map_ofNat,map_ofNat]]
  ext n
  by_cases hn : n ≤ 3
  · interval_cases n <;> norm_num [coeff_X_pow_mul',coeff_succ_X_mul,h0.1,h0.2.1,h0.2.2,h3]
  have r := recA n (by omega)
  have hx : coeff n (X * PowerSeries.mk a) = a (n-1) := by
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    simp
  simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',hx,coeff_one,coeff_X,
    coeff_X_pow,coeff_mk]
  split_ifs <;> first | omega | linarith
