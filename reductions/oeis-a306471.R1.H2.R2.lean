import OMAReductions.R_oeis_a306471_R1

/-
# A306471: three residue classes, Pascal collisions and a norm criterion

Credit: @retiredrats
Source: https://oeis.org/A306471
Any one representation with an empty lower coordinate can often be
split in two by Pascal's rule. On the residual set use the two norms
for the degrees 2 and 4, in two residue classes of the last index.
-/

namespace OMA.R_oeis_a306471_R1_H2_R2
open OMA.S_oeis_a306471

def H1 : Prop :=
  ∀ n : ℕ, 2950 < n → n < 33554432 →
    ∀ r : ℕ, r < 3 → ∃ w x y z : ℕ, z%3=r ∧ P n w x y z

def H2 : Prop :=
  ∀ n : ℕ, 33554432 ≤ n →
    (∀ w x z : ℕ, 0 < z → ¬ P n w x 0 z) →
    (∀ w y z : ℕ, 0 < y → ¬ P n w 0 y z) →
    (∀ k y z : ℕ, 0 < k → ¬ P n 0 (2*k) y z) →
    ∀ r : ℕ, r < 2 → ∃ x z A B : ℕ, z%3=r ∧ B%4=1 ∧ IsSquare (4*A+5) ∧
      24*n+4 = 24*((x+2).choose 3+(z+4).choose 5)+A^2+3*B^2

theorem W (w : ℕ) : (2*w+1).choose 2 = w*(2*w+1) := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel,show (2*w+1)*(2*w)=w*(2*w+1)*2 by ring]
  exact Nat.mul_div_cancel _ (by decide)

theorem C (x : ℕ) : 6*(x+2).choose 3 = x*(x+1)*(x+2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x+2) 3
  norm_num [Nat.descFactorial,Nat.factorial] at h
  nlinarith only [h]

theorem Q (y : ℕ) : 24*(y+3).choose 4 = y*(y+1)*(y+2)*(y+3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (y+3) 4
  norm_num [Nat.descFactorial,Nat.factorial] at h
  rw [show y+3-2=y+1 by omega] at h
  nlinarith only [h]

theorem F (z : ℕ) : 120*(z+4).choose 5 = z*(z+1)*(z+2)*(z+3)*(z+4) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (z+4) 5
  norm_num [Nat.descFactorial,Nat.factorial] at h
  rw [show z+4-3=z+1 by omega,show z+4-2=z+2 by omega] at h
  nlinarith only [h]

theorem coord (t k : ℕ) : t ≤ (t+k).choose (k+1) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [Nat.succ_add,Nat.choose_succ_succ]
    have := Nat.choose_pos (show k ≤ t+k by omega)
    exact le_trans (show t+1 ≤ (t+k).choose k + (t+k).choose (k+1) by omega) le_rfl

theorem finite (n : ℕ) : {v : ℕ × ℕ × ℕ × ℕ | P n v.1 v.2.1 v.2.2.1 v.2.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨w,x,y,z⟩ h
  change P n w x y z at h
  unfold P at h
  have : 2*w ≤ (2*w+1).choose 2 := coord (2*w) 1
  have : x ≤ (x+2).choose 3 := coord x 2
  have : y ≤ (y+3).choose 4 := coord y 3
  have : z ≤ (z+4).choose 5 := coord z 4
  exact ⟨by change w ≤ n;omega,by change x ≤ n;omega,
    by change y ≤ n;omega,by change z ≤ n;omega⟩

theorem two {n w x y z b c d e : ℕ}
    (p : P n w x y z) (q : P n b c d e) (ne : (w,x,y,z) ≠ (b,c,d,e)) :
    1 < a n := (Set.one_lt_ncard (finite n)).mpr ⟨(w,x,y,z),p,(b,c,d,e),q,ne⟩

theorem split_fifth {n w x z : ℕ} (pos : 0 < z) (p : P n w x 0 z) : 1 < a n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have f : (j.succ+4).choose 5 = (j.succ+3).choose 4 + (j+4).choose 5 := by
    have := Nat.choose_succ_succ (j+4) 4
    rw [show j.succ+4=(j+4).succ by omega,show j.succ+3=j+4 by omega]
    exact this
  refine two p (show P n w x j.succ j from ?_) ?_
  · unfold P at *
    rw [f,show (0+3:ℕ).choose 4=0 by decide] at p
    omega
  · simp

theorem split_fourth {n w y z : ℕ} (pos : 0 < y) (p : P n w 0 y z) : 1 < a n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have f : (j.succ+3).choose 4 = (j.succ+2).choose 3 + (j+3).choose 4 := by
    rw [show j.succ+3=(j+3).succ by omega,show j.succ+2=j+3 by omega]
    exact Nat.choose_succ_succ (j+3) 3
  refine two p (show P n w j.succ j z from ?_) ?_
  · unfold P at *
    rw [f,show (0+2:ℕ).choose 3=0 by decide] at p
    omega
  · simp

theorem split_third {n k y z : ℕ} (pos : 0 < k) (p : P n 0 (2*k) y z) : 1 < a n := by
  have f : (2*k+2).choose 3 = (2*k+1).choose 2 + (2*k-1+2).choose 3 := by
    rw [show 2*k-1+2=2*k+1 by omega]
    exact Nat.choose_succ_succ (2*k+1) 2
  refine two p (show P n k (2*k-1) y z from ?_) ?_
  · unfold P at *
    rw [f,show (2*0+1:ℕ).choose 2=0 by decide] at p
    omega
  · intro eq
    exact pos.ne' (congrArg Prod.fst eq).symm

theorem recover {n x z A B : ℕ} (hb : B%4=1) (sq : IsSquare (4*A+5))
    (eq : 24*n+4=24*((x+2).choose 3+(z+4).choose 5)+A^2+3*B^2) :
    ∃ w y : ℕ, P n w x y z := by
  obtain ⟨r,hr⟩ := sq
  have odd : r%2=1 := by
    by_contra! bad
    have h := congrArg (fun v : ℕ => v%2) hr
    change (4*A+5)%2=(r*r)%2 at h
    rw [Nat.mul_mod,show r%2=0 by omega] at h
    omega
  have lo : 3 ≤ r := by nlinarith only [hr]
  let w := B/4
  let y := (r-3)/2
  have rb : B=4*w+1 := by unfold w;omega
  have rr : r=2*y+3 := by unfold y;omega
  rw [rr] at hr
  have ra : A=y^2+3*y+1 := by nlinarith only [hr]
  rw [rb,ra] at eq
  refine ⟨w,y,?_⟩
  unfold P
  rw [W]
  nlinarith only [eq,Q y]

theorem by_residues {n : ℕ} (h : ∀ r : ℕ, r < 2 →
    ∃ w x y z : ℕ, z%3=r ∧ P n w x y z) : 1 < a n := by
  obtain ⟨w,x,y,z,p,e⟩ := h 0 (by decide)
  obtain ⟨a,b,c,d,q,f⟩ := h 1 (by decide)
  apply two e f
  simp only [ne_eq,Prod.mk.injEq]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a306471_R1.H2 := by
  intro h1 h2 n lo
  by_cases small : n < 33554432
  · exact by_residues fun r hr => h1 n (by omega) small r (by omega)
  by_cases a : ∀ w x z : ℕ, 0 < z → ¬ P n w x 0 z
  · by_cases b : ∀ w y z : ℕ, 0 < y → ¬ P n w 0 y z
    · by_cases c : ∀ k y z : ℕ, 0 < k → ¬ P n 0 (2*k) y z
      · apply by_residues
        intro r hr
        obtain ⟨x,z,A,B,p,hb,sq,eq⟩ := h2 n (by omega) a b c r hr
        obtain ⟨w,y,h⟩ := recover hb sq eq
        exact ⟨w,x,y,z,p,h⟩
      push Not at c
      obtain ⟨k,y,z,h,t⟩ := c
      exact split_third h t
    push Not at b
    obtain ⟨w,y,z,h,t⟩ := b
    exact split_fourth h t
  push Not at a
  obtain ⟨w,x,z,h,t⟩ := a
  exact split_fifth h t

end OMA.R_oeis_a306471_R1_H2_R2
