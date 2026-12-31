import OMAStatements.S_oeis_a268768

-- Adapted from the original pair-count proof and the weight method for A268775
-- based on @lettucrisp's transfer matrices. Cap the number of pairs at two.
open OMA.S_oeis_a268768 Finset PowerSeries

abbrev R := Fin 2 → Fin 3
def t (x y : Fin 3) : ℕ := if x.val + y.val = 2 then 1 else 0
def cost (r s : R) := t (r 0) (r 1) + t (r 0) (s 0) + t (r 1) (s 1) + t (r 0) (s 1) + t (r 1) (s 0)
abbrev G := pairsTotallingTwo
lemma add (m) (r : R) (x : Fin (m+1) → R) :
    G (m+1) (Fin.cons r x) = cost r (x 0) + G m x := by
  simp only [G,pairsTotallingTwo,card_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,← Fin.succ_castSucc,
    Fin.succ_zero_eq_one,cost,t]
  omega

def count (n : ℕ) (f : R → ℕ → ℕ) :=
  ∑ x : Fin (n+1) → R, f (x 0) (min 2 (G n x))

def cap (f : ℕ → ℕ) (k : ℕ) := if k=0 then f 0 else if k=1 then f 1 else f 2

def P (f : R → ℕ → ℕ) (s : R) (d : ℕ) := ∑ r, cap (f r) (cost r s+d)

lemma step (n) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun r _ => ?_
  change f r (min 2 (G (n+1) (Fin.cons r x))) = cap (f r) _
  rw [add,cap]
  split_ifs <;> congr 1 <;> omega

lemma single (f) : count 0 f = ∑ r, f r (min 2 (t (r 0) (r 1))) := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [G,pairsTotallingTwo,Fin.sum_univ_one,t]
  exact sum_congr rfl fun r _ => by split <;> simp

def B (_ : R) (d : ℕ) : ℕ := if d = 1 then 1 else 0

lemma total (n : ℕ) : a (n+1) = count n B := by
  rw [a,card_filter]
  unfold count B G
  exact sum_congr rfl fun x _ => if_congr (by omega) rfl rfl

lemma recA (k : ℕ) : a (k+6)+4*a (k+3)+4*a (k+2) = 2*a (k+5)+3*a (k+4) := by
  rcases k with _|k
  · simp only [total,step,single]; decide +kernel
  have h : ∀ u : R, ∀ d < 3, (P (P (P (P (P (P B)))))) u d+4*(P (P (P B))) u d+4*(P (P B)) u d = 2*(P (P (P (P (P B))))) u d+3*(P (P (P (P B)))) u d := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => h _ _ (by omega)

lemma v0 : a 0 = 0 := rfl
lemma v1 : a 1 = 3 := by simp only [total,step,single]; decide +kernel
lemma v2 : a 2 = 12 := by simp only [total,step,single]; decide +kernel
lemma v3 : a 3 = 32 := by simp only [total,step,single]; decide +kernel
lemma v4 : a 4 = 100 := by simp only [total,step,single]; decide +kernel
lemma v5 : a 5 = 248 := by simp only [total,step,single]; decide +kernel

def F (n : ℕ) : ℚ := 4/27*(7*((-1)^n-2^n)+3*((-1)^n+2^(2+n))*n)

lemma closed (m : ℕ) : (a (m+2) : ℚ) = F (m+2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _|_|_|_|k
    · norm_num [v0,v1,v2,v3,v4,v5,F]
    · norm_num [v0,v1,v2,v3,v4,v5,F]
    · norm_num [v0,v1,v2,v3,v4,v5,F]
    · norm_num [v0,v1,v2,v3,v4,v5,F]
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA k)
    push_cast at e
    rw [ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega),ih (k+3) (by omega)] at e
    simp only [F,Nat.add_assoc,Nat.reduceAdd] at e ⊢
    push_cast at *
    simp only [pow_add] at e ⊢
    linear_combination e

theorem OMA.solution : type_of% @OMA.S_oeis_a268768.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|_|_|k) h <;> first | omega | (have := recA k; simp [Nat.add_assoc]; omega)
  · ring_nf
    ext (_|_|_|_|_|_|k) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v0,v1,v2,v3,v4,v5] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA k)
    push_cast at e
    linarith
  · rintro (_|_|k) h <;> first | omega | exact closed k
