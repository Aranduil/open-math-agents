import OMAStatements.S_oeis_a270112

-- Adapted from the original pair-count proof and the weight method for A268775
-- based on @lettucrisp's transfer matrices. Cap the number of pairs at two.
open OMA.S_oeis_a270112 Finset PowerSeries

abbrev R := Fin 2 → Fin 8
def t (x y : Fin 8) : ℕ := if x.val + y.val = 7 then 1 else 0
def cost (r s : R) := t (r 0) (r 1) + t (r 0) (s 0) + t (r 1) (s 1)
abbrev G := pairsTotallingSeven
lemma add (m) (r : R) (x : Fin (m+1) → R) :
    G (m+1) (Fin.cons r x) = cost r (x 0) + G m x := by
  simp only [G,pairsTotallingSeven,card_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,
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
  simp [G,pairsTotallingSeven,Fin.sum_univ_one,t]
  exact sum_congr rfl fun r _ => by split <;> simp

def B (_ : R) (d : ℕ) : ℕ := if d = 1 then 1 else 0

lemma total (n : ℕ) : a (n+1) = count n B := by
  rw [a,card_filter]
  unfold count B G
  exact sum_congr rfl fun x _ => if_congr (by omega) rfl rfl

lemma recA (k : ℕ) : a (k+4)+1849*a (k+2) = 86*a (k+3) := by
  rcases k with _|k
  · simp only [total,step,single]; decide +kernel
  have h : ∀ u : R, ∀ d < 3, (P (P (P (P B)))) u d+1849*(P (P B)) u d = 86*(P (P (P B))) u d := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => h _ _ (by omega)

lemma v0 : a 0 = 0 := rfl
lemma v1 : a 1 = 8 := by simp only [total,step,single]; decide +kernel
lemma v2 : a 2 = 1344 := by simp only [total,step,single]; decide +kernel
lemma v3 : a 3 = 100800 := by simp only [total,step,single]; decide +kernel

lemma closed (k : ℕ) : 43*a (k+2) = 1344*43^k*(32*k+43) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [v2]
  | one => norm_num [v3]
  | more k h j =>
    have e := congrArg (43 * ·) (recA k)
    simp only [mul_add 43, mul_left_comm 43 1849, mul_left_comm 43 86] at e
    rw [h,j] at e
    apply Nat.add_right_cancel (m:=1849*(1344*43^k*(32*k+43)))
    rw [e]
    simp only [pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a270112.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|k) h <;> first | omega | (have := recA k; simp [Nat.add_assoc]; omega)
  · ring_nf
    ext (_|_|_|_|k) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v0,v1,v2,v3] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA k)
    push_cast at e
    linarith
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := congrArg (Nat.cast : ℕ → ℚ) (closed k)
    push_cast at *
    rw [show (k:ℤ)+2-3 = k-1 by ring, zpow_sub₀ (by norm_num : (43:ℚ) ≠ 0),zpow_natCast,zpow_one]
    linear_combination h/43
