import OMAStatements.S_oeis_a269439


-- Adapted from the fixed-length repeated-value proofs. Sum over the
-- current letter before advancing the state of the last repetition.
open OMA.S_oeis_a269439 PowerSeries Finset

variable (n : ℕ)
abbrev words (m : ℕ) := Fintype.piFinset fun _ : Fin m => range (n+1)

lemma splitWords (m : ℕ) (f : (Fin (m+1) → ℕ) → ℚ) :
    (∑ x ∈ words n (m+1), f x) =
    ∑ b ∈ range (n+1), ∑ t ∈ words n m, f (Fin.cons b t) := by
  have e := filter_piFinset_eq_map_consEquiv (fun _ : Fin (m+1) => range (n+1)) (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial)] at e
  rw [words,e,sum_map,sum_product]
  rfl

def W (m : ℕ) (p : Option ℕ) (b : ℕ) : ℚ :=
  ∑ t ∈ words n m, if (p.toList ++ repVals (b :: List.ofFn t)).IsChain (· ≥ ·) then 1 else 0

def F (m : ℕ) (p : Option ℕ) := ∑ b ∈ range (n+1), W n m p b

lemma count (m : ℕ) (hm : m = 6) : (a n : ℚ) = F n m none := by
  subst m
  rw [a,card_filter]
  push_cast
  rw [splitWords n 6]
  simp only [F,W,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

lemma step (m b : ℕ) (p : Option ℕ) (hb : b ≤ n) :
    W n (m+1) p b = F n m p - W n m p b +
      if ∀ v ∈ p, v ≥ b then W n m (some b) b else 0 := by
  have e : b ∈ range (n+1) := mem_range.2 (by omega)
  conv_lhs => unfold W
  rw [splitWords, F, ← add_sum_erase _ _ e,← add_sum_erase _ (W n m p) e,add_sub_cancel_left]
  conv_rhs => rw [add_comm]
  congr 1
  · cases p with
    | none => simp [List.ofFn_succ,repVals,W] <;> (rw [card_filter]; push_cast; rfl)
    | some v => by_cases h : v ≥ b <;>
        simp [List.ofFn_succ,repVals,W,h,List.isChain_cons_cons] <;> (rw [card_filter]; push_cast; rfl)
  · refine sum_congr rfl fun v hv => ?_
    simp [W,List.ofFn_succ,repVals,ne_of_mem_erase hv]

lemma sumStep (m : ℕ) (p : Option ℕ) :
    F n (m+1) p = n * F n m p +
      ∑ b ∈ range (n+1), if ∀ v ∈ p, v ≥ b then W n m (some b) b else 0 := by
  conv_lhs =>
    unfold F
  rw [sum_congr rfl (fun b hb => step n m b p (Nat.le_of_lt_succ (mem_range.1 hb))),
    sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold F
  push_cast
  ring

def G : ℕ → ℕ → ℚ
  | 0,_ => n+1
  | 1,p => n*(n+1 : ℚ) + p
  | m+2,p => n*G (m+1) p + ∑ j ∈ range p, G m (j+1)

lemma formula (m : ℕ) (p : Option ℕ) (hp : ∀ a ∈ p, a ≤ n) :
    F n m p = G n m (p.getD n + 1) := by
  induction m using Nat.twoStepInduction generalizing p with
  | zero => cases p <;> simp [F,W,words,repVals,G]
  | one | more =>
    rw [sumStep]
    have e : ((range (n+1)).filter fun b => ∀ v ∈ p, v ≥ b) = range (p.getD n+1) := by
      ext b
      cases p <;> simp at * <;> omega
    rw [← sum_filter,e]
    first
    | have h : F n 0 p = n+1 := by cases p <;> simp [F,W,words,repVals]
      rw [h]; simp [G,W,words,repVals]
    | rename_i m a b
      rw [G,b _ hp]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have h : j ≤ n := by cases p <;> simp at * <;> omega
      rw [step _ _ _ _ h,if_pos (by simp),a _ (by simp [h])]
      simp

lemma S (k : ℕ) : (∑ i ∈ range k, ((i+1:ℕ):ℚ)) = k*(k+1:ℚ)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring
lemma T (k : ℕ) : (∑ i ∈ range k, ((i+1:ℕ):ℚ)*(((i+1:ℕ):ℚ)+1)/2) = k*(k+1:ℚ)*(k+2:ℚ)/6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

lemma poly : (a n : ℚ) = 1+35/6*(n:ℚ)+43/3*(n:ℚ)^2+139/6*(n:ℚ)^3+71/3*(n:ℚ)^4+16*(n:ℚ)^5+7*(n:ℚ)^6+(n:ℚ)^7 := by
  rw [count _ _ rfl, formula _ _ _ (by simp)]
  simp only [Option.getD_none,G,sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_range,nsmul_eq_mul,S,T]
  push_cast
  ring

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269439.main := by
  ring_nf
  ext (_|_|_|_|_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,poly] <;> ring
