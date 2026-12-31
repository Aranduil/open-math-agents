import OMAStatements.S_oeis_a269470


-- Adapted from the fixed-length repeated-value proofs. Sum over the
-- current letter before advancing the state of the last repetition.
open OMA.S_oeis_a269470 PowerSeries Finset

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
  ∑ t ∈ words n m, if (p.toList ++ repVals (b :: List.ofFn t)).IsChain (· ≠ ·) then 1 else 0

def F (m : ℕ) (p : Option ℕ) := ∑ b ∈ range (n+1), W n m p b

lemma count (m : ℕ) (hm : m = 5) : (a n : ℚ) = F n m none := by
  subst m
  rw [a,card_filter]
  push_cast
  rw [splitWords n 5]
  simp only [F,W,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

lemma step (m b : ℕ) (p : Option ℕ) (hb : b ≤ n) :
    W n (m+1) p b = F n m p - W n m p b +
      if ∀ v ∈ p, v ≠ b then W n m (some b) b else 0 := by
  have e : b ∈ range (n+1) := mem_range.2 (by omega)
  conv_lhs => unfold W
  rw [splitWords, F, ← add_sum_erase _ _ e,← add_sum_erase _ (W n m p) e,add_sub_cancel_left]
  conv_rhs => rw [add_comm]
  congr 1
  · cases p with
    | none => simp [List.ofFn_succ,repVals,W] <;> (rw [card_filter]; push_cast; rfl)
    | some v => by_cases h : v ≠ b <;>
        simp [List.ofFn_succ,repVals,W,h,List.isChain_cons_cons] <;> (rw [card_filter]; push_cast; rfl)
  · refine sum_congr rfl fun v hv => ?_
    simp [W,List.ofFn_succ,repVals,ne_of_mem_erase hv]

lemma sumStep (m : ℕ) (p : Option ℕ) :
    F n (m+1) p = n * F n m p +
      ∑ b ∈ range (n+1), if ∀ v ∈ p, v ≠ b then W n m (some b) b else 0 := by
  conv_lhs =>
    unfold F
  rw [sum_congr rfl (fun b hb => step n m b p (Nat.le_of_lt_succ (mem_range.1 hb))),
    sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold F
  push_cast
  ring

def G : ℕ → ℚ
  | 0 => 1
  | 1 => n
  | m+2 => (n:ℚ) * (G (m+1) + G m) - G (m+1) + G m * n

def H : ℕ → ℚ
  | 0 => n+1
  | m+1 => (n:ℚ) * H m + (n+1:ℚ) * G n m

lemma formula (m : ℕ) :
    (∀ b ≤ n, W n m (some b) b = G n m ∧ F n m (some b) = G n (m+1)+G n m) ∧
      F n m none = H n m := by
  induction m with
  | zero =>
    simp [F,W,words,repVals,G,H] <;> ring
  | succ m ih =>
    have e (b : ℕ) (hb : b ∈ range (n+1)) :
        W n m (some b) b = G n m := (ih.1 _ (Nat.le_of_lt_succ (mem_range.1 hb))).1
    constructor
    · intro b hb
      rw [step _ _ _ _ hb,(ih.1 b hb).1,(ih.1 b hb).2,sumStep,(ih.1 b hb).2]
      simp only [Option.mem_def,Option.some.injEq,forall_eq',ne_eq,not_true_eq_false,if_false]
      rw [← sum_filter,filter_ne, sum_congr rfl (fun j hj => e _ (mem_of_mem_erase hj))]
      simp [card_erase_of_mem (show b ∈ range (n+1) by simp; omega),G]
      ring
    · rw [sumStep,ih.2]
      simp only [Option.not_mem_none,IsEmpty.forall_iff,forall_const,if_true]
      rw [sum_congr rfl e]
      simp [H] <;> ring

lemma poly : (a n : ℚ) = (n:ℚ)-(n:ℚ)^2+4*(n:ℚ)^3+11*(n:ℚ)^4+6*(n:ℚ)^5+(n:ℚ)^6 := by
  rw [count _ _ rfl, (formula _ _).2]
  simp [H,G]
  ring

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269470.main := by
  ring_nf
  ext (_|_|_|_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,poly] <;> ring
