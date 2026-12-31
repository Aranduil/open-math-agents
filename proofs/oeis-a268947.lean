import OMAStatements.S_oeis_a268947
-- Source: https://oeis.org/A268947 (OEIS Foundation, CC BY-SA 4.0).
-- Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @jleguina.
-- Hardin's repeated values. Adapted from the array proofs for A268945–A268948.
-- After a repeat, only whether the current value can repeat next matters.
open OMA.S_oeis_a268947 PowerSeries Finset

private lemma head {m N : ℕ} (v : Fin N) (t : Fin (m+1) → Fin N) :
    reps (Fin.cons v t : Fin (m+2) → Fin N) =
      if v = t 0 then v :: reps t else reps t := by
  simp only [reps,List.finRange_succ (n := m),List.filterMap_cons,List.filterMap_map,
    Function.comp_def,← Fin.succ_castSucc,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ]
  by_cases h : v = t 0 <;> simp [h]

variable {n : ℕ}

private def F (m : ℕ) (v : Fin (n+1)) (r : Option (Fin (n+1))) : ℚ :=
  ∑ x : Fin m → Fin (n+1), if (r.toList ++ reps (Fin.cons v x : Fin (m+1) → Fin (n+1))).IsChain
    (fun p c => c = p+1) then 1 else 0

private lemma step (m : ℕ) (v : Fin (n+1)) (r : Option (Fin (n+1))) :
    F (m+1) v r = (∑ w, F m w r) - F m v r +
      if ∀ p ∈ r, v = p+1 then F m v (some v) else 0 := by
  conv_lhs => unfold F
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,
    ← add_sum_erase _ _ (mem_univ v),← add_sum_erase _ (fun w => F m w r) (mem_univ v)]
  rw [add_sub_cancel_left]
  conv_rhs => rw [add_comm]
  congr 1
  · cases r with
    | none => simp [head,Fin.consEquiv,F]; rw [card_filter]; push_cast; rfl
    | some p =>
      by_cases h : v = p+1 <;> simp [head,Fin.consEquiv,List.isChain_cons_cons,h,F]
  · refine sum_congr rfl fun w hw => ?_
    simp [head,Fin.consEquiv,(ne_of_mem_erase hw).symm,F]

def g (n : ℕ) : ℕ → Bool → ℚ
  | 0, _ => 1
  | m + 1, true => (n + 1 : ℚ) * g n m false
  | m + 1, false => g n m true + ((n : ℚ) - 1) * g n m false

/-- Before the first repeat, a change leaves this state unchanged. -/
def h (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => g n m false + n * h n m

lemma different {n : ℕ} (hn : 1 ≤ n) (v : Fin (n + 1)) : v ≠ v + 1 := by
  intro e
  have z : (0 : Fin (n + 1)) = 1 := add_left_cancel (a := v) (by rwa [add_zero])
  have := congrArg Fin.val z
  rw [Fin.val_zero, Fin.val_one', Nat.one_mod_eq_one.mpr (by omega)] at this
  omega

lemma sum_choice {n : ℕ} (u : Fin (n + 1)) (x y : ℚ) :
    (∑ v : Fin (n + 1), if v = u then x else y) = x + n * y := by
  have e (v : Fin (n + 1)) :
      (if v = u then x else y) = (if v = u then x - y else 0) + y := by
    split <;> ring
  simp_rw [e]
  rw [sum_add_distrib]
  simp
  ring


private lemma states (hn : 1 ≤ n) (m : ℕ) :
    (∀ v r : Fin (n+1), F m v (some r) = if v=r+1 then g n m true else g n m false) ∧
    (∀ v : Fin (n+1), F m v none = h n m) := by
  induction m with
  | zero => simp [F,reps,g,h]
  | succ m ih =>
    have e (v : Fin (n+1)) : v ≠ v+1 := different hn v
    constructor
    · intro v r
      rw [step]
      simp only [ih.1,sum_choice,if_neg (e v),Option.mem_def,Option.some.injEq,forall_eq',g]
      split <;> ring
    · intro v
      rw [step]
      simp [ih.2,ih.1,e v,h]
      ring

private lemma poly (hn : 1 ≤ n) : (a n : ℚ) = 2-(n:ℚ)+3*(n:ℚ)^2+6*(n:ℚ)^3+5*(n:ℚ)^4+6*(n:ℚ)^5+(n:ℚ)^6 := by
  have e : (a n : ℚ) = ∑ v : Fin (n+1), F 5 v none := by
    rw [a,card_filter,← (Fin.consEquiv (fun _ : Fin 6 => Fin (n+1))).sum_comp,Fintype.sum_prod_type]
    push_cast
    rfl
  rw [e]
  simp [(states hn 5).2,h,g]
  ring

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268947.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|m) <;>
      simp (disch := omega) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,poly] <;> ring
  · intro n hn
    qify
    simp (disch := omega) only [poly,Nat.cast_sub]
    ring
