import OMAStatements.S_oeis_a223499

-- Adapted from the existing graph walk proof. Extend at the bottom
-- and transfer the weight of that row to the preceding row.
open OMA.S_oeis_a223499 Finset PowerSeries

abbrev R := Fin 6 × Fin 6 × Fin 6

abbrev W {n : ℕ} (x : Fin (n+1) → R) :=
  (∀ j, hrow (x j)) ∧ (∀ i : Fin n, ok (x i.castSucc) (x i.succ)) ∧ (x 0).1 = 0

def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if W x then f (x (Fin.last n)) else 0

lemma total (n : ℕ) : a (n+1) = count n 1 := by
  rw [a,card_filter]
  refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  have e : (∀ i j : Fin (n+1), j.val = i.val+1 → ok (x i) (x j)) ↔
      ∀ i : Fin n, ok (x i.castSucc) (x i.succ) := by
    refine ⟨fun h i => h _ _ rfl,fun h i j d => ?_⟩
    let k : Fin n := ⟨i,by omega⟩
    rw [show j = k.succ from Fin.ext d]
    exact h k
  exact and_congr_right' (and_congr e ⟨fun h => h 0 rfl,fun h j g => (show j=0 from Fin.ext g).symm ▸ h⟩)

def P (f : R → ℕ) (r : R) := ∑ s ∈ univ.filter hrow, if ok r s then f s else 0

lemma step (n : ℕ) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e (r : R) : W (Fin.snoc x r : Fin (n+2) → R) ↔ W x ∧ hrow r ∧ ok (x (Fin.last n)) r := by
    simp only [W,Fin.forall_fin_succ' (n := n+1), Fin.forall_fin_succ' (n := n),
      Fin.succ_castSucc,Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc,Fin.snoc_apply_zero]
    tauto
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
  by_cases h : W x
  · simp only [e,iff_true_intro h,true_and,if_true,P,sum_filter,ite_and]
  · simp only [e,h,false_and,if_false,sum_const_zero]

lemma base (f) : count 0 f = ∑ r, if hrow r ∧ r.1 = 0 then f r else 0 := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [W]

lemma recA (k : ℕ) : a (k+4)+24*a (k+2) = 15*a (k+3)+10*a (k+1) := by
  have h : ∀ r ∈ (univ : Finset R), hrow r → (P (P (P 1))) r+24*(P 1) r = 15*(P (P 1)) r+10*1 := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    exact h _ (mem_univ _) (hx.1 _)
  · simp

lemma v1 : a 1 = 9 := by simp only [total,base]; decide +kernel
lemma v2 : a 2 = 115 := by simp only [total,step,base]; decide +kernel
lemma v3 : a 3 = 1519 := by simp only [total,step,base]; decide +kernel

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223499.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA n)
    push_cast at e
    linarith
  · rintro (_|n) h
    · omega
    clear h
    have hs : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
    rw [eq_div_iff (by positivity)]
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _|_|_|k
      · rw [v1]; push_cast; grind
      · rw [v2]; push_cast; grind
      · rw [v3]; push_cast; grind
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA k)
      push_cast at e
      have j := ih k (by omega)
      have h := ih (k+1) (by omega)
      have t := ih (k+2) (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at j h t ⊢
      grind
