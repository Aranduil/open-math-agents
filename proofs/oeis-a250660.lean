import OMAStatements.S_oeis_a250660

open OMA.S_oeis_a250660 Finset PowerSeries
abbrev R := Fin 7 → Fin 2
abbrev cell (a b c e : Fin 2) : Prop := Blk a b c e

instance (a b c e : Fin 2) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 6, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  let e : (Fin 7 → Fin (n+1) → Fin 2) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := fun f => ∀ i : Fin 6, ∀ j : Fin n,
      cell (f i.castSucc j.castSucc) (f i.castSucc j.succ) (f i.succ j.castSucc) (f i.succ j.succ))
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 2) → ℕ) :
    ∑ v, f v = ∑ x : Fin 2, ∑ w : Fin m → Fin 2, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, f ![x0, x1, x2, x3, x4, x5, x6] := by
  have last (g : (Fin 0 → Fin 2) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def transfer (f : R → ℕ) (r : R) := ∑ x0 : Fin 2,
  ∑ x1 : Fin 2, if cell x0 (r 0) x1 (r 1) then
  ∑ x2 : Fin 2, if cell x1 (r 1) x2 (r 2) then
  ∑ x3 : Fin 2, if cell x2 (r 2) x3 (r 3) then
  ∑ x4 : Fin 2, if cell x3 (r 3) x4 (r 4) then
  ∑ x5 : Fin 2, if cell x4 (r 4) x5 (r 5) then
  ∑ x6 : Fin 2, if cell x5 (r 5) x6 (r 6) then
  f ![x0, x1, x2, x3, x4, x5, x6] else 0 else 0 else 0 else 0 else 0 else 0

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) then f ![x0, x1, x2, x3, x4, x5, x6] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => transfer (tab i)

lemma tally (i n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab, funext (eval_push (tab i))]

lemma small (i : ℕ) : a i = ∑ r, tab i r := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

set_option maxHeartbeats 2200000 in
lemma recN (n : ℕ) : a (n+3) + 3*a (n+1) = 3*a (n+2) + a n := by
  have h : ∀ r ∈ (univ : Finset R), tab 3 r + 3*tab 1 r = 3*tab 2 r + tab 0 r := by decide +kernel
  rw [tally 3, tally 2, tally 1, start n]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact h _ (mem_univ _)
  · simp

set_option maxHeartbeats 3200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250660.main := by
  have init : a 1 = 319 ∧ a 2 = 574 ∧ a 3 = 893 := by
    simp only [small]
    decide +kernel
  obtain ⟨v1,v2,v3⟩ := init
  have h := recN
  generalize a = f at *
  refine ⟨?_,?_,fun n hn => ?_⟩
  rotate_left 2
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h (n+1)
    try simp only [Nat.add_assoc,Nat.reduceAdd] at this
    simp
    omega
  swap
  · rw [G,PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',v1,v2,v3] <;> try norm_num
    have e := h (n+1)
    qify at e
    linear_combination e
  · intro n hn
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _|_|_|_|n
    all_goals try solve | omega | norm_num [v1,v2,v3]
    have e := h (n+1)
    qify at e
    try simp only [Nat.add_assoc,Nat.reduceAdd] at e
    simp (disch := omega) only [ih] at e
    push_cast at *
    linear_combination e
