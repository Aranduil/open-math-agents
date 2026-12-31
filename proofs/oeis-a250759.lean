import OMAStatements.S_oeis_a250759

-- Adapted from the existing column-weight proof.
open OMA.S_oeis_a250759 Finset PowerSeries
abbrev R := Fin 5 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := CellOK a b c e

instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell CellOK; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 4, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) :=
  ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def P (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

-- Removing the first row transfers its weight to the next.
lemma step (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e,iff_true_intro h,and_true,if_true,P]
  · simp only [e,h,and_false,if_false,sum_const_zero]

lemma single (f : R → ℕ) : count 0 f = ∑ s, f s := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [Walk]

lemma start (n : ℕ) : a n = count n 1 := by
  let e : (Fin 5 → Fin (n+1) → Fin 3) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := fun f => ∀ i : Fin 4, ∀ j : Fin n,
      cell (f i.castSucc j.castSucc) (f i.castSucc j.succ) (f i.succ j.castSucc) (f i.succ j.succ))
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]; rfl

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, f ![x0, x1, x2, x3, x4] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def transfer (f : R → ℕ) (r : R) := ∑ x0 : Fin 3,
  ∑ x1 : Fin 3, if cell x0 (r 0) x1 (r 1) then
  ∑ x2 : Fin 3, if cell x1 (r 1) x2 (r 2) then
  ∑ x3 : Fin 3, if cell x2 (r 2) x3 (r 3) then
  ∑ x4 : Fin 3, if cell x3 (r 3) x4 (r 4) then
  f ![x0, x1, x2, x3, x4] else 0 else 0 else 0 else 0

lemma eval_push (f : R → ℕ) (r : R) : P f r = transfer f r := by
  unfold P transfer
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) then f ![x0, x1, x2, x3, x4] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]


lemma P_eq : P = transfer := funext fun f => funext (eval_push f)

lemma recN (n : ℕ) : a (n+3) + 3*a (n+1) = 3*a (n+2) + a n := by
  have h : ∀ x y z w t : Fin 3, let r : R := ![x,y,z,w,t]
      transfer (transfer (transfer 1)) r + 3*transfer 1 r = 3*transfer (transfer 1) r + 1 := by decide +kernel
  simp only [start,step,P_eq]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [eta (x 0)]
    exact h _ _ _ _ _
  · simp

lemma v0 : a 0 = 243 := by simp only [start,single,allRows]; decide +kernel
lemma v1 : a 1 = 1029 := by simp only [start,step,single,P_eq,allRows]; decide +kernel
lemma v2 : a 2 = 2361 := by simp only [start,step,single,P_eq,allRows]; decide +kernel

lemma closed (n : ℕ) : (a n : ℚ) = 273 * (n : ℚ)^2 + 513 * n + 243 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _|_|_|k
    · norm_num [v0]
    · norm_num [v1]
    · norm_num [v2]
    have r := recN k
    qify at r
    rw [ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)] at r
    push_cast at *
    linear_combination r

theorem OMA.solution : type_of% @OMA.S_oeis_a250759.main := by
  refine ⟨?_,?_,fun n _ => closed n⟩
  · rintro (_|_|_|_|n) h <;> try omega
    have := recN (n+1)
    simp [Nat.add_assoc] at this ⊢
    omega
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,closed] <;> ring
