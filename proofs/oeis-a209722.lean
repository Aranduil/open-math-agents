import OMAStatements.S_oeis_a209722

-- Adapted from the existing column-weight proof.
open OMA.S_oeis_a209722 Finset PowerSeries
abbrev R := Fin 4 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := CW a c b e

instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell CW; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 3, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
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

lemma start (n : ℕ) : N n = count n 1 := by
  unfold N count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]; rfl

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, f ![x0, x1, x2, x3] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 3 → ℕ) := f 0 + f 1 + f 2

lemma tot_eq (f : Fin 3 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_three f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  f ![x0, x1, x2, x3] else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : P f r = transfer f r := by
  unfold P transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) then f ![x0, x1, x2, x3] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]


lemma P_eq : P = transfer := funext fun f => funext (eval_push f)

lemma recN (n : ℕ) : N (n+4) + 2*N (n+1) = N (n+3) + 2*N (n+2) := by
  have h : ∀ x y z w : Fin 3, let r : R := ![x,y,z,w]
      transfer (transfer (transfer (transfer 1))) r + 2*transfer 1 r =
        transfer (transfer (transfer 1)) r + 2*transfer (transfer 1) r := by decide +kernel
  simp only [start,step,P_eq]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [eta (x 0)]
    exact h _ _ _ _
  · simp

lemma v1 : N 1 = 16 := by simp only [start,step,single,P_eq,allRows]; decide +kernel
lemma v2 : N 2 = 20 := by simp only [start,step,single,P_eq,allRows]; decide +kernel
lemma v3 : N 3 = 24 := by simp only [start,step,single,P_eq,allRows]; decide +kernel

lemma stepN (n : ℕ) : N (n+3) + 8 = 2 * N (n+1) := by
  induction n with
  | zero => norm_num [v1,v3]
  | succ n =>
    have := recN n
    simp [Nat.add_assoc] at *
    omega

lemma forms (k : ℕ) : N (2*k+1) = 4 * (2 ^ (k+1) + 2) ∧
    N (2*k+2) = 4 * (3 * 2 ^ k + 2) := by
  induction k with
  | zero => norm_num [v1,v2]
  | succ k ih =>
    have h := stepN (2*k)
    have g := stepN (2*k+1)
    rw [Nat.mul_succ,pow_succ _ (k+1),pow_succ]
    simp [Nat.add_assoc] at g ⊢
    omega


lemma a722_odd (k : ℕ) : a (2*k+1) = 2 ^ (k+1) + 2 := by
  rw [a,(forms k).1,Nat.mul_div_cancel_left _ (by decide)]

lemma a722_even (k : ℕ) : a (2*k+2) = 3 * 2 ^ k + 2 := by
  rw [a,(forms k).2,Nat.mul_div_cancel_left _ (by decide)]

lemma four (n : ℕ) : N (n+1) = 4 * a (n+1) := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [← two_mul,a722_odd,(forms k).1]
  · rw [show 2*k+1+1 = 2*k+2 by omega,a722_even,(forms k).2]

lemma recA (k : ℕ) : (a (k+4) : ℤ) = a (k+3) + 2 * a (k+2) - 2 * a (k+1) := by
  have h := recN k
  rw [four (k+3),four (k+2),four (k+1),four k] at h
  simp [Nat.add_assoc] at h
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209722.main := by

  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|_|_|_|k) h <;> try omega
    simpa using recA k
  · rw [G, eq_mul_inv_iff_mul_eq (by simp)]
    have h1 : a 1 = 4 := by rw [a,v1]
    have h2 : a 2 = 5 := by rw [a,v2]
    have h3 : a 3 = 6 := by rw [a,v3]
    ext (_|_|_|_|k) <;>
      simp [h1,h2,h3,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
        coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := recA k
    qify at h
    linear_combination h
  · rintro _ hn ⟨k,rfl⟩
    obtain ⟨j,rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    rw [show j+1+(j+1) = 2*j+2 by omega,a722_even,show (2*j+2)/2-1 = j by omega]
  · rintro _ _ ⟨k,rfl⟩
    rw [a722_odd,show (2*k+1+1)/2 = k+1 by omega]
