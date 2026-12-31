import OMAStatements.S_oeis_a239031

namespace OMA.S_oeis_a239031

open PowerSeries Finset

lemma sum_Iio {m : ℕ} (j : Fin m) (h : Fin m → ℕ) :
    ∑ x ∈ Iio j, h x = ∑ x, if x < j then h x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- The conditions on one slice v when the running sums along the growing dimension are A. -/
def colOK (A v : Fin 4 → Fin 3) : Prop :=
  ∀ s : Fin 4, (v s).val ≠ ((A s).val) % 3 ∧
    (v s).val ≠ (1 + ∑ s' ∈ Iio s, (v s').val) % 3

instance : DecidableRel colOK := fun A v => by unfold colOK; infer_instance

/-- The running sums after the slice v. -/
def nxt (A v : Fin 4 → Fin 3) : Fin 4 → Fin 3 := fun s => A s + v s

/-- An array of slices is valid when started from the running sums A. -/
def V (A : Fin 4 → Fin 3) {m : ℕ} (g : Fin m → Fin 4 → Fin 3) : Prop :=
  ∀ t : Fin m, ∀ s : Fin 4,
    (g t s).val ≠ (((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 ∧
    (g t s).val ≠ (1 + ∑ s' ∈ Iio s, (g t s').val) % 3

instance (A : Fin 4 → Fin 3) {m : ℕ} : DecidablePred (@V A m) := fun g => by
  unfold V; infer_instance

lemma V_cons (A : Fin 4 → Fin 3) {m : ℕ} (v : Fin 4 → Fin 3) (g : Fin m → Fin 4 → Fin 3) :
    V A (Fin.cons v g : Fin (m + 1) → Fin 4 → Fin 3) ↔ colOK A v ∧ V (nxt A v) g := by
  have key : ∀ (t : Fin m) (s : Fin 4),
      (((A s).val + ∑ t' ∈ Iio t.succ, ((Fin.cons v g : Fin (m + 1) → Fin 4 → Fin 3) t' s).val)) % 3 =
      (((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 := by
    intro t s
    rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, nxt,
      Fin.val_add]
    omega
  have key0 : ∀ s : Fin 4,
      (((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)), ((Fin.cons v g : Fin (m + 1) → Fin 4 → Fin 3) t' s).val)) % 3 =
      ((A s).val) % 3 := by
    intro s
    rw [sum_Iio]
    simp [Fin.not_lt_zero]
  simp only [V, Fin.forall_fin_succ (n:=m), key0, key, Fin.cons_zero,Fin.cons_succ,colOK]

/-- W(m, A): the arrays of m slices valid from the running sums A. -/
def W (m : ℕ) (A : Fin 4 → Fin 3) : ℕ :=
  ((univ : Finset (Fin m → Fin 4 → Fin 3)).filter (V A)).card

lemma W_zero (A : Fin 4 → Fin 3) : W 0 A = 1 := by
  have e : (univ : Finset (Fin 0 → Fin 4 → Fin 3)).filter (V A) = univ :=
    Finset.filter_true_of_mem (fun g _ t => Fin.elim0 t)
  rw [W, e]
  simp

lemma W_succ (m : ℕ) (A : Fin 4 → Fin 3) :
    W (m + 1) A = ∑ v : Fin 4 → Fin 3, if colOK A v then W m (nxt A v) else 0 := by
  rw [W,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,V_cons]
  by_cases h : colOK A v <;> simp only [h,if_true,if_false,true_and,false_and,W,card_filter,sum_const_zero]

lemma a_eq (n : ℕ) : a n = W n 0 := by
  rw [a,W,card_filter,card_filter,← (Equiv.piComm fun _ : Fin n => fun _ : Fin 4 => Fin 3).sum_comp]
  exact sum_congr rfl fun g _ => if_congr (by simp only [Equiv.piComm,Equiv.coe_fn_mk,good,V,Pi.zero_apply,Fin.val_zero,zero_add];exact forall_comm) rfl rfl

-- Counts for lengths 1 through 6 on the reachable states, indexed in base 3.
def table (A : Fin 4 → Fin 3) : List ℕ :=
  match (A 0).val*27 + (A 1).val*9 + (A 2).val*3 + (A 3).val with
  | 0 => [4, 11, 28, 59, 110, 189]
  | 54 => [2, 4, 7, 11, 16, 22]
  | 55 => [3, 8, 15, 25, 39, 58]
  | 56 => [3, 4, 6, 9, 13, 18]
  | 69 => [2, 5, 9, 15, 24, 37]
  | 70 => [4, 11, 28, 59, 110, 189]
  | 71 => [2, 5, 9, 15, 24, 37]
  | 72 => [2, 3, 4, 5, 6, 7]
  | 73 => [1, 1, 1, 1, 1, 1]
  | 74 => [1, 1, 1, 1, 1, 1]
  | 75 => [3, 4, 6, 9, 13, 18]
  | 76 => [3, 8, 15, 25, 39, 58]
  | 77 => [2, 4, 7, 11, 16, 22]
  | 78 => [1, 1, 1, 1, 1, 1]
  | 79 => [2, 3, 4, 5, 6, 7]
  | 80 => [1, 1, 1, 1, 1, 1]
  | _ => []

def T : ℕ → (Fin 4 → Fin 3) → ℕ
  | 0,_ => 1
  | n+1,A => (table A)[n]?.getD 0

abbrev R (A : Fin 4 → Fin 3) := T 1 A ≠ 0

set_option maxHeartbeats 4000000 in
lemma R_nxt : ∀ A, R A → ∀ v, colOK A v → R (nxt A v) := by decide +kernel

set_option maxHeartbeats 6000000 in
lemma step (m : Fin 6) : ∀ A, R A →
    (∑ v, if colOK A v then T m.val (nxt A v) else 0) = T (m.val+1) A := by
  fin_cases m <;> decide +kernel

lemma eval (n : ℕ) (hn : n ≤ 6) (A) (hA : R A) : W n A = T n A := by
  induction n generalizing A with
  | zero => exact W_zero A
  | succ n ih =>
    rw [W_succ,← step ⟨n,by omega⟩ A hA]
    refine sum_congr rfl fun v _ => ?_
    split
    · exact ih (by omega) _ (R_nxt A hA v ‹_›)
    · rfl

lemma W_rec (n : ℕ) (A : Fin 4 → Fin 3) (hA : R A) :
    W (n + 6) A + 5 * W (n + 2) A + 10 * W (n + 4) A = W (n + 1) A + 10 * W (n + 3) A + 5 * W (n + 5) A := by
  induction n generalizing A with
  | zero =>
    simp (disch := first | omega | assumption) only [eval]
    exact (by decide +kernel : ∀ A, R A → T 6 A + 5*T 2 A + 10*T 4 A =
      T 1 A + 10*T 3 A + 5*T 5 A) A hA
  | succ n ih =>
    rw [W_succ (n + 6), W_succ (n + 2), W_succ (n + 4), W_succ (n + 1), W_succ (n + 3), W_succ (n + 5)]
    simp only [mul_sum,←sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : colOK A v
    · simp only [if_pos hv]
      exact ih _ (R_nxt A hA v hv)
    · simp [hv]

lemma R_zero : R 0 := by decide +kernel

lemma a_rec (n : ℕ) : a (n + 6) + 5 * a (n + 2) + 10 * a (n + 4) = a (n + 1) + 10 * a (n + 3) + 5 * a (n + 5) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  exact W_rec n 0 R_zero

lemma a_rec_z (n : ℕ) : (a (n + 6) : ℤ) + 5 * (a (n + 2) : ℤ) + 10 * (a (n + 4) : ℤ) = (a (n + 1) : ℤ) + 10 * (a (n + 3) : ℤ) + 5 * (a (n + 5) : ℤ) := by
  exact_mod_cast a_rec n

/-- The recurrence of the entry, for n > 5. -/
theorem recur : ∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  have h := a_rec_z j
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
  linear_combination h

/-- Barker's g.f. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 5 = X * (4 - 9 * X + 13 * X ^ 2 - 11 * X ^ 3 + 5 * X ^ 4) := by
  have init : a 1 = 4 ∧ a 2 = 11 ∧ a 3 = 28 ∧ a 4 = 59 ∧ a 5 = 110 := by
    simp (disch := first | omega | exact R_zero) only [a_eq, eval]
    decide +kernel
  obtain ⟨u,v,w,z,r⟩ := init
  ring_nf
  ext (_|_|_|_|_|_|n) <;>
    simp [←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',u,v,w,z,r] <;> try norm_num
  have h := congrArg (Nat.cast : ℕ → ℚ) (a_rec n)
  push_cast at h
  linear_combination h

end OMA.S_oeis_a239031
theorem OMA.solution : type_of% @OMA.S_oeis_a239031.main :=
  ⟨OMA.S_oeis_a239031.gf,OMA.S_oeis_a239031.recur⟩
