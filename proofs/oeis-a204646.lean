import OMAStatements.S_oeis_a204646

namespace OMA.S_oeis_a204646

open PowerSeries Finset


/-- A row. -/
abbrev S := Fin 4 → Fin 2

/-- Row s may follow row r. -/
def step (r s : S) : Prop :=
  ∀ j j' : Fin 4, j'.val = j.val + 1 →
    (r j').val + (r j).val ≤ (s j').val + (s j).val ∧ (s j).val + (r j).val ≤ (s j').val + (r j').val

instance : DecidableRel step := fun r s => by unfold step; infer_instance

/-- A valid sequence of rows. -/
def Valid {n : ℕ} (g : Fin n → S) : Prop :=
  ∀ i i' : Fin n, i'.val = i.val + 1 → step (g i) (g i')

instance {n : ℕ} : DecidablePred (@Valid n) := fun g => by unfold Valid; infer_instance

lemma a_eq (n : ℕ) : a n = ((univ : Finset (Fin (n + 1) → S)).filter Valid).card := by
  unfold a Valid step
  rfl

abbrev R := S
abbrev Edge := step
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
  rw [a_eq,card_filter]
  refine sum_congr rfl (fun x _ => ?_)
  have eq : Valid x ↔ Walk x := by
    constructor
    · exact fun h i => h i.castSucc i.succ rfl
    · intro h i j hj
      let u : Fin n := ⟨i.val,by omega⟩
      rw [show i = u.castSucc from rfl,show j = u.succ from Fin.ext hj]
      exact h u
  simp only [eq]

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab]

lemma small (i : ℕ) : a i = ∑ r, tab i r := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r, tab 8 r + 5 * tab 6 r + 4 * tab 3 r = 4 * tab 7 r + 5 * tab 4 r + tab 2 r := by decide +kernel

lemma a_rec (k : ℕ) : a (k+8) + 5 * a (k+6) + 4 * a (k+3) = 4 * a (k+7) + 5 * a (k+4) + a (k+2) := by
  rw [tally 8, tally 7, tally 6, tally 4, tally 3, tally 2]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma a1 : a 1 = 28 := (small 1).trans (by decide +kernel)
lemma a2 : a 2 = 56 := (small 2).trans (by decide +kernel)
lemma a3 : a 3 = 104 := (small 3).trans (by decide +kernel)
lemma a4 : a 4 = 178 := (small 4).trans (by decide +kernel)
lemma a5 : a 5 = 284 := (small 5).trans (by decide +kernel)
lemma a6 : a 6 = 434 := (small 6).trans (by decide +kernel)
lemma a7 : a 7 = 637 := (small 7).trans (by decide +kernel)

def Q (n : ℕ) : ℚ :=
  ((if n % 2 = 0 then (256 : ℚ) else 238) + 400 * n + 144 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 32

lemma Q_rec (m : ℕ) :
    Q (m + 8) + 5 * Q (m + 6) + 4 * Q (m + 3) = 4 * Q (m + 7) + 5 * Q (m + 4) + Q (m + 2) := by
  unfold Q
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    push_cast
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    push_cast
    ring

lemma a_eq_Q (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with h7 | h7
    · interval_cases n <;> norm_num [Q,a1,a2,a3,a4,a5,a6,a7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h := a_rec m
      qify at h
      rw [ih (m + 6) (by omega) (by omega), ih (m + 3) (by omega) (by omega), ih (m + 7) (by omega) (by omega), ih (m + 4) (by omega) (by omega), ih (m + 2) (by omega) (by omega)] at h
      have hq := Q_rec m
      linarith

end OMA.S_oeis_a204646

open PowerSeries OMA.S_oeis_a204646 in
theorem OMA.solution : type_of% @OMA.S_oeis_a204646.main := by
  refine ⟨?_, fun n hn he => by rw [a_eq_Q n hn, Q, if_pos he],
    fun n hn ho => by rw [a_eq_Q n (by omega), Q, if_neg (by omega)]⟩
  ring_nf
  ext (_|_|_|_|_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a1,a2,a3,a4,a5,a6,a7] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
