import OMAStatements.S_oeis_a239024

namespace OMA.S_oeis_a239024

open PowerSeries Finset




/-! ### Slices and running sums -/

lemma sum_Iio {m : ℕ} (j : Fin m) (h : Fin m → ℕ) :
    ∑ x ∈ Iio j, h x = ∑ x, if x < j then h x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- The conditions on one slice v (a row) when the running sums along the other direction are A. -/
def colOK (A v : Fin 2 → Fin 3) : Prop :=
  ∀ s : Fin 2, (v s).val ≠ (1 + (A s).val) % 3 ∧ (v s).val ≠ (∑ s' ∈ Iio s, (v s').val) % 3

instance : DecidableRel colOK := fun A v => by unfold colOK; infer_instance

/-- The running sums after the slice v. -/
def nxt (A v : Fin 2 → Fin 3) : Fin 2 → Fin 3 := fun s => A s + v s

/-- An array of slices is valid when started from the running sums A. -/
def V (A : Fin 2 → Fin 3) {m : ℕ} (g : Fin m → Fin 2 → Fin 3) : Prop :=
  ∀ t : Fin m, ∀ s : Fin 2,
    (g t s).val ≠ (1 + ((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 ∧
    (g t s).val ≠ (∑ s' ∈ Iio s, (g t s').val) % 3

instance (A : Fin 2 → Fin 3) {m : ℕ} : DecidablePred (@V A m) := fun g => by
  unfold V; infer_instance

lemma V_cons (A : Fin 2 → Fin 3) {m : ℕ} (v : Fin 2 → Fin 3) (g : Fin m → Fin 2 → Fin 3) :
    V A (Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 3) ↔ colOK A v ∧ V (nxt A v) g := by
  have key : ∀ (t : Fin m) (s : Fin 2),
      (1 + ((A s).val + ∑ t' ∈ Iio t.succ,
        ((Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 3) t' s).val)) % 3 =
      (1 + ((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 := by
    intro t s
    rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, nxt,
      Fin.val_add]
    omega
  have key0 : ∀ s : Fin 2,
      (1 + ((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)),
        ((Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 3) t' s).val)) % 3 = (1 + (A s).val) % 3 := by
    intro s
    rw [sum_Iio]
    simp [Fin.not_lt_zero]
  simp only [V, Fin.forall_fin_succ (n:=m), key0, key, Fin.cons_zero,Fin.cons_succ,colOK]

/-- W(m, A): the arrays of m slices valid from the running sums A. -/
def W (m : ℕ) (A : Fin 2 → Fin 3) : ℕ :=
  ((univ : Finset (Fin m → Fin 2 → Fin 3)).filter (V A)).card

lemma W_zero (A : Fin 2 → Fin 3) : W 0 A = 1 := by
  have e : (univ : Finset (Fin 0 → Fin 2 → Fin 3)).filter (V A) = univ :=
    Finset.filter_true_of_mem (fun g _ t => Fin.elim0 t)
  rw [W, e]
  simp

lemma W_succ (m : ℕ) (A : Fin 2 → Fin 3) :
    W (m + 1) A = ∑ v : Fin 2 → Fin 3, if colOK A v then W m (nxt A v) else 0 := by
  rw [W,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,V_cons]
  by_cases h : colOK A v <;> simp only [h,if_true,if_false,true_and,false_and,W,card_filter,sum_const_zero]

lemma a_eq (n : ℕ) : a n = W n 0 := by
  unfold a W
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, good, V, Pi.zero_apply, Fin.val_zero, zero_add]
  exact forall_congr' fun i => forall_congr' fun j => and_comm

-- Enumerate allowed transitions directly for the short initial paths.
def walk : ℕ → (Fin 2 → Fin 3) → ℕ
  | 0,_ => 1
  | n+1,A => ∑ v, if colOK A v then walk n (nxt A v) else 0

lemma paths (m : ℕ) (A : Fin 2 → Fin 3) : W m A = walk m A := by
  induction m generalizing A <;> simp_all only [W_zero,W_succ,walk]

lemma W_rec (n : ℕ) (A : Fin 2 → Fin 3) :
    W (n+4) A + 4 * W n A = 5 * W (n+2) A := by
  induction n generalizing A with
  | zero =>
    simp only [paths]
    exact (by decide +kernel : ∀ A, walk 4 A + 4*walk 0 A = 5*walk 2 A) A
  | succ n ih =>
    rw [W_succ (n+4),W_succ n,W_succ (n+2),mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun v _ => by split <;> simp [ih]

lemma a_rec (n : ℕ) : a (n + 4) + 4 * a n = 5 * a (n + 2) := by
  simpa only [a_eq] using W_rec n 0

lemma init : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 4 := by
  simp only [a_eq,paths]
  decide +kernel

lemma a_rec_q (n : ℕ) : (a (n + 4) : ℚ) = 5 * a (n + 2) - 4 * a n := by
  have h := a_rec n
  have hz : ((a (n + 4) : ℕ) : ℚ) + 4 * a n = 5 * a (n + 2) := by exact_mod_cast h
  linarith

end OMA.S_oeis_a239024
open OMA.S_oeis_a239024 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a239024.main := by
  obtain ⟨a0,a1,a2,a3⟩ := init
  have key (n : ℕ) : (a n : ℚ) = (2 + (-2)^n + 2 * (-1)^n + 7 * 2^n)/12 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | _ | n <;> try solve | norm_num [a0,a1,a2,a3]
      rw [a_rec_q,ih (n+2) (by omega),ih n (by omega)]
      ring
  refine ⟨?_,fun n _ => key n⟩
  ring_nf
  ext (_|_|_|_|_|n) <;>
    simp [←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',key] <;> ring
