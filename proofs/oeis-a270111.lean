import OMAStatements.S_oeis_a270111
open OMA.S_oeis_a270111
open PowerSeries


-- A shorter proof, written independently of the proof that was merged first.

namespace A270111Aux

/-- The number of columns of length `m + 1` with exactly `k` adjacent pairs totalling seven. -/
def N (m k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin (m + 1) → Fin 8 => pairsTotallingSeven m x = k)).card

lemma pairs_snoc (m : ℕ) (x : Fin (m + 1) → Fin 8) (y : Fin 8) :
    pairsTotallingSeven (m + 1) (Fin.snoc x y : Fin (m + 1 + 1) → Fin 8) =
      pairsTotallingSeven m x + (if (x (Fin.last m) : ℕ) + (y : ℕ) = 7 then 1 else 0) := by
  unfold pairsTotallingSeven
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

lemma inner (v : Fin 8) (p k : ℕ) :
    (∑ y : Fin 8, if p + (if (v : ℕ) + (y : ℕ) = 7 then 1 else 0) = k then 1 else 0) =
      7 * (if p = k then 1 else 0) + (if p + 1 = k then 1 else 0) := by
  have A1 : (Finset.univ.filter (fun y : Fin 8 => (v : ℕ) + (y : ℕ) = 7)).card = 1 := by
    revert v
    decide
  have A2 : (Finset.univ.filter (fun y : Fin 8 => ¬ ((v : ℕ) + (y : ℕ) = 7))).card = 7 := by
    revert v
    decide
  have e : ∀ y : Fin 8, (if p + (if (v : ℕ) + (y : ℕ) = 7 then 1 else 0) = k then 1 else 0) =
      (if (v : ℕ) + (y : ℕ) = 7 then (if p + 1 = k then 1 else 0)
        else (if p = k then 1 else 0)) := by
    intro y
    by_cases h : (v : ℕ) + (y : ℕ) = 7 <;> simp [h]
  simp only [e]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, A1, A2]
  simp only [smul_eq_mul]
  ring

lemma N_succ (m k : ℕ) : N (m + 1) k = 7 * N m k +
    (Finset.univ.filter (fun x : Fin (m + 1) → Fin 8 => pairsTotallingSeven m x + 1 = k)).card := by
  unfold N
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1 + 1) => Fin 8)),
    Fintype.sum_prod_type_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := inner (x (Fin.last m)) (pairsTotallingSeven m x) k
  have e : ∀ y : Fin 8, (Fin.snocEquiv (fun _ : Fin (m + 1 + 1) => Fin 8)) (y, x) =
      (Fin.snoc x y : Fin (m + 1 + 1) → Fin 8) := fun y => rfl
  simp only [e, pairs_snoc]
  exact h

lemma N_zero (m : ℕ) : N m 0 = 8 * 7 ^ m := by
  induction m with
  | zero =>
    unfold N pairsTotallingSeven
    simp
  | succ m ih =>
    rw [N_succ, ih]
    have h : (Finset.univ.filter
        (fun x : Fin (m + 1) → Fin 8 => pairsTotallingSeven m x + 1 = 0)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro x _
      omega
    rw [h, Finset.card_empty]
    ring

lemma N_one_zero : N 0 1 = 0 := by
  unfold N pairsTotallingSeven
  simp

lemma N_one (m : ℕ) : N (m + 1) 1 = 8 * (m + 1) * 7 ^ m := by
  have hstep : ∀ j : ℕ, N (j + 1) 1 = 7 * N j 1 + 8 * 7 ^ j := by
    intro j
    rw [N_succ, ← N_zero j]
    congr 1
    unfold N
    congr 1
    ext x
    simp
  induction m with
  | zero =>
    rw [hstep 0, N_one_zero]
    norm_num
  | succ m ih =>
    rw [hstep (m + 1), ih]
    ring

lemma a_succ (m : ℕ) : a (m + 1) = N m 1 := rfl

lemma a_two (m : ℕ) : a (m + 2) = 8 * (m + 1) * 7 ^ m := by
  rw [show m + 2 = (m + 1) + 1 from rfl, a_succ, N_one]

lemma a_one : a 1 = 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, a_succ, N_one_zero]

lemma a_zero : a 0 = 0 := rfl

lemma arec (m : ℕ) : (a (m + 3) : ℤ) = 14 * a (m + 2) - 49 * a (m + 1) := by
  rcases m with _ | m
  · rw [a_two 1, a_two 0, a_one]
    norm_num
  · rw [a_two (m + 2), a_two (m + 1), show m + 1 + 1 = m + 2 from rfl, a_two m]
    push_cast
    ring

end A270111Aux

open OMA.S_oeis_a270111 A270111Aux PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a270111.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact arec m
  · ring_nf
    ext (_|_|_|m) <;>
      simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, a_zero, a_one, a_two 0] <;> norm_num
    have h := arec m
    qify at h
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    cases m <;> simp [a_one, a_two, mul_right_comm]
