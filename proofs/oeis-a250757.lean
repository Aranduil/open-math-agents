import OMAStatements.S_oeis_a250757

namespace OMAA250757Helpers
open OMA.S_oeis_a250757 Finset
abbrev R := Fin 3 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := (b : ℤ) - a ≤ (e : ℤ) - c ∧ (c : ℕ) + a ≤ (e : ℕ) + b

instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell; infer_instance
abbrev Edge (u v : R) : Prop := BlockOK u v
instance (u v : R) : Decidable (Edge u v) := by unfold Edge BlockOK; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

lemma adjacent {n : ℕ} (P : Fin (n+1) → Fin (n+1) → Prop) :
    (∀ i j, j.val = i.val + 1 → P i j) ↔ ∀ i : Fin n, P i.castSucc i.succ := by
  refine ⟨fun h i => h _ _ rfl, ?_⟩
  intro h i j e
  have a : i.val < n := by omega
  have := h ⟨i.val,a⟩
  rwa [show (⟨i.val,a⟩ : Fin n).castSucc = i from Fin.ext rfl,
    show (⟨i.val,a⟩ : Fin n).succ = j from Fin.ext e.symm] at this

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
  have same : {f : Fin (n+1) → R // Good f} ≃ {f : Fin (n+1) → R // Walk f} :=
    (Equiv.refl _).subtypeEquiv (fun f => by
      change (∀ i j, j.val = i.val + 1 → BlockOK (f i) (f j)) ↔ _
      exact adjacent (fun i j => BlockOK (f i) (f j)))
  unfold a count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, f ![x0, x1, x2] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def transfer (f : R → ℕ) (r : R) := ∑ x0 : Fin 3,
  ∑ x1 : Fin 3, if cell x0 (r 0) x1 (r 1) then
  ∑ x2 : Fin 3, if cell x1 (r 1) x2 (r 2) then
  f ![x0, x1, x2] else 0 else 0

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  rw [allRows]
  have eq (u v : R) : Edge u v ↔
      ∀ i : Fin 2, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ) :=
    adjacent (fun i j => cell (u i) (v i) (u j) (v j))
  simp only [eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) then f ![x0, x1, x2] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Each field gives one vector of counts, with equal vectors sharing an index.
def field (p b : ℕ) (r : R) :=
  let i := (0x730530210840640210730530210 >>> (4 * (((r 0).val*3+(r 1).val)*3+(r 2).val))) % 16
  (p >>> (b*i)) % 2^b

def tab (i : ℕ) : R → ℕ :=
  [(fun _ => 1), field 0xca9754321 4, field 0x257584891c60c1 6, field 0x4c74b910d1428201 7].getD i (fun _ => 0)

set_option maxHeartbeats 2000000 in
lemma steps : ∀ i < 3, ∀ x0 x1 x2 : Fin 3,
    transfer (tab i) ![x0, x1, x2] = tab (i+1) ![x0, x1, x2] := by decide +kernel

lemma step (i : ℕ) (hi : i < 3) : push (tab i) = tab (i+1) := by
  funext r
  rw [eval_push, eta r]
  exact steps i hi (r 0) (r 1) (r 2)

lemma tally (i : ℕ) (hi : i ≤ 3) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 3) : a i = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, tab i ![x0, x1, x2] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 3 r + 3 * tab 1 r = 3 * tab 2 r + tab 0 r := by
  have h : ∀ x0 x1 x2 : Fin 3,
      let r : R := ![x0, x1, x2]
      tab 3 r + 3 * tab 1 r = 3 * tab 2 r + tab 0 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2)

lemma recN (n : ℕ) : a (n + 3) + 3 * a (n + 1) = 3 * a (n + 2) + a n := by
  rw [tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma a_v1 : a 1 = 105 := (small 1 (by decide)).trans (by decide +kernel)
lemma a_v2 : a 2 = 237 := (small 2 (by decide)).trans (by decide +kernel)
lemma a_v3 : a 3 = 423 := (small 3 (by decide)).trans (by decide +kernel)

theorem a_rec : ∀ m : ℕ, 4 ≤ m → (a m : ℤ) = 3 * (a (m - 1) : ℤ) - 3 * (a (m - 2) : ℤ) + (a (m - 3) : ℤ) := by
  rintro (_|_|_|_|k) h <;> try omega
  have h := recN (k+1)
  simp [Nat.add_assoc] at h ⊢
  omega

theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = 27 * (n : ℤ) ^ 2 + 51 * (n : ℤ) + 27 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 4
    · interval_cases n <;> norm_num [a_v1, a_v2, a_v3]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := a_rec (k+4) (by omega)
      simp at h
      rw [h, ih (k+3) (by omega) (by omega), ih (k+2) (by omega) (by omega), ih (k+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 1500000 in
open PowerSeries in
theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, eq_mul_inv_iff_mul_eq (by simp)]
  ext (_|_|_|_|k) <;>
    simp [a_v1, a_v2, a_v3, pow_succ,mul_add,mul_sub,sub_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := a_rec (k+4) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250757Helpers

open OMA.S_oeis_a250757 OMAA250757Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250757.main :=
  ⟨a_rec, gf_eq, closed0⟩
