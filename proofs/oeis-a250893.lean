import OMAStatements.S_oeis_a250893

open OMA.S_oeis_a250893 PowerSeries

abbrev S := Fin 4 → Fin 3

instance : DecidableRel BlockOK := fun _ _ => by unfold BlockOK; infer_instance
instance {L} : DecidablePred (@Good L) := fun _ => by unfold Good; infer_instance

def V : ℕ → S → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t, if BlockOK s t then V n t else 0

theorem card_start (n : ℕ) (s : S) :
    Fintype.card {x : Fin (n + 1) → S // Good x ∧ x 0 = s} = V n s := by
  induction n generalizing s with
  | zero =>
    simp only [V]
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun _ => s, fun i j h => by omega, rfl⟩,
      fun ⟨x, _, h0⟩ => Subtype.ext <| funext fun i => by simpa [show i = 0 from Fin.ext (by omega)] using h0⟩
  | succ n ih =>
    have e : {x : Fin (n + 2) → S // Good x ∧ x 0 = s} ≃
        {y : Fin (n + 1) → S // Good y ∧ BlockOK s (y 0)} :=
      { toFun := fun ⟨x, hx, h0⟩ => ⟨Fin.tail x,
          fun i j h => hx i.succ j.succ (by simp [h]),
          h0 ▸ hx 0 (Fin.succ 0) rfl⟩
        invFun := fun ⟨y, hy, h0⟩ => ⟨Fin.cons s y, fun i j h => (by
          cases i using Fin.cases with
          | zero =>
            obtain rfl : j = Fin.succ 0 := Fin.ext (by simpa using h)
            exact h0
          | succ i =>
            cases j using Fin.cases with
            | zero => simp at h
            | succ j => exact hy i j (by simpa using h)), rfl⟩
        left_inv := fun ⟨x, _, h0⟩ => Subtype.ext <| funext <| Fin.cases h0.symm fun _ => rfl
        right_inv := fun ⟨_, _, _⟩ => Subtype.ext <| funext fun _ => rfl }
    simp only [V]
    rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]
    have h1 : ∀ t, (if BlockOK s t then V n t else 0) =
        ∑ y : Fin (n + 1) → S, if y 0 = t then (if Good y ∧ BlockOK s (y 0) then 1 else 0) else 0 := by
      intro t
      rw [← ih t, Fintype.card_subtype, Finset.card_filter]
      split_ifs with ht
      · exact Finset.sum_congr rfl fun y _ => by by_cases h : y 0 = t <;> simp [h, ht]
      · symm; exact Finset.sum_eq_zero fun y _ => by by_cases h : y 0 = t <;> simp [h, ht]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp

theorem a_eq (n : ℕ) : a n = ∑ s, V n s := by
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp_rw [← card_start n, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Good x <;> simp [h]

theorem V_rec (n : ℕ) (s : S) :
    V (n + 10) s + 60 * V (n + 8) s + 255 * V (n + 6) s + 116 * V (n + 4) s =
    12 * V (n + 9) s + 162 * V (n + 7) s + 234 * V (n + 5) s + 24 * V (n + 3) s := by
  induction n generalizing s with
  | zero => revert s; decide +kernel
  | succ n ih =>
    have hV : ∀ k, V (n + 1 + k) s = ∑ t, if BlockOK s t then V (n + k) t else 0 :=
      fun k => by rw [Nat.succ_add]; rfl
    simp only [hV, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> linarith [ih t]

lemma recN (n : ℕ) :
    a (n+10) + 60*a (n+8) + 255*a (n+6) + 116*a (n+4) =
    12*a (n+9) + 162*a (n+7) + 234*a (n+5) + 24*a (n+3) := by
  simp only [a_eq,Finset.mul_sum,← Finset.sum_add_distrib,V_rec]

set_option maxHeartbeats 3200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250893.main := by
  have init : a 1 = 403 ∧ a 2 = 1325 ∧ a 3 = 4388 ∧ a 4 = 14196 ∧ a 5 = 44525 ∧ a 6 = 136509 ∧ a 7 = 412006 ∧ a 8 = 1231112 ∧ a 9 = 3657629 := by
    simp only [a_eq]
    decide +kernel
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := init
  have h := recN
  generalize a = f at *
  refine ⟨fun n hn => ?_,?_,?_⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h n
    try simp only [Nat.add_assoc,Nat.reduceAdd] at this
    simp
    omega
  · rw [G,PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',v1,v2,v3,v4,v5,v6,v7,v8,v9] <;> try norm_num
    have e := h n
    qify at e
    linear_combination e
  · intro n hn
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _|_|_|_|_|_|_|_|_|_|n
    all_goals try solve | omega | norm_num [v1,v2,v3,v4,v5,v6,v7,v8,v9]
    have e := h n
    qify at e
    try simp only [Nat.add_assoc,Nat.reduceAdd] at e
    simp (disch := omega) only [ih] at e
    push_cast at *
    linear_combination e
