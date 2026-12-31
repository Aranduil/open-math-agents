import OMAStatements.S_oeis_a184542

-- Proof of the formulas of OEIS A184542 (statement by @ivillar).
namespace OMAA184542Helpers

open OMA.S_oeis_a184542

/-- The lines of the array (the states of the transfer matrix are pairs of consecutive lines). -/
abbrev R := Fin 5 → Fin 2

instance (a b c a' b' c' : Fin 2) : Decidable (Lex3 a b c a' b' c') := by unfold Lex3; infer_instance

open Finset

-- Only three consecutive rows and columns enter a comparison.
abbrev block (u v w : R) (i j k : Fin 5) :=
  Lex3 (u i) (u j) (u k) (v i) (v j) (v k) ∧
  Lex3 (v i) (v j) (v k) (w i) (w j) (w k) ∧
  Lex3 (u i) (v i) (w i) (u j) (v j) (w j) ∧
  Lex3 (u j) (v j) (w j) (u k) (v k) (w k)

lemma windows {n} (f : Fin (n+2) → Fin (n+2) → Fin (n+2) → Prop) :
    (∀ i j k, j.val=i.val+1 → k.val=j.val+1 → f i j k) ↔
    ∀ i : Fin n, f i.castSucc.castSucc i.succ.castSucc i.succ.succ := by
  refine ⟨fun h i => h _ _ _ rfl rfl, ?_⟩
  intro h i j k a b
  let l : Fin n := ⟨i,by omega⟩
  rw [show j=l.succ.castSucc from Fin.ext a,show k=l.succ.succ from Fin.ext (by simp [l];omega)]
  exact h l

abbrev valid (u v w : R) := ∀ i : Fin 3,
  block u v w i.castSucc.castSucc i.succ.castSucc i.succ.succ

abbrev Walk {n : ℕ} (x : Fin (n+2) → R) :=
  ∀ i : Fin n, valid (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

lemma walk (n : ℕ) (x : Fin (n+2) → R) : Good x ↔ Walk x := by
  unfold Good
  rw [windows]
  exact forall_congr' fun i => windows (block (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ))

-- Weight each walk by the value at its last two rows.
def count (n : ℕ) (f : R → R → ℕ) :=
  ∑ x : Fin (n+2) → R, if Walk x then f (x (Fin.last n).castSucc) (x (Fin.last (n+1))) else 0

def push (f : R → R → ℕ) (r s : R) :=
  ∑ u, if valid r s u then f s u else 0

lemma count_succ (n : ℕ) (f : R → R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ : Fin (n+3) => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Fin.snocEquiv_apply,Fin.snoc_last,Fin.snoc_castSucc]
  have e (u : R) : Walk (Fin.snocEquiv (fun _ : Fin (n+3) => R) (u,x)) ↔
      Walk x ∧ valid (x (Fin.last n).castSucc) (x (Fin.last (n+1))) u := by
    simp only [Walk,Fin.snocEquiv_apply,Fin.forall_fin_succ' (n := n),Fin.snoc_castSucc,
      Fin.succ_castSucc, Fin.succ_last,Fin.snoc_last]
  simp only [e,push,ite_and,ite_sum_zero]

-- If the pair can be extended at all, a row of ones works.
lemma necessary (r s t : R) (h : valid r s t) : valid r s (fun _ => 1) := by
  intro i
  specialize h i
  simp only [block,Lex3] at *
  omega

def t : ℕ → R → R → ℕ
  | 0 => fun _ _ => 1
  | k+1 => fun r s => if valid r s (fun _ => 1) then push (t k) r s else 0

lemma grow (k : ℕ) : t (k+1) = push (t k) := by
  funext r s
  rw [t]
  dsimp only
  split_ifs with h
  · rfl
  · simp [push,show ∀ u, ¬valid r s u from fun u H => h (necessary _ _ _ H)]

lemma tally (i n : ℕ) : a (n+i) = count n (t i) := by
  induction i generalizing n with
  | zero =>
    rw [a,Nat.card_congr (Equiv.subtypeEquivRight (walk n)), Nat.card_eq_fintype_card,
      Fintype.card_subtype,card_filter,count,t]
  | succ i ih => rw [show n+i.succ = n+1+i by omega,ih,count_succ,grow]

def vals (i : ℕ) := ∑ r, ∑ s, t i r s

lemma a_eq (i : ℕ) : a i = vals i := by
  rw [← zero_add i,tally,count,vals,← (Fin.consEquiv (fun _ : Fin 2 => R)).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl (fun r _ => ?_)
  rw [← (Fin.consEquiv (fun _ : Fin 1 => R)).sum_comp, Fintype.sum_prod_type]
  simp [Walk,Fin.last,Fin.consEquiv,Fin.cons]
  rfl

set_option maxHeartbeats 6000000 in
theorem tab :
    (∀ r s, t 8 r s + 15*t 6 r s + 15*t 4 r s + t 2 r s =
      6*t 7 r s + 20*t 5 r s + 6*t 3 r s) ∧
    vals 1 = 147 ∧ vals 2 = 340 ∧ vals 3 = 631 ∧ vals 4 = 1048 ∧ vals 5 = 1627 ∧
    vals 6 = 2413 ∧ vals 7 = 3461 := by
  decide +kernel

lemma recNat (n : ℕ) : a (n+8)+15*a (n+6)+15*a (n+4)+a (n+2) =
    6*a (n+7) + 20*a (n+5) + 6*a (n+3) := by
  rw [tally 8,tally 6,tally 4,tally 2,tally 7,tally 5,tally 3]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs <;> simp [tab.1]

end OMAA184542Helpers

open OMA.S_oeis_a184542 OMAA184542Helpers PowerSeries in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184542.main := by
  have h0 := tab.2
  simp only [← a_eq] at h0
  have r : ∀ m : ℕ, 7 ≤ m → (a m : ℤ) = 6 * (a (m - 1) : ℤ) - 15 * (a (m - 2) : ℤ) + 20 * (a (m - 3) : ℤ) - 15 * (a (m - 4) : ℤ) + 6 * (a (m - 5) : ℤ) - (a (m - 6) : ℤ) := by
    intro m hm
    obtain ⟨_|k,rfl⟩ := Nat.exists_eq_add_of_le' hm
    · norm_num [h0]
    simp only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceSubDiff]
    have := recNat k
    omega
  refine ⟨r,?_,?_⟩
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ext (_|_|_|_|_|_|_|m) <;>
      simp [h0,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
        coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := congrArg (Int.cast : ℤ → ℚ) (r (m+7) (by omega))
    simp only [Nat.reduceSubDiff] at h
    push_cast at h
    linear_combination h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 7
    · interval_cases n <;> norm_num [h0]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have hr := congrArg (Int.cast : ℤ → ℚ) (r (k+7) (by omega))
      simp only [Nat.reduceSubDiff] at hr
      push_cast at hr
      rw [hr]
      simp (disch := omega) only [ih]
      push_cast
      ring
