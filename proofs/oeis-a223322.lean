import OMAStatements.S_oeis_a223322

-- Adapted from the previous proof. Keep the weight on the last column,
-- so extending a walk preserves its specified initial entry.
open OMA.S_oeis_a223322 PowerSeries Finset

abbrev R := Fin 2 → Fin 12
instance : DecidableRel edge := fun a b => by unfold edge; infer_instance
lemma symmE : ∀ a b, edge a b → edge b a := by decide +kernel
abbrev ok (r s : R) := ∀ a b : Fin 2, a.val ≥ b.val → edge (r a) (s b)

abbrev W {n : ℕ} (x : Fin (n+1) → R) := (∀ i : Fin n, ok (x i.castSucc) (x i.succ)) ∧ x 0 0 = 0

def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if W x then f (x (Fin.last n)) else 0

lemma total (n : ℕ) : a (n+1) = count n 1 := by
  have e : {x : Fin 2 → Fin (n+1) → Fin 12 // Good x} ≃ {x : Fin (n+1) → R // W x} := by
    refine Equiv.subtypeEquiv (Equiv.piComm _) fun x => ?_
    constructor
    · rintro ⟨h,g⟩
      refine ⟨fun i a b hab => h (a,i.castSucc) (b,i.succ) ?_,g (by omega)⟩
      by_cases ab : a = b
      · exact Or.inl ⟨ab,Or.inr rfl⟩
      have ne : a.val ≠ b.val := fun h => ab (Fin.ext h)
      have d : a.val = b.val+1 := by omega
      exact Or.inr ⟨by simp only [Fin.val_succ,Fin.val_castSucc]; omega,Or.inl d⟩
    · rintro ⟨h,g⟩
      refine ⟨fun p q hp => ?_,fun _ => g⟩
      have step (p q : Fin 2 × Fin (n+1)) (e : q.2.val = p.2.val+1) (d : p.1.val ≥ q.1.val) : edge (x p.1 p.2) (x q.1 q.2) := by
        let k : Fin n := ⟨p.2,by omega⟩
        rw [show q.2 = k.succ from Fin.ext e]
        exact h k p.1 q.1 d
      unfold Adj at hp
      by_cases he : q.2.val = p.2.val + 1
      · exact step p q he (by omega)
      · exact symmE _ _ (step q p (by omega) (by omega))
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rfl

def P (f : R → ℕ) (r : R) := ∑ s, if ok r s then f s else 0

lemma step (n : ℕ) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e (r : R) : W (Fin.snoc x r : Fin (n+2) → R) ↔ W x ∧ ok (x (Fin.last n)) r := by
    simp only [W,Fin.forall_fin_succ' (n := n+1), Fin.forall_fin_succ' (n := n),
      Fin.succ_castSucc,Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc,Fin.snoc_apply_zero]
    tauto
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
  by_cases h : W x
  · simp only [e,iff_true_intro h,true_and,if_true,P]
  · simp only [e,h,false_and,if_false,sum_const_zero]

lemma base (f) : count 0 f = ∑ r, if r 0 = 0 then f r else 0 := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [W]

set_option maxHeartbeats 1100000 in
lemma recA (n : ℕ) : a (n+3) = 13*a (n+2) := by
  have h : ∀ u ∈ (univ : Finset R), P (P 1) u = 13*P 1 u := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact h _ (mem_univ _)
  · simp

lemma v1 : a 1 = 12 := by simp only [total,base]; decide +kernel
lemma v2 : a 2 = 125 := by simp only [total,step,base]; decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a223322.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|n) h <;> first | omega | exact recA n
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|n) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA n)
    push_cast at e
    linarith
  · rintro (_|_|n) h <;> try omega
    clear h
    induction n with
    | zero => norm_num [v2]
    | succ n ih => rw [recA n,ih]; change 13*(125*13^n) = 125*13^(n+1); ring
