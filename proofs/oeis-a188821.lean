import OMAStatements.S_oeis_a188821

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a188821 Finset PowerSeries
private abbrev R := Fin 6 → Fin 2
private abbrev Edge (u v : R) :=
  ∀ j : Fin 5, v j.castSucc ≤ u j.succ ∧ v j.succ ≤ u j.castSucc

private abbrev Walk {n : ℕ} (x : Fin (n+1) → R) :=
  ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

private def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

private def P (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

-- Removing the first row transfers its weight to the next.
private lemma step (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (P f) := by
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

private lemma single (f : R → ℕ) : count 0 f = ∑ s, f s := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [Walk]


lemma equivEdge (u v : R) : BlockOK u v ↔ Edge u v := by
  constructor
  · intro h k
    have := h k.castSucc k.succ (Or.inl rfl)
    have := h k.succ k.castSucc (Or.inr rfl)
    omega
  · intro h a b g
    rcases g with g|g
    · let k : Fin 5 := ⟨a,by omega⟩
      rw [show b = k.succ from Fin.ext g]
      have p : v k.succ ≤ u a := (h k).2
      omega
    · let k : Fin 5 := ⟨b,by omega⟩
      rw [show a = k.succ from Fin.ext g]
      have p : v b ≤ u k.succ := (h k).1
      omega
lemma walks {n : ℕ} (x : Fin (n+1) → R) :
    (∀ i j : Fin (n+1), j.val = i.val + 1 → BlockOK (x i) (x j)) ↔ Walk x := by
  simp only [equivEdge]
  refine ⟨fun h i => h _ _ rfl,fun h i j d => ?_⟩
  let k : Fin n := ⟨i,by omega⟩
  rw [show j = k.succ from Fin.ext d]
  exact h k

lemma total (n : ℕ) : a (n+1) = count n 1 := by
  have e : {x : Fin (n+1) → R // Good x} ≃ {x : Fin (n+1) → R // Walk x} :=
    Equiv.subtypeEquivRight walks
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rfl

set_option maxHeartbeats 1200000 in
lemma recA (n : ℕ) : a (n+6)+3*a (n+4) = 3*a (n+5)+a (n+3) := by
  rcases n with _|n
  · simp only [total,step,single]; decide +kernel
  have h : ∀ r ∈ (univ : Finset R), (P (P (P (P (P (P 1)))))) r+3*(P (P (P (P 1)))) r = 3*(P (P (P (P (P 1))))) r+(P (P (P 1))) r := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact h _ (mem_univ _)
  · simp

lemma vals : a 1 = 64 ∧ a 2 = 441 ∧ a 3 = 1296 ∧ a 4 = 2704 ∧ a 5 = 4624 := by
  simp only [total,step,single]
  decide +kernel

lemma closed (n : ℕ) : (a (n+3) : ℤ) = 256*((n+3:ℕ):ℤ)^2 - 384*((n+3:ℕ):ℤ) + 144 := by
  obtain ⟨_,_,v3,v4,v5⟩ := vals
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _|_|_|k
    · norm_num [v3]
    · norm_num [v4]
    · norm_num [v5]
    have e := congrArg (Nat.cast : ℕ → ℤ) (recA k)
    push_cast at e
    rw [ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)] at e
    push_cast at e ⊢
    linear_combination e

theorem OMA.solution : type_of% @OMA.S_oeis_a188821.main := by
  obtain ⟨v1,v2,v3,v4,v5⟩ := vals
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|_|_|k) h <;> first | omega | (have := recA k; simp [Nat.add_assoc]; omega)
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|_|_|n) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4,v5] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA n)
    push_cast at e
    linarith
  · rintro (_|_|_|n) h <;> first | omega | exact closed n
