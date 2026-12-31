import OMAStatements.S_oeis_a208689

-- Adapted from the transfer-matrix proof. Prefixing a row moves the
-- weight on the first two rows forward by one place.
open OMA.S_oeis_a208689 PowerSeries Finset

abbrev R := Fin 3 → Bool
abbrev good (r : R) := (r 0,r 1,r 2) ∉ [(false, true, true), (true, false, true)]
abbrev tri (r s t : R) := ∀ j, (r j,s j,t j) ∉ [(false, false, false), (false, false, true)]

abbrev valid {n : ℕ} (x : Fin n → R) :=
  (∀ i, good (x i)) ∧ ∀ i : Fin (n-2),
    tri (x ⟨i,by omega⟩) (x ⟨i+1,by omega⟩) (x ⟨i+2,by omega⟩)

lemma total (n) : a n = ∑ x : Fin n → R, if valid x then 1 else 0 := by
  have e : {x : Fin 3 → Fin n → Bool // IsCounted n x} ≃ {x : Fin n → R // valid x} := by
    refine Equiv.subtypeEquiv (Equiv.piComm _) fun x => ?_
    constructor
    · exact fun h => ⟨h.2 0 (by decide),fun j i => h.1 i j (by omega)⟩
    · rintro ⟨u,v⟩
      refine ⟨fun i j hj => v ⟨j,by omega⟩ i,?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact u
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]

abbrev W {n : ℕ} (x : Fin (n+2) → R) := (∀ i, good (x i)) ∧
  ∀ i : Fin n, tri (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

def count (n : ℕ) (f : R → R → ℕ) :=
  ∑ x : Fin (n+2) → R, if W x then f (x 0) (x 1) else 0

lemma start (n : ℕ) : a (n+2) = count n 1 := by rw [total]; rfl

def P (f : R → R → ℕ) (s t : R) := ∑ r, if good r ∧ tri r s t then f r s else 0

lemma step (n : ℕ) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e (r : R) : W (Fin.cons r x : Fin (n+3) → R) ↔ (good r ∧ tri r (x 0) (x 1)) ∧ W x := by
    simp only [W, Fin.forall_fin_succ (n:=n+2), Fin.forall_fin_succ (n:=n),
      Fin.cons_zero,Fin.castSucc_zero,← Fin.succ_castSucc,Fin.cons_succ,Fin.succ_zero_eq_one]
    exact and_and_and_comm
  change (∑ r, if W (Fin.cons r x : Fin (n+3) → R) then f r (x 0) else 0) = _
  by_cases h : W x
  · simp only [e,iff_true_intro h,and_true,if_true,P]
  · simp only [e,h,and_false,if_false,sum_const_zero]

lemma v1 : a 1 = 6 := by rw [total]; decide +kernel
lemma v2 : a 2 = 36 := by simp only [start]; decide +kernel
lemma v3 : a 3 = 78 := by simp only [start,step]; decide +kernel
lemma v4 : a 4 = 282 := by simp only [start,step]; decide +kernel

lemma recA (k : ℕ) : a (k+5)+3*a (k+2) = 2*a (k+4)+4*a (k+3) := by
  have h : ∀ u ∈ (univ : Finset R), ∀ v ∈ (univ : Finset R), good u → good v → (P (P (P (1 : R → R → ℕ)))) u v+3*(1 : R → R → ℕ) u v = 2*(P (P (1 : R → R → ℕ))) u v+4*(P (1 : R → R → ℕ)) u v := by decide +kernel
  simp only [start,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    exact h _ (mem_univ _) _ (mem_univ _) (hx.1 0) (hx.1 1)
  · simp

lemma rel (k : ℕ) : a (k+4)+3*a (k+1) = 2*a (k+3)+4*a (k+2) := by
  cases k with
  | zero => norm_num [v1,v2,v3,v4]
  | succ k => exact recA k

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208689.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|k) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (rel k)
    push_cast at e
    linarith
  · rintro (_|n) h
    · omega
    clear h
    rw [zpow_neg,zpow_natCast]
    field_simp
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _|_|_|k
      · rw [v1]; push_cast; grind
      · rw [v2]; push_cast; grind
      · rw [v3]; push_cast; grind
      have e := congrArg (Nat.cast : ℕ → ℝ) (rel k)
      push_cast at e
      have j := ih k (by omega)
      have h := ih (k+1) (by omega)
      have t := ih (k+2) (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at j h t ⊢
      grind
