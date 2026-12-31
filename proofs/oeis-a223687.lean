import OMAStatements.S_oeis_a223687

-- Adapted from the existing graph walk proof. Extend at the bottom
-- and transfer the weight of that row to the preceding row.
open OMA.S_oeis_a223687 Finset PowerSeries

abbrev R := Fin 16 × Fin 16 × Fin 16

def N (x : Fin 16) : Finset (Fin 16) :=
  match x.val with
  | 0 => {1, 7, 8}
  | 1 => {0, 2, 9}
  | 2 => {1, 3, 10}
  | 3 => {2, 4, 11}
  | 4 => {3, 5, 12}
  | 5 => {4, 6, 13}
  | 6 => {5, 7, 14}
  | 7 => {0, 6, 15}
  | 8 => {0, 10, 14}
  | 9 => {1, 11, 15}
  | 10 => {2, 8, 12}
  | 11 => {3, 9, 13}
  | 12 => {4, 10, 14}
  | 13 => {5, 11, 15}
  | 14 => {6, 8, 12}
  | 15 => {7, 9, 13}
  | _ => ∅

lemma memN : ∀ x y, y ∈ N x ↔ adj x y := by decide +kernel

lemma fil (x) : N x = univ.filter (adj x) := by ext; simp [memN]

abbrev W {n : ℕ} (x : Fin (n+1) → R) :=
  (∀ j, hrow (x j)) ∧ (∀ i : Fin n, ok (x i.castSucc) (x i.succ))

def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if W x then f (x (Fin.last n)) else 0

lemma total (n : ℕ) : a (n+1) = count n 1 := by
  rw [a,card_filter]
  refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  have e : (∀ i j : Fin (n+1), j.val = i.val+1 → ok (x i) (x j)) ↔
      ∀ i : Fin n, ok (x i.castSucc) (x i.succ) := by
    refine ⟨fun h i => h _ _ rfl,fun h i j d => ?_⟩
    let k : Fin n := ⟨i,by omega⟩
    rw [show j = k.succ from Fin.ext d]
    exact h k
  exact and_congr_right' e

-- Use the last two entries to restrict the two leading choices.
def P (f : R → ℕ) (r : R) :=
  ∑ a ∈ N r.2.1, ∑ b ∈ N r.2.2, if b ∈ N a then ∑ c ∈ N b, f (a,b,c) else 0

lemma step (n : ℕ) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e (r : R) : W (Fin.snoc x r : Fin (n+2) → R) ↔ W x ∧ hrow r ∧ ok (x (Fin.last n)) r := by
    simp only [W,Fin.forall_fin_succ' (n := n+1), Fin.forall_fin_succ' (n := n),
      Fin.succ_castSucc,Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc]
    tauto
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
  by_cases h : W x
  · simp only [e,iff_true_intro h,true_and,if_true,P,fil,sum_filter,
      Fintype.sum_prod_type,mem_filter,mem_univ,hrow,ok,ite_sum_zero]
    refine sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> grind
  · simp only [e,h,false_and,if_false,sum_const_zero]

lemma base (f) : count 0 f = ∑ a, ∑ b ∈ N a, ∑ c ∈ N b, f (a,b,c) := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [hrow,fil,sum_filter,Fintype.sum_prod_type,ite_and,ite_sum_zero]
  simp [W,hrow,ite_and]

set_option maxHeartbeats 1800000 in
lemma vals : a 1 = 144 ∧ a 2 = 2304 ∧ a 3 = 37008 := by
  simp only [total,step,base]
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma recA (k : ℕ) : a (k+3)+127*a (k+1) = 24*a (k+2) := by
  rcases k with _|k
  · obtain ⟨v1,v2,v3⟩ := vals; norm_num [v1,v2,v3]
  have h : ∀ b, ∀ c ∈ N b, P (P (P 1)) (0,b,c)+127*P 1 (0,b,c) = 24*P (P 1) (0,b,c) := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    exact h _ _ ((memN _ _).mpr (hx.1 (Fin.last k)).2)
  · simp

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223687.main := by
  obtain ⟨v1,v2,_⟩ := vals
  constructor
  · ring_nf
    ext (_|_|_|n) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA n)
    push_cast at e
    linarith
  · rintro (_|n) h
    · omega
    clear h
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    rw [eq_div_iff (by positivity)]
    induction n using Nat.twoStepInduction with
    | zero => rw [v1]; push_cast; grind
    | one => rw [v2]; push_cast; grind
    | more n h j =>
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA n)
      push_cast at e
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at h j ⊢
      grind
