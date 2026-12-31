import OMAStatements.S_oeis_a200791

open OMA.S_oeis_a200791 Finset

-- A threshold t is the number of letters above the preceding letter.
-- The extra bit records whether the previous step was an ascent.
private def ok {m : ℕ} : (n : ℕ) → Bool → ℕ → (Fin n → Fin m) → Bool
  | 0,_,_,_ => true
  | n+1,b,t,x =>
    let j := (x 0).rev.val
    let c := decide (j < t)
    (!(b && c)) && ok n c j (Fin.tail x)

private def F (m n : ℕ) (b : Bool) (t : ℕ) : ℚ :=
  ∑ x : Fin n → Fin m, if ok n b t x then 1 else 0
private def G (m n : ℕ) := F m n false 0

private lemma bridge (k : ℕ) (hk : 1 ≤ k) : (a k : ℚ) = G (k+1) 9 := by
  have E (n : ℕ) (x : Fin (n+2) → Fin (k+1)) :
      ok (n+2) false 0 x = true ↔ ∀ i : Fin n,
        ¬(x i.castSucc.castSucc < x i.castSucc.succ ∧ x i.castSucc.succ < x i.succ.succ) := by
    induction n with
    | zero => simp [ok]
    | succ n ih =>
      rw [Fin.forall_fin_succ]
      simp only [Fin.castSucc_zero, Fin.succ_castSucc]
      have t := ih (Fin.tail x)
      simp [ok,Fin.tail] at t ⊢
      exact and_congr (by omega) t
  rw [a,if_neg (by omega),Fintype.card_subtype,G,F,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  have e : ok 9 false 0 x = true ↔ isValid k x := E 7 x
  by_cases h : isValid k x <;> simp [e,h]

private lemma step (m n : ℕ) (b : Bool) (t : ℕ) :
    F m (n+1) b t = ∑ j : Fin m,
      if j.val < t then (if b then 0 else F m n true j.val) else F m n false j.val := by
  rw [F,← (Fin.consEquiv (fun _ => Fin m)).sum_comp,Fintype.sum_prod_type,← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  change (∑ x : Fin n → Fin m, if ok (n+1) b t (Fin.cons j.rev x) then (1 : ℚ) else 0) = _
  cases b <;> by_cases h : j.val < t <;> simp [ok,h,F]

private lemma inc (m n t : ℕ) (b : Bool) (h : t < m) :
    F m (n+1) b (t+1) = F m (n+1) b t + (if b then 0 else F m n true t) - F m n false t := by
  rw [step,step,add_sub_assoc]
  let j : Fin m := ⟨t,h⟩
  rw [← Fintype.sum_ite_eq' j (fun _ => (if b then 0 else F m n true t) - F m n false t),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : i = j
  · subst i
    simp [j]
  have z : i.val ≠ t := fun e => a (Fin.ext e)
  simp [show i.val < t+1 ↔ i.val < t by omega,a]

-- For each threshold, split the binomial sum into three residue classes.
private def term (m t n j : ℕ) : ℚ :=
  if j ≤ n then (t.choose j : ℚ) * G m (n-j) else 0
private def H (m t n r : ℕ) := ∑ i ∈ range (n+1), term m t n (3*i+r)

private lemma pas (m t n j : ℕ) :
    term m (t+1) (n+1) (j+1) = term m t (n+1) (j+1) + term m t n j := by
  by_cases h : j ≤ n <;> simp [term,h,Nat.choose_succ_succ,add_mul,add_comm]

private lemma shift (m t n r : ℕ) :
    H m (t+1) (n+1) (r+1) = H m t (n+1) (r+1) + H m t n r := by
  simp only [H,← Nat.add_assoc,pas,sum_add_distrib]
  congr 1
  rw [sum_range_succ]
  simp [term,show ¬3*(n+1)+r ≤ n by omega]

private lemma wrap (m t n : ℕ) :
    H m (t+1) (n+1) 0 = H m t (n+1) 0 + H m t n 2 := by
  unfold H
  rw [sum_range_succ',sum_range_succ' (n:=n+1)]
  simp only [Nat.add_zero,show ∀ i : ℕ, 3*(i+1)=3*i+2+1 by intro i;omega,pas,sum_add_distrib,
    Nat.mul_zero,show ∀ a, term m a (n+1) 0=G m (n+1) by simp [term]]
  ring

private lemma calcF (m t n : ℕ) (h : t ≤ m) :
    F m n true t = H m t n 0 - H m t n 1 ∧ F m n false t = H m t n 0 - H m t n 2 := by
  induction t generalizing n with
  | zero =>
    have z : F m n true 0 = G m n := by cases n <;> simp [G,F,ok]
    rw [z]
    simp [H,sum_range_succ',term,G,Nat.choose_zero_succ,Nat.mul_succ]
  | succ t ih =>
    cases n with
    | zero => simp [F,H,term,G,ok]
    | succ n =>
      have ht : t < m := h
      rw [inc _ _ _ _ ht,inc _ _ _ _ ht,wrap,shift _ _ _ 0,shift _ _ _ 1]
      simp only [ite_true,Bool.false_eq_true,ite_false]
      obtain ⟨a,b⟩ := ih n (by omega)
      obtain ⟨c,d⟩ := ih (n+1) (by omega)
      constructor <;> linarith

private lemma core (m n : ℕ) : H m m (n+1) 0 = H m m (n+1) 1 := by
  apply sub_eq_zero.mp
  rw [← (calcF m m (n+1) le_rfl).1,step]
  exact sum_eq_zero fun i _ => by simp [i.isLt]

-- Separate out the single term of length n, so each recursive call
-- on the right has strictly smaller length.
private lemma posG (m n : ℕ) (h : 0 < n) :
    G m n = ∑ i ∈ range n, (term m m n (3*i+1) - term m m n (3*(i+1))) := by
  have z : H m m n 0 = H m m n 1 := by cases n with
    | zero => omega
    | succ k => exact core m k
  unfold H at z
  rw [sum_range_succ',sum_range_succ (f:=fun i => term m m n (3*i+1))] at z
  simp only [Nat.mul_zero,show term m m n 0=G m n by simp [term],
    show term m m n (3*n+1)=0 by simp [term,show ¬ 3*n+1 ≤ n by omega],add_zero] at z
  rw [sum_sub_distrib]
  exact eq_sub_of_add_eq (by rw [add_comm]; exact z)

private lemma nilG (m : ℕ) : G m 0 = 1 := by simp [G,F,ok]

open PowerSeries

private def P (n : ℕ) : ℚ := (99377*(n : ℚ)^9 + 1302669*(n : ℚ)^8 + 7310190*(n : ℚ)^7 + 22879962*(n : ℚ)^6 + 43605177*(n : ℚ)^5 + 51885981*(n : ℚ)^4 + 38081080*(n : ℚ)^3 + 16465788*(n : ℚ)^2 + 3801456*(n : ℚ) + 362880)/362880

set_option maxHeartbeats 6000000 in
private lemma value (n : ℕ) (h : 1 ≤ n) : (a n : ℚ) = P n := by
  rw [bridge n h]
  simp (disch := decide) [posG,term,sum_range_succ,nilG]
  norm_num [P,Nat.cast_choose_eq_descPochhammer_div,descPochhammer_succ_eval,Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200791.main := by
  refine ⟨?_,fun n h => ?_⟩
  · ring_nf
    ext n
    by_cases h : n ≤ 10
    · have z : a 0 = 0 := by simp [a]
      interval_cases n <;> simp (disch := decide) [z,value,P,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+11 := ⟨n-11,by omega⟩
    simp (disch := omega) [value,P,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    ring
  obtain ⟨k,rfl⟩ : ∃ k,n=k+11 := ⟨n-11,by omega⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  simp (disch := omega) [value,P]
  ring
