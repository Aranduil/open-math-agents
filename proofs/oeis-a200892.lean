import OMAStatements.S_oeis_a200892

open OMA.S_oeis_a200892 Finset

-- The threshold t is the preceding letter, initially the maximum.
-- The extra bit records whether the previous step was an ascent.
private def ok {m : ℕ} : (n : ℕ) → Bool → ℕ → (Fin n → Fin m) → Bool
  | 0,_,_,_ => true
  | n+1,b,t,x =>
    let j := (x 0).val
    let c := decide (t < j)
    (!(b && decide (j < t))) && ok n c j (Fin.tail x)

private def F (m n : ℕ) (b : Bool) (t : ℕ) : ℚ :=
  ∑ x : Fin n → Fin m, if ok n b t x then 1 else 0
private def G (m n : ℕ) := F (m+1) n false 0

private lemma bridge (k : ℕ) (hk : 1 ≤ k) : (a k : ℚ) = F (k+1) 9 false k := by
  have E (n : ℕ) (x : Fin (n+2) → Fin (k+1)) :
      ok (n+2) false k x = true ↔ ∀ i : Fin n,
        ¬(x i.castSucc.castSucc < x i.castSucc.succ ∧ x i.succ.succ < x i.castSucc.succ) := by
    have z (j : Fin (k+1)) : ¬ k < j.val := by omega
    induction n with
    | zero => simp [ok,z]
    | succ n ih =>
      rw [Fin.forall_fin_succ]
      simp only [Fin.castSucc_zero, Fin.succ_castSucc]
      have t := ih (Fin.tail x)
      simp [ok,Fin.tail,z] at t ⊢
      exact and_congr (by omega) t
  rw [a,if_neg (by omega),Fintype.card_subtype,F,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  have e : ok 9 false k x = true ↔ isValid k x := E 7 x
  by_cases h : isValid k x <;> simp [e,h]

private def D (k n t : ℕ) := F k n false t - F k n true t

private lemma step (k n : ℕ) (b : Bool) (t : ℕ) :
    F k (n+1) b t = ∑ j : Fin k,
      if t < j.val then F k n true j.val else
      if b ∧ j.val < t then 0 else F k n false j.val := by
  rw [F,← (Fin.consEquiv (fun _ => Fin k)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  change (∑ x : Fin n → Fin k, if ok (n+1) b t (Fin.cons j x) then (1 : ℚ) else 0) = _
  cases b <;> by_cases h : t < j.val <;> by_cases g : j.val < t <;> first | omega | simp [ok,h,g,F]

private lemma diffF (k n t : ℕ) :
    D k (n+1) t = ∑ j : Fin k, if j.val < t then F k n false j.val else 0 := by
  rw [D,step,step,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases g : j.val < t
  · simp [g,show ¬ t < j.val by omega]
  simp [g]

-- Extending the threshold by one letter adds the entire previous
-- count to D, and the new difference to the unrestricted count.
private lemma inc (k n t : ℕ) (h : t+1 < k) :
    D k (n+1) (t+1) = D k (n+1) t + F k n false t ∧
    F k (n+1) false (t+1) = F k (n+1) false t + D k n (t+1) := by
  constructor
  · rw [diffF,diffF,← Fintype.sum_ite_eq' (⟨t,by omega⟩ : Fin k) (fun _ => F k n false t),
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : i.val = t
    · simp [Fin.ext_iff,a]
    simp [Fin.ext_iff,a,show i.val < t+1 ↔ i.val < t by omega]
  rw [step,step,← Fintype.sum_ite_eq' (⟨t+1,h⟩ : Fin k) (fun _ => D k n (t+1)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : i.val = t+1
  · simp [Fin.ext_iff,a,D]
  simp [Fin.ext_iff,a,show t+1 < i.val ↔ t < i.val by omega]

private lemma atLast (k n : ℕ) :
    F (k+1) (n+1) false k = D (k+1) (n+1) k + F (k+1) n false k := by
  rw [D,step _ _ true,sum_eq_single (Fin.last k)]
  · simp
  · intro i _ h
    have l : i.val < k := by simp [Fin.ext_iff] at h; omega
    simp [l,show ¬ k < i.val by omega]
  simp

-- The two functions have Pascal expansions indexed by even and odd
-- choices. Their common coefficients count tails starting at zero.

private def term (m t n j : ℕ) : ℚ :=
  if j ≤ n then (t.choose j : ℚ) * G m (n-j) else 0
private def H (m t n r : ℕ) := ∑ i ∈ range (n+1), term m (t+i) n (2*i+r)

private lemma pas (m t n j : ℕ) :
    term m (t+1) (n+1) (j+1) = term m t (n+1) (j+1) + term m t n j := by
  by_cases h : j ≤ n <;> simp [term,h,Nat.choose_succ_succ,add_mul,add_comm]


private lemma shift (k t n : ℕ) :
    H k (t+1) (n+1) 1 = H k t (n+1) 1 + H k t n 0 := by
  have e (i : ℕ) : term k (t+1+i) (n+1) (2*i+1) =
      term k (t+i) (n+1) (2*i+1) + term k (t+i) n (2*i) := by
    rw [show t+1+i=t+i+1 by omega,pas]
  simp only [H,e,sum_add_distrib,Nat.add_zero]
  congr 1
  rw [sum_range_succ]
  simp [term,show ¬ 2*(n+1) ≤ n by omega]

private lemma wrap (k t n : ℕ) :
    H k (t+1) (n+1) 0 = H k t (n+1) 0 + H k (t+1) n 1 := by
  have e (i : ℕ) : term k (t+1+(i+1)) (n+1) (2*(i+1)) =
      term k (t+(i+1)) (n+1) (2*(i+1)) + term k (t+1+i) n (2*i+1) := by
    rw [show 2*(i+1)=2*i+1+1 by omega,show t+1+(i+1)=t+1+i+1 by omega,
      pas,show t+(i+1)=t+1+i by omega]
  unfold H
  rw [sum_range_succ',sum_range_succ' (n:=n+1)]
  simp only [Nat.add_zero,e,sum_add_distrib,Nat.mul_zero,
    show ∀ a,term k a (n+1) 0=G k (n+1) by simp [term]]
  ring

private lemma calcF (k t n : ℕ) (h : t ≤ k) :
    F (k+1) n false t = H k t n 0 ∧ D (k+1) n t = H k t n 1 := by
  induction t generalizing n with
  | zero =>
    have z : D (k+1) n 0 = 0 := by cases n <;> simp [D,F,ok]
    have e (i r : ℕ) : term k (0+(i+1)) n (2*(i+1)+r) = 0 := by
      simp [term,Nat.choose_eq_zero_of_lt (show i+1<2*(i+1)+r by omega)]
    rw [z]
    unfold H
    rw [sum_range_succ',sum_range_succ']
    simp only [e,sum_const_zero]
    simp [term,G]
  | succ t ih =>
    have p (j : ℕ) : D (k+1) j (t+1) = H k (t+1) j 1 := by
      cases j with
      | zero => simp [D,F,H,term,ok]
      | succ i => rw [(inc _ i t (by omega)).1,shift,(ih _ (by omega)).1,(ih _ (by omega)).2]
    refine ⟨?_,p _⟩
    cases n with
    | zero => simp [F,H,term,G,ok]
    | succ n => rw [(inc _ n t (by omega)).2,wrap,p,(ih _ (by omega)).1]

private lemma posG (k n : ℕ) (h : 0 < n) :
    G k n = H k k n 1 + H k k (n-1) 0 -
      ∑ i ∈ range n, term k (k+(i+1)) n (2*(i+1)) := by
  have z : H k k n 0 = H k k n 1 + H k k (n-1) 0 := by
    cases n with
    | zero => omega
    | succ j =>
      rw [← (calcF k k _ le_rfl).1,atLast,(calcF k k _ le_rfl).2,(calcF k k _ le_rfl).1,Nat.add_sub_cancel]
  rw [← z,H,sum_range_succ']
  simp [show term k k n 0 = G k n by simp [term],add_comm]

private lemma nilG (k : ℕ) : G k 0 = 1 := by simp [G,F,ok]

open PowerSeries

private def P (n : ℕ) : ℚ := (16*(n : ℚ)^9 + 4716*(n : ℚ)^8 + 67272*(n : ℚ)^7 + 339948*(n : ℚ)^6 + 870429*(n : ℚ)^5 + 1286649*(n : ℚ)^4 + 1149293*(n : ℚ)^3 + 614007*(n : ℚ)^2 + 180990*(n : ℚ) + 22680)/22680

set_option maxHeartbeats 6000000 in
private lemma value (n : ℕ) (h : 1 ≤ n) : (a n : ℚ) = P n := by
  rw [bridge n h,(calcF n n _ le_rfl).1]
  simp (disch := decide) [H,posG,term,sum_range_succ,nilG]
  norm_num [P,Nat.cast_choose_eq_descPochhammer_div,descPochhammer_succ_eval,Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200892.main := by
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
