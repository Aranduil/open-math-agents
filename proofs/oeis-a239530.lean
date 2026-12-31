import OMAStatements.S_oeis_a239530

-- Source: https://oeis.org/A239530 (R. H. Hardin and Colin Barker)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/24764
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a239530.lean
-- The two-column path encoding follows the upstream proof.
open OMA.S_oeis_a239530 PowerSeries Finset
private abbrev R := Fin 2 → Fin 3
private abbrev ok (p : R) := p 0≠p 1
private abbrev near {n} (x : Fin n → R) (i : Fin n) (j : Fin 2) :=
  ∃ k,(k.val+1=i.val ∨ i.val+1=k.val) ∧ x k j=x i j
private abbrev path {n} (p : R) (x : Fin n → R) :=
  (∀ i,ok (x i)) ∧ ∀ i j,(i.val=0 ∧ p j=x i j) ∨ near x i j

private lemma condIff {n} (x : Fin n → R) :
    Cond x ↔ (∀ i,ok (x i)) ∧ ∀ i j,near x i j := by
  simp [Cond,Fin.forall_fin_succ,ok,near]
  grind

private lemma first {n} (x : Fin (n+1) → R) (h : ok (x 0)) :
    RowMajorNew x ↔ x 0= ![0,1] := by
  have z0 : (0 : Fin (n+1)).val=0 := rfl
  have c : x 0 0 ≠ x 0 1 := h
  have e : x 0= ![0,1] ↔ x 0 0=0 ∧ x 0 1=1 := by
    simp [funext_iff,Fin.forall_fin_succ]
  rw [e]
  constructor
  · intro z
    have a := z 0 0 0
    have b := z 0 1 1
    grind
  rintro ⟨a,b⟩ i j v t
  by_cases h0 : v=0
  · exact ⟨0,0,by grind,by grind⟩
  exact ⟨0,1,by grind,by grind⟩

-- The dummy row has neither position in common with the initial row.
private lemma init {n} (x : Fin (n+1) → R) :
    Cond x ∧ RowMajorNew x ↔ x 0= ![0,1] ∧ path ![1,0] x := by
  rw [condIff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨(first x (a 0)).mp c,a,fun i j => Or.inr (b i j)⟩
  rintro ⟨u,a,b⟩
  refine ⟨⟨a,?_⟩,(first x (a 0)).mpr u⟩
  intro i j
  rcases b i j with ⟨h,d⟩|g
  · rw [show i=0 from Fin.ext h,u] at d
    fin_cases j <;> contradiction
  exact g

private abbrev fits (p q r : R) := ok q ∧ ∀ j,p j=q j ∨ q j=r j
private lemma step {n} (p q r : R) (x : Fin n → R) :
    path p (Fin.cons q (Fin.cons r x)) ↔ fits p q r ∧ path q (Fin.cons r x) := by
  simp only [path,near,fits,Fin.forall_fin_succ (n:=n+1),Fin.exists_fin_succ (n:=n+1),
    Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,Nat.add_right_cancel_iff]
  have h (j : Fin 2) : (∃ k : Fin (n+1),0=k.val ∧ (Fin.cons r x : Fin (n+1) → R) k j=q j) ↔ q j=r j := by
    simp [Fin.val_eq_zero_iff,eq_comm]
  simp only [Nat.add_one_ne_zero,false_and,false_or,or_false,
    true_and,h]
  grind

private def Q : ℕ → R → R → ℕ
  | 0,p,q => if ok q ∧ p=q then 1 else 0
  | n+1,p,q => ∑ r ∈ univ.filter (fits p q),Q n q r
private lemma ways (n : ℕ) (p q : R) : Q n p q =
    ∑ x : Fin n → R,if path p (Fin.cons q x) then 1 else 0 := by
  induction n generalizing p q with
  | zero => simp [Q,path,near,funext_iff]
  | succ n ih =>
    rw [Q,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [ih,ite_sum_zero]
    refine sum_congr rfl fun x _ => ?_
    rw [← ite_and]
    exact if_congr (step p q r x).symm rfl rfl

private lemma total (n : ℕ) : a n=Q n ![1,0] ![0,1] := by
  rw [a,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,sum_eq_single ![0,1],ways]
  · refine sum_congr rfl fun x _ => ?_
    exact if_congr ((init (Fin.cons ![0,1] x)).trans (and_iff_right rfl)) rfl rfl
  · intro p _ h
    exact sum_eq_zero fun x _ => if_neg (fun t => h ((init (Fin.cons p x)).mp t).1)
  simp

private instance (priority:=high) (s : Finset R) (F : R → Prop) [DecidablePred F] :
    Decidable (∀ p ∈ s,F p) := Finset.decidableDforallFinset

private lemma recQ (n : ℕ) (p q : R) (hp : p ∈ univ) (hq : q ∈ univ) :
    Q (n+3) p q + 3*Q n p q=2*Q (n+2) p q + 4*Q (n+1) p q := by
  induction n generalizing p q with
  | zero => revert p q;decide +kernel
  | succ n ih =>
    have e (i : ℕ) : Q i.succ p q=∑ r ∈ univ.filter (fits p q),Q i q r := by rw [Q]
    simp only [Nat.succ_add,e,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun r _ => ih _ _ hq (mem_univ _)

private lemma vals : a 0=0 ∧ a 1=1 ∧ a 2=1 := by simp only [total]; decide +kernel
private lemma recA (n : ℕ) : a (n+3)+3*a n = 2*a (n+2)+4*a (n+1) := by
  simp only [total]
  exact recQ n _ _ (mem_univ _) (mem_univ _)

/-- The factor (1−3X) in the generating function makes the inhomogeneous
second-order recurrence geometric. It also works from n = 0. -/
private lemma pair (n : ℕ) : a (n+2) + a (n+1) = a n + 2 * 3^n := by
  induction n with
  | zero => simp [vals]
  | succ n ih =>
    change a (n+3) + a (n+2) = a (n+1) + 2 * 3^(n+1)
    have := recA n
    rw [pow_succ]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a239530.main := by
  constructor
  · have h₃ : a 3 = 6 := by rw [total]; decide +kernel
    ring_nf
    ext (_|_|_|_|k) <;>
      simp [vals,h₃,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> try norm_num
    have e := congrArg (Nat.cast (R:=ℚ)) (recA (k+1))
    push_cast at e
    linear_combination e
  intro n hn
  clear hn
  rw [zpow_neg,zpow_natCast]
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  induction n using Nat.twoStepInduction with
  | zero | one => norm_num [vals] <;> ring_nf <;> rw [s] <;> ring
  | more k a₀ a₁ =>
    have e := congrArg (Nat.cast (R:=ℝ)) (pair k)
    push_cast at e
    rw [a₀,a₁] at e
    have r (x : ℝ) (u : x^2=4-2*x) : x^(k+2)=4*x^k-2*x^(k+1) := by
      rw [pow_add, u, pow_succ]; ring
    rw [r (-1+Real.sqrt 5) (by linear_combination s),r (-1-Real.sqrt 5) (by linear_combination s)]
    simp only [pow_add] at e ⊢
    linear_combination e
