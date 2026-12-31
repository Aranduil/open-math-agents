import OMAStatements.S_oeis_a223765

open OMA.S_oeis_a223765 Finset PowerSeries

private abbrev B := Fin 2
private abbrev R := Fin 3 → B
private abbrev S := Fin 3 → Fin 3

-- The run of ones is absent, meets the first position, or has
-- already ended when reading the column from bottom to top.
private def phase : List B → Fin 3
  | [] => 0
  | b::l => if b=1 then 1 else if (b::l).IsChain (· ≥ ·) then 0 else 2

private def addBit (a : B) (s : Fin 3) : Fin 3 :=
  if a=1 then 1 else if s=0 then 0 else 2

private theorem turn (a b : B) (l : List B) :
    Unimodal (a::b::l) ↔ Unimodal (b::l) ∧ (a ≤ b ∨ (b::l).IsChain (· ≥ ·)) := by
  have u (v : List B) : Unimodal v ↔
      ∃ m ≤ v.length, (v.take m).IsChain (· ≤ ·) ∧ (v.drop m).IsChain (· ≥ ·) := by
    constructor
    · rintro ⟨j,h⟩; exact ⟨j,by omega,h⟩
    · rintro ⟨j,h,p⟩; exact ⟨⟨j,by omega⟩,p⟩
  rw [u,u]
  constructor
  · rintro ⟨m,hm,p,q⟩
    rcases m with _|_|m
    · exact ⟨⟨0,Nat.zero_le _,.nil,q.tail⟩,Or.inr q.tail⟩
    · exact ⟨⟨0,Nat.zero_le _,.nil,q⟩,Or.inr q⟩
    · exact ⟨⟨m+1,by simp only [List.length_cons] at *; omega,p.tail,q⟩,
        Or.inl (List.isChain_cons_cons.mp p).1⟩
  · rintro ⟨⟨m,hm,p,q⟩,h|h⟩
    · refine ⟨m+1,by simp; omega,?_,q⟩
      cases m with
      | zero => exact .singleton _
      | succ m => exact List.isChain_cons_cons.mpr ⟨h,p⟩
    · exact ⟨1,by simp,.singleton _,h⟩

private theorem append (a : B) (l : List B) :
    (Unimodal (a::l) ↔ Unimodal l ∧ (a=0 ∨ phase l≠2)) ∧
    phase (a::l) = addBit a (phase l) := by
  cases l with
  | nil => fin_cases a <;> decide
  | cons b l =>
    rw [turn]
    fin_cases a <;> fin_cases b <;>
      simp [phase,addBit,List.isChain_cons_cons]

private abbrev Grid (n : ℕ) := Fin n → R
private abbrev push {n : ℕ} (r : R) (x : Grid n) : Grid (n+1) := Fin.cons r x

-- A line with intercept c meets row i at column ±(c-i).
private def dir (d : Bool) (z : ℤ) := if d then z else -z
private def line {n : ℕ} (d : Bool) (x : Grid n) (c : ℤ) :=
  if d then antidiag x c else diag x c

private theorem intercept {n : ℕ} (d : Bool) (x : Grid n) (c : ℤ) :
    line d x c = (List.finRange n).filterMap fun i : Fin n =>
      let j := dir d (c-i)
      if h : 0 ≤ j ∧ j < 3 then some (x i ⟨j.toNat,by omega⟩) else none := by
  cases d with
  | true => rfl
  | false =>
    unfold line
    simp only [Bool.false_eq_true,if_false,OMA.S_oeis_a223765.diag,dir,neg_sub]

private theorem more {n : ℕ} (d : Bool) (r : R) (x : Grid n) (c : ℤ) :
    line d (push r x) c = if h : 0 ≤ dir d c ∧ dir d c < 3 then
      r ⟨(dir d c).toNat,by omega⟩ :: line d x (c-1) else line d x (c-1) := by
  simp only [intercept,List.finRange_succ,List.filterMap_cons,List.filterMap_map,
    Function.comp_def,Fin.val_succ,Fin.val_zero,Nat.cast_zero,sub_zero,Nat.cast_add,
    Nat.cast_one,push,Fin.cons_succ,Fin.cons_zero,
    show ∀ i : ℤ, c-(i+1)=c-1-i by intro i; omega]
  split_ifs <;> rfl

private theorem front {n : ℕ} (d : Bool) (r : R) (x : Grid n) (j : Fin 3) :
    line d (push r x) (dir d j) = r j :: line d x (dir d j - 1) := by
  have h : dir d (dir d j) = j := by cases d <;> simp [dir]
  rw [more,dif_pos (by omega)]
  congr 2
  exact Fin.ext (by simp [h])

private def across {n : ℕ} (d : Bool) (P : List B → Prop) (x : Grid n) :=
  ∀ i : Fin n, ∀ j : Fin 3,P (line d x (i + dir d j))

private theorem cross {n : ℕ} (d : Bool) (P : List B → Prop) (drop : ∀ a l,P (a::l) → P l)
    (r : R) (x : Grid n) : across d P (push r x) ↔
      across d P x ∧ ∀ j : Fin 3,P (r j :: line d x (dir d j-1)) := by
  have e (i : Fin n) (j : Fin 3) :
      (↑i.succ:ℤ)+dir d j-1=(i:ℤ)+dir d j := by simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]; ring
  constructor
  · intro H
    constructor
    · intro i j
      have h := H i.succ j
      rw [more,e] at h
      split_ifs at h
      · exact drop _ _ h
      exact h
    · intro j
      simpa only [Fin.val_zero,Nat.cast_zero,zero_add,front] using H 0 j
  · rintro ⟨old,new⟩ i j
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.cast_zero,zero_add,front]
      exact new j
    | succ i =>
      let c : ℤ := i.succ + dir d j
      change P (line d (push r x) c)
      rw [more]
      split_ifs with h
      · let k : Fin 3 := ⟨(dir d c).toNat,by omega⟩
        have w : dir d k = c := by
          have g : (k.val:ℤ) = dir d c := Int.toNat_of_nonneg h.1
          rw [g]; cases d <;> simp [dir]
        simpa only [w] using new k
      · unfold c
        rw [e]; exact old i j

private theorem off {n : ℕ} (x : Grid n) :
    line false x (-3) = [] ∧ line true x (-1) = [] := by
  constructor <;> rw [intercept,List.filterMap_eq_nil_iff] <;>
    intro i _ <;> have hi : (0:ℤ) ≤ i.val := by positivity
  all_goals simp only [dir,Bool.false_eq_true,if_false,if_true]; rw [dif_neg (by omega)]

private abbrev Inc (l : List B) := l.IsChain (· ≤ ·)

private theorem along {n : ℕ} (r q : R) (x : Grid n) :
    across false Inc (push r (push q x)) ↔
      across false Inc (push q x) ∧ r 0 ≤ q 1 ∧ r 1 ≤ q 2 := by
  rw [cross _ _ (fun _ _ h => h.tail)]
  apply and_congr_right
  intro h
  have e : line false (push q x) (-1) = q 1 :: line false x (-2) := front false q x 1
  have u : line false (push q x) (-2) = [q 2] := (front false q x 2).trans
    (congrArg (List.cons _) (off x).1)
  have t : Inc (line false (push q x) (-1)) := h 0 1
  rw [e] at t
  constructor
  · intro a
    have v := a 0
    have w := a 1
    change Inc (r 0 :: line false (push q x) (-1)) at v
    change Inc (r 1 :: line false (push q x) (-2)) at w
    rw [e] at v
    rw [u] at w
    exact ⟨(List.isChain_cons_cons.mp v).1,(List.isChain_cons_cons.mp w).1⟩
  · rintro ⟨a,b⟩ j
    fin_cases j
    · change Inc (r 0 :: line false (push q x) (-1))
      rw [e]
      exact List.isChain_cons_cons.mpr ⟨a,t⟩
    · change Inc (r 1 :: line false (push q x) (-2))
      rw [u]
      exact List.isChain_cons_cons.mpr ⟨b,.singleton _⟩
    · change Inc (r 2 :: line false (push q x) (-3))
      rw [(off _).1]; exact .singleton _

private theorem acrossA {n : ℕ} (r q : R) (x : Grid n) :
    across true Unimodal (push r (push q x)) ↔ across true Unimodal (push q x) ∧
      (r 2=0 ∨ phase (line true (push q x) 1)≠2) := by
  rw [cross _ _ (fun a l h => ((append a l).1.mp h).1)]
  apply and_congr_right
  intro h
  have e : line true (push q x) 0 = [q 0] := (front true q x 0).trans
    (congrArg (List.cons _) (off x).2)
  have t : Unimodal (line true (push q x) 1) := h 0 1
  simp only [fun a l => (append a l).1]
  constructor
  · intro a; exact (a 2).2
  · intro a j
    fin_cases j
    · change Unimodal (line true (push q x) (-1)) ∧ (r 0=0 ∨ phase (line true (push q x) (-1)) ≠ 2)
      rw [(off _).2]; exact ⟨by decide,Or.inr (by decide)⟩
    · change Unimodal (line true (push q x) 0) ∧ (r 1=0 ∨ phase (line true (push q x) 0) ≠ 2)
      rw [e]
      have v : ∀ a b : B, Unimodal [b] ∧ (a=0 ∨ phase [b] ≠ 2) := by decide
      exact v _ _
    · exact ⟨t,a⟩

private def phaseRow {n : ℕ} (x : Grid n) : S := fun j => phase (List.ofFn fun i => x i j)
private abbrev Mark := S × Bool
private def state {n : ℕ} (x : Grid n) : Mark :=
  (phaseRow x,decide (phase (line true x 1)=2))
private abbrev fits (s : Mark) (r : R) :=
  Unimodal (List.ofFn r) ∧ (∀ j,r j=0 ∨ s.1 j≠2) ∧
    (r 0=0 ∨ s.1 1=1) ∧ (r 1=0 ∨ s.1 2=1) ∧ (r 2=0 ∨ s.2=false)
private def advance (s : Mark) (r : R) : Mark :=
  (fun j => addBit (r j) (s.1 j),decide (r 1=0 ∧ s.1 0=1))

private theorem col {n : ℕ} (r : R) (x : Grid n) (j : Fin 3) :
    (List.ofFn fun i => push r x i j) = r j :: List.ofFn fun i => x i j := by
  rw [List.ofFn_succ]; simp [push]

private theorem spec {n : ℕ} (r : R) (y : Grid (n+1)) :
    (good (push r y) ↔ good y ∧ fits (state y) r) ∧ state (push r y) = advance (state y) r := by
  obtain ⟨q,x,rfl⟩ : ∃ q : R,∃ x : Grid n, y = push q x := ⟨_,_,(Fin.cons_self_tail y).symm⟩
  have first (j : Fin 3) : phaseRow (push q x) j = 1 ↔ q j=1 := by
    rw [phaseRow,col,phase]
    split_ifs <;> simp_all
  constructor
  · have g {m : ℕ} (z : Grid m) : good z ↔
        (∀ i,Unimodal (List.ofFn (z i))) ∧ (∀ j,Unimodal (List.ofFn fun i => z i j)) ∧
        across false Inc z ∧ across true Unimodal z := by
      simp [good,across,Inc,line,dir,sub_eq_add_neg]
    rw [g,g,along,acrossA,Fin.forall_fin_succ]
    have le (a b : B) : a ≤ b ↔ a=0 ∨ b=1 := by revert a b; decide
    simp only [col,fun a l => (append a l).1,forall_and,fits,state,first,le,decide_eq_false_iff_not]
    simp only [phaseRow,col]
    simp only [push,Fin.cons_zero,Fin.cons_succ,ne_eq]
    tauto
  · refine Prod.ext ?_ ?_
    · funext j
      simp only [state,phaseRow,advance,col,(append _ _).2]
    · have e : line true (push q x) 0 = [q 0] := (front true q x 0).trans
        (congrArg (List.cons _) (off x).2)
      have t : line true (push r (push q x)) 1 = r 1 :: line true (push q x) 0 :=
        front true r (push q x) 1
      have v : ∀ a b : B, phase [a,b]=2 ↔ a=0 ∧ b=1 := by decide
      simp only [state,advance,t,e,v,first]

-- Start at one row. The weights count extensions by zero, one or
-- two rows. From two rows on, take successive forward differences.
private def D (k : ℕ) (s : Mark) : ℤ :=
  (([[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [2,2,2,3,3,2,2,2,2,4,4,4,7,7,4,2,2,2,1,1,1,2,2,1,1,1,1,1,1,1,2,2,1,1,1,1,2,2,2,4,4,2,1,1,1,1,1,1,2,2,1,1,1,1],
    [6,3,6,6,3,4,4,2,4,14,8,10,22,17,8,3,2,3,1,1,1,2,2,1,1,1,1,2,1,2,4,2,2,2,1,2,3,2,2,6,5,2,1,1,1,1,1,1,2,2,1,1,1,1],
    [14,1,10,3,1,3,3,1,3,25,4,10,26,14,5,1,0,1,0,0,0,0,0,0,0,0,0,4,1,4,2,1,2,2,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [25,3,10,2,2,1,1,1,1,26,1,5,15,5,1,0,0,0,0,0,0,0,0,0,0,0,0,10,3,6,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [26,3,5,0,0,0,0,0,0,15,0,1,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,15,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [15,1,1,0,0,0,0,0,0,5,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [5,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] : List (List ℤ))[k]?.getD [])[s.1 0 + 3*(s.1 1:ℕ) +
     9*(s.1 2:ℕ) + 27*s.2.toNat]?.getD 0

private theorem table : ∀ k : Fin 9, ∀ s : Mark,
    (∑ r : R, if fits s r then D k (advance s r) else 0) =
      (if k.val < 2 then 0 else D k s) + D (k.val+1) s := by decide +kernel

private def H (k n : ℕ) : ℤ :=
  ∑ x : Grid (n+1), if good x then D k (state x) else 0

private theorem diff (k n : ℕ) (hk : k < 9) :
    H k (n+1) = (if k<2 then 0 else H k n) + H (k+1) n := by
  have w : (if k<2 then 0 else H k n) = ∑ x : Grid (n+1),
      if k<2 then 0 else if good x then D k (state x) else 0 := by
    rw [sum_ite_irrel]; simp [H]
  rw [w,H,H,← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,sum_comm,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  change (∑ r : R, if good (push r x) then D k (state (push r x)) else 0) = _
  simp only [fun r => (spec r x).1,fun r => (spec r x).2]
  by_cases h : good x
  · simp only [h,true_and,if_true]
    exact table ⟨k,hk⟩ (state x)
  simp [h]

private lemma zero (n : ℕ) : (a (n+1) : ℤ) = H 0 n := by
  have one : ∀ s,D 0 s=1 := by decide +kernel
  simp only [a,card_filter,H,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,one]

private lemma stop (n : ℕ) : H 9 n = 0 := by
  have z : ∀ s,D 9 s=0 := by decide +kernel
  simp [H,z]

set_option maxHeartbeats 550000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223765.main := by
  have recn (n : ℕ) (hn : 9 < n) :
      (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
    simp only [Nat.reduceSubDiff]
    change (a (k+1+1+1+1+1+1+1+1+1+1) : ℤ) = 7*a (k+1+1+1+1+1+1+1+1+1) - 21*a (k+1+1+1+1+1+1+1+1) + 35*a (k+1+1+1+1+1+1+1) -
      35*a (k+1+1+1+1+1+1) + 21*a (k+1+1+1+1+1) - 7*a (k+1+1+1+1) + a (k+1+1+1)
    simp (disch := decide) only [zero,diff,Nat.reduceAdd,stop,if_pos,if_neg]
    ring
  refine ⟨?_,recn⟩
  have start (i : ℕ) (hi : i < 10) : H i 0 = [7, 28, 71, 84, 78, 50, 22, 6, 1, 0][i]?.getD 0 := by
    interval_cases i <;> decide +kernel
  have small (i : ℕ) (hi : i < 9) : (a (i+1) : ℤ) = [7, 28, 71, 155, 317, 607, 1097, 1887, 3112][i]?.getD 0 := by
    rw [zero]
    interval_cases i <;> simp (disch := decide) [diff,start]
  have q (i : ℕ) (h : 0 < i) (hi : i < 10) :
      (a i : ℚ) = (([7, 28, 71, 155, 317, 607, 1097, 1887, 3112] : List ℤ)[i-1]?.getD 0 : ℤ) := by
    have t := small (i-1) (by omega)
    rw [Nat.sub_add_cancel h] at t
    exact_mod_cast t
  rw [show ((1-X)^7 : ℚ⟦X⟧) = 1-7*X^1+21*X^2-35*X^3+35*X^4-21*X^5+7*X^6-X^7 by ring,
      show (X*(7-21*X+22*X^2+X^3-12*X^4-9*X^5+26*X^6-17*X^7+4*X^8) : ℚ⟦X⟧) =
        7*X^1-21*X^2+22*X^3+X^4-12*X^5-9*X^6+26*X^7-17*X^8+4*X^9 by ring]
  ext n
  simp only [mul_add,mul_sub,mul_one,← mul_assoc,map_add,map_sub,← map_ofNat (C : ℚ →+* _),
    coeff_mul_X_pow',coeff_mul_C,coeff_mk,coeff_C,coeff_X_pow]
  by_cases h : n < 10
  · interval_cases n <;> simp (disch := decide) [q] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    have e := recn n (by omega)
    qify at e
    linarith
