import OMAStatements.S_oeis_a223615

open OMA.S_oeis_a223615 Finset PowerSeries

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

private def state {n : ℕ} (x : Fin n → R) : S :=
  fun j => phase (List.ofFn fun i => x i j)
private abbrev fits (s : S) (r : R) :=
  Unimodal (List.ofFn r) ∧ ∀ j,r j=0 ∨ s j≠2
private def advance (s : S) (r : R) : S := fun j => addBit (r j) (s j)

private theorem spec {n : ℕ} (r : R) (x : Fin n → R) :
    (good (Fin.cons r x) ↔ good x ∧ fits (state x) r) ∧
      state (Fin.cons r x) = advance (state x) r := by
  have col (j : Fin 3) : (List.ofFn fun i => (Fin.cons r x : Fin (n+1) → R) i j) =
      r j :: List.ofFn fun i => x i j := by
    rw [List.ofFn_succ]
    simp
  constructor
  · unfold good
    rw [Fin.forall_fin_succ]
    simp only [col,Fin.cons_zero,Fin.cons_succ,fun a l => (append a l).1,forall_and,fits,state]
    tauto
  · funext j
    simp only [state,advance,col,(append _ _).2]

-- Columns of D are successive forward differences of the number
-- of completions, starting with one empty completion. Check the
-- transition on the 27 states and eight possible rows.
private def D (k : ℕ) (s : S) : ℤ :=
  (([[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [6,6,3,6,6,3,2,2,1,6,6,3,6,6,3,2,2,1,3,3,1,3,3,1,1,1,0],
    [36,24,9,24,16,5,4,2,1,24,14,5,16,9,2,2,0,0,9,5,1,5,2,0,1,0,0],
    [113,46,12,49,19,3,4,1,0,46,10,3,19,4,0,1,0,0,12,3,0,3,0,0,0,0,0],
    [183,41,6,48,8,0,2,0,0,41,0,0,8,0,0,0,0,0,6,0,0,0,0,0,0,0,0],
    [146,14,0,18,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] : List (List ℤ))[k]?.getD [])[s 0 + 3*(s 1:ℕ) + 9*(s 2:ℕ)]?.getD 0

private theorem table : ∀ k : Fin 7, ∀ s : S,
    (∑ r : R, if fits s r then D k (advance s r) else 0) = D k s + D (k.val+1) s := by
  decide +kernel

private def H (k n : ℕ) : ℤ :=
  ∑ x : Fin n → R, if good x then D k (state x) else 0

private theorem diff (k n : ℕ) (hk : k < 7) :
    H k (n+1) = H k n + H (k+1) n := by
  unfold H
  rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,fun r => (spec r x).1,fun r => (spec r x).2]
  by_cases h : good x
  · simp only [h,true_and,if_true]
    exact table ⟨k,hk⟩ (state x)
  simp [h]

private lemma zero (n : ℕ) : (a n : ℤ) = H 0 n := by
  have one : ∀ s,D 0 s=1 := by decide +kernel
  simp only [a,card_filter,H,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,one]

private lemma stop (n : ℕ) : H 7 n = 0 := by
  have z : ∀ s,D 7 s=0 := by decide +kernel
  simp [H,z]

theorem OMA.solution : type_of% @OMA.S_oeis_a223615.main := by
  have recn (n : ℕ) (hn : 7 < n) :
      (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp only [Nat.reduceSubDiff,zero]
    change H 0 (k+1+1+1+1+1+1+1+1) = 7*H 0 (k+1+1+1+1+1+1+1) - 21*H 0 (k+1+1+1+1+1+1) + 35*H 0 (k+1+1+1+1+1) -
      35*H 0 (k+1+1+1+1) + 21*H 0 (k+1+1+1) - 7*H 0 (k+1+1) + H 0 (k+1)
    simp (disch := decide) only [diff,Nat.reduceAdd,stop]
    ring
  refine ⟨?_,recn⟩
  have start (i : ℕ) (hi : i < 8) : H i 0 = [1, 6, 36, 113, 183, 146, 46, 0][i]?.getD 0 := by
    interval_cases i <;> decide +kernel
  have small (i : ℕ) (hi : i < 8) : (a i : ℤ) = [1, 7, 49, 240, 876, 2582, 6504, 14547][i]?.getD 0 := by
    rw [zero]
    interval_cases i <;> simp (disch := decide) [diff,start]
  have q (i : ℕ) (hi : i < 8) : (a i : ℚ) = (([1, 7, 49, 240, 876, 2582, 6504, 14547] : List ℤ)[i]?.getD 0 : ℤ) := by
    exact_mod_cast small i hi
  rw [show ((1-X)^7 : ℚ⟦X⟧) = 1-7*X^1+21*X^2-35*X^3+35*X^4-21*X^5+7*X^6-X^7 by ring,
      show (X*(7+44*X^2-20*X^3+20*X^4-6*X^5+X^6) : ℚ⟦X⟧) =
        7*X^1+44*X^3-20*X^4+20*X^5-6*X^6+X^7 by ring]
  ext n
  simp only [mul_add,mul_sub,mul_one,← mul_assoc,map_add,map_sub,← map_ofNat (C : ℚ →+* _),
    coeff_mul_X_pow',coeff_mul_C,coeff_mk,coeff_C,coeff_X_pow]
  by_cases h : n < 8
  · interval_cases n <;> simp (disch := decide) [q] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    have e := recn n (by omega)
    qify at e
    linarith
