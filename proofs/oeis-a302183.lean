import OMAStatements.S_oeis_a302183


open OMA.S_oeis_a302183 Finset

-- Count unrestricted walks by their first two coordinates. Each
-- step in the remaining direction leaves both coordinates fixed.
private def U : ℕ → ℤ → ℤ → ℤ
  | 0,i,j => if i=0 ∧ j=0 then 1 else 0
  | n+1,i,j => U n (i+1) j + U n (i-1) j + U n i (j+1) + U n i (j-1) + 1*U n i j

private lemma negX (n : ℕ) (i j : ℤ) : U n (-i) j = U n i j := by
  induction n generalizing i j with
  | zero => simp [U]
  | succ n ih =>
    simp only [U,show -i+1=-(i-1) by ring,show -i-1=-(i+1) by ring,ih]
    ring

private lemma sw (n : ℕ) (i j : ℤ) : U n i j = U n j i := by
  induction n generalizing i j with
  | zero => simp [U,and_comm]
  | succ n ih =>
    rw [U,U,ih (i+1),ih (i-1),ih i (j+1),ih i (j-1),ih i j]
    ring

private lemma negY (n : ℕ) (i j : ℤ) : U n i (-j) = U n i j := by rw [sw,negX,sw]

-- Count paths with one marked horizontal step, weighted by its sign.
private lemma row (n : ℕ) (i j : ℤ) :
    i*U (n+1) i j - ((n:ℤ)+1)*(U n (i-1) j - U n (i+1) j) = 0 := by
  induction n generalizing i j with
  | zero => simp [U]; split_ifs <;> omega
  | succ n ih =>
    linear_combination (norm := (simp only [U,add_sub_cancel_right,sub_add_cancel,Nat.cast_add,Nat.cast_one]; ring))
      ih (i+1) j + ih (i-1) j + ih i (j+1) + ih i (j-1) + 1*ih i j

private def path {n : ℕ} (i j : ℤ) (w : Fin n → Fin 5) :=
  (∀ t ≤ n,0 ≤ i+(pt w t).1) ∧ i+(pt w n).1=0 ∧ j+(pt w n).2.1=0
private instance {n : ℕ} (i j : ℤ) : DecidablePred (@path n i j) :=
  fun w => by unfold path; infer_instance
private def cnt (n : ℕ) (i j : ℤ) := #(univ.filter (@path n i j))

private lemma first (n : ℕ) (i j : ℤ) (h : 0 ≤ i) :
    (cnt (n+1) i j : ℤ) = cnt n (i+1) j + cnt n (i-1) j +
      cnt n i (j+1) + cnt n i (j-1) + 1*cnt n i j := by
  have e : cnt (n+1) i j = ∑ a : Fin 5, cnt n (i+(step a).1) (j+(step a).2.1) := by
    unfold cnt
    simp only [card_filter]
    rw [← (Fin.consEquiv fun _ => Fin 5).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    have p (t : ℕ) : pt (Fin.cons a w : Fin (n+1) → Fin 5) (t+1) = step a + pt w t := by
      simp [pt,Fin.sum_univ_succ]
    have z : pt (Fin.cons a w : Fin (n+1) → Fin 5) 0 = 0 := by simp [pt]
    have all (f : ℕ → Prop) : (∀ t ≤ n+1,f t) ↔ f 0 ∧ ∀ t ≤ n,f (t+1) :=
      ⟨fun g => ⟨g 0 (by omega),fun t h => g _ (by omega)⟩,fun g t u => by
        cases t with
        | zero => exact g.1
        | succ t => exact g.2 t (by omega)⟩
    simp only [path,Fin.consEquiv,Equiv.coe_fn_mk,all,p,z,Prod.fst_add,Prod.snd_add,
      Prod.fst_zero,add_zero,← add_assoc,h,true_and]
  rw [e,Fin.sum_univ_five]
  simp [step,sub_eq_add_neg]

-- Reflect in each forbidden line. The signed expression vanishes
-- there and has the same recursion at all allowed starting points.
private lemma reflect (n : ℕ) (i j : ℤ) (h : -1 ≤ i) :
    (cnt n i j : ℤ) = U n i j - U n (i+2) j := by
  induction n generalizing i j with
  | zero =>
    simp [cnt,card_filter,path,pt,U]
    split_ifs <;> omega
  | succ n ih =>
    by_cases e : i = -1
    · subst i
      have w : cnt (n+1) (-1) j = 0 := by
        rw [cnt,card_eq_zero,filter_eq_empty_iff]
        intro w _ hw
        have := hw.1 0 (Nat.zero_le _)
        simp [pt] at this
      rw [w]
      norm_num [negX,negY]
    rw [first n i j (by omega)]
    simp (disch := omega) only [ih,U]
    ring_nf

private lemma closed (n : ℕ) : (a n : ℤ) = U n 0 0 - U n 2 0 := by
  rw [show a n = cnt n 0 0 by unfold a cnt path; simp only [zero_add],
    reflect n 0 0 (by decide)]
  norm_num

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a302183.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  simp only [Nat.reduceSubDiff,closed]
  let z : ℤ := m
  linear_combination (norm := (dsimp [z]; norm_num [U,negX,negY,sw]; ring))
    27*row m 1 0 + (2*(9*z+41))*row m 1 1 + (2*(5*z+17))*row m 2 0
    - 10*row m 2 1 + 2*row m 1 2 - 3*row m 3 0
    + (-8*(z+3))*row m 2 2 + (-2*(3*z+14))*row m 3 1 + 2*row m 1 3
    + (-z-5)*row m 4 0
