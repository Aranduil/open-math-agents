import OMAStatements.S_oeis_a185858

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a185858 Finset PowerSeries
private abbrev R := Fin 3 → Fin 2
private def wt (r : R) := (r 0).val + (r 1).val + (r 2).val
private abbrev Edge (r s : R) := wt r ≠ wt s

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


-- Shift each column cyclically by its index. The diagonals become rows
-- and the two unused bits of each column become two arbitrary rows.
private lemma total (n : ℕ) : a (n+1) = count n 1 / 2 := by
  let d (j : Fin 3) : Fin (n+3) := ⟨j,by omega⟩
  let E : (Fin (n+3) → R) ≃ (Fin (n+3) → R) :=
    ⟨fun x i j => x (i - d j) j, fun x i j => x (i + d j) j,
     fun _ => by simp,fun _ => by simp⟩
  let F : R × R × (Fin (n+1) → R) ≃ (Fin (n+3) → R) :=
    (Equiv.prodCongr (Equiv.refl R) (Fin.snocEquiv _)) |>.trans ((Fin.snocEquiv _).trans E)
  have h (p : R × R × (Fin (n+1) → R)) (i : Fin (n+1)) :
      trace (F p) i 0 = wt (p.2.2 i) := by
    have g (j : Fin 3) : entry (F p) (i.val+j.val) j = (p.2.2 i j).val := by
      rw [entry,dif_pos (by omega)]
      have hd : (⟨i.val+j.val,by omega⟩ : Fin (n+3)) = i.castSucc.castSucc + d j :=
        Fin.ext (Fin.val_add_eq_of_add_lt (a:=i.castSucc.castSucc) (b:=d j) (by change i.val+j.val<n+3; omega)).symm
      simp [F,E,hd]
    exact congrArg₂ Nat.add (congrArg₂ Nat.add (g 0) (g 1)) (g 2)
  have v (p : R × R × (Fin (n+1) → R)) : valid (n+1) (F p) ↔ Walk p.2.2 := by
    refine ⟨fun g i => ?_,fun g i j k l hne => ?_⟩
    · have t := g i.castSucc 0 i.succ 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
      simpa only [Fin.val_zero,h] using t
    rw [show j.val=0 by omega,show l.val=0 by omega,h,h]
    have w (b c : Fin (n+1)) (e : b.val+1=c.val) : Edge (p.2.2 b) (p.2.2 c) := by
      let r : Fin n := ⟨b,by omega⟩
      rw [show c=r.succ from Fin.ext e.symm]
      exact g r
    rcases hne with hne|⟨_,e|e⟩
    · omega
    · exact w i k e
    · exact (w k i e).symm
  rw [a,card_filter,← F.sum_comp]
  simp only [v,Fintype.sum_prod_type]
  change (∑ _ : R, ∑ _ : R, count n 1) / 128 = _
  simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin]
  omega

private lemma recN (n : ℕ) : count (n+2) 1 = 4*count (n+1) 1 + 9*count n 1 := by
  have h : ∀ r ∈ (univ : Finset R), P (P 1) r = 4 * P 1 r + 9 := by decide +kernel
  simp only [step]
  simp only [count,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · simpa using h (x 0) (mem_univ _)
  · simp

private lemma scale (f y : ℕ → ℕ) (t : ∀ n, f (n+1) = y n / 2)
    (b : ∀ n, y (n+2) = 4*y (n+1)+9*y n) (u : y 0=8) (v : y 1=44) :
    f 1=4 ∧ f 2=22 ∧ ∀ n, f (n+3)=4*f (n+2)+9*f (n+1) := by
  have v1 : f 1=4 := by rw [t 0,u]
  have v2 : f 2=22 := by rw [t 1,v]
  have h (n : ℕ) : y n = 2*f (n+1) := by
    induction n using Nat.twoStepInduction with
    | zero => rw [v1,u]
    | one => rw [v2,v]
    | more n h g => rw [t]; have := b n; omega
  have r (n) : f (n+3) = 4*f (n+2)+9*f (n+1) := by
    have e := b n
    simp only [h,Nat.add_assoc,Nat.reduceAdd] at e
    omega
  exact ⟨v1,v2,r⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a185858.main := by
  have u : count 0 1 = 8 := by rw [single]; decide +kernel
  have v : count 1 1 = 44 := by rw [step,single]; decide +kernel
  obtain ⟨v1,v2,r⟩ := scale a (fun n => count n 1) total recN u v
  clear u v
  generalize a = f at *
  constructor
  · ring_nf
    ext (_|_|_|n) <;>
      simp [-eq_intCast,←map_ofNat C,coeff_X_pow,coeff_X,coeff_X_pow_mul',v1,v2] <;> try norm_num
    have := r n
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  rintro (_|n) hn
  · omega
  clear hn
  rw [eq_div_iff (by positivity)]
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => rw [v1]; push_cast; ring
  | one => rw [v2]; push_cast; linear_combination (-2*√13)*hs
  | more n h k =>
    have e := congrArg (Nat.cast : ℕ → ℝ) (r n)
    push_cast at e
    simp only [Nat.add_assoc,Nat.reduceAdd] at h k ⊢
    linear_combination 3*√13*e + 4*k + 9*h -
      ((2-√13)^(n+1)*(-4+√13)+(2+√13)^(n+1)*(4+√13))*hs
