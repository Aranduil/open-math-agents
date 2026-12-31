import OMAStatements.S_oeis_a212841

/-!
Source: https://oeis.org/A212841 (OEIS Foundation, CC BY-SA 4.0).
R. H. Hardin supplied the sequence and Colin Barker stated both conjectures.
The counting and coefficient arguments adapt @grp06's proof of A212837.
-/

open OMA.S_oeis_a212841 Finset PowerSeries

-- A first entry at either endpoint has weight u, every interior entry weight v.
private def w (n u v : ℕ) (x : Fin (n+1)) := if x.val=0 ∨ x.val=n then u else v

private abbrev ok {n m : ℕ} (f : Fin m → Fin (n+1)) :=
  ∀ i j : Fin m, j.val=i.val+1 → ¬zn n (f i) (f j)

private def F (n k u v : ℕ) :=
  ∑ f : Fin (k+1) → Fin (n+1), if ok f then w n u v (f 0) else 0

private lemma step (n k u v : ℕ) :
    F (n+1) (k+1) u v = F (n+1) k (u+n*v) (2*u+n*v) := by
  unfold F
  rw [← (Fin.consEquiv fun _ => Fin (n+2)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun f _ => ?_
  change (∑ x, if ok (Fin.cons x f : Fin (k+2) → Fin (n+2)) then w _ u v x else 0) = _
  have e (x) : ok (Fin.cons x f : Fin (k+2) → Fin (n+2)) ↔ ¬ zn _ x (f 0) ∧ ok f := by
    simp [ok,Fin.forall_fin_succ (n:=k+1)]
  by_cases h : ok f
  · simp only [e,iff_true_intro h,and_true,if_true]
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    have z (j : Fin n) :
        (if ¬zn _ j.castSucc.succ (f 0) then w (n+1) u v j.castSucc.succ else 0) = v := by
      simp [w,zn];split_ifs <;> omega
    simp only [z,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have z₀ : (0 : Fin (n+2)).val = 0 := rfl
    simp [w,zn]; split_ifs <;> omega
  · simp [e,h]

private lemma base (n u v : ℕ) : F (n+1) 0 u v = 2*u+n*v := by
  unfold F
  rw [← (Fin.consEquiv fun _ => Fin (n+2)).sum_comp,Fintype.sum_prod_type]
  simp [Fin.consEquiv,ok,Fin.sum_univ_succ (n:=n+1),Fin.sum_univ_castSucc (n:=n)]
  have z (j : Fin n) : w (n+1) u v j.castSucc.succ = v := by simp [w];omega
  simp only [z]; simp [w];ring

private def P {R : Type*} [Ring R] (x : R) : R :=
  1 - 8 * x + 8 * x ^ 2 + 24 * x ^ 3 - 30 * x ^ 4 - 16 * x ^ 5 + 14 * x ^ 6 + 8 * x ^ 7 + x ^ 8

private theorem cast_count {R : Type*} [CommRing R] (n : ℕ) (hn : 0<n) :
    (a n : R) = P (n:R) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : a (k+1) = F (k+1) 7 1 1 := by
    simp only [a,card_filter,F,w,ok,ite_self]
  rw [h]
  simp only [step,base,P]
  push_cast;ring

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212841.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|n) <;>
      simp only [← map_ofNat C,map_add,map_sub,map_neg,coeff_C_mul,coeff_mul_C,
        coeff_X_pow,coeff_X,coeff_mk,coeff_mul_X_pow',coeff_succ_mul_X] <;>
      simp (disch := omega) [cast_count,P] <;> ring
  · intro n h
    simp (disch := omega) only [cast_count, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat, P]
    ring
