import OMAStatements.S_oeis_a027154

open OMA.S_oeis_a027154 Finset PowerSeries

-- Extend each diagonal by zero. At a positive index its ordinary
-- Pascal step is supplemented by one term when that index is odd.
private def d (s k : ℕ) := T (s-k) k
private lemma zeroT (m k : ℕ) (h : m < k) : T m k = 0 := by
  rw [T]
  simp [h,show k≠0 by omega]

private lemma step (n k : ℕ) :
    d (n+3) (k+1) = d (n+2) (k+1) + d (n+1) k +
      if k%2=0 then (if n%2=0 then d n k else d (n+2) k) else 0 := by
  unfold d
  rw [show n+3-(k+1)=n+2-k by omega, show n+2-(k+1)=n+1-k by omega]
  by_cases h : n+2-k < k+1
  · rw [zeroT _ _ h,zeroT _ _ (by omega),zeroT _ _ (by omega)]
    split_ifs <;> simp (disch := omega) [zeroT]
  rw [T]
  simp only [show n+2-k-1=n+1-k by omega,show n+2-k-2=n-k by omega,Nat.add_sub_cancel]
  by_cases e : k+1=n+2-k
  · rw [zeroT (n+1-k) (k+1) (by omega),show n+1-k=k by omega]
    split_ifs <;> first | contradiction | omega
  split_ifs <;> first | contradiction | omega

private def S (s r : ℕ) := ∑ j ∈ range (s+1), d s (2*j+r)

private lemma pad (s r m : ℕ) (h : s < m) : S s r = ∑ j ∈ range m, d s (2*j+r) := by
  refine sum_subset (range_mono h) fun j _ hj => zeroT _ _ ?_
  simp at hj
  omega

private lemma both (s : ℕ) : a s = S s 0 + S s 1 := by
  have u (m : ℕ) : ∑ k ∈ range (2*m), d s k =
      (∑ j ∈ range m, d s (2*j+0)) + ∑ j ∈ range m, d s (2*j+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        sum_range_succ,sum_range_succ]
      simp only [Nat.add_zero] at *;omega
  unfold S
  rw [← u]
  refine sum_subset (range_mono (by omega)) fun k _ hk => zeroT _ _ ?_
  simp at hk
  omega

private lemma ev (s : ℕ) (h : 3 ≤ s) :
    S s 0 = S (s-1) 0 + S (s-2) 1 := by
  obtain ⟨n,rfl⟩ : ∃ n,s=n+3 := ⟨s-3,by omega⟩
  simp only [show n+3-1=n+2 by omega,show n+3-2=n+1 by omega]
  rw [pad _ _ (n+4) (by omega),pad (n+2) _ (n+4) (by omega),pad (n+1) _ (n+3) (by omega),
    sum_range_succ',sum_range_succ' (n:=n+3),add_right_comm,← sum_add_distrib]
  have z (i) : d i 0 = 1 := by rw [d,T];simp
  simp only [Nat.add_zero,Nat.mul_zero,z]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*(i+1)=2*i+1+1 by omega,step,if_neg (by omega),add_zero]

private lemma od (s : ℕ) (h : 3 ≤ s) : S s 1 = S (s-1) 1 + S (s-2) 0 +
    (if s%2=0 then S (s-1) 0 else S (s-3) 0) := by
  obtain ⟨n,rfl⟩ : ∃ n,s=n+3 := ⟨s-3,by omega⟩
  simp only [show n+3-1=n+2 by omega,show n+3-2=n+1 by omega,Nat.add_sub_cancel]
  split <;>
    simp (disch := omega) only [fun s r => pad s r (n+4),← sum_add_distrib,Nat.add_zero] <;>
    refine sum_congr rfl fun i _ => ?_ <;>
    rw [step,if_pos (by omega)] <;> split <;> first | rfl | omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma vals : a 0=1 ∧ a 1=1 ∧ a 2=3 ∧ a 3=5 ∧ a 4=9 ∧ a 5=15 ∧
    a 6=31 ∧ a 7=49 ∧ a 8=101 ∧ a 9=163 := by
  norm_num [a,sum_range_succ]
  repeat' (rw [T]; norm_num)

set_option maxHeartbeats 2000000 in
private lemma recA (n : ℕ) (h : 6 ≤ n) :
    a n = 2*a (n-2) + 3*a (n-4) + 4*a (n-6) := by
  by_cases z : n < 10
  · interval_cases n <;> norm_num [vals]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k with e|e <;>
    simp (disch := omega) [both,ev,od,Nat.add_sub_assoc,Nat.add_mod,e] <;> omega

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027154.main := by
  refine ⟨recA,?_⟩
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ)) with hA
  have e1 : A * (4 * X ^ 6 + 3 * X ^ 4 + 2 * X ^ 2 - 1) =
      C 4 * (A * X ^ 6) + C 3 * (A * X ^ 4) + C 2 * (A * X ^ 2) - A := by
    simp only [map_ofNat]
    ring
  have e2 : -(((X : ℤ⟦X⟧) ^ 2 + 1) * (2 * X ^ 3 + X + 1)) =
      -(C 2 * X ^ 5 + C 3 * X ^ 3 + X ^ 2 + X ^ 1 + C 1) := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  simp only [A,map_add,map_sub,map_neg,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow,coeff_mk,coeff_C]
  by_cases h : n < 6
  · interval_cases n <;> norm_num [vals]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
  simp (disch := omega) [Nat.add_sub_assoc]
  have r := congrArg (Nat.cast (R:=ℤ)) (recA (k+6) (by omega))
  push_cast at r
  linear_combination -r
