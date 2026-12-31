import OMAStatements.S_oeis_a267531
open OMA.S_oeis_a267531 Finset PowerSeries

set_option maxHeartbeats 1200000 in
lemma off (t : ℕ) (i : ℤ) : ¬ state t i = true ↔
    (t = 0 ∧ i ≠ 0) ∨
    (0 < t ∧ (i = 1 ∨ (-(t:ℤ) ≤ i ∧ i < 0 ∧ (i%2=1 ∨ i ≤ 1-(t:ℤ))))) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, rule l c r ≠ true ↔
        (¬ l ≠ true) ∧ (c ≠ true ∨ r ≠ true) ∨ l ≠ true ∧ c ≠ true ∧ ¬ r ≠ true := by decide
    simp only [state,e,ne_eq,ih]
    omega

lemma next (t : ℕ) (ht : 1 < t) : a t = a (t-1)+(t+5)/2 := by
  have Pc : ∀ N, ∑ k ∈ range N, k % 2 = N / 2 ∧ ∑ k ∈ range N, (k + 1) % 2 = (N + 1) / 2 := fun N => by
    induction N with
    | zero => simp
    | succ N ih => simp only [sum_range_succ, ih.1, ih.2]; omega
  rw [a,a,sum_range_succ,show t-1+1=t by omega,show 2*t+1=t+(t+1) by omega,sum_range_add]
  congr 1
  rw [sum_congr rfl (g := fun k => (k+t)%2 + if k=t%2 then 1 else 0) fun k hk => by
        rw [← ite_not]; simp only [off]
        simp only [mem_range] at hk
        split_ifs <;> omega,
      sum_congr (s₁ := range (t+1)) rfl (g := fun j => if j=1 then 1 else 0) fun j hj => by
        rw [← ite_not]; simp only [off]
        split_ifs <;> omega,
      sum_add_distrib,sum_ite_eq',sum_ite_eq']
  · have e : (∑ k ∈ range t, (k+t)%2) = (t+1)/2 := by
      rcases Nat.mod_two_eq_zero_or_one t with h|h
      · rw [sum_congr rfl (g:=fun k => k%2) (fun k _ => by omega),(Pc _).1]; omega
      · rw [sum_congr rfl (g:=fun k => (k+1)%2) (fun k _ => by omega),(Pc _).2]
    simp [e,show t%2<t by omega,show 0<t by omega]
    omega
theorem OMA.solution : type_of% @OMA.S_oeis_a267531.main := by
  obtain ⟨h0, h1, h2, h3, h4⟩ : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 9 ∧ a 4 = 13 := by decide +kernel
  have R (k) : a (k+2) = a (k+1)+(k+7)/2 := by simpa [Nat.add_assoc] using next (k+2) (by omega)
  have rn : ∀ k, a (k + 5) + 2 * a (k + 2) = 2 * a (k + 4) + a (k + 1) := fun k => by
    have := R (k + 3); have := R (k + 2); have := R (k + 1); have := R k; simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  refine ⟨fun n hn => ?_,?_,next⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := rn n
    simp; omega
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize a = f at *
  ring_nf
  ext (_|_|_|_|_|n) <;>
    simp [← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',h0,h1,h2,h3,h4] <;> try norm_num
  have e := rn n
  qify at e
  linear_combination e
