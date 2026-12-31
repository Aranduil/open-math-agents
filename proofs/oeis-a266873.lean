import OMAStatements.S_oeis_a266873

open OMA.S_oeis_a266873 PowerSeries Finset

def live (t : ℕ) (i : ℤ) : Prop :=
  (-(t : ℤ) ≤ i ∧ i ≤ t ∧ i % 2 = 0) ∨ (t % 2 = 1 ∧ (i < -(t : ℤ) ∨ (t : ℤ) < i))

lemma table (l c r : Bool) :
    eca 77 l c r = true ↔ (c = true ∧ r = false) ∨ (l = false ∧ r = false) ∨ (l = false ∧ c = true) := by
  cases l <;> cases c <;> cases r <;> decide

set_option maxHeartbeats 2000000 in
lemma state_iff (t : ℕ) (i : ℤ) : state t i = true ↔ live t i := by
  induction t generalizing i with
  | zero => simp [state, live]; omega
  | succ t ih =>
    rw [state, table]
    simp only [Bool.eq_false_iff, ne_eq, ih, live]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> omega

-- Rows two steps apart agree on the old interval of digits.
lemma step (n : ℕ) : a (n+2) = 16*a n +
    ∑ j ∈ range 4, if (j+1)%2=n%2 then 2^(3-j) else 0 := by
  rw [a,a,show 2*(n+2)+1=2*n+1+4 by omega,sum_range_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [show 2*(n+2)-k=2*n-k+4 by omega,pow_add]
    simp only [state_iff,live]
    split_ifs <;> first | omega | ring
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show 2*(n+2)-(2*n+1+j)=3-j by omega]
    exact if_congr (by rw [state_iff,live]; omega) rfl rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a266873.main := by
  constructor
  · intro n
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n h _ =>
      rw [step]
      rcases Nat.even_or_odd n with p|p
      · norm_num [sum_range_succ,Nat.even_iff.mp p,pow_add,p.neg_one_pow] at h ⊢
        linear_combination 16*h
      · norm_num [sum_range_succ,Nat.odd_iff.mp p,pow_add,p.neg_one_pow] at h ⊢
        linear_combination 16*h
  have h (n : ℕ) : (a (n+4):ℤ) = 17*a (n+2)-16*a n := by
    have e := step (n+2)
    rw [show (n+2)%2=n%2 by omega] at e
    have := step n
    simp only [Nat.add_assoc,Nat.reduceAdd] at e
    omega
  have init : a 0=1 ∧ a 1=2 ∧ a 2=21 ∧ a 3=42 := by decide +kernel
  generalize a = f at *
  constructor
  · intro n p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' p
    simpa using h n
  ring_nf
  ext (_|_|_|_|n) <;>
    simp [-eq_intCast,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',init] <;> try norm_num
  linear_combination h n
