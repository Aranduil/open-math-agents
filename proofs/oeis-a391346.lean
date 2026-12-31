import OMAStatements.S_oeis_a391346

-- Problem: A391346: Numbers k such that Stern polynomial B(5*k,x) is a multiple of B(5,x).
-- Upstream: formal-conjectures statements/oeis-a391346.lean:0 (declaration OMA.S_oeis_a391346.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a391346 Polynomial

lemma eval_two (n : ℕ) : (B n).eval 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [B]
    split_ifs <;> simp (disch := omega) [ih] <;> omega

def P (k : ℕ) := 0 < k ∧ B 5 ∣ B k

lemma nth_eq (n : ℕ) :
    Nat.nth P n = 5 * Nat.nth (fun k => 0 < k ∧ B 5 ∣ B (5*k)) n := by
  have h : (fun k => 0 < k ∧ B 5 ∣ B (5*k)) = (fun k => P (5*k)) := by
    ext k; simp [P]
  rw [h]
  symm
  apply Nat.nth_comp_of_strictMono (f := fun x => 5*x) (by intro a b h; dsimp; omega)
  · rintro k ⟨_,q,hq⟩
    have e := congrArg (eval (2:ℤ)) hq
    rw [eval_mul,eval_two,eval_two] at e
    obtain ⟨c,rfl⟩ := (show 5 ∣ k from Int.natCast_dvd_natCast.mp ⟨q.eval 2,e⟩)
    exact Set.mem_range_self c
  · suffices (Set.ofPred P).Infinite from fun h => (this h).elim
    apply Set.infinite_of_forall_exists_gt
    intro j
    refine ⟨5*2^j,⟨by positivity,?_⟩,by have := Nat.lt_two_pow_self (n:=j);omega⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have hp : 0 < 2^j := by positivity
      conv_rhs => rw [B,pow_succ]
      split_ifs <;> try omega
      rw [show 5*(2^j*2)/2 = 5*2^j by omega]
      exact dvd_mul_of_dvd_right ih _

theorem OMA.solution : type_of% @OMA.S_oeis_a391346.main := by
  intro n _
  have h : A391566 n = 5 * a n := nth_eq (n-1)
  rw [h];push_cast;ring
