import OMAStatements.S_oeis_a058188

/-!
A058188 via a finite covering obstruction in each square interval.
For a starting point surviving the sieve through k+1, can the odd primes
through k+1 cover every even shift 2,4,...,2⌊k/2⌋?
The same sieve suffices even when the shift crosses the next square,
since the shifted number is still strictly below (k+2)^2.
H1 is open. H2 handles the initial segment by kernel computation.
-/

namespace OMA.R_oeis_a058188_R1

def H1 : Prop :=
  ∀ k p : ℕ, 20 ≤ k → k^2 < p → p ≤ (k+1)^2 →
    p % 2 = 1 → (∀ d : ℕ, d.Prime → 3 ≤ d → d ≤ k+1 → ¬ d ∣ p) →
    ¬ (∀ i : ℕ, 1 ≤ i → 2*i ≤ k →
      ∃ d : ℕ, d.Prime ∧ 3 ≤ d ∧ d ≤ k+1 ∧ d ∣ p + 2*i)

def H2 : Prop :=
  ∀ p : Fin 401, 127 ≤ p.val → p.val.Prime →
    ∃ i : Fin 11, 0 < i.val ∧ (2*i.val)^2 < p.val ∧ (p.val + 2*i.val).Prime

set_option maxHeartbeats 4000000 in
theorem H2_holds : H2 := by
  unfold H2
  decide +kernel

private theorem shift (p : ℕ) (hp : p.Prime) (lo : 400 < p) (s : H1) :
    ∃ a : ℕ, 0 < a ∧ a^2 < p ∧ (p+a).Prime := by
  let k := Nat.sqrt (p-1)
  have l : k*k ≤ p-1 := Nat.sqrt_le _
  have u : p-1 < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have kl : k^2 < p := by rw [sq]; omega
  have ku : p ≤ (k+1)^2 := by rw [sq]; omega
  have large : 20 ≤ k := by by_contra! h; nlinarith
  have odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have surv : ∀ d : ℕ, d.Prime → 3 ≤ d → d ≤ k+1 → ¬ d ∣ p := by
    intro d prime _ small dv
    have eq := (Nat.prime_dvd_prime_iff_eq prime hp).mp dv
    nlinarith
  by_contra! bad
  apply s k p large kl ku odd surv
  intro i hi hi'
  let q := p + 2*i
  have np : ¬ q.Prime := bad (2*i) (by omega) (by nlinarith)
  have qp : 1 < q := by dsimp [q]; omega
  have pr := Nat.minFac_prime (by omega : q ≠ 1)
  have dv := Nat.minFac_dvd q
  have sm := Nat.minFac_sq_le_self (by omega : 0 < q) np
  refine ⟨q.minFac,pr,?_,?_,dv⟩
  · have two := pr.two_le
    by_contra! h
    rw [show q.minFac = 2 by omega] at dv
    dsimp [q] at dv
    omega
  · have ub : q < (k+2)^2 := by dsimp [q]; nlinarith
    by_contra! h
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a058188.main := by
  intro s init n _ p lo
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have ex : ∃ a : ℕ, 0 < a ∧ a^2 < p ∧ (p+a).Prime := by
    by_cases h : 400 < p
    · exact shift p hp h s
    obtain ⟨i,hi,lt,pr⟩ := init ⟨p,by omega⟩ lo hp
    exact ⟨2*i.val,by omega,lt,pr⟩
  obtain ⟨a,ha,lt,pr⟩ := ex
  refine ⟨p+a,pr,by omega,?_⟩
  rw [Nat.cast_add]
  apply add_lt_add_right
  rw [Real.lt_sqrt (by positivity)]
  exact_mod_cast lt

end OMA.R_oeis_a058188_R1
