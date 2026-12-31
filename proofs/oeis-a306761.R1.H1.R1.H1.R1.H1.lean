import OMAReductions.R_oeis_a306761_R1_H1_R1_H1_R1

-- Source: https://oeis.org/A306761
-- The witnesses through n = 9 are from Michel Lagneau's entry.
-- For n = 10 we use Giovanni Resta's candidate from the comments.
-- We need membership and an upper bound only, with no minimality claim.

open OMA.S_oeis_a306761

namespace DigitWitness

-- Read a fixed number of digits, allowing leading zeros.
def ds : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) fun _ recu x =>
    x % 10 + recu (x / 10)

theorem ds_ok (i x : ℕ) (h : x < 10 ^ i) : (Nat.digits 10 x).sum = ds i x := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero] at h
    have hx : x = 0 := by omega
    simp [hx, ds]
  | succ i ih =>
    change _ = x % 10 + ds i (x / 10)
    have h' : x / 10 < 10 ^ i := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      rwa [pow_succ] at h
    rw [← ih (x / 10) h']
    by_cases hx : x = 0
    · simp [hx]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.sum_cons]

-- Allow repeated primes in the product, counting each distinct prime once.
theorem cert (n t : ℕ) (l : List ℕ)
    (h : t < 10^14 ∧ l.prod = t ∧ l.dedup.length = n ∧ t < 19^n ∧
      l.all (fun p => decide (Nat.Prime p ∧ ds 14 (t / p) = ds 14 t)) = true) :
    ∃ t ∈ S n, t < 19^n := by
  obtain ⟨ht, hprod, hcard, hlt, hall⟩ := h
  have ok (p : ℕ) (hp : p ∈ l) : Nat.Prime p ∧ ds 14 (t / p) = ds 14 t :=
    of_decide_eq_true (List.all_eq_true.mp hall p hp)
  have perm := Nat.primeFactorsList_unique hprod (fun p hp => (ok p hp).1)
  have eq : t.primeFactors = l.toFinset := by
    apply Finset.ext
    intro p
    rw [Nat.primeFactors, List.mem_toFinset, List.mem_toFinset]
    exact perm.mem_iff.symm
  refine ⟨t, ?_, hlt⟩
  change t.primeFactors.card = n ∧
    ∀ p ∈ t.primeFactors, (Nat.digits 10 (t / p)).sum = (Nat.digits 10 t).sum
  rw [eq, List.card_toFinset]
  refine ⟨hcard, fun p hp => ?_⟩
  rw [ds_ok 14 _ (lt_of_le_of_lt (Nat.div_le_self t p) ht), ds_ok 14 t ht]
  exact (ok p (List.mem_toFinset.mp hp)).2

theorem smaller (n : ℕ) (hlo : 1 < n) (hhi : n ≤ 11) : ∃ t ∈ S n, t < 19^n := by
  interval_cases n
  · exact cert 2 54 [2, 3, 3, 3] (by decide +kernel)
  · exact cert 3 270 [2, 3, 3, 3, 5] (by decide +kernel)
  · exact cert 4 4158 [2, 3, 3, 3, 7, 11] (by decide +kernel)
  · exact cert 5 20790 [2, 3, 3, 3, 5, 7, 11] (by decide +kernel)
  · exact cert 6 270270 [2, 3, 3, 3, 5, 7, 11, 13] (by decide +kernel)
  · exact cert 7 36506106 [2, 3, 3, 3, 7, 13, 17, 19, 23] (by decide +kernel)
  · exact cert 8 464053590 [2, 3, 3, 3, 5, 7, 11, 13, 17, 101] (by decide +kernel)
  · exact cert 9 18621166410 [2, 3, 3, 3, 5, 7, 11, 17, 19, 47, 59] (by decide +kernel)
  · exact cert 10 1069808930190 [2, 3, 3, 3, 5, 7, 7, 11, 13, 17, 29, 31, 37] (by decide +kernel)
  · exact cert 11 65685214314720 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 31, 37, 41] (by decide +kernel)

end DigitWitness

theorem OMA.solution : OMA.R_oeis_a306761_R1_H1_R1_H1_R1.H1 := by
  intro n k hlo hhi hk hodd hmod
  have hcard : k.primeFactors.card = n := hk.1
  have lower : 19 ^ n ≤ k := by
    calc
      19 ^ n = ∏ _p ∈ k.primeFactors, (19 : ℕ) := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ p ∈ k.primeFactors, p := by
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro p hp
        have prime := Nat.prime_of_mem_primeFactors hp
        have h2 := prime.two_le
        have h10 : p ≠ 10 := by
          intro he
          rw [he] at prime
          exact (by decide : ¬ Nat.Prime 10) prime
        have hm := hmod p hp
        omega
      _ ≤ k := Nat.le_of_dvd hodd.pos (Nat.prod_primeFactors_dvd k)
  obtain ⟨t, ht, hlt⟩ := DigitWitness.smaller n hlo hhi
  exact ⟨t, ht, lt_of_lt_of_le hlt lower⟩
