import OMAStatements.S_oeis_a285320

-- Reduction oeis-a285320.R1 of A285320: If n == 0 or A008683(n) == 0, then a(n) = 0, otherwise a(n) = 1+a(A048675(n)); number of iterations of A048675 needed before the r
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a285320_R1

open Function Filter OMA.S_oeis_a285320

/-- For a squarefree input only the factors 2 and 3 contribute to the two low bits. -/
private theorem lowBits {n : ℕ} (hn : Squarefree n) :
    f n ≡ (if 2 ∣ n then 1 else 0) + (if 3 ∣ n then 2 else 0) [MOD 4] := by
  classical
  unfold f Finsupp.sum
  refine (Nat.ModEq.sum (g := fun p : ℕ =>
    (if p = 2 then 1 else 0) + (if p = 3 then 2 else 0)) ?_).trans ?_
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have he : n.factorization p = 1 := by
      have hpos := Finsupp.mem_support_iff.mp hp
      have hle := (Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn p
      omega
    simp only [he, one_mul]
    by_cases hp2 : p = 2
    · subst p
      have hcount : Nat.primeCounting 2 = 1 := by decide
      simp [hcount, Nat.ModEq]
    by_cases hp3 : p = 3
    · subst p
      have hcount : Nat.primeCounting 3 = 2 := by decide
      simp [hcount, Nat.ModEq]
    have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp')
    have hcount : 3 ≤ Nat.primeCounting p := by
      calc
        3 = Nat.primeCounting 5 := by decide
        _ ≤ Nat.primeCounting p := Nat.monotone_primeCounting (by have := hp'.two_le; omega)
    have hdiv : 4 ∣ 2 ^ (Nat.primeCounting p - 1) :=
      Nat.pow_dvd_pow 2 (show 2 ≤ Nat.primeCounting p - 1 by omega)
    simpa only [hp2, hp3, if_false, zero_add] using Nat.modEq_zero_iff_dvd.mpr hdiv
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [Nat.prime_two, Nat.prime_three, hn.ne_zero, Nat.ModEq]

private theorem parityFlip {n : ℕ} (hn : Squarefree n) : f n % 2 = 1 - n % 2 := by
  have h := (lowBits hn).of_dvd (show 2 ∣ 4 by decide)
  change f n % 2 = ((if 2 ∣ n then 1 else 0) + (if 3 ∣ n then 2 else 0)) % 2 at h
  by_cases h₂ : 2 ∣ n <;> by_cases h₃ : 3 ∣ n <;>
    simp only [h₂, h₃, if_true, if_false] at h <;> omega

private theorem oddTerm {n : ℕ} (hn : Squarefree n) (hfn : Squarefree (f n))
    (hodd : n % 2 = 1) : n % 6 = 3 := by
  have h₂ : ¬ 2 ∣ n := by omega
  by_cases h₃ : 3 ∣ n
  · omega
  · have h := lowBits hn
    simp only [h₂, h₃, if_false, zero_add, Nat.modEq_zero_iff_dvd] at h
    exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hfn) 2 Nat.prime_two h)

private theorem oddOrbit {n : ℕ} (hodd : n % 2 = 1)
    (hsf : ∀ k : ℕ, Squarefree (f^[k] n)) :
    ∀ k : ℕ,
      Squarefree ((f^[2])^[k] n) ∧ ((f^[2])^[k] n) % 6 = 3 ∧ Squarefree (f ((f^[2])^[k] n)) := by
  have hpair : ∀ k : ℕ, Squarefree ((f^[2])^[k] n) ∧
      Squarefree (f ((f^[2])^[k] n)) := by
    intro k
    rw [← iterate_mul]
    refine ⟨hsf (2 * k), ?_⟩
    rw [← iterate_succ_apply' f (2 * k) n]
    exact hsf (2 * k + 1)
  have hpar : ∀ k : ℕ, ((f^[2])^[k] n) % 2 = 1 := by
    intro k
    induction k with
    | zero => exact hodd
    | succ k ih =>
      obtain ⟨h₀, h₁⟩ := hpair k
      rw [iterate_succ_apply']
      change f (f ((f^[2])^[k] n)) % 2 = 1
      rw [parityFlip h₁, parityFlip h₀, ih]
  intro k
  obtain ⟨h₀, h₁⟩ := hpair k
  exact ⟨h₀, oddTerm h₀ h₁ (hpar k), h₁⟩

/-- No positive-length cycle for the two-step encoding stays in the admissible odd states. -/
def H1 : Prop :=
  ∀ n d : ℕ, 0 < d →
    (∀ k < d,
      Squarefree ((f^[2])^[k] n) ∧ ((f^[2])^[k] n) % 6 = 3 ∧ Squarefree (f ((f^[2])^[k] n))) →
    (f^[2])^[d] n ≠ n

/-- A two-step orbit staying in the admissible odd states cannot tend to infinity. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ k : ℕ,
      Squarefree ((f^[2])^[k] n) ∧ ((f^[2])^[k] n) % 6 = 3 ∧ Squarefree (f ((f^[2])^[k] n))) →
    ¬ Tendsto (fun k : ℕ => (f^[2])^[k] n) atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285320.main := by
  intro hcycle hescape n
  by_contra! h
  have hsf : ∀ k : ℕ, Squarefree (f^[k] n) := fun k => (h k).2
  obtain ⟨m, hodd, hmosf⟩ : ∃ m : ℕ, m % 2 = 1 ∧ ∀ k : ℕ, Squarefree (f^[k] m) := by
    by_cases hn : n % 2 = 1
    · exact ⟨n, hn, hsf⟩
    · have hn' : Squarefree n := hsf 0
      refine ⟨f n, by have := parityFlip hn'; omega, fun k => ?_⟩
      rw [← iterate_succ_apply]
      exact hsf (k + 1)
  have hadm := oddOrbit hodd hmosf
  apply hescape m hadm
  apply Injective.nat_tendsto_atTop
  apply Injective.of_lt_imp_ne
  intro i j hij heq
  have hj : j - i + i = j := by omega
  refine hcycle ((f^[2])^[i] m) (j - i) (by omega) (fun k _ => ?_) ?_
  · rw [← iterate_add_apply]
    exact hadm (k + i)
  · rwa [← iterate_add_apply, hj, eq_comm]

end OMA.R_oeis_a285320_R1
