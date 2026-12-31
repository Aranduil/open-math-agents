import OMAStatements.S_oeis_a087669

-- Reduction oeis-a087669.R2 of A087669: The smallest index m such that b(m) is an integer, where b(0)=(2n+1)/n and b(k+1)=b(k)*floor(b(k)) for k>=0.
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a087669_R2

open OMA.S_oeis_a087669

-- Write n = 2^s m with m odd and take the least k with s < 2^k.
-- At time k the numerator over m is A. The next multiplication by
-- the floor L either cancels m, removes a proper part, or retains it.
-- The initial doubling observation is due to @thejaytang (note 776695).

-- A strict drop, leaving a nontrivial proper divisor of m.
def H1 : Prop :=
  ∀ s m k t : ℕ, Odd m → 1 < m → s+t+1 = 2^k → (k = 0 ∨ 2^(k-1) ≤ s) →
    let A := 2^(2^k)*m + 2^t
    let L := A/m
    ¬ m ∣ L → ¬ Nat.Coprime L m →
    ∃ j : ℕ, (f^[j] (((A*L : ℕ) : ℚ) / m)).den = 1

-- No drop on the first multiplication following the dyadic phase.
def H2 : Prop :=
  ∀ s m k t : ℕ, Odd m → 1 < m → s+t+1 = 2^k → (k = 0 ∨ 2^(k-1) ≤ s) →
    let A := 2^(2^k)*m + 2^t
    let L := A/m
    Nat.Coprime L m →
    ∃ j : ℕ, (f^[j] (((A*L : ℕ) : ℚ) / m)).den = 1

-- The doubling phase from @thejaytang's note 776695, stopped exactly
-- when the power of two in the original denominator has been absorbed.
lemma phase (n : ℕ) (hn : 0 < n) :
    ∃ s m k t : ℕ, n = 2^s * m ∧ Odd m ∧ s + t + 1 = 2^k ∧
      (k = 0 ∨ 2^(k-1) ≤ s) ∧
      f^[k] ((2*n+1 : ℚ) / n) = (((2^(2^k)*m + 2^t : ℕ) : ℚ) / m) := by
  obtain ⟨s, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hmpos : 0 < m := by
    rcases hm with ⟨z, hz⟩
    omega
  have hs : 2^s ≤ n := by rw [he]; exact Nat.le_mul_of_pos_right _ hmpos
  have hex : ∃ i : ℕ, s < 2^i := ⟨s, Nat.lt_two_pow_self⟩
  let k := Nat.find hex
  have hk : s < 2^k := Nat.find_spec hex
  have before (j : ℕ) (hj : j < k) : 2^j ≤ s :=
    le_of_not_gt (Nat.find_min hex hj)
  let t := 2^k - 1 - s
  have ht : s + t + 1 = 2^k := by dsimp [t]; omega
  have hprev : k = 0 ∨ 2^(k-1) ≤ s := by
    by_cases h : k = 0
    · exact Or.inl h
    · exact Or.inr (before (k-1) (by omega))
  refine ⟨s, m, k, t, he, hm, ht, hprev, ?_⟩
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have orbit (j : ℕ) (hj : j ≤ k) :
      f^[j] ((2*n+1 : ℚ) / n) =
        (2 : ℚ)^(2^j : ℕ) + (2 : ℚ)^(2^j - 1 : ℕ) / n := by
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply]
      norm_num
      field_simp <;> ring
    | succ j ih =>
      have hb := before j hj
      have hpow : 0 < (2 : ℕ)^j := by positivity
      have hr : 2^(2^j - 1 : ℕ) < n :=
        lt_of_lt_of_le (Nat.pow_lt_pow_right (show (1 : ℕ) < 2 by decide)
          (show (2 : ℕ)^j - 1 < s by omega)) hs
      have hfrac : (2 : ℚ)^(2^j - 1 : ℕ) / n < 1 :=
        (div_lt_one (by positivity)).2 (by exact_mod_cast hr)
      have hfloor : ⌊(2 : ℚ)^(2^j : ℕ) + (2 : ℚ)^(2^j - 1 : ℕ) / n⌋ =
          (2 : ℤ)^(2^j : ℕ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
      have e₁ : (2 : ℕ)^j + 2^j = 2^(j+1) := by rw [pow_succ]; omega
      have e₂ : (2 : ℕ)^j - 1 + 2^j = 2^(j+1) - 1 := by omega
      rw [Function.iterate_succ_apply', ih (by omega), f, hfloor]
      push_cast
      rw [add_mul, div_mul_eq_mul_div, ← pow_add, ← pow_add, e₁, e₂]
  rw [orbit k le_rfl, show (2 : ℕ)^k - 1 = s + t by omega, pow_add, he]
  push_cast
  have hmq : (m : ℚ) ≠ 0 := by positivity
  field_simp <;> ring

-- One step of the numerator update, as in @JasperFrancois's PR 274612.
lemma after_phase (A m : ℕ) : f ((A : ℚ) / m) = ((A*(A/m) : ℕ) : ℚ) / m := by
  rw [f, Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat, Int.cast_natCast,
    Nat.cast_mul, div_mul_eq_mul_div]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087669.main := by
  intro drop keep n hn
  obtain ⟨s, m, k, t, eq, odd, exp, least, atK⟩ := phase n hn
  have nz : m ≠ 0 := by
    rintro rfl
    simp at eq
    omega
  let A := 2^(2^k)*m + 2^t
  let L := A/m
  have post : f^[k+1] ((2*n+1 : ℚ) / n) = ((A*L : ℕ) : ℚ) / m := by
    rw [Function.iterate_succ_apply', atK, after_phase]
  by_cases full : m ∣ L
  · exact ⟨k+1, by
      rw [post]
      exact (Rat.den_div_natCast_eq_one_iff _ _ nz).mpr (dvd_mul_of_dvd_right full _)⟩
  have big : 1 < m := by
    by_contra! small
    exact full (by rw [show m = 1 by omega]; exact one_dvd _)
  have rest : ∃ j : ℕ, (f^[j] (((A*L : ℕ) : ℚ) / m)).den = 1 := by
    by_cases cop : Nat.Coprime L m
    · exact keep s m k t odd big exp least cop
    · exact drop s m k t odd big exp least full cop
  obtain ⟨j, hj⟩ := rest
  exact ⟨j+(k+1), by rw [Function.iterate_add_apply, post]; exact hj⟩

end OMA.R_oeis_a087669_R2
