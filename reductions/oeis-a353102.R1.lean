import OMAStatements.S_oeis_a353102

-- Reduction oeis-a353102.R1 of A353102: Primes of the form 2^k + 3^k + 6.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a353102_R1

/-- Keep k in [2,N] when every prime divisor of f k exceeds the fourth root
of f k. Count all divisors d > 1 congruent to 1 modulo 12 once per incidence.
The excess of the sample size over twice this count is unbounded above. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ,
    let f := fun k : ℕ => 2 ^ k + 3 ^ k + 6
    let s := (Finset.Icc 2 N).filter fun k => f k < (f k).minFac ^ 4
    2 * (∑ k ∈ s, ((f k).divisors.filter (fun d => 1 < d ∧ d % 12 = 1)).card) + B ≤ s.card

/-- Keep k in [2,N] when every prime divisor of f k exceeds the fourth root
of f k. Count prime divisors below the square root of f k in the classes
-1 and -(f k) modulo 12. Twice this count is at most the sample size
plus an absolute constant. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    let f := fun k : ℕ => 2 ^ k + 3 ^ k + 6
    let s := (Finset.Icc 2 N).filter fun k => f k < (f k).minFac ^ 4
    2 * (∑ k ∈ s, ((f k).primeFactors.filter (fun p =>
      p ^ 2 < f k ∧ (p % 12 = 11 ∨ p % 12 + f k % 12 = 12))).card) ≤ s.card + C

lemma term_mod_twelve (k : ℕ) (hk : 2 ≤ k) :
    (2 ^ k + 3 ^ k + 6) % 12 = 5 ∨ (2 ^ k + 3 ^ k + 6) % 12 = 7 := by
  have h : (2 ^ k % 12 = 4 ∧ 3 ^ k % 12 = 9) ∨
      (2 ^ k % 12 = 8 ∧ 3 ^ k % 12 = 3) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ, pow_succ, Nat.mul_mod, Nat.mul_mod (3^k)]
      rcases ih with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> decide
  rw [Nat.add_mod, Nat.add_mod (2^k)]
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> decide

/-- Each complementary divisor pair has exactly one member congruent to
1 or 11 modulo 12. The pair containing 1 contributes the constant term. -/
lemma split_by_residue (n : ℕ) (hn : n % 12 = 5 ∨ n % 12 = 7) :
    n.divisors.card = 2 * (1 +
      (n.divisors.filter (fun d => 1 < d ∧ d % 12 = 1)).card +
      (n.divisors.filter (fun d => d % 12 = 11)).card) := by
  have hn0 : n ≠ 0 := by omega
  let good : ℕ → Prop := fun d => d % 12 = 1 ∨ d % 12 = 11
  have swap (d : ℕ) (hd : d ∈ n.divisors) : good (n / d) ↔ ¬ good d := by
    have tab : ∀ a b : Fin 12, (a.val * b.val % 12 = 5 ∨ a.val * b.val % 12 = 7) →
        ((a.val = 1 ∨ a.val = 11) ↔ ¬ (b.val = 1 ∨ b.val = 11)) := by decide
    have he : n / d * d % 12 = 5 ∨ n / d * d % 12 = 7 := by
      rwa [Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
    rw [Nat.mul_mod] at he
    exact tab ⟨n / d % 12, Nat.mod_lt _ (by decide)⟩ ⟨d % 12, Nat.mod_lt _ (by decide)⟩ he
  have mem (d : ℕ) (hd : d ∈ n.divisors) : n / d ∈ n.divisors := by
    exact Nat.mem_divisors.mpr ⟨⟨d, (Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1).symm⟩, hn0⟩
  have inv (d : ℕ) (hd : d ∈ n.divisors) : n / (n / d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn0
  have same : (n.divisors.filter good).card = (n.divisors.filter (fun d => ¬ good d)).card := by
    apply Finset.card_bij (fun d _ => n / d)
    · intro d hd
      obtain ⟨hd,hg⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨mem d hd, fun h => (swap d hd).mp h hg⟩
    · intro d hd e he h
      change n / d = n / e at h
      simpa only [inv d (Finset.mem_filter.mp hd).1, inv e (Finset.mem_filter.mp he).1]
        using congrArg (fun t => n / t) h
    · intro d hd
      obtain ⟨hd,hg⟩ := Finset.mem_filter.mp hd
      exact ⟨n / d, Finset.mem_filter.mpr ⟨mem d hd, (swap d hd).mpr hg⟩, inv d hd⟩
  have halves := Finset.card_filter_add_card_filter_not (s := n.divisors) good
  have part : n.divisors.filter good = insert 1
      ((n.divisors.filter (fun d => 1 < d ∧ d % 12 = 1)) ∪
       (n.divisors.filter (fun d => d % 12 = 11))) := by
    ext d
    simp only [good, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    by_cases h : d = 1
    · subst d
      simp [Nat.one_mem_divisors.mpr hn0]
    · by_cases hd : d ∈ n.divisors
      · simp only [hd, true_and, h, false_or]
        omega
      · simp [h, hd]
  have dis : Disjoint (n.divisors.filter (fun d => 1 < d ∧ d % 12 = 1))
      (n.divisors.filter (fun d => d % 12 = 11)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    have := (Finset.mem_filter.mp hd).2.2
    have := (Finset.mem_filter.mp hd').2
    omega
  rw [← same, part, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint dis]
    at halves
  omega

lemma divisor_bound {n : ℕ} (hn : n % 12 = 5 ∨ n % 12 = 7) :
    1 ≤ (n.divisors.filter (fun d => 1 < d ∧ d % 12 = 1)).card +
      (n.divisors.filter (fun d => d % 12 = 11)).card +
      (if n.Prime then 1 else 0) := by
  by_cases hp : n.Prime
  · rw [if_pos hp]
    omega
  obtain ⟨d, hd, hd2, hdn⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n)).mp hp
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.one_mem_divisors.mpr hn0, Nat.mem_divisors.mpr ⟨hd, hn0⟩, Nat.mem_divisors_self n hn0⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton,
    split_by_residue _ hn] at hcard
  omega

/-- For any finite sample, subtracting both divisor counts from its size
gives a lower bound on the number of prime values. A product of three
distinct primes can contribute more than once to the divisor counts. -/
lemma count_bound (s : Finset ℕ) (hs : ∀ k ∈ s, 2 ≤ k) :
    s.card ≤
      (∑ k ∈ s, ((2 ^ k + 3 ^ k + 6).divisors.filter
        (fun d => 1 < d ∧ d % 12 = 1)).card) +
      (∑ k ∈ s, ((2 ^ k + 3 ^ k + 6).divisors.filter
        (fun d => d % 12 = 11)).card) +
      (s.filter fun k => (2 ^ k + 3 ^ k + 6).Prime).card := by
  have h := Finset.sum_le_sum (s := s) (fun k hk => divisor_bound (term_mod_twelve k (hs k hk)))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_boole,
    Nat.cast_id] using h

/-- A composite divisor of a surviving term has at least two prime factors
with multiplicity and so lies above the square root. -/
lemma small_prime {n d : ℕ} (hr : n < n.minFac ^ 4)
    (hd : d ∣ n) (hd1 : 1 < d) (hs : d^2 < n) : d.Prime := by
  by_contra hc
  have hmd := Nat.minFac_prime (show d ≠ 1 by omega)
  have hl := Nat.minFac_le_of_dvd hmd.two_le ((Nat.minFac_dvd d).trans hd)
  have hu := Nat.minFac_sq_le_self (show 0 < d by omega) hc
  have hle : n.minFac ^ 4 ≤ d ^ 2 := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hl 2).trans hu) 2
  exact hr.not_ge (hle.trans hs.le)

/-- Replace a divisor congruent to -1 by the smaller member of its
complementary pair. Its residue determines which member was used. -/
lemma short_count {n : ℕ} (hn : n % 12 = 5 ∨ n % 12 = 7)
    (hr : n < n.minFac ^ 4) :
    (n.divisors.filter (fun d => d % 12 = 11)).card ≤
      (n.primeFactors.filter (fun p => p^2 < n ∧
        (p % 12 = 11 ∨ p % 12 + n % 12 = 12))).card := by
  let pick := fun d : ℕ => if d^2 < n then d else n / d
  let J := n.divisors.filter (fun d => d % 12 = 11)
  have hn0 : n ≠ 0 := by omega
  have good (d : ℕ) (hd : d ∈ J) : n / d % 12 + n % 12 = 12 := by
    obtain ⟨hm,hrd⟩ := Finset.mem_filter.mp hd
    have he := congrArg (fun m : ℕ => m % 12) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1)
    change d * (n / d) % 12 = n % 12 at he
    rw [Nat.mul_mod, hrd] at he
    omega
  have recover (d : ℕ) (hd : d ∈ J) :
      (if pick d % 12 = 11 then pick d else n / pick d) = d := by
    have hv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hm := (Finset.mem_filter.mp hd).2
    have hc := good d hd
    unfold pick
    split
    · simp
    · rw [if_neg (by omega), Nat.div_div_self hv hn0]
  apply Finset.card_le_card_of_injOn pick
  · intro d hd
    have hv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hm := (Finset.mem_filter.mp hd).2
    have hc := good d hd
    have he := Nat.mul_div_cancel' hv
    have hlow := Nat.mod_le (n / d) 12
    have hj : pick d ∣ n ∧ 1 < pick d ∧ (pick d)^2 < n ∧
        (pick d % 12 = 11 ∨ pick d % 12 + n % 12 = 12) := by
      unfold pick
      split
      · exact ⟨hv, by omega, by assumption, Or.inl hm⟩
      · rename_i h
        have hl : n / d < d := by
          rcases lt_trichotomy (n / d) d with hlt|heq|hgt
          · exact hlt
          · omega
          · exact False.elim (h (by rw [sq]; exact (Nat.mul_lt_mul_of_pos_left hgt
              (show 0 < d by omega)).trans_eq he))
        refine ⟨⟨d,(Nat.div_mul_cancel hv).symm⟩, by omega, ?_, Or.inr hc⟩
        rw [sq]
        exact (Nat.mul_lt_mul_of_pos_right hl (by omega)).trans_eq he
    obtain ⟨hdiv,h1,h2,hres⟩ := hj
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨small_prime hr hdiv h1 h2, hdiv, hn0⟩, h2, hres⟩
  · intro d hd e he eq
    exact (recover d hd).symm.trans
      ((congrArg (fun p => if p % 12 = 11 then p else n / p) eq).trans (recover e he))

lemma term_increasing : StrictMono (fun k : ℕ => 2 ^ k + 3 ^ k + 6) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [pow_succ]
  have : 0 < (2:ℕ)^k := pow_pos (by decide) _
  omega

/-- If A and U are the two counts on a sample of size R, the number
of exponents giving prime terms is at least R - A - U. Use a prefix where R - 2A
beats the uniform bound on 2U - R by more than 2m. -/
lemma many_exponents (h₁ : H1) (h₂ : H2) (m : ℕ) :
    ∃ s : Finset ℕ, m < s.card ∧ ∀ k ∈ s, (2 ^ k + 3 ^ k + 6).Prime := by
  obtain ⟨C,hC⟩ := h₂
  obtain ⟨N,hN⟩ := h₁ (C + 2*m + 1)
  specialize hC N
  let s := (Finset.Icc 2 N).filter fun k => 2 ^ k + 3 ^ k + 6 < (2 ^ k + 3 ^ k + 6).minFac ^ 4
  have hs : ∀ k ∈ s, 2 ≤ k :=
    fun _ hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hb := count_bound s hs
  have upper := Finset.sum_le_sum (s := s) (fun k hk =>
    short_count (term_mod_twelve k (hs k hk)) (Finset.mem_filter.mp hk).2)
  refine ⟨s.filter (fun k => (2 ^ k + 3 ^ k + 6).Prime), ?_,
    fun _ hk => (Finset.mem_filter.mp hk).2⟩
  dsimp only at hN hC
  unfold s at hb upper ⊢
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353102.main := by
  intro h₁ h₂ hf
  obtain ⟨s, hcard, hs⟩ := many_exponents h₁ h₂ hf.toFinset.card
  refine hcard.not_ge (Finset.card_le_card_of_injOn (fun k : ℕ => 2 ^ k + 3 ^ k + 6) ?_
    term_increasing.injective.injOn)
  intro k hk
  exact hf.mem_toFinset.mpr ⟨hs k hk, k, rfl⟩

end OMA.R_oeis_a353102_R1
