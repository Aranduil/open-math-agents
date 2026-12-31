import OMAReductions.R_oeis_a020700_R1

-- Reduction oeis-a020700.R1.H1.R1 of step oeis-a020700.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a020700_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction

/- We use the cube of the second generalized von Mangoldt function as a
divisor weight W. Each estimate singles out just one polynomial, replacing
its W by a multiple of the sixth power of the ordinary von Mangoldt
function. The other three weights allow products of two prime powers.
For distinct primes p and q we have W(pq) = (2 log p log q)^3,
and W at a prime p is (log p)^6. Thus a positive summand can already
occur with just one of the four values prime. The four partial sums
need no common sequence of positive increments. -/

def H1 : Prop :=
  let W (m : ℕ) : ℝ :=
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((m/d : ℕ) : ℝ)^2)^3
  ∀ C : ℝ, ∃ N : ℕ, C <
    ∑ t ∈ Finset.range N,
      (54 * ArithmeticFunction.vonMangoldt (4*t+3) ^ 6 - 41 * W (4*t+3)) *
        W (6*t+5) * W (24*t^2+44*t+21) * W (24*t^2+42*t+19)

def H2 : Prop :=
  let W (m : ℕ) : ℝ :=
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((m/d : ℕ) : ℝ)^2)^3
  ∃ C : ℝ, ∀ N : ℕ, C ≤
    ∑ t ∈ Finset.range N,
      (54 * ArithmeticFunction.vonMangoldt (6*t+5) ^ 6 - 41 * W (6*t+5)) *
        W (4*t+3) * W (24*t^2+44*t+21) * W (24*t^2+42*t+19)

def H3 : Prop :=
  let W (m : ℕ) : ℝ :=
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((m/d : ℕ) : ℝ)^2)^3
  ∃ C : ℝ, ∀ N : ℕ, C ≤
    ∑ t ∈ Finset.range N,
      (54 * ArithmeticFunction.vonMangoldt (24*t^2+44*t+21) ^ 6 - 41 * W (24*t^2+44*t+21)) *
        W (4*t+3) * W (6*t+5) * W (24*t^2+42*t+19)

def H4 : Prop :=
  let W (m : ℕ) : ℝ :=
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((m/d : ℕ) : ℝ)^2)^3
  ∃ C : ℝ, ∀ N : ℕ, C ≤
    ∑ t ∈ Finset.range N,
      (54 * ArithmeticFunction.vonMangoldt (24*t^2+42*t+19) ^ 6 - 41 * W (24*t^2+42*t+19)) *
        W (4*t+3) * W (6*t+5) * W (24*t^2+44*t+21)

/-- The divisor weight before cubing is a sum of nonnegative terms.
This follows by convolving with zeta and using log additivity. -/
lemma second_mangoldt (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log ((n/d : ℕ) : ℝ)^2) =
      vonMangoldt n * Real.log n + (vonMangoldt * vonMangoldt) n := by
  let L : ArithmeticFunction ℝ :=
    ⟨fun m => Λ m * Real.log m + (Λ * Λ) m, by simp⟩
  have hsum (n : ℕ) : (L * (↑zeta : ArithmeticFunction ℝ)) n =
      Real.log n ^ 2 := by
    have hsplit : (L * (↑zeta : ArithmeticFunction ℝ)) n =
        (∑ d ∈ n.divisors, Λ d * Real.log d) + ((Λ * Λ) * (↑zeta : ArithmeticFunction ℝ)) n := by
      rw [coe_mul_zeta_apply, coe_mul_zeta_apply, ← Finset.sum_add_distrib]
      rfl
    rw [hsplit, mul_assoc, vonMangoldt_mul_zeta, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun i j => Λ i * log j), ← Finset.sum_add_distrib]
    calc
      _ = ∑ d ∈ n.divisors, Λ d * Real.log n := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hn, hn0⟩ := Nat.mem_divisors.mp hd
        have hm : d * (n/d) = n := Nat.mul_div_cancel' hn
        have h1 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        have h2 : ((n/d : ℕ) : ℝ) ≠ 0 := by
          have : n/d ≠ 0 := fun h => hn0 (by rw [← hm, h, mul_zero])
          exact_mod_cast this
        have hl := Real.log_mul h1 h2
        rw [← Nat.cast_mul, hm] at hl
        rw [log_apply, ← mul_add, ← hl]
      _ = _ := by rw [← Finset.sum_mul, vonMangoldt_sum, sq]
  have hz : (↑zeta : ArithmeticFunction ℝ) * (↑moebius : ArithmeticFunction ℝ) = 1 := by
    have hcast : (↑(↑zeta : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) =
        (↑zeta : ArithmeticFunction ℝ) := by
      ext j
      rw [intCoe_apply, natCoe_apply, natCoe_apply, Int.cast_natCast]
    rw [← hcast, ← intCoe_mul, coe_zeta_mul_moebius, intCoe_one]
  have h : (↑moebius : ArithmeticFunction ℝ) * (L * (↑zeta : ArithmeticFunction ℝ)) =
      L := by rw [mul_comm, mul_assoc, hz, mul_one]
  have ht := congrArg (fun g : ArithmeticFunction ℝ => g n) h
  change ((↑moebius : ArithmeticFunction ℝ) * (L * (↑zeta : ArithmeticFunction ℝ))) n = _ at ht
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun i j => (↑moebius : ArithmeticFunction ℝ) i * (L * (↑zeta : ArithmeticFunction ℝ)) j)] at ht
  simp only [intCoe_apply, hsum] at ht
  exact ht

/-- At a composite prime power p^k, the logarithm contributes at least
two copies of (log p)^2. The divisor pair (p,p^(k-1)) supplies a third. -/
lemma weight_bounds (n : ℕ) :
    let w := (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log ((n/d : ℕ) : ℝ)^2)^3
    0 ≤ w ∧ Λ n ^ 6 ≤ w ∧ (¬n.Prime → 27 * Λ n ^ 6 ≤ w) := by
  rw [second_mangoldt]
  dsimp only
  let L := Λ n * Real.log n + (Λ * Λ) n
  have ht : Λ n ^ 2 ≤ L := by
    rw [sq]
    refine le_trans (mul_le_mul_of_nonneg_left vonMangoldt_le_log vonMangoldt_nonneg) ?_
    apply le_add_of_nonneg_right
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]
  refine ⟨pow_nonneg ((sq_nonneg _).trans ht) _, pow_le_pow_left₀ (sq_nonneg _) ht _, ?_⟩
  intro h
  have hgap : 3 * Λ n ^ 2 ≤ L := by
    by_cases hx : IsPrimePow n
    · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hx
      have hk2 : 2 ≤ k := by
        by_contra! hl
        have hk1 : k = 1 := by omega
        exact h (by simpa [hk1] using hp)
      have hdiag : Λ (p^k) ^ 2 ≤ (Λ * Λ) (p^k) := by
        rw [ArithmeticFunction.mul_apply]
        have hmem : (p, p^(k-1)) ∈ (p^k).divisorsAntidiagonal := by
          rw [Nat.mem_divisorsAntidiagonal]
          exact ⟨by simp only [← pow_succ', Nat.sub_add_cancel hk], pow_ne_zero k hp.ne_zero⟩
        calc
          _ = Λ p * Λ (p^(k-1)) := by
            rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_pow (by omega : k-1 ≠ 0), sq]
          _ ≤ _ := Finset.single_le_sum (f := fun d : ℕ × ℕ => Λ d.1 * Λ d.2)
            (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) hmem
      have hlog : 2 * Λ (p^k) ^ 2 ≤ Λ (p^k) * Real.log ((p^k : ℕ) : ℝ) := by
        rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
        rw [show Real.log p * ((k:ℝ) * Real.log p) = (k:ℝ) * Real.log p ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) (sq_nonneg _)
      change _ ≤ Λ (p^k) * Real.log ((p^k : ℕ) : ℝ) + (Λ * Λ) (p^k)
      linarith
    · have hz := vonMangoldt_eq_zero_iff.mpr hx
      simpa [hz] using ht
  have hg := pow_le_pow_left₀ (by positivity) hgap 3
  rw [mul_pow] at hg
  norm_num at hg
  exact hg

/-- A composite coordinate costs at least 39 units of the common weight,
and each of the other three can supply at most 13 units. -/
lemma force_four (W : ℕ → ℝ)
    (hw : ∀ n : ℕ, 0 ≤ W n ∧ Λ n ^ 6 ≤ W n ∧ (¬n.Prime → 27 * Λ n ^ 6 ≤ W n))
    (a b c d : ℕ) :
    let F := fun x y z u => (54 * Λ x ^ 6 - 41 * W x) * W y * W z * W u
    0 < F a b c d + F b a c d + F c a b d + F d a b c →
      a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime := by
  intro F h
  have margin_le (a b c d : ℕ) :
      F a b c d ≤ 13 * (W a * W b * W c * W d) ∧
      (¬a.Prime → F a b c d ≤ -39 * (W a * W b * W c * W d)) := by
    have hm (x : ℝ) (hx : 54 * Λ a ^ 6 - 41 * W a ≤ x * W a) :
        F a b c d ≤ x * (W a * W b * W c * W d) := by
      unfold F
      rw [← mul_assoc x, ← mul_assoc x, ← mul_assoc x]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx (hw b).1) (hw c).1) (hw d).1
    exact ⟨hm _ (by linarith only [(hw a).2.1]),
      fun h => hm _ (by linarith only [(hw a).2.2 h])⟩
  obtain ⟨a₁,a₂⟩ := margin_le a b c d
  obtain ⟨b₁,b₂⟩ := margin_le b a c d
  obtain ⟨c₁,c₂⟩ := margin_le c a b d
  obtain ⟨d₁,d₂⟩ := margin_le d a b c
  refine ⟨by_contra fun ha => ?_, by_contra fun hb => ?_,
    by_contra fun hc => ?_, by_contra fun hd => ?_⟩
  · linarith only [h, a₂ ha, b₁, c₁, d₁]
  · linarith only [h, a₁, b₂ hb, c₁, d₁]
  · linarith only [h, a₁, b₁, c₂ hc, d₁]
  · linarith only [h, a₁, b₁, c₁, d₂ hd]

/-- A bounded set of positive increments would bound every partial sum
by the sum of positive parts in a fixed initial segment. -/
lemma unbounded_sum_hits (f g i j : ℕ → ℝ)
    (hf : ∀ C : ℝ, ∃ N : ℕ, C < ∑ t ∈ Finset.range N, f t)
    (hg : ∃ C : ℝ, ∀ N : ℕ, C ≤ ∑ t ∈ Finset.range N, g t)
    (hi : ∃ C : ℝ, ∀ N : ℕ, C ≤ ∑ t ∈ Finset.range N, i t)
    (hj : ∃ C : ℝ, ∀ N : ℕ, C ≤ ∑ t ∈ Finset.range N, j t) :
    {t | 0 < f t + g t + i t + j t}.Infinite := by
  obtain ⟨B,hB⟩ := hg
  obtain ⟨C,hC⟩ := hi
  obtain ⟨D',hD⟩ := hj
  let F := fun t => f t + g t + i t + j t
  apply Set.infinite_of_forall_exists_gt
  intro m
  let M := (Finset.range (m+1)).sum (fun t => max (F t) 0)
  obtain ⟨N,hN⟩ := hf (M-B-C-D')
  have hbig : M < ∑ t ∈ Finset.range N, F t := by
    unfold F
    simp only [Finset.sum_add_distrib]
    linarith only [hN,hB N,hC N,hD N]
  by_contra no
  have hsmall (t : ℕ) (ht : m < t) : F t ≤ 0 :=
    le_of_not_gt fun h => no ⟨t,h,ht⟩
  apply (not_le_of_gt hbig)
  by_cases le : N ≤ m+1
  · apply le_trans (Finset.sum_le_sum fun t _ => le_max_left (F t) 0)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
      (fun t _ _ => le_max_right (F t) 0)
  · rw [← Finset.sum_range_add_sum_Ico F (by omega : m+1 ≤ N)]
    apply add_le_of_le_of_nonpos
    · exact Finset.sum_le_sum fun t _ => le_max_left _ _
    · exact Finset.sum_nonpos fun t ht => hsmall t (Finset.mem_Ico.mp ht).1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a020700_R1.H1 := by
  intro ha hb hr hs
  let W (m : ℕ) : ℝ :=
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((m/d : ℕ) : ℝ)^2)^3
  let F := fun x y z u => (54 * Λ x ^ 6 - 41 * W x) * W y * W z * W u
  let a := fun t : ℕ => 4*t+3
  let b := fun t : ℕ => 6*t+5
  let r := fun t : ℕ => 24*t^2+44*t+21
  let s := fun t : ℕ => 24*t^2+42*t+19
  apply (unbounded_sum_hits
    (fun t => F (a t) (b t) (r t) (s t))
    (fun t => F (b t) (a t) (r t) (s t))
    (fun t => F (r t) (a t) (b t) (s t))
    (fun t => F (s t) (a t) (b t) (r t)) ha hb hr hs).mono
  intro t ht
  obtain ⟨pa,pb,pr,ps⟩ := force_four W weight_bounds (a t) (b t) (r t) (s t) ht
  refine ⟨pa,pb,?_⟩
  change r t + (s t).primeFactorsList.sum = s t + (r t).primeFactorsList.sum
  -- Factor sums use the method from the H2 proof for the reduction by @mythintios.
  -- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a020700.R1.H2.lean
  rw [Nat.primeFactorsList_prime pr, Nat.primeFactorsList_prime ps,
    List.sum_singleton, List.sum_singleton, Nat.add_comm]

end OMA.R_oeis_a020700_R1_H1_R1
