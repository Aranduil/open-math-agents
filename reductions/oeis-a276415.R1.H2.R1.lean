import OMAReductions.R_oeis_a276415_R1

-- Reduction oeis-a276415.R1.H2.R1 of step oeis-a276415.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a276415_R1_H2_R1

open OMA.S_oeis_a276415

/- The first 990000 inputs are covered by a bit sieve below.
For larger n let S be the power pairs with residual m > 1 and no
divisor in (1, n^(1/4)]. We need two pairs to escape both of these tests.
The first removes pairs with a divisor in (n^(1/4), n^(1/3)].
The second removes pairs with a divisor in (n^(1/3), sqrt m].
Each test may remove up to half of S minus one, even with arbitrary
overlap. Every composite in S is removed by at least one test. -/

private lemma pair_bound (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset ?_
  rintro ⟨p,x,y⟩ ⟨_, h⟩
  change p + x ^ 3 + y ^ 4 = n at h
  have hx : x ≤ x ^ 3 := Nat.le_self_pow (by decide) x
  have hy : y ≤ y ^ 4 := Nat.le_self_pow (by decide) y
  exact ⟨show p ≤ n by omega, show x ≤ n by omega, show y ≤ n by omega⟩

private lemma two_pairs {n p q x y u v : ℕ}
    (hp : P n p x y) (hq : P n q u v) (hne : (x,y) ≠ (u,v)) : 2 ≤ a n := by
  have h : (p,x,y) ≠ (q,u,v) := fun e => hne (congrArg Prod.snd e)
  calc
    2 = Set.ncard ({(p,x,y),(q,u,v)} : Set (ℕ × ℕ × ℕ)) := by simp [h]
    _ ≤ a n := by
      apply Set.ncard_le_ncard _ (pair_bound n)
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq]
      exact ⟨hp,hq⟩

-- In base 2^d, a string of k ones sets the bit at every multiple d*j for j < k.
private lemma geom_bit {d k j : ℕ} (hd : 2 ≤ d) (hj : j < k) :
    (∑ i ∈ Finset.range k, (2^d : ℕ)^i).testBit (d*j) = true := by
  have lt : 1 < 2^d := one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega)
  have he (s : ℕ) :
      (∑ i ∈ Finset.range (s+1), (2^d : ℕ)^i) =
       1 + 2^d * (∑ i ∈ Finset.range s, (2^d : ℕ)^i) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
    simp_rw [pow_succ']
  induction j generalizing k with
  | zero =>
    obtain _|k := k
    · omega
    rw [he, Nat.mul_zero, Nat.testBit_zero, Nat.add_mod, Nat.mul_mod]
    have h2 : (2:ℕ) ∣ 2^d := dvd_pow_self _ (by omega)
    simp [Nat.mod_eq_zero_of_dvd h2]
  | succ j ih =>
    obtain _|k := k
    · omega
    rw [he, Nat.mul_succ, Nat.add_comm (d*j), ← Nat.testBit_shiftRight,
      Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt lt, zero_add]
    exact ih (by omega)

private lemma multiple_bit {d n b : ℕ} (hd : 2 ≤ d) (hn : n ≤ b) (h : d ∣ n) :
    (((1 <<< (d * (b / d + 1)) : ℕ) - 1) / ((1 <<< d) - 1)).testBit n = true := by
  obtain ⟨j, rfl⟩ := h
  have lt : 1 < 2^d := one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul, ← Nat.geomSum_eq lt]
  apply geom_bit hd
  apply Nat.lt_succ_of_le
  exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by simpa [mul_comm] using hn)

private lemma mark_multiple {d n b : ℕ} (L : List ℕ) (hd : d ∈ L)
    (hn : n ≤ b) (h : d+2 ∣ n) :
    (L.foldr (fun i acc =>
      acc ||| (((1 <<< ((i + 2) * (b / (i + 2) + 1))) - 1) / ((1 <<< (i + 2)) - 1))) (0 : ℕ)).testBit n
        = true := by
  induction L with
  | nil => simp at hd
  | cons i L ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hd with rfl|ht
    · exact Or.inr (multiple_bit (by omega) hn h)
    · exact Or.inl (ih ht)

-- Discard 0, 1 and multiples of every d in [2,z]. Losing primes up to z is harmless.
private lemma mask_prime {p b z : ℕ} (hp : p ≤ b) (hz : b < (z+1)*(z+1))
    (h :
      let bad := (List.range (z-1)).foldr (fun i acc =>
        acc ||| (((1 <<< ((i + 2) * (b / (i + 2) + 1))) - 1) / ((1 <<< (i + 2)) - 1))) (0 : ℕ)
      (((1 <<< (b+1)) - 1) ^^^ (bad ||| 3)).testBit p = true) : p.Prime := by
  dsimp only at h
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show p < b+1 by omega), Nat.testBit_or] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨?_, ?_⟩
  · by_contra! hp2
    have ht : (3:ℕ).testBit p = true := by interval_cases p <;> decide
    simp [ht] at h
  intro m hm hms hd
  have s : p.sqrt < z+1 := Nat.sqrt_lt.mpr (hp.trans_lt hz)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hi : i ∈ List.range (z-1) := List.mem_range.mpr (by omega)
  rw [mark_multiple _ hi hp hd] at h
  simp at h

private lemma some_shift {e b n : ℕ} (hn : n ≤ b) (L : List ℕ) (mask : ℕ)
    (hm : ∀ p ≤ b, mask.testBit p = true → p.Prime)
    (hh : (L.foldr (fun i acc =>
       acc ||| (mask <<< ((2 * (i % 14) + e)^3+(i / 14)^4))) (0 : ℕ)).testBit n = true) :
    ∃ p u y : ℕ, P n p (2 * u + e) y := by
  induction L with
  | nil => simp at hh
  | cons i L ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at hh
    rcases hh with h|h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨_, i % 14, i / 14, hm _ ((Nat.sub_le _ _).trans hn) h.2, ?_⟩
      rw [Nat.add_assoc]
      exact Nat.sub_add_cancel h.1

private lemma bits_in_range {a b start len n : ℕ}
    (cert : ((a &&& b) >>> start) % (1 <<< len) = (1 <<< len) - 1)
    (lo : start ≤ n) (hi : n < start + len) :
    a.testBit n = true ∧ b.testBit n = true := by
  have hk : n - start < len := by omega
  have he : start + (n - start) = n := Nat.add_sub_of_le lo
  rw [Nat.shiftLeft_eq, one_mul] at cert
  have h := congrArg (fun u : ℕ => u.testBit (n - start)) cert
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, he,
    Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.true_and, Nat.testBit_and,
    Bool.and_eq_true] using h

-- The translated prime masks are inspired by the finite sibling proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c28a019ff01ff70adc89647e8f1b23253b434e50/proofs/oeis-a276415.R1.H1.lean#L123-L132 (via LTS Wiki).
-- Here geometric sums sieve all multiples in parallel. The two masks split x by parity.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private lemma initial_segment (n : ℕ) (lo : 10000 < n) (hi : n ≤ 1000000) :
    2 ≤ a n := by
  let bad := (List.range 999).foldr (fun i acc =>
    acc ||| (((1 <<< ((i + 2) * (1000000 / (i + 2) + 1))) - 1) / ((1 <<< (i + 2)) - 1))) (0 : ℕ)
  let good := ((1 <<< 1000001) - 1) ^^^ (bad ||| 3)
  let hits := fun e : ℕ => (List.range 196).foldr (fun i acc =>
    acc ||| (good <<< ((2 * (i % 14) + e)^3+(i / 14)^4))) (0 : ℕ)
  have cert : ((hits 0 &&& hits 1) >>> 10001) % (1 <<< 990000) = (1 <<< 990000) - 1 := by
    unfold hits good bad
    decide +kernel
  have h := bits_in_range cert (n := n) lo (by omega)
  have hm : ∀ p ≤ 1000000, good.testBit p = true → p.Prime :=
    fun _ hp => mask_prime (z := 1000) hp (by decide)
  obtain ⟨p,x,y,hp⟩ := some_shift (e := 0) hi (List.range 196) good hm h.1
  obtain ⟨q,u,v,hq⟩ := some_shift (e := 1) hi (List.range 196) good hm h.2
  exact two_pairs hp hq (fun hxy => by
    have hxu : 2 * x + 0 = 2 * u + 1 := congrArg Prod.fst hxy
    omega)

/-- Each composite that survives sieving up to the cube root contributes
its own pair to the large-divisor projection of the wider sifted set. -/
private lemma sieve_bound (n : ℕ) (box : Finset (ℕ × ℕ)) :
    let r := fun w : ℕ × ℕ => n - (w.1 ^ 3 + w.2 ^ 4)
    let sift := fun k : ℕ => box.filter fun w => 1 < r w ∧ n < (r w).minFac ^ k
    let divs := Finset.Icc (Nat.nthRoot 3 n + 1) n.sqrt
    let big := (sift 4 ×ˢ divs).filter fun t => t.2 ^ 2 ≤ r t.1 ∧ t.2 ∣ r t.1
    (sift 3).card ≤ a n + (big.image Prod.fst).card := by
  intro r sift divs big
  let good := fun w => (r w).Prime
  have hp : ((sift 3).filter good).card ≤ a n := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun w => (r w, w)) ?_ ?_ (pair_bound n)
    · intro w hw
      have hw' : (r w).Prime := (Finset.mem_filter.mp hw).2
      have hr : 0 < n - (w.1 ^ 3 + w.2 ^ 4) := hw'.pos
      refine ⟨hw', ?_⟩
      change n - (w.1 ^ 3 + w.2 ^ 4) + w.1 ^ 3 + w.2 ^ 4 = n
      omega
    · intro u _ v _ e
      exact congrArg Prod.snd e
  have hb : ((sift 3).filter fun w => ¬good w).card ≤ (big.image Prod.fst).card := by
    apply Finset.card_le_card
    intro w hw
    refine Finset.mem_image.mpr ⟨(w, (r w).minFac), ?_, rfl⟩
    · obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw', hr, h3⟩ := Finset.mem_filter.mp hs
      have h4 : n < (r w).minFac ^ 4 :=
        h3.trans_le (Nat.pow_le_pow_right (Nat.minFac_pos _) (by decide))
      have hsquare := Nat.minFac_sq_le_self (by omega : 0 < r w) hc
      have hdiv : (r w).minFac ∈ divs := by
        apply Finset.mem_Icc.mpr
        refine ⟨(Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mpr h3, Nat.le_sqrt.mpr ?_⟩
        rw [← pow_two]
        exact hsquare.trans (Nat.sub_le _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hw', hr, h4⟩, hdiv⟩, hsquare, Nat.minFac_dvd _⟩
  rw [← Finset.card_filter_add_card_filter_not good]
  exact Nat.add_le_add hp hb

/-- Retain at least half the fourth-root survivors plus one when
sieving the translated box through the cube root. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n →
    let box := Finset.range (Nat.nthRoot 3 n + 1) ×ˢ Finset.range (Nat.nthRoot 4 n + 1)
    let r := fun w : ℕ × ℕ => n - (w.1 ^ 3 + w.2 ^ 4)
    let sift := fun k : ℕ => box.filter fun w => 1 < r w ∧ n < (r w).minFac ^ k
    (sift 4).card + 2 ≤ 2 * (sift 3).card

/-- At most half the fourth-root survivors minus one are hit by a divisor
strictly above the cube root and at most the residual square root.
Projecting to the power pair avoids charging it twice for different divisors. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n →
    let box := Finset.range (Nat.nthRoot 3 n + 1) ×ˢ Finset.range (Nat.nthRoot 4 n + 1)
    let r := fun w : ℕ × ℕ => n - (w.1 ^ 3 + w.2 ^ 4)
    let s := box.filter fun w => 1 < r w ∧ n < (r w).minFac ^ 4
    let divs := Finset.Icc (Nat.nthRoot 3 n + 1) n.sqrt
    let big := (s ×ˢ divs).filter fun t => t.2 ^ 2 ≤ r t.1 ∧ t.2 ∣ r t.1
    2 * (big.image Prod.fst).card + 2 ≤ s.card

theorem main : H1 → H2 → OMA.R_oeis_a276415_R1.H2 := by
  intro h₁ h₂ n hn
  have h : 2 ≤ a n := by
    by_cases hu : n ≤ 1000000
    · exact initial_segment n hn hu
    · have hl : 1000000 < n := by omega
      have hb := sieve_bound n (Finset.range (Nat.nthRoot 3 n + 1) ×ˢ
        Finset.range (Nat.nthRoot 4 n + 1))
      have hs := h₁ n hl
      have hd := h₂ n hl
      dsimp only at hs hd hb
      omega
  exact ⟨fun _ => by omega, fun h₁' => by omega⟩

end OMA.R_oeis_a276415_R1_H2_R1
