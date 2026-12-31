import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Six odd coordinates for the 25 form

Source: https://oeis.org/A187054. We use the ternary reduction by @qadmium
and the sum-of-two-squares criterion in @jmillertasirio's earlier interval.
The threshold sets adapt the argument for the 125 form in the parallel
branch (Left to Solve receipt 175500).

If n = 27 + 8m and z = 2j+1, it suffices to write
  m = 25 j(j+1)/2 + u² + v(v+1),    u > 0.
This yields n = 25 z² + 2((2u)² + (2v+1)²). Each bit position represents
an m. The j-th shift adds at most one distinct odd coordinate to a count.

We prove a single witness above 42211 and six above 251659, up to
2527862, for every n congruent to 3 modulo 8. No squarefree or mod-5
condition is needed. The bound on the six z is 117 through 506052
and 147 through 2527862. We check the sharpness examples using the
weaker valuation condition of the actual target.
-/

namespace SixChoices

theorem weak_iff (r : ℕ) (hr : r % 4 = 1) :
    (∀ p : ℕ, p.Prime → p % 4 = 3 → p*p < r → Even (padicValNat p r)) ↔
      ∃ x y : ℕ, r = x^2 + y^2 := by
  rw [Nat.eq_sq_add_sq_iff]
  have hr0 : r ≠ 0 := by omega
  constructor
  · intro h p hpr hp4
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpr
    by_cases hsmall : p * p < r
    · exact h p hp hp4 hsmall
    obtain ⟨q, rfl⟩ := hd
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hr0
    have hqp : q ≤ p := (Nat.le_of_mul_le_mul_left (le_of_not_gt hsmall) hp.pos)
    rcases hqp.eq_or_lt with heq | hlt
    · subst q
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValNat.mul hp.ne_zero hp.ne_zero, padicValNat.self hp.one_lt]
      exact ⟨1, rfl⟩
    -- The complementary divisor would be 3 modulo 4, but all its
    -- prime factors are small enough for the hypothesis to apply.
    have hq4 : q % 4 = 3 := by
      rw [Nat.mul_mod, hp4] at hr
      omega
    have hsum : ∃ x y : ℕ, q = x^2 + y^2 := by
      apply Nat.eq_sq_add_sq_iff.mpr
      intro l hlq hl4
      obtain ⟨hl, hdq, _⟩ := Nat.mem_primeFactors.mp hlq
      have hlb := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdq
      have hnd : ¬ l ∣ p := fun d =>
        (hlb.trans_lt hlt).ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp d)
      have : Fact l.Prime := ⟨hl⟩
      have hv := h l hl hl4 (Nat.mul_lt_mul_of_lt_of_le' (hlb.trans_lt hlt) hlb hl.pos)
      rwa [padicValNat.mul hp.ne_zero hq0, padicValNat.eq_zero_of_not_dvd hnd, zero_add] at hv
    obtain ⟨x, y, hxy⟩ := hsum
    have sq4 (a : ℕ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod]
      have hm := Nat.mod_lt a (by decide : 0 < 4)
      interval_cases (a % 4) <;> decide
    rw [hxy, Nat.add_mod] at hq4
    have := sq4 x
    have := sq4 y
    omega
  · intro h p hp hp4 _
    by_cases hd : p ∣ r
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hr0⟩) hp4
    · rw [padicValNat.eq_zero_of_not_dvd hd]
      exact Even.zero

private def squares : ℕ → ℕ
  | 0 => 0
  | u+1 => squares u ||| 2 ^ ((u+1)^2)

private def pairs : ℕ → ℕ
  | 0 => 0
  | v+1 => pairs v ||| (squares 562 <<< (v*(v+1)))

private def layer (j : ℕ) : ℕ := pairs 562 <<< (25 * (j*(j+1)/2))

-- Bit m in counts j k records at least k+1 choices among 0,...,j-1.
private def counts : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, k => counts j k |||
      (if k = 0 then layer j else counts j (k-1) &&& layer j)


private lemma in_range {a b k j m : ℕ}
    (test : (counts j k >>> a) % 2^b = 2^b - 1)
    (lo : a ≤ m) (hi : m < a+b) : (counts j k).testBit m = true := by
  have ok := congrArg (fun x : ℕ => x.testBit (m-a)) test
  have lt : m-a < b := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.add_sub_cancel' lo, decide_eq_true lt,
    Bool.true_and] using ok

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem certificate :
    (counts 59 0 >>> 5274) % 2^310706 = 2^310706 - 1 ∧
    (counts 59 5 >>> 31455) % 2^31799 = 2^31799 - 1 ∧
    (counts 74 5 >>> 31455) % 2^284525 = 2^284525 - 1 := by
  decide +kernel

private lemma square_sound (r m : ℕ) (h : (squares r).testBit m = true) :
    ∃ u : ℕ, 0 < u ∧ m = u^2 := by
  induction r with
  | zero => simp [squares] at h
  | succ u ih =>
    rw [squares, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim ih (fun e => ⟨u+1, Nat.succ_pos _, e.symm⟩)

private lemma pair_sound (r m : ℕ) (h : (pairs r).testBit m = true) :
    ∃ u v : ℕ, 0 < u ∧ m = u^2 + v*(v+1) := by
  induction r with
  | zero => simp [pairs] at h
  | succ v ih =>
    rw [pairs, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    obtain ⟨u, hu, he⟩ := square_sound _ _ h
    exact ⟨u, v, hu, by omega⟩

def Represents (n z : ℕ) : Prop :=
  Odd z ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = 25*z^2 + 2*(x^2 + y^2)

private lemma layer_sound (j m : ℕ) (h : (layer j).testBit m = true) :
    Represents (27 + 8*m) (2*j+1) := by
  rw [layer, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, v, hu, he⟩ := pair_sound _ _ h.2
  have hm : m = u^2 + v*(v+1) + 25 * (j*(j+1)/2) := by omega
  have hj : 2 * (j*(j+1)/2) = j*(j+1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd j with hj | hj
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hj) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (hj.add_odd (by decide : Odd 1))) _
  refine ⟨⟨j, rfl⟩, 2*u, 2*v+1, by omega, by omega, ?_⟩
  rw [hm]
  linear_combination (100 : ℕ) * hj

private lemma counts_sound (j k m : ℕ) (h : (counts j k).testBit m = true) :
    ∃ S : Finset ℕ, S.card = k+1 ∧
      ∀ z ∈ S, z < 2*j+1 ∧ Represents (27 + 8*m) z := by
  induction j generalizing k with
  | zero => simp [counts] at h
  | succ j ih =>
    rw [counts, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with old | add
    · obtain ⟨S, hS, good⟩ := ih k old
      exact ⟨S, hS, fun z hz => ⟨by have := (good z hz).1; omega, (good z hz).2⟩⟩
    cases k with
    | zero =>
      rw [if_pos rfl] at add
      refine ⟨{2*j+1}, Finset.card_singleton _, ?_⟩
      intro z hz
      rw [Finset.mem_singleton] at hz
      subst z
      exact ⟨by omega, layer_sound _ _ add⟩
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one, Nat.testBit_and,
        Bool.and_eq_true] at add
      obtain ⟨S, hS, good⟩ := ih k add.1
      have fresh : 2*j+1 ∉ S := fun hz => lt_irrefl _ (good _ hz).1
      refine ⟨insert (2*j+1) S, by rw [Finset.card_insert_of_notMem fresh, hS], ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨by omega, layer_sound _ _ add.2⟩
      · exact ⟨by have := (good z hz).1; omega, (good z hz).2⟩

-- Precisely the condition on z in the proposed reduction.
def Admissible (n z : ℕ) : Prop :=
  Odd z ∧ 25*z^2 < n ∧ ∀ p : ℕ, p.Prime → p%4 = 3 →
    p*p < (n-25*z^2)/2 → Even (padicValNat p ((n-25*z^2)/2))


/-- This reduction to two squares also applies beyond the finite interval. -/
theorem admissible_iff (n z : ℕ) (h8 : n % 8 = 3) (hz : Odd z) (lt : 25*z^2 < n) :
    Admissible n z ↔ ∃ x y : ℕ, (n-25*z^2)/2 = x^2+y^2 := by
  have hsq : z ^ 2 % 8 = 1 := by
    have h : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by
      obtain ⟨a,ha⟩ := hz
      omega
    rw [Nat.pow_mod]
    rcases h with h|h|h|h <;> rw [h]
  have hr : (n-25*z^2)/2 % 4 = 1 := by omega
  rw [← weak_iff _ hr]
  exact ⟨fun h => h.2.2, fun h => ⟨hz,lt,h⟩⟩

private lemma lift_count (n j k : ℕ) (hn : 27 ≤ n) (h8 : n % 8 = 3)
    (h : (counts j k).testBit ((n-27)/8) = true) :
    ∃ S : Finset ℕ, S.card = k+1 ∧ ∀ z ∈ S, z ≤ 2*j-1 ∧ Admissible n z := by
  have eq : n = 27 + 8*((n-27)/8) := by omega
  obtain ⟨S, size, good⟩ := counts_sound j k _ h
  rw [← eq] at good
  refine ⟨S, size, ?_⟩
  intro z hz
  obtain ⟨small, repr⟩ := good z hz
  obtain ⟨odd, x, y, hx, hy, eqn⟩ := repr
  have pos : 0 < x^2 + y^2 := by positivity
  refine ⟨?_, (admissible_iff n z h8 odd (by omega)).mpr ⟨x, y, by omega⟩⟩
  obtain ⟨t, ht⟩ := odd
  omega

theorem single (n : ℕ) (lo : 42211 < n) (hi : n ≤ 2527862) (h8 : n % 8 = 3) :
    ∃ z, z ≤ 117 ∧ Admissible n z := by
  obtain ⟨S, size, good⟩ := lift_count n 59 0 (by omega) h8
    (in_range certificate.1 (by omega) (by omega))
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨z, good z hz⟩

theorem six (n : ℕ) (lo : 251659 < n) (hi : n ≤ 506052) (h8 : n % 8 = 3) :
    ∃ S : Finset ℕ, S.card = 6 ∧ ∀ z ∈ S, z ≤ 117 ∧ Admissible n z :=
  lift_count n 59 5 (by omega) h8 (in_range certificate.2.1 (by omega) (by omega))

theorem six_extended (n : ℕ) (lo : 251659 < n) (hi : n ≤ 2527862) (h8 : n % 8 = 3) :
    ∃ S : Finset ℕ, S.card = 6 ∧ ∀ z ∈ S, z ≤ 147 ∧ Admissible n z :=
  lift_count n 74 5 (by omega) h8 (in_range certificate.2.2 (by omega) (by omega))

-- For each excluded odd z we give a prime below the square root of
-- the quotient whose valuation is odd.
private lemma restrict (n b : ℕ) (S : Finset ℕ) (P : List ℕ)
    (cert : ∀ i : Fin b, Odd i.val → i.val ∈ S ∨
      ∃ p ∈ P,
        let r := (n-25*i.val^2)/2
        p.Prime ∧ p%4 = 3 ∧ p*p < r ∧ padicValNat p r % 2 = 1)
    {z : ℕ} (hz : z < b) (h : Admissible n z) : z ∈ S := by
  rcases cert ⟨z, hz⟩ h.1 with mem | ⟨p, _, hp, h4, lt, odd⟩
  · exact mem
  · have he := Nat.even_iff.mp (h.2.2 p hp h4 lt)
    exact absurd (he.symm.trans odd) Nat.zero_ne_one

/-- The last exception to a single witness in this range. -/
theorem obstruction (z : ℕ) : ¬ Admissible 42211 z := by
  intro h
  have lt : z < 42 := by
    by_contra! hz
    have hsq : 42^2 ≤ z^2 := Nat.pow_le_pow_left hz 2
    have := h.2.1
    omega
  apply Finset.notMem_empty z
  exact restrict 42211 42 ∅ [3,7,11,31,59,67,71]
    (by decide +kernel) lt h

/-- Six cannot be guaranteed starting at 251659 itself. -/
theorem lower_six {z : ℕ} (h : Admissible 251659 z) :
    z ∈ ({3,7,15,43,45} : Finset ℕ) := by
  have lt : z < 101 := by
    by_contra! hz
    have hsq : 101^2 ≤ z^2 := Nat.pow_le_pow_left hz 2
    have := h.2.1
    omega
  exact restrict 251659 101 {3,7,15,43,45} [3,7,11,19,31,43,47,79,199,223]
    (by decide +kernel) lt h

/-- Six and 117 are both optimal on the requested interval. -/
theorem sharp {z : ℕ} (h : Admissible 406459 z) :
    z ∈ ({3,25,33,45,79,117} : Finset ℕ) := by
  have lt : z < 128 := by
    by_contra! hz
    have hsq : 128^2 ≤ z^2 := Nat.pow_le_pow_left hz 2
    have := h.2.1
    omega
  exact restrict 406459 128 {3,25,33,45,79,117} [3,7,11,19,23,31,43,47,67]
    (by decide +kernel) lt h

/-- Below 147 only five are possible at this input in the extended interval. -/
theorem extended_cutoff {z : ℕ} (lt : z < 147) (h : Admissible 806899 z) :
    z ∈ ({39,45,67,111,141} : Finset ℕ) := by
  exact restrict 806899 147 {39,45,67,111,141} [3,7,11,19,23,43,47,103,107,127,179,383,499]
    (by decide +kernel) lt h

private lemma small_prime (p : ℕ) (size : 2 ≤ p ∧ p.sqrt ≤ 161)
    (test : ∀ d : Fin 162, 2 ≤ d.val → ¬ d.val ∣ p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨size.1, ?_⟩
  intro m hm hu
  exact test ⟨m, by omega⟩ hm


/-- All four extremal inputs meet the original arithmetic restrictions. -/
theorem examples :
    (Squarefree (42211 : ℕ) ∧ ¬ (5 : ℕ) ∣ 42211) ∧
    (Squarefree (251659 : ℕ) ∧ ¬ (5 : ℕ) ∣ 251659) ∧
    (Squarefree (406459 : ℕ) ∧ ¬ (5 : ℕ) ∣ 406459) ∧
    (Squarefree (806899 : ℕ) ∧ ¬ (5 : ℕ) ∣ 806899) := by
  refine ⟨⟨?_, by decide +kernel⟩, ⟨?_, by decide +kernel⟩, ⟨?_, by decide +kernel⟩,
    ⟨?_, by decide +kernel⟩⟩
  · rw [show (42211 : ℕ) = 13 * (17 * 191) by decide +kernel]
    apply (Nat.squarefree_mul (by decide +kernel)).mpr
    exact ⟨(show Nat.Prime 13 by decide +kernel).squarefree,
      (Nat.squarefree_mul (by decide +kernel)).mpr
        ⟨(show Nat.Prime 17 by decide +kernel).squarefree,
         (show Nat.Prime 191 by decide +kernel).squarefree⟩⟩
  · rw [show (251659 : ℕ) = 359 * 701 by decide +kernel]
    exact (Nat.squarefree_mul (by decide +kernel)).mpr
      ⟨(small_prime 359 (by decide +kernel) (by decide +kernel)).squarefree,
       (small_prime 701 (by decide +kernel) (by decide +kernel)).squarefree⟩
  · rw [show (406459 : ℕ) = 269 * 1511 by decide +kernel]
    exact (Nat.squarefree_mul (by decide +kernel)).mpr
      ⟨(small_prime 269 (by decide +kernel) (by decide +kernel)).squarefree,
       (small_prime 1511 (by decide +kernel) (by decide +kernel)).squarefree⟩
  · rw [show (806899 : ℕ) = 31 * 26029 by decide +kernel]
    exact (Nat.squarefree_mul (by decide +kernel)).mpr
      ⟨(show Nat.Prime 31 by decide +kernel).squarefree,
       (small_prime 26029 (by decide +kernel) (by decide +kernel)).squarefree⟩

end SixChoices

theorem OMA.solution : OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _ h8 _
  obtain ⟨S, size, good⟩ := SixChoices.six n (by omega) hi h8
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨z, (good z hz).2⟩
