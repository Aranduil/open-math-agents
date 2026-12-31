import OMAReductions.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
We prove the positive Möbius sum assertion for an interval of both parities
and give a family of dilations by arbitrary squarefree numbers coprime to
the primes through 109. For a multiplier with negative Möbius value we need
two negative summands before scaling. We certify both signs by a single
construction on subsets of these primes. The two-prime witnesses in the
preceding intervals (by @kimihiro64 and @qwe75983) motivate the use of
squarefree products here. The number of factors is allowed to vary.
-/

namespace SignedProducts

open ArithmeticFunction

def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

def Good : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ p.Coprime ps.prod ∧ Good ps

theorem good : Good primes := by
  unfold primes
  simp only [Good]
  decide +kernel

/-- Shift by x if the current product has the requested sign. -/
def stop (v x : ℕ) (b : Bool) : ℕ := cond b (Nat.shiftLeft v x) 0

/-- At each prime either skip it or include it and flip the sign bit.
Stopping at the first product over the cap can only omit witnesses. -/
def shifts (v cap : ℕ) (ps : List ℕ) : ℕ → Bool → ℕ :=
  List.rec (motive := fun _ => ℕ → Bool → ℕ) (stop v)
    (fun p _ recs x b =>
      cond (Nat.ble (Nat.mul x p) cap)
        (Nat.lor (recs x b) (recs (Nat.mul x p) (!b)))
        (stop v x b)) ps

/-- One summand can be restricted to a smaller range to save large shifts. -/
def sums (cap : ℕ) (b : Bool) : ℕ :=
  shifts (shifts 1 cap primes 1 b) 300000 primes 1 b

def full (x s len : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight x s) (Nat.pow 2 len)) (Nat.sub (Nat.pow 2 len) 1)

theorem stop_sound {v x t c : ℕ} {b : Bool} (hx : 0 < x)
    (hm : moebius (c * x) = if b then 1 else -1)
    (h : (stop v x b).testBit t = true) :
    ∃ a : ℕ, 0 < a ∧ a ≤ t ∧ moebius (c * a) = 1 ∧ v.testBit (t - a) = true := by
  cases b with
  | false => simp [stop] at h
  | true =>
    change (v <<< x).testBit t = true at h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨x, hx, h.1, hm, h.2⟩

/-- Each selected prime is coprime to the multiplier and all earlier factors.
We maintain the desired sign for the scaled product throughout the recursion. -/
theorem shifts_sound {v cap t c : ℕ} (ps : List ℕ) (hps : Good ps)
    (x : ℕ) (b : Bool) (hx : 0 < x) (hc : Nat.Coprime (c * x) ps.prod)
    (hm : moebius (c * x) = if b then 1 else -1)
    (h : (shifts v cap ps x b).testBit t = true) :
    ∃ a : ℕ, 0 < a ∧ a ≤ t ∧ moebius (c * a) = 1 ∧ v.testBit (t - a) = true := by
  induction ps generalizing x b with
  | nil => exact stop_sound hx hm h
  | cons p ps ih =>
    rw [Good] at hps
    rw [List.prod_cons, Nat.coprime_mul_iff_right] at hc
    change (cond (Nat.ble (Nat.mul x p) cap)
      (shifts v cap ps x b ||| shifts v cap ps (x * p) (!b)) (stop v x b)).testBit t = true at h
    cases htest : Nat.ble (Nat.mul x p) cap with
    | false =>
      rw [htest, cond_false] at h
      exact stop_sound hx hm h
    | true =>
      rw [htest, cond_true, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih hps.2.2 x b hx hc.2 hm h
      · refine ih hps.2.2 (x * p) (!b) (Nat.mul_pos hx hps.1.pos) ?_ ?_ h
        · rw [← Nat.mul_assoc]
          exact hc.2.mul_left hps.2.1
        · rw [← Nat.mul_assoc, isMultiplicative_moebius.map_mul_of_coprime hc.1,
            moebius_apply_prime hps.1, hm]
          cases b <;> simp

theorem bit_of_full (x s len : ℕ) (h : full x s len = true)
    (j : ℕ) (hj : j < len) : x.testBit (s + j) = true := by
  have h' : (x >>> s) % 2 ^ len = 2 ^ len - 1 := Nat.eq_of_beq_eq_true h
  have he := congrArg (fun y => Nat.testBit y j) h'
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at he
  simpa [hj] using he

def Represented (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ moebius a = 1 ∧ moebius b = 1

theorem scale {n c cap : ℕ} {b : Bool} (hc : 0 < c) (cop : Nat.Coprime c primes.prod)
    (hm : moebius c = if b then 1 else -1) (h : (sums cap b).testBit n = true) :
    Represented (c * n) := by
  have cp : Nat.Coprime (c * 1) primes.prod := by simpa using cop
  have em : moebius (c * 1) = if b then 1 else -1 := by simpa using hm
  unfold sums at h
  obtain ⟨u, hu, eu, mu, h'⟩ := shifts_sound primes good 1 b (by decide) cp em h
  obtain ⟨w, hw, ew, mw, h''⟩ := shifts_sound primes good 1 b (by decide) cp em h'
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h''
  exact ⟨c * u, c * w, Nat.mul_pos hc hu, Nat.mul_pos hc hw,
    by rw [← Nat.mul_add, show u + w = n by omega], mu, mw⟩

theorem positive : full (sums 1000000 true) 83 999918 = true := by decide +kernel

theorem negative : full (sums 1000000 false) 611 999390 = true := by decide +kernel

theorem interval (n : ℕ) (lo : 82 < n) (hi : n ≤ 1000000) : Represented n := by
  have h := bit_of_full _ _ _ positive (n - 83) (by omega)
  rw [show 83 + (n - 83) = n by omega] at h
  simpa using scale (c := 1) (b := true) (by decide) (Nat.coprime_one_left _) moebius_apply_one h

/-- The entire interval scales by every squarefree c coprime to the prime table. -/
theorem dilations (n c : ℕ) (lo : 610 < n) (hi : n ≤ 1000000)
    (hs : Squarefree c) (cop : Nat.Coprime c primes.prod) : Represented (c * n) := by
  have hc : 0 < c := Nat.pos_of_ne_zero hs.ne_zero
  rcases sq_eq_one_iff.mp (moebius_sq_eq_one_of_squarefree hs) with e | e
  · have h := bit_of_full _ _ _ positive (n - 83) (by omega)
    rw [show 83 + (n - 83) = n by omega] at h
    exact scale (b := true) hc cop e h
  · have h := bit_of_full _ _ _ negative (n - 611) (by omega)
    rw [show 611 + (n - 611) = n by omega] at h
    exact scale (b := false) hc cop e h

theorem prime_dilations (n p : ℕ) (lo : 610 < n) (hi : n ≤ 1000000)
    (hp : Nat.Prime p) (big : 109 < p) : Represented (p * n) := by
  have bound : ∀ q ∈ primes, q ≤ 109 := by decide +kernel
  apply dilations n p lo hi hp.squarefree
  refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hd
  have hq' : ∀ q ∈ primes, 0 < q := by decide +kernel
  exact (Nat.not_le.mpr big) ((Nat.le_of_dvd (hq' q hq) hdq).trans (bound q hq))

end SignedProducts

theorem OMA.solution : OMA.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  exact SignedProducts.interval n (by omega) (by omega)
