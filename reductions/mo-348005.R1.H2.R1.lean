import OMAReductions.R_mo_348005_R1

-- Reduction mo-348005.R1.H2.R1 of step mo-348005.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_348005_R1_H2_R1

/-!
A scalar search and two finite certificates for the factorial sequence

This is a conditional reduction. The existence of a scalar survivor remains
open. The sieve below eliminates 7 through 181. For the least later survivor
the two other questions concern a table of small residues and one polynomial
congruence. Neither certificate is assumed for an arbitrary pseudoprime.

The polynomial argument uses products of repeated linear factors and the
two exponents p and m/p for a prime divisor p of m. A collision in a square
grid forces a single prime divisor. Local residues then exclude higher powers.
-/

open Nat Polynomial

/-- Find a survivor of trial division and two scalar modular tests.
The second base is the first prime in (n,9n] at which n!+1 is a nonsquare.
If the search for that base fails, zero cannot give the required sign. -/
def H1 : Prop :=
  let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
  let B := fun n : ℕ =>
    ((List.range' (n+1) (8*n)).find? fun r =>
      decide r.Prime && decide (((n.factorial+1)%r)^((r-1)/2)%r = r-1)).getD 0
  ∃ n : ℕ, 7 ≤ n ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) ∧
    2^(M n-1) % M n = 1 ∧ (B n : ZMod (M n)) ^ ((M n-1)/2) = -1

/-- At the first survivor above 181, give a small residue obstruction for
each of the remaining possible prime exponents of a perfect power. -/
def H2 : Prop :=
  let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
  let B := fun n : ℕ =>
    ((List.range' (n+1) (8*n)).find? fun r =>
      decide r.Prime && decide (((n.factorial+1)%r)^((r-1)/2)%r = r-1)).getD 0
  let S := {n : ℕ | 182 ≤ n ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) ∧
    2^(M n-1) % M n = 1 ∧ (B n : ZMod (M n)) ^ ((M n-1)/2) = -1}
  ∀ n : ℕ, IsLeast S n →
    ∀ q : ℕ, q.Prime → q ≤ max 2 (Nat.log 2 (M n) / (15*(n/16))) →
      ∃ r : ℕ, r.Prime ∧ r ≤ 9*n ∧ q ∣ r-1 ∧
      (n.factorial+1)%r ≠ 0 ∧ ((n.factorial+1)%r)^((r-1)/q)%r ≠ 1

/-- At the first survivor above 181, compute a single polynomial remainder.
Reduction by X^(d*d) - a gives the linear right side. -/
def H3 : Prop :=
  let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
  let B := fun n : ℕ =>
    ((List.range' (n+1) (8*n)).find? fun r =>
      decide r.Prime && decide (((n.factorial+1)%r)^((r-1)/2)%r = r-1)).getD 0
  let S := {n : ℕ | 182 ≤ n ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) ∧
    2^(M n-1) % M n = 1 ∧ (B n : ZMod (M n)) ^ ((M n-1)/2) = -1}
  ∀ n : ℕ, IsLeast S n →
    let m := M n
    let a : ZMod m := B n
    let d := 2 ^ Nat.log 2 (Nat.log 2 m + 1)
    (X^(d*d) - C a) ∣
      ((X-1)^m - (X * C (a^((m-1)/(d*d))) - 1) : (ZMod m)[X])

/- Each entry gives a proper divisor, or zero for a base-two Fermat obstruction.
The radix-eight recursion reduces after every digit of the exponent. -/
lemma radix_eight (b m e k : ℕ) (hk : e < 8^k) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f u => (f (u/8)^8 * b^(u%8)) % m) k e ≡ b^e [MOD m] := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by simp at hk; omega
    rw [he,pow_zero]
    exact Nat.ModEq.refl 1
  | succ k ih =>
    rw [pow_succ] at hk
    have hl := ih (e/8) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hk)
    have hc := (hl.pow 8).mul_right (b ^ (e%8))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod' e 8] at hc
    exact (Nat.mod_modEq _ _).trans hc

lemma sieve_block (M : ℕ → ℕ) (ds : List ℕ) {a c n : ℕ} (ha : a ≤ n) (hc : n < c)
    (ht : (List.range' a (c-a)).all (fun i =>
      let d := ds[i-a]?.getD 0
      let b := 2
      let m := M i
      let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f u => (f (u/8)^8 * b^(u%8)) % m)
      (decide (2 ≤ d) && decide (d ≤ 1000000) && decide (m%d = 0)) ||
        (decide (m-1 < 8^(34*i)) && decide (f (34*i) (m-1) % m ≠ 1))) = true)
    (htiny : ∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0)
    (hfer : 2^(M n-1) % M n = 1) : False := by
  have hs := List.all_eq_true.mp ht n (by
    rw [List.mem_range']
    exact ⟨n-a, by omega, by rw [one_mul]; omega⟩)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨hl,hu⟩,hd⟩ | ⟨hk,hf⟩
  · exact htiny _ hl hu hd
  · exact hf (Eq.trans (radix_eight 2 _ _ _ hk) hfer)

set_option maxRecDepth 24576 in
lemma sieve_7 {n : ℕ} (ha : 7 ≤ n) (hc : n < 68) :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) →
    2^(M n-1) % M n = 1 → False := by
  intro M
  exact sieve_block M
    [227, 61, 19, 11, 0, 13, 83, 23, 59, 17, 0, 19, 71, 161363, 43,
     23, 47, 0, 2939, 0, 36299, 29, 7681, 31, 257, 0, 67, 367, 137, 37,
     1427, 0, 79, 41, 0, 43, 59, 0, 293, 47, 0, 0, 4729, 149, 71,
     53, 1471, 0, 79, 0, 0, 59, 0, 61, 71, 937, 71, 233, 131, 67,
     0]
    ha hc (by unfold M; decide +kernel)

set_option maxRecDepth 24576 in
lemma sieve_68 {n : ℕ} (ha : 68 ≤ n) (hc : n < 101) :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) →
    2^(M n-1) % M n = 1 → False := by
  intro M
  exact sieve_block M
    [4397, 83, 71, 1873, 73, 22861, 449, 293, 120299, 6521, 79, 3671, 2243, 163, 83,
     0, 0, 383, 109, 0, 89, 179, 0, 317, 0, 271, 2297, 191, 97, 251,
     0, 199, 101]
    ha hc (by unfold M; decide +kernel)

set_option maxRecDepth 24576 in
lemma sieve_101 {n : ℕ} (ha : 101 ≤ n) (hc : n < 131) :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) →
    2^(M n-1) % M n = 1 → False := by
  intro M
  exact sieve_block M
    [137, 103, 0, 0, 91733, 107, 0, 109, 0, 951283, 0, 113, 227, 38567, 1063,
     20809, 1097, 0, 1523, 187069, 0, 359, 887, 56893, 0, 127, 13499, 401, 683, 131]
    ha hc (by unfold M; decide +kernel)

set_option maxRecDepth 24576 in
lemma sieve_131 {n : ℕ} (ha : 131 ≤ n) (hc : n < 155) :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) →
    2^(M n-1) % M n = 1 → False := by
  intro M
  exact sieve_block M
    [263, 0, 0, 0, 631, 137, 132169, 139, 0, 69401, 0, 28579, 115321, 227, 1151,
     0, 0, 149, 58613, 151, 463, 24473, 251, 72109]
    ha hc (by unfold M; decide +kernel)

set_option maxRecDepth 24576 in
lemma sieve_155 {n : ℕ} (ha : 155 ≤ n) (hc : n < 181) :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) →
    2^(M n-1) % M n = 1 → False := by
  intro M
  exact sieve_block M
    [23669, 157, 0, 0, 55823, 0, 5021, 163, 609337, 0, 227, 167, 563, 0, 8527,
     201847, 0, 173, 347, 2383, 0, 7283, 271, 179, 0, 181]
    ha hc (by unfold M; decide +kernel)

set_option maxRecDepth 24576 in
lemma obstruction_at_181 :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    let B := fun n : ℕ =>
      ((List.range' (n+1) (8*n)).find? fun r =>
        decide r.Prime && decide (((n.factorial+1)%r)^((r-1)/2)%r = r-1)).getD 0
    (B 181 : ZMod (M 181)) ^ ((M 181-1)/2) ≠ -1 := by
  intro M B he
  have hb : B 181 = 191 := by unfold B; decide +kernel
  rw [hb] at he
  have hzero : (191^((M 181-1)/2) + 1 : ℕ) ≡ 0 [MOD M 181] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,he,neg_add_cancel,Nat.cast_zero]
  have hk : (M 181-1)/2 < 8^5013 := by unfold M; decide +kernel
  have hf :
      let b := 191
      let m := M 181
      let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f u => (f (u/8)^8 * b^(u%8)) % m)
      (f 5013 ((m-1)/2) + 1) % m ≠ 0 := by
    unfold M
    decide +kernel
  exact hf (Eq.trans (((radix_eight 191 _ _ _ hk).add_right 1).trans hzero) (Nat.zero_mod _))

set_option maxRecDepth 24576 in
lemma past_sieve {n : ℕ} (hn : 7 ≤ n) :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    let B := fun n : ℕ =>
      ((List.range' (n+1) (8*n)).find? fun r =>
        decide r.Prime && decide (((n.factorial+1)%r)^((r-1)/2)%r = r-1)).getD 0
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) →
    2^(M n-1) % M n = 1 →
    (B n : ZMod (M n)) ^ ((M n-1)/2) = -1 → 182 ≤ n := by
  intro M B ht hf hs
  by_contra! h
  by_cases h₁ : n < 68
  · exact sieve_7 hn h₁ ht hf
  by_cases h₂ : n < 101
  · exact sieve_68 (by omega) h₂ ht hf
  by_cases h₃ : n < 131
  · exact sieve_101 (by omega) h₃ ht hf
  by_cases h₄ : n < 155
  · exact sieve_131 (by omega) h₄ ht hf
  by_cases h₅ : n < 181
  · exact sieve_155 (by omega) h₅ ht hf
  have he : n = 181 := by omega
  subst n
  have hx : (B 181 : ZMod (M 181)) ^ ((M 181-1)/2) ≠ -1 := obstruction_at_181
  exact hx hs

/- An odd exponent q in a power representation must be small.
The odd geometric sum forces the entire known power of 2 into the base
minus one. The remaining prime exponents can be tested using n! + 1. -/
lemma block (n k : ℕ) : n.factorial ^ k ∣ (k*n).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, succ_mul]
    exact dvd_trans (Nat.mul_dvd_mul ih (dvd_refl n.factorial))
      (Nat.factorial_mul_factorial_dvd_factorial_add (k*n) n)

lemma factorial_div (n : ℕ) : n.factorial ∣ ((9*n).factorial + n.factorial + 1) - 1 := by
  rw [Nat.add_sub_cancel]
  exact dvd_add (factorial_dvd_factorial (by omega)) (dvd_refl _)

lemma twos_dvd (n : ℕ) : 2^(15*(n/16)) ∣ ((9*n).factorial + n.factorial + 1)-1 := by
  have h : 2^(15*(n/16)) ∣ n.factorial := by
    rw [pow_mul]
    have hj : (2:ℕ)^15 ∣ Nat.factorial 16 := by decide +kernel
    exact (pow_dvd_pow_of_dvd hj (n/16)).trans
      ((block 16 (n/16)).trans (factorial_dvd_factorial (by omega)))
  exact h.trans (factorial_div n)

lemma miss_excludes {n q r b : ℕ}
    (h : r.Prime ∧ r ≤ 9*n ∧ q ∣ r-1 ∧
      (n.factorial+1)%r ≠ 0 ∧ ((n.factorial+1)%r)^((r-1)/q)%r ≠ 1) (he : ((9*n).factorial + n.factorial + 1) = b^q) : False := by
  obtain ⟨hr,hs,hd,h₀,h₁⟩ := h
  have : Fact r.Prime := ⟨hr⟩
  have hb : ((n.factorial+1 : ℕ) : ZMod r) = (b : ZMod r)^q := by
    rw [← Nat.cast_pow, ← he, add_assoc, Nat.cast_add (9*n).factorial,
      (ZMod.natCast_eq_zero_iff ..).mpr (hr.dvd_factorial.mpr hs),zero_add]
  have hm : ((n.factorial+1 : ℕ) : ZMod r) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rw [hb] at hm
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hr.one_lt)
  have hbn : (b : ZMod r) ≠ 0 :=
    fun e => hm (by rw [e,zero_pow hq.ne'])
  have hp : (((n.factorial+1)^((r-1)/q) : ℕ) : ZMod r) = ((1:ℕ) : ZMod r) := by
    rw [Nat.cast_pow, hb, ← pow_mul, Nat.mul_div_cancel' hd,
      ZMod.pow_card_sub_one_eq_one hbn, Nat.cast_one]
  rw [← Nat.pow_mod] at h₁
  exact h₁ (Eq.trans ((ZMod.natCast_eq_natCast_iff ..).mp hp) (Nat.mod_eq_of_lt hr.one_lt))


lemma odd_quot (t m : ℕ) : ∃ s : ℕ, (2*t+1)^(2*m+1) = (2*t)*(2*s+1)+1 := by
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ m ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s*(2*t+1)^2 + 2*t^2 + 3*t + 1, ?_⟩
    rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add,hs]
    ring

lemma odd_upper {n b q : ℕ} (hn : 16 ≤ n) (ho : Odd q) (he : ((9*n).factorial + n.factorial + 1) = b^q) :
    q ≤ Nat.log 2 (((9*n).factorial + n.factorial + 1)) / (15*(n/16)) := by
  have hm : 1 < ((9*n).factorial + n.factorial + 1) := by have := factorial_pos n; omega
  have ht : 0 < (15*(n/16)) := by omega
  have hd := twos_dvd n
  have h₂ := (dvd_pow_self 2 ht.ne').trans hd
  have hq : q ≠ 0 := by intro h; rw [h,pow_zero] at he; omega
  have hb : ¬ 2 ∣ b := by
    intro hh
    have hd' : 2 ∣ ((9*n).factorial + n.factorial + 1) := he.symm ▸ (hh.trans (dvd_pow_self b hq))
    omega
  have hb1 : 1 < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h q
    rw [one_pow] at this
    omega
  have hb' : b = 2*(b/2)+1 := by omega
  obtain ⟨m,hm'⟩ := ho
  obtain ⟨s,hs⟩ := odd_quot (b/2) m
  have he' : ((9*n).factorial + n.factorial + 1) - 1 = (2*(b/2))*(2*s+1) := by
    rw [he,hm',show b^_ = (2*(b/2)+1)^(2*m+1) from congrArg (fun x => x^(2*m+1)) hb',
      hs,Nat.add_sub_cancel]
  have hc : Coprime (2^(15*(n/16))) (2*s+1) :=
    (show Coprime 2 (2*s+1) by rw [Nat.coprime_two_left]; exact ⟨s,rfl⟩).pow_left _
  rw [he'] at hd
  have hd' := hc.dvd_of_dvd_mul_right hd
  have hle := Nat.le_of_dvd (by omega : 0 < 2*(b/2)) hd'
  apply (Nat.le_div_iff_mul_le ht).mpr
  apply Nat.le_log_of_pow_le (by decide)
  rw [mul_comm,pow_mul,he]
  exact Nat.pow_le_pow_left (by omega) _

lemma no_power {n : ℕ} (hn : 16 ≤ n)
    (hs : ∀ q : ℕ, q.Prime → q ≤ max 2 (Nat.log 2 (((9*n).factorial + n.factorial + 1)) / (15*(n/16))) →
      ∃ r : ℕ, r.Prime ∧ r ≤ 9*n ∧ q ∣ r-1 ∧
      (n.factorial+1)%r ≠ 0 ∧ ((n.factorial+1)%r)^((r-1)/q)%r ≠ 1)
    {b k : ℕ} (hk : 1 < k) : ((9*n).factorial + n.factorial + 1) ≠ b^k := by
  intro he
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk.ne'
  obtain ⟨d,hd⟩ := hqk
  have hh : ((9*n).factorial + n.factorial + 1) = (b^d)^q := by rw [he,hd,mul_comm,pow_mul]
  obtain ⟨r,hr⟩ := hs q hq (by
    by_cases hq2 : q = 2
    · rw [hq2]; exact le_max_left _ _
    · exact (odd_upper hn (hq.odd_of_ne_two hq2) hh).trans (le_max_right _ _))
  exact miss_excludes hr hh

/- Choosing d as the largest power of two at most the bit length gives
enough distinct products in degree d*d. This degree divides the factorial
block above the finite sieve. -/
lemma square_slack {d : ℕ} (h : 16 ≤ d) : d*d ≤ 2^(d-2) := by
  induction d,h using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [show d+1-2=d-2+1 by omega, pow_succ]
    nlinarith

lemma size_binom {m d : ℕ} (hd : 16 ≤ d) (hb : (Nat.log 2 m + 1) < 2*d) :
    m^d < Nat.centralBinom (d*d-1) := by
  have ha : 4 ≤ d*d-1 := by have := Nat.mul_le_mul hd hd; omega
  have he : d-2 + (Nat.log 2 m + 1)*d ≤ 2*(d*d-1) := by
    have h : (Nat.log 2 m + 1)+1 ≤ 2*d := hb
    have h' := Nat.mul_le_mul_right d h
    rw [add_mul,one_mul, mul_assoc] at h'
    omega
  apply Nat.lt_of_mul_lt_mul_left
  refine lt_of_le_of_lt ?_ (Nat.four_pow_lt_mul_centralBinom _ ha)
  calc
    (d*d-1)*m^d ≤ 2^(d-2)*(2^(Nat.log 2 m + 1))^d :=
      Nat.mul_le_mul ((Nat.sub_le _ _).trans (square_slack hd))
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) m).le _)
    _ = 2^(d-2+(Nat.log 2 m + 1)*d) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^(2*(d*d-1)) := Nat.pow_le_pow_right (by decide) he
    _ = 4^(d*d-1) := by rw [pow_mul]; rfl

lemma bits_bound (n : ℕ) : Nat.log 2 (((9*n).factorial + n.factorial + 1)) + 1 ≤ (9*n)^2 + 2 := by
  have hp := factorial_pos n
  have hN : ((9*n).factorial + n.factorial + 1) ≠ 0 := by omega
  have h₁ : (9*n).factorial ≤ 2^((9*n)^2) := by
    calc
      _ ≤ (9*n)^(9*n) := Nat.factorial_le_pow _
      _ ≤ (2^(9*n))^(9*n) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [← pow_mul, sq]
  have h₂ := Nat.factorial_le (show n ≤ 9*n by omega)
  apply Nat.succ_le_of_lt
  apply Nat.log_lt_of_lt_pow hN
  rw [pow_add]
  norm_num
  omega

lemma exp_bound {b : ℕ} (hb : 45 ≤ b) :
    2*((36*(b+1))^2+2)+1 < 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ 2 b]
    nlinarith

lemma degree_estimates {n : ℕ} (hn : 182 ≤ n) :
    let m := ((9*n).factorial + n.factorial + 1)
    let d := 2 ^ Nat.log 2 (Nat.log 2 m + 1)
    1 < d*d ∧ d*d ∣ m-1 ∧ d*d < (d+1)*(d+1) ∧
      m^d < Nat.centralBinom (d*d-1) := by
  intro m d
  have hlo : 2^15 ≤ m := by
    have h₁ := Nat.factorial_le (show 8 ≤ 9*n by omega)
    have h₂ : 2^15 ≤ Nat.factorial 8 := by decide
    unfold m
    omega
  let l := Nat.log 2 m + 1
  let k := Nat.log 2 l
  have hl : 16 ≤ l := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hlo)
  have hd : 16 ≤ d :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_log_of_pow_le (by decide : 1 < 2)
      (show 2^4 ≤ l from hl))
  have hlt : l < 2*d := by
    change l < 2 * 2^k
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) l
  refine ⟨by nlinarith, ?_, by nlinarith, size_binom hd hlt⟩
  have hs : l ≤ (9*n)^2 + 2 := bits_bound n
  have h₁ : 9*n ≤ 36*(n/4+1) := by omega
  have hb := exp_bound (by omega : 45 ≤ n/4)
  have hk : k ≤ n/4 := Nat.le_of_lt
    (Nat.log_lt_of_lt_pow (by omega : l ≠ 0)
      (by have := Nat.pow_le_pow_left h₁ 2; omega : l < 2^(n/4)))
  have hf := (block 2 (k+k)).trans (Nat.factorial_dvd_factorial (by omega : (k+k)*2 ≤ n))
  rw [show Nat.factorial 2 = 2 by decide,pow_add] at hf
  exact dvd_trans hf (factorial_div n)

lemma sign_order {m : ℕ} (hm : 1 < m) (hd : 2 ∣ m-1) {a : ZMod m}
    (h : a^((m-1)/2) = -1) : a^(m-1) = 1 ∧ IsUnit (a^((m-1)/2) - 1) := by
  constructor
  · calc
      _ = (a^((m-1)/2))^2 := by rw [← pow_mul,Nat.div_mul_cancel hd]
      _ = 1 := by rw [h]; ring
  · have hu : IsUnit ((2 : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime ..).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    rw [h,show (-1:ZMod m)-1 = -((2:ℕ) : ZMod m) by push_cast; ring]
    exact hu.neg

/- Multisets permit repeated linear factors. There are centralBinom (r-1)
such monic products of degree r-1. The power map propagates equality at x
to the whole orbit before the degree bound forces polynomial equality. -/
lemma word_count (r : ℕ) (hr : 0 < r) :
    Fintype.card (Sym (Fin r) (r-1)) = Nat.centralBinom (r-1) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, Nat.centralBinom_eq_two_mul_choose,
    show r+(r-1)-1 = 2*(r-1) by omega]

lemma packet_inj {K : Type*} [Field K] {m r : ℕ} {x z : K} (hr : 0 < r) (hx : x ≠ 0)
    (hz : IsPrimitiveRoot z r) :
    let P := fun s : Sym (Fin r) (r-1) =>
      (((s : Multiset (Fin r)).map (fun i => z^i.val)).map (fun c => X - C c)).prod
    (∀ s : Sym (Fin r) (r-1), ∀ i : ℕ, (P s).eval (x*z^(i+1)) = ((P s).eval (x*z^i))^m) →
    Function.Injective (fun s : Sym (Fin r) (r-1) => (P s).eval x) := by
  intro P hnext s t he
  have hdeg (u : Sym (Fin r) (r-1)) : (P u).natDegree = r-1 := by
    simp only [P, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, Sym.card_coe]
  have hd (u : Sym (Fin r) (r-1)) : (P u).degree < ↑(Finset.range r).card := by
    apply lt_of_le_of_lt (degree_le_of_natDegree_le (hdeg u).le)
    rw [Finset.card_range]
    exact_mod_cast (by omega : r - 1 < r)
  have hI : Set.InjOn (fun i => x * z^i) ↑(Finset.range r) := by
    intro i hi j hj hij
    exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (mul_left_cancel₀ hx hij)
  have hprop : ∀ i : ℕ, (P s).eval (x*z^i) = (P t).eval (x*z^i) := by
    intro i
    induction i with
    | zero => simpa using he
    | succ i ih => rw [hnext, hnext, ih]
  have hst : P s = P t :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq _ hI (hd s) (hd t) (fun i _ => hprop i)
  have hi : Function.Injective (fun i : Fin r => z^i.val) :=
    fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)
  apply Sym.ext
  apply Multiset.map_injective hi
  simpa only [P, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hst

lemma exponent_inj {K : Type*} [Field K] {r u v : ℕ} {x : K} {P : Sym (Fin r) (r-1) → K[X]}
    (hu : ∀ s, ((P s).eval x)^u = (P s).eval (x^u))
    (hv : ∀ s, ((P s).eval x)^v = (P s).eval (x^v))
    (hul : u < Nat.centralBinom (r-1)) (hvl : v < Nat.centralBinom (r-1))
    (hr : 0 < r) (hI : Function.Injective (fun s => (P s).eval x))
    (he : x^u = x^v) : u = v := by
  have hdeg (d : ℕ) (hd : d < Nat.centralBinom (r-1)) :
      (X^d : K[X]).degree < ↑(Finset.univ : Finset (Sym (Fin r) (r-1))).card := by
    rw [degree_X_pow, Finset.card_univ, word_count r hr]
    exact_mod_cast hd
  have hpow := Polynomial.eq_of_degrees_lt_of_eval_index_eq _ hI.injOn (hdeg u hul) (hdeg v hvl)
    (fun s _ => by
      simp only [eval_pow,eval_X]
      rw [hu s, hv s, he])
  simpa only [natDegree_X_pow] using congrArg Polynomial.natDegree hpow

lemma neq_exp {m p q i j k l : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hq : q.Prime) (hne : q ≠ p) (hd : q ∣ m)
    (he : m^i * p^j = m^k * p^l) : i = k ∧ j = l := by
  have hle {u v w t : ℕ} (h : m^u * p^v = m^w * p^t) : w ≤ u := by
    by_contra! hlt
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    have hb0 : b ≠ 0 := by omega
    rw [hb,pow_add,mul_assoc] at h
    have heq := Nat.eq_of_mul_eq_mul_left (pow_pos hm u) h
    have hdv : q ∣ p^v := by
      rw [heq]
      exact dvd_mul_of_dvd_left (hd.trans (dvd_pow_self m hb0)) _
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdv))
  have hik := le_antisymm (hle he.symm) (hle he)
  subst k
  exact ⟨rfl, Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hm _) he)⟩


/- Cancel the injective p-th power map to obtain stability for b = m/p.
The grid b^i p^j uses exponents at most m^d. Two different grid points
would agree on a root, contradicting the multiset count. -/
lemma count_bound {K : Type*} [Field K] {m p q d r : ℕ} {a z x : K}
    (hm : 0 < m) (hp : Nat.Prime p) (hpm : p ∣ m)
    (hq : Nat.Prime q) (hne : q ≠ p) (hd : q ∣ m)
    (hr : 0 < r) (hrd : r < (d+1)*(d+1)) (hsize : m^d < Nat.centralBinom (r-1))
    (hx : x^r = a) (hxn : x ≠ 0) (hz : IsPrimitiveRoot z r)
    (ha : ∀ y : K, y^r = a → y^m = y*z)
    (hfix : a^p = a) (hpi : Function.Injective (fun u : K => u^p))
    (hsm : a^m = a) (hzM : z^m = z) (hzP : z^p = z)
    (hM : ∀ y : K, y^r = a → (y-1)^m = y^m-1)
    (hP : ∀ y : K, y^r = a → (y-1)^p = y^p-1) : False := by
  classical
  let P := fun s : Sym (Fin r) (r-1) =>
    (((s : Multiset (Fin r)).map (fun i => z^i.val)).map (fun c => X - C c)).prod
  let stable := fun e : ℕ => ∀ y : K, y^r = a → (y^e)^r = a ∧
    ∀ s : Sym (Fin r) (r-1), ((P s).eval y)^e = (P s).eval (y^e)
  have evalP (y : K) (s : Sym (Fin r) (r-1)) :
      (P s).eval y = ((s : Multiset (Fin r)).map fun i => y-z^i.val).prod := by
    simp only [P, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
      eval_X, eval_C]
  have stable_shift {e : ℕ} (hzf : z^e = z) (hf : a^e = a)
      (h : ∀ y : K, y^r = a → (y-1)^e = y^e-1) : stable e := by
    have hh : ∀ y : K, y^r = a → ∀ i : ℕ, (y-z^i)^e = y^e-z^i := by
      intro y hy i
      have hi : z^i ≠ 0 := pow_ne_zero _ (hz.ne_zero hr.ne')
      have hir : (z^i)^r = 1 := by rw [pow_right_comm,hz.pow_eq_one,one_pow]
      have hie : (z^i)^e = z^i := by rw [pow_right_comm,hzf]
      have hro : (y/z^i)^r = a := by rw [div_pow,hy,hir,div_one]
      calc
        _ = ((y/z^i - 1) * z^i)^e := by rw [sub_mul,div_mul_cancel₀ y hi,one_mul]
        _ = _ := by
          rw [mul_pow, h _ hro, div_pow, hie, sub_mul, div_mul_cancel₀ _ hi, one_mul]
    intro y hy
    constructor
    · rw [pow_right_comm,hy,hf]
    · intro s
      rw [evalP, evalP, ← Multiset.prod_map_pow]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => hh y hy i.val)
  have hs := stable_shift hzM hsm hM
  have ht := stable_shift hzP hfix hP
  have stable_mul {e f : ℕ} (he : stable e) (hf : stable f) : stable (e*f) := by
    intro y hy
    obtain ⟨hy',hy₁⟩ := he y hy
    obtain ⟨hy'',hy₂⟩ := hf _ hy'
    rw [pow_mul]
    exact ⟨hy'', fun s => by rw [pow_mul, hy₁, hy₂]⟩
  have stable_pow {e : ℕ} (he : stable e) (i : ℕ) : stable (e^i) := by
    induction i with
    | zero => intro y hy; simp [hy]
    | succ k ih => rw [pow_succ]; exact stable_mul ih he
  have hnext (s : Sym (Fin r) (r-1)) (i : ℕ) : (P s).eval (x*z^(i+1)) =
       ((P s).eval (x*z^i))^m := by
    have hi : (x*z^i)^r = a := by rw [mul_pow,hx,pow_right_comm z i r,hz.pow_eq_one,one_pow,mul_one]
    rw [(hs _ hi).2, ha _ hi, pow_succ, mul_assoc]
  have hinj := packet_inj hr hxn hz hnext
  obtain ⟨b,hb⟩ := hpm
  rw [mul_comm] at hb
  have hb0 : 0 < b := Nat.pos_of_mul_pos_right (by rwa [← hb] : 0 < b*p)
  have hdq : q ∣ b := by
    rw [hb] at hd
    exact (hq.dvd_mul.mp hd).resolve_right fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have hstab : stable b := by
    intro y hy
    have hroot : (y^b)^r = a := by
      apply hpi
      change ((y^b)^r)^p = a^p
      rw [pow_right_comm, ← pow_mul y b p, ← hb, (hs y hy).1, hfix]
    refine ⟨hroot, fun u => ?_⟩
    apply hpi
    change (((P u).eval y)^b)^p = ((P u).eval (y^b))^p
    rw [← pow_mul, ← hb, (hs y hy).2, (ht _ hroot).2, ← pow_mul, ← hb]
  let T := (Finset.range (d+1)) ×ˢ (Finset.range (d+1))
  let E : ℕ × ℕ → ℕ := fun t => b^t.1 * p^t.2
  have hsE (t : ℕ × ℕ) : stable (E t) :=
    stable_mul (stable_pow hstab t.1) (stable_pow ht t.2)
  have hsmall (t : ℕ × ℕ) (h : t ∈ T) : E t < Nat.centralBinom (r-1) := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    apply lt_of_le_of_lt _ hsize
    rw [hb,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hb0 (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hcard : (nthRootsFinset r a).card < T.card := by
    have hca : (nthRootsFinset r a).card ≤ r :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots r a)
    rw [show T.card = (d+1)*(d+1) by simp [T]]
    exact hca.trans_lt hrd
  have hmaps : Set.MapsTo (fun t => x^E t) ↑T ↑(nthRootsFinset r a) := by
    intro t _
    exact (Polynomial.mem_nthRootsFinset hr a).mpr ((hsE t _ hx).1)
  obtain ⟨i,hi,j,hj,hn,hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have he := exponent_inj (P := P) ((hsE i x hx).2) ((hsE j x hx).2)
    (hsmall i hi) (hsmall j hj) hr hinj hij
  have heq := neq_exp hb0 hp hq hne hdq he
  exact hn (Prod.ext heq.1 heq.2)

lemma evaluate_shift {K : Type*} [Field K] {m r : ℕ} {a : ZMod m}
    (hm : 1 < m) (he : r ∣ m-1)
    (h : (X^r - C a) ∣ ((X-1)^m - (X * C (a^((m-1)/r)) - 1) : (ZMod m)[X]))
    (f : ZMod m →+* K) (y : K) (hy : y^r = f a) :
    (y-1)^m = y^m-1 := by
  let g := Polynomial.eval₂RingHom f y
  have hd := map_dvd g h
  have hX : g X = y := by simp [g]
  have hC : g (C a) = f a := by simp [g]
  simp only [map_sub, map_pow, map_one, hX, hC, hy, sub_self, zero_dvd_iff] at hd
  have hyM : y^m = y * (f a)^((m-1)/r) := by
    calc
      _ = y^(1+r*((m-1)/r)) := by rw [Nat.mul_div_cancel' he, show 1+(m-1)=m by omega]
      _ = _ := by rw [pow_add,pow_one,pow_mul,hy]
  rw [hyM]
  simpa only [map_mul, hC, hX, map_pow] using sub_eq_zero.mp hd

lemma primitive_two {K : Type*} [Field K] {k : ℕ} {z : K} (h₁ : z^(2^k) = 1)
    (h₂ : z^((2^k)/2) ≠ 1) : IsPrimitiveRoot z (2^k) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  obtain ⟨w,hw,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h₁)
  by_cases hh : w=k
  · rwa [hh] at he
  exfalso
  apply h₂
  rw [← orderOf_dvd_iff_pow_eq_one, he]
  have hk : 2 ∣ (2:ℕ)^k := dvd_pow_self _ (by omega)
  rw [Nat.dvd_div_iff_mul_dvd hk, ← pow_succ']
  exact pow_dvd_pow _ (by omega)

lemma primitive_factor {K : Type*} [Field K] {m r k : ℕ} (hr : r = 2^k) (hr1 : 1 < r)
    (he : r ∣ m-1) {a : ZMod m} (ha : a^(m-1) = 1)
    (hu : IsUnit (a^((m-1)/2) - 1)) (f : ZMod m →+* K) :
    IsPrimitiveRoot ((f a)^((m-1)/r)) r := by
  have hr2 : 2 ∣ r := by
    rw [hr]
    exact dvd_pow_self 2 (by intro e; rw [e,pow_zero] at hr; omega)
  have h₁ : ((f a)^((m-1)/r))^r = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel he,← map_pow,ha,map_one]
  have h₂ : ((f a)^((m-1)/r))^(r/2) ≠ 1 := by
    have hed : (m-1)/r * (r/2) = (m-1)/2 := by
      rw [← Nat.mul_div_assoc _ hr2, Nat.div_mul_cancel he]
    intro hz
    rw [← pow_mul,hed] at hz
    have hh := hu.map f
    rw [map_sub,map_one,map_pow,hz,sub_self] at hh
    exact hh.ne_zero rfl
  subst r
  exact primitive_two h₁ h₂

lemma single_prime {m p q d r k : ℕ} (hm : 1 < m) (hp : p.Prime) (hpm : p ∣ m)
    (hq : q.Prime) (hd : q ∣ m)
    (hr : r = 2^k) (hr1 : 1 < r) (he : r ∣ m-1)
    (hrd : r < (d+1)*(d+1)) (hsize : m^d < Nat.centralBinom (r-1))
    (a : ZMod m) (ha : a^(m-1) = 1) (hu : IsUnit (a^((m-1)/2) - 1))
    (hpoly : (X^r - C a) ∣ ((X-1)^m - (X * C (a^((m-1)/r)) - 1) : (ZMod m)[X])) :
    q = p := by
  by_contra hne
  have : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  let f : ZMod m →+* L := (algebraMap (ZMod p) L).comp (ZMod.castHom hpm (ZMod p))
  let b := f a
  let z := b^((m-1)/r)
  have hz : IsPrimitiveRoot z r := primitive_factor hr hr1 he ha hu f
  have hb1 : b^(m-1) = 1 := by unfold b; rw [← map_pow, ha, map_one]
  have hbn : b ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : m-1 ≠ 0)] at hb1
    exact zero_ne_one hb1
  have hbm : b^m = b := by
    calc
      _ = b^(m-1+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = b := by rw [pow_succ,hb1,one_mul]
  have hbp : b^p = b := by
    change (algebraMap (ZMod p) L (ZMod.castHom hpm (ZMod p) a))^p =
      algebraMap (ZMod p) L (ZMod.castHom hpm (ZMod p) a)
    rw [← map_pow,ZMod.pow_card]
  have hzm : z^m = z := by unfold z; rw [pow_right_comm, hbm]
  have hzp : z^p = z := by unfold z; rw [pow_right_comm, hbp]
  have hrp : 0 < r := by omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq b hrp
  have hxn : x ≠ 0 := by
    intro hh
    rw [hh,zero_pow hrp.ne'] at hx
    exact hbn hx.symm
  refine count_bound (by omega : 0 < m) hp hpm hq hne hd hrp hrd hsize hx hxn hz
    ?_ hbp (frobenius_inj L p) hbm hzm hzp (evaluate_shift hm he hpoly f)
    (fun y _ => by rw [sub_pow_char,one_pow])
  intro y hy
  calc
    _ = y^(1+r*((m-1)/r)) := by rw [Nat.mul_div_cancel' he, show 1+(m-1)=m by omega]
    _ = _ := by rw [pow_add,pow_one,pow_mul,hy]

lemma prime_if_unique {m p : ℕ} (hm : 1 < m) (hp : Nat.Prime p)
    (huniq : ∀ {q : ℕ}, Nat.Prime q → q ∣ m → q = p)
    (hpow : ∀ b j : ℕ, 1 < j → m ≠ b^j) : m.Prime := by
  have aux {j : ℕ} (e : m = p^j) : m.Prime := by
    have hj : j ≠ 0 := by intro h; rw [h,pow_zero] at e; omega
    have hj1 : j ≤ 1 := le_of_not_gt fun h => hpow p j h e
    rwa [e,show j = 1 by omega,pow_one]
  exact aux (Nat.eq_prime_pow_of_unique_prime_dvd (by omega : m ≠ 0) huniq)

lemma prime_from_tests {n : ℕ} (hn : 182 ≤ n) :
    let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
    let m := M n
    let d := 2 ^ Nat.log 2 (Nat.log 2 m + 1)
    ∀ a : ZMod m, a^((m-1)/2) = -1 →
    (∀ q : ℕ, q.Prime → q ≤ max 2 (Nat.log 2 (M n) / (15*(n/16))) →
      ∃ r : ℕ, r.Prime ∧ r ≤ 9*n ∧ q ∣ r-1 ∧
      (n.factorial+1)%r ≠ 0 ∧ ((n.factorial+1)%r)^((r-1)/q)%r ≠ 1) →
    (X^(d*d) - C a) ∣
      ((X-1)^m - (X * C (a^((m-1)/(d*d))) - 1) : (ZMod m)[X]) →
    Nat.Prime m := by
  intro M m d a hg ht hpoly
  have hm : 1 < m := by unfold m M; have := factorial_pos n; omega
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  let k := Nat.log 2 (Nat.log 2 m + 1)
  have hper : d*d = 2^(k+k) := (pow_add 2 k k).symm
  obtain ⟨h₁,hdiv,h₂,h₃⟩ := degree_estimates hn
  have he : 2 ∣ m-1 :=
    (Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ n)).trans (factorial_div n)
  obtain ⟨ha,hu⟩ := sign_order hm he hg
  have huniq : ∀ {q : ℕ}, Nat.Prime q → q ∣ m → q = p :=
    fun {_} hq hd => single_prime hm hp hpm hq hd hper h₁ hdiv h₂ h₃ a ha hu hpoly
  exact prime_if_unique hm hp huniq (fun _ _ hj => no_power (by omega : 16 ≤ n) ht hj)

lemma least_survivor (S : Set ℕ) {b : ℕ} (hb : b ∈ S) : ∃ n : ℕ, IsLeast S n := by
  classical
  have hex : ∃ n, n ∈ S := ⟨b,hb⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hi => Nat.find_min' hex hi⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_348005_R1.H2 := by
  intro h₁ h₂ h₃
  let M := fun n : ℕ => (9*n).factorial + n.factorial + 1
  let B := fun n : ℕ =>
    ((List.range' (n+1) (8*n)).find? fun r =>
      decide r.Prime && decide (((n.factorial+1)%r)^((r-1)/2)%r = r-1)).getD 0
  let S := {n : ℕ | 182 ≤ n ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) ∧
    2^(M n-1) % M n = 1 ∧ (B n : ZMod (M n)) ^ ((M n-1)/2) = -1}
  obtain ⟨b,hb,ht,hf,hs⟩ := h₁
  have hbS : b ∈ S := ⟨past_sieve hb ht hf hs, ht, hf, hs⟩
  obtain ⟨n,hfirst⟩ := least_survivor S hbS
  have hmem : 182 ≤ n ∧
      (∀ d : ℕ, 2 ≤ d → d ≤ 1000000 → M n % d ≠ 0) ∧
      2^(M n-1) % M n = 1 ∧ (B n : ZMod (M n)) ^ ((M n-1)/2) = -1 := hfirst.1
  obtain ⟨hn,_,_,hg⟩ := hmem
  have hp : Nat.Prime (M n) :=
    prime_from_tests hn (B n : ZMod (M n)) hg (h₂ n hfirst) (h₃ n hfirst)
  exact ⟨n, le_trans (by decide : 7 ≤ 182) hn, hp⟩

end OMA.R_mo_348005_R1_H2_R1
