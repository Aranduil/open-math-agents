import OMAStatements.S_oeis_a276462

-- Reduction oeis-a276462.R1 of A276462: Prime numbers that consist of k 2's digits followed by k+1 1's digits for some k >= 1.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a276462_R1

open OMA.S_oeis_a276462 (repunit)

/-
Write r for the repunit and N for 180 r² + 30 r + 1.
Keep indices with no divisor in the interval (1, N^(1/4)].
These can still give products of two or three primes.

The key to counting distinct moduli is no_repeat. If i < j and j ≥ 50,
a prime p dividing both values cannot satisfy N_j < p^4 and p^2 ≤ N_i.
Thus distinct composite survivors in the tail have distinct least factors.
Quadratic reciprocity limits their last digits to 1 and 9.

The first hypothesis asks for an unbounded supply of survivors. Each of
the other two bounds the size of one union of congruence solutions, with
no assumption of a fixed positive density or of a rate of growth.
-/

/-- Find arbitrarily late indices surviving a sieve only up to the fourth root.
Primes in two residue classes can occur. A period condition discards more of them. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ k : ℕ, b < k ∧
    ∀ p : ℕ, p.Prime → (p % 10 = 1 ∨ p % 10 = 9) → ¬ (p - 1 ∣ k) →
      p ^ 4 ≤ 180 * repunit k ^ 2 + 30 * repunit k + 1 →
      ¬ p ∣ 180 * repunit k ^ 2 + 30 * repunit k + 1

/-- An upper estimate counting distinct moduli 10a + 1 that occur at least once.
For sufficiently many survivors, twice this count falls short by any prescribed amount. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ t : ℕ, ∀ x : ℕ,
    let s := (Finset.Icc 1 x).filter fun k =>
      let r := repunit k
      let n := 180 * r ^ 2 + 30 * r + 1
      ∀ d ∈ n.divisors, 1 < d → n < d ^ 4
    let hits := fun k : ℕ =>
      let r := repunit k
      (Finset.Icc 1 (2 * r)).filter fun a =>
        (10 * a + 1) ^ 2 ≤ 180 * r ^ 2 + 30 * r + 1 ∧
        (18 * r ^ 2 + 3 * r) % (10 * a + 1) = a
    t ≤ s.card → 2 * (s.biUnion hits).card + b ≤ s.card

/-- The separate upper estimate for distinct moduli of the form 10a - 1. -/
def H3 : Prop :=
  ∀ b : ℕ, ∃ t : ℕ, ∀ x : ℕ,
    let s := (Finset.Icc 1 x).filter fun k =>
      let r := repunit k
      let n := 180 * r ^ 2 + 30 * r + 1
      ∀ d ∈ n.divisors, 1 < d → n < d ^ 4
    let hits := fun k : ℕ =>
      let r := repunit k
      (Finset.Icc 1 (2 * r)).filter fun a =>
        (10 * a - 1) ^ 2 ≤ 180 * r ^ 2 + 30 * r + 1 ∧
        (18 * r ^ 2 + 3 * r) % (10 * a - 1) = 9 * a - 1
    t ≤ s.card → 2 * (s.biUnion hits).card + b ≤ s.card

lemma ten_rep (k : ℕ) : 10 ^ k = 9 * repunit k + 1 := by
  unfold repunit
  have h : (10 : ℕ)^k % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have ht : 0 < (10 : ℕ)^k := by positivity
  have hd : 9 ∣ (10 : ℕ)^k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [Nat.mul_div_cancel' hd]
  omega

lemma rep_next (k : ℕ) : repunit (k + 1) = 10 * repunit k + 1 := by
  have h := ten_rep (k + 1)
  rw [pow_succ] at h
  have h' := ten_rep k
  omega

lemma val_eq (k : ℕ) : 2 * repunit k * 10 ^ (k + 1) + repunit (k + 1) =
    180 * repunit k ^ 2 + 30 * repunit k + 1 := by
  rw [rep_next, pow_succ, ten_rep k]
  ring

lemma sq_eq (k : ℕ) : 4 * (180 * repunit k ^ 2 + 30 * repunit k + 1) + 1 =
    5 * (12 * repunit k + 1)^2 := by
  ring

lemma val_mod (k : ℕ) : (180 * repunit k ^ 2 + 30 * repunit k + 1) % 10 = 1 := by
  omega

lemma growth (k : ℕ) : k < (180 * repunit k ^ 2 + 30 * repunit k + 1) := by
  have ht : k < 10 ^ k := Nat.lt_pow_self (by decide : 1 < 10)
  rw [ten_rep] at ht
  omega

/-- The square identity and reciprocity argument also appear in Johan Wästlund,
Primtal och siffermönster, 2019. See
https://wastlund.blogspot.com/2019/03/primtal-och-siffermonster.html -/
lemma last_digit {k p : ℕ} (hp : p.Prime) (hd : p ∣ (180 * repunit k ^ 2 + 30 * repunit k + 1)) :
    p % 10 = 1 ∨ p % 10 = 9 := by
  have h10 := val_mod k
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 : p ≠ 5 := by rintro rfl; omega
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have : Fact p.Prime := ⟨hp⟩
  have hm : ((180 * repunit k ^ 2 + 30 * repunit k + 1) : ZMod p) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hs : 4 * ((180 * repunit k ^ 2 + 30 * repunit k + 1) : ZMod p) + 1 =
      5 * (12 * (repunit k : ZMod p) + 1)^2 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) (sq_eq k)
  rw [hm, mul_zero, zero_add] at hs
  have ht : IsSquare ((5 : ℕ) : ZMod p) := by
    refine ⟨5 * (12 * (repunit k : ZMod p) + 1), ?_⟩
    push_cast
    linear_combination 5 * hs
  have hu : IsSquare (p : ZMod 5) := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) hp2).mpr ht
  have hn : (p : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
  have small : ∀ a : ZMod 5, a ≠ 0 → IsSquare a → a.val = 1 ∨ a.val = 4 := by
    have hb : ∀ b : ZMod 5, b * b ≠ 0 → (b * b).val = 1 ∨ (b * b).val = 4 := by
      decide +kernel
    rintro a ha ⟨b, rfl⟩
    exact hb b ha
  have hm5 := small p hn hu
  rw [ZMod.val_natCast] at hm5
  omega

lemma avoid_period {k p : ℕ} (hp : p.Prime) (ht : p - 1 ∣ k) :
    ¬ p ∣ (180 * repunit k ^ 2 + 30 * repunit k + 1) := by
  intro hd
  have h := last_digit hp hd
  have hbig : 9 ≤ p := by have := hp.two_le; omega
  have h10 : (10 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 10 := by
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 10) hh
      interval_cases p <;> norm_num at *
    simpa using (mt (ZMod.natCast_eq_zero_iff 10 p).mp hn)
  have h9 : (9 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 9 := by
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 9) hh
      interval_cases p
      norm_num at *
    simpa using (mt (ZMod.natCast_eq_zero_iff 9 p).mp hn)
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (10 : ZMod p) ^ k = 1 := by
    obtain ⟨m, rfl⟩ := ht
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one h10, one_pow]
  have he := congrArg (Nat.cast : ℕ → ZMod p) (ten_rep k)
  push_cast at he
  rw [hpow] at he
  have hr : (repunit k : ZMod p) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left h9
    linear_combination -he
  have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hv
  simp [hr] at hv


/-- Reinsert the primes excluded by the automatic congruence tests. -/
lemma survivors (h : H1) (m : ℕ) :
    ∃ x : ℕ, m ≤ ((Finset.Icc 1 x).filter fun k =>
      let r := repunit k
      let n := 180 * r ^ 2 + 30 * r + 1
      ∀ d ∈ n.divisors, 1 < d → n < d ^ 4).card := by
  let P := fun k : ℕ =>
    let n := (180 * repunit k ^ 2 + 30 * repunit k + 1)
    ∀ d ∈ n.divisors, 1 < d → n < d ^ 4
  change ∃ x : ℕ, m ≤ ((Finset.Icc 1 x).filter P).card
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨k, hk, hs⟩ := h x
    have hkP : P k := by
      intro d hd hd1
      have hdv := (Nat.mem_divisors.mp hd).1
      have hp := Nat.minFac_prime (show d ≠ 1 by omega)
      have hpd := Nat.minFac_dvd d
      have hpv := dvd_trans hpd hdv
      have ht := last_digit hp hpv
      have hnp : ¬ (d.minFac - 1 ∣ k) := fun he => avoid_period hp he hpv
      by_contra! hh
      exact hs _ hp ht hnp (le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hpd) 4) hh) hpv
    refine ⟨k, lt_of_le_of_lt hx (Finset.card_lt_card ?_)⟩
    constructor
    · intro i hi
      obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hk.le⟩, hp⟩
    · intro he
      have hm : k ∈ (Finset.Icc 1 k).filter P :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hkP⟩
      exact (not_le.mpr hk) (Finset.mem_Icc.mp (Finset.mem_filter.mp (he hm)).1).2

/-- Both sides are below p. Equality over the naturals fails modulo 10 when A = 1
and modulo 500 when A is a multiple of 10 and B = 1. -/
lemma small_equality {p j A B c e : ℕ} (hj : 50 ≤ j)
    (hp : 10 ^ (j/2) < p)
    (ha : A ≤ 10 ^ (j/5)) (hb : B ≤ 10 ^ (j/5))
    (hab : A = 1 ∨ (∃ w, A = 10*w ∧ B = 1))
    (hc : c ≤ 400) (he : e ≤ 400)
    (h : 5 * (A : ZMod p)^2 + 50 * c * A * B = 100 * (B : ZMod p)^2 + 50 * e * A * B) :
    False := by
  let u : ℕ := 10 ^ (j/5)
  have hu : 100000 * u ^ 2 < p := by
    have hi : 5 + j/5*2 ≤ j/2 := by omega
    apply lt_of_le_of_lt _ hp
    have hh := Nat.pow_le_pow_right (by decide : 0 < 10) hi
    rw [pow_add, pow_mul] at hh
    exact hh
  have hmod : 5*A^2 + 50*c*A*B ≡ 100*B^2 + 50*e*A*B [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact h
  have hA : A^2 ≤ u^2 := Nat.pow_le_pow_left ha _
  have hB : B^2 ≤ u^2 := Nat.pow_le_pow_left hb _
  have h₁ : 5*A^2 + 50*c*A*B < p := by
    have hmul : 50*c*A*B ≤ 50*400*u*u := by gcongr
    nlinarith
  have h₂ : 100*B^2 + 50*e*A*B < p := by
    have hmul : 50*e*A*B ≤ 50*400*u*u := by gcongr
    nlinarith
  have hnat := hmod.eq_of_lt_of_lt h₁ h₂
  rcases hab with rfl | ⟨w, rfl, rfl⟩ <;> ring_nf at hnat <;> omega

/-- Eliminate a root of the quadratic from a linear congruence. -/
lemma root_norm {p : ℕ} (z u v : ZMod p)
    (hz : z^2+7*z+1=0) (hl : u*z+v=0) : u^2+v^2 = 7*u*v := by
  linear_combination u^2 * hz - (u*z+7*u-v) * hl

/-- With z = 10^d, compare 10^j with z^m when the exponents differ by at most j/5.
The cofactors A and B are small. Reducing z^m gives -7z-1, 48z+7 or -329z-48. -/
lemma no_close_power {p j d m : ℕ} (hj : 50 ≤ j)
    (hp : 10 ^ (j / 2) < p)
    (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (hlo : j ≤ m*d + j/5) (hhi : m*d ≤ j + j/5)
    (hz : ((10 : ZMod p)^d)^2 + 7 * 10^d + 1 = 0)
    (hy : 10 * (10 : ZMod p)^j + 10^d + 1 = 0) : False := by
  let A : ℕ := 10 ^ (m*d-j)
  let B : ℕ := 10 ^ (j-m*d)
  have ha : A ≤ 10^(j/5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : B ≤ 10^(j/5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hab : A = 1 ∨ (∃ w, A = 10*w ∧ B = 1) := by
    rcases le_or_gt (m*d) j with h|h
    · left
      simp [A, Nat.sub_eq_zero_of_le h]
    · right
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m*d-j ≠ 0)
      exact ⟨10^i, by simp [A, hi, pow_succ', B, Nat.sub_eq_zero_of_le h.le]⟩
  let z : ZMod p := 10 ^ d
  have hrel : (A : ZMod p) * 10^j = (B : ZMod p) * z^m := by
    dsimp [A,B,z]
    push_cast
    rw [← pow_add, ← pow_mul, ← pow_add, Nat.mul_comm d m]
    congr 1
    omega
  change z^2+7*z+1=0 at hz
  change 10 * (10 : ZMod p)^j + z + 1 = 0 at hy
  rcases hm with rfl | rfl | rfl
  · have hl : ((A : ZMod p)-70*B)*z+(A-10*B) = 0 := by
      linear_combination A*hy - 10*hrel - 10*B*hz
    apply small_equality hj hp ha hb hab (c := 0) (e := 8) (by decide) (by decide)
    push_cast
    linear_combination -(root_norm z _ _ hz hl)
  · have hl : ((A : ZMod p)+480*B)*z+(A+70*B) = 0 := by
      linear_combination A*hy - 10*hrel - 10*B*(z-7)*hz
    apply small_equality hj hp ha hb hab (c := 55) (e := 0) (by decide) (by decide)
    push_cast
    linear_combination -(root_norm z _ _ hz hl)
  · have hl : ((A : ZMod p)-3290*B)*z+(A-480*B) = 0 := by
      linear_combination A*hy - 10*hrel - 10*B*(z^2-7*z+48)*hz
    apply small_equality hj hp ha hb hab (c := 0) (e := 377) (by decide) (by decide)
    push_cast
    linear_combination -(root_norm z _ _ hz hl)

/-- Either d itself is small, or one of 2d, 3d, 4d is close enough to j. -/
lemma no_ratio {p j d : ℕ} (hj : 50 ≤ j)
    (hp : 10 ^ (j / 2) < p) (hd : 2*d ≤ j)
    (hz : ((10 : ZMod p)^d)^2 + 7 * 10^d + 1 = 0)
    (hy : 10 * (10 : ZMod p)^j + 10^d + 1 = 0) : False := by
  by_cases hs : 5*d ≤ j
  · have hdv : p ∣ (10^d)^2 + 7*10^d+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      exact hz
    have hle : 10 * (10^d)^2 ≤ 10^(j/2) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1+d*2 ≤ j/2 by omega)
      rw [pow_add, pow_mul] at h
      exact h
    have h1 : 1 ≤ (10 : ℕ)^d := Nat.one_le_pow _ _ (by decide)
    have hlo := Nat.le_of_dvd (by positivity) hdv
    nlinarith
  by_cases h2 : 2*j ≤ 5*d
  · exact no_close_power hj hp (m := 2) (by simp) (by omega) (by omega) hz hy
  by_cases h3 : 4*j ≤ 15*d
  · exact no_close_power hj hp (m := 3) (by simp) (by omega) (by omega) hz hy
  exact no_close_power hj hp (m := 4) (by simp) (by omega) (by omega) hz hy

/-- For distinct roots x and y of 20X² - 10X - 1, their ratio z satisfies
a second quadratic, and 10y + z + 1 vanishes. -/
lemma simultaneous {p : ℕ} [Fact p.Prime] (x y z : ZMod p)
    (hx : 20*x^2-10*x-1=0) (hy : 20*y^2-10*y-1=0) (hxy : x*z=y)
    (h10 : (10 : ZMod p) ≠ 0) (hz : z ≠ 1) :
    z^2+7*z+1=0 ∧ 10*y+z+1=0 := by
  have hne : x-y ≠ 0 := by
    intro h
    have h0 : x*(z-1)=0 := by linear_combination hxy - h
    have hx0 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hz)
    simp [hx0] at hx
  have hdiff : 10 * (x-y) * (2*x+2*y-1) = 0 := by linear_combination hx - hy
  have hsum := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h10 hne)
  have hprod : 20*x*y+1=0 := by linear_combination 10*x*hsum - hx
  have hrel : 10*y+z+1=0 := by linear_combination z*hprod - hy - 20*y*hxy
  exact ⟨by linear_combination 5*hy+(z-10*y+6)*hrel, hrel⟩

lemma bounds (k : ℕ) :
    10^(2*k) ≤ 180 * repunit k ^ 2 + 30 * repunit k + 1 ∧
    180 * repunit k ^ 2 + 30 * repunit k + 1 < 10^(2*k+1) := by
  rw [pow_succ (10 : ℕ) (2*k), Nat.mul_comm 2 k, pow_mul, ten_rep]
  constructor <;> nlinarith

lemma polynomial {k p : ℕ} (hd : p ∣ 180 * repunit k ^ 2 + 30 * repunit k + 1) :
    20*((10 : ZMod p)^k)^2 - 10 * 10^k - 1 = 0 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ht := congrArg (Nat.cast : ℕ → ZMod p) (ten_rep k)
  push_cast at h ht
  rw [ht]
  linear_combination 9*h

/-- A prime small enough to witness compositeness at i cannot also divide a
later fourth-root survivor at j ≥ 50. The size bounds force j ≤ 2i. -/
lemma no_repeat {i j p : ℕ} (hij : i < j) (hj : 50 ≤ j) (hp : p.Prime)
    (hi : p ∣ 180 * repunit i ^ 2 + 30 * repunit i + 1)
    (hj' : p ∣ 180 * repunit j ^ 2 + 30 * repunit j + 1)
    (hl : p^2 ≤ 180 * repunit i ^ 2 + 30 * repunit i + 1)
    (hu : 180 * repunit j ^ 2 + 30 * repunit j + 1 < p^4) :
    False := by
  have hlow := lt_of_le_of_lt (bounds j).1 hu
  have hhigh := lt_of_le_of_lt hl (bounds i).2
  have hp' : 10^(j/2) < p := by
    by_contra! he
    have h := Nat.pow_le_pow_left he 4
    rw [← pow_mul] at h
    exact (not_le.mpr hlow) (le_trans h (Nat.pow_le_pow_right (by decide) (by omega)))
  have hj2 : j ≤ 2*i := by
    by_contra! he
    have hh := Nat.pow_le_pow_left (Nat.le_of_lt hhigh) 2
    rw [← pow_mul, ← pow_mul] at hh
    exact (not_le.mpr hlow) (le_trans hh (Nat.pow_le_pow_right (by decide) (by omega)))
  let d := j - i
  have hd : 2*d ≤ j := by dsimp [d]; omega
  have hd0 : 0 < d := by dsimp [d]; omega
  have hdp : 10^d < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hp'
  have h1 : 1 < (10 : ℕ)^d := one_lt_pow₀ (by decide) hd0.ne'
  have h10p : 10 < p := lt_of_le_of_lt
    (show 10^1 ≤ 10^d from Nat.pow_le_pow_right (by decide) hd0) hdp
  have ten : (10 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 10 := fun h => (not_le.mpr h10p) (Nat.le_of_dvd (by decide) h)
    simpa using mt (ZMod.natCast_eq_zero_iff _ _).mp h
  have hz : (10 : ZMod p)^d ≠ 1 := by
    intro h
    have hmod : 10^d ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact h
    exact h1.ne' (hmod.eq_of_lt_of_lt hdp (by omega))
  have prod : (10 : ZMod p)^i * 10^d = 10^j := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  have : Fact p.Prime := ⟨hp⟩
  have ⟨h₁, h₂⟩ := simultaneous _ _ _ (polynomial hi) (polynomial hj') prod ten hz
  exact no_ratio hj hp' hd h₁ h₂

/-- The least factor of a composite gives a solution in one of the two residue classes. -/
lemma has_hit (r n : ℕ) (hr : 1 ≤ r)
    (hn : n = 180 * r ^ 2 + 30 * r + 1)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → p % 10 = 1 ∨ p % 10 = 9)
    (hc : ¬ n.Prime) :
    (∃ a ∈ Finset.Icc 1 (2*r), 10*a+1 = n.minFac ∧
      (10*a+1)^2 ≤ n ∧ (18*r^2+3*r) % (10*a+1) = a) ∨
    (∃ a ∈ Finset.Icc 1 (2*r), 10*a-1 = n.minFac ∧
      (10*a-1)^2 ≤ n ∧ (18*r^2+3*r) % (10*a-1) = 9*a-1) := by
  let p := n.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd _
  have hsmall : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have hbound : p < 20*r := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    nlinarith [Nat.mul_le_mul_left r hr]
  have hl := hpp.two_le
  have hn' : n = 10 * (18*r^2+3*r) + 1 := by rw [hn]; ring
  have hrem : ∀ t : ℕ, t < p → p ∣ 10*t+1 → (18*r^2+3*r) % p = t := by
    intro t ht hdt
    have hcop : Nat.Coprime p 10 := by
      rw [hpp.coprime_iff_not_dvd]
      intro hh
      have : p ∣ 1 := by
        have hd' := dvd_mul_of_dvd_left hh t
        exact (Nat.dvd_add_right hd').mp hdt
      exact hpp.not_dvd_one this
    have he : 10 * (18*r^2+3*r) + 1 ≡ 10*t + 1 [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr (hn' ▸ hd)).trans (Nat.modEq_zero_iff_dvd.mpr hdt).symm
    have hv : 18*r^2+3*r ≡ t [MOD p] :=
      Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 he)
    exact Eq.trans hv (Nat.mod_eq_of_lt ht)
  rcases hp p hpp hd with h | h
  · left
    let a := p / 10
    have he : 10*a + 1 = p := by dsimp [a]; omega
    refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he, ?_⟩
    rw [he]
    exact ⟨hsmall, hrem a (by omega) (by rw [he])⟩
  · right
    let a := p / 10 + 1
    have he : 10*a - 1 = p := by dsimp [a]; omega
    refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he, ?_⟩
    rw [he]
    refine ⟨hsmall, hrem _ (by omega) ?_⟩
    exact ⟨9, by omega⟩

/-- Inject the indices after b into the union of the two sets of moduli. -/
lemma count_distinct (s : Finset ℕ) (f g : ℕ → Finset ℕ) (b : ℕ) (q : ℕ → ℕ)
    (hs : ∀ k ∈ s, 1 ≤ k)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, b < i → b < j → i < j → q i ≠ q j)
    (h : ∀ k ∈ s, b < k → (∃ a ∈ f k, 10*a+1 = q k) ∨ (∃ a ∈ g k, 10*a-1 = q k)) :
    s.card ≤ b + (s.biUnion f).card + (s.biUnion g).card := by
  let L := (s.biUnion f).image (fun a => 10*a+1)
  let R := (s.biUnion g).image (fun a => 10*a-1)
  let t := s.filter fun k => b < k
  have ht : t.card ≤ (L ∪ R).card := by
    apply Finset.card_le_card_of_injOn q
    · intro i hi
      obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_union.mpr
      rcases h i hi hb with ⟨a,ha,he⟩ | ⟨a,ha,he⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨i,hi,ha⟩, he⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨i,hi,ha⟩, he⟩)
    · intro i hi j hj he
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hsep i hi j hj hi' hj' hij he).elim
      · exact hij
      · exact (hsep j hj i hi hj' hi' hij he.symm).elim
  have hcover : s ⊆ Finset.Icc 1 b ∪ t := by
    intro i hi
    rcases le_or_gt i b with he | he
    · exact Finset.mem_union.mpr (.inl (Finset.mem_Icc.mpr ⟨hs _ hi, he⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hi, he⟩))
  have h₁ := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h₂ := ht.trans (Finset.card_union_le _ _)
  have h₃ : L.card ≤ (s.biUnion f).card := Finset.card_image_le
  have h₄ : R.card ≤ (s.biUnion g).card := Finset.card_image_le
  rw [Nat.card_Icc] at h₁
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276462.main := by
  intro h₁ h₂ h₃
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨t₁, he₁⟩ := h₂ (b + 50 + 1)
  obtain ⟨t₉, he₉⟩ := h₃ (b + 50 + 1)
  obtain ⟨x, hx⟩ := survivors h₁ (max t₁ t₉)
  let s := (Finset.Icc 1 x).filter fun k =>
    let r := repunit k
    let n := 180 * r ^ 2 + 30 * r + 1
    ∀ d ∈ n.divisors, 1 < d → n < d ^ 4
  let f := fun k : ℕ =>
    let r := repunit k
    (Finset.Icc 1 (2 * r)).filter fun a =>
      (10 * a + 1) ^ 2 ≤ 180 * r ^ 2 + 30 * r + 1 ∧
      (18 * r ^ 2 + 3 * r) % (10 * a + 1) = a
  let g := fun k : ℕ =>
    let r := repunit k
    (Finset.Icc 1 (2 * r)).filter fun a =>
      (10 * a - 1) ^ 2 ≤ 180 * r ^ 2 + 30 * r + 1 ∧
      (18 * r ^ 2 + 3 * r) % (10 * a - 1) = 9 * a - 1
  have hf : 2 * (s.biUnion f).card + (b + 50 + 1) ≤ s.card := he₁ x (le_trans (le_max_left _ _) hx)
  have hg : 2 * (s.biUnion g).card + (b + 50 + 1) ≤ s.card := he₉ x (le_trans (le_max_right _ _) hx)
  have hpos : ∀ k ∈ s, 1 ≤ k := by
    intro k hk
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  by_contra hno
  let n := fun k => 180 * repunit k ^ 2 + 30 * repunit k + 1
  let q := fun k => (n k).minFac
  have hn : ∀ k ∈ s, b+50 < k → ¬ (n k).Prime := by
    intro k hk hkb hp
    exact hno ⟨n k, ⟨hp, k, hpos k hk, (val_eq k).symm⟩, lt_trans (by omega) (growth k)⟩
  have hsep : ∀ i ∈ s, ∀ j ∈ s, b+50 < i → b+50 < j → i < j → q i ≠ q j := by
    intro i hi j hj hbi hbj hij he
    have hpi : (q i).Prime := Nat.minFac_prime (by dsimp [n]; have := growth i; omega)
    have hdi : q i ∣ n i := Nat.minFac_dvd _
    have hdj : q i ∣ n j := by rw [he]; exact Nat.minFac_dvd _
    have hl : q i ^ 2 ≤ n i := Nat.minFac_sq_le_self (by dsimp [n]; omega) (hn i hi hbi)
    have hs : ∀ d ∈ (n j).divisors, 1 < d → n j < d ^ 4 := (Finset.mem_filter.mp hj).2
    have hu := hs (q i) (Nat.mem_divisors.mpr ⟨hdj, by dsimp [n]; omega⟩) hpi.one_lt
    exact no_repeat hij (by omega) hpi hdi hdj hl hu
  have hc : ∀ k ∈ s, b+50 < k →
      (∃ a ∈ f k, 10*a+1 = q k) ∨ (∃ a ∈ g k, 10*a-1 = q k) := by
    intro k hk hkb
    have hk1 := hpos k hk
    have hr : 1 ≤ repunit k := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [rep_next]
      omega
    rcases has_hit (repunit k) (n k) hr rfl (fun _ hp hd => last_digit hp hd) (hn k hk hkb) with
      ⟨a, ha, he, hit⟩ | ⟨a, ha, he, hit⟩
    · exact Or.inl ⟨a, Finset.mem_filter.mpr ⟨ha, hit⟩, he⟩
    · exact Or.inr ⟨a, Finset.mem_filter.mpr ⟨ha, hit⟩, he⟩
  have hbound := count_distinct s f g (b+50) q hpos hsep hc
  omega

end OMA.R_oeis_a276462_R1
