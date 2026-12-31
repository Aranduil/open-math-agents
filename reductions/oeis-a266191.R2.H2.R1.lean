import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Class-3 odd-ray coverage from shifted copies and local radius-8 saturation

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2.H2` (merged PR #344571, which credits @JensFred #138224
and @AtTheGallows #240814).
License: Apache 2.0.

Unlike `R1.H2.R1` (#400984), whose induction on `n` and `3 * n` couples residue classes
`1 mod 4` and `3 mod 4`, this reduction stays entirely inside the residue class `3 mod 4`
using the four-apart carry-redirect theorem (extending the carry method of @IvanTrendafilov
#324556 and @drdedge #373742, and removing the `6k + 5` exception) together with the single
bypass `7 ↔ 15` (`t = 39`) across the impossible gap `(11, 15)`.

Both hypotheses are necessary and sufficient for `R2.H2`:
- `H1`: every observed odd core `x ≡ 3 (mod 4)` has arbitrarily long shifted copies
  `(2^k + 1) * x` hitting some dyadic ray in `terms`.
- `H2`: across an ascending local edge `x < y ≤ x + 8` inside `3 mod 4` witnessed by a
  common fibbinary multiplier `t > 0` from an observed `x`, unbounded observed odd cores
  `v ≡ 3 (mod 4)` compatible with `t` force `y` onto a ray in `terms`.

We also record `sharp_radius` (proving `(11, 15)` admits no common positive fibbinary
multiplier, so radius `8` cannot be lowered to `4`) and `necessary` (`R2.H2 → H1 ∧ H2`).
Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Shifted-copy closure on rays inside residue class `3 mod 4`. -/
def H1 : Prop :=
  ∀ x : ℕ, x % 4 = 3 → (∃ j n : ℕ, 2 ^ j * x ∈ terms n) →
    ∀ B : ℕ, ∃ k j n : ℕ, B ≤ k ∧ 2 ^ j * ((2 ^ k + 1) * x) ∈ terms n

/-- Local ascending radius-8 multiplier saturation inside residue class `3 mod 4`. -/
def H2 : Prop :=
  ∀ x y t : ℕ, x % 4 = 3 → y % 4 = 3 → x < y → y ≤ x + 8 →
    0 < t → IsFibbinary (x * t) → IsFibbinary (y * t) →
    (∃ j n : ℕ, 2 ^ j * x ∈ terms n) →
    (∀ B : ℕ, ∃ v j n : ℕ, B < v ∧ v % 4 = 3 ∧ IsFibbinary (v * t) ∧
      2 ^ j * v ∈ terms n) →
    ∃ j n : ℕ, 2 ^ j * y ∈ terms n

section Helpers

private lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i + 1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

private lemma fib_join {x y r : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hg : 2 * x < 2 ^ r) : IsFibbinary (x + 2 ^ r * y) := by
  have hlt : x < 2 ^ r := by omega
  have low (i : ℕ) (hi : i < r) : (x + 2 ^ r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2 ^ r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2 ^ r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  apply (fib_bits _).mpr
  intro i
  rcases lt_trichotomy (i + 1) r with h | h | h
  · rw [low _ (by omega), low _ h]
    exact (fib_bits _).mp hx i
  · rw [← h, pow_succ] at hg
    rw [low _ (by omega), Nat.testBit_lt_two_pow (show x < 2 ^ i by omega)]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [high, show j + r + 1 = j + 1 + r by omega, high]
    exact (fib_bits _).mp hy j

private lemma mulFour {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4 * a) := by
  simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using fibbinary_pow_two_mul 2 a ha

private lemma mulFourAdd {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4 * a + 1) := by
  rw [add_comm]
  exact fib_join (r := 2) (x := 1) (by unfold IsFibbinary; decide) ha (by decide)

private def P (n m : ℕ) (c : ℤ) : Prop :=
  ∃ a b : ℕ, IsFibbinary a ∧ IsFibbinary b ∧ (n : ℤ) * a + c = (m : ℤ) * b

end Helpers

section Carry

variable {n m : ℕ} {c : ℤ}

private lemma twice (h : P n m c) : P n m (2 * c) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨2 * a, 2 * b, fibbinary_double ha, fibbinary_double hb, ?_⟩
  push_cast
  linear_combination 2 * e

private lemma leftOne (h : P n m c) : P n m (4 * c - n) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨4 * a + 1, 4 * b, mulFourAdd ha, mulFour hb, ?_⟩
  push_cast
  linear_combination 4 * e

private lemma rightOne (h : P n m c) : P n m (4 * c + m) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨4 * a, 4 * b + 1, mulFour ha, mulFourAdd hb, ?_⟩
  push_cast
  linear_combination 4 * e

private lemma bothOne (eq : n = m + 4) (h : P n m (c + 1)) : P n m (4 * c) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨4 * a + 1, 4 * b + 1, mulFourAdd ha, mulFourAdd hb, ?_⟩
  subst n
  push_cast at e ⊢
  linear_combination 4 * e

private def turn (n m : ℕ) (z : ℤ) : ℤ :=
  if 3 * z + 8 = n then ((n : ℤ) + 1) / 6
  else if z % 2 = 0 then z / 2
  else if (z - m) % 4 = 0 then (z - m) / 4 else (z + n) / 4

private def Inside (n m : ℕ) (z : ℤ) : Prop :=
  -(m : ℤ) ≤ 3 * z ∧ 3 * z ≤ n ∧ 3 * z + 2 ≠ n

private lemma turn_back (eq : n = m + 4) (odd : m % 2 = 1)
    (h : P n m (turn n m c)) : P n m c := by
  unfold turn at h
  split_ifs at h
  · obtain ⟨a, b, ha, hb, e⟩ := h
    refine ⟨2 * (4 * a + 1), 4 * (2 * b) + 1, fibbinary_double (mulFourAdd ha),
      mulFourAdd (fibbinary_double hb), ?_⟩
    have he : 2 * (n : ℤ) + c = 8 * (((n : ℤ) + 1) / 6) + m := by omega
    push_cast
    linear_combination 8 * e + he
  · have := twice h
    rwa [show 2 * (c / 2) = c by omega] at this
  · have := rightOne h
    rwa [show 4 * ((c - m) / 4) + m = c by omega] at this
  · have := leftOne h
    rwa [show 4 * ((c + n) / 4) - n = c by omega] at this

private lemma turn_in (eq : n = m + 4) (odd : m % 2 = 1)
    (hi : Inside n m c) : Inside n m (turn n m c) := by
  unfold turn Inside at *
  split_ifs <;> omega

private lemma turn_inj (eq : n = m + 4) (odd : m % 2 = 1)
    {x y : ℤ} (hx : Inside n m x) (hy : Inside n m y)
    (h : turn n m x = turn n m y) : x = y := by
  unfold Inside at hx hy
  unfold turn at h
  split_ifs at h <;> omega

private lemma turn_fwd (eq : n = m + 4) (odd : m % 2 = 1)
    (hi : Inside n m c) (hp : P n m c) : P n m (turn n m c) := by
  let bad := {z : ℤ | Inside n m z ∧ ¬ P n m z}
  have finite : bad.Finite := by
    refine (Set.finite_Icc (-(m : ℤ)) (n : ℤ)).subset ?_
    intro z hz
    have h : Inside n m z := hz.1
    unfold Inside at h
    exact ⟨by omega, by omega⟩
  have maps : Set.MapsTo (turn n m) bad bad := fun _ hz =>
    ⟨turn_in eq odd hz.1, fun h => hz.2 (turn_back eq odd h)⟩
  have inj : Set.InjOn (turn n m) bad :=
    fun _ hx _ hy h => turn_inj eq odd hx.1 hy.1 h
  have onto := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
  by_contra badc
  obtain ⟨z, hz, h⟩ := onto (show turn n m c ∈ bad from ⟨turn_in eq odd hi, badc⟩)
  exact hz.2 ((turn_inj eq odd hz.1 hi h).symm ▸ hp)

private lemma decrement (eq : n = m + 4) (odd : m % 2 = 1)
    (lo : -(m : ℤ) ≤ 12 * c) (hi : 12 * c ≤ n) (h : P n m (c + 1)) : P n m c := by
  have h₂ := turn_fwd eq odd (by unfold Inside; omega) (bothOne eq h)
  rw [show turn n m (4 * c) = 2 * c by unfold turn; split_ifs <;> omega] at h₂
  have h₁ := turn_fwd eq odd (by unfold Inside; omega) h₂
  rwa [show turn n m (2 * c) = c by unfold turn; split_ifs <;> omega] at h₁

private lemma retreat (eq : n = m + 4) (odd : m % 2 = 1)
    (h : P n m c) (hi : 12 * c ≤ n) (k : ℕ) (lo : -(m : ℤ) ≤ 12 * (c - k)) :
    P n m (c - k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply decrement eq odd lo (by omega)
    rw [show c - (k.succ : ℤ) + 1 = c - (k : ℤ) by omega]
    exact ih (by omega)

private lemma carry_one (eq : n = m + 4) (hm : 200 < m) (odd : m % 2 = 1) :
    P n m 1 := by
  have h₀ : P n m 0 := by
    have z : IsFibbinary 0 := by unfold IsFibbinary; decide
    exact ⟨0, 0, z, z, by simp⟩
  have h := retreat eq odd h₀ (by omega) (m / 16) (by omega)
  have t := rightOne (twice (twice h))
  rw [show 4 * (2 * (2 * (0 - ((m / 16 : ℕ) : ℤ)))) + (m : ℤ) = ((m % 16 : ℕ) : ℤ) by omega] at t
  have ht := retreat eq odd t (by omega) (m % 16 - 1) (by omega)
  rwa [show ((m % 16 : ℕ) : ℤ) - ((m % 16 - 1 : ℕ) : ℤ) = 1 by omega] at ht

private theorem shared_large {n m : ℕ} (eq : n = m + 4) (hm : 200 < m)
    (odd : m % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (m * t) ∧ IsFibbinary (n * t) := by
  obtain ⟨a, b, ha, hb, e⟩ := carry_one eq hm odd
  have rel : n * a + 1 = m * b := by exact_mod_cast e
  have lt : a < b := by
    by_contra! ge
    have hle := Nat.mul_le_mul (show m ≤ n by omega) ge
    omega
  have l : m * (b - a) = 4 * a + 1 := by
    rw [Nat.mul_sub, ← rel, eq, add_mul]
    omega
  have r : n * (b - a) = 4 * b + 1 := by
    rw [eq, add_mul, l, Nat.mul_sub]
    omega
  exact ⟨b - a, by omega, l.symm ▸ mulFourAdd ha, r.symm ▸ mulFourAdd hb⟩

end Carry

private def small3 : List ℕ := [
  3, 3, 0, 71, 7, 3, 11, 75, 119, 15,
  3151, 187, 1491, 159, 4767, 279, 131, 495, 111, 7,
  51, 3, 1823, 11, 343, 51, 79, 187, 147, 355,
  43, 1323, 323, 19, 303, 231, 7, 451, 15, 1675,
  227, 51, 15, 59, 1479, 23843, 1599, 27, 3, 47]

private def checkTable3 : ℕ → List ℕ → Bool
  | _, [] => true
  | m, z :: rest =>
    (m == 11 || (decide (0 < z) && ((m * z &&& ((m * z) >>> 1)) == 0) &&
      (((m + 4) * z &&& (((m + 4) * z) >>> 1)) == 0))) &&
    checkTable3 (m + 4) rest

private lemma checkTable3_ok : checkTable3 3 small3 = true := by decide +kernel

private lemma checkTable3_spec :
    ∀ (L : List ℕ) (m j : ℕ), checkTable3 m L = true → (hj : j < L.length) →
      m + 4 * j ≠ 11 →
      let z := L[j]'hj
      0 < z ∧ IsFibbinary ((m + 4 * j) * z) ∧ IsFibbinary ((m + 4 * j + 4) * z)
  | [], _, _, _, hj, _ => by simp at hj
  | z :: rest, m, 0, hc, _, hne => by
    simp only [checkTable3, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    simp only [Nat.mul_zero, Nat.add_zero] at hne ⊢
    rcases hc.1 with rfl | ⟨⟨hz, h1⟩, h2⟩
    · exact (hne rfl).elim
    · exact ⟨hz, h1, h2⟩
  | _ :: rest, m, j + 1, hc, hj, hne => by
    simp only [checkTable3, Bool.and_eq_true] at hc
    have hstep := checkTable3_spec rest (m + 4) j hc.2 (by simp at hj; omega) (by omega)
    simpa only [show m + 4 + 4 * j = m + 4 * (j + 1) by omega,
      List.getElem_cons_succ] using hstep

/-- Every `m ≡ 3 (mod 4)` other than `11` shares a positive fibbinary multiplier with `m + 4`. -/
theorem four_apart_mod_three {m : ℕ} (hm : m % 4 = 3) (h11 : m ≠ 11) :
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (m * t) ∧ IsFibbinary ((m + 4) * t) := by
  by_cases hbig : 200 < m
  · exact shared_large rfl hbig (by omega)
  · have hj : m / 4 < small3.length := by
      have hlen : small3.length = 50 := by decide
      omega
    have hm_eq : 3 + 4 * (m / 4) = m := by omega
    have h := checkTable3_spec small3 3 (m / 4) checkTable3_ok hj (by omega)
    rw [hm_eq] at h
    exact ⟨small3[m / 4], h⟩

private lemma drop_bit {n : ℕ} (hf : IsFibbinary n) :
    IsFibbinary (n / 2) ∧ (n / 2 % 2 = 1 → n % 2 = 0) := by
  have h := (fib_bits n).mp hf
  constructor
  · apply (fib_bits _).mpr
    intro i
    have hh := h (i + 1)
    rw [Nat.testBit_add n i 1, Nat.testBit_add n (i + 1) 1, pow_one] at hh
    exact hh
  · intro he
    have hh := h 0
    rw [Nat.testBit_add n 0 1, pow_one, Nat.testBit_zero, Nat.testBit_zero] at hh
    by_contra hn
    simp [he, show n % 2 = 1 by omega] at hh

private lemma leading (k x : ℕ) (hx : x < 2 ^ k) (hf : IsFibbinary x) : 3 * x < 2 * 2 ^ k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    match k with
    | 0 => simp at hx; omega
    | 1 => norm_num at hx ⊢; omega
    | k + 2 =>
      rw [pow_succ, pow_succ] at hx ⊢
      obtain ⟨hh, hbit⟩ := drop_bit hf
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · have h := ih (k + 1) (by omega) (x / 2) (by rw [pow_succ]; omega) hh
        rw [pow_succ] at h
        omega
      · have h := ih k (by omega) (x / 2 / 2) (by omega) (drop_bit hh).1
        omega

/-- Radius `8` is sharp inside `3 mod 4`: `(11, 15)` admits no common positive fibbinary
multiplier (via the leading-bit ratio gap). -/
theorem sharp_radius :
    ¬ ∃ t : ℕ, 0 < t ∧ IsFibbinary (11 * t) ∧ IsFibbinary (15 * t) := by
  rintro ⟨t, ht, hf, hg⟩
  let k := Nat.log 2 (11 * t)
  have hb : 2 ^ k ≤ 11 * t := Nat.pow_log_le_self 2 (by omega)
  have ha := leading (k + 1) (11 * t) (Nat.lt_pow_succ_log_self (by decide) _) hf
  have hv : 15 * t < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hh := leading (k + 1) (15 * t) hv hg
  rw [pow_succ] at hh
  omega

private lemma step_ray (h₁ : H1) (h₂ : H2) {x y t : ℕ}
    (hx : x % 4 = 3) (hy : y % 4 = 3) (hlt : x < y) (hle : y ≤ x + 8)
    (ht : 0 < t) (hfx : IsFibbinary (x * t)) (hfy : IsFibbinary (y * t))
    (hseen : ∃ j n : ℕ, 2 ^ j * x ∈ terms n) :
    ∃ j n : ℕ, 2 ^ j * y ∈ terms n := by
  apply h₂ x y t hx hy hlt hle ht hfx hfy hseen
  intro B
  obtain ⟨k, j, n, hk, hmem⟩ := h₁ x hx hseen (B + 2 * (x * t) + 2)
  refine ⟨(2 ^ k + 1) * x, j, n, ?_, ?_, ?_, hmem⟩
  · have h2k : k < 2 ^ k := Nat.lt_two_pow_self
    have hx1 : 1 ≤ x := by omega
    have hmul : 2 ^ k + 1 ≤ (2 ^ k + 1) * x := Nat.le_mul_of_pos_right _ hx1
    omega
  · have hdvd : 4 ∣ 2 ^ k := by
      have hpow : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hpow
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, show (4 * q + 1) * x = 4 * (q * x) + x by ring, Nat.mul_add_mod, hx]
  · have hgap : 2 * (x * t) < 2 ^ k := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
    rw [show (2 ^ k + 1) * x * t = x * t + 2 ^ k * (x * t) by ring]
    exact fib_join hfx hfx hgap

/-- Every odd integer `u ≡ 3 (mod 4)` hits a dyadic ray in `terms` under `H1` and `H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R2.H2 := by
  intro h₁ h₂
  have all_mod_three : ∀ u : ℕ, u % 4 = 3 → ∃ j n : ℕ, 2 ^ j * u ∈ terms n := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu
      by_cases h3 : u = 3
      · subst h3
        exact ⟨0, 0, by simp [terms]⟩
      by_cases h15 : u = 15
      · subst h15
        have h7 := ih 7 (by decide) (by decide)
        exact step_ray h₁ h₂ (by decide) (by decide) (by decide) (by decide)
          (t := 39) (by decide) (by unfold IsFibbinary; decide) (by unfold IsFibbinary; decide) h7
      have hge7 : 7 ≤ u := by omega
      have hprev := ih (u - 4) (by omega) (by omega)
      obtain ⟨t, ht, hfx, hfy⟩ := four_apart_mod_three (m := u - 4) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 4 ≤ u)] at hfy
      exact step_ray h₁ h₂ (by omega) hu (by omega) (by omega) ht hfx hfy hprev
  intro u hu _
  exact all_mod_three u hu

/-- Both hypotheses are also necessary for `OMA.R_oeis_a266191_R2.H2`. -/
theorem necessary (h : OMA.R_oeis_a266191_R2.H2) : H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro x hx _ B
    let k := B + 2
    have h4 : 4 ∣ 2 ^ k := by
      have hpow : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by unfold k; omega)
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hpow
    obtain ⟨q, hq⟩ := h4
    have hmod : ((2 ^ k + 1) * x) % 4 = 3 := by
      rw [hq, show (4 * q + 1) * x = 4 * (q * x) + x by ring, Nat.mul_add_mod, hx]
    have hge7 : 7 ≤ (2 ^ k + 1) * x := by
      have h2k : 4 ≤ 2 ^ k := by
        have hle : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hle
      have hx3 : 3 ≤ x := by omega
      have hmul : 5 * 3 ≤ (2 ^ k + 1) * x := Nat.mul_le_mul (by omega) hx3
      omega
    obtain ⟨j, n, hmem⟩ := h ((2 ^ k + 1) * x) hmod hge7
    exact ⟨k, j, n, by unfold k; omega, hmem⟩
  · intro x y _ hx hy hlt _ _ _ _ _ _
    exact h y hy (by omega)

end OMA.R_oeis_a266191_R2_H2_R1
