import OMAReductions.R_oeis_a391205_R1_H1_R2_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic


namespace OMA.A391205Odd

private theorem units_mem {n : ℕ} (h : n % 10 = 7) : 7 ∈ Nat.digits 10 n := by
  have hn : n ≠ 0 := by intro hn; simp [hn] at h
  rw [Nat.digits_eq_cons_digits_div (by decide) hn, h]
  exact List.mem_cons_self

theorem unit_cases (m : ℕ) (hm : m % 10 = 3 ∨ m % 10 = 7) :
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 (m ^ k) := by
  rcases hm with h3 | h7
  · refine ⟨3, by decide, units_mem ?_⟩
    have h : m ≡ 3 [MOD 10] := by simpa [Nat.ModEq] using h3
    have ht : (3 : ℕ)^3 ≡ 7 [MOD 10] := by decide
    exact (h.pow 3).trans ht
  · exact ⟨1, by decide, by simpa using units_mem h7⟩

end OMA.A391205Odd


namespace OMA.A391205

/-- A nonzero digit obtained by division and remainder occurs in the digit list. -/
theorem mem_digits_of_div_pow_mod {b n i digit : ℕ} (hb : 1 < b) (hd : 0 < digit)
    (h : n / b ^ i % b = digit) : digit ∈ Nat.digits b n := by
  induction i generalizing n with
  | zero =>
    have hn : n ≠ 0 := by
      intro hz
      simp [hz] at h
      omega
    rw [Nat.digits_eq_cons_digits_div hb hn]
    rw [show n % b = digit by simpa using h]
    exact List.mem_cons_self
  | succ i ih =>
    have hn : n ≠ 0 := by
      intro hz
      simp [hz] at h
      omega
    rw [Nat.digits_eq_cons_digits_div hb hn]
    exact List.mem_cons_of_mem _ (ih (n := n/b) (by
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h))

private theorem eighth_pow_mod_cube {B : ℕ} (hB : 8 ≤ B) :
    (B - 1)^8 ≡ 27 * B^2 + (B-8)*B + 1 [MOD B^3] := by
  rw [Nat.modEq_iff_dvd]
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
    Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.ofNat_sub hB,
    Int.ofNat_sub (show 1 ≤ B by omega)]
  push_cast
  let z : ℤ := B
  refine ⟨-(z^5 - 8*z^4 + 28*z^3 - 56*z^2 + 70*z - 56), ?_⟩
  dsimp [z]
  ring

private theorem quotient_mod_of_modEq {n r B C : ℕ} (hB : 0 < B)
    (h : n ≡ r [MOD B*C]) (hr : r < B*C) : n/B % C = r/B := by
  have hrDiv : r/B < C := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [mul_comm] using hr)
  have hrMod : n % (B*C) = r := (show n % (B*C) = r % (B*C) from h).trans (Nat.mod_eq_of_lt hr)
  have hn : n = r + B*(C*(n/(B*C))) := by
    calc
      _ = n % (B*C) + (B*C)*(n/(B*C)) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hrMod, mul_assoc]
  calc
    n/B % C = ((r + B*(C*(n/(B*C))))/B) % C := congrArg (fun m => m/B % C) hn
    _ = r/B := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.add_mod, Nat.mul_mod_right, add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt hrDiv]

/-- The third base-B digit of (B-1)^8 equals 27 for B ≥ 28. -/
theorem eighth_pow_third_block {B : ℕ} (hB : 28 ≤ B) :
    ((B-1)^8 / B^2) % B = 27 := by
  let n := (B-1)^8
  let r := 27 * B^2 + (B-8)*B + 1
  let low := (B-8)*B+1
  have he : r = low + B^2*27 := by dsimp [r, low]; ring
  have hB0 : 0 < B := by omega
  have hB2 : 0 < B^2 := by positivity
  have hlow : low < B^2 := by
    have hh : (B-8)*B + 8*B = B^2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 8 ≤ B), pow_two]
    dsimp [low]
    omega
  have hr : r < B^3 := calc
    _ = low + B^2*27 := he
    _ < B^2 + B^2*27 := Nat.add_lt_add_right hlow _
    _ = 28 * B^2 := by ring
    _ ≤ B * B^2 := Nat.mul_le_mul_right _ hB
    _ = B^3 := by ring
  have hrDiv : r/B^2 = 27 := by
    rw [he, Nat.add_mul_div_left _ _ hB2, Nat.div_eq_of_lt hlow, zero_add]
  have hMod : n ≡ r [MOD B^2*B] := by
    rw [← pow_succ]
    exact eighth_pow_mod_cube (by omega)
  exact (quotient_mod_of_modEq hB2 hMod (by rwa [← pow_succ])).trans hrDiv

theorem nines_hit (d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10^d-1)^k) := by
  by_cases h : d = 1
  · subst d
    exact ⟨3, by decide, by decide +kernel⟩
  · let B := (10:ℕ)^d
    have hB : 28 ≤ B := (by decide : 28 ≤ (10:ℕ)^2).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ d))
    have hten : 10 ∣ B := dvd_pow_self 10 (by omega : d ≠ 0)
    have hpow : (10:ℕ)^(2*d) = B^2 := by rw [mul_comm, pow_mul]
    refine ⟨8, by decide, mem_digits_of_div_pow_mod (i := 2*d) (by decide) (by decide) ?_⟩
    rw [hpow]
    change ((B-1)^8 / B^2) % 10 = 7
    have hblock := congrArg (· % 10) (eighth_pow_third_block hB)
    rwa [Nat.mod_mod_of_dvd _ hten] at hblock

/-- When the coefficient is small and ends in 1 or 9, the cube exhibits digit 7. -/
theorem small_one_or_nine_factor (d u : ℕ) (hd : 0 < d) (hsmall : 3*u < 10^d)
    (hu : u % 10 = 1 ∨ u % 10 = 9) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10^d*u-1)^k) := by
  let B := (10:ℕ)^d
  let low := 3*B*u-1
  let r := low+B^2*7
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hB2 : 0 < B^2 := by positivity
  have hu0 : 0 < u := by omega
  have hBu : 1 ≤ B*u := Nat.succ_le_of_lt (Nat.mul_pos hB0 hu0)
  have hlow0 : 1 ≤ 3*B*u := by rw [Nat.mul_assoc]; omega
  have hlow : low < B^2 := by
    have hmul := Nat.mul_lt_mul_of_pos_right (show 3*u < B from hsmall) hB0
    exact (Nat.sub_le _ _).trans_lt (by simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hmul)
  have hr : r < B^2*10 := calc
    _ < B^2 + B^2*7 := Nat.add_lt_add_right hlow _
    _ = B^2*8 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
  have hten : 10 ∣ B := dvd_pow_self 10 (by omega : d ≠ 0)
  obtain ⟨b, hb⟩ := hten
  have huMod : u^2 % 10 = 1 := by
    rw [Nat.pow_mod]
    rcases hu with hu | hu <;> rw [hu]
  have huSq : u^2 = 10*(u^2/10)+1 := by
    nth_rw 1 [← Nat.div_add_mod (u^2) 10]
    rw [huMod]
  have hMod : (B*u-1)^3 ≡ r [MOD B^2*10] := by
    rw [Nat.modEq_iff_dvd]
    dsimp [r, low]
    push_cast [Int.ofNat_sub hBu, Int.ofNat_sub hlow0]
    have huZ : (u:ℤ)^2 = 10*((u^2/10 : ℕ):ℤ)+1 := by exact_mod_cast huSq
    have hBZ : (B:ℤ) = 10*(b:ℤ) := by exact_mod_cast hb
    have haux : 7 + 3*(u:ℤ)^2 - (B:ℤ)*(u:ℤ)^3 =
        10*(3*((u^2/10 : ℕ):ℤ)+1-(b:ℤ)*(u:ℤ)^3) := by rw [huZ, hBZ]; ring
    refine ⟨3*((u^2/10 : ℕ):ℤ)+1-(b:ℤ)*(u:ℤ)^3, ?_⟩
    calc
      _ = (B:ℤ)^2*(7 + 3*(u:ℤ)^2 - (B:ℤ)*(u:ℤ)^3) := by ring
      _ = _ := by rw [haux]; ring
  have hpow : (10:ℕ)^(2*d) = B^2 := by rw [mul_comm, pow_mul]
  refine ⟨3, by decide, mem_digits_of_div_pow_mod (i := 2*d) (by decide) (by decide) ?_⟩
  rw [hpow]
  change ((B*u-1)^3 / B^2) % 10 = 7
  rw [quotient_mod_of_modEq hB2 hMod hr]
  dsimp [r]
  rw [Nat.add_mul_div_left _ _ hB2, Nat.div_eq_of_lt hlow, zero_add]

end OMA.A391205


namespace OMA.A391205Odd

private theorem pow_one_add_sq_zero {R : Type*} [CommRing R] {v : R} (hv : v^2 = 0)
    (k : ℕ) : (1+v)^k = 1 + (k : R)*v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 + ((k : R)+1)*v + k*v^2 := by ring
      _ = _ := by rw [hv, mul_zero, add_zero]

private theorem choose_even_factor_exponent (u : ℕ)
    (hu : u % 10 = 2 ∨ u % 10 = 4 ∨ u % 10 = 6 ∨ u % 10 = 8) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ Odd k ∧ k*u ≡ 8 [MOD 10] := by
  have h (k r : ℕ) (hr : u % 10 = r) (hk : k*r % 10 = 8) : k*u ≡ 8 [MOD 10] := by
    change (k*u) % 10 = 8 % 10
    rw [Nat.mul_mod k u, hr]
    have hr' : r % 10 = r := by rw [← hr, Nat.mod_mod]
    rw [← hr', ← Nat.mul_mod, hk]
  rcases hu with hu | hu | hu | hu
  · exact ⟨9, by decide, by decide, by decide, h 9 2 hu (by decide)⟩
  · exact ⟨7, by decide, by decide, by decide, h 7 4 hu (by decide)⟩
  · exact ⟨3, by decide, by decide, by decide, h 3 6 hu (by decide)⟩
  · exact ⟨1, by decide, by decide, by decide, h 1 8 hu (by decide)⟩

/-- When the coefficient of `10^d` has a nonzero even units digit, a small odd
power of `10^d * u - 1` has digit seven at position `d`. -/
theorem hit_even_factor {d u : ℕ} (hd : 0 < d)
    (hu : u % 10 = 2 ∨ u % 10 = 4 ∨ u % 10 = 6 ∨ u % 10 = 8) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10^d*u-1)^k) := by
  obtain ⟨k, hk, hk14, hodd, hku⟩ := choose_even_factor_exponent u hu
  refine ⟨k, hk, hk14, ?_⟩
  let B : ℕ := 10^d
  let M := B * 10
  have hB : 0 < B := by dsimp [B]; positivity
  have hu0 : 0 < u := by rcases hu with hu | hu | hu | hu <;> omega
  have hBu := Nat.mul_pos hB hu0
  have hnil : (B : ZMod M)^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, pow_two]
    apply Nat.mul_dvd_mul_left
    exact dvd_pow_self 10 hd.ne'
  have hm : ((B*u-1 : ℕ) : ZMod M) = -(1 + -(B : ZMod M)*(u : ZMod M)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ B*u), Nat.cast_mul, Nat.cast_one]
    ring
  have hv : (-(B : ZMod M)*(u : ZMod M))^2 = 0 := by
    rw [mul_pow, neg_sq, hnil, zero_mul]
  have hcast : ((B*(k*u) : ℕ) : ZMod M) = ((B*8 : ℕ) : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hku.mul_left' B)
  have hp : (((B*u-1)^k : ℕ) : ZMod M) = ((B*8-1 : ℕ) : ZMod M) := by
    rw [Nat.cast_pow, hm, hodd.neg_pow, pow_one_add_sq_zero hv]
    calc
      _ = ((B*(k*u) : ℕ) : ZMod M) - 1 := by push_cast; ring
      _ = _ := by rw [hcast, Nat.cast_sub (by omega : 1 ≤ B*8), Nat.cast_one]
  have hres := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hp
  rw [Nat.mod_eq_of_lt (by dsimp [M]; omega : B*8-1 < M)] at hres
  have hlen : d < (Nat.digits 10 ((B*u-1)^k)).length := by
    apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
    have hr : B ≤ B*8-1 := by omega
    exact hr.trans (hres ▸ Nat.mod_le ((B*u-1)^k) M)
  have hget : (Nat.digits 10 ((B*u-1)^k)).getD d 0 = 7 := by
    rw [Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
    change (B*u-1)^k / B % 10 = 7
    rw [← Nat.mod_mul_right_div_self, hres, show B*8-1 = (B-1)+B*7 by omega,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by omega : B-1 < B)]
  rw [List.getD_eq_getElem _ 0 hlen] at hget
  change 7 ∈ Nat.digits 10 ((B*u-1)^k)
  exact hget ▸ List.getElem_mem hlen

end OMA.A391205Odd

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R2_H1_R1.H3 := by
  refine ⟨OMA.A391205Odd.unit_cases, OMA.A391205.nines_hit, ?_⟩
  intro d u hd hu
  obtain ⟨k,_,hk,hhit⟩ := OMA.A391205Odd.hit_even_factor hd hu
  exact ⟨k,hk,hhit⟩
