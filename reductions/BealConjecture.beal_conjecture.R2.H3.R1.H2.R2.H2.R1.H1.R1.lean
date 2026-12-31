import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
Apply the local coprime power extraction to the linear and quadratic factors
of the difference of cubes. Completing the square gives the corresponding
norm equation. The power-of-two base and the local restrictions give more
information than the norm equation on its own.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H1_R1

private theorem fifth_factor {x y b : ℕ} (hc : x.Coprime y) (he : x * y = b ^ 5) :
    ∃ s, x = s ^ 5 := by
  refine exists_eq_pow_of_mul_eq_pow ?_ he
  rw [Nat.isUnit_iff, gcd_eq_nat_gcd]
  exact hc

private theorem fifth_factors {x y b : ℕ} (hb : 0 < b) (hc : x.Coprime y)
    (he : x * y = b ^ 5) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ x = s ^ 5 ∧ y = t ^ 5 ∧ b = s * t ∧ s.Coprime t := by
  obtain ⟨s, hs⟩ := fifth_factor hc he
  obtain ⟨t, ht⟩ := fifth_factor hc.symm (by rwa [mul_comm])
  have hb' : b = s * t := by
    apply Nat.pow_left_injective (by decide : 5 ≠ 0)
    change b ^ 5 = (s * t) ^ 5
    rw [mul_pow, ← hs, ← ht, he]
  have hpos : 0 < s * t := hb' ▸ hb
  have hst : s.Coprime t := by
    rw [hs, ht] at hc
    exact (hc.coprime_dvd_left (dvd_pow_self _ (by decide))).coprime_dvd_right
      (dvd_pow_self _ (by decide))
  exact ⟨s, t, Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos, hs, ht, hb', hst⟩

private theorem difference_descent {a b x : ℕ} (hb : 0 < b) (hle : a < x)
    (hxa : x.Coprime a) (he : a ^ 3 + b ^ 5 = x ^ 3) :
    (∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s.Coprime t ∧ ¬ 3 ∣ s ∧ x = a + s ^ 5 ∧ b = s * t ∧
      4 * t ^ 5 = s ^ 10 + 3 * (2 * a + s ^ 5) ^ 2) ∨
    (∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s.Coprime t ∧ ¬ 3 ∣ t ∧ x = a + 81 * s ^ 5 ∧ b = 3 * s * t ∧
      4 * t ^ 5 = 2187 * s ^ 10 + (2 * a + 81 * s ^ 5) ^ 2) := by
  let d := x - a
  let Q := 3 * a ^ 2 + 3 * a * d + d ^ 2
  have hx : x = a + d := by dsimp [d]; omega
  have hda : d.Coprime a := by
    rw [hx, add_comm, Nat.coprime_add_self_left] at hxa
    exact hxa
  have hexpand : x ^ 3 = a ^ 3 + d * Q := by
    rw [hx]
    dsimp only [Q]
    ring
  have hprod : d * Q = b ^ 5 := by omega
  have hnorm : 4 * Q = 3 * (2 * a + d) ^ 2 + d ^ 2 := by dsimp only [Q]; ring
  by_cases h3 : 3 ∣ d
  · obtain ⟨j, hj⟩ := h3
    let T := a ^ 2 + a * d + 3 * j ^ 2
    have hQ : Q = 3 * T := by dsimp only [Q,T]; rw [hj]; ring
    have h3a : Nat.Coprime 3 a := hda.coprime_dvd_left ⟨j, hj⟩
    have hja : j.Coprime a :=
      hda.coprime_dvd_left (show j ∣ d from ⟨3, by rw [hj, mul_comm]⟩)
    have h3T : Nat.Coprime 3 T := by
      have hT : T = a ^ 2 + 3 * (a * j + j ^ 2) := by dsimp only [T]; rw [hj]; ring
      rw [hT, Nat.coprime_add_mul_left_right]
      exact h3a.pow_right 2
    have hjT : j.Coprime T := by
      have hT : T = a ^ 2 + j * (3 * a + 3 * j) := by dsimp only [T]; rw [hj]; ring
      rw [hT, Nat.coprime_add_mul_left_right]
      exact hja.pow_right 2
    have hdT : d.Coprime T := by rw [hj]; exact h3T.mul_left hjT
    have hprod' : (3 * d) * T = b ^ 5 := by
      calc
        (3 * d) * T = d * (3 * T) := by ring
        _ = b ^ 5 := by rwa [← hQ]
    obtain ⟨n, t, hn, ht, hnc, htc, hbt, hnt⟩ := fifth_factors hb (h3T.mul_left hdT) hprod'
    have h3n : 3 ∣ n := (by decide : Nat.Prime 3).dvd_of_dvd_pow ⟨d, hnc.symm⟩
    obtain ⟨s, hns⟩ := h3n
    have hd : d = 81 * s ^ 5 := by rw [hns, mul_pow] at hnc; omega
    have h3t : ¬ 3 ∣ t := by
      intro h
      have hT : 3 ∣ T := by rw [htc]; exact dvd_pow h (by decide : 5 ≠ 0)
      exact (by decide : ¬ Nat.Coprime 3 3) (h3T.coprime_dvd_right hT)
    right
    have hst : s.Coprime t := hnt.coprime_dvd_left ⟨3, by rw [hns, mul_comm]⟩
    refine ⟨s, t, by omega, ht, hst, h3t, by rwa [hd] at hx, by rwa [hns] at hbt, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [hQ, hd, htc] at hnorm
    linear_combination hnorm
  · have hd3 : d.Coprime 3 := by
      rw [Nat.coprime_comm]
      exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3
    have hdQ : d.Coprime Q := by
      have hQ : Q = 3 * a ^ 2 + d * (3 * a + d) := by dsimp only [Q]; ring
      rw [hQ, Nat.coprime_add_mul_left_right]
      exact hd3.mul_right (hda.pow_right 2)
    obtain ⟨s, t, hs, ht, hsd, htQ, hbt, hst⟩ := fifth_factors hb hdQ hprod
    have h3s : ¬ 3 ∣ s := by
      intro h
      apply h3
      rw [hsd]
      exact dvd_pow h (by decide : 5 ≠ 0)
    left
    refine ⟨s, t, hs, ht, hst, h3s, by rwa [hsd] at hx, hbt, ?_⟩
    rw [hsd, htQ] at hnorm
    linear_combination hnorm

private theorem residue_nine :
    ∀ a b : ZMod 9, (a.val + b.val) % 3 = 2 → a ^ 3 + b ^ 5 = -1 →
      (a.val % 3 = 0 ∧ b.val = 8) ∨ (a.val % 3 = 1 ∧ b.val = 4) ∨
      (a.val % 3 = 2 ∧ b.val % 3 = 0) := by decide

private theorem modulo_nine {a b k : ℕ} (hk : k % 2 = 1)
    (hab : (a + b) % 3 = 2) (he : a ^ 3 + b ^ 5 = (2 ^ k) ^ 3) :
    (a % 3 = 0 ∧ b % 9 = 8) ∨ (a % 3 = 1 ∧ b % 9 = 4) ∨ (a % 3 = 2 ∧ 3 ∣ b) := by
  have hmod : ((a : ZMod 9).val + (b : ZMod 9).val) % 3 = 2 := by
    simp only [ZMod.val_natCast]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), ← Nat.add_mod, hab]
  have hz : (a : ZMod 9) ^ 3 + (b : ZMod 9) ^ 5 = ((2 : ZMod 9) ^ k) ^ 3 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun a : ℕ => (a : ZMod 9)) he
  have hodd := Nat.odd_iff.mpr hk
  rw [pow_right_comm, show (2 : ZMod 9) ^ 3 = -1 by decide, hodd.neg_pow, one_pow] at hz
  simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),
    Nat.dvd_iff_mod_eq_zero] using residue_nine a b hmod hz

private theorem twice_power_mod_three {k : ℕ} (hk : k % 2 = 1) : 2 ^ k % 3 = 2 := by
  have hc : (2 : ZMod 3) ^ k = 2 := by
    have hodd := Nat.odd_iff.mpr hk
    rw [show (2 : ZMod 3) = -1 by decide, hodd.neg_pow, one_pow]
  have hh : (((2 : ℕ) ^ k : ℕ) : ZMod 3) = 2 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
  simpa only [ZMod.val_natCast, show (2 : ZMod 3).val = 2 by decide] using congrArg ZMod.val hh

-- Prime-residue restriction from the local dyadic height theorem.
private theorem prime_dvd_dyadic_height_of_nonpower {r a b q k ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hdiv : r ∣ ℓ - 1)
    (h2 : (2 : ZMod ℓ) ^ ((ℓ - 1) / r) ≠ 1)
    (hq : 0 < q) (hb : ℓ ∣ b) (he : a ^ r + b ^ q = 2 ^ k) : r ∣ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdegree : r * ((ℓ - 1) / r) = ℓ - 1 := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
    have hℓ2 := hℓ.two_le
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hdiv
    omega
  have hb0 : (b : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff b ℓ).mpr hb
  have hc := congrArg (fun n : ℕ => (n : ZMod ℓ)) he
  push_cast at hc
  rw [hb0, zero_pow hq.ne', add_zero] at hc
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro ha
    rw [ha, zero_pow hr.ne_zero] at hc
    exact pow_ne_zero k htwo hc.symm
  have horder : orderOf ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) = r := by
    apply orderOf_eq_prime _ h2
    rw [← pow_mul, mul_comm, hdegree]
    exact ZMod.pow_card_sub_one_eq_one htwo
  have hpower : ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) ^ k = 1 := by
    rw [pow_right_comm, ← hc, ← pow_mul, hdegree]
    exact ZMod.pow_card_sub_one_eq_one ha0
  exact horder ▸ orderOf_dvd_of_pow_eq_one hpower

/-- The cubic difference is prime to three, with a fifth-power norm equation. -/
def H1 : Prop :=
  ∀ a k s t : ℕ, 1 < a → a % 2 = 1 → 0 < s → 0 < t → s.Coprime t → ¬ 3 ∣ s →
    9 ≤ k → k % 2 = 1 → 2 ^ k = a + s ^ 5 →
    1 < s * t → (s * t) % 2 = 1 → a.Coprime (s * t) →
    (a + s * t) % 3 = 2 → a % 8 + (s * t) % 8 = 8 →
    (a ^ 3 + (s * t) ^ 5) % 512 = 0 →
    (¬ 5 ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    ((a % 3 = 0 ∧ (s * t) % 9 = 8) ∨ (a % 3 = 1 ∧ (s * t) % 9 = 4)) →
    4 * t ^ 5 ≠ s ^ 10 + 3 * (2 * a + s ^ 5) ^ 2

/-- The cubic difference is divisible by three, with the divided norm equation. -/
def H2 : Prop :=
  ∀ a k s t : ℕ, 1 < a → a % 2 = 1 → 0 < s → 0 < t → s.Coprime t → ¬ 3 ∣ t →
    9 ≤ k → k % 2 = 1 → 2 ^ k = a + 81 * s ^ 5 →
    1 < 3 * s * t → (3 * s * t) % 2 = 1 → a.Coprime (3 * s * t) →
    (a + 3 * s * t) % 3 = 2 → a % 8 + (3 * s * t) % 8 = 8 →
    (a ^ 3 + (3 * s * t) ^ 5) % 512 = 0 →
    (¬ 5 ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    a % 3 = 2 →
    4 * t ^ 5 ≠ 2187 * s ^ 10 + (2 * a + 81 * s ^ 5) ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 a b k ha hb hao hbo hab hk hko hsum h8 h512 he
  have hres (hk5 : ¬ 5 ∣ k) (ℓ : ℕ) (hℓ : ℓ.Prime) (haℓ : ℓ ∣ a)
      (hdeg : 5 ∣ ℓ - 1) : (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1 := by
    by_contra h
    have hpow : b ^ 5 + a ^ 3 = 2 ^ (3 * k) := by
      rw [Nat.add_comm]
      simpa only [← pow_mul, Nat.mul_comm k 3] using he
    have hdiv := prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 5) hℓ hdeg h (by decide) haℓ hpow
    omega
  have hlt : a < 2 ^ k := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    have := pow_pos (by omega : 0 < b) 5
    omega
  have hco : (2 ^ k).Coprime a := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hao)).pow_left k
  have hmod := modulo_nine hko hsum he
  rcases difference_descent (by omega) hlt hco he with
    ⟨s,t,hs,ht,hst,h3,hk',hb',hN⟩ | ⟨s,t,hs,ht,hst,h3,hk',hb',hN⟩
  · have hndvd : ¬ 3 ∣ b := by
      intro hdvd
      have hx3 := twice_power_mod_three hko
      rw [hk', Nat.add_mod a (s ^ 5) 3] at hx3
      have hs3 : 3 ∣ s ^ 5 := by
        rw [Nat.add_mod a b 3, Nat.mod_eq_zero_of_dvd hdvd] at hsum
        omega
      exact h3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow hs3)
    have hr : (a % 3 = 0 ∧ b % 9 = 8) ∨ (a % 3 = 1 ∧ b % 9 = 4) := by
      rcases hmod with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hndvd h.2).elim
    subst b
    exact h1 a k s t ha hao hs ht hst h3 hk hko hk' hb hbo hab hsum h8 h512 hres hr hN
  · subst b
    have hr : a % 3 = 2 := by
      have hdvd : 3 ∣ 3 * s * t := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd] at hsum
      omega
    exact h2 a k s t ha hao hs ht hst h3 hk hko hk' hb hbo hab hsum h8 h512 hres hr hN

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H1_R1
