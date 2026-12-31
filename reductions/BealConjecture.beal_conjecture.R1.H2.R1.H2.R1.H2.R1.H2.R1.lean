import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Cylonyx

/-!
Square extraction in the unramified branch for variable prime exponent.
The cofactor is congruent to the first-order coefficient modulo the full
linear difference. Its being a square gives the two allowed residues of
the prime modulo sixteen. The linear factor itself gives a sum of two
squares for the output base.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem square_factor {a b v : ℕ} (hc : a.Coprime b) (he : a * b = v ^ 2) :
    ∃ s, a = s ^ 2 := by
  refine exists_eq_pow_of_mul_eq_pow ?_ he
  rw [Nat.isUnit_iff, gcd_eq_nat_gcd]
  exact hc

private theorem first_order (x d n : ℕ) :
    ∃ R : ℕ, (x + d) ^ (n + 1) = x ^ (n + 1) + (n + 1) * x ^ n * d + d ^ 2 * R := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨(n + 1) * x ^ n + (x + d) * R, ?_⟩
      rw [pow_succ (x + d) (n + 1), hR, pow_succ x (n + 1), pow_succ x n]
      ring

private theorem cofactor_linear {u w p Q : ℕ} (hp : 0 < p) (hw : u ^ 2 < w)
    (he : (w - u ^ 2) * Q = w ^ p - (u ^ 2) ^ p) :
    ∃ R, Q = p * (u ^ 2) ^ (p - 1) + (w - u ^ 2) * R := by
  let d := w - u ^ 2
  have hwu : w = u ^ 2 + d := by dsimp [d]; omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨R, hR⟩ := first_order (u ^ 2) d n
  refine ⟨R, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by dsimp [d]; omega : 0 < d)
  change d * Q = d * ((n + 1) * (u ^ 2) ^ n + d * R)
  change d * Q = w ^ (n + 1) - (u ^ 2) ^ (n + 1) at he
  have hpoly : w ^ (n + 1) = (u ^ 2) ^ (n + 1) + d * ((n + 1) * (u ^ 2) ^ n + d * R) := by
    rw [hwu, hR]
    ring
  omega

private theorem odd_fourth :
    ∀ z : ZMod 16, z.val % 2 = 1 → z ^ 4 = 1 := by decide

private theorem odd_square :
    ∀ z : ZMod 16, z.val % 2 = 1 → (z ^ 2).val = 1 ∨ (z ^ 2).val = 9 := by decide

private theorem cofactor_residue {u t p : ℕ}
    (hu : u % 2 = 1) (ht : t % 2 = 1) (hp : Odd p)
    (hmod : (t ^ 2) ^ p ≡ p * (u ^ 2) ^ (p - 1) [MOD 16]) :
    (p % 16 = 1 ∧ t ^ 2 % 16 = 1) ∨ (p % 16 = 9 ∧ t ^ 2 % 16 = 9) := by
  have hu' : (u : ZMod 16).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using hu
  have ht' : (t : ZMod 16).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using ht
  have hcast : ((t : ZMod 16) ^ 2) ^ p = (p : ZMod 16) * ((u : ZMod 16) ^ 2) ^ (p - 1) := by
    simpa only [Nat.cast_pow, Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  obtain ⟨j, hj⟩ := hp
  have square_square (z : ZMod 16) (hz : z.val % 2 = 1) : (z ^ 2) ^ 2 = 1 := by
    calc
      (z ^ 2) ^ 2 = z ^ (2 * 2) := (pow_mul _ _ _).symm
      _ = 1 := odd_fourth z hz
  have huP : ((u : ZMod 16) ^ 2) ^ (p - 1) = 1 := by
    rw [show p - 1 = 2 * j by omega, pow_mul _ 2 j, square_square _ hu', one_pow]
  have htP : ((t : ZMod 16) ^ 2) ^ p = (t : ZMod 16) ^ 2 := by
    rw [hj, pow_succ, pow_mul _ 2 j, square_square _ ht', one_pow, one_mul]
  rw [huP, htP, mul_one] at hcast
  have htmod : t ^ 2 % 16 = p % 16 := by
    have h : (((t ^ 2 : ℕ) : ZMod 16)) = (p : ZMod 16) := by
      simpa only [Nat.cast_pow] using hcast
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have hres : t ^ 2 % 16 = 1 ∨ t ^ 2 % 16 = 9 := by
    have h := odd_square _ ht'
    rw [← Nat.cast_pow, ZMod.val_natCast] at h
    exact h
  omega

/-- The cofactor square and the repeated prime are both one modulo sixteen. -/
def H1 : Prop :=
  ∀ p u w k s t : ℕ, p.Prime → 17 ≤ p → p % 16 = 1 → t ^ 2 % 16 = 1 →
    1 ≤ k → 0 < u → 0 < s → 1 < t → 17 ≤ w →
    u % 2 = 1 → (s * t) % 2 = 1 → w % 2 = 1 →
    u.Coprime (s * t) → u.Coprime w → (s * t).Coprime w →
    w % 8 = 1 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    16 ∣ w - u ^ 2 → w % 16 = u ^ 2 % 16 → ¬ p ∣ w - u ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    w = u ^ 2 + (2 ^ (p * k - 3) * s ^ p) ^ 2 →
    (t ^ 2) ^ p ≡ p * (u ^ 2) ^ (p - 1) [MOD 2 ^ (2 * p * k - 6)] →
    (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * ((s * t) ^ 2) ^ p ≠ w ^ p

/-- The cofactor square and the repeated prime are both nine modulo sixteen. -/
def H2 : Prop :=
  ∀ p u w k s t : ℕ, p.Prime → 41 ≤ p → p % 16 = 9 → t ^ 2 % 16 = 9 →
    1 ≤ k → 0 < u → 0 < s → 1 < t → 17 ≤ w →
    u % 2 = 1 → (s * t) % 2 = 1 → w % 2 = 1 →
    u.Coprime (s * t) → u.Coprime w → (s * t).Coprime w →
    w % 8 = 1 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    16 ∣ w - u ^ 2 → w % 16 = u ^ 2 % 16 → ¬ p ∣ w - u ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    w = u ^ 2 + (2 ^ (p * k - 3) * s ^ p) ^ 2 →
    (t ^ 2) ^ p ≡ p * (u ^ 2) ^ (p - 1) [MOD 2 ^ (2 * p * k - 6)] →
    (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * ((s * t) ^ 2) ^ p ≠ w ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p u v w k hp hp7 hk hu hv hw huo hvo hwo huv huw hvw h8 hws hlt h17 hd16 h16 hnp
    hex he
  obtain ⟨a,b,ha,hb,hab,hd,hpow,hv2,hbs⟩ := hex
  obtain ⟨s,hs⟩ := square_factor hab hv2.symm
  obtain ⟨t,ht⟩ := square_factor hab.symm (by rw [mul_comm, ← hv2])
  have hv' : v = s * t := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change v ^ 2 = (s * t) ^ 2
    rw [mul_pow, ← hs, ← ht, hv2]
  have hcofactor : (w - u ^ 2) * b ^ p = w ^ p - (u ^ 2) ^ p := by rw [hd,hpow]
  obtain ⟨R,hQ⟩ := cofactor_linear hp.pos hlt hcofactor
  have hcong {M : ℕ} (hM : M ∣ w - u ^ 2) : (t ^ 2) ^ p ≡ p * (u ^ 2) ^ (p - 1) [MOD M] := by
    rw [← ht, hQ]
    have hzero : (w - u ^ 2) * R ≡ 0 [MOD M] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hM R)
    simpa only [add_zero] using (Nat.ModEq.refl (p * (u ^ 2) ^ (p - 1))).add hzero
  have hcong_full := hcong (show 2 ^ (2 * p * k - 6) ∣ w - u ^ 2 by rw [hd]; exact dvd_mul_right _ _)
  have htodd : t % 2 = 1 := by
    rw [hv', Nat.mul_mod s t 2] at hvo
    have h : t % 2 < 2 := Nat.mod_lt _ (by decide)
    by_contra h'
    have hz : t % 2 = 0 := by omega
    simp [hz] at hvo
  have hres := cofactor_residue huo htodd (hp.odd_of_ne_two (by omega)) (hcong hd16)
  have hp9 : p ≠ 9 := by
    intro hp9
    norm_num [hp9] at hp
  have hp17 : 17 ≤ p := by omega
  have hpk : 3 ≤ p * k := by
    have h := Nat.mul_le_mul_left p hk
    omega
  have hnorm : w = u ^ 2 + (2 ^ (p * k - 3) * s ^ p) ^ 2 := by
    have hd' : w - u ^ 2 = (2 ^ (p * k - 3) * s ^ p) ^ 2 := by
      have hE : 2 * p * k - 6 = (p * k - 3) * 2 := by
        rw [Nat.mul_assoc 2 p k]
        omega
      rw [hd, hs, hE, pow_mul, mul_pow, pow_right_comm s 2 p]
    omega
  have hts : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
    intro q hq hqt
    apply hbs q hq
    rw [ht]
    exact dvd_pow hqt (by decide : 2 ≠ 0)
  have hs0 : 0 < s := by by_contra! h; simp [show s = 0 by omega] at hs; omega
  have ht1 : 1 < t := by
    rw [ht] at hb
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by simpa using hb)
  subst v
  rcases hres with ⟨hp16,ht16⟩ | ⟨hp16,ht16⟩
  · exact h1 p u w k s t hp hp17 hp16 ht16 hk hu hs0 ht1 h17 huo hvo hwo huv huw hvw h8 hws
      hd16 h16 hnp hts hnorm hcong_full he
  · have hp41 : 41 ≤ p := by
      by_contra! h
      have hp25 : p = 25 := by omega
      norm_num [hp25] at hp
    exact h2 p u w k s t hp hp41 hp16 ht16 hk hu hs0 ht1 h17 huo hvo hwo huv huw hvw h8 hws
      hd16 h16 hnp hts hnorm hcong_full he

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
