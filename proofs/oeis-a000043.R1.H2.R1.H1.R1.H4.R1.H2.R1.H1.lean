import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Step oeis-a000043.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000043.R1.H2.R1.H1.R1.H4.R1.H2.R1
-- Credit: @huurou

-- 指数ビット長(fuel)に対する構造的再帰で a ^ e % m を計算する
private def powMod (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let half := powMod a m fuel (e / 2)
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m

private theorem powMod_eq (a m : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → powMod a m fuel e = a ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this
    simp [powMod]
  | fuel + 1, e, he => by
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powMod, powMod_eq a m fuel (e / 2) hhalf]
    have hsq : (a ^ (e / 2) % m) * (a ^ (e / 2) % m) % m = a ^ (2 * (e / 2)) % m := by
      rw [← Nat.mul_mod, ← pow_add, ← two_mul]
    rw [hsq]
    split_ifs with h
    · have heq : e = 2 * (e / 2) := by omega
      rw [← heq]
    · calc
        a ^ (2 * (e / 2)) % m * a % m = (a ^ (2 * (e / 2)) * a) % m := by
          simp only [Nat.mul_mod, Nat.mod_mod]
        _ = a ^ (2 * (e / 2) + 1) % m := by rw [← pow_succ]
        _ = a ^ e % m := by
          congr 2
          omega

-- n に対する構造的再帰で a ^ (2 ^ n - 1) % m を計算する
private def powTwoSubOneMod (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 =>
    let r := powTwoSubOneMod a m n
    (r * r % m * a) % m

private theorem powTwoSubOneMod_eq (a m : ℕ) :
    ∀ n : ℕ, powTwoSubOneMod a m n = a ^ (2 ^ n - 1) % m
  | 0 => by simp [powTwoSubOneMod]
  | n + 1 => by
    simp only [powTwoSubOneMod, powTwoSubOneMod_eq a m n]
    have hpow : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + (2 ^ n - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    rw [hpow, pow_add, pow_add, pow_one]
    simp only [Nat.mul_mod, Nat.mod_mod]

private theorem pow_two_sub_two_mod (a m k : ℕ) (hk : 1 ≤ k) :
    a ^ (2 ^ k - 2) % m =
      (powTwoSubOneMod a m (k - 1) * powTwoSubOneMod a m (k - 1)) % m := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hexp : 2 ^ (n + 1) - 2 = (2 ^ n - 1) + (2 ^ n - 1) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  simp only [Nat.add_sub_cancel]
  rw [hexp, pow_add, Nat.mul_mod, ← powTwoSubOneMod_eq]

set_option maxRecDepth 4000 in
private theorem only_341 :
    ∀ k : Fin 603,
      301 < k.val → k.val % 2 = 1 → k.val % 3 ≠ 0 →
      powMod 2 k.val 10 k.val = 2 → k.val ≠ 341 → k.val.Prime := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem mod_341_ne_one :
    (powTwoSubOneMod (341 - 1) (2 ^ 31 - 1) (341 - 1) *
      powTwoSubOneMod (341 - 1) (2 ^ 31 - 1) (341 - 1)) % (2 ^ 31 - 1) ≠ 1 % (2 ^ 31 - 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro k hlo hhi hodd hnotprime hnot3 _ hdvd _ hprime _
  have h2le : 2 ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  have h2mod : 2 ^ k % k = 2 := by
    rcases hdvd with ⟨q, hq⟩
    have heq : 2 ^ k = k * q + 2 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hpow : powMod 2 k 10 k = 2 := by
    rw [powMod_eq 2 k 10 k (by omega), h2mod]
  have hk341 : k = 341 := by
    by_contra hne
    exact hnotprime (only_341 ⟨k, by omega⟩ hlo (Nat.odd_iff.mp hodd)
      (fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)) hpow hne)
  have h31dvd : 31 ∣ k := by
    rw [hk341]
    decide
  have h31 := (hprime 31 (by decide) h31dvd).2
  rw [Nat.ModEq, pow_two_sub_two_mod (k - 1) (2 ^ 31 - 1) k (by omega)] at h31
  subst hk341
  exact mod_341_ne_one h31
