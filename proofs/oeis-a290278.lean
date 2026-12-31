import OMAStatements.S_oeis_a290278
import Mathlib

open OMA.S_oeis_a290278

private lemma dstep (b q r : ℕ) (hb : 2 ≤ b) (hr : r < b) : d b (b * q + r) = d b q + r := by
  unfold d
  by_cases h : r = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [add_comm (b * q) r, Nat.digits_add b (by omega) r q hr (by tauto)]; simp [add_comm]

private lemma compl (b i : ℕ) (hb : 2 ≤ b) (hi : 0 < i) (hib : i ≤ b) :
    ∀ t x, x < i * b ^ t → d b x + d b (i * b ^ t - 1 - x) = t * (b - 1) + (i - 1) := fun t => by
  induction t with
  | zero =>
    intro x hx; simp only [pow_zero, mul_one] at hx ⊢
    have ds (y : ℕ) (hy : y < b) : d b y = y := by simpa [d] using dstep b 0 y hb hy
    rw [ds x (by omega), ds (i - 1 - x) (by omega)]; omega
  | succ t ih =>
    intro x hx
    have hxq : x / b < i * b ^ t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [pow_succ, ← mul_assoc] at hx; exact hx)
    have hr : x % b < b := Nat.mod_lt _ (by omega)
    have hc : i * b ^ (t + 1) - 1 - x = b * (i * b ^ t - 1 - x / b) + (b - 1 - x % b) := by
      rw [show i * b ^ (t + 1) = b * (i * b ^ t) by ring]
      obtain ⟨w, hw⟩ : ∃ w, i * b ^ t = x / b + 1 + w := ⟨i * b ^ t - (x / b + 1), by omega⟩
      rw [hw, show x / b + 1 + w - 1 - x / b = w by omega, show b * (x / b + 1 + w) = b * (x / b) + b + b * w by ring]
      have := Nat.div_add_mod x b; omega
    have h1 : d b x = d b (x / b) + x % b := by conv_lhs => rw [(Nat.div_add_mod x b).symm]; exact dstep b _ _ hb hr
    rw [hc, dstep b _ _ hb (by omega), h1, show (t + 1) * (b - 1) = t * (b - 1) + (b - 1) by ring]
    have := ih (x / b) hxq; omega

private lemma key (b i k n : ℕ) (hb : 2 ≤ b) (hi : i ∣ b) (hk : 0 < k) (hn : n ≤ b ^ k - 1) :
    d b (i * n) + d b (i * (b ^ k - 1 - n)) = k * (b - 1) := by
  obtain ⟨c, rfl⟩ := hi
  have hi0 : 0 < i := by rcases Nat.eq_zero_or_pos i with rfl | h; omega; exact h
  have hc0 : 0 < c := by rcases Nat.eq_zero_or_pos c with rfl | h; omega; exact h
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  set B := i * c with hB
  have hpow : B ^ (t + 1) = c * (i * B ^ t) := by rw [pow_succ, hB]; ring
  have hrc : n % c < c := Nat.mod_lt _ hc0
  have hq : n / c < i * B ^ t := (Nat.div_lt_iff_lt_mul hc0).mpr <| by
    have : B ^ (t + 1) = i * B ^ t * c := by rw [hpow]; ring
    have : 0 < B ^ (t + 1) := pow_pos (by omega) _; omega
  have hm : B ^ (t + 1) - 1 - n = c * (i * B ^ t - 1 - n / c) + (c - 1 - n % c) := by
    rw [hpow]
    obtain ⟨w, hw⟩ : ∃ w, i * B ^ t = n / c + 1 + w := ⟨i * B ^ t - (n / c + 1), by omega⟩
    rw [hw, show n / c + 1 + w - 1 - n / c = w by omega, show c * (n / c + 1 + w) = c * (n / c) + c + c * w by ring]
    have := Nat.div_add_mod n c; omega
  have hlt (r : ℕ) (hr : r < c) : i * r < B := hB ▸ Nat.mul_lt_mul_of_pos_left hr hi0
  have e1 : d B (i * n) = d B (n / c) + i * (n % c) := by
    have : i * n = B * (n / c) + i * (n % c) := by
      conv_lhs => rw [(Nat.div_add_mod n c).symm]
      rw [hB]; ring
    rw [this]; exact dstep B _ _ hb (hlt _ hrc)
  have e2 : d B (i * (B ^ (t + 1) - 1 - n)) = d B (i * B ^ t - 1 - n / c) + i * (c - 1 - n % c) := by
    rw [show i * (B ^ (t + 1) - 1 - n) = B * (i * B ^ t - 1 - n / c) + i * (c - 1 - n % c) by rw [hm, hB]; ring]
    exact dstep B _ _ hb (hlt _ (by omega))
  have hiB : i ≤ B := Nat.le_mul_of_pos_right i hc0
  have h3 := compl B i hb hi0 hiB t (n / c) hq
  have e5 : i * (n % c) + i * (c - 1 - n % c) = B - i := by
    rw [← Nat.mul_add, hB, show n % c + (c - 1 - n % c) = c - 1 by omega, Nat.mul_sub, mul_one]
  rw [e1, e2, show (t + 1) * (B - 1) = t * (B - 1) + (B - 1) by ring]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a290278.main := fun b i j k n hb hi hj hk hn => by
  have := key b i k n hb hi hk hn; have := key b j k n hb hj hk hn; omega
