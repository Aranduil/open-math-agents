import OMAReductions.R_mse_5097283_R2_H2_R1

-- Reduction mse-5097283.R2.H2.R1.H2.R1 of step mse-5097283.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
A small positive complement at n propagates to a run of ones in the
binary digits of 3^(10t) whenever 9t ≤ n < 10t. A single zero in that
run rules out a whole interval. The finite certificate below covers
11001 through 10485759.

Above that range we can fit a full block of 2^k consecutive rows t
into the propagation interval. The two hypotheses concern only total
digit counts in such blocks. Positions are numbered from zero.
-/

namespace OMA.R_mse_5097283_R2_H2_R1_H2_R1

/-- Over the whole block, more than 40 percent of bits in [4t, 7t) are ones. -/
def H1 : Prop :=
  ∀ k a : ℕ, 15 ≤ k → 33 ≤ a → a ≤ 64 →
    let I := Finset.Ico (a * 2^k) ((a+1) * 2^k)
    6 * (∑ t ∈ I, t) <
      5 * (∑ t ∈ I, ∑ j ∈ Finset.Ico (4*t) (7*t), 3^(10*t) / 2^j % 2)

/-- Over the whole block, fewer than 64 percent of bits in [4t, 9t) are ones. -/
def H2 : Prop :=
  ∀ k a : ℕ, 15 ≤ k → 33 ≤ a → a ≤ 64 →
    let I := Finset.Ico (a * 2^k) ((a+1) * 2^k)
    5 * (∑ t ∈ I, ∑ j ∈ Finset.Ico (4*t) (9*t), 3^(10*t) / 2^j % 2) <
      16 * (∑ t ∈ I, t)

lemma gap_repr (n : ℕ) :
    ∃ m : ℕ, 3^(n+1) + (2^n - 3^(n+1) % 2^n) = 2^n*m := by
  refine ⟨3^(n+1) / 2^n + 1, ?_⟩
  have hp : 0 < (2:ℕ)^n := by positivity
  have hr := Nat.mod_lt (3^(n+1)) hp
  have hq := Nat.mod_add_div (3^(n+1)) (2^n)
  rw [mul_add, mul_one]
  omega

/-- Adding a positive number at most 2^j reaches a multiple of 2^(j+1). -/
lemma high_digit (x j e : ℕ) (he : 0 < e) (hle : e ≤ 2^j)
    (hd : 2^(j+1) ∣ x+e) : x / 2^j % 2 = 1 := by
  have hp : 0 < (2:ℕ)^j := by positivity
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [pow_succ] at hm
  have hx : x % (2^j*2) + e = 2^j*2 := by
    have ht := Nat.mod_lt x (by positivity : 0 < 2^j*2)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : e < 2^j*2)] at hm
    rcases lt_or_ge (x % (2^j*2) + e) (2^j*2) with h | h
    · rw [Nat.mod_eq_of_lt h] at hm
      omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hm
      omega
  rw [← Nat.mod_mul_right_div_self]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Multiplying by 3^(10t-n-1) preserves the congruence modulo 2^n.
Since 3^10 < 2^16, the scaled complement is smaller than 2^(7t). -/
lemma high_band (n t d m : ℕ) (hl : 9*t ≤ n) (hu : n < 10*t)
    (hd : 0 < d) (hm : 3^(n+1) + d = 2^n*m) (hf : d*2^n < 3^n) :
    ∀ j ∈ Finset.Ico (7*t) (9*t), 3^(10*t) / 2^j % 2 = 1 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ 10*t by omega)
  have hsmall : 3^k*d < 2^(7*t) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^n)
    rw [mul_assoc]
    calc
      _ < 3^k*3^n := Nat.mul_lt_mul_of_pos_left hf (by positivity)
      _ ≤ 3^(10*t) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2^(16*t) := by rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide) _
      _ ≤ 2^(7*t)*2^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  apply high_digit _ j (3^k*d) (by positivity)
    (hsmall.le.trans (Nat.pow_le_pow_right (by decide) hj₁))
  apply dvd_trans (Nat.pow_dvd_pow 2 (show j+1 ≤ n by omega))
  rw [hk, pow_add, mul_comm (3^(n+1)), ← mul_add, hm]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Each listed offset i tests bit 7t+i for t = ceil(b/10). A zero
lowers the strict upper bound b on a possible exception to 9t. -/
lemma cover_rows (n : ℕ)
    (h : ∀ t, 9*t ≤ n → n < 10*t → ∀ j ∈ Finset.Ico (7*t) (9*t),
      3^(10*t) / 2^j % 2 = 1)
    (L : List ℕ) (u : ℕ) (hu : n < u) :
    n < L.foldl (fun b i =>
      let t := (b+9)/10
      if i < 2*t ∧ 3^(10*t) / 2^(7*t+i) % 2 = 0 then 9*t else b) u := by
  induction L generalizing u with
  | nil => exact hu
  | cons i L ih =>
    rw [List.foldl_cons]
    apply ih
    dsimp only
    split
    · next htest =>
        by_contra! hn
        have hh := h ((u+9)/10) hn (by omega) (7*((u+9)/10)+i)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        exact Nat.zero_ne_one (htest.2.symm.trans hh)
    · exact hu

/-- The kernel checks each offset and the resulting upper bound. -/
lemma checked_range (n : ℕ) (hn : 11000 < n) (hu : n < 10485760) :
    3^n ≤ (2^n - (3^(n+1) % 2^n))*2^n := by
  by_contra! hf
  obtain ⟨m, hm⟩ := gap_repr n
  have hd := Nat.sub_pos_of_lt (Nat.mod_lt (3^(n+1)) (by positivity : 0 < 2^n))
  let L : List ℕ :=
    [0,2,0,0,3,0,0,2,2,0,0,1,0,0,1,2,1,2,0,1,1,0,0,1,0,0,2,0,0,1,0,0,3,
     0,3,0,0,1,0,0,0,5,4,0,0,4,2,1,0,0,1,1,0,1,2,1,0,0,0,0,0,0,0,0,3,0]
  have h := cover_rows n (fun t hl hu' => high_band n t _ m hl hu' hd hm hf) L _ hu
  apply (Nat.not_lt_of_ge (Nat.le_of_lt hn))
  exact h.trans_le (by unfold L; decide +kernel)

/-- For 320B ≤ n < 640B take the block just past n/10. -/
lemma window (n B : ℕ) (hb : 0 < B) (hl : 320 * B ≤ n) (hu : n < 640 * B) :
    ∃ a : ℕ, 33 ≤ a ∧ a ≤ 64 ∧
      ∀ t ∈ Finset.Ico (a*B) ((a+1)*B), 9*t ≤ n ∧ n < 10*t := by
  have hlo := (Nat.le_div_iff_mul_le hb).mpr hl
  have hhi := (Nat.div_lt_iff_lt_mul hb).mpr hu
  let a := n / B / 10 + 1
  refine ⟨a, by unfold a; omega, by unfold a; omega, ?_⟩
  have h1 : 9*(a+1)*B ≤ n := (Nat.le_div_iff_mul_le hb).mp (by unfold a; omega)
  have h2 : n < 10*a*B := (Nat.div_lt_iff_lt_mul hb).mp (by unfold a; omega)
  rw [mul_assoc] at h1 h2
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := Finset.mem_Ico.mp ht
  omega

/-- The forced bits add exactly twice the sum of the row indices. -/
lemma sum_eq (I : Finset ℕ)
    (h : ∀ t ∈ I, ∀ j ∈ Finset.Ico (7*t) (9*t), 3^(10*t) / 2^j % 2 = 1) :
    (∑ t ∈ I, ∑ j ∈ Finset.Ico (4*t) (9*t), 3^(10*t) / 2^j % 2) =
    (∑ t ∈ I, ∑ j ∈ Finset.Ico (4*t) (7*t), 3^(10*t) / 2^j % 2) + 2*(∑ t ∈ I, t) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  let f := fun j : ℕ => 3^(10*t) / 2^j % 2
  have hr : ∑ j ∈ Finset.Ico (7*t) (9*t), f j = 2*t := by
    rw [Finset.sum_congr rfl (h t ht), Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    omega
  have hsplit := Finset.sum_Ico_consecutive f (show 4*t ≤ 7*t by omega)
    (show 7*t ≤ 9*t by omega)
  rw [hr] at hsplit
  exact hsplit.symm

theorem main : H1 → H2 → OMA.R_mse_5097283_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hu : n < 10485760
  · exact checked_range n hn hu
  let k := Nat.log 2 (n/320)
  have hk : 15 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  let B := 2^k
  have hB : 0 < B := by unfold B; positivity
  have hble : B ≤ n/320 := Nat.pow_log_le_self 2 (by omega)
  have hblt : n/320 < B*2 := by
    rw [show B*2 = 2^(k+1) from (pow_succ _ _).symm]
    exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨a, ha, ha', haI⟩ := window n B hB (by omega) (by omega)
  by_contra! hf
  obtain ⟨m, hm⟩ := gap_repr n
  have hd := Nat.sub_pos_of_lt (Nat.mod_lt (3^(n+1)) (by positivity : 0 < 2^n))
  have heq := sum_eq (Finset.Ico (a*B) ((a+1)*B))
    (fun t ht => high_band n t _ m (haI t ht).1 (haI t ht).2 hd hm hf)
  have hs := h₁ k a hk ha ha'
  have hw := h₂ k a hk ha ha'
  dsimp only at hs hw
  unfold B at heq
  omega

end OMA.R_mse_5097283_R2_H2_R1_H2_R1
