import OMAReductions.R_oeis_a186265_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a186265 Cloitre

private def step (m v : ℕ) : ℕ :=
  let s := if m % 2 = 0 then m + 1 else m - 1
  if v = 0 then s else v - Nat.gcd v s

private def iter (n v : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => iter (n + 1) (step (n + 1) v) k

private theorem u_nonneg (n : ℕ) : 0 ≤ u n := by
  match n with
  | 0 => rfl
  | 1 => decide
  | _ + 2 => exact abs_nonneg _

private theorem shift_eq (m : ℕ) (hm : 0 < m) :
    ((if m % 2 = 0 then m + 1 else m - 1 : ℕ) : ℤ) = (m : ℤ) + f m := by
  unfold f
  split_ifs with h
  · have he : Even m := Nat.even_iff.mpr h
    simp [he.neg_one_pow]
  · have ho : Odd m := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow]
    omega

private theorem u_step (n : ℕ) (hn : 0 < n) :
    (u (n + 1)).natAbs = step (n + 1) (u n).natAbs := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrec : u (k + 2) = |u (k + 1) - (Int.gcd (u (k + 1)) ((k + 2 : ℤ) + f (k + 2)) : ℤ)| := rfl
  let s : ℕ := if (k + 2) % 2 = 0 then (k + 2) + 1 else (k + 2) - 1
  have hs : (s : ℤ) = (k + 2 : ℤ) + f (k + 2) := shift_eq (k + 2) (by omega)
  set v : ℕ := (u (k + 1)).natAbs
  have hu : (v : ℤ) = u (k + 1) := Int.natAbs_of_nonneg (u_nonneg (k + 1))
  have hgcd : Int.gcd (u (k + 1)) ((k + 2 : ℤ) + f (k + 2)) = Nat.gcd v s := by
    rw [← hu, ← hs]
    rfl
  change (u (k + 2)).natAbs = if v = 0 then s else v - Nat.gcd v s
  rw [hrec, hgcd, ← hu]
  by_cases hv : v = 0
  · simp [hv]
  · rw [if_neg hv]
    have hle : Nat.gcd v s ≤ v := Nat.gcd_le_left s (Nat.pos_of_ne_zero hv)
    have hnn : (0 : ℤ) ≤ (v : ℤ) - (Nat.gcd v s : ℤ) := by omega
    rw [abs_of_nonneg hnn]
    omega

private theorem iter_eq (n k : ℕ) (hn : 0 < n) :
    iter n (u n).natAbs k = (u (n + k)).natAbs := by
  induction k generalizing n with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter]
    rw [← u_step n hn, ih (n + 1) (by omega), show n + 1 + k = n + (k + 1) by omega]

theorem OMA.solution : OMA.R_oeis_a186265_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro x y hxlo hxhi _ _ hxy hux huy hmid _ _
  have h1 : (u 1).natAbs = 1 := rfl
  have h41 : (u 41).natAbs = 0 := by
    have h := iter_eq 1 40 (by omega); rw [h1] at h
    rw [show (41 : ℕ) = 1 + 40 by rfl, ← h]; decide
  have h61 : (u 61).natAbs = 0 := by
    have h := iter_eq 41 20 (by omega); rw [h41] at h
    rw [show (61 : ℕ) = 41 + 20 by rfl, ← h]; decide
  have h107 : (u 107).natAbs = 0 := by
    have h := iter_eq 61 46 (by omega); rw [h61] at h
    rw [show (107 : ℕ) = 61 + 46 by rfl, ← h]; decide
  have h134 : (u 134).natAbs = 63 := by
    have h := iter_eq 107 27 (by omega); rw [h107] at h
    rw [show (134 : ℕ) = 107 + 27 by rfl, ← h]; decide
  have h197 := prime_certificate (n := 134) (z := 197)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have h249 : (u 249).natAbs = 62 := by
    have h := iter_eq 197 52 (by omega); rw [h197.1] at h
    rw [show (249 : ℕ) = 197 + 52 by rfl, ← h]; decide
  have h311 := prime_certificate (n := 249) (z := 311)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have h323 : (u 323).natAbs = 294 := by
    have h := iter_eq 311 12 (by omega); rw [h311.1] at h
    rw [show (323 : ℕ) = 311 + 12 by rfl, ← h]; decide
  have h617 := prime_certificate (n := 323) (z := 617)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have h626 : (u 626).natAbs = 603 := by
    have h := iter_eq 617 9 (by omega); rw [h617.1] at h
    rw [show (626 : ℕ) = 617 + 9 by rfl, ← h]; decide
  have hgap : ∀ j : Fin 9, 0 < iter 617 0 (j.val + 1) := by decide
  have h1229 := prime_certificate (n := 626) (z := 1229)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hpos_mid (k : ℕ) (hk1 : 617 < k) (hk2 : k < 1229) : 0 < (u k).natAbs := by
    by_cases hk : k ≤ 626
    · have hg := hgap ⟨k - 618, by omega⟩
      have hi := iter_eq 617 (k - 617) (by omega)
      rw [h617.1, show 617 + (k - 617) = k by omega] at hi
      rw [show k - 618 + 1 = k - 617 by omega] at hg
      omega
    · exact h1229.2 k (by omega) hk2
  have hx617 : x = 617 := by
    have hux0 : (u x).natAbs = 0 := by simp [hux]
    by_cases hlt : x < 617
    · have := h617.2 x (by omega) hlt; omega
    · by_cases hgt : 617 < x
      · have := hpos_mid x hgt (by omega); omega
      · omega
  subst hx617
  have hy1229 : y = 1229 := by
    have huy0 : (u y).natAbs = 0 := by simp [huy]
    by_cases hlt : y < 1229
    · have := hpos_mid y hxy hlt; omega
    · by_cases hgt : 1229 < y
      · have hu1229 : u 1229 = 0 := Int.natAbs_eq_zero.mp h1229.1
        exact absurd hu1229 (hmid 1229 (by omega) hgt)
      · omega
  subst hy1229
  norm_num
