import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1

-- Reduction Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2.R1.H1.R1 of step Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2.R1.H1
-- Credit: @trnrhx

/-!
# The square-root case (`a² = n`), reduced to high-mass prime and composite anchors `a ≥ 11`

We prove unconditionally:
1. The low-mass bound (`∑ b ∈ B, 1/b ≤ 29/50`) via `gain_identity`, `half_le_D`, and `D_le_of_ge_36`.
2. The small squares `a ∈ {7, 8, 9, 10}` (`n ∈ {49, 64, 81, 100}`) via explicit rational divisor-cover
   certificates verified by `decide +kernel`.

The remaining open cases (`∑ b ∈ B, 1/b > 29/50` and `a ≥ 11`) are split by whether the square-root
anchor `a` is prime (`H1`) or composite (`H2`).
-/

open scoped BigOperators

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1_H1_R1

open Finset Erdos542

private lemma fiber_eq (n b : ℕ) (hb : 0 < b) :
    (Icc (n / 2 + 1) n).filter (fun m => b ∣ m) = (Icc ((n / b) / 2 + 1) (n / b)).image (b * ·) := by
  ext m
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, j, rfl⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · have h1 : n / 2 < b * j := by omega
      have h2 : n < 2 * (b * j) := by omega
      have h3 : n < (2 * b) * j := by linarith
      have h4 : n / (2 * b) < j := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [Nat.mul_comm] using h3)
      rw [Nat.mul_comm 2 b, ← Nat.div_div_eq_div_mul] at h4
      omega
    · exact (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hhi)
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right b j⟩
    · have h1 : (n / b) / 2 < j := by omega
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm b 2] at h1
      have hdm := Nat.div_add_mod n (2 * b)
      have hmod := Nat.mod_lt n (by positivity : 0 < 2 * b)
      have h2 : n < 2 * (b * j) := by nlinarith
      omega
    · exact (Nat.mul_le_mul_left b hj2).trans (Nat.mul_div_le n b)

private lemma mass_fiber (n b : ℕ) (hb : 0 < b) :
    ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => b ∣ m), (1 : ℚ) / m =
      (∑ j ∈ Icc ((n / b) / 2 + 1) (n / b), (1 : ℚ) / j) / b := by
  rw [fiber_eq n b hb, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h), Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  rw [div_div, mul_comm (j : ℚ) (b : ℚ)]

private lemma gain_identity {n : ℕ} {B : Finset ℕ} (hB : IsLcmFree n B) :
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m =
      (∑ j ∈ Icc (n / 2 + 1) n, (1 : ℚ) / j) +
        ∑ b ∈ B, (1 - ∑ j ∈ Icc ((n / b) / 2 + 1) (n / b), (1 : ℚ) / j) / b := by
  classical
  let S := Icc (n / 2 + 1) n
  let U := S.filter (fun m => ∀ b ∈ B, ¬ b ∣ m)
  let C := S.filter (fun m => ∃ b ∈ B, b ∣ m)
  have hpart : ∑ m ∈ U, (1 : ℚ) / m + ∑ m ∈ C, (1 : ℚ) / m = ∑ j ∈ S, (1 : ℚ) / j := by
    have h1 := sum_filter_add_sum_filter_not S (fun m => ∀ b ∈ B, ¬ b ∣ m) (fun m => (1 : ℚ) / m)
    have hC : S.filter (fun m => ¬ ∀ b ∈ B, ¬ b ∣ m) = C := by
      ext m
      simp [C]
    rw [hC] at h1
    exact h1
  have hdisj : (B : Set ℕ).PairwiseDisjoint (fun b => S.filter (fun m => b ∣ m)) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro m hma hmb
    simp only [mem_filter, mem_Icc, S] at hma hmb
    have hl := hB.2 ha hb hab
    have hle := Nat.le_of_dvd (by omega) (Nat.lcm_dvd hma.2 hmb.2)
    omega
  have hbi : B.biUnion (fun b => S.filter (fun m => b ∣ m)) = C := by
    ext m
    simp only [mem_biUnion, mem_filter, C]
    constructor
    · rintro ⟨b, hb, hm, hbm⟩
      exact ⟨hm, b, hb, hbm⟩
    · rintro ⟨hm, b, hb, hbm⟩
      exact ⟨b, hb, hm, hbm⟩
  have hCsum : ∑ m ∈ C, (1 : ℚ) / m =
      ∑ b ∈ B, (∑ j ∈ Icc ((n / b) / 2 + 1) (n / b), (1 : ℚ) / j) / b := by
    rw [← hbi, sum_biUnion hdisj]
    refine sum_congr rfl fun b hb => ?_
    have hbpos : 0 < b := (mem_Icc.mp (hB.1 hb)).1
    exact mass_fiber n b hbpos
  have hsum_sub : ∑ b ∈ B, (1 - ∑ j ∈ Icc ((n / b) / 2 + 1) (n / b), (1 : ℚ) / j) / b =
      ∑ b ∈ B, (1 : ℚ) / b - ∑ b ∈ B, (∑ j ∈ Icc ((n / b) / 2 + 1) (n / b), (1 : ℚ) / j) / b := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    ring
  linarith

private lemma half_le_D (q : ℕ) (hq : 0 < q) :
    (1 : ℚ) / 2 ≤ ∑ j ∈ Icc (q / 2 + 1) q, (1 : ℚ) / j := by
  have hle : ∀ j ∈ Icc (q / 2 + 1) q, (1 : ℚ) / q ≤ (1 : ℚ) / j := by
    intro j hj
    have hj' := mem_Icc.mp hj
    exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast hj'.2)
  have hcard : (Icc (q / 2 + 1) q).card = q - q / 2 := by
    rw [Nat.card_Icc]
    omega
  have hsum : ((q - q / 2 : ℕ) : ℚ) / q ≤ ∑ j ∈ Icc (q / 2 + 1) q, (1 : ℚ) / j := by
    calc
      ((q - q / 2 : ℕ) : ℚ) / q = ∑ _j ∈ Icc (q / 2 + 1) q, (1 : ℚ) / q := by
        rw [sum_const, hcard, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := sum_le_sum hle
  have hhalf : (1 : ℚ) / 2 ≤ ((q - q / 2 : ℕ) : ℚ) / q := by
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hq)]
    exact_mod_cast (by omega : 1 * q ≤ (q - q / 2) * 2)
  exact hhalf.trans hsum

private lemma env_step (k : ℕ) :
    ∑ j ∈ Ico (k + 2) (2 * (k + 1) + 2), (1 : ℚ) / j ≤
      ∑ j ∈ Ico (k + 1) (2 * k + 2), (1 : ℚ) / j := by
  have h1 : k + 1 ≤ k + 2 := by omega
  have h2 : k + 2 ≤ 2 * k + 2 := by omega
  have h3 : 2 * k + 2 ≤ 2 * (k + 1) + 2 := by omega
  rw [← sum_Ico_consecutive _ h1 h2, ← sum_Ico_consecutive _ h2 h3]
  have hhead : ∑ j ∈ Ico (k + 1) (k + 2), (1 : ℚ) / j = (1 : ℚ) / (k + 1 : ℕ) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.Ico_succ_singleton, sum_singleton]
  have htail : ∑ j ∈ Ico (2 * k + 2) (2 * (k + 1) + 2), (1 : ℚ) / j =
      (1 : ℚ) / (2 * k + 2 : ℕ) + (1 : ℚ) / (2 * k + 3 : ℕ) := by
    rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega,
      ← sum_Ico_consecutive _ (by omega : 2 * k + 2 ≤ 2 * k + 3) (by omega)]
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.Ico_succ_singleton, sum_singleton]
    rw [show (2 * k + 2) + 1 + 1 = (2 * k + 3) + 1 by omega, Nat.Ico_succ_singleton, sum_singleton]
  rw [hhead, htail]
  have hcmp : (1 : ℚ) / (2 * k + 2 : ℕ) + (1 : ℚ) / (2 * k + 3 : ℕ) ≤ (1 : ℚ) / (k + 1 : ℕ) := by
    have hA : (1 : ℚ) / (2 * k + 3 : ℕ) ≤ (1 : ℚ) / (2 * k + 2 : ℕ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * k + 3))
    have hB : (1 : ℚ) / (2 * k + 2 : ℕ) + (1 : ℚ) / (2 * k + 2 : ℕ) = (1 : ℚ) / (k + 1 : ℕ) := by
      push_cast
      field_simp
      ring
    linarith
  linarith

private lemma env_bound (k : ℕ) (hk : 18 ≤ k) :
    ∑ j ∈ Ico (k + 1) (2 * k + 2), (1 : ℚ) / j ≤ 71 / 100 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k _ ih => exact (env_step k).trans ih

private lemma D_le_of_ge_36 (n : ℕ) (hn : 36 ≤ n) :
    ∑ j ∈ Icc (n / 2 + 1) n, (1 : ℚ) / j ≤ 71 / 100 := by
  have hsub : Icc (n / 2 + 1) n ⊆ Ico (n / 2 + 1) (2 * (n / 2) + 2) := by
    intro j hj
    have hj' := mem_Icc.mp hj
    exact mem_Ico.mpr ⟨hj'.1, by omega⟩
  calc
    _ ≤ ∑ j ∈ Ico (n / 2 + 1) (2 * (n / 2) + 2), (1 : ℚ) / j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 71 / 100 := env_bound (n / 2) (by omega)

private lemma low_mass {n : ℕ} {B : Finset ℕ} (hn : 36 ≤ n) (hB : IsLcmFree n B)
    (hband : ∀ b ∈ B, 7 ≤ b ∧ b ≤ n / 2) (hmass : ∑ b ∈ B, (1 : ℚ) / b ≤ 29 / 50) :
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m ≤ 1 := by
  rw [gain_identity hB]
  have hD : ∑ j ∈ Icc (n / 2 + 1) n, (1 : ℚ) / j ≤ 71 / 100 := D_le_of_ge_36 n hn
  have hterm : ∑ b ∈ B, (1 - ∑ j ∈ Icc ((n / b) / 2 + 1) (n / b), (1 : ℚ) / j) / b ≤
      ∑ b ∈ B, ((1 : ℚ) / 2) / b := by
    apply sum_le_sum
    intro b hb
    have hbpos : (0 : ℚ) < b := by exact_mod_cast (by have := (hband b hb).1; omega : 0 < b)
    have hnb : 0 < n / b := Nat.div_pos (by have := (hband b hb).2; omega) (by have := (hband b hb).1; omega)
    have hhalf := half_le_D (n / b) hnb
    exact div_le_div_of_nonneg_right (by linarith) hbpos.le
  have hhalf_sum : ∑ b ∈ B, ((1 : ℚ) / 2) / b = (1 / 2) * ∑ b ∈ B, (1 : ℚ) / b := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    ring
  linarith

private lemma cert_49_no8 :
    let w : ℕ → ℚ := fun m =>
      if 49 < Nat.lcm 7 m ∧ m ≠ 8 then
        (if 49 / m = 1 then 1 else if 49 / m = 2 then 1 / 2 else if 49 / m = 3 then 1 / 6
          else if 49 / m = 4 then 1 / 6 else if 49 / m = 6 then 2 / 15 else 0) / m
      else 0
    (∀ m ∈ Icc 1 49, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 49, 49 < Nat.lcm 7 x → x ≠ 8 →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 49).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 7 + ∑ m ∈ Icc 1 49, w m ≤ 1 := by
  decide +kernel

private lemma cert_49_78 :
    let w : ℕ → ℚ := fun m =>
      if 49 < Nat.lcm 7 m ∧ 49 < Nat.lcm 8 m then
        (if 49 / m = 1 then 1 else if 49 / m = 2 then 1 / 2 else if 49 / m = 3 then 1 / 6
          else if 49 / m = 4 then 1 / 6 else if 49 / m = 6 then 2 / 15 else 0) / m
      else 0
    (∀ m ∈ Icc 1 49, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 49, 49 < Nat.lcm 7 x → 49 < Nat.lcm 8 x →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 49).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 7 + (1 : ℚ) / 8 + ∑ m ∈ Icc 1 49, w m ≤ 1 := by
  decide +kernel

private lemma cert_64 :
    let w : ℕ → ℚ := fun m =>
      if 64 < Nat.lcm 8 m then
        (if 64 / m = 1 then 1 else if 64 / m = 2 then 1 / 2 else if 64 / m = 3 then 1 / 6
          else if 64 / m = 4 then 1 / 6 else if 64 / m = 6 then 2 / 15 else 0) / m
      else 0
    (∀ m ∈ Icc 1 64, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 64, 64 < Nat.lcm 8 x →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 64).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 8 + ∑ m ∈ Icc 1 64, w m ≤ 1 := by
  decide +kernel

private lemma cert_81 :
    let w : ℕ → ℚ := fun m =>
      if 81 < Nat.lcm 9 m then
        (if 81 / m = 1 then 1 else if 81 / m = 2 then 1 / 2 else if 81 / m = 3 then 1 / 6
          else if 81 / m = 4 then 1 / 6 else if 81 / m = 6 then 2 / 15 else 0) / m
      else 0
    (∀ m ∈ Icc 1 81, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 81, 81 < Nat.lcm 9 x →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 81).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 9 + ∑ m ∈ Icc 1 81, w m ≤ 1 := by
  decide +kernel

private lemma cert_100 :
    let w : ℕ → ℚ := fun m =>
      if 100 < Nat.lcm 10 m then
        (if 100 / m = 1 then 1 else if 100 / m = 2 then 1 / 2 else if 100 / m = 3 then 1 / 6
          else if 100 / m = 4 then 1 / 6 else if 100 / m = 6 then 2 / 15 else 0) / m
      else 0
    (∀ m ∈ Icc 1 100, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 100, 100 < Nat.lcm 10 x →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 100).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 10 + ∑ m ∈ Icc 1 100, w m ≤ 1 := by
  decide +kernel

private lemma small_square_of_49 {B : Finset ℕ} (hB : IsLcmFree 49 B)
    (hband : ∀ b ∈ B, 7 ≤ b ∧ b ≤ 49 / 2) (h7 : 7 ∈ B) :
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (49 / 2 + 1) 49).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m ≤ 1 := by
  let U := (Icc (49 / 2 + 1) 49).filter (fun m => ∀ b ∈ B, ¬ b ∣ m)
  let A := B ∪ U
  have hA : IsLcmFree 49 A := dolcruz_upper_completion hB
  have hdisj : Disjoint B U := by
    rw [disjoint_left]
    intro b hb hu
    have hlo := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hhi := (hband b hb).2
    omega
  have h7A : 7 ∈ A := mem_union.mpr (Or.inl h7)
  change ∑ b ∈ B, (1 : ℚ) / b + ∑ m ∈ U, (1 : ℚ) / m ≤ 1
  rw [← sum_union hdisj]
  change ∑ x ∈ A, (1 : ℚ) / x ≤ 1
  by_cases h8 : 8 ∈ A
  · let A' := (A.erase 7).erase 8
    have h78 : (7 : ℕ) ≠ 8 := by decide
    have h8e : 8 ∈ A.erase 7 := mem_erase.mpr ⟨h78.symm, h8⟩
    have hsumA : ∑ x ∈ A, (1 : ℚ) / x = (1 : ℚ) / 7 + (1 : ℚ) / 8 + ∑ x ∈ A', (1 : ℚ) / x := by
      rw [← sum_erase_add A (fun x => (1 : ℚ) / x) h7A,
          ← sum_erase_add (A.erase 7) (fun x => (1 : ℚ) / x) h8e]
      ring
    obtain ⟨hnonneg, hcov, htot⟩ := cert_49_78
    have hbound := reciprocal_sum_le_divisor_cover 49 A' _
      (fun _ ha _ hb hne => hA.2 (mem_erase.mp (mem_erase.mp ha).2).2
        (mem_erase.mp (mem_erase.mp hb).2).2 hne)
      hnonneg
      (fun x hx => by
        have hx8 := mem_erase.mp hx
        have hx7 := mem_erase.mp hx8.2
        exact hcov x (hA.1 hx7.2) (hA.2 h7A hx7.2 hx7.1.symm) (hA.2 h8 hx7.2 hx8.1.symm))
    linarith
  · let A' := A.erase 7
    have hsumA : ∑ x ∈ A, (1 : ℚ) / x = (1 : ℚ) / 7 + ∑ x ∈ A', (1 : ℚ) / x := by
      rw [← sum_erase_add A (fun x => (1 : ℚ) / x) h7A]
      ring
    obtain ⟨hnonneg, hcov, htot⟩ := cert_49_no8
    have hbound := reciprocal_sum_le_divisor_cover 49 A' _
      (fun _ ha _ hb hne => hA.2 (mem_erase.mp ha).2 (mem_erase.mp hb).2 hne)
      hnonneg
      (fun x hx => by
        have hx7 := mem_erase.mp hx
        have hxne8 : x ≠ 8 := fun h => h8 (h ▸ hx7.2)
        exact hcov x (hA.1 hx7.2) (hA.2 h7A hx7.2 hx7.1.symm) hxne8)
    linarith

private lemma small_square_of_cert {n a : ℕ} {B : Finset ℕ} (hB : IsLcmFree n B)
    (hband : ∀ b ∈ B, 7 ≤ b ∧ b ≤ n / 2) (ha : a ∈ B) {w : ℕ → ℚ}
    (hnonneg : ∀ m ∈ Icc 1 n, 0 ≤ w m)
    (hcov : ∀ x ∈ Icc 1 n, n < Nat.lcm a x →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 n).filter (x ∣ ·), w m)
    (htot : (1 : ℚ) / a + ∑ m ∈ Icc 1 n, w m ≤ 1) :
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m ≤ 1 := by
  let U := (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m)
  let A := B ∪ U
  have hA : IsLcmFree n A := dolcruz_upper_completion hB
  have hdisj : Disjoint B U := by
    rw [disjoint_left]
    intro b hb hu
    have hlo := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hhi := (hband b hb).2
    omega
  have haA : a ∈ A := mem_union.mpr (Or.inl ha)
  change ∑ b ∈ B, (1 : ℚ) / b + ∑ m ∈ U, (1 : ℚ) / m ≤ 1
  rw [← sum_union hdisj]
  change ∑ x ∈ A, (1 : ℚ) / x ≤ 1
  let A' := A.erase a
  have hsumA : ∑ x ∈ A, (1 : ℚ) / x = (1 : ℚ) / a + ∑ x ∈ A', (1 : ℚ) / x := by
    rw [← sum_erase_add A (fun x => (1 : ℚ) / x) haA]
    ring
  have hbound := reciprocal_sum_le_divisor_cover n A' w
    (fun _ hx _ hy hne => hA.2 (mem_erase.mp hx).2 (mem_erase.mp hy).2 hne)
    hnonneg
    (fun x hx => by
      have hxa := mem_erase.mp hx
      exact hcov x (hA.1 hxa.2) (hA.2 haA hxa.2 hxa.1.symm))
  linarith

/-- Remaining square-root case with a prime anchor `a ≥ 11` and lower-half mass `> 29/50`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), IsLcmFree n B →
    (∀ b ∈ B, 7 ≤ b ∧ b ≤ n / 2) → (∃ a ∈ B, a * a = n ∧ 11 ≤ a ∧ a.Prime) →
    (29 / 50 : ℚ) < ∑ b ∈ B, (1 : ℚ) / b →
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m ≤ 1

/-- Remaining square-root case with a composite anchor `a ≥ 11` and lower-half mass `> 29/50`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), IsLcmFree n B →
    (∀ b ∈ B, 7 ≤ b ∧ b ≤ n / 2) → (∃ a ∈ B, a * a = n ∧ 11 ≤ a ∧ ¬ a.Prime) →
    (29 / 50 : ℚ) < ∑ b ∈ B, (1 : ℚ) / b →
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n B hB hband hsq
  obtain ⟨a, haB, haa⟩ := hsq
  have ha7 : 7 ≤ a := (hband a haB).1
  have hn49 : 49 ≤ n := by nlinarith
  by_cases hmass : ∑ b ∈ B, (1 : ℚ) / b ≤ 29 / 50
  · exact low_mass (by omega) hB hband hmass
  push Not at hmass
  by_cases ha11 : 11 ≤ a
  · by_cases hp : a.Prime
    · exact h1 n B hB hband ⟨a, haB, haa, ha11, hp⟩ hmass
    · exact h2 n B hB hband ⟨a, haB, haa, ha11, hp⟩ hmass
  · have ha_cases : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
    rcases ha_cases with rfl | rfl | rfl | rfl
    · have hn : n = 49 := by omega
      subst hn
      exact small_square_of_49 hB hband haB
    · have hn : n = 64 := by omega
      subst hn
      exact small_square_of_cert hB hband haB cert_64.1 cert_64.2.1 cert_64.2.2
    · have hn : n = 81 := by omega
      subst hn
      exact small_square_of_cert hB hband haB cert_81.1 cert_81.2.1 cert_81.2.2
    · have hn : n = 100 := by omega
      subst hn
      exact small_square_of_cert hB hband haB cert_100.1 cert_100.2.1 cert_100.2.2

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1_H1_R1
