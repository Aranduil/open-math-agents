import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1

-- Reduction Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2.R1.H2.R1 of step Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2.R1.H2
-- Credit: @trnrhx

/-!
# The strict sub-square case (`a² < n`, `∀ b ∈ B, ¬ b ∣ n`), reduced to `7 ∈ B` vs `min B ≥ 8`

We prove unconditionally:
1. The low-mass bound (`∑ b ∈ B, 1/b ≤ 29/50`) via `gain_identity`, `half_le_D`, and `D_le_of_ge_36`.
2. The common-divisor case (`∃ d ≥ 3, ∀ b ∈ B, d ∣ b`), which forces `∑ b ∈ B, n / b ≤ n / d` and
   hence `∑ b ∈ B, 1/b ≤ 3 / (2 * d) ≤ 1/2 ≤ 29/50`, closing via `low_mass`.

The remaining high-mass (`> 29/50`), non-common-divisor (`∀ d ≥ 3, ∃ b ∈ B, ¬ d ∣ b`) cases are
split by whether `7 ∈ B` (`H1`) or every `b ∈ B` satisfies `8 ≤ b` (`H2`).
-/

open scoped BigOperators

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1_H2_R1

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

private lemma covered_card_Icc (n a : ℕ) :
    ((Icc 1 n).filter (fun m => a ∣ m)).card = n / a := by
  have h : Icc 1 n = Ioc 0 n := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n a

private lemma common_divisor_mass {n d : ℕ} {B : Finset ℕ} (hn : 36 ≤ n) (hB : IsLcmFree n B)
    (hband : ∀ b ∈ B, 7 ≤ b ∧ b ≤ n / 2) (hd : 3 ≤ d) (hdvd : ∀ b ∈ B, d ∣ b) :
    ∑ b ∈ B, (1 : ℚ) / b ≤ 29 / 50 := by
  classical
  have hdisj : (B : Set ℕ).PairwiseDisjoint (fun b => (Icc 1 n).filter (fun m => b ∣ m)) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro m hma hmb
    simp only [mem_filter, mem_Icc] at hma hmb
    have hl := hB.2 ha hb hab
    have hle := Nat.le_of_dvd (by omega) (Nat.lcm_dvd hma.2 hmb.2)
    omega
  have hsub : B.biUnion (fun b => (Icc 1 n).filter (fun m => b ∣ m)) ⊆
      (Icc 1 n).filter (fun m => d ∣ m) := by
    intro m hm
    simp only [mem_biUnion, mem_filter] at hm ⊢
    rcases hm with ⟨b, hb, hmI, hbm⟩
    exact ⟨hmI, (hdvd b hb).trans hbm⟩
  have hpack : ∑ b ∈ B, n / b ≤ n / d := by
    have h1 : ∑ b ∈ B, n / b = (B.biUnion (fun b => (Icc 1 n).filter (fun m => b ∣ m))).card := by
      rw [card_biUnion hdisj]
      exact sum_congr rfl fun b _ => (covered_card_Icc n b).symm
    rw [h1, ← covered_card_Icc n d]
    exact card_le_card hsub
  have hterm : ∀ b ∈ B, (1 : ℚ) / b ≤ (3 / 2 : ℚ) * ((n / b : ℕ) : ℚ) / n := by
    intro b hb
    have hbpos : 0 < b := by have := (hband b hb).1; omega
    have hble : 2 * b ≤ n := by have := (hband b hb).2; omega
    have hq2 : 2 ≤ n / b := (Nat.le_div_iff_mul_le hbpos).mpr (by linarith)
    have hdm := Nat.div_add_mod n b
    have hmod := Nat.mod_lt n hbpos
    have hnat : 2 * n ≤ 3 * b * (n / b) := by nlinarith
    have hq : (2 : ℚ) * n ≤ 3 * b * ((n / b : ℕ) : ℚ) := by exact_mod_cast hnat
    have hbQ : (0 : ℚ) < b := by exact_mod_cast hbpos
    have hnQ : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ hbQ hnQ]
    linarith
  have hsum_le : ∑ b ∈ B, (1 : ℚ) / b ≤ (3 / 2 : ℚ) * ((n / d : ℕ) : ℚ) / n := by
    calc
      ∑ b ∈ B, (1 : ℚ) / b ≤ ∑ b ∈ B, (3 / 2 : ℚ) * ((n / b : ℕ) : ℚ) / n := sum_le_sum hterm
      _ = (3 / 2 : ℚ) * ((∑ b ∈ B, n / b : ℕ) : ℚ) / n := by
        rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      _ ≤ (3 / 2 : ℚ) * ((n / d : ℕ) : ℚ) / n := by gcongr
  have hnd : ((n / d : ℕ) : ℚ) * d ≤ n := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.mul_div_le n d)
  have hdQ : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhalf : (3 / 2 : ℚ) * ((n / d : ℕ) : ℚ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hnQ]
    nlinarith
  linarith

/-- Remaining strict sub-square case with `7 ∈ B`, no common divisor `≥ 3`, and lower-half mass `> 29/50`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), IsLcmFree n B →
    (∀ b ∈ B, 7 ≤ b ∧ b ≤ n / 2) → (∃ a ∈ B, a * a < n) →
    (∀ b ∈ B, ¬ b ∣ n) → 7 ∈ B → (∀ d : ℕ, 3 ≤ d → ∃ b ∈ B, ¬ d ∣ b) →
    (29 / 50 : ℚ) < ∑ b ∈ B, (1 : ℚ) / b →
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m ≤ 1

/-- Remaining strict sub-square case with `∀ b ∈ B, 8 ≤ b`, no common divisor `≥ 3`, and lower-half mass `> 29/50`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), IsLcmFree n B →
    (∀ b ∈ B, 8 ≤ b ∧ b ≤ n / 2) → (∃ a ∈ B, a * a < n) →
    (∀ b ∈ B, ¬ b ∣ n) → (∀ d : ℕ, 3 ≤ d → ∃ b ∈ B, ¬ d ∣ b) →
    (29 / 50 : ℚ) < ∑ b ∈ B, (1 : ℚ) / b →
    ∑ b ∈ B, (1 : ℚ) / b +
      ∑ m ∈ (Icc (n / 2 + 1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ) / m ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n B hB hband hsq hndvd
  obtain ⟨a, haB, haa⟩ := hsq
  have ha7 : 7 ≤ a := (hband a haB).1
  have hn50 : 50 ≤ n := by nlinarith
  by_cases hmass : ∑ b ∈ B, (1 : ℚ) / b ≤ 29 / 50
  · exact low_mass (by omega) hB hband hmass
  push Not at hmass
  by_cases hdiv : ∃ d : ℕ, 3 ≤ d ∧ ∀ b ∈ B, d ∣ b
  · obtain ⟨d, hd, hdvd⟩ := hdiv
    exact absurd (common_divisor_mass (by omega) hB hband hd hdvd) (not_le_of_gt hmass)
  push Not at hdiv
  by_cases h7 : 7 ∈ B
  · exact h1 n B hB hband ⟨a, haB, haa⟩ hndvd h7 hdiv hmass
  · have hband8 : ∀ b ∈ B, 8 ≤ b ∧ b ≤ n / 2 := by
      intro b hb
      have hb' := hband b hb
      have hne : b ≠ 7 := fun h => h7 (h ▸ hb)
      exact ⟨by omega, hb'.2⟩
    exact h2 n B hB hband8 ⟨a, haB, haa⟩ hndvd hdiv hmass

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1_H2_R1
